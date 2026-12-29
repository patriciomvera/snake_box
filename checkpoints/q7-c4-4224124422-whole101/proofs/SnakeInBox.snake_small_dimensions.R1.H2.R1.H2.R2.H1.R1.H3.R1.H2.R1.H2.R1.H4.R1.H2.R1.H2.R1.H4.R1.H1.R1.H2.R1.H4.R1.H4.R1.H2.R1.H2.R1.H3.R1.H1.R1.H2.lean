import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (lf 319523) (lf 696393) (lf 16175145161)) (node (node (lf 5301854219) (lf 10604027934) (lf 5301854219) (lf 5301854219)) (lf 102816082649227) (lf 6241755149) (lf 7718199347)) (node (node (lf 118208171548823) (lf 123157785346106) (lf 118208171548823) (lf 118208171548823)) (lf 8855234388183685070992) (lf 133605092909203) (lf 3293453)) (node (node (lf 121506840682651) (lf 133056342933606) (lf 121506840682651) (lf 121506840682651)) (lf 1414162721943142426) (lf 139103053766869) (lf 3211591))) (node (node (node (lf 11208417415) (lf 126453501706256) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 127008023109831) (lf 129758144512170)) (node (node (lf 936845490254913676) (lf 14362001443) (lf 936845490254913676) (lf 936845490254913676)) (lf 90673421238059478307651596) (lf 114363102478534) (lf 139104664576181)) (node (node (lf 101715094462613) (lf 133053792796736) (lf 101715094462613) (lf 101715094462613)) (lf 837768498751226002) (lf 16443482325) (lf 3490079)) (node (lf 1302559) (lf 68723570860061) (lf 9298154428528259072156) (lf 3211609))) (node (node (node (lf 221195) (lf 126454038577176) (lf 221195) (lf 221195)) (lf 3288670247) (lf 14027399305) (lf 139104127639757)) (node (node (lf 12013707411) (lf 11677384750) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 123709085573325) (lf 1999032)) (node (node (lf 32437539397643) (lf 128656685744206) (lf 32437539397643) (lf 32437539397643)) (lf 12416622741) (lf 53332287348761) (lf 3457327)) (node (lf 53330676293663) (lf 139101174472877) (lf 1859683) (lf 3309923))) (node (node (node (lf 112709673787531) (lf 126454307012636) (lf 112709673787531) (lf 112709673787531)) (lf 8560118009301034123400) (lf 129207314800843) (lf 1657386792259289136)) (node (node (lf 954862087250813074) (lf 548918) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524526737) (lf 8855446076609906966728) (lf 139104060407996)) (node (node (lf 102815008776339) (lf 131956025983066) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542169) (lf 120960977617050) (lf 3326269)) (node (lf 123705863954577) (lf 1441187618913452080) (lf 128108608643239) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 1745101) (lf 1080992019110232232)) (node (node (lf 9961593105863934033926) (lf 133051511095326) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 6862972516324592599178) (lf 13758980237) (lf 133605898215603)) (node (node (lf 711652314142883974) (lf 131953878499386) (lf 711652314142883974) (lf 711652314142883974)) (lf 1466419) (lf 1089990970819895442) (lf 3211543)) (node (node (lf 121506572230797) (lf 138554169589866) (lf 121506572230797) (lf 121506572230797)) (lf 103916399648939) (lf 139103053766813) (lf 3293515))) (node (node (node (lf 9740205152083120300038) (lf 138548129792016) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1368103) (lf 963883583378350214) (lf 1941613)) (node (node (lf 1543675923) (lf 15033172003) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 13893189830) (lf 139104664330421)) (node (node (lf 6789122479188201341064) (lf 14630469699) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187605) (lf 1761367) (lf 3227941)) (node (lf 10671579287) (lf 95509714816837451367415836) (lf 1585320401323098192) (lf 3473755))) (node (node (node (lf 5033385995) (lf 138548666662936) (lf 5033385995) (lf 5033385995)) (lf 7046832169) (lf 50033081294923) (lf 139104396091565)) (node (node (lf 14161207443) (lf 113261375242286) (lf 14161207443) (lf 14161207443)) (lf 62125695688749) (lf 132505178595529) (lf 2072701)) (node (node (lf 32437673615371) (lf 119861129461846) (lf 32437673615371) (lf 32437673615371)) (lf 16443154581) (lf 1794139) (lf 3326259)) (node (lf 35736342732817) (lf 7084401006900703232156) (lf 133056343859362) (lf 3309929))) (node (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 58827831877675) (lf 1053962173398221003) (lf 132506789224625)) (node (node (lf 17044108140551) (lf 15033172022) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849705) (lf 1728595) (lf 3195139)) (node (node (lf 120409073868947) (lf 126458870415456) (lf 120409073868947) (lf 120409073868947)) (lf 12953526453) (lf 53332555817045) (lf 3440961)) (node (lf 123705863938201) (lf 12953559225) (lf 1044962122311188646) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 9664118800) (lf 1335443) (lf 1335443)) (lf 368675) (lf 47834057990151) (lf 1630362445917470762)) (node (node (lf 5436088337) (lf 442403) (lf 5436088337) (lf 5436088337)) (lf 3288703019) (lf 15906611405) (lf 1099011914909499570)) (node (node (lf 963857191810515078) (lf 113262583201856) (lf 963857191810515078) (lf 963857191810515078)) (lf 63225878470707) (lf 6241853525) (lf 3375389)) (node (lf 121508719730837) (lf 1548349) (lf 123709890863261) (lf 3457359))) (node (node (node (lf 110511187370119) (lf 95667712540696) (lf 110511187370119) (lf 110511187370119)) (lf 88859811120682653817520134) (lf 5973286983) (lf 68726792478765)) (node (node (lf 3422740499) (lf 15704342563) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 62128917192783) (lf 942135)) (node (node (lf 828750302635262088) (lf 16107044931) (lf 828750302635262088) (lf 828750302635262088)) (lf 7852204085) (lf 12617969311018801217558) (lf 3162407)) (node (lf 18144022470673) (lf 103916399665309) (lf 12986944727638820388896) (lf 3375457))) (node (node (node (lf 13624254603) (lf 10469425180) (lf 13624254603) (lf 13624254603)) (lf 11342766217) (lf 99740291179273090748661770) (lf 1135039063399415980)) (node (node (lf 7748434236364146507923) (lf 11677769774) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688721) (lf 132505178595473) (lf 1711436585126035516)) (node (node (lf 87421711769747) (lf 128657222615126) (lf 87421711769747) (lf 87421711769747)) (lf 3825655831) (lf 1558296054712647706) (lf 3522871)) (node (lf 53328528744465) (lf 1581231) (lf 893029) (lf 3457387))) (node (node (node (lf 918828892453707914) (lf 10603642910) (lf 918828892453707914) (lf 918828892453707914)) (lf 90067113590792198824411146) (lf 1053962173398212746) (lf 132506722107568)) (node (node (lf 30238650327059) (lf 16107044918) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607917) (lf 102158438002440724053245970) (lf 3326211)) (node (node (lf 8043618172539944263826) (lf 138553498501216) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 12953526425) (lf 68725718605853) (lf 3547567)) (node (lf 106113677861009) (lf 12953460897) (lf 62129454243913) (lf 3252619)))) (node (node (node (node (lf 581639) (lf 113259361976336) (lf 581639) (lf 581639)) (lf 10773348927599370633250) (lf 113812943986823) (lf 130307900334251)) (node (node (lf 114910844559497) (lf 12885426211) (lf 114910844559497) (lf 114910844559497)) (lf 3288702989) (lf 1695823) (lf 16980549875)) (node (node (lf 84626873552489231146975240) (lf 12885729344) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 102816485367955) (lf 7852433429) (lf 3359007)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 9298167940976811344076) (lf 3162451))) (node (node (node (lf 900812294115631238) (lf 113259898847256) (lf 900812294115631238) (lf 900812294115631238)) (lf 783718705347707014) (lf 14027399367) (lf 110016824868412175078228012)) (node (node (lf 5570453523) (lf 16241279011) (lf 5570453523) (lf 5570453523)) (lf 3288719399) (lf 62128917192777) (lf 1684408939645157430)) (node (node (lf 32437673631771) (lf 119860592590926) (lf 32437673631771) (lf 32437673631771)) (lf 12685058227) (lf 14430126230) (lf 3326251)) (node (lf 35736342749209) (lf 139100906021021) (lf 15101296800) (lf 3514795))) (node (node (node (lf 909820593553113227) (lf 113260167282716) (lf 909820593553113227) (lf 909820593553113227)) (lf 15637815465) (lf 113813212455051) (lf 1974385)) (node (node (lf 86321931657363) (lf 133052584837166) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 132506252353737) (lf 139104127525053)) (node (node (lf 120407060603027) (lf 123159932829786) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 121510733439131) (lf 3473723)) (node (lf 88521357631633) (lf 1433759) (lf 7047274567) (lf 3309933))) (node (node (node (lf 3154370577) (lf 113260301500446) (lf 3154370577) (lf 3154370577)) (lf 129204361732267) (lf 7315497035) (lf 7852679251)) (node (node (lf 84023517546404981246148614) (lf 12482797626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030800529) (lf 133605361361107) (lf 3514795)) (node (node (lf 1286173) (lf 16241279077) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 123709890978005) (lf 3260741)) (node (lf 7084274890716363292816) (lf 581699) (lf 132506789404873) (lf 3375485))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (lf 352291) (lf 11953940565911115726914) (lf 16175145129)) (node (node (lf 3154370567) (lf 126454441230366) (lf 3154370567) (lf 3154370567)) (lf 129205167055019) (lf 14027432139) (lf 134706483716307)) (node (node (lf 118207768879239) (lf 12483076154) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827497320592) (lf 133605361344659) (lf 3244303)) (node (node (lf 86322065875085) (lf 138553901154406) (lf 86322065875085) (lf 86322065875085)) (lf 12685107379) (lf 121510733455517) (lf 3342663))) (node (node (node (lf 13355901063) (lf 128652524994576) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 118211393151111) (lf 1062978719843958954)) (node (node (lf 936845490254913672) (lf 14362632278) (lf 936845490254913672) (lf 936845490254913672)) (lf 11879686315) (lf 114363102478534) (lf 16980549845)) (node (node (lf 101715631349911) (lf 138551351017536) (lf 101715631349911) (lf 101715631349911)) (lf 8929061900174174208146) (lf 14832803989) (lf 3522847)) (node (lf 2080595991) (lf 68723839311925) (lf 9298167940976408625308) (lf 3293529))) (node (node (node (lf 352267) (lf 128653061865496) (lf 352267) (lf 352267)) (lf 3825541159) (lf 15638012041) (lf 139104127639725)) (node (node (lf 14161191059) (lf 102266258800686) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 132505178595533) (lf 16376463544)) (node (node (lf 50031738724379) (lf 131955220676686) (lf 50031738724379) (lf 50031738724379)) (lf 16443187381) (lf 53332287332377) (lf 3522863)) (node (lf 18143888220177) (lf 139101174472861) (lf 106994141352965631956762658) (lf 3342691))) (node (node (node (lf 95118293049483) (lf 128653330300956) (lf 95118293049483) (lf 95118293049483)) (lf 1400875) (lf 120410416439435) (lf 132507057856721)) (node (node (lf 954862087519248530) (lf 13825065014) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849709) (lf 8265082710607389065360) (lf 1139544861982818492)) (node (node (lf 120407194820755) (lf 133055537627226) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 120960977551514) (lf 3350935)) (node (lf 123708011454623) (lf 1441187618913452064) (lf 128108608413863) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 86871082516496) (lf 1335431) (lf 1335431)) (lf 1400995) (lf 14228750536) (lf 1925227)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (lf 8633859947400709554314) (lf 14832771277) (lf 134156727894226)) (node (node (lf 963857191877664914) (lf 133053390143546) (lf 963857191877664914) (lf 963857191877664914)) (lf 32439284441139) (lf 1089990970954113170) (lf 3424537)) (node (node (lf 121508719763613) (lf 133057014022256) (lf 121508719763613) (lf 121508719763613)) (lf 12550824107) (lf 139103322218709) (lf 3342667))) (node (node (node (lf 84122371432583) (lf 85772107743256) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 1035941177416278150) (lf 68727060930667)) (node (node (lf 1812111379) (lf 15033720928) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 1712209) (lf 1135041812513849524)) (node (node (lf 720660063086346376) (lf 15033172035) (lf 720660063086346376) (lf 720660063086346376)) (lf 7852171315) (lf 5973401683) (lf 3260709)) (node (lf 87971601793174) (lf 95509714830349899516968988) (lf 1585320401323098144) (lf 3490139))) (node (node (node (lf 5033517067) (lf 86871887822876) (lf 5033517067) (lf 5033517067)) (lf 7046897705) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 12013756563) (lf 117659421818926) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 114912858284177) (lf 1711436585663037532)) (node (node (lf 50029859659787) (lf 123159664394326) (lf 50029859659787) (lf 50029859659787)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3359031)) (node (lf 53328528777233) (lf 9298023808194401697964) (lf 133056612294818) (lf 3342697))) (node (node (node (lf 112711552868493) (lf 10603487262) (lf 112711552868493) (lf 112711552868493)) (lf 58827831894059) (lf 981897982156300426) (lf 132506990739664)) (node (node (lf 30238650343447) (lf 827446) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 63228026200147) (lf 3227907)) (node (node (lf 120409073868939) (lf 128657893703776) (lf 120409073868939) (lf 120409073868939)) (lf 12416622745) (lf 53332555817037) (lf 3473729)) (node (lf 106113677893777) (lf 12953559217) (lf 127558852591782) (lf 3309941)))) (node (node (node (node (lf 89070240874630) (lf 102264245534736) (lf 89070240874630) (lf 89070240874630)) (lf 368681) (lf 98531217821732469624815622) (lf 1630362445917274154)) (node (node (lf 97316510998665) (lf 1335350) (lf 97316510998665) (lf 97316510998665)) (lf 3020251149) (lf 14832738445) (lf 133605831098546)) (node (node (lf 1253401) (lf 117660629778496) (lf 1253401) (lf 1253401)) (lf 63225878437907) (lf 7852466261) (lf 3391773)) (node (lf 121508719730829) (lf 35738222026805) (lf 139103322218653) (lf 3539279))) (node (node (node (lf 92919001391241) (lf 10200989720) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 5973352521) (lf 68727060930637)) (node (node (lf 5570224147) (lf 15704809578) (lf 5570224147) (lf 5570224147)) (lf 15906218125) (lf 53331750412305) (lf 843863)) (node (node (lf 1269787) (lf 16241279043) (lf 1269787) (lf 1269787)) (lf 4094074901) (lf 118211661586583) (lf 3309863)) (node (lf 35736342749213) (lf 139100906021045) (lf 123709890896033) (lf 3408225))) (node (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (lf 15637749927) (lf 99740291233316286277107722) (lf 1080994218401956012)) (node (node (lf 15944596496403) (lf 126455514972206) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 132506252353741) (lf 139104664527069)) (node (node (lf 87421711769739) (lf 131955757547606) (lf 87421711769739) (lf 87421711769739)) (lf 3691405351) (lf 1558296054712582170) (lf 3211577)) (node (lf 53330676293657) (lf 1581215) (lf 958565) (lf 3506539))) (node (node (node (lf 2080514059) (lf 102265185058846) (lf 2080514059) (lf 2080514059)) (lf 90068884478223274941366282) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 47830836371475) (lf 16241279030) (lf 47830836371475) (lf 47830836371475)) (lf 132503030833297) (lf 120410953392339) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 15435874405) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12416524441) (lf 68725987057749) (lf 3178821)) (node (lf 123705863905425) (lf 106115557171361) (lf 62129454243881) (lf 3449251)))) (node (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (lf 1384611) (lf 127008023060679) (lf 130307900137643)) (node (node (lf 792721505079361672) (lf 12886237248) (lf 792721505079361672) (lf 792721505079361672)) (lf 7315267629) (lf 5436465227) (lf 16443662549)) (node (node (lf 84628054252200188107210772) (lf 126456722931776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133603213615283) (lf 14832804051) (lf 3408159)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 8265136760400524181660) (lf 3277139))) (node (node (node (lf 900812294652502150) (lf 117657945423896) (lf 900812294652502150) (lf 900812294652502150)) (lf 1035920284480454790) (lf 15638012103) (lf 139104396091627)) (node (node (lf 82814444134824463330082835) (lf 16241680498) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1360113478899417126) (lf 62128917192721) (lf 16443580601)) (node (node (lf 50029859676187) (lf 123159127523406) (lf 50029859676187) (lf 50029859676187)) (lf 12148170901) (lf 14430027926) (lf 3375405)) (node (lf 53328528793625) (lf 106115557138589) (lf 123709823778976) (lf 3539297))) (node (node (node (lf 9887797121270329483274) (lf 117658213859356) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12416524425) (lf 129207314784459) (lf 1657386792527921232)) (node (node (lf 117108257235091) (lf 138550143057966) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446953) (lf 123709085524113) (lf 139104597410012)) (node (node (lf 102814874558603) (lf 14630559834) (lf 102814874558603) (lf 102814874558603)) (lf 35737953558581) (lf 121510733373595) (lf 3506491)) (node (lf 123705863954589) (lf 105565599940766) (lf 7047274535) (lf 3285391))) (node (node (node (lf 5301854225) (lf 117658348077086) (lf 5301854225) (lf 5301854225)) (lf 102815948431499) (lf 7315529805) (lf 7852679219)) (node (node (lf 87421443301523) (lf 113262180548666) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607889) (lf 133604958691475) (lf 3547567)) (node (node (lf 85835946946058649289785356) (lf 16912449637) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1414163272303001642) (lf 123709890977997) (lf 3293509)) (node (lf 8265006124671624773784) (lf 614467) (lf 132506789404841) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3383707) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 1679561) (lf 132506789159081)) (node (node (lf 5301854215) (lf 128653464518686) (lf 5301854215) (lf 5301854215)) (lf 129204361715851) (lf 14832738507) (lf 134706483716275)) (node (node (lf 118208171532435) (lf 126456320278586) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497287824) (lf 981902380739747986) (lf 3424531)) (node (node (lf 103914386186389) (lf 131957099724906) (lf 103914386186389) (lf 103914386186389)) (lf 12685107371) (lf 139103053766861) (lf 3162443))) (node (node (node (lf 13356032135) (lf 131951059927056) (lf 13356032135) (lf 13356032135)) (lf 1482925) (lf 127007486173319) (lf 129758144315562)) (node (node (lf 7674638256168252833928) (lf 14630469667) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992683) (lf 13960339658) (lf 16980549813)) (node (node (lf 101715094462601) (lf 13825065027) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 16443416725) (lf 3178789)) (node (lf 1288047087694594070) (lf 68723839311917) (lf 1843297) (lf 3359067))) (node (node (node (lf 614411) (lf 131951596797976) (lf 614411) (lf 614411)) (lf 7046766631) (lf 1044949476249747592) (lf 130307900154029)) (node (node (lf 10403111059) (lf 105564793733166) (lf 10403111059) (lf 10403111059)) (lf 96768768688294) (lf 114912858316945) (lf 1900728)) (node (node (lf 32437673615379) (lf 133054732320846) (lf 32437673615379) (lf 32437673615379)) (lf 12685058197) (lf 53332287234073) (lf 3162419)) (node (lf 35736342732825) (lf 139100905971869) (lf 133606435250403) (lf 3178857))) (node (node (node (lf 112710479093899) (lf 131951865233436) (lf 112710479093899) (lf 112710479093899)) (lf 32438747504683) (lf 129206509461643) (lf 132507057856689)) (node (node (lf 1237015) (lf 14362001462) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 8855378520966094717072) (lf 3162371)) (node (node (lf 102815008776331) (lf 138553095848026) (lf 102815008776331) (lf 102815008776331)) (lf 11511025036863824265240) (lf 120410617757850) (lf 3375425)) (node (lf 88521223381137) (lf 1441187618913386528) (lf 127558852821190) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 10939924496) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 1630279) (lf 59930564976683)) (node (node (lf 3288473613) (lf 11677319203) (lf 3288473613) (lf 3288473613)) (lf 8633913990596238000266) (lf 15906513101) (lf 134156727894194)) (node (node (lf 963853893275631750) (lf 138550948364346) (lf 963853893275631750) (lf 963853893275631750)) (lf 63225878454323) (lf 5973385299) (lf 3522841)) (node (node (lf 103914386137229) (lf 138554572243056) (lf 103914386137229) (lf 103914386137229)) (lf 12550824091) (lf 123709890928797) (lf 3359055))) (node (node (node (lf 110510650499207) (lf 86871619387416) (lf 110510650499207) (lf 110510650499207)) (lf 30239724199943) (lf 1035945575462789254) (lf 62129722712141)) (node (node (lf 3422724115) (lf 15435874339) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 53331750412365) (lf 942183)) (node (node (lf 828750302635278484) (lf 15435874371) (lf 828750302635278484) (lf 828750302635278484)) (lf 4094107701) (lf 5973401623) (lf 3309861)) (node (lf 1318945) (lf 106115557187757) (lf 1585320401323032608) (lf 3539291))) (node (node (node (lf 10403029131) (lf 10940022812) (lf 10403029131) (lf 10403029131)) (lf 11879653543) (lf 50033081278475) (lf 139104127393965)) (node (node (lf 14161240211) (lf 119858445107246) (lf 14161240211) (lf 14161240211)) (lf 35737416622097) (lf 132506252353743) (lf 1711436585663037500)) (node (node (lf 50031738740763) (lf 14362124374) (lf 50031738740763) (lf 50031738740763)) (lf 3825655859) (lf 51133398212635) (lf 3408183)) (node (lf 53330676293661) (lf 9298010295745849426076) (lf 827491) (lf 3359083))) (node (node (node (lf 112711552966797) (lf 10940039198) (lf 112711552966797) (lf 112711552966797)) (lf 58827026554891) (lf 1053955576194228362) (lf 132506990739632)) (node (node (lf 47830836387863) (lf 15435874358) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849681) (lf 63228026216531) (lf 3260675)) (node (node (lf 6862900449933387776138) (lf 131956428636256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288604825) (lf 68725987057755) (lf 3506497)) (node (lf 123705863938193) (lf 12953526449) (lf 127008761233574) (lf 3342709)))) (node (node (node (node (lf 188423) (lf 105562780467216) (lf 188423) (lf 188423)) (lf 434217) (lf 118211393167559) (lf 1630361895557480490)) (node (node (lf 114908697043081) (lf 12482723875) (lf 114908697043081) (lf 114908697043081)) (lf 7315234859) (lf 15906480269) (lf 2007157)) (node (node (lf 48932092846103) (lf 119859653066816) (lf 48932092846103) (lf 48932092846103)) (lf 92487031301390908245950482) (lf 5973385237) (lf 3490077)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 139103053717661) (lf 3211601))) (node (node (node (lf 110511187435657) (lf 102264782405656) (lf 110511187435657) (lf 110511187435657)) (lf 127004935774343) (lf 7047094345) (lf 68727060930605)) (node (node (lf 3422773267) (lf 16107044899) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486540) (lf 62127843434513) (lf 843831)) (node (node (lf 17044376608787) (lf 16912449603) (lf 17044376608787) (lf 17044376608787)) (lf 7852236853) (lf 14430126278) (lf 3244331)) (node (lf 53328528793629) (lf 103916399599773) (lf 15101296848) (lf 3473761))) (node (node (node (lf 13624369291) (lf 105563585773596) (lf 13624369291) (lf 13624369291)) (lf 12416589993) (lf 120410416455883) (lf 1135037413930401964)) (node (node (lf 29138736029715) (lf 128654538260526) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 123709085556881) (lf 139104664527037)) (node (node (lf 120407194837147) (lf 133055269191766) (lf 120407194837147) (lf 120407194837147)) (lf 3691405335) (lf 1558295504352788506) (lf 3359035)) (node (lf 53330676293649) (lf 1532079) (lf 1892455) (lf 3539307))) (node (node (node (lf 2080514055) (lf 105563719991326) (lf 2080514055) (lf 2080514055)) (lf 102816082665643) (lf 5436448843) (lf 1990771)) (node (node (lf 30238650327047) (lf 16912449590) (lf 30238650327047) (lf 30238650327047)) (lf 106114751733905) (lf 133605092925651) (lf 3449251)) (node (node (lf 8043618171440365453450) (lf 15704342629) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 864792845361676440) (lf 68725987057741) (lf 3195205)) (node (lf 123708011454617) (lf 106115288670369) (lf 13282128667113555558440) (lf 3187075)))) (node (node (node (node (lf 11208302727) (lf 119856431841296) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 118210990497927) (lf 129207851638955)) (node (node (lf 936836693155217544) (lf 13825064995) (lf 936836693155217544) (lf 936836693155217544)) (lf 7315365933) (lf 1504246261309063238) (lf 16443662517)) (node (node (lf 88520954929301) (lf 128655746220096) (lf 88520954929301) (lf 88520954929301)) (lf 133602810945683) (lf 16443416787) (lf 3440927)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 9298167940976811344028) (lf 3293523))) (node (node (node (lf 1138699) (lf 119856968712216) (lf 1138699) (lf 1138699)) (lf 1035923583015338118) (lf 13490512009) (lf 132507057873101)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 97318524510375) (lf 101553310987325458780586000) (lf 1999080)) (node (node (lf 32437539397651) (lf 13825253454) (lf 32437539397651) (lf 32437539397651)) (lf 16443154611) (lf 53332287348821) (lf 3359023)) (node (lf 35736342749201) (lf 139101174472885) (lf 15101198496) (lf 3162467))) (node (node (node (lf 86321394720907) (lf 119857237147676) (lf 86321394720907) (lf 86321394720907)) (lf 15637881001) (lf 120410282221707) (lf 1657386792527921200)) (node (node (lf 99516339658901) (lf 12482723894) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446929) (lf 132505178546321) (lf 139104597409980)) (node (node (lf 120407060603019) (lf 126458467762266) (lf 120407060603019) (lf 120407060603019)) (lf 35737953558569) (lf 120960977617098) (lf 3522875)) (node (lf 88521357598865) (lf 1581121) (lf 6913024039) (lf 3375473))) (node (node (node (lf 5301985297) (lf 119857371365406) (lf 5301985297) (lf 5301985297)) (lf 129205167038635) (lf 5436448781) (lf 64329148424243)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (lf 7084346957107568115856) (lf 133605361377491) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 128658296356966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001626) (lf 139103322218715) (lf 3342661)) (node (lf 8265006124671624773776) (lf 680003) (lf 15638257865) (lf 3416479))))) (node (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (lf 811043) (lf 1745097) (lf 15638012073)) (node (node (lf 5301985311) (lf 131951999451166) (lf 5301985311) (lf 5301985311)) (lf 129205167022219) (lf 15906480331) (lf 134706483585203)) (node (node (lf 118208171532423) (lf 128655343566906) (lf 118208171532423) (lf 118208171532423)) (lf 8855301943827363070096) (lf 1089988771796639890) (lf 3277077)) (node (node (lf 121506572230805) (lf 133056611369066) (lf 121506572230805) (lf 121506572230805)) (lf 12685107355) (lf 121510733389981) (lf 3244363))) (node (node (node (lf 891803995751907463) (lf 133050571571216) (lf 891803995751907463) (lf 891803995751907463)) (lf 98967590600866) (lf 127008023044231) (lf 129207784521898)) (node (node (lf 1204243) (lf 14631067738) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 13960339654) (lf 16443416757)) (node (node (lf 101715094446217) (lf 14362001475) (lf 101715094446217) (lf 101715094446217)) (lf 3825639475) (lf 1098999269653364884) (lf 3195173)) (node (lf 10805829783) (lf 68723839311901) (lf 53332287299617) (lf 3391835))) (node (node (node (lf 2885902347) (lf 133051108442136) (lf 2885902347) (lf 2885902347)) (lf 3825606697) (lf 1663051) (lf 139104396091597)) (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 123709085573321) (lf 16376463544)) (node (node (lf 50029859659795) (lf 138552290541646) (lf 50029859659795) (lf 50029859659795)) (lf 16443220149) (lf 12691760790363645214744) (lf 3309875)) (node (lf 53328528777241) (lf 139100905906333) (lf 128658297348258) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 133051376877596) (lf 95118293082253) (lf 95118293082253)) (lf 58827026571307) (lf 129207314768011) (lf 132507057660081)) (node (node (lf 17044108140563) (lf 14630469686) (lf 17044108140563) (lf 17044108140563)) (lf 97318524493969) (lf 8855446076609772716176) (lf 3187075)) (node (node (lf 120407194820747) (lf 15033213024) (lf 120407194820747) (lf 120407194820747)) (lf 106115288703129) (lf 1810525) (lf 3408193)) (node (lf 106113677893785) (lf 1441187618644951072) (lf 127558852821158) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 95667175669776) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 47834058006599) (lf 1630362445917470794)) (node (node (lf 3288604689) (lf 11678277678) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 14027432077) (lf 134156727763122)) (node (node (lf 963857191877664902) (lf 12885450816) (lf 963857191877664902) (lf 963857191877664902)) (lf 32439284424723) (lf 7852433491) (lf 3244315)) (node (node (lf 121506572181645) (lf 138554706460786) (lf 121506572181645) (lf 121506572181645)) (lf 846779546229620890) (lf 139103322218701) (lf 3408207))) (node (node (node (lf 92919001325703) (lf 10939990040) (lf 92919001325703) (lf 92919001325703)) (lf 56628540203047) (lf 1646665) (lf 68726792478797)) (node (node (lf 5570207763) (lf 15436374118) (lf 5570207763) (lf 5570207763)) (lf 12684992653) (lf 53331750412361) (lf 942167)) (node (node (lf 828750302635278472) (lf 15704342595) (lf 828750302635278472) (lf 828750302635278472)) (lf 3825639445) (lf 5839151127) (lf 3326245)) (node (lf 18144022470681) (lf 106115557187741) (lf 1585320401054597152) (lf 3318163))) (node (node (node (lf 11476770955) (lf 95667980976156) (lf 11476770955) (lf 11476770955)) (lf 12416524455) (lf 99739700883462732043010058) (lf 1135039063399416012)) (node (node (lf 14161436819) (lf 123156980039726) (lf 14161436819) (lf 14161436819)) (lf 62126769446959) (lf 123709085573265) (lf 1711436585662906428)) (node (node (lf 85231410240267290920763402) (lf 126458199326806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 3825655847) (lf 1558296054712647754) (lf 3424567)) (node (lf 35736342700049) (lf 1581243) (lf 860261) (lf 3391851))) (node (node (node (lf 918828891648401546) (lf 95668115193886) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831861259) (lf 1053962173263995018) (lf 132506990543024)) (node (node (lf 47832447000599) (lf 15704342582) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 63228026183699) (lf 3293443)) (node (node (lf 8043492070650799079562) (lf 133055940280416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12953526441) (lf 53332555816989) (lf 3522881)) (node (lf 123708011454621) (lf 12953526433) (lf 1908841) (lf 3211639)))) (node (node (node (node (lf 319495) (lf 9664225296) (lf 319495) (lf 319495)) (lf 434221) (lf 127007486189767) (lf 130307900334283)) (node (node (lf 114910844559501) (lf 12483584058) (lf 114910844559501) (lf 114910844559501)) (lf 4094042157) (lf 8707854109071898132620) (lf 13724904574675183108148)) (node (node (lf 48932092846101) (lf 123158187999296) (lf 48932092846101) (lf 48932092846101)) (lf 92487031319405306755432466) (lf 7852499029) (lf 3522845)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 139103053652125) (lf 3342673))) (node (node (node (lf 110512261243017) (lf 105563317338136) (lf 110512261243017) (lf 110512261243017)) (lf 127005338427527) (lf 7047159881) (lf 110016382146554406048989228)) (node (node (lf 5570256915) (lf 16107462768) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 62128917192781) (lf 712759)) (node (node (lf 17044376608779) (lf 117661569302606) (lf 17044376608779) (lf 17044376608779)) (lf 12416622771) (lf 118211594469526) (lf 3309867)) (node (lf 18144022437905) (lf 139100906021037) (lf 123709823778976) (lf 3490145))) (node (node (node (lf 13624500363) (lf 10469531676) (lf 13624500363) (lf 13624500363)) (lf 11879653513) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 10182981059645284720658) (lf 131953073193006) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62125695672337) (lf 132505178579089) (lf 139104664395965)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 11437233557518980268054) (lf 121510733439179) (lf 3391803)) (node (lf 88521357631641) (lf 1532063) (lf 7047274595) (lf 3244397))) (node (node (node (lf 5301739527) (lf 10603749406) (lf 5301739527) (lf 5301739527)) (lf 96218878664843) (lf 6241755211) (lf 7852679267)) (node (node (lf 47832447049751) (lf 105565599039546) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 118211795902611) (lf 3482023)) (node (node (lf 8043618172539877081226) (lf 16107044965) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1531963) (lf 68725987057693) (lf 3227973)) (node (lf 123708011454609) (lf 869298094524989600) (lf 16175145191) (lf 3219847)))) (node (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 1482915) (lf 127007083520135) (lf 129758144512202)) (node (node (lf 936845489248239752) (lf 13825761358) (lf 936845489248239752) (lf 936845489248239752)) (lf 7315234829) (lf 114912858300615) (lf 139104664576213)) (node (node (lf 84122774184073) (lf 131954281152576) (lf 84122774184073) (lf 84122774184073)) (lf 133603213598867) (lf 14295916693) (lf 3473695)) (node (lf 8117414157133615890572) (lf 68723570860077) (lf 9298167940976811278492) (lf 3359063))) (node (node (node (lf 106507) (lf 123155503644696) (lf 106507) (lf 106507)) (lf 1384489) (lf 15638077641) (lf 132507057873069)) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 101553901283135817486237712) (lf 16376463544)) (node (node (lf 50029725442067) (lf 126457662455886) (lf 50029725442067) (lf 50029725442067)) (lf 12685090997) (lf 53332287348809) (lf 3408175)) (node (lf 53328528793617) (lf 106115557073053) (lf 123709823778976) (lf 3195235))) (node (node (node (lf 95117487743115) (lf 123155772080156) (lf 95117487743115) (lf 95117487743115)) (lf 15637749897) (lf 129206375243915) (lf 1657386792527724592)) (node (node (lf 117108525703317) (lf 12885426230) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 132506252353681) (lf 139104597278908)) (node (node (lf 120409073885339) (lf 128657491050586) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 990912328639266970) (lf 3277117)) (node (lf 123705863954585) (lf 35738221944865) (lf 128108608643271) (lf 3408241))) (node (node (node (lf 3154370571) (lf 123155906297886) (lf 3154370571) (lf 3154370571)) (lf 129204227498123) (lf 7315628109) (lf 7718330419)) (node (node (lf 87421443301511) (lf 119859250413626) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497320616) (lf 120410953375891) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 131956831289446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272302936090) (lf 123709890977949) (lf 3162439)) (node (lf 8265006124671624741008) (lf 811075) (lf 15638257833) (lf 3473789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23124c8c4fd0a69 0x20524c9c2d105ba 0x264e4c9880f059e 0x12924cac4b10939) (w 0x10e425249978956 0x201438c49998952 0x6944cec7651337 0x26864028764933f)) (q (w 0x12924d1c14d0349 0x1bec3b749a5898a 0x269e0a689008edf 0x1cf24d4c5c50bc9) (w 0x7042d749ab900a 0x26be4cd87b0935b 0x1ec44d8c8050ea9 0x25fc25d88209367))) (q (q (w 0x1dec3d7872c936b 0x1cf24dbc4030432 0x11842ae473d9342 0x26ee29984a89373) (w 0x129a4dec4230951 0x20143ee49bf8906 0x1314265840a9383 0x271622c840a9387)) (q (w 0x1f5a391c6fb0e45 0x100c31c87770fe2 0x1f5e341861e8c73 0x12824e3c2cf07cd) (w 0x40c29d49c99386 0x7040de881e9397 0x83418f8012939b 0x274626784a6939f)))) (q (q (q (w 0x1c943a2c7f50e89 0xf824e9c219062a 0xaec39e89d58732 0x276621c853a93af) (w 0x1b724edc3370641 0x1d924eec2a5054e 0xf8c1bd89df9362 0x19aa4f0c1c10732)) (q (w 0x1a6434749e38c76 0x248c1d7890c93cb 0xf0c1dc88f6875f 0x1ff43d943af875e) (w 0x13342de49e78ff6 0xf4c1e8886e93d3 0x27b6451801293d7 0x222a4f7c6fd0ff1))) (q (q (w 0x1eda4f8c8750786 0x27d63b689f38f72 0x27e61f289f78b5a 0x16f23c8c7e30f21) (w 0x1bd43a749fb89b2 0x1d3e4d785ac8deb 0x27f63fd87fd0ecd 0x57400949ff87ca)) (q (w 0x20143d24a0182b2 0x1d6a502c7b11407 0x1ff43ab4a078df2 0x1eaa505c71b1413) (w 0x280447f4a07940e 0x229c0094a0d912e 0x57c0ab815b114f 0x280c3fc4a0d941a))))) (q (q (q (q (w 0x284645f8012941f 0x4a44dc89b0025 0x225c00948ab9156 0x1c1c3ed872a912f) (w 0x102a06bc0d70432 0x163c2c58707898e 0x1282509c5b90b7a 0x15ec3834a158842)) (q (w 0x163c2c5840a8e0f 0x28664fa83e4942f 0x5c23a0c6f70e81 0x102a0b8c173001a) (w 0x20143a541738982 0x286e184837c8e97 0x1c623cfc8050f3d 0x31408847199382))) (q (q (w 0x287e35b88de943b 0x1adc43d4a219226 0x224c0094a2390e2 0x1d0e37d87429127) (w 0x102a512c6b711e9 0x1e7c3d84a278b0a 0x1fee3fe87fa8f3f 0x23d237cc6f90e41)) (q (w 0x89a390c8e31426 0x1dcc20148a39146 0x22fe45f82269427 0x1bce10c86f30e5d) (w 0x1b02397c0c90ac1 0xa0c3124a298d32 0x1d36504874c8507 0x1e32515c6990d19)))) (q (q (q (w 0x171431049ef93de 0x28be402878c945b 0x1ff43d34a318f62 0x28d621084a69467) (w 0x1af251bc415094d 0x17dc4a74a398d32 0xd643604a3b92a6 0x28fe22f8058947b)) (q (w 0x21a2520c4630ab9 0x242a521c399072e 0x236a522c867072e 0x4a523c84f074e) (w 0x227c0094a49911e 0x9e43228622913f 0x13dc29c4a4b88ae 0x9341298670949b))) (q (q (w 0x220c09c8860949f 0x1bdc3f04a51920a 0x15431285ca94a7 0x25c42b8895894ab) (w 0xac43124a5790be 0x123432b4a59854a 0x101c20484e694b7 0x297e40287cc94bb)) (q (w 0xdfa530c425094d 0xf9a531c3a104d6 0x13c04d4a65859a 0x1f364e087cc94cf) (w 0x19b2534c6110cba 0x108c2534a6b8c52 0x29be279853694db 0xf8a538c25505f9)))))) (q (q (q (q (q (w 0x297c3fc4a7393fa 0x29de12e844494eb 0x29e608381050025 0xdf253dc76507c5) (w 0x29fe1f18a7d93be 0x1c94540c7f50dc9 0x9b4541c219000a 0x1b940024a8584ce)) (q (w 0x10e421646e58dce 0x2a1e3fd87de8dcf 0x1b32544c023094d 0x58c4554a8b8d2a) (w 0x12a437384a4951b 0x1d5c3fe873e8dcf 0x2a3e28d85a28eaf 0x102a548c9df06fd))) (q (q (w 0x1bec3ae4a938992 0x1d7631486d08df7 0x172254ac4611379 0x26c43fc45c9841e) (w 0x2a6623284a8952f 0x1e3254dc4610951 0x1bdc3b5478d9382 0x27061f386f78fc2)) (q (w 0x289a54ec63b0db5 0x2a7e2ae8a278b02 0x207a550c0fd0a6d 0x5a42b04aa380f2) (w 0x2a9e3f187d0954b 0xd1c36d4aa98eb2 0xc441be4aab8dc2 0x2abe1358612955b)))) (q (q (q (w 0x2aa63098aa906fd 0x26a3e7c7fd0f9d 0x1fd43cc4ab185ea 0x1fd43c247998ee6) (w 0x100c22787730f0b 0x1c1e2bc87069567 0x159255ac4cd0b69 0x1a8c36f4ab788c2)) (q (w 0x235c16688249573 0x1b4255dc2b7059e 0x29d43684abd8c56 0x2afe2f786bc94eb) (w 0x131c560c417094d 0x2b1620a853a9587 0x146c2da849f0a75 0x2b1e56285390816))) (q (q (w 0x197a564c4fd0ac9 0x10842544acb8c56 0x2b3e20a840a959b 0x2152568c57b0815) (w 0x10542504ad38742 0x2b5e21f85b495ab 0x120c56cc4390815 0x102a56dc5b50a76)) (q (w 0xd0c3554add8a36 0xf2256fc6bd0d8a 0x15e45684ae18672 0xc14110830295a3) (w 0xc160d385bc8607 0x1292571c1a70b71 0x1a5435e4ae580aa 0xcdc1ba4ae78bde))))) (q (q (q (q (w 0x1b0412e860895d3 0x146c5714aeb8d7a 0x5ce263817295db 0x1b42417c82f0025) (w 0x1dca37ec6fd0ff2 0x2a0620180051502 0x2bbe185830f1505 0x2bc603183bf0329)) (q (w 0x2bce29c851b0b71 0x102a10dc21b0025 0x10fc2054af589b2 0x16f424585b895ef) (w 0x2bee1c886e095f3 0x167a50cca190b55 0x16ba2cec59d0812 0x1ee43f2459f8976))) (q (q (w 0x2bfe27e853895fb 0x1584580c5210d15 0x181c35e4b0389f2 0x1af412e86c0960b) (w 0x2c2603c8810960f 0x124c04f4b0b9182 0x12142b04b0d8916 0x3b40d24b0f8aca)) (q (w 0x2c4e3fe871a9623 0x1126224844d1501 0x113621f84390bd5 0xdfa58ac5c50d15) (w 0x4e45888b179416 0x157402a846c9623 0xe9c1f14b198ac2 0x16e40f684e49637)))) (q (q (q (w 0x2c7620484070b6a 0x1e9258fc4910ca9 0x149a37ec54f0dfa 0xbdc3364b218a66) (w 0x2c96315860e9647 0x2c9e00f843d0075 0x1e9a594c5f70ce1 0x154c4d187a79626)) (q (w 0x134c57a4b13829a 0x112c09d855295eb 0x19ac1568b1e9657 0x1f8c3d44b2d8ce2) (w 0x16ba3e8c7d10fc7 0x4e40d24b2f935e 0x201c0d8882a9663 0x2cd62b685529667))) (q (q (w 0x16aa59bc4470949 0xf9a59cc551140a 0x190430f4b3b9326 0x1ede57e87b6967b) (w 0x155257ec4fd1199 0x12723f0c7e10fc6 0x2cbc0d247e39462 0x2cbe258865a9463)) (q (w 0x100a59fc1bb1061 0xac094477d8efa 0x2d0e35a88c09683 0x27f43684b4591a6) (w 0x2d264f588c4968f 0x1af25a5c4cd0949 0xe644614b4d8cc6 0x1acc4694b4f918a))))))) (q (q (q (q (q (q (w 0x2d4e14389ce96a3 0x16f25aac571109d 0x341444b5783e6 0x1ec4374b598642) (w 0xdf454b86d096b7 0x4c0b588c30742 0x213c09983090196 0x692500c88f1402)) (q (w 0xf5c43749af935e 0x1eec3b78b1a96bb 0x1d463b8875096bf 0x14e25b0c4cd094d) (w 0x12825b1c5350046 0xf5c5a74b658956 0xdf25a7c86f13d6 0x2d444654b678742))) (q (q (w 0x1e363c6865a96a3 0x1a2a5b4c1ad0b75 0x2d142e28b6b8d36 0x2d8c215853496db) (w 0xb1c050880e96df 0x197a047c08f035a 0x2d4c5ac4b718962 0x17fc2f285e7004a)) (q (w 0x1a4c313833d044e 0x19145a285c50d16 0x223c5b6840b090e 0x2dce50285ac96b3) (w 0x12445bac48d0b69 0x1dca5bcc40b16ef 0x1dce20187bd0fea 0x232c5bdc6b71181)))) (q (q (q (w 0x179c12786c496fb 0xe2c4ed4b7f8bfe 0x89c34e868d0d82 0x1914313888f16fe) (w 0x13d4280840b090e 0x2d142e28b591196 0x1ddc2014b5996f6 0x196c54386ca8eef)) (q (w 0x179c01284289703 0x17b25c2c5e51707 0x17dc35e4b87884a 0x2e2e23284a49713) (w 0x2d3a5c6c4ab166d 0xdec1c08b4f829a 0x2e4634c86da971f 0x3f459fcb3f10dd))) (q (q (w 0x29e6447801314f2 0x2d260df81d51691 0xe025c9c4570949 0x291c4624b95829a) (w 0x16f42c88b9783c6 0x76c5cb4b998b6a 0x2e5e5cc848b0b72 0x203a5ccc6950d9d)) (q (w 0x5342a94b9b83da 0x12d45cd85be973b 0x1dec2014b9b8956 0x2e7e0f18af88ef7) (w 0x12925d0c6f707c9 0x2e9622b8ba38986 0x230a3ccc7990805 0xc24131838b171e))))) (q (q (q (q (w 0x2e9e3dc87aa971f 0x230a5d4c16b0ac9 0x26843d24b5d96ba 0x2d724d0c3e30f4b) (w 0x149a5aec13b0286 0x160436d4bab81be 0x2d7e5af85aa8b03 0x188430f805708d5)) (q (w 0x1a7c2c586da975b 0x2ec6223861e975f 0xe261c482a50511 0x2ece24284830b69) (w 0x187c5b58bb58816 0x2ede5ac8b450b8a 0x1eac3678b4f1669 0x1d6c40287b90ff2))) (q (q (w 0xe2c5c788c30eaa 0x108429a47558ada 0x1d563aa88da8f57 0x1d52402ca970d9d) (w 0x116c24288cd0dc2 0x2edc4678b6d0816 0xe24223868b0d2a 0x1714349861f00ae)) (q (w 0x223c5ac8b45145a 0x1d562fb866a8713 0x223e46281f7101d 0x171a461c35f07cd) (w 0x83419145c7841e 0x8e610482388647 0x172a11ec2090479 0x82c14445cb841e)))) (q (q (q (w 0xa36105828c8513 0x8ea145c20b0515 0x834190423b8412 0x276e10689da8643) (w 0x104a139c20304e5 0xfec229441387f2 0x11461fd845088a7 0x17d2227c3fb089d)) (q (w 0x174c34b45f58b9e 0xc5e10283168d2f 0x18da18ac2050629 0xff427846378ba2) (w 0x9c6101827089e3 0x170a100c2010461 0x3f45264207840e 0x170e10289d28463))) (q (q (w 0x29524e9c58d1639 0x80c5424a4d841e 0x11261fd844894ab 0x12377c6ef0009) (w 0x1ba400246f18de2 0x1bae37580048dd3 0x2ea002c6ed0009 0x1c9410c40bb8e0a)) (q (w 0x1c1639382188ddb 0x862392c7290431 0x1cb410c47278e56 0xa8639d82a08433) (w 0x100a394c7750805 0x1fbc35c44038ef2 0x1c4e3fe87128d73 0x2ea385c7f30e15)))))) (q (q (q (q (q (w 0x1ee438a40bb8fe6 0x1c363b8870c8e2b 0x1ef238bc7710e2d 0x1fd43bf472b8fea) (w 0x1cc63fa87308e5b 0x1ba239dc7f70f7d 0x1fdc38246e98fee 0x1ca63fb87288e0b)) (q (w 0x1c92375c7f10dd5 0x1fc43bb47258fe2 0x163ed80048ee3 0x100a393c7db0e4d) (w 0x1ebc38044038fb6 0x1dd63d787888e03 0x1e8a3bbc7af0f39 0x1ebc37747798f5e))) (q (q (w 0x1dee3d7877a8ddf 0x1ce237fc7630dfd 0x1d8c3a447398ec6 0x1d863b187608e93) (w 0x4a378c7630de1 0x87c00942098412 0x83e1078012843f 0x4a105c20b0025)) (q (w 0x874009420d841a 0x1d8e4368012843b 0x4a3bfc8af0025 0x22dc00947899176) (w 0x1e8e42680128f3b 0x4a3d7c8b30025 0x2c1134013901a 0x3e00782268017)))) (q (q (q (w 0x81a008c011044d 0x2932103c5cd07fe 0x6bc588422780a6 0x1b041c589da8b9b) (w 0x102c27d851d0d1a 0x187c1c48a2d1766 0x1ee65a28b590b8a 0xdf23deca330f1d)) (q (w 0x50c5b347bf9412 0x3c005820c8fb7 0x1fc622c84a48fdf 0x12923f9c5670b75) (w 0x1fde2da87f5890a 0x1a32260c8c90982 0x19ba3fec505019e 0x1ec4f5480d8922))) (q (q (w 0x21b63b783e4909b 0x197a1bcc3790c25 0xdf2457c3e50dee 0x4e41be48b38732) (w 0x129245dc397116f 0x1efc38d4a4d88aa 0x2a1628d8b008f7f 0x2c06346851d0d25)) (q (w 0x14d4588c5df0d79 0x2a145bd88cb163b 0x4225a7c51b0a42 0x14e45b1811d15c6) (w 0x149c5be80c10b72 0x102c5a7869b0d1e 0xab432a4b4f968a 0x15525b3c66b0ce2))))) (q (q (q (q (w 0x13d45be4b6d8f4e 0x194a5a7c40b169e 0x1bca5c7c6df0562 0x283c2a94bb3874a) (w 0xe842b881430da2 0x2ee634d8b88976f 0x103e208840f1501 0x1eaa208c3991741)) (q (w 0x15c45954ba189ea 0x2ef65538b249777 0x12d45dfca530cbd 0x1b4440789930ffe) (w 0x1b245cf8b9703c2 0x76c5aa8b9795f2 0x223a5aacb5b15f2 0x1fe4368807b074e))) (q (q (w 0x2e5c4378b2b1406 0x213c2b38af90c56 0x21b43d6488f8b22 0x2d744628553148e) (w 0x235c33782c707e2 0x1644245884f111e 0x112c36485670922 0x2d52436caf9035a)) (q (w 0x134c40788d70c56 0x21b643685b509aa 0x223e52f85c10c1d 0x1ee446a886d169d) (w 0x21b65a383e48f73 0x13065a787b90981 0x2c923dccb9b109d 0x17043494b558b82)))) (q (q (q (w 0x81c37887c296b7 0x2e5e54386cc96bb 0x3c008800b1491 0x2f06274868e9737) (w 0x13a45ad4bc38612 0x2dd45c84b5b8612 0x2d3c26088db0b1e 0x2dd62fb8b2c8983)) (q (w 0x19c431482c710d9 0x1572436c5f70cd6 0x15ec2da84fd0906 0x13044668b7d178b) (w 0x1fec36744c1969e 0x11262778448969f 0xf8a5e3c40d0939 0x283c2a84bc98ede))) (q (q (w 0x1b2c4f7849c9797 0x1c6a4f7c62b0896 0x1bf25e6c3a1169e 0x23025e7c62b0896) (w 0x1e942a84bd18d62 0x2f465e888d897a7 0x1e9c2a84bd58982 0x1b44314866e97af)) (q (w 0x2f2c3674bd9858e 0xe845edc1431797 0x1f6c33e855097bb 0x26741f1467d8d9e) (w 0xe9c4ff86ce97bf 0x2f1e5e3853493ff 0x189c5f0c2a70cad 0x14ea5f2c61f17c7)))))))) (q (q (q (q (q (q (q (w 0x1dec3ec4be781ca 0x1f6614e86378c6e 0x14e45b180c51491 0x2fa62ae856100aa) (w 0x15c45ee4beb89e6 0x59c0b18a4897bb 0x2fb63fd86cc82c7 0x1f6a5f7c62b0cb5)) (q (w 0x15c43408679100a 0x1a0637d87da8cf3 0x1a8c5c7cb8f0db5 0x111c099856297e3) (w 0x2fd635186da97e7 0x2f925fbc6af1195 0x1a543604be588c2 0x2e025fdc35917f3))) (q (q (w 0x50c33e4bfd8d2a 0x1bdc330467d8ae2 0x1982600c3e717ff 0x15c42a84c0395ce) (w 0xd1c3704c058276 0x66c05f80e0980f 0x13a429a4c09833e 0x26542a78c0b881a)) (q (w 0x1ec4606ca2f1406 0x3046242861e981f 0x13c2609c1cd1431 0x6420947998f32) (w 0x305e0808538982b 0x30662ca85970815 0x13a430f84470a9d 0x2eaa60dc3890b8a)))) (q (q (q (w 0x4ba60ec69f09ea 0x98c5164c1f84be 0x308e0e983e29843 0x14ec29a80c90a11) (w 0x1792613c41b184b 0x309a614c41b0bf2 0x13a42a84c27880e 0x30b620d85e49857)) (q (w 0x13c2617c41b0a75 0x10e43354c31816e 0x10fc3364c338876 0x40429d4c358cde) (w 0x13c43bb87c0986f 0x153c30780b7040e 0x1fe45018a5f166a 0xf9c46247778d96))) (q (q (w 0x153a61cc2c705f6 0x1272618cb351862 0x30e44074c15982a 0x12ac2d384b30cde) (w 0x1ea43b78791182a 0x1e043cd8c310f5a 0x1ddc31787290806 0x100e22588c711a2)) (q (w 0x272a2d3c2c707cd 0xbec33848d1884e 0x6405b8b5c9863 0x154c2a7860f0082) (w 0x13c42008c1496bb 0x14374879b0f02 0x153c0208019016e 0x28bc501849d0aa6))))) (q (q (q (q (w 0x6aa002c5a90f62 0x171430f40198202 0x1a7c27a868a8803 0x30ee350868c9873) (w 0x57461ec4670ac5 0x102c27c8388987f 0x18f422d861e9883 0x13fc0ae8a489887)) (q (w 0x3a622c55d0ac6 0x1142294c478776 0x40c59f4453893a 0x2fa253cca79020e) (w 0x1bcc3e54b3f89fa 0x310622d8c4097d3 0xe24624c41b0a69 0x313615282889897))) (q (q (w 0x195a627c15d1591 0x189c5ac82a7080a 0x179a628c5c50802 0x304a629c5ed0876) (w 0x12145d64c13872e 0x14ea62ac5c50802 0x30cc29a4c57884e 0x31663a781a49867)) (q (w 0x1a32619c63b1865 0x141a62dc6a10636 0x286a283c563019a 0x31762b0868f0266) (w 0x317e235800d0a09 0x2f52630c6330cb5 0x3092631c5b509b2 0x2d9a632c4070872)))) (q (q (q (w 0x158a633c4050bf2 0x2f40714c69888e 0x692635c12f0262 0x1bcc3f64bd797ae) (w 0x29ae1638a6a98db 0x31be2c385830815 0x187c313849117c1 0xd6434a86be97c3)) (q (w 0x1dbc3fd83e30d9e 0x12ac2d687bb0f66 0x1cd4139486d90da 0x41c62b47258e4a) (w 0x21b62fb886c8e6b 0x114e22987851425 0xe842d689e70da1 0x9411c47858aee))) (q (q (w 0x235a638c5e70bca 0x31ce25584b116ea 0x31c263ac35907cd 0x18f430f4c7796fe) (w 0x31ee300840a98f3 0x30b263ec5fd0bc9 0x1dbc63a4c2d8bfa 0x31fe2908ade98eb)) (q (w 0x2b7a640c5f71712 0x19aa641c4070c02 0x2fec1f14c858c7a 0x2f1a643c3990d9e) (w 0x2e6a5e3c4470aae 0x141c2ae4c8984aa 0x190c52c86e08a0f 0x1b84320840a9917)))))) (q (q (q (q (q (w 0x323e1b886c4991b 0xf8a648c5f718ed 0x1f242fa4c938732 0x325e0ac8560992b) (w 0x311422e8a4909fe 0x32661cc83e49493 0x8464dc24f0471 0x1b142f4c53b0bd2)) (q (w 0x2cf622d8b3c993b 0x327e203843f15bd 0x196a650c5ef0bc9 0x1ed452986cb15ce) (w 0x1b82651c7b30ff6 0x1b12652c643078e 0x18ec301866d04aa 0x32a615182fc994f))) (q (q (w 0x1982655c40717a9 0x2cec46244118822 0x32b665185ac9677 0x32be1e283c71735) (w 0x1ee2658c64d0dc1 0x11223dcc5670ae2 0xe6450c444989d6 0x32d60d6809c9967)) (q (w 0x15bc4278caf0dbd 0x2bd46424cb78ace 0x198404785ac990b 0x12242418a530f66) (w 0x12c45d687a91466 0x235c6288b591836 0x12642e285f70bfa 0x17bc46d856d0a92)))) (q (q (q (w 0x306e21d8534811f 0x23c5a243898712 0x29cc367408f97a2 0x32e62e28c7694e7) (w 0x230435a8cbb91a6 0xe22047cbd1011e 0x3104628438989fa 0x1acc46985f70bfa)) (q (w 0x2d12620c3891196 0x1a4a625c4fd1896 0x1acc65d4c518a06 0x31046258cbb9196) (w 0x2f44467808f119a 0x2d6462a8b90811f 0x152435e8b450bfa 0x2e42620c6990932))) (q (q (w 0x32f65ac8c4b944e 0x1af41c485fd16a1 0x1a6462088cd197a 0x1afa047cbd1011e) (w 0x16ac34e87bb18ea 0xbcc17c81d31736 0x30c433888c5058e 0x12c425988d7101e)) (q (w 0x223446380050956 0x26821c4cbd10cea 0xbcc33949a18732 0xe644364c318c96) (w 0x31d615886de9883 0x196c65ecc0d0fb9 0x15b422584b10c56 0x235c2fb8b44997f))))) (q (q (q (q (w 0x17bc46a8cbf1983 0x280c286854e9987 0x17642d487f90eee 0x32fc4f78ca30d96) (w 0x15b422584b10c56 0x192c5cd4cbf8a52 0x20c45b3866b06e6 0x231c00283890956)) (q (w 0x112c5e88675111a 0x1646d856d11aa 0x150c3bb86290805 0x112c5e886750a8a) (w 0x29ac30743898ada 0x1ec43b78a5f07ce 0x30c440744038f76 0x16b425584b316ce))) (q (q (w 0x305c43781c10806 0x2e6c46285c10d06 0x20c41b9837118e2 0x112c46980050712) (w 0xd6434e85290ada 0x1a5465f88d70d8a 0x235446d8cc30d7a 0x2df45a18bd10cea)) (q (w 0xf040e688c4800b 0xcfc6578b9b109e 0x1f744478a848713 0x18a4248865b0816) (w 0x16b41c486df0dba 0x1ad446985fd181e 0x1b0422584b11182 0x1a6435e85ef160e)))) (q (q (q (w 0xe445e4438997a2 0x23541c48cc08807 0x2f4400286990d7a 0x1a645838cb716fa) (w 0x23c4678bd1000a 0x32c1c68320800b 0x3ac0d24389866e 0x1244243855c8eef)) (q (w 0x1dce3b98206911f 0x1f4a535c15d032d 0x18ac5fe4b4393e6 0x17dc2ef88d70d16) (w 0x17bc21d8b6f18e6 0x159c46d88d50932 0x6d44374bfd8a6a 0x2b240ae8163109e))) (q (q (w 0x29e43fc8a2f178e 0x328c34a85ad0d96 0x2d8c59f85670d7a 0x18ac25884fd0a72) (w 0x122c205416391b6 0x2d1420d8b7510df 0x58c46b86bd0d36 0x2cfc27e853517fa)) (q (w 0x58e5e88b7d11aa 0x2cfc27e8c1b144d 0x58c34c86bd16fa 0x2f440478005119a) (w 0x12c45f74005919e 0x1a7418d868e811f 0x29e62748b6e82c7 0x32225fec0670135))))))) (q (q (q (q (q (q (w 0x303e33586710c7e 0x2e4436e83b90b35 0x192436e4c1b8d32 0x102c3238b909863) (w 0x1ff63fe868a98e7 0x1304644c5fd1689 0x30b2651cbd1000a 0x13045a28caf8b8a)) (q (w 0x32ec0028bd1197f 0x297c5ae4cbb97a2 0x1b2c2ec87f91406 0x18ac22589ef1702) (w 0x22344638cbb11aa 0x1af434a88db0cea 0x17664668bd11946 0x22364628a4714e5))) (q (q (w 0x1a4a462ccbf16f9 0x106c2b285c71402 0x2cfc4c88bc716c6 0x6b453949ef89fa) (w 0x28bc4f78b7c9403 0x235431586cb0ff2 0x1af434a88db118a 0x17645e884c11946)) (q (w 0x7dc44645d9800a 0x203c2de81ad03da 0x236c2ec84ab096a 0x1b141ac86bd0d2a) (w 0x2cea2ecc0051946 0x2d9a446c1ad03de 0x1af4362869d181e 0x176446b8af50c02)))) (q (q (q (w 0x2f4426084051956 0x2b5c26045d9800a 0x2232462c00517a2 0x22362da85b909b6) (w 0x17642b388c51975 0x1dac4c98bbe93df 0x16e444684db03de 0x27bc46a862b0b6a)) (q (w 0x1ee446286c506b2 0x13042b8884f0ace 0x236c4668bd1000a 0x2cfc5be47b98bb2) (w 0x159c63188d70f72 0x17660028bd10bb2 0x130434c8c890d79 0x162ec800517a2))) (q (q (w 0x19f22ecc0070211 0x2e4c205467d8742 0x223623084a48f73 0x2aca462c4210bc9) (w 0x115428348d58096 0x235e22b840a8a0f 0x26da4f7c2a70511 0x1a8c57542418482)) (q (w 0x111c25449b7880e 0x2b5e28e840a948f 0x1b7259dca470a9d 0x14744dc4b5d8c86) (w 0x2fc42054bc78a42 0x141e204850697e3 0x2d32607c43f0d79 0x2fd42054bc7978e))))) (q (q (q (q (w 0x1edc32f4bf5944e 0x3226637856298c7 0x328e20384151849 0x31e265dc4170941) (w 0x101c2cd4c7988ae 0xb5416d86f2997f 0x1dec3f586968de7 0x1ec45018b3a8fd7)) (q (w 0x13a457e84211677 0x2e842054afd8f56 0x28d440784c50996 0x28d425585ad1692) (w 0x2d266368696901f 0xcd619a85130fd5 0x2daa636c43b0941 0xcd43654cc189ea))) (q (q (w 0x5a42b243358da2 0x2bf44074cc38a06 0x2f4446780051192 0x203e5bd88cb168a) (w 0x102c4d2c4571349 0x2d16243866a95fb 0x12825bdc4870949 0x130c5494cc588ae)) (q (w 0x13243008b669527 0x132456a4cc78816 0x3326280853895ab 0x19c2665c5f71971) (w 0xce41904ccd84aa 0x2d165a28b66999f 0x334616982d90b85 0x2932669c48515b9)))) (q (q (q (w 0x17f435e4a4d8986 0x335e184868c99ab 0x336632d87b70b5d 0x311266dc5f71189) (w 0x102a622c461137a 0x17b421f80211492 0x23145f58a350a76 0x172c35688d30842)) (q (w 0x15dc4278567188a 0x203c46d856d119a 0x236400288c9119e 0x2cfa427c8d917ee) (w 0x233442788d38ace 0x233c40788db0ada 0x140c64b484f96fa 0x29262108a9891b7))) (q (q (w 0x108429d80c90f55 0x2fae1b986c4967f 0x105c63e4bf78bfe 0x31f61268238988b) (w 0x1a3a64bc48d0815 0x2c1c65b4cdd9436 0x203c4278bd10d32 0x203a427c8cd119e)) (q (w 0x2df44278bd111a6 0x213e20c84a6901f 0x6aa467c7b70cc1 0x140429a48d382a2) (w 0x10545a84b7d882a 0x32ac0b984a7082e 0x203c5ea80051192 0x203e503837e800b)))))) (q (q (q (q (q (w 0x13f45a8c4150a69 0x2f5635286c097a3 0x102a655c5210815 0x318c2cf4cb78fea) (w 0x50c2a8459f8976 0x84064820898c7 0x32ce2b68cb299bf 0x145419780af01ad)) (q (w 0x15441238299022e 0xf8c1f2817f02fa 0x1ec43b787171406 0x224a057c3970f76) (w 0x15dc5af40d782a2 0xe9c2bb8a18822f 0x286631588ee865f 0x32625afc07d1181))) (q (q (w 0x189a670c56d13ee 0xe843684ce38b8a 0x35e0a980d699cb 0x238a673c6f71595) (w 0x5243784ce9810e 0xcc43674ceb828a 0x3262676c3a307c6 0x1bba677c3991522)) (q (w 0x102a0a5c1470296 0x16d4678c5910b1a 0x304e2b78c1299e7 0x33d61c9836107c5) (w 0x204255cc5951571 0x3c4494cf780f6 0x15bc59c4cf98022 0x33e60058cf899f7)))) (q (q (q (w 0x238a650c5c11941 0xf644384cfd80f6 0x3406460807b19ff 0x340e0ea82cd19c1) (w 0x21c4682c3d311bd 0x34260df81d51a0f 0x342e2b180cd0ab9 0x11ba686c3d310e1)) (q (w 0x28142a74d0f8906 0x344e26785ba9a23 0x2740508257164d 0xefc1dd8cf89a2b) (w 0x66c05f819e9a2f 0xaa415686e0817f 0x346e129823a9a33 0x2f8e20085c517c5))) (q (q (w 0x314644989cf18a1 0x347618d869d0d19 0x19ba68fc07d11c5 0xabc0374d218552) (w 0x298a037c1970332 0x2b944494d238286 0xdb467c4d25818a 0x105c2054d2786ce)) (q (w 0x34ae0e5884a9a53 0xe845318a971579 0x34be51385609a5b 0xb1263fcc7f0d79) (w 0xf2411082a90476 0x14d466f853a9a63 0x34d624184e29a67 0x22aa548ca9107c9))))) (q (q (q (q (w 0x31c1064d37820e 0x158c28d886e9a73 0xcf4190486f8aca 0x34f6349868b1a77) (w 0x12a4687cd0f094d 0x3506211853a9a7f 0x1a4a6a1c4fd0d25 0x351627e868b067a)) (q (w 0x13f46a283210d25 0xb746738c989a8f 0x3526236855e99cf 0x229a6a5c1071a81) (w 0x8e26a6c107020a 0x353e2f285ed04a6 0x20f26a8c1530355 0x7241f24d5383a6))) (q (q (w 0x59c5464d55872e 0x355e2488656951b 0x187a3abc75706f5 0x20ba4f7c62713de) (w 0x17b26acc83b020a 0x10e44374d5b8842 0x102a6aec4a9094a 0x10846a74d5f8836)) (q (w 0x2b2c3db85b09ac3 0x1b74248859a8b63 0x2e5c32e4d638dbe 0x1b1436085ef0d2a) (w 0x359624584e6972f 0x14ea461c2cf1185 0x1cf415d4d678842 0x35a622386148e7b)))) (q (q (q (w 0xdd26b5c43b0a75 0x1b04583833f07e6 0x35b61668c9887e7 0x35be003800d0219) (w 0xdea6b8c5f70bcd 0x5ca6b9c30b073a 0x35de2de8d758b1a 0x133c2524d798b72)) (q (w 0x4fc069817c9af7 0x4fe300866a81a7 0x1fbc32183b70db9 0x1b0458389db066e) (w 0x1a64346868b019e 0x188424386269afb 0x250c03e88249aff 0x1f4043880a9b03))) (q (q (w 0x21e403c88189b07 0x27c6c1cd831b0b 0x362625a86609b0f 0x21fa66cc4b119b1) (w 0x2946c14d8b810e 0x363e1d3885e9b1b 0x245c43a81bf1029 0x364e2bb85aa9b23)) (q (w 0x25226cac63f0c41 0x28ea6cbc8e70d6e 0x196a6ccc8f10d6e 0x12ac6cc8d970fc2) (w 0x11941068425094e 0x1f862ea84470bde 0x11ac00384291a9d 0x270616789c09b33))))))))) (q (q (q (q (q (q (q (q (w 0x21926cdca210cb6 0x366c4b088870276 0x129c25585ef0fc2 0x6b4232820d084a) (w 0x17b466f801d0256 0x3664232820d084a 0xe345ac8375033a 0x147c1eb83d5079e)) (q (w 0x102c6608a8509f2 0x36541ac84e915d6 0xac431486271afe 0x276c13e86210566) (w 0x2c1c36083370fde 0x1a3434580cf0d7a 0xf546c380048fc3 0x276c3fe8be507ae))) (q (q (w 0x2d66346868b019e 0x28dc6c3cd830009 0x35ac1ba8123014a 0x110c1eb83d5079e) (w 0x110c21f8b59087e 0xacc15687e1080e 0x36546be8d7f0c42 0xcdc3f789db04fa)) (q (w 0x33c35e8b070d82 0x24423f0c68d0d16 0x19742588b59859e 0x10fc3614d958cb6) (w 0x366e04388749b33 0x2c3c44d9d9222 0x2c44b4d9f801e 0x14226d0c011001e)))) (q (q (q (w 0x1d8a2acc5590a36 0x368e008800b001e 0x2c00780111135 0x19c424686549b4b) (w 0x59444d4da78cda 0x314c214416182c2 0x36a62e285ec82cb 0x14126d5c5c50bcd)) (q (w 0xc40954dad8a36 0x31d663a86da9b5f 0x250a6d8c6430c41 0x21a26d9c4b30976) (w 0x19c26dac56d0ade 0x1f447d4db795ea 0x36ee225849c9b73 0x36f62b28b0f08d9))) (q (q (w 0x20426dfc07d1021 0x15dc4b24d1f9a3e 0x16826dacdb510ba 0x1b726e0c5b915f2) (w 0x1fec3ae4dc38d32 0x371e24886529b8b 0x2f026e4c5ef0bcd 0x101c2d04bc18d2a)) (q (w 0x36d452b4dcb880a 0x36d62e08dc894af 0x1b7a6e4c62b1109 0x4226e3c6dd1b8e) (w 0x102a6e6c53916c6 0x13826e7c4d509b6 0x3746246843f0cc6 0x166a6e9c2a71b45))))) (q (q (q (q (w 0x30642458a17144e 0x5742b14dd58a42 0x376620484e29baf 0x21c26edc2550cd9) (w 0x12c42d64ddd8d6e 0x378654285b49bbf 0x378e1a183370d19 0x319a6f2c0350255)) (q (w 0x102a633c40715ea 0x301c54e4de79602 0x37543704c078c76 0x17dc3364dd58dba) (w 0x34863248d209bd3 0x5b26f5c5df0a69 0x9543394ded80aa 0x33363018ccc9bdf))) (q (q (w 0x21c26f8caf50b69 0x37d64448df38d62 0x21ea6fbc6a3160d 0xdbc35f4df98d66) (w 0x37f6225887c9bf7 0x102a6ffc44b0aa5 0x17dc4414e0189ba 0x3094004842a9c07)) (q (w 0x17143f04e058a12 0x80410a83149c0f 0x2d437787330e8e 0xaec1bd837f002e) (w 0xf843b289ab1362 0x1041bf40b584d6 0x2d43b28e099362 0x382205ac26b07c2)))) (q (q (q (w 0x9ac3084e0984d6 0x38362b6887c9c17 0x8cc190800d13dd 0x1a4c34e8b531b46) (w 0x288a707c5c50d16 0x2dfc6d14e118842 0x38562ff85e69c27 0x141270bc3910339)) (q (w 0x1d8a70cc4290012 0x386270dc4270a02 0x1d8a70cc40b08b6 0x317e62f850308ce) (w 0x100431382a71c25 0x1714202841f18be 0x107e34e869b1c22 0x35fc20085ff1ba5))) (q (q (w 0x107c2058e19170a 0x1a6c70885c51c36 0x94707441f8d3a 0xa9c6d185ff0bce) (w 0xa226e9c5c50802 0x179c012823316a6 0x383e2e28da30bfe 0x265442586810f25)) (q (w 0x32c060887f033a 0x21e420687630b6a 0x2419046818612 0xa9413e88730d02) (w 0x21f43aa88871c1e 0x120c24284870912 0x35fc6e9844708b6 0x1a7434d8e110816)))))) (q (q (q (q (q (w 0x288a340c5c50d26 0x222c20f86810836 0x1a060678320883f 0x107e2e2841f0fc1) (w 0x31da6e9c5c51af9 0x102c2fe8e0f87aa 0x1a741908b531afe 0x3400385c50d36)) (q (w 0x17143f08dd3083e 0x102c20d8c5e9c33 0x1c70886271afe 0x2c043498dd3083e) (w 0x384a62fc5c51c32 0x1a3434e8c5f04fe 0x17146e9841f1c32 0x1c1428d4e84ff))) (q (q (w 0x1d8a20fc27f0b8a 0x1a3414480cf046e 0x317e34e8d1d0d16 0x17b412982a71b46) (w 0x107c13f89a90b8a 0x17b41128c5e9c23 0x317e20f827f0b8a 0x1414709c0091a9d)) (q (w 0x317c6d182790a3a 0x9fc2f689a904a6 0x102c22d8d330b8a 0x1a043468b010bfa) (w 0x9f47088401083e 0x17b41298c5f1b46 0x107e13f89a90b8a 0x1b82708ce130641)))) (q (q (q (w 0x107c3494e138ace 0x368c13c827d1c22 0x17142f6825318be 0x1f8220fc27f1352) (w 0x26a42fe840b0d36 0x171420f8d7f04fe 0x107e02a817684ff 0x2be42dc843f1955)) (q (w 0x33c1914c5f8b7a 0x1a4a191c33d0d0e 0x112c4c44e1189d2 0x386e06685389c33) (w 0x387629a843b16dd 0x10242c586530dc5 0x387e22080388dc7 0x38861df83bb1b45))) (q (q (w 0x388e17b82f11b45 0x380e43886b51c05 0x389626684df1b05 0x14e434580c71a75) (w 0x368a69dcb0109ea 0x2222713c36f06d2 0x2662714c88304fe 0x369a715c40508de)) (q (w 0x6bc3bb4e2d8c06 0x14d421d86c48eef 0x1ca400082009c5f 0x17d43e287c70e62) (w 0xe2000c5cf048a 0x75443f47c5887a 0x4c24e6c9cd1016 0x26469240938126))))) (q (q (q (q (w 0x65409681310036 0x33a4049c3f70126 0x238c24484a49c63 0x23040438b0b013a) (w 0xbd459384a68913 0x21c585848911c6 0x21c41e888c107e2 0x12c4471448987a6)) (q (w 0x13144714b2791e2 0x38ce46080871616 0x16e467c82ef09cd 0x38cc20585210d4e) (w 0xf441f8843f0cd2 0x96436083d310e2 0x2c2a273c3ed0d8a 0x38d667c8e3385de))) (q (q (w 0x1ab44794e378d4e 0x38cc4768cf90d3a 0xf4471b840b0bfa 0x96436083d310e2) (w 0x2c2a719c3ed0d8a 0x2cc44284e3785f6 0x238c096809301ca 0x23041f580870912)) (q (w 0x89418083491c66 0xfc42738e3704b2 0x23741f686c10d8a 0xf441e98871079e) (w 0x23bc2108cc48127 0x12c431588e511c6 0x294c330865d0d5e 0x38c441944898e3e)))) (q (q (q (w 0x24c0da81bb10a2 0xc0447a88f30912 0x89435283490d3a 0x18242f783eb058e) (w 0x23c412c8e33080a 0x139c2de88e91c6e 0xfb436086c507e2 0xf4446083d310e2)) (q (w 0xfb436282591c6a 0x24e1e9887107a2 0x122617782f519f1 0x21c2273c57f0b71) (w 0x33161e883d31616 0x4c2718c01b0071 0x33f44084e3381ba 0x1b7c354840a9c6b))) (q (q (w 0x1aa61128a5b091a 0x38de36085210b71 0x27e61cb81cd13f1 0x65271cc36b1c65) (w 0x38cc095833f0352 0x3fc4494e3b81ba 0xf243704e3d81f6 0x156271fc49500d2)) (q (w 0x27346c84559819a 0x160634f8580939b 0x1e623f7c0110fdd 0x174c3f5479987fa) (w 0xcbe0e6832e8fd7 0x38ea6c8c2211c59 0x1ac71f4e2d83ae 0x42c004810e80d7))))))) (q (q (q (q (q (q (w 0x43e2ca8c1c8217 0x1aa33cc3a10cf1 0x50c057406b8926 0x1bac3818088815f) (w 0x25c40da88688113 0x1c004816c8e07 0x38ee1768db6983b 0x2e0a71fc3a714e5)) (q (w 0x35725c1c9a90b8a 0x178c68d4e4188c2 0x112c5db4025804a 0x390e241846a9a37) (w 0x39163d987fb1579 0x202a723c1c710a9 0x282724c87f03ee 0x15c1444e4b80ce))) (q (q (w 0x17d2726c6210c3e 0xd1c35f4be997d2 0x207c25a893a9c9f 0x394e23089989ca3) (w 0x39563108d7f0cad 0x17b272bc3c90dbd 0x1194373416582ca 0x112c2aa4e59800e)) (q (w 0x397650786ce9cb7 0x110c01d4e5f980a 0x398e24a80709cc3 0x14d2732c7d10c29) (w 0x441074e678aae 0x822734c00b001e 0x14743554e6b8022 0x182421f8c6c8d57)))) (q (q (q (w 0x39b627e868a98db 0x377a737c4fd16c5 0x3a43784e459c8a 0x39ce2338ba89ce3) (w 0x1b026abcd570c49 0x2a1c5654e759732 0x1a8c3604e77957a 0x39ee21f86c49cf3)) (q (w 0x188220cc4190945 0x202a73ece55055a 0x3143b14e7f85a2 0x15445e086ce9d03) (w 0x222413f88849783 0xdbc2ff86c49d07 0x37ec1b48e689d0b 0x15c5644dfb8d7e))) (q (q (w 0xdd43604e8780a6 0x14a40838d589d13 0x3c008882e9ab3 0x2c3d74e8b8016) (w 0x82a746c011001e 0x227a747c0110016 0x3a46008800f0016 0x3a4e35f86d50cd9)) (q (w 0x19ba74ac6030d89 0x1a8c20586471baa 0x1dfc35a88929d2f 0x3a6e73c840a9d33) (w 0x180474b86dd0c8e 0x199435f4e978d8a 0x4e442e46658dba 0x19963328e969d3b))))) (q (q (q (q (w 0x24a74fc5f718e1 0x446cf8ea18d62 0x3a5433286990d4a 0x2e6a332ce9705e2) (w 0x1ac46cf4b9b87a2 0x4473487ef1456 0x19941de83c11d2b 0x19941de83c119f2)) (q (w 0x3a8e34c86be9d2f 0x204a554c26b1551 0x112c4ac4db99b72 0x53474e4ea59276) (w 0xbdc3018e929d3b 0x16e2332c6651d2e 0x112c5894e93942e 0x3a9e35887889d2f))) (q (q (w 0xda43248e9519f1 0x1dfa754c66506de 0xda41b78cf90d6a 0xdbc1b4800b0cca) (w 0xda41b7800f0cca 0xdbc1b480110cca 0x39a415b8e9f0cca 0x2e6c332836906de)) (q (w 0x2e6e332836f06d2 0x30c2755cadd16c5 0xbc4332866d0d76 0x19967548b9b0782) (w 0x2e6e413807d1289 0x20ea4c0c6b51301 0xe02618c0f701d6 0x9ac477474d8e9a)))) (q (q (q (w 0x2c4554ea991ba 0x212a756c00f0022 0x214a757c143029a 0x3b44724eb18276) (w 0x207a076cc311066 0x1dfa759c1b70376 0x3ad600780110016 0x22126cfc0111b3d)) (q (w 0x19c275bc82300f2 0x10ec4c84eb989a2 0x3af621c89909d77 0x31c10684631c39) (w 0x39bc4c8868f0bbe 0x3aec2058521150a 0x15845878aff1592 0x4e43bb4ebb89fa))) (q (q (w 0x36c613e8db09d7f 0xf92760c0871275 0x6e41f14ec3859e 0x125432b4ec586be) (w 0x176c12285f4892b 0x1c1b58108848b 0x18a45164ec7801a 0x1a5c3a487ec9d93)) (q (w 0x1b7a3a4c32b062a 0x255c4a4885b0b12 0x1ac435b89548fdb 0x1b0462f86c49d97) (w 0x247a766c1df18bf 0x2752767cabb1326 0x95417f4b47968e 0x3b4e3158e0a9da3)))))) (q (q (q (q (q (w 0xbfa76ac00d0641 0x3b5e050809d04ae 0x397e1d385711cbd 0x16f276cc0c70a71) (w 0x203c2a94edb83be 0xacc15680a0901f 0x244050881a9dbb 0x21ea048c1ad0956)) (q (w 0x2eca76fc81b00f2 0x12dc6304bb38746 0x15cc19887ea98c3 0x2af436683e30aea) (w 0x15cc3be4ee18c56 0x1a5466b4ee38aea 0x3b96233862699af 0x232a3abc7570575))) (q (q (w 0x8dc5c34ee7859e 0x3ba637987c2970f 0x3bae15d80170401 0x15cc33b84b90ee5) (w 0x2af43668acb0aea 0x1d9c3b587fb14a6 0x10dc2d7467787ca 0x19da3b9c4b90cb6)) (q (w 0x12c455946778c56 0x1dcc2b685750ae6 0x294c4f98abd1596 0x1d9c3b5876d0ff6) (w 0x27b2559c62b07ca 0x1740ca4eed82ae 0x1bb43988eea9ddf 0x3b2c2e2894e8e63)))) (q (q (q (w 0x140c5524eeb8d6a 0x3bc60ad820e954b 0x18e2610c6291841 0x236c42d463988fe) (w 0x159c2b685771292 0x3bd62b685ac9de7 0x28a5f6cbed0ecd 0x2fcc30a4ef783ca)) (q (w 0x2fce4d88a5f06fe 0x2d2a0a4c1490dc9 0x17dc35f4ef988c2 0x2394775868c9df7) (w 0x8cc70a4efd92a2 0x253a77fc5c51c2b 0x228c77f8f018d6a 0x9e44728efd0d3a))) (q (q (w 0x9e64728ecb12a2 0x3bf640d807b126d 0x28ec6f482a71b4d 0x254a781c5d512a6) (w 0x1dcc7704f059712 0x1dbc4f987dd0ff2 0x18443ea87d314be 0x7047828ee18c56)) (q (w 0x3c0a783c263124e 0x7a42dc4f09857e 0x20ec09c856710b6 0x1fe4762837f157a) (w 0x1f5452f876f0df6 0x252c784862b0c22 0x1a342e085c71e0e 0x244c1cc86c911ca))))) (q (q (q (q (w 0x9e4305826310f6 0x228a783c67511fa 0x3c0c784c2e905c6 0x3ba44ea4f0392a6) (w 0x35cc308834d040e 0x1dbc37d8a5f06f6 0x18ac36688030ff2 0x1ad434e894f1e06)) (q (w 0x22844a68f070d2a 0x244c1cc86c911ca 0x23f413c860b04c6 0x9e64728ecb0cea) (w 0x18f4774c4570c49 0x3c1e03388a29e07 0xd641f180910939 0x1b143b78a2f081a))) (q (q (w 0xacc15689371352 0x31142fe88030ff2 0x111c20586cd1146 0x3bfc34a869d0c52) (w 0x35fc31086271602 0x1ad4775894f0fc2 0x2544489839911ca 0x3c2e26785bc8123)) (q (w 0x244786cecb11c9 0x331c5bd87548123 0x373a5bdcbb9099a 0x3c3e2de85b90b1a) (w 0x2392788c81b10b6 0x121c5b34f139e02 0x17dc36484a50eaa 0x3c545dc8a929e2b)))) (q (q (q (w 0x15cc2b688d49e2b 0x2c9477087730aea 0x3c544a9862b157a 0x182c4a689270932) (w 0x37a246ac1c10cea 0x1a7436686291e12 0x1b32770cb890d2a 0x254c315808f15ce)) (q (w 0x2a2c3464ae79dc2 0x23544a985c10c56 0x27cc57389371e2a 0x1db452f87fb14a6) (w 0xf8c3b287670ed6 0x3c26305894b0382 0x1d9452f8b371649 0x6b42de4f1782e6))) (q (q (w 0x3c5c78dc3e31e33 0x1a3c2e084f902e6 0x2da44d14f178d1a 0xdf42a883550ace) (w 0x5344cd89b11406 0x2af40d687f296d3 0x2da43b287f907c6 0x6f467347f38732)) (q (w 0x2da625584cf1036 0x3c5c27487f31291 0x1fce5b483990d1e 0x1b34401876f1e35) (w 0x18ac5b487f30d2a 0x1b244728b7b12a6 0x206a3f9c60b0732 0x2ee46db82ed00f6)))))))) (q (q (q (q (q (q (q (w 0x159c2da4b698bee 0xf8c3b387fb157a 0x196a5bdc3991e32 0xf8c3b58a53157e) (w 0x2afe255862b0732 0x6b40de81b31e21 0x102a55fcb7b157e 0x16fc0528591006a)) (q (w 0x216c4518dcf00ce 0x6cc1638bf71036 0x275441d81ad037a 0x200c3b78ec507c6) (w 0x1a5434d869d0d9a 0x2da44a9862b157e 0x239478487f3126e 0x1b122dfc87b0732))) (q (q (w 0x113c59247f38bee 0x1e2c5978c61040e 0x1bcc0208be90f86 0x268c0d2877305aa) (w 0x297c52989f307ca 0x1ffc400876f0e46 0x1a5436688030ff2 0x1fcc4a9862b0d82)) (q (w 0x25344a581c106a2 0x175433a83991142 0x1e2e1ad835d06b2 0xb7440d8dcf16ad) (w 0x1a6c51d862b172e 0x20ec3c586c10d8a 0x17542df835906be 0x244c1cc88e51e26)))) (q (q (q (w 0x9e4765809110f6 0x252a048c8fd11ca 0x7040de81b31e22 0xb746c44279835a) (w 0x1a4c58085048b7f 0x1b4430685528f17 0x2461ec8090957f 0x2da627486951795)) (q (w 0x11d428684330fd5 0x1b3c2d685ab0616 0x1ec41be8b350aa2 0x266c5048a330ff6) (w 0x2bd25bdc56d0e36 0x28cc5e04bcb9772 0xc3c1c04bc18ff6 0x10cc28c87ea98c3))) (q (q (w 0x16b40be86cf08f6 0x36262bb85ab0da2 0x3c2634e83690d81 0x24277ac4bb1de9) (w 0x6044dc409187a2 0x11843138689156e 0x3c5e246888c9e23 0x4b4719801b0221)) (q (w 0xcee18e833b066e 0xd741ad82d31505 0x6941f183e501e2 0x1d403986f90eca) (w 0xe641be875b1362 0x53427389489e37 0x249c787881b1e36 0x16f278ec8a1129a))))) (q (q (q (q (w 0x3bac73e4f1f9b9e 0x1b245738ee112a2 0x254a770c6b5129e 0x254478a88d50cee) (w 0x253c77089371e22 0x2534493894b0d6a 0x1fec3b28a5f11ca 0x27cc3b58a530ece)) (q (w 0x6b416383e50eda 0x89477d830691ab 0x276c191894f0446 0x236c2b086b50642) (w 0x216c46a857f03da 0x53409c82631292 0x26c41be837b0266 0x239416383e50eca))) (q (q (w 0x244c1cc80910612 0xc1e0d688fd10f6 0x15844ed83231df5 0x23f462085671de6) (w 0xc8c7798d3c91ab 0x27cc77587e10b5a 0xf94673876d12a2 0x23544a982dd0976)) (q (w 0x5344a486b5129e 0x252c40d8f1b0266 0x253449381e903ca 0x24418488e51142) (w 0x3bee0d688fd0732 0x8a4788c2630589 0x1d2c4d8835706f6 0x3b41af8ec50eca)))) (q (q (q (w 0x3c561cc88e51076 0x254c36785671be1 0x1b0416e86950d36 0x36244a581f31036) (w 0xf8c1f2835906b6 0x1c544f987650ff2 0x4e41be875b1362 0xc1c78a8efb10b6)) (q (w 0xc244728927035a 0x21ec48983990122 0x2c92183c8fd0cea 0x111c23089510cee) (w 0x24dc46a89531aba 0x249c35a8ee1129e 0x1fec52f88e5129a 0x4cc3b58a530ece))) (q (q (w 0x5344a4837b04c6 0xf943b289b106fa 0x2441848399058e 0x139c4a5467791fa) (w 0x4e44a4885b0cee 0x1d944d8837d029a 0x24418482c707ca 0x102a33bc8fd0732)) (q (w 0x3b244a848d59772 0xdec573865f04c6 0x1dac4d887fb14a6 0xe641f287650ece) (w 0x2143724ae78962 0x1d941a883e29d93 0x2dec4d88ee19346 0x2dee1cc814d06fa)))))) (q (q (q (q (q (w 0x3bcc77dc33b0641 0x2ada779c8fd1882 0x254477587e10646 0x12ec5738ce7126e) (w 0x252435a894f05ba 0x244184867516f6 0xc8e49388fd11ca 0x236c095803518dd)) (q (w 0xcec19080c70182 0x2dec4a483231036 0x244184887b0cea 0x30649388fd11ca) (w 0xc8e04880cb1df5 0xc8c0608ef312a5 0x24447286b5129e 0x21ea060c913060e))) (q (q (w 0x1be477043239e3a 0x5341be875b1362 0x362219dc87b1292 0x27cc3b287f919da) (w 0xdf43ad89b10e2a 0x30442d81390aee 0xe640488309124e 0x23f433a887b1226)) (q (w 0x1b042b38b988183 0x1fe41f183590b72 0x4e41be89b10eca 0x3044a5832310b6) (w 0xe64048830911ca 0xc1c47e887b1226 0x30643d891304f2 0x20ec0dc86771e29)))) (q (q (q (w 0xc2447e83070182 0x3b2c43d89130122 0xb1c1f2409191ca 0x2461ec80908183) (w 0x2a400a84331501 0x1b3c23e803f0a32 0x5f40d285ab0b5a 0x1be44f987f902fe)) (q (w 0xdf43ad89b10e2a 0xc1e1d081390aee 0xc8e0a6856d18b1 0x228a048c3d10121) (w 0x1b7a33bc3c5078e 0x30d45134ae78d32 0x2e6601a80a296f7 0x111c30b860f12a1))) (q (q (w 0x25226c4c6290b82 0x3b86099814d0ac6 0x6944d8835506f9 0x266c52f8d891dc2) (w 0x1b6c1c883e30eca 0x244c47286990d1a 0xd645144ef390f6 0x3240954ef39de6)) (q (w 0x64401b868f0a0a 0x165460c86d70316 0x3bce33b8ef30b12 0x1eb439183551345) (w 0x154427489e49df7 0x239419d8efb1e2b 0x244c43d8949029a 0x1af42fe894e8677))))) (q (q (q (q (w 0x370a78dc8e50d6a 0x2b9c60c8f1b0da6 0x2444ab88fd1de6 0x1a346c486da9de7) (w 0x297c0d28ee10d32 0x2b9a6c4c7651336 0x3b46c48ec50722 0x16d26c4c8e51076)) (q (w 0x36244ab4ee182e6 0x362647e809110f6 0x268c38d8a331e29 0x159c2c48949029a) (w 0x23f477980ed1b12 0x2444ab887b1226 0x3bce2b78c629b13 0xf2478ac33f0d81))) (q (q (w 0x255c57386db0562 0x1b545c84f1b8122 0x2444ab8ae71e36 0x11f45404f1b9b12) (w 0x3c407a803f0a2a 0x5fc0be85ad0b56 0x266c38989f31662 0x4e43b287670eda)) (q (w 0x11f451e83e288fb 0x252c19d8a27085e 0x2394450894d124e 0x159c489839710f6) (w 0x1bec77d837c8677 0x15f44a48c630f5a 0x239434784e90676 0x21ec09c8913072e)))) (q (q (q (w 0x255c78d86990ace 0x23f46c4885b0122 0x1b7a23ecf0d0677 0x19da19ec339067a) (w 0x3c3434c86df160e 0x2b8228ac09112ae 0x1a645c886df0562 0x11f44ab85151e1a)) (q (w 0xcec4aa447d8122 0x239447e83090622 0x4e43df8ebe8677 0x143423a8a808a2b) (w 0x3c407a80450cef 0x2e742a885ab0b5a 0x1be45d389f31346 0x252c0a6837d0eb6))) (q (q (w 0x30642c98949085e 0x22844a689270b12 0x29f23dfc56710f6 0xfc3724a7d8272) (w 0x1bb459880f101ea 0x1c5437c817f0532 0xd741ad837d0eb6 0x253449383e507c6)) (q (w 0x159c48988e51142 0x18046db403f8272 0x216c53e803e8533 0xfe43d88e50f7e) (w 0x3c407a80430ced 0x2e742a885ab0b5a 0x280c4f981a50702 0x1d943b6899b1362))))))) (q (q (q (q (q (q (w 0x281c5ce4677829a 0x1b9402180450702 0x5340d280f101ea 0x16ac27585468087) (w 0x266c51987b10aa2 0x28a44aa80430e36 0xd7437682190ef2 0x22844a6892706b2)) (q (w 0x534217811311ca 0x13745cc40459226 0xb6c40d895303ca 0x249c02186ed05b2) (w 0x10e16388a1129a 0x9cc16c844b097d 0x1cdc10c86f30f2a 0x11d43bd877d0e52))) (q (q (w 0x16ac2d6804b0a1a 0x1ec41c08b9d0aa2 0x1c6c4cd8a091466 0x19dc02283e70086) (w 0x2524217894b029a 0x216c2c48c190b26 0xfc1ca83970726 0x2394450894d124e)) (q (w 0x159c43d8913056e 0xe542868240807f 0x11d42a883570b56 0x1ec47628cf507ce) (w 0x19dc62c8a330dea 0x2c4c38d871d1336 0x10bc4a5814d1346 0x162460c85931292)))) (q (q (q (w 0x159c450894d124e 0xe5c28a404386be 0x20ec076804310b6 0x23f419d847d007e) (w 0x244c048895711ca 0x244c43d827910f6 0x10e1a6837c807f 0xf6401f404587c6)) (q (w 0x26646b284a4807f 0x2461e088a28097 0xdea01fc3d1007d 0x1b12078c2bb06a6) (w 0x21c49b40f59476 0x1f843148a8a8483 0xfc1ed4273945a 0x3d62ea80f48677))) (q (q (w 0x1fec0788c210d99 0x1d943b389ab1362 0x311457e447d8732 0x99421b8be8897f) (w 0x27cc15d86610b52 0x1ffc400874314a6 0x13ae1cc86cf1006 0x116c20585fd0d89)) (q (w 0x25240aa85630a2b 0x12c427585670ada 0x206c07a84bf126e 0xd741ad834f10b6) (w 0x27540e681d506b2 0x22844a6847d1932 0x3b2c7758f010baa 0xb3c51d8c7681eb))))) (q (q (q (q (w 0x1f8434a869b01ea 0x3b2c78085d51dd6 0x3d647288cb12ae 0x11f64d589b101e1) (w 0x27541a6834f0ead 0x12fe1cc847d0eca 0x19c424684dd11a9 0x254c51d881b1bd2)) (q (w 0x12fc16382cf059a 0x3b2c07a895104d6 0x23f44a58f010baa 0x255c01f88cb11ca) (w 0x16f207ac33b1226 0x206c0f084eb89be 0x19de16782cd12a6 0x382a37ac5ef18e1))) (q (q (w 0x1bb43e08631040e 0xc4418786e50dde 0x297c704837b1ae6 0x1d94116822b1362) (w 0x9ac1cc89d513ae 0x1cde3fd8e748df3 0x228a3abc2bb0e7e 0x179c147869d0bfe)) (q (w 0x1bbc2e282190fc2 0x8ac188830f12aa 0xdfc0208229045a 0x249c4eb837b1ae6) (w 0xe6447288a1129a 0xc464ea87651362 0x98c76585c504e5 0x27543b387fb0622)))) (q (q (q (w 0x9ce4a7839911ca 0xd641af8ecd1075 0x19dc35a82730623 0x1d5a139c95711ca) (w 0x20ec0ef85b90ace 0xe644eb835906be 0x8bc18886f88eaf 0x254413586770eae)) (q (w 0x244c19d80f504e6 0x2394450894d124e 0x23f44ab803f1196 0x147c542819c81eb) (w 0x13c69e8d5d0a0a 0x338c4f7800d00a6 0x34f20cec03f0b8a 0x22344f7800d0a0a))) (q (q (w 0x311420584c508ae 0x21c03c89371036 0x232c77587e10d36 0x239435a894f007e) (w 0x254c51d8eb884e7 0x1f043ba844e8623 0x81c23b856d0677 0x1fe47698613157a)) (q (w 0xdec3ac89b1154e 0x18ac16482cb15de 0x253449382c70622 0x81a227c9371142) (w 0x184c240856d0676 0x18c415086d11c16 0x12e45f442a18ff2 0x18ac565865d064a)))))) (q (q (q (q (q (w 0xbd417789531146 0xcee450894d05f6 0x18ac7698db50cb9 0x2a9c150833b0622) (w 0x3c4114822b0eb2 0x253c49b86750576 0x3c623e87dd0d6a 0x1f0c1038d691ab9)) (q (w 0x4cc0a68ceb1292 0x1cfc50487cf06fe 0x24dc40d844f01e2 0x1fc041808700f2) (w 0x2284493827312a2 0x23f44ab803f1196 0x239435a867501ea 0x67462288d681e3))) (q (q (w 0x1f8434d8087126e 0x253c01f88cb1dd6 0x5220cec8e50d6a 0x1d341ab4149828a) (w 0x3b43768aef0292 0xc441ac83710596 0x249c15d82c707ee 0x9ce47288a1129a)) (q (w 0x2a9c19d8ed30621 0x81c1c0875914a6 0xae4376872b0292 0x253449383530456) (w 0x24dc04186b51142 0xa8603c881b010e 0xae64a982fb0621 0x1f0c3778ceb18c1)))) (q (q (q (w 0xae476982070f82 0x9cc39f8a090f9e 0x24dc40d81eb0542 0x1fc041808700f2) (w 0xe7442d819d12a2 0x3c41c883a1073e 0x239445089270d6a 0x23f44ab803f1196)) (q (w 0x31da078c67501ea 0x1a6c6bf840b0bfa 0x1ad4775894f0fc2 0x3c4131826b12a2) (w 0xfc46588e511fa 0x21ec4728ecb1296 0x206c0fb8f0a81e3 0x21ec0438079126e))) (q (q (w 0xfc07a80f11196 0x6760b985bc81e3 0x3c607a83d301e1 0xf8207ac6b511c9) (w 0x3c12139c47d0eca 0x9ac13982a1859e 0x28ac775827392a2 0xae634c8309069a)) (q (w 0xcee4728eeb1af9 0x1d643a082a10575 0xcec4a8826b06f6 0x1a644a788e50572) (w 0xcec1a782728543 0x239447e86990542 0x253c078803f1196 0xa863518a9284e7))))) (q (q (q (q (w 0x3d447282731d95 0x335460c42739226 0x253c34c8ae70573 0x216c1c886b51d96) (w 0x23f44898273072e 0x21ea139c0f111ca 0x113e0d1835387a6 0x37ea048c3bd0121)) (q (w 0x2461e080910bfe 0x146c23eccd50815 0x24436f8dc30922 0x1a644a78a2b0d1e) (w 0x382c3148dc28cef 0x24634c85c10122 0x101c2048a8517e1 0x1cae51386de8df3))) (q (q (w 0xc8475183bd0bfa 0x1be406787fd13b6 0x1d6455380910d16 0x1a64332830906f6) (w 0x3c46e9895104d6 0x19dc01f88cb11fa 0x3c413980f5129e 0x1bba37cc8e51d96)) (q (w 0xd4c03fc08300fe 0xaec16482cb0432 0x254c450894d124e 0x89434042c98cca) (w 0x2443298a2b0d16 0x370c57389510922 0x232c47e8dd30d32 0x199437c8391007e)))) (q (q (q (w 0x3d44a7827301e2 0x197421a85f48123 0xa5e14b829d0cbe 0xa7676583090ced) (w 0xc8419680a70591 0x8943a8867706ae 0x370c57384910ca6 0x1bec14e8381089e)) (q (w 0x1d0c19d895104d6 0x239476580910faa 0xe4407880f50cca 0xfc46582730df2) (w 0x4f437742c991fa 0x1c9c3af83ab0282 0x5341a943ab8432 0x8ac1d5839b0fda))) (q (q (w 0xa741c082c9045a 0x9ac32986fb051e 0x2444a884910faa 0xcec34c8dc315ce) (w 0x249c07a86651d96 0x239447e88a1129a 0x3c4364803f1196 0x1be41c8827307ba)) (q (w 0x78426f85ba807f 0x3c6076887a8123 0x1b0207ac1f71a25 0x5345e0422b86e2) (w 0x14c6ae422d8ada 0x2738c4e 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(2,1425454),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(12,968361891486449817),(18,15637995687),(31,14362820694),(33,11584825526706659319834),(34,792376528217830102324822147098),(37,8855446083207043825808),(53,76472122120488911333630093),(55,544755278406032920444406988938),(63,14942159963120948469778),(68,193138595101796551330933850118),(71,111225787599529900205940815),(72,1085491220019667089),(73,12953460790),(87,58654213782778251633642296189116481565),(90,1271288134118283426971757827006145081196797986),(93,127242468005662085500534803),(95,8117414157133615882380),(96,1441249191900184608),(105,703177750965524787600633831443),(107,716158662817660982),(118,117657944973335),(120,963857191877132311),(122,1013430876330533009),(133,117658348617879),(135,9335146994218279608473),(139,37782510927659966457446429),(159,132506990543049),(164,117570471193471488694116358),(165,122407096840658888262115334),(176,7084391984856363483200),(177,133604757168309),(178,8523413693231168536710),(184,981886983952629915),(185,123709286916303),(206,123709286899872),(256,10847144912192706764806),(259,194621209362531),(260,91819019944070),(261,94018043199622),(262,98416089710726),(263,124804368777350),(268,14905419600110310195234),(269,92918531571846),(270,95117554827398),(271,99515601338502),(275,1090000867430719627),(277,16376144025),(278,8458366497383650357368226083987487),(280,118211795427475),(284,95668787273862),(285,126455112851590),(286,126455515504774),(288,963883575726694431),(290,197919140020263),(312,10994520702001000833034),(313,8670987648569691422859),(316,963817603619627039),(319,1094503917570736158),(321,1062978718233223343),(324,837765199746654346),(325,1053937981860438154),(326,1053944578930204810),(331,111234457569241792030023720),(332,1085491219483140272),(336,1139545412074086607),(348,1139544861647282333),(385,1080969475564880016),(386,123709018071191),(387,20771215915279992755492794126762762269),(392,64685169094142433128398934),(394,11289920813158069854226),(395,11289920815357093109778),(400,102266662445202),(401,309514329630138465305336471574),(407,4612122915974116933661),(410,63140865383266934065693321275441217602),(413,1139544312159846486),(414,139102986346675),(444,109411771653769707727052827),(452,12416606363),(471,851266649557827642),(505,134153103483032),(512,1094504467595583690),(513,1950162546862784544),(519,16617114724944771795730637837180223498),(520,309519165813032273038830600224),(521,12027736550504451858438),(524,936862535504175239),(527,8043694749126906568850),(548,2332724719933924086383570313297926),(550,127007620407462),(552,12175328513094859710474),(553,454634856505781752285016908601761049657410),(574,134155922473164),(580,869293696008462390),(586,1135039063398908045),(607,37781330205429361757511722),(608,1094498417932353582),(627,123709756276893),(629,132506251952273),(632,12470512451469814947858),(643,8929215044004330725581),(650,8671010166568163827896),(684,133055739748507),(704,1139544312226996437),(718,1135030266232520860),(719,34156139337730741036646417),(723,1441249191900151840),(728,2535581007247682056356713288040480),(735,13577312602188029632529),(737,282280554095039643588122443794),(739,15705358563),(740,16242229475),(741,16242262243),(742,26296350451642499535708185),(748,711652314142883979),(756,70126220951342272520593582),(762,1621353597059530792),(795,2271899778577775247328590166507564),(796,2515288693821595332952751874785324),(818,16980517057),(828,4612203982417885093917),(830,940939013525403965817992208413),(832,116010960453811),(843,1675403390463148084),(852,72544293924475519219761333),(853,1135041812513841332),(860,1765473732937826358),(881,626471413208890032881357258924),(882,14351864145614343323654),(883,1035945575932575878),(884,14499438098204019736582),(885,14647012050793696149510),(886,14315123789751604543522),(887,14942159955973048975366),(888,15089733908562725388294),(889,123616834470152191827386402),(890,1040455770414841961),(891,3023169),(893,3547451),(894,37782916774058281973399612),(895,3350793),(896,3318029),(897,9298167905236373741599),(898,14499591230488700059682),(899,1013431426891784399),(901,3449113),(902,3547417),(905,3416349),(906,3514653),(907,3547421),(908,3023135),(912,1013397885410721846),(913,3547423),(914,2150183021712667094620374800023562),(915,14794739135668052885538),(916,14499591248083033849922),(917,1139544860841803964),(918,3187015),(919,990912324880752787),(920,411078048925814595148352666896638757109794),(922,127008022716551),(923,1878102208072613948),(924,3350827),(925,3219811),(926,1445681871819456550),(929,3547439),(930,3186995),(932,4317051569788667977746),(933,3383607),(935,1292586425543950368),(938,132506990731472),(942,1711498158918041660),(944,3350845),(945,711649014735487006),(951,3547457),(952,14647165200672710262850),(953,111234162421339913628229664),(955,10551785325185745502233),(957,14942313105852063088706),(958,15052993570294320398402),(959,1035908187906162790),(962,37782916796570231252451357),(964,1089951383434608754),(965,8966135553199758000274),(966,1508768004824694864),(968,3481935),(972,282280555275775397087943393298),(974,1080944184179867760),(975,2892119),(977,702641815480746012),(978,2842945),(979,2842911),(981,127008023134415),(983,1053922586415644778),(987,3023201),(988,1058462474624950472),(990,2842959),(994,896308694488260742),(998,3023211),(999,3416427),(1000,2974043),(1003,9039999100585275711690),(1004,2271899778577775247328590166507581),(1005,11585118278274758623261),(1008,134156727967970),(1009,1589814654229102662),(1013,35365286459720864111280180),(1015,98968060395688),(1016,114363102503051),(1017,16175128760),(1018,121509995208909),(1019,123709018464461),(1021,3416445),(1022,9003105606939157643476),(1026,1418702609883824188),(1030,1085489020191482032),(1031,27808651491857247890653210),(1047,684627416971264024),(1062,106108174057489),(1063,114363102470279),(1078,596756919013758955509357445152),(1079,986403230916870298),(1094,129207314809039),(1095,130306826453197),(1097,80273610948662),(1099,837749804301860922),(1101,864771402066083904),(1103,927821796849270862),(1105,963869287847886934),(1107,981864992377716826),(1109,1008886590141939808),(1111,34156139261156903793066016),(1113,11585118263981107462170),(1115,11584825526706189361181),(1117,11584848044704326213661),(1119,1135006073687965820),(1121,96718234826095207838384153),(1122,1044962122311327951),(1127,1589832797848731696),(1128,127008022667399),(1129,720663362091008147),(1131,1058462474557808840),(1133,1094495670428213395),(1216,133056342933559),(1224,133605361377478),(1225,864786795631353905),(1226,12322934001327489499206),(1227,13893189713),(1228,13893189833),(1229,3383583),(1230,2629919),(1231,1445673074652561430),(1232,12802603372845937917984),(1233,10551947470165694996502),(1234,129206509478033),(1235,8264979067335235330075),(1236,1094503917638443206),(1237,3383599),(1238,12986944725439260139551),(1239,1589788262728417302),(1240,3383611),(1241,2892091),(1242,8855473062466563088465),(1243,139104328925397),(1244,1058466873409683663),(1245,968389932254576791),(1246,118211393175687),(1247,113813212455110),(1248,13614206068893428342816),(1249,116562259992721),(1250,954876934080757899),(1251,11806425149669892284448),(1252,954876934013632657),(1253,118210788794503),(1254,1008911880251637793),(1255,1094477525801844870),(1256,123708951281809),(1257,1080987619922919581),(1260,118211527385238),(1261,102266997989522),(1262,139104596893867),(1263,2629947),(1264,309514328670813196232205615135),(1265,1139543212648366288),(1266,139104530088114),(1267,3121505),(1268,132506252337312),(1269,12952387614),(1270,963850593868234838),(1271,8670987639222433071242),(1272,6973580914923319853086),(1273,3514721),(1274,2892097),(1275,1445708812874547232),(1276,29319845686888028321480733),(1277,132506252288160),(1278,3121473),(1279,37783211921949165393018909),(1280,48663876447975390342250552),(1281,3383643),(1282,2892123),(1283,2842939),(1284,3416379),(1285,2580767),(1286,707150362641645626),(1287,3121499),(1288,1134987379708313724),(1289,14315123807345938333762),(1290,1040449725382910154),(1291,139103322218696),(1292,1053911039865626678),(1293,1414228693312036890),(1294,963857192078991494),(1295,12885614656),(1296,14362869824),(1297,14362591262),(1298,16912449623),(1299,139103053766856),(1300,16980533432),(1301,139104530219186),(1302,1094504467595583658),(1303,3383631),(1304,29319698112917294823981078),(1305,3416411),(1306,127008023118031),(1307,118211460325577),(1308,16980533480),(1309,1049456368438526038),(1310,1998905),(1311,8670893046035924484235),(1312,990912328639307915),(1313,1134992872366907451),(1314,8929061886975671803965),(1315,13893156939),(1316,1058472920455176331),(1317,8670987641972487217325),(1318,132505849684173),(1319,132505111175335),(1320,8486340030308973068315),(1321,3481969),(1322,2170465435547780508135207559380998),(1323,1135030266030686301),(1324,129206173802669),(1325,1135039063399211180),(1326,1080987070167130256),(1327,3383659),(1328,127007553347719),(1329,94905289007684416478355482),(1330,11806208971939372072977),(1331,6494024117452704669832),(1332,34156139382775536758947882),(1333,66499000473371151367766155),(1334,118211460325511),(1335,986406530189934742),(1336,7084382987553988771984),(1337,37783211921949166198521888),(1338,1634875391460737084),(1339,7674750867052342616200),(1340,1035946125621264467),(1341,1855518784631537696),(1343,19647258443769736931311642),(1345,2028404384168011861222355525255174),(1346,133605831188693),(1347,3121521),(1348,114363102060679),(1350,8265127720761850642528),(1351,9298167940976341516444),(1352,19647258443765338347929626),(1353,132505379938511),(1354,1058466323385409671),(1355,3121467),(1356,129206509420683),(1357,129207314800838),(1358,1139544862318485724),(1359,1139531116342493384),(1360,968389381894381715),(1361,1008885487811026975),(1362,1094495670428459155),(1363,3481963),(1364,32644945066126123295170586),(1365,139104060407989),(1366,11585073225236054728730),(1367,13355929156954310008879),(1368,7121204408759574691976),(1369,1393950400318465135298120220238428231199621130),(1370,132506252443855),(1371,1058466323049865370),(1372,139102516641949),(1373,1080943079768596527),(1374,14020088508102268911676),(1375,7708172341677700124820318760296474),(1376,127007553347785),(1377,127008694198473),(1378,118211393167510),(1379,8302003220902328230038),(1380,1094495120404332698),(1381,13577366650333239574576),(1382,127008023109834),(1383,968390482010407111),(1384,123709890977992),(1385,7084252354570109820987),(1386,1085485721589465289),(1387,134704336044232),(1388,116562259968199),(1389,8302025743299048464534),(1390,121510196510920),(1391,138554707345620),(1393,123709823377559),(1394,114363102093451),(1395,139104530170044),(1396,864792845294567576),(1397,134156526600392),(1398,1013427028307992727),(1399,16616688732438838669006218255830958086),(1400,58337054090517623562469515),(1401,1013428127953846422),(1402,132506252378321),(1403,128107333427404),(1404,15101173920),(1405,139104060407869),(1406,1058462474557784209),(1407,133605361377430),(1408,133605831123122),(1409,1094498968963555482),(1410,16376209577),(1411,1999017),(1412,79168461463583),(1413,95667175735327),(1414,995408229403074696),(1415,120410617782426),(1416,134155922596039),(1417,27808651491856696322809878),(1418,1099011915513651410),(1419,1292566082363932698),(1420,8634067138824709456076),(1421,11806479192865420607517),(1422,1099005317906882770),(1423,1135037413930541228),(1424,73752592532275843088703636),(1425,1085497268139204777),(1426,13356005721448725102666),(1427,1080977166776803382),(1428,132506654998704),(1429,104576031414278396255133725),(1430,9298244509318241820880),(1431,13577312604388730871887),(1432,10551803340134145040406),(1433,5756068777307792465944),(1434,12765709902292852490266),(1435,13960339531),(1436,29319845736440270149648410),(1437,13024333670019635044434),(1438,1139539913509396685),(1439,127008023109779),(1440,55616491349509745386070151),(1441,2974049),(1442,9298244509318241714379),(1443,309517654212968340240143417392),(1444,289712427268365146958739079202),(1445,132506252337354),(1446,134156593766609),(1447,1878069771875614780),(1448,118211594543305),(1449,8966176068551625236614),(1450,13356465095208189386826),(1451,123709018022033),(1452,7600923311624432263215),(1453,133597307232307),(1454,1139544861915447469),(1455,95662813659153),(1456,132506252337350),(1457,14430126215),(1458,113813011087441),(1459,9298244509318241714380),(1460,74054491540395679445123098),(1461,133605831123154),(1462,1292583126337929242),(1463,1035946125889749192),(1464,13577312604388260962352),(1465,1562802403186180128),(1466,9298244509318174712016),(1467,15906644173),(1468,130307229122760),(1469,9335137998564434337968),(1470,1094492920844198035),(1471,15503999145),(1472,37783212016548400826384464),(1473,73450914556265487358607560),(1474,8560329705974331457736),(1475,1040455772629491847),(1476,16376537319),(1477,129206576603275),(1478,13892198475),(1479,9335151511563212128460),(1480,139104530301148),(1481,129206576603341),(1482,11584965138294637936671),(1483,6788964831208191524912),(1485,1089984369185931311),(1486,12765561280205473407007),(1487,123708817023135),(1488,1094501717474189519),(1489,132505044361418),(1490,132506923425997),(1491,3514715),(1492,986403780672577675),(1493,9003002017000365203609),(1494,8707921672962785788108),(1495,1139544312227045589),(1496,129758144512075),(1497,123617277192009961460531234),(1498,123709286867144),(1499,4612172457219889520669),(1500,133606837903573),(1501,104576695564619044209549341),(1502,15680295474736128606282),(1503,1914091971287842864),(1504,1032515441575152628765896966170),(1505,134156726722611),(1506,1094498419207758029),(1507,72846525446938669354721487),(1508,1950094376806318112),(1509,1094507216106168529),(1510,10588994112040552849437),(1511,309519165923766794971811274812),(1512,1094495120404373705),(1513,1445706064028385306),(1514,16980050101),(1515,27808651527870649867649046),(1516,114856845130850747745271857),(1517,309520072064724675183499501597),(1518,4612208486017445355549),(1519,1292568831210225696),(1520,9298240006267967611082),(1521,76171292834334579537576138),(1522,76171182131347190535807180),(1523,14430027799),(1524,259998239548003133278107533346),(1525,15570641049),(1526,1445724207648178236),(1527,13577366650333239771216),(1528,9335133493865228107976),(1529,1022604971449958754996294475818),(1530,1139540462795325640),(1531,15503532185),(1532,1507445),(1533,958521),(1534,6494033124652764766344),(1535,1445717609772875824),(1536,34155991687204313848217632),(1537,1657388991886524464),(1538,12765709898993713274909),(1539,1139543212648267957),(1540,544757697290793403921059741836),(1541,14429085767),(1542,1022603456381929453790673100874),(1543,16376275145),(1544,1062978719844114637),(1545,29319808829428677921341469),(1546,827042477460455760500823244872),(1547,118211594150041),(1548,139103053611165),(1549,626471110829816136789755789499),(1550,837756402579759239),(1551,8597011493599558443158),(1553,11806353092076122865689),(1554,1089990971021230278),(1555,1089998118048161993),(1556,1085494518957662409),(1557,1558361475721682970),(1558,127008761372873),(1559,127008023060630),(1560,963853886832238615),(1561,9335137998014275797193),(1562,132506990485680),(1563,118210788843673),(1564,1139544311555875029),(1565,1139544311555596466),(1566,1058466873409224843),(1567,1058466873409249419),(1568,596756919013758955509357436960),(1569,1085496717980950733),(1570,127008761307337),(1571,7121294487350735511691),(1572,127008023134409),(1573,1139544312226996424),(1574,851282595832750218),(1575,8966104026352293486731),(1576,73450582456301171074187318),(1577,127008761258150),(1578,73450951463264434129682638),(1579,127008022642823),(1580,29319845686869884500394006),(1581,1139544311555645621),(1582,777500098112323837167787278395),(1583,15101001888),(1585,12765561280206010277917),(1586,1089990971021205705),(1587,9298244509318174744777),(1588,120960977158219),(1589,64079857652130375701569672),(1590,8855486620551492485288),(1591,121510733349021),(1592,1044962122310992040),(1593,9335147008512400982216),(1594,139104597278893),(1595,127558852821166),(1596,1085496717980852429),(1597,132506789249228),(1598,97318457368710),(1599,138554707345629),(1600,1135040163179454685),(1601,138554707419337),(1602,8892389116998885998797),(1603,114859759342597481028870176),(1604,986399382491603098),(1605,1139539913106604205),(1606,9335110968169972957372),(1607,15570837657),(1608,132506655146158),(1609,11806479192865622130720),(1610,1819511980663832616),(1611,130306356682952),(1612,11806479192865622065184),(1613,101716503879814),(1614,8560329705974398501038),(1615,138554707157193),(1616,127006881423459),(1617,1089990971021189321),(1618,1139539913106366621),(1619,139104396075177),(1620,7084346957107501006992),(1621,134705007132872),(1622,37783101313559912312864800),(1623,1094503917571203273),(1624,1139531665762648237),(1625,309514329630174497402702397472),(1626,936828446482432033),(1627,995412079841763528),(1628,1094503917638443182),(1629,1040445877025063113),(1630,913664732924815989599550169162),(1631,8265136760399987286172),(1632,133605831139541),(1633,1094495119531794579),(1634,12953190454),(1635,9298244509316899528908),(1636,133605092409491),(1637,1094507216374653102),(1638,132505111306409),(1639,103916332540050),(1640,2312442302471184555697872650256401),(1641,121510196502728),(1643,133605830336563),(1644,34156139369260888915304480),(1645,1085494518957662415),(1646,94909679945346522674585626),(1647,116009685147786),(1648,309514329630138468605683433504),(1649,1094503917571096746),(1650,14020088505352482938909),(1651,309519165923712737481087778833),(1652,113253321924639),(1653,123615100291544634567647238),(1654,114859759342597481028821024),(1655,37781330205425513064038426),(1656,123709890822301),(1657,123709018407069),(1658,11806208973589042167833),(1659,79170139242527),(1660,98967590600758),(1661,29319808829438021958082586),(1662,113253321793553),(1663,11744493598),(1664,43434333552657),(1665,309514329630138468605683425297),(1666,10670833718),(1667,4295409694),(1668,53329938096145),(1669,120960977551507),(1670,12952453150),(1671,8634058125027915120778),(1672,1589821252104241226),(1674,7674741838960152158348),(1675,869298643206905910),(1676,139102986313901),(1677,37782916841612276182507549),(1678,133605830910133),(1679,113259361779759),(1680,1139543210836074669),(1681,94905289007702009469853725),(1682,7674777865008324853814),(1683,869296444452053046),(1684,1040448076048335047),(1685,5829873742162616893457),(1686,309519165923766777377276010522),(1687,1139531116342476954),(1688,4665429634943577759864229121458310),(1689,118210788909194),(1690,8265082710607321956496),(1691,67707778714526292569571424),(1692,98416425255046),(1693,1094498968695120058),(1694,1094498968359354514),(1695,1053962173465280650),(1696,118211392749703),(1697,1094498968963571890),(1698,1094498968963571893),(1699,8966135553749580988562),(1700,579422437386256546727319519370),(1701,118211392823431),(1702,8043748777478558138458),(1703,1040455772025503878),(1704,720663362091008139),(1705,8043465016613079097377),(1706,11806208973588706598929),(1707,76171182131344440615600298),(1708,7932816107608877383704),(1709,1040455773166624934),(1710,120410416431258),(1711,1040449725651321031),(1712,8523413693780991524998),(1713,76473561110659443088392348),(1715,127008023109782),(1717,128107534688406),(1718,96718677547955175890878481),(1719,117657945956491),(1720,132506655146150),(1722,1013431426220679325),(1723,1013431426086076573),(1724,123708950970525),(1725,123708951314577),(1726,139104530292962),(1727,129207784546474),(1728,1080977169931173935),(1729,113260302041135),(1730,927828394321231919),(1731,113261375897744),(1733,1008893184392683567),(1734,515045322516402924517489442863),(1735,8264843975289668640829),(1736,1135039612953428137),(1737,12987070831177165439005),(1738,911186135677808726171221499951),(1739,14631485530),(1740,134154445988024),(1741,864777995175854127),(1742,927847086958313519),(1743,1089970077414260850),(1744,837768498281513018),(1745,810742502202261534),(1746,864790096045736000),(1747,9298244509318241452204),(1748,1094503917571063974),(1749,1094503917638443174),(1750,995415378779332754),(1751,7416311777694326096007),(1752,1139539913509134509),(1753,1080977166776803345),(1755,1085495068646342832),(1756,927843787483856943),(1757,12322906976431257542726),(1758,8634062630277010899082),(1759,79170139242543),(1760,9298172442926768193692),(1761,139104530301116),(1762,1878131345130750012),(1763,9335151511563211866284),(1764,8633787863964255625246),(1765,1135028616763613340),(1766,968389379210018962),(1767,123709286916241),(1768,1067481219825541326),(1769,139104530292967),(1770,1139540462124204220),(1771,990912328102027403),(1772,8265100726655300206736),(1773,1085497268139139241),(1774,10603913246),(1775,12987016787981905813536),(1776,1094498969366208720),(1777,133605830893749),(1778,7416311777694326096017),(1779,1094498967956816050),(1780,132506990731440),(1781,1049465722005807314),(1782,7490215850328657715346),(1783,8892393620597372297385),(1784,132506252443860),(1785,10604142622),(1786,16241639454),(1787,16980287657),(1788,117658348216350),(1789,1099005867662516396),(1790,8043492043707663343646),(1791,12765628834750780792858),(1792,1085484072456257681),(1793,132506788806686),(1794,599232500292500700848365093064),(1795,134156727967975),(1796,15237492523033526919179),(1798,8043492053604476100638),(1799,127558852821179),(1800,133605830836307),(1801,139104060145757),(1802,127008761045161),(1803,8117274542246028476477),(1804,9298212923638247186507),(1805,118207903088787),(1806,1049465171444646094),(1807,941344690761965702),(1808,7121294485151041167390),(1809,8892199937224012447774),(1810,1085491219281461295),(1811,869296444452093982),(1812,1058432781501906974),(1813,1053962173465305226),(1814,6678437513345541177480),(1815,118211594494136),(1816,900812294585450633),(1817,6789217058629136621704),(1818,113259361779743),(1819,123709353820320),(1820,815239504021627016),(1821,8892375602350840471697),(1822,716156463526002742),(1823,37783211921949165929889821),(1824,129207314800794),(1825,981899631557959818),(1826,309519165923789313519502458912),(1827,7084252339176946802713),(1828,7121168378859754864656),(1829,7674638263316085186705),(1830,8707921672960638042284),(1831,127556033904821),(1832,8265069165717538734161),(1833,129207314800841),(1834,9298240006267967209642),(1835,626471412470831097305934168220),(1836,1058472370632253579),(1837,12765628834200420999194),(1838,1562817797959680060),(1839,37783211917454912755327005),(1840,1049431082355728518),(1841,1067447680156934282),(1842,1562807901146923050),(1843,995415928602190022),(1844,124806650757288),(1845,6641602578041531351174),(1846,1099011914909573335),(1847,133605361377415),(1848,1012654900665982928595003260938),(1849,1058466323049701515),(1851,37783101309053563100954672),(1852,16980287672),(1853,14027399352),(1854,9298240006267967250602),(1855,5829819707764255350814),(1856,5829869268256850755614),(1857,1040418382992457758),(1858,15503728809),(1859,1094495120404078731),(1860,1098983874275639448),(1861,810742502202212376),(1862,1053941280395296874),(1863,810742502403670154),(1864,927840490828922958),(1865,139103322046624),(1866,1139509673315336247),(1867,264946977058585753522872246294),(1868,126453636219014),(1869,139101912760504),(1870,981870484633411611),(1871,1085494518957326504),(1872,12953460851),(1873,139104530268344),(1874,8265123242997524987979),(1875,1089951383434608695),(1876,1053944571010342955),(1877,995413728840712327),(1878,1008905284121591904),(1879,711654509138894875),(1880,6862891406993494630427),(1881,1008885483583037465),(1882,1035926881885814886),(1883,1053929183887835183),(1884,1085495067438088337),(1885,1094502817254269082),(1886,1094495120404390089),(1887,10551803352778528759833),(1888,1008919572671488031),(1889,11806425149670160719904),(1890,11806208974138932191257),(1891,833265447470293131),(1892,117570950840342602533978122),(1893,16242098231),(1895,8855301942176215605295),(1896,8855301948225745174700),(1898,102266662445195),(1899,594274090083935937877033230476),(1900,118211594313875),(1901,123709018071193),(1902,1067467472507240593),(1903,963857191340261423),(1904,123709823811791),(1905,123315045737123898500644930),(1906,1058470171944239243),(1907,7895990152011029422129),(1908,1062978718568915114),(1910,64684431138816591129526358),(1911,56825417187140972093513867),(1912,8375664068916520566918),(1913,12765583798204147130397),(1914,106390084321065885076029457),(1915,7674638254519522304136),(1916,1085496717913841871),(1918,963883579619328031),(1919,1094503917570875561),(1921,1085496716705767594),(1923,64684172933940255078326358),(1924,16309035189),(1925,123708950970513),(1927,123705796829329),(1928,96768768655403),(1929,15436791894),(1930,16376111285),(1931,1067482319001608397),(1932,15101198369),(1935,123709286514833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b60a68a1b0459 0x151a14ec44b1739 0x1892164c7290f42 0x184a1a9c2a3055a) (w 0x9ac3158e091566 0xb3c1f2876514be 0x192c63d43818732 0x38021d5c66f0ce2)) (q (w 0x151e1d5844f89ae 0xdea2ddc02b1ded 0xcac31b864b84d6 0x11ec28987eb042e) (w 0x26c43fd86d10d9e 0x32cc3b287670866 0x15b41cc83e519c2 0xbe417988a2842f))) (q (q (w 0x294c25886608c6f 0x17e426e86708ca7 0x19de0f2819a89bb 0x2f0237cc6a51b8d) (w 0xc4440d47418ae2 0x112c557474d859e 0x1d5e26d8a168ea3 0x16f23afc1f30b71)) (q (w 0x19c0cf477595ea 0xec41da8cf88ef3 0x1e862fd8eb88f2b 0x21623dfc087128d) (w 0x180c47847c1810e 0x14bc4d747ed99f2 0x2f5a46acb390b56 0x235646a852b0a5a)))) (q (q (q (w 0x189247ec56d0d9d 0xe9c42c46458c8a 0x25560438940929f 0x26be34386890fc1) (w 0x275615882a91bd1 0x19124ebc0871095 0x3674002464584fa 0x2a0603c882894fb)) (q (w 0x2092545c4430071 0x2abe6d988190962 0x17aa559c07b104d 0x20c0a54ae18bfe) (w 0x2f5e04389449733 0x308635b86b311d9 0x134430182f90ce1 0x3356674887098c3))) (q (q (w 0x3bc4164d138d6e 0x222a077c52901da 0x3a3a6b2c947010e 0xdac3604d69801e) (w 0x19047744d738d4a 0x36ce46b861e9b13 0x3ab26dac4ab092d 0x1972700c3b70766)) (q (w 0xbe43f74e098dee 0x1f440e4e0b85e6 0x3a3e04388869ceb 0x18925b8c2cf16e1) (w 0x1edc6ef4ecd88ce 0x233c6ef4ed396e2 0x112c59a4ee98962 0x20a42b6881c9dd7))))) (q (q (q (q (w 0x3836706888a9def 0x3bee6ef89f5138d 0x2352780c0791039 0x12cc68148d5829a) (w 0x2162681c81111ea 0x21c4394f0580fa 0x1d4c1b24f0d91f6 0x24e40a188589e37)) (q (w 0x1b3c23d87d89e3b 0xbcc72547d98d96 0x3bb60ad8eec9c97 0x66a790c4ab0139) (w 0x240b74f2380ce 0x240bb416f800e 0xe4415a4f25800e 0x3ca60a688dc9e4f))) (q (q (w 0x272795c64317e1 0x1a40cb4f2d806a 0x3c8e1e38f229e5f 0x107e24b80bf083d) (w 0x3cc62c180df032d 0x662799c0dd0251 0x114279ac0dd078a 0x17ec33840498092)) (q (w 0x3cde38480f888a3 0x266c50487650089 0xf1c6e140458e36 0x1d942d34f398c86) (w 0x1e8617c87a08b4f 0x3cee0ad81571155 0x66a79ec05d0139 0x3a944b5441f883e)))) (q (q (q (w 0x1bac387814e9e7f 0x377c478414f816e 0x7340ea88088dd7 0x380c04788868e1f) (w 0x1ac47144f418bde 0x11242a84e298d6a 0x1a7436044498aa6 0x368a7a2c36b1e87)) (q (w 0x250a7a3c3b50762 0x377a7a4c9410c56 0xec445149f593ea 0x3d3603e88289e97) (w 0x37c0984f4f928e 0x289651289569ea3 0x2022789cc211e25 0x443d14f5380fa))) (q (q (w 0x1afa7aac00f0016 0x4b27abc3730bfe 0x443ce4f5981be 0x21627adc00f0016) (w 0xac46d34f5d839a 0x15b44af4f5f8cda 0xabc0cb4f619312 0x33c4ed42af8796)) (q (w 0x26a067c68b0d1a 0x200c3674f63855a 0x3d9e69a87549ecb 0x36ca1d7c3af10a9) (w 0x1fba7b4c40b0c82 0x1a7435f4f6b876e 0x3dbe0da88549edb 0x1d525cac26b1729)))))) (q (q (q (q (q (w 0x15bc5954f718c8e 0x9ac7328b9c9657 0x3dce0ad889a9ccb 0x9647bac2a31ad1) (w 0x3c0088ea69eef 0x23b2753ccf90016 0x23ca7bcc6b10d5a 0x214a4c0cf791302)) (q (w 0x21c4424f7b836a 0x3dfe043887c9efb 0x1e2a7c0c0871be9 0x24e27c1c7ef0022) (w 0xbc47344f859efe 0xf041de8e689f0f 0x20227c5c5ff1f13 0x371a7c6c1b5037e))) (q (q (w 0x221a1dec225077a 0x1fbc3c54e7f9cfe 0x1c0e381888a9f1f 0x3e46484826b1309) (w 0x34ae7c68d2b1015 0x19ba7c6c1b51661 0x38a44384dc59b8a 0x20a403d888a9f27)) (q (w 0x217a7cbc9471f2b 0x1e443f4f998362 0x3e760df83229f37 0x3e7e42281d3123d) (w 0x3e860e081bb106d 0x3e8e0e081d31059 0x3e9641986b51081 0x3e3e0088e691f1d)))) (q (q (q (w 0x44007800b114d 0x6ec0da882a9f4f 0x20b40e3884a9f53 0x7ac6c14fa99f52) (w 0x21642bb89469f57 0xbbc17d8f5a9f5b 0x6fc0e8882c9f5f 0x202c0dd88069f63)) (q (w 0x3d244a34fb19f62 0x251c7a486d09f67 0x3ede04389109f6b 0x6540cd852301c1) (w 0x7ac17783f69f73 0xefc1dd8fa69f77 0x3efe3f78a2a9f7b 0x18927e0c4ab14c1))) (q (q (w 0x121402c4fc394b6 0x3f1e0f580a09f8b 0x1e627ddc3bf1f75 0x16ac05c85430a8a) (w 0x28cc3d88b950aa2 0x1c6c4cd84751412 0x6ec4d18b130646 0x25927e4c14d0ada)) (q (w 0x16627e5c90d029a 0x34b442c4fcd8916 0x311e1df8c469f9f 0x3f46486826b1311) (w 0x10843d5851d1849 0x3f5614386269fa7 0x39ae007800b1cd5 0x6625aec3c116b9))))) (q (q (q (q (w 0x17ec6d34fd783d6 0x3f6e11082f71fb3 0xfda7eec4b11071 0x21727efc1e7188e) (w 0x2827f0cb311346 0x2af44b04fe385de 0x193c2468edc9fcb 0x110401d464f8ca2)) (q (w 0x3982328c09b0142 0xacc7314e6184be 0x125615984949cc7 0x3562767c2b71d9d) (w 0xbd47d74d598202 0x173e2e78be89f5f 0x18e214cc4070531 0x79478745d18ba2))) (q (q (w 0xc1e0da83068c73 0x2bba14bc213052d 0xe645a34205840a 0x151e179854695df) (w 0x376208bc1cd022d 0xa9c6b44b47880e 0x33ee0a18cfa97d3 0x20e26ecc62b12d5)) (q (w 0x3fa64038fe780f6 0x214a7f5c14310d1 0x16e27f6c8ff0ae2 0x6dc4044fef8b1a) (w 0x2cce599882c9fe3 0x3fce44581af10d1 0x3fd644381af10c9 0x3fc27fbc3bb1d59)))) (q (q (q (w 0x25727f8cb33035e 0x24fa7fcc8610286 0x3e6443f4ffb80f6 0x4c2695cd2b103e) (w 0x211270fc5bd1c3e 0x6bc42f4f999fea 0x3ff603d88229feb 0x318a7ffc40d17cd)) (q (w 0x26c4501837d1786 0x400627e855c9787 0x219a45bc3a1116d 0x373a801c847035e) (w 0x31242054af395e6 0x14ec57c8d5e9893 0x2d862108b60a00b 0x2e52712ce250b79))) (q (q (w 0x70c4054b958612 0x2cce7f88b331096 0x201a7f8c07b1025 0x37fa803c82d00f6) (w 0x50c2b78ddf140a 0x3abc74e887ca013 0x220c5988860a017 0x403e1058e54a01b)) (q (w 0x40467d08fa310e9 0x20d2809c1d11029 0x1a3a80ac8f703a6 0x17433b50178a42) (w 0x406602b84a48cef 0x128a80dc4b11b75 0x794777501d8996 0x21540ab8f72a03f))))))) (q (q (q (q (q (q (w 0x5860b08875036a 0x20da39ec73d07c9 0x7940944f73a026 0x3dbc43a501381b2) (w 0x3b961428ee49edf 0x652810c4f50d1d 0x704425502383ca 0x21e27b7cf6f039a)) (q (w 0x1582812c9110382 0x70444150278b12 0x7043b150299236 0x3dbc0b081572057) (w 0x40ae815889a82c3 0x3e9a3dec7bd1b75 0x794050502d85c6 0x2d962238b64a05f))) (q (q (w 0x129a5bdc6d916f5 0x2846c150319526 0x128654984a0a067 0xf2281ac3d90009) (w 0x3343495037867e 0x74c40350398196 0x37fc43c503b83aa 0x56c0b0503d910a)) (q (w 0x13445c541619ede 0x1e8e0e687a2a07f 0x2052820ca850b31 0x72e38788550396) (w 0x8b2387c3091c21 0x395a708ca090732 0x7b46c14c7598ea 0x408634f90209caf)))) (q (q (q (w 0x2baa821c533094d 0x13d429c50458d36 0x1572824c173208f 0x147c095504b88ba) (w 0x413e66984a4a09b 0x1392828c15b00b1 0x27f464c5053993e 0x1fde3fb840aa0ab)) (q (w 0x2cfc699820f1ab5 0x412c58c50578842 0x4166167865ca097 0x21e442c88b711f5) (w 0x2c64233855ca0b7 0x417e52485caa0bb 0x352600680c51a91 0x360c830c3d10009))) (q (q (w 0x3be07780f0a0c7 0x29b450a846520ad 0xb0400e823881e3 0x19c42f58445149e) (w 0x155c5f0401d8bf2 0x48c5148dca8bf3 0x12d46734a1583d2 0x238c477881111ba)) (q (w 0x201a832c8f111ea 0x13e458c50678392 0x73c40450698812 0x414664506b838a) (w 0x419e833882a9993 0x39da807c21d201d 0x107429b506d85ba 0x403e107900e8a6f))))) (q (q (q (q (w 0x1c261ec1671879 0x1c604e80a30556 0x2642837c3a71579 0x1a5453950719abe) (w 0x41ce36286bd06b2 0x1b045838ae90d19 0x8be117873ca0eb 0x241c484906f1219)) (q (w 0x41bc4ab507790a6 0x41e642d895112a6 0x17dc2f3824d1b21 0x2b8c29c507b9d3e) (w 0x41f60ef85b895c7 0x2ee483fc4f516dd 0x1a9c1ba86c4a103 0x420e5c48b7f0bee))) (q (q (w 0x421634c83f315cd 0x146c29087ab15d5 0x42261ec8d60a10f 0x14d2845c46f0951) (w 0x59c3c4508d8872 0x41b61d3906ca11f 0x2372848c6f707c1 0xdf2849c81119ce)) (q (w 0x171469e50958266 0x1254312509796de 0x23c420888dca133 0xd04071509b91ea) (w 0x2eb284ec12b025e 0x41ac833509f8c76 0x1ef63de8dfea0cf 0x23bc4288d2d11e1)))) (q (q (q (w 0x37fc4b2506b91ea 0x2592850c989128e 0x12142344feb9fd6 0x3f967f2895ea147) (w 0x1fec51990a10aa2 0x1e6c1238726a14b 0x326467682910ba6 0xf8c367850f09e2)) (q (w 0x33bc135895489e3 0x25563158d1a8f37 0x245448e89111246 0x218a68dc91f10aa) (w 0xe8442c885d1bfe 0x1c6c5048a3306fe 0x221a853ce9d1fc2 0x21e4442884b12aa))) (q (q (w 0x2e427850a990fa 0x6f40d9880889e3 0x20e44aa883ca157 0x42a40d78f991086) (w 0x42b603d881c92ab 0x3fc2857c14d0aa1 0x1e9c85750b183da 0x180467847a79346)) (q (w 0x27ea859caf5165a 0x42d667888732162 0x237c85bc6b51235 0x1eb43b78c992173) (w 0x338285dc44b0a9e 0x25ac48e88230966 0x3f3285fd0bb217b 0x9ac25f4fcd968e)))))) (q (q (q (q (q (w 0x250448888e32183 0x43160d685aca187 0x239c863c6b512b9 0x20fc759887ea193) (w 0xc8c4b54eb39f62 0x409449d4fb19d2e 0x25ac0e0891ca04b 0x43360e08914a197)) (q (w 0x20623dec14d0f79 0x433e49d891103aa 0x434640e81d51229 0x170a869c1d51045) (w 0xc9c1a890d58162 0x268c1be824705aa 0x1c8c37d8c9907c6 0xe647da88030ede))) (q (q (w 0x250c49c8911029a 0x2af286bc879127a 0x21fc1cc8b9d141e 0x25b44ac896b1d4a) (w 0x433443e50d9922e 0x436e8658884a19b 0xbb486ec0870009 0x43865018dfea1bf)) (q (w 0x1ec00282ed1029 0x326442a88751a46 0xbb440e4d23858e 0x3a743cd807b000a) (w 0xb1c43e8965122a 0x438e6788d1a8f37 0x43962258eaf101d 0x215441b81af10e9)))) (q (q (q (w 0x43a60dc882aa1cf 0x203a4aac9552152 0x112c875c1430742 0x3e940e990b8a1db) (w 0x354e6a98914a1df 0x32cc48f84b10b61 0x143c3188b488b63 0x1b4412388b512ee)) (q (w 0x33b46498abd11fa 0x18ac1bc450f8732 0x16c4287891f157a 0x1dbc6ff844b0a9e) (w 0x1ec452f8a030f76 0x143e2d587b30ff6 0x16c648a83991fc9 0x32ce4a3902521ad))) (q (q (w 0xa764b0829d110d 0x280c22583791bfd 0x283c5dd437994be 0x2434483885320ee) (w 0x1f6c35a8cd09fcb 0x1bec6aa8cf501a6 0x318c3d6876f0e2e 0x24fc41c881909d2)) (q (w 0x6b40ef81e116de 0x420457a8dc116ea 0x19d42b38dcb10b2 0x251c1cc8939127a) (w 0x33c40ed89fa81a7 0x124454285a099a3 0x24fa6aacc550b8a 0x34c4718d550d6a))))) (q (q (q (q (w 0x34e66883d31222 0x112c13590eb1ea5 0x318c3d28d6c9ea7 0x1e967a988631046) (w 0x21547a9c26b21d9 0x13a473a87a5123a 0x2dd40d681e116de 0x159c8408af51b82)) (q (w 0x372c1ec800501a6 0x112c521880e8f4b 0x25944918feb1fa2 0x34c2b387a51312) (w 0x33441bb83d9000a 0x180c65440d387a6 0x121464286250cde 0x16842d981e116ee))) (q (q (w 0x35545b7851b1b82 0x1e961e983d91b96 0x2f0a069c0d319a2 0x324c53987650d2a) (w 0x29e472f4ca98742 0x1b0436286950bee 0x29e60d98ca906b2 0x39485381ad1c49)) (q (w 0x2e9c63184e90a72 0x14531826b0eb6 0x250453c891107a2 0x24e443c88591e3a) (w 0x9ac8724a79928e 0x33461cc8f7d1953 0xbb470190bb1ff9 0x2dbc33784e9058e)))) (q (q (q (w 0x2dd459681ad16ee 0x420457a8dc10b42 0x372c53c8cd1000a 0x19ba668c0d30ace) (w 0x16840d68b771a46 0x1bec8408af51b82 0x24746ff87ad0ede 0x372c53c8eaf19a2)) (q (w 0x19ba668c56701a6 0x2bd42d0879b16ee 0x245442e81b32102 0x372c53c8cd110fa) (w 0x212a3cdc56701a6 0x1bec75b808714c6 0x2dbc27485510f5a 0x2bd46e08b7503ee))) (q (q (w 0x372c53c8eaf2102 0x1e6c1e880050ace 0xf440028f7f01a6 0x34c6e58a790f36) (w 0x94162479b8ace 0x14ec26f82ed165a 0x98c00280e51052 0x43946548e9700f6)) (q (w 0x21a44458a430366 0x4372531c5671312 0x298c4918ca987a2 0x29e43cd89651116) (w 0x1e6e6e580d30ace 0x19bc1f882bf07b5 0x16cc5bb84850c4a 0x2dbc28d8dc10b42)))))))) (q (q (q (q (q (q (q (w 0xddc6e5879b1aaa 0x3ac4cf43f181a6 0x3614002479b9d8a 0x20e43cd88e294c7) (w 0xe644fd81ad03d2 0x21e44888cf1029a 0xdd253cc9471272 0x1af436282e90d3a)) (q (w 0x7a467886010532 0x334603d881496ef 0x2dde6788b7713f5 0x1d9c3fd875d027d) (w 0x1d761cc880b1ada 0x1d7250dca1b1781 0x2ddc0028d9b010e 0x6b42c68af50ace))) (q (q (w 0x3e5467889fb03da 0x33c44fd81ed14f2 0x27ec0f783f101a6 0x85a069c3f119e2) (w 0x24f40ec8819059a 0x3b7432a43f1924a 0x24fa32ac66f0922 0x166435a85211712)) (q (w 0xb3440c86550916 0x9ac47184bf058e 0xf6400283f11282 0x34c2ce893b1272) (w 0x16621f8c6750cb2 0x430a3aec405080e 0xf640028655058e 0x305c28d85990916)))) (q (q (q (w 0x6b486781d31072 0x2444069893b07e2 0x1b3c163905487e3 0x41d424886950cde) (w 0x2dd428d85c70b32 0xe642b381a70a72 0x16740ec8fcd03ae 0x12fc4084a7981a6)) (q (w 0x2dde85e826b00fa 0x208c3148a750ea1 0x2ddc16382cd0cde 0x159c7e68e750732) (w 0x18545ad854e94eb 0x26c4225826b0c96 0x85a30aca5f1406 0x174c30a896b125e))) (q (q (w 0x1d943b387fb0d9e 0x2d6e1cc86751932 0x6a419083391ddd 0x2a1429c868f041e) (w 0x3aac28d85230a42 0x167432a848b0b32 0x239a32accc90eba 0xb1c5ad895f2182)) (q (w 0x19642b38a750caa 0xf6400283f101a6 0x1b3a53aca7906ee 0x1d943fc83e117f6) (w 0x2d6e869896a94f3 0x18543fc8bd914f1 0xe642b38fcd16b6 0x25f41b587f296b7))))) (q (q (q (q (w 0x3a340e986b51086 0x29e430a896b11de 0x195416382f905e6 0xfc4069856716b6) (w 0xe641bb83d9000a 0x12fa53cca75035a 0x124c0508b5b858e 0x146c47385990916)) (q (w 0x354c868826b182e 0x6b453c895912be 0xf6400280d314ea 0x29e634e8b8894eb) (w 0x29e436085c71bc5 0xbe41798da50d3a 0x20542ce81d90caa 0xf640028a7500fa))) (q (q (w 0xfc61f880d306ee 0x40ec41f81cf103d 0x2dde664909694eb 0x23ac473821711d1) (w 0x98c1638b5b11c2 0x124424286250cde 0x2ddc28d85990916 0xddc33a83d9000a)) (q (w 0xfc4069875d0cb2 0x23a41b590ee97b3 0xd4c5ad86c10fda 0x19bc335868304c6) (w 0x121462a861f0c4a 0x146c2cc848b0922 0xddc1ec800516ee 0xfc4069875d0cb2)))) (q (q (q (w 0x315485b47ed97b2 0x2ddc28d85990922 0x34c3ae837711be 0xfc61e983f10fda) (w 0x22fa3f6c6b51305 0x195417c82f314f2 0x3d3c0ec88f50fda 0xf6400280d30b3a)) (q (w 0x1fb232ac3f106ee 0x146c2cc849118aa 0xddc32a88f516ee 0xfc606983f10eba) (w 0x14e42ef80fd1a79 0x326448846558a6a 0x1eb4163876f217e 0x380c24890af0cde))) (q (q (w 0x2dbc54284e90b32 0x2cb43ae8b750b8e 0x3f342b383f1139a 0x310486347ed81a6) (w 0x1fb44ac891511ce 0xfc406989cd0ace 0x384479f8b9c8fdb 0x1d943b38e031406)) (q (w 0x2ee42cc4b5b9932 0x2f665ba8b778916 0x2cb433782c716b5 0x2a142cc848b0922) (w 0xfc42b38bd90b8e 0x1ad44384b5b81a6 0x437c3374d239106 0x2a142cc848b0922)))))) (q (q (q (q (q (w 0x21f449c8c410b8e 0xfc42b38b5b12b2 0xcd25adc7ed01a6 0x12bc176866f0c52) (w 0x16ac00284ab095a 0x1ec43fc80870b5a 0x24740a68dff1406 0x2444487891710ea)) (q (w 0x159c5ad8919122a 0x1fb406983f10cea 0x2ddc7018b2c9233 0x16625adc3f101a6) (w 0x19bc347848b0a36 0xbb418486950c52 0x141be86cf0da2 0x280c13586fb0ff2))) (q (q (w 0x112c6ff880f0f5a 0x2dde2b390cb029a 0x124433782ed07b5 0x171c54285990916) (w 0x1fb41bb8b7716b6 0x34c1f88919204a 0x151c6d34b5b8732 0xbb45bbc5f71772)) (q (w 0x2d6c1f890b914fa 0x43344ac47ed8fda 0x34c48c87ed14fb 0x124482047ed87e2) (w 0x1eca48ccc550b8a 0x33842d682c71b8a 0x21fc43c880b0966 0x1bec66e4b5b8732)))) (q (q (q (w 0x1664401851b0a42 0x159c31484910da2 0x1d9c4d88a1a99bb 0xb1c64c8a1b8eca) (w 0x2d6c0a68cdd0cde 0x2d6e1cc85671f9a 0x2dba6a9c3591925 0x37162cc8d9b8a36)) (q (w 0x24ec49e8925042d 0xb1c17690df000a 0x277c64942178cb2 0xc241ac8de386fa) (w 0x146c290868f0d82 0x85c337848b0b32 0x2d6c7c9814d19ba 0x34c3f683f10cea))) (q (q (w 0x3e4c3f642178732 0x1ad44744b5b87e2 0x2d6c0e08cdd92d2 0x34c3f68919042e) (w 0x1fb448c90b8842f 0x432210bc21701a6 0x85c06987ed1232 0x1fb6245880c842f)) (q (w 0x389c7a1480d9b8a 0x1fb45adc2f11c46 0x2f642e38a850b32 0x371610b83f101a6) (w 0x1fb417d82eb14c5 0x1fb417590dc94c7 0x1ad475a42eb94c6 0x2a14175859894c7))))) (q (q (q (q (w 0x34c6e28bd90b8e 0x2032175c21707e2 0x85c1f8875d16b6 0x203606982eb1232) (w 0x2d6e49f86b511c5 0x85c4068dc59952 0x85e06982eb1232 0xbc41fa8f431cd1)) (q (w 0x12443f6861f05ee 0xfd628d865485d7 0x124c24582fb1f8d 0x1fb42e390408cab) (w 0x21c00282ed17b2 0x251c445807b1052 0x260c35a88f4901b 0x34c40689191c47))) (q (q (w 0x3ed2069c21707e2 0x1b3a10bc9110732 0x36ea1f8c37d19ae 0x1fe429a8a2f081a) (w 0x12c45e78abd09d2 0x335e26d85bc901b 0x32644d1824721a9 0x75c0d54e259926)) (q (w 0x3ade3d98dde9ceb 0x11f2777c5010641 0x16f223ec58d0b22 0x303e57581db181e) (w 0xd6421f8f191925 0x3d0e3418be09e7f 0x3d3e4a18fcf1281 0x26144328f9121d9)))) (q (q (q (w 0x6b462f4f7d86ee 0xb3c1f08c9906b2 0xe6450d8f4f1efa 0x2af430a87f898bf) (w 0x3c7443188651efb 0x438c1cc8c5f0286 0x317e2b38dcb1aaa 0x17f420d86831939)) (q (w 0x164423e8cf11892 0xf640028c5f0b1a 0xa4c7124c5f81a6 0x416c1bf83510652) (w 0x3f8458d817d02fe 0x6cc39187170df6 0x24f410b88591006 0xe6475790a906ee))) (q (q (w 0x25541fa8dc08527 0x1af41ac8c93035a 0x23ba194c3770d82 0x3f845398dff06a2) (w 0x1fe40d687231406 0x14843678dc11006 0x286c14983290d2a 0x42a475790e30732)) (q (w 0x19d42b38dcb1aaa 0x1792149cc5f01a6 0x31242fe841b0d06 0xca62c8847d19e2) (w 0xa4e14983f58b1a 0x1b3c4b586530ffd 0x2e5c34a85ef0c56 0xf841ac86c10d8a))))))) (q (q (q (q (q (q (w 0xd645cb4653859e 0x250c48882cf15de 0x177c34647179e92 0x3e7c08089db0a76) (w 0x1b0435e83591926 0x1d943fc86cf0d2a 0x33244b689850c2a 0x25561bb83d9000a)) (q (w 0x25ac36784b11805 0x1dac30a87fb14a6 0xb3c32987650ece 0x18561ec800512aa) (w 0x185448f8f7d1239 0x18561ec80050e2e 0xb2c329c4370b9d 0x1f7456585a90cb6))) (q (q (w 0x18ac1bc84b10f62 0x244448f891d122e 0xe641ce839f1132 0x17541ec80050c2a) (w 0xdfc278837c8597 0x1eec3d986fb214a 0x13c66ef89e71bbe 0x16b4257c4af0f31)) (q (w 0x1db450189f30a9e 0x91c5a446158eca 0x18546498c9919da 0x18c4225850f0a26) (w 0x144e36886cf0c5e 0x16b428684ad095d 0x200450189f30a9e 0x112c28785130ff2)))) (q (q (q (w 0x23c1248652895f 0x1ec43ee8acb0b52 0x245c31583790962 0x2264488891f123a) (w 0xde61cc839d073e 0x12bc37d80b106f9 0x7043d6871b1346 0x221c14e814d1c22)) (q (w 0x247c33a88b512ee 0x13c21cfc529101a 0x22140a681c11436 0x19d44588985123a) (w 0x23c2068ca0895f 0x297c5298dbb0c1e 0x12c43fc87ff145e 0x13c62258abd0c56))) (q (q (w 0x4364659839f095d 0xa4c48c83790596 0x19d42b385290baa 0xd7c539429381a6) (w 0x78434a8fa520ca 0x370457581ad03be 0xddc2b38dcb1a36 0x25f435a88ee83bf)) (q (w 0x280c2a7844b0597 0x303c34a86cf0ff2 0x2a1469e84e903be 0x2d6c06985670b8e) (w 0x77e14983771992 0x2dbc5758cd31e85 0x77c14980d31b96 0x153c2238f4286f3))))) (q (q (q (q (w 0x1fe42748a03073f 0x1a5421c86cf0a6a 0x33c40ed8c0f0b7a 0x34c2b381df06f2) (w 0xe6485c41df8526 0x77e14981df06f3 0x13a434a8e5d215d 0x372c8548b6f15d6)) (q (w 0x1c3c85744af8ace 0x53437d8a0306fa 0x85c43c88030ff2 0x1bec3fc83f0842f) (w 0x5341f8c7ad1406 0x276a14ec887053a 0x38bc349850f818e 0x2f3c14e45138a72))) (q (q (w 0x5341f890ae853b 0x144c274829d110a 0x171c2578cf1042e 0xa4c06983770ace) (w 0x1a5472f421783be 0x21645b78aeb09d2 0x3cfc35e429d9b96 0x3c644d143f18d82)) (q (w 0x14e429a80e50872 0x1c8c50190af09d2 0x1a5436788030ff2 0xa7467883f1095f) (w 0x244443c814d1436 0x77c14980d30ace 0x2dbc5b48aea853b 0x144e2b38dcb1d5e)))) (q (q (q (w 0x7b444385bf1015 0x286c2de8a53029a 0xfc42f7843f0ed6 0x28042de43f18d7a) (w 0x14d4717843906b2 0x16a4274839e8b53 0x1a5436787f91406 0xe7e678856707e2)) (q (w 0x13a42de81ad0f4d 0x35ac70e843f01ca 0xfc425786bc87e3 0x144c678839f10ea) (w 0x34c2b38217053a 0xa4c1bc81df0526 0x112c5f082ca83bf 0x1b3c3fc8a030a9e))) (q (q (w 0x13a42b386950d06 0x166424280d315d6 0x1d745ad8b6f0a36 0xa4c1bc829303be) (w 0x2af45078dfe83bf 0x39ec34185e8842f 0x77a149c5fd0836 0x21c7a7429d87a6)) (q (w 0x3abc2b383d1000a 0xa740698d552152 0xa4c2de437983be 0x7bc678847d1892) (w 0xf441bc858d0b22 0x2824116429383be 0x1af42ef868a845b 0xf447d5800486f3)))))) (q (q (q (q (q (w 0x238c0758fc8873f 0x24f443c89411072 0x1f347a043f19276 0x21fc442862b0ea2) (w 0x2e54346447d910e 0x39943d685c10df6 0x12be0a6844b1bfe 0x12c40dd80eb1f61)) (q (w 0x26144b5884311de 0xdc41f8847d095e 0x11f633a86c10d7a 0x1e41b88fbb1031) (w 0xfc643c8e9107e2 0x21c6c18fe31b45 0x1664245849307e2 0xe7c23e85210d3a))) (q (q (w 0x159c29483d1000a 0xe7e2ce8e850cea 0xe7a1f8cdc9110d 0x77c06982931232) (w 0xda47774293853a 0xe7e360868b0d1a 0xa740ef8dc51a45 0x1ad447841df8526)) (q (w 0x1ad4408429392fe 0x239c75f883c853b 0x20741ec81f310fa 0x326416782dd000a) (w 0xde429a447d835a 0x144e28d8521095f 0x200c3b7872308f9 0x21746aa8dc10b62)))) (q (q (q (w 0xca448a89610ace 0xca60ef80d30a26 0x146ef83d92199 0x39dc40082cf13e6) (w 0x246425885b112be 0x24e42b3832912b2 0x24541cc80d312c2 0xca60ef90c903be)) (q (w 0xf4400283d31efd 0x77e0ef89390652 0x144c1f181ad1b81 0x1bec1be88f5069a) (w 0x290c85087ad0ede 0x77c2b38d551fd6 0x2dcc5ce432987ea 0xd7c47a447d8382))) (q (q (w 0x1eec16e876f07ce 0x76486288491052 0x11f444581ad03ae 0x251c25889890896) (w 0x21220ebc96512e2 0x377c0e981ab0202 0x54c0eb8c0d0f62 0x222c66487351422)) (q (w 0x12c44c4844b08fa 0xca42ce89711232 0x248c4b289470ace 0x388c06981df131a) (w 0x32a444540d383be 0x34c0ef894707a6 0x75e0fb8f9481a7 0x25b20efc1b321d1))))) (q (q (q (q (w 0xa2431243299bb2 0x16a6315875088fb 0x16fe49c84b112c1 0x21e22f4c44b1649) (w 0x2d5a30ac9390f4e 0x10744e5462f89b6 0x50c1cb880e8c63 0x217c752826b0ca7)) (q (w 0xb3c81a470f92d6 0x217c0d9887e8e2f 0x1a4a3a8cf6f122e 0x1f3629c8d3d018e) (w 0x4aa26ec2ed09b9 0x166a3ffc0d901fa 0x31542e284911872 0x22662028cbe901b))) (q (q (w 0x22c643c84b1110d 0x22d648a81cd10b9 0xf8a4aac2cf07c1 0x2f0c3b283d90ea2) (w 0x1c3c0a18397000a 0x1a644ac891710be 0x16f450a90748e1f 0x17f421f8d6b0b8e)) (q (w 0x25de34c86bd142e 0x14ec19f810106e9 0x28ac81085df1ac6 0x2c1c35e8a2913b6) (w 0x1a324beccc90d32 0x33244be85c713b6 0x221a4beca290d32 0x1e9c42588852012)))) (q (q (q (w 0x21f474e8c5892ff 0x18540528aaf12fe 0x14ec07281250246 0xdd44ed8a2b0bbe) (w 0x124c19f83c90552 0x146c2cd8d630916 0x17dc25784e90a02 0x28a41ac870f160e)) (q (w 0x25f42b386990d7a 0x18561bb80d312ee 0x1c3e346850113b5 0x28a430a85c716de) (w 0x34c4bb88990d32 0xddc4be875106ee 0x387230ac0d312ee 0x30642fe85c70e1e))) (q (q (w 0x1af451483770c2a 0x2f2230ac0d30d32 0x212c43a87ad072e 0x1c3e75787a70aa2) (w 0x21f41cb8bdf1661 0x69c387891510ba 0x35ac2de80e5035a 0x1af42b38a17087e)) (q (w 0x1c3e51483590d32 0x334c19f8a590791 0xddc38788991ac6 0x146c2748a290d32) (w 0x25b47288c008e1f 0x3ba45ad497d922e 0x245a4bec97d0526 0x25f44bfca751ee6))))))))) (q (q (q (q (q (q (q (q (w 0x54c0ca805d1d9e 0xdd410783c50682 0x41c00281a71afa 0x374c1ac83d9186e) (w 0x1e9c7c9497d8a02 0x39a2500d0c901ca 0x40441b58d7d1e72 0x35ac4be8a0119ba)) (q (w 0x164c60c86010876 0x374c70e84e90e1e 0x2c1c51485670c2a 0x34c34c86bd0bde) (w 0x271c37b8d948c2b 0x14ec0108d4e8e1f 0x25f62e2841b18a6 0x14d2500c1f719ad))) (q (q (w 0x17f42ef840b0a36 0x2d746e185c70922 0xe7c1b48e691f12 0x1a6451486bd160e) (w 0x34e06983770c2a 0xf821cfcf5d1221 0x50c5e14615858e 0x286e6c184c0941f)) (q (w 0x77c41681c51095 0x253c4a341dfa1ce 0x2abe1eb8f7e929f 0x1a5436083591635) (w 0x280c3b787f90d9e 0x112c1d3854f0f5a 0x241c486885311ee 0x2d6a577c8ff11f6)))) (q (q (q (w 0x2d5e6918b49810e 0x2bbc1ea84c107ae 0x2bd45ba8b6f09d2 0x34c8408dc1035a) (w 0x2bbe6e5859d0ace 0x2da642c8c0510f1 0x112c4318c051109 0x286a5b4c54f16d2)) (q (w 0x2bbc1e883d303ee 0x16746e590811b82 0x23dc7f2887295df 0x2e561ea83d911f6) (w 0x204c25ac4b520d9 0x243442988f71212 0x7841eb88fb120e 0x253c09d879a973b))) (q (q (w 0x216441c887911c6 0xd7c4784bc99222 0xe9c7618b1b108a 0x13a434a84ae9807) (w 0x280c3fd8b690d9e 0xe9c60187650ece 0x35945e48d9d13ae 0x13045ce8d8303e6)) (q (w 0x372c0698567172a 0x300e2ce81ad15de 0x1304606c9fd1d85 0x25841ea83a720de) (w 0x23fc42e891512be 0x159c601885d92ca 0x2bbc2ce8dcb01a6 0x18ac1654c03835a))))) (q (q (q (q (w 0x1fe471186cb0526 0x2e746b28b691406 0x2bac34a8b950982 0x300c42e8b6f09d2) (w 0x372c0698567035a 0x411242ecaef0b3a 0xf4450d45138a26 0x3d243654a1b83ee)) (q (w 0x21745cf8a1a96d3 0x2bbc28985a11b82 0x8ba289c59d1b96 0x21d44418871074e) (w 0x35945e489d7010e 0xbf426081f31f0a 0x98c1638353057e 0xbac31287ed0c06))) (q (q (w 0x2dbc66987a5190a 0x37040d685a10922 0x372c2898d551b36 0x1f5c575422f8b3a) (w 0x334c2d08491045e 0x144c6aa8b6f1b36 0x3b646e6422f9b96 0x13061108fd885d7)) (q (w 0x102a289c51b202d 0x16762c6859118ce 0x37fc0208077029d 0x16b43d88a030a9e) (w 0x361a020c44b0966 0x16745ec407787ae 0x43322cec22f029f 0xf6485a47a587ae)))) (q (q (q (w 0x10603d80408faf 0x1fb4176881303aa 0x23dc3eb85991202 0x225447d890711f2) (w 0x8bc0bc80d30ace 0xf542ce85c7150a 0x241435a88dc82f3 0x167442ec0d30faf)) (q (w 0x21c69149d787ae 0x16745ab80049437 0x40b20bcc17913ae 0x122c33587ed0c06) (w 0x2abc47f49d78922 0x42cc2cc89d7119a 0x5e449c88ff1a3a 0x34c2ce85c7150a))) (q (q (w 0x7bc3ba4179845e 0x166432a8db88b3b 0x1da2cec0050b3a 0x167485985990caa) (w 0xf440a785c7150a 0x1de0bc822f01a6 0x53e3d48aa70bd1 0x3cea0bcc157041d)) (q (w 0xf7c565416182c2 0x297c4f987dd1bbe 0x1f721efc4b10fa6 0x9c4565804721c2) (w 0x81c3e187390de6 0xe8c1ef8b250c26 0x13c431584b1074a 0x23dc48489010896)))))) (q (q (q (q (q (w 0x23ec4838903121a 0x9c615b85d5112a 0x251c4a08f490c21 0x19561198ae08b3b) (w 0x1ce63498b63139d 0x1dd621382370bd9 0x19d42b383d504e1 0x8bc1fa807701a6)) (q (w 0x12c41ef8e7684e3 0x240400285e9059e 0x241c48688f71212 0xa2c1c743df91f6) (w 0x2fdc6e6800d02ae 0x3bc40ca45e99cd2 0xdd4091812101fa 0x166424985e90442))) (q (q (w 0x12bc36285210d0a 0x2d8c29a85df07ae 0x17041ef81630a72 0x1dc11783f504e2) (w 0x5e22f4c56701a6 0x2746c1417982b6 0x3b1c29d47c38302 0x2c1c36085df1cd2)) (q (w 0xe3c1eb827b0d7a 0xdd23e9c179041e 0xa2c58386c1044a 0x40c00d87c3071e) (w 0x14003873518ae 0xca619489708f87 0x122c24987c30fa5 0x146c34486830b32)))) (q (q (q (w 0x17041ef85e90a02 0x1dc11783f504e2 0x36322f4c56701a6 0x3b4412d85990916) (w 0x1458386c50a42 0x34c1ef85ff07ae 0x62c0c985670b82 0x17a41da83b11cd2)) (q (w 0x8bc1fa85c107be 0x9c42b380d300ee 0x109c11a85ea8317 0x12c465e8aca8327) (w 0x2404002844b059e 0x241c48688f71212 0x55c44f43df91f6 0x1a545b445e982b6))) (q (q (w 0xd643ef86c10ff6 0x31dc2f7870f1b2a 0x23244a18f491222 0x1c3e6068abc8d13) (w 0x24ec1eb90250d11 0x1a261fa8567128e 0x3ba23e1cd8b0009 0x5843ce889b059e)) (q (w 0xe3a0b0c15b02ae 0x1ce44e785010416 0x3c13d80588e73 0x2dfc2f781610e72) (w 0x124c1eb87c318ee 0xfd41ef86891a3a 0x17b20b0c0050ace 0x58400384271a66))))) (q (q (q (q (w 0x2dfc0438f4682c3 0x1a240b0800507ae 0x16642b383f507be 0xfd4138818b150a) (w 0x1dc851822f01a6 0x62e4f98dde82c3 0xf5446687a51da5 0x258431583f512b2)) (q (w 0x259447f891512be 0x34c2b381611272 0x3c3203bc077045e 0x5861e8800507a6) (w 0x1de0698077079e 0x286a138c4390b79 0x2d6c1ea800507ae 0x1de03b80d30fae))) (q (q (w 0xa0e24884850505 0x42c42de8dcf1fe1 0x204a1efc3d910e6 0x3c3403e81db19ae) (w 0x34c47d83df000a 0xf7e1178cf10b1a 0x1b140f6863f14e1 0x18044fd813f0532)) (q (w 0xed41c7429995ea 0x11ac32b82a702b6 0x14d43418be1175a 0x16f421f84390d7a) (w 0xf5c00285911cae 0xf542c68cf10532 0xa66117807707be 0xbac29a8a1504e1)))) (q (q (q (w 0xf5c14c89af0a72 0x8bc03b83df19e2 0x2172117c3df079e 0x9c611780771232) (w 0xf5c5ad80871f25 0x3bea141c283000a 0x9c214cc1d306be 0x24646cd85990506)) (q (w 0x1de03b822f0eba 0x14840b18b071d11 0x266c2d3422f8a36 0x4ec3bb8e63013e) (w 0x7e44398dc31d8e 0x20d40d383f306ea 0x10fc2de81ad142a 0x1af41ac8d6b0886))) (q (q (w 0x23dc34c8a29160a 0x214c50b88dd11fe 0x9c606980770b26 0xf4400280d31b71) (w 0x1dc50b82711402 0x377c5c4890884e3 0x21cc5958a030f62 0x1ad4482428387b2)) (q (w 0x3bec141800487bf 0x28a45c483591212 0x23fc2b38853039a 0xae434c88f71202) (w 0x23ec03b869907be 0x34c483827111ba 0x6520b0c0d302c2 0x374c1ef42718242))))))) (q (q (q (q (q (q (w 0x1dc06988dd02c2 0x5860f085bc81a7 0xf54460428389b6 0xae61eb8871010e) (w 0x163c1ea897d0815 0x1dc2e2880d1872 0x72440543df81a6 0xe7c49d43f59096)) (q (w 0x21940e6896c873f 0x23a40e088708887 0x164639187d48b1f 0x22122d3ccf710e1) (w 0xf5406946899bfa 0x180c6f78ea28e73 0x1d542e38a2b0fde 0x1f0e34c8b068f4b))) (q (q (w 0x3d6c74882991d15 0xecc6d28e0119f2 0x122c3d287c3076e 0x166c36c83b3076e) (w 0x34c2b3822f1ac6 0x1403b89770d32 0x3dac6b1422f8e72 0x34c2e38d9b1456)) (q (w 0x1ce644c80770d32 0xedc3d2ce691f7d 0x1ce4257851b1ac6 0x8bc5148b0706d6) (w 0x1dc34c80d312ee 0x18640b7838e845f 0xfcc0d38dc30212 0x14044d785bd142a)))) (q (q (q (w 0x1af470e843f1ad6 0xf7c34c80d3142e 0x5be03b822f1afa 0x39a2257c6030cd5) (w 0x358c1d983b7160e 0x34c0b788991b36 0x8bc6be83df0d32 0x5be06983cf00ee)) (q (w 0x834117c15b0329 0x35ac31881210246 0xacc5159075063e 0x18045148dc70b8e) (w 0x1a641dc86bd0bfa 0x6040c490328567 0x3b44002838f07ae 0x186473483d50636))) (q (q (w 0x2c141598d7d0c86 0x18042c98dd11452 0xee460c86990d7a 0x16542c98c1b079e) (w 0x1dc069816f0b2e 0x34e04d8d8280ef 0x38120b7d0ab07e9 0x60603b8b6f1b36)) (q (w 0x602159cc2719e1 0x2d3436d418195a2 0xfd603e884c87bf 0x21c22cac08711b1) (w 0x1292077c0ed01de 0xbc41d54739968a 0x1ff434e8f828757 0x18fc1a9866e8fa7))))) (q (q (q (q (w 0x1b04574868e901b 0x19ca426c69b0a36 0x21761108255163e 0x1a6435e8601142d) (w 0x21841d089049133 0x246603d8882919b 0x2eb24bbcad10b69 0x318a4bec4d30cc6)) (q (w 0xf4c6c149af940e 0x6944d18eb093af 0x286e03c8004942b 0x25bc8018a5718b1) (w 0x3c942dc8199029a 0xf3c1f783e91216 0x3aac28f86c10db6 0x185c20587ab1fa6))) (q (q (w 0x17b425584830b96 0x40c0108df5094e 0x328c6a080e5020e 0x2604765842112c6) (w 0x172c6998d5a954f 0x12557c42108c2 0x300416382cf058a 0x18742f785f71316)) (q (w 0x6e41af84ab0b96 0x211c25385ed0bd6 0x40c01089211bea 0x2abc6a08aa7020e) (w 0x26047658421000e 0x25bc2b6898e8c3b 0x242c2678bf11626 0x262c16e83d5104e)))) (q (q (q (w 0x2abe1ea890a954f 0x111c5538a3d1801 0x17bc6a7853b01ca 0x334c4b185cb118a) (w 0x2e244c58ca30f56 0x119425384ab1fa6 0x3094204861d20ae 0x28f64c08ecb0842)) (q (w 0x6b40d9819710cd 0x415c0288055147a 0x147c6518cd30c3a 0x26043d58421184a) (w 0xf644444a3d9d96 0x10846a78a3d154f 0x187482b84650b96 0x415c2318ecb1302))) (q (q (w 0x28f630e8ecb1302 0x11942e583d11a9d 0x187451e892120ae 0x2b344c08ecb0842) (w 0x2f5c30ec9811d96 0x18740ee8b9a947b 0x12c42de896e95c3 0x28f46fa4ae98956)) (q (w 0x1b3a577d06107a6 0x4d47644b05874e 0xd6c0d286ed026e 0x9d415a413586a2) (w 0xd541a88a7e826f 0x4e40228b3104eb 0xad64858867148a 0x37d415a81e51565)))))) (q (q (q (q (q (w 0x18744a283d907aa 0x29160d68aef1242 0x248453fc3d50569 0x2a9e5538b1f95de) (w 0x291446c8ae11f01 0x4d2522c61d128a 0x4d61ae85770e9e 0x1d3e64c83d71215)) (q (w 0x15cc2b6843708a5 0x197c2d685af0c66 0x294c4f98acb0cc2 0x1d943b5876d145e) (w 0x248449989790e9e 0x40429d840d15de 0x18744a284b11d96 0x18ce57789210e2e))) (q (q (w 0x1d3e2dc851b2009 0x2e243f983430d55 0x25bc319898b15c3 0x26040808c170e9e) (w 0x18ce3648a451d96 0x2cae0cf82a50589 0x1eea5b4c1270135 0x15642d681950806)) (q (w 0x19c5b48b2b0ace 0x300416382dd104e 0x2c7c35e85ef004a 0x21c00284b1148a) (w 0x18744a28aef1242 0x262c1b98ea706b2 0x18cc6fa898115c2 0x1aac36086c90d56)))) (q (q (q (w 0x3b2c36485390a76 0x4b41a486c08807 0x100e522840306d6 0x21b41f189f51315) (w 0x156630e89451302 0x219c4b1806314d5 0x27d62b385770ada 0x219c4858063045d)) (q (w 0x15641c883a70732 0xdcc0908ea713ea 0x2bbc490835906d6 0x40c07e8789148a) (w 0x2aba117cecb0806 0x17455949f58732 0x18cc6fa8a45032a 0x3f43c4861d128a))) (q (q (w 0x29ae76584030206 0x31bc58fc05d032d 0xd1c36185fd0072 0x242c191896314d6) (w 0x3f43c480e507aa 0x1425884030206 0x26043f9898b010e 0x18744a286331bea)) (q (w 0x291471980dd0446 0x258a535cecb045e 0x4cc0ae8c590ada 0x3943198df514d6) (w 0x100c08180fd0f12 0x8bc3f9898b0962 0x18744a289811d96 0x18d416a8bbe94d7))))) (q (q (q (q (w 0x15646ef81350f6a 0x22e449989790aee 0x4d630e89450962 0x27d46ef87370f65) (w 0x1fcc4c58087000a 0x25143198df51302 0x2bbc490822f0c3a 0xb841738ea68ab3)) (q (w 0x1740cb811f0136 0x15b44b1815d1566 0x219c53585590ace 0x21c00289f5026a) (w 0x1e2411787f31316 0x260420180fd0206 0x2484765861d128a 0x18cc6fa8a4515de))) (q (q (w 0x8be1ea8004826b 0x327c6788087056a 0x4d44b785b90b7a 0x251436486331bea) (w 0x291457789210c3a 0x100e2be8c64826b 0x15662dc85bd142e 0x18c42c48a7f0471)) (q (w 0x2fdc5778921184e 0x17f42f58135131e 0x260420d8c371bea 0x306455346339d96) (w 0x18d609a898f0c66 0x1d540578ddf1315 0x242c245849119f6 0x13a428d83d70816)))) (q (q (q (w 0x260445c8979182e 0x2bbc490861d128a 0x3b2c522855912de 0x219c51389630ace) (w 0x4d44c786331832 0x251431a88d91f02 0x275437040af8c3a 0x1a8c753840b0c9a)) (q (w 0x18ce4c08b890d4a 0x3a9c1e383b70569 0xad637086db068e 0x2fdc0578aef1242) (w 0x18d609a898f1302 0x18d439bc64d1e55 0x35cc75380af0c66 0x260409a898f17ee))) (q (q (w 0x172c32182b48c6b 0x2bbc4908635185a 0x2fdc6b98ea7015e 0x3b2c4c08135131e) (w 0x13fc8478562856b 0x15bc4ca8963088e 0x242c3b289f9145e 0xedc1678ec310ce)) (q (w 0x1b8446c8391078e 0x262c39b84b107b2 0x14ec206841b0c66 0x222439a8101182e) (w 0x2bc6b98ea7056a 0x263c5fb855912de 0x18744a28981026a 0x291457789211d96)))))))) (q (q (q (q (q (q (w 0xf1c6588bf0815f 0x30647538633194a 0x2fdc29d841b1ae6 0x1d3c4b781cd10ce) (w 0x26045228101182e 0x2bbc49080af1d96 0x17bc5ff83e0826b 0xb3c36086bd06b2)) (q (w 0xdac1a4812c856b 0x262c25882b50d56 0x4d44c78ae10732 0xf641eb88d91216) (w 0x40460b874f12de 0x3b2c30e89451302 0x4d65228aef1242 0x25bc413863910cd))) (q (q (w 0x37d40e081bd0366 0x2bbc49080af026a 0x4d62bf82b2815f 0x4d42dc81ed1565) (w 0x3b2c30e89451302 0x2bc42381b914fe 0xace30e89450b2a 0xdd430c82330589)) (q (w 0x1fcc84186a70b96 0x19c4246840b1712 0x17dc26e82ed1bd2 0x28f400280af07ba) (w 0x462119c9811bea 0x1bcc378802901aa 0x150c2a2877d0dfe 0x27cc4d68081010a)))) (q (q (q (w 0x3ac3b4876d0e16 0xb6c25881b906be 0x150c2a2877c8693 0xccc0558a8287c3) (w 0x1c3408d8081010a 0x3ac51885af0f76 0xcce1c98aae8237 0x8fc64a43938de6)) (q (w 0x15142cac3750ef6 0x26b41a1847f0a86 0x1b1435e865f1bbe 0x1db42f78a5313e6) (w 0xf741f38c010ed6 0x3b1230cc4b10372 0x22e41a483e10726 0x25bc30c8a3d000a))) (q (q (w 0x2bc423835f0566 0x24cc35a861d128a 0x11e4597434992f2 0x1ed45178a53182a) (w 0x30521c9c4b10f62 0x377c23b847f0f1a 0x1e0c3e585f50726 0xccc76243938962)) (q (w 0xe4c3798a3d000a 0x22e435b81b905b6 0xacc4b7898b0c32 0x2514057884706be) (w 0x25e449986b50c3a 0xa405581188667 0x69404080850de2 0x1d943b4899b0e16))))) (q (q (q (q (w 0xd241c986ff0666 0x3ac35b88b90a8a 0x25bc30c82db0372 0x2bc423835f0566) (w 0x24cc35a861d128a 0x3b12014c98b12f2 0x16bc08d87bb0ede 0x186416a82db0052)) (q (w 0x22c119898b0962 0x1ad445c893312f2 0x6e41af861d128a 0xacc4b780af108e) (w 0xd0c1ba40299bea 0x25140148ab28157 0x2482014cdf50c3a 0x37d430e89451952))) (q (q (w 0x31a460a40298052 0x219c4b1878102aa 0x15dc2ba856d0e52 0x377c2a185450ace) (w 0x24cc4bc87bb0b5e 0x2bc42386b70d6a 0x18744a284b10052 0x211c46190348233)) (q (w 0x248208dc029015e 0x1dbc08d823387a6 0x1b1208cc0290232 0x150c2a28aab0b2a) (w 0x2dc42d7862908fe 0x159c52989f30bde 0xa643b5876d1802 0x24841af88c3059e)))) (q (q (q (w 0x25e41ec88d907a6 0x2bc42386b51266 0x18744a284b10052 0x40d208cc119131e) (w 0x18744a2811b80fa 0x2f844c342998052 0x177c24e8dbb088e 0x146c4b18535081a)) (q (w 0x16e46e78c7f15a2 0xa0c2ac8ae90b7a 0x25bc14c882703c2 0x18744a289810232) (w 0x46632c8ecb0052 0xf6449088c311b1 0x4643c9876f07a6 0x46601480af108e))) (q (q (w 0x25bc43381350b71 0x8cc0d681d3038a 0x2bc42389810232 0x158208ccecb0052) (w 0x258c433815515c2 0x31042b3856d0aee 0x172c5bf4233931e 0x74c1198299994e)) (q (w 0xf5c48580af108e 0x4644c583d31242 0x1fca159c9810052 0xacc35e86a506ea) (w 0x248448581d30466 0x2bc42383d307ae 0x4644c585f70052 0x9546db42339302)))))) (q (q (q (q (q (w 0xd0c33286a306ea 0x2b846408ae28567 0x25bc5c487f30566 0x4644c585f70466) (w 0x3b2c4c080af0052 0x4662698f70815f 0x8ce1ac85ef1801 0x5ca159c6c10d7a)) (q (w 0x1e62199c4c7210e 0x197a1a4c50d0a56 0x1ec43ee85ad08fe 0x180456b4393896e) (w 0x16b223bc6c50d82 0x182223cc4ad0ad6 0x39c378447f9ad6 0x16563518b888ab3))) (q (q (w 0x18663aa82ad1651 0x23ca125c24b0b9d 0x113c04e40af815e 0x16e2319c0df0306) (w 0x54c0cb46358b26 0xd7c1f146ab80ba 0x1c2e1d38ec28dff 0x1c360b480c91b79)) (q (w 0x15520a7c14f1775 0x41444d4737888e 0x4ec1d7474f820e 0xcfc36f43af829a) (w 0x1b8a3b4c6a50d82 0xfce1ba83f3044a 0x1b12371c3d51435 0x406402c4781999a)))) (q (q (q (w 0x189415f8de88f07 0x16e215fc5cb0b92 0x1e362c9878983da 0x1e660f082831d25) (w 0x17ac1ec8c9b1cf5 0x1af23e5c43f0872 0x1d52413cb891c3a 0x17dc5c2484795ea)) (q (w 0x22263518b4c90cf 0xa6245cc60317d5 0x211a14cc6031472 0x384c2d648478b2a) (w 0x2324532876d13e6 0x206449d90cf05c6 0x27544238de90956 0x3a4432486190a8e))) (q (q (w 0x1a9414c85951222 0x211e3f983591712 0x39a43238c450815 0x211c54986190eaa) (w 0x2e242ca82990d4a 0x367c3568eb48eab 0x1af43248ccd0d4a 0x211e51c866b0d8a)) (q (w 0x3ad451586ad1b3d 0x1924464ce690fde 0x232246cc8470c06 0x32da464c8470c06) (w 0x180436e86e10d46 0x23644648d21108e 0x232627685508dbb 0x213460c8a171ac5))))) (q (q (q (q (w 0xcfc395898115ce 0x1b743528d730d82 0x1d5442386010c06 0x2f0c35689208dbb) (w 0xebc2d688f70f62 0x245442a8917076e 0x1b2443a8da51236 0x25ba1d7c391139a)) (q (w 0x217c4808a0f0d5a 0x16b4700895912d2 0xf8c3b2876d13e6 0x1a8c1c889cd075e) (w 0x13242558a9317ea 0x1b7426884cd0986 0x1b5435e43af8eaa 0x27dc1f148478cc6))) (q (q (w 0xebc1e38da51d5a 0x273442383910956 0xebe36e84cd09a2 0xebc1ac8e791525) (w 0x222454943af8dba 0x370a423c4c91baa 0x211a426ca390cc6 0x2a4a1d7c6dd075e)) (q (w 0xebe36e83af1bee 0x3c52444ca1511fd 0x3f8444448d98d4a 0x236442689809113) (w 0xebe36e8755075e 0x159c150c2a107bd 0x1b1a1d7c6dd075e 0x33e21efc6031bb6)))) (q (q (q (w 0xf7c78a86c794c6 0x29ea426c6d90dae 0x305c78948f3941e 0x28a41ba8a930a36) (w 0x213411286d907be 0xf7e42389810dae 0xa8236cc63b1ba9 0x1d5436e83af07be)) (q (w 0x187c2418bac8543 0x1d541508b5a87bf 0x1d560dc879a8dbb 0x17965c284390bc9) (w 0x19ba3cdc52f0349 0x2994117484789a2 0x242e01580a2909b 0x9e401f83d710f5))) (w 0x4f3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31738066279019207557824551),(2,1425454),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(12,968361891486449817),(14,1085494517749588166),(18,15637995687),(20,133051511095351),(31,14362820694),(32,145656971797817566969107077688709546737681),(33,11584825526706659319834),(34,86742825904327642453377050),(36,12175328513094859710491),(37,8855446083207043825808),(53,76472122120488911333630093),(55,544755278406032920444406988938),(56,62871669612204502599942280),(59,1094496220117393614),(63,14942159963120948469778),(68,193138595101796551330933850118),(71,111225787599529900205940815),(72,1085491220019667089),(73,12953460790),(85,1103487474238554264),(87,1982578),(90,1271288134118283426971757827006145081196797986),(93,127242468005662085500534803),(95,8117414157133615882380),(96,1441249191900184608),(103,1099011914909302969),(105,62266173684730159453765679),(107,716158662817660982),(118,117657944973335),(119,117658348617751),(120,1058472920455184591),(122,1013430876330533009),(133,117658348617879),(135,9335146994218279608473),(139,4612122915974116999197),(140,1139543212379873485),(141,10670956561),(154,8929264586899236511901),(155,71333560175304735186067596),(159,132506990543049),(164,117570471193471488694116358),(165,122407096840658888262115334),(167,309519165923793816569373777949),(176,123709018071185),(177,133604757168309),(178,8523413693231168536710),(183,711654512695713825),(184,981886983952629915),(185,123709286916303),(188,1022419930287661190),(192,8486515705333017067720),(197,15827815375333176762400),(201,1044962121572753543),(206,123709286899872),(229,864776900026572833),(235,76170628539838056677474383),(239,864778000343957537),(256,10847144912192706764806),(258,2028404386284037923462673126735878),(259,194621209362531),(260,91819019944070),(261,94018043199622),(262,98416089710726),(263,124804368777350),(267,309519165923766794971609792538),(268,14905419600110310195234),(269,92918531571846),(270,95117554827398),(271,99515601338502),(275,1090000867430719627),(277,16376144025),(278,1032515439619671655611281924127),(279,1531950),(280,118211795427475),(281,70426754796810164681179168),(284,95668787273862),(285,126455112851590),(286,126455515504774),(288,963883575726694431),(290,197919140020263),(293,31738066224965565326655522),(312,465521373494125413362618785932),(313,8670987648569691422859),(314,19647258443769185967489047),(316,117653516066849),(319,1094503917570736158),(321,123708548309137),(324,837765199746654346),(325,1053937981860438154),(326,1053944578930204810),(329,16108011632),(331,13578424996245335941165),(332,139104396042409),(334,9664520208),(336,1139543210768990286),(343,41875144472763757057525538908229812372),(345,9002520058712981635104),(346,9002520058712981733423),(348,12550004790),(351,8929309628943226716335),(356,247614909629780805311978291224),(357,15705358442),(373,968389380619354264),(385,1080969475564880016),(386,123709018071191),(387,2535548817783202240660741470543901),(392,64685169094142433128398934),(394,11289920813158069854226),(395,11289920815357093109778),(400,102266662445202),(401,309514329630138465305336471574),(404,9298240005718076661856),(407,4612122915974116933661),(409,8855450586807208124623),(410,63140865383266934065693321275441217602),(413,1139544312159846486),(414,139102986346675),(420,34458075608697675058839570),(425,129206173704365),(444,1099011915245043911),(448,20771479611373918284407259527203119136),(452,12416606363),(457,15200626076826045120544),(463,8265069192108703334433),(469,1085484072389058733),(471,9335137982619569078350),(478,9335151511563211907253),(495,8707921672962785812686),(496,123314123386405014953541657),(504,8855491084563197567006),(505,344406301646218893783781659643416981807256),(506,12952657937),(512,1094504467595583690),(513,76473487328188397346496713),(519,16617114724944771795730637837180223498),(520,309519165813032273038830600224),(521,12027736550504451858438),(524,936862535504175239),(527,321263112565330333312722423503567937839244),(545,8855446047466539458593),(548,57491443542417847953778846112267059206),(550,127007620407462),(551,132505379938449),(552,1085494517749383337),(553,454634856505781752285016908601761049657410),(571,132505312788664),(572,12986944727088460570656),(574,71335294236807155785498762),(575,8855486620552029077654),(580,869293696008462390),(586,138554573168781),(592,1085484072322023622),(599,132506990543017),(602,309519165923766788373600247825),(607,37781330205429361757511722),(608,9298244509318174343337),(622,1085494517279613073),(627,123709756276893),(629,132506251952273),(632,4685546137609459657245335354990652),(643,8929215044004330725581),(647,102266997989527),(649,133605495578802),(650,8671010166568163827896),(667,968389382095683719),(675,132505379643537),(684,1012654900665982928595003195398),(704,1139544312226996437),(711,1008893182312103969),(712,2973983),(714,139104396042453),(718,896344759624742151614636867626),(719,34156139337730741036646417),(723,86871082917942),(724,896306371543924372040243961903),(728,7707909931336695836263705259753531),(733,7674638254519522304135),(735,8855419053355559501905),(737,282280554095039643588122443794),(739,15705358563),(740,16242229475),(741,16242262243),(742,26296350451642499535708185),(743,31738066224962816010682402),(744,307042076882487431396084695084),(748,711652314142883979),(754,8560329705974331482318),(756,7600900817820719300686),(762,1621353597059530792),(764,76171182131347190670123219),(778,1441249191900184632),(780,132506654998701),(782,133054799429687),(791,123708548259985),(792,118210990121095),(793,596735461761313658878047690888),(794,139103321718941),(795,8892294512816187121750),(796,123705595469969),(802,1058458625931436205),(805,11585037196439035723823),(807,9298240007368015610001),(808,53198934889711963091337350),(809,27808651491859996669722653),(810,127006881996969),(818,16980517057),(827,66497856761726133561598091),(828,4612203982417885093917),(830,940939013525403965817992208413),(832,116010960453811),(836,8634058098081557733406),(843,1675403390463148084),(852,72544293924475519219761333),(853,66496823753066854013345931),(860,1765473732937826358),(867,126455918198952),(876,9335137998013873062076),(878,139104395722830),(881,12549611537),(882,14351864145614343323654),(883,1035945575932575878),(884,14499438098204019736582),(885,106394327000142494650777632),(886,14315123789751604543522),(887,14942159955973048975366),(888,15089733908562725388294),(889,123616834470152191827386402),(890,1040455770414841961),(891,3023169),(892,9335133493863080435884),(893,3547451),(894,37782916774058281973399612),(895,11806208974138932199449),(896,3318029),(897,9298167906338033598497),(898,14499591230488700059682),(899,1013431426891784399),(901,96718677764131256539545629),(902,70730241049204429214081162),(903,309519165923766780676683456544),(905,3416349),(906,3514653),(907,87418758242353),(908,3023135),(912,1013397885410721846),(913,3547423),(914,2150183021712667094620374800023562),(915,14794739135668052885538),(916,14499591248083033849922),(917,1139544860841803964),(918,3187015),(919,990912324880752787),(920,411078048925814595148352666896638757109794),(922,127008022716551),(923,1558357077607989274),(924,9298244509318241714383),(925,3219811),(926,19647258394225192691089440),(928,1032515441575152628214060523546),(929,3547439),(930,3186995),(932,4317051569788667977746),(933,3383607),(934,4340948215554221204338545818722320),(935,7932964730244871307328),(936,1008911880251736097),(938,2398346975798534291481),(939,1139534415615631505),(942,1135030266232520905),(943,123709823328401),(944,3350845),(945,711649014735487006),(948,16980345013),(951,3547457),(952,14647165200672710262850),(953,111234162421339913628229664),(954,1040455773166362759),(955,10551785325185745502233),(956,66497856833787026402869393),(957,14942313105852063088706),(958,15052993570294320398402),(959,1035908187906162790),(960,132506722107561),(961,7674777890847049482379),(962,37782916796570231252451357),(964,123709823361169),(965,8966135553199758000274),(966,139103321694353),(968,3481935),(970,851283145185796150),(972,139103321710737),(973,10551929468961325047834),(974,1080944184179867760),(975,2892119),(976,1085494517682217105),(977,47153494035810483368894497),(978,1139544308468514984),(979,27808651527885493341773846),(981,127008023134415),(983,1053922586415644778),(987,3023201),(988,1058462474624950472),(990,264946977058590268120166260767),(991,1135020364116910111),(992,927827288299659292),(993,16980533417),(994,896308694488260742),(997,1040446426377871494),(998,1094498968695095482),(999,3416427),(1000,2974043),(1001,73450582451812419820159144),(1003,15436562490),(1004,517249969260297448407461202620828797698114),(1005,11585118278274758623261),(1008,134156727967970),(1009,1589814654229102662),(1013,35365286459720864111280180),(1014,132505983885488),(1015,98968060395688),(1016,114363102503051),(1017,16175128760),(1018,121509995208909),(1019,1013426478351245512),(1021,3416445),(1022,9003105606939157643476),(1023,7932820613957418115208),(1026,1418702609883824188),(1030,1085496716772851885),(1031,27808651491857247890653210),(1043,1099010814659674318),(1047,684627416971264024),(1059,1085497266461343889),(1062,11806758416042317578257),(1063,114363102470279),(1070,623994626214584623076549796009),(1075,8892371099301103386824),(1078,596756919013758955509357445152),(1079,986403230916870298),(1092,86446239720617418101612566),(1094,129207314809039),(1095,130306826453197),(1097,80273610948662),(1099,837749804301860922),(1100,1139544312562589917),(1101,864771402066083904),(1103,927821796849270862),(1105,963869287847886934),(1107,981864992377716826),(1109,1008886590141939808),(1111,34156139261156903793066016),(1112,8855364983771751915550),(1113,11585118263981107462170),(1114,8043645193034236903457),(1115,11585118260681968443421),(1116,16174620825),(1117,11584848044704326213661),(1119,1135006073687965820),(1121,96718234826095207838384153),(1122,1044962122311327951),(1124,12765664863547799822362),(1126,8486340029207381065789),(1127,1589832797848731696),(1128,127008022667399),(1129,720663362091008147),(1130,29319845736439718850330655),(1131,1058462474557808840),(1132,16980091061),(1133,1094495670428213395),(1145,40546382724782094168732315915011751965),(1150,14020088509750865256508),(1157,7674638256168789745799),(1164,1035914782559559697),(1191,9298086840439994327101),(1194,11806425149670160793647),(1211,123709756670152),(1214,596758131924656327539518218446),(1215,1008911879848984609),(1216,1982694),(1224,133605361377478),(1225,864786795631353905),(1226,12322934001327489499206),(1227,13893189713),(1228,13893189833),(1229,3383583),(1230,2629919),(1231,1445673074652561430),(1232,12802603372845937917984),(1233,10551947470165694996502),(1234,129206509478033),(1235,8264979067335235330075),(1236,1094503917638443206),(1237,3383599),(1238,12986944725439260139551),(1239,11621863147636018077725),(1240,3383611),(1241,2892091),(1242,8855473062466563088465),(1243,139104328925397),(1244,1058466873409683663),(1245,968389932254576791),(1246,118211393175687),(1247,113813212455110),(1248,13614206068893428342816),(1249,116562259992721),(1250,954876934080757899),(1251,11806425149669892284448),(1252,954876934013632657),(1253,118210788794503),(1254,1008911880251637793),(1255,1094477525801844870),(1256,123708951281809),(1257,1080987619922919581),(1258,132506654843053),(1259,113262650851375),(1260,118211527385238),(1261,102266997989522),(1262,139104596893867),(1263,2629947),(1264,309514328670813196232205615135),(1265,1139543212648366288),(1266,139104530088114),(1267,3121505),(1268,132506252337312),(1269,12952387614),(1270,963850593868234838),(1271,8670987639222433071242),(1272,6973580914923319853086),(1273,3514721),(1275,1445708812874547232),(1276,29319845686888028321480733),(1277,132506252288160),(1278,3121473),(1279,37783211921949165393018909),(1280,123708548587665),(1281,3383643),(1282,2892123),(1283,2842939),(1284,3416379),(1285,2580767),(1286,707150362641645626),(1287,1022612225890252600466699935773),(1288,1134987379708313724),(1289,14315123807345938333762),(1291,139103322218696),(1292,1053911039865626678),(1293,11677196305),(1294,963857192078991494),(1295,12885614656),(1296,14362869824),(1297,14362591262),(1298,16913186940),(1299,139103053766856),(1300,16980533432),(1301,139104530219186),(1302,1094504467595583658),(1303,3383631),(1304,29319698112917294823981078),(1305,3416411),(1306,127008023118031),(1307,118211460325577),(1308,16980533480),(1309,1049456368438526038),(1311,8670893046035924484235),(1312,990912328639307915),(1313,1134992872366907451),(1315,13893156939),(1316,1058472920455176331),(1317,8670987641972487217325),(1318,132505849684173),(1319,132505111175335),(1320,8486340030308973068315),(1321,3481969),(1322,2170465435547780508135207559380998),(1323,1135030266030686301),(1324,129206173802669),(1325,1135039063399211180),(1326,1080987070167130256),(1327,3383659),(1328,127007553347719),(1330,11806208971939372072977),(1331,6494024117452704669832),(1332,34156139382775536758947882),(1334,118211460325511),(1335,986406530189934742),(1336,7084382987553988771984),(1337,37783211921949166198521888),(1338,1008889889078911009),(1339,7674750867052342616200),(1340,133606837903541),(1342,8265123235304366096417),(1344,1134986279256449055),(1346,133605831188693),(1347,3121521),(1348,114363102060679),(1349,1049431081818857606),(1350,8265127720761850642528),(1351,9298167940976341516444),(1352,19647258443765338347929626),(1353,132505379938511),(1354,1058466323385409671),(1355,3121467),(1356,129206509420683),(1357,129207314800838),(1358,1139544862318485724),(1359,1139531116342493384),(1360,968389381894381715),(1361,1008885487811026975),(1362,1094495670428459155),(1364,32644945066126123295170586),(1365,139104060407989),(1366,11585073225236054728730),(1368,7121204408759574691976),(1370,132506252443855),(1371,1058466323049865370),(1372,139102516641949),(1373,1080943079768596527),(1374,14020088508102268911676),(1375,7708172341677700124820318760296474),(1376,127007553347785),(1377,127008694198473),(1378,118211393167510),(1379,8302003220902328230038),(1380,1094495120404332698),(1381,13577366650333239574576),(1382,127008023109834),(1383,968390482010407111),(1384,123709890977992),(1385,7084252354570109820987),(1386,1085485721589465289),(1388,116562259968199),(1389,8302025743299048464534),(1390,121510196510920),(1391,138554707345620),(1392,1135040163179454675),(1394,114363102093451),(1395,139104530170044),(1397,134156526600392),(1398,1013427028307992727),(1400,58337054090517623562469515),(1401,8302003221998886633617),(1402,132506252378321),(1403,128107333427404),(1404,15101173920),(1405,139104060407869),(1406,1058462474557784209),(1407,133605361377430),(1408,133605831123122),(1409,1094498968963555482),(1410,14020088509750529499165),(1411,1999017),(1412,79168461463583),(1413,95667175735327),(1414,995408229403074696),(1415,120410617782426),(1416,134155922596039),(1417,27808651491856696322809878),(1418,1099011915513651410),(1419,1292566082363932698),(1420,8634067138824709456076),(1421,11806479192865420607517),(1422,1099005317906882770),(1423,66496823744058005491163275),(1424,73752592532275843088703636),(1425,1085497268139204777),(1426,13356005721448725102666),(1427,1080977166776803382),(1428,132506654998704),(1430,9298244509318241820880),(1431,13577312604388730871887),(1432,10551803340134145040406),(1433,711654513233231905),(1434,12765709902292852490266),(1435,13960339531),(1436,29319845736440270149648410),(1437,13024333670019635044434),(1438,1139539913509396685),(1439,127008023109779),(1440,55616491349509745386070151),(1441,2974049),(1442,9298244509318241714379),(1443,1008923428546789520),(1444,126457662005279),(1445,132506252337354),(1447,1878069771875614780),(1448,118211594543305),(1449,8966176068551625236614),(1450,13356465095208189386826),(1451,126457662914607),(1452,7600923311624432263215),(1453,15436726350),(1454,1139544861915488429),(1455,95662813659153),(1456,1085494518890553551),(1457,14430126215),(1458,113812741693515),(1459,9298244509318241714380),(1461,133605831123154),(1462,1292583126337929242),(1463,1035946125889749192),(1464,111225344855148633803726895),(1465,1562802403186180128),(1466,9298244509318174712016),(1467,76171292838837629408903313),(1468,130307229122760),(1469,9335137990317962666160),(1470,1094492920844198035),(1471,15503999145),(1472,37783212016548400826384464),(1473,73450914556265487358607560),(1474,8560329705974331457736),(1475,1040455772629491847),(1476,16376537319),(1477,129206576603275),(1478,13892198475),(1479,9335151511563212128460),(1480,139104530301148),(1481,129206576603341),(1483,6788964831208191524912),(1484,122407096840666035289055259),(1488,1094501717474189519),(1489,132505044361418),(1490,132506923425997),(1491,3514715),(1492,986403780672577675),(1493,9003002017000365203609),(1494,8707921672962785788108),(1495,1139544312227045589),(1496,129758144512075),(1497,123617277192009961460531234),(1498,123709286867144),(1499,4612172457219889520669),(1500,133606837903573),(1501,104576695564619044209549341),(1502,15680295474736128606282),(1504,1032515441575152628765896966170),(1506,1094498419207758029),(1507,72846525446938669354721487),(1509,1094507216106168529),(1510,10588994112040552849437),(1511,309519165923766794971811274812),(1512,1094495120404373705),(1513,1445706064028385306),(1514,16980050101),(1517,309520072064724675183499501597),(1518,4612208486017445355549),(1519,1292568831210225696),(1520,9298240006267967611082),(1521,76171292834334579537576138),(1522,76171182131347190535807180),(1523,14430027799),(1524,130304208887976),(1526,1445724207648178236),(1527,13577366650333239771216),(1528,9335133493865228107976),(1529,1022604971449958754996294475818),(1530,1139540462795325640),(1531,15503532185),(1532,1507445),(1533,958521),(1534,6494033124652764766344),(1538,12765709898993713274909),(1539,1139543212648267957),(1540,544757697290793403921059741836),(1541,14429085767),(1544,1062978719844114637),(1545,29319808829428677921341469),(1547,118211594150041),(1548,139103053611165),(1550,837756402579759239),(1551,8597011493599558443158),(1552,1884247),(1553,11806353092076122865689),(1554,1089990971021230278),(1555,1089998118048161993),(1556,1085494518957662409),(1557,1558361475721682970),(1558,127008761372873),(1559,127008023060630),(1560,963853886832238615),(1561,9335137998014275797193),(1562,132506990485680),(1563,118210788843673),(1565,1139544311555596466),(1566,1058466873409265803),(1567,1058466873409249419),(1568,596756919013758955509357436960),(1569,1085496717980950733),(1570,127008761307337),(1571,869298643206905995),(1573,1139544312226996424),(1574,851282595832750218),(1575,8966104026352293486731),(1576,73450582456301171074187318),(1577,127008761258150),(1578,73450951463264434129682638),(1579,127008022642823),(1580,29319845686869884500394006),(1581,1139544311555645621),(1582,777500098112323837167787278395),(1584,132505044066449),(1586,1089990971021205705),(1589,64079857652130375701569672),(1590,8855486620551492485288),(1591,121510733349021),(1592,1044962122310992040),(1593,9335147008512400982216),(1594,76473561092630749182853276),(1595,127558852821166),(1596,1085496717980852429),(1597,132506789249228),(1598,97318457368710),(1599,138554707345629),(1600,1135040163179454685),(1601,138554707419337),(1602,8892389116998885998797),(1603,114859759342597481028870176),(1604,986399382491603098),(1605,1139539913106604205),(1606,9335110968169972957372),(1607,15570837657),(1608,132506655146158),(1609,11806479192865622130720),(1611,130306356682952),(1612,11806479192865622065184),(1615,138554707157193),(1617,1089990971021189321),(1618,1139539913106366621),(1620,12952657951),(1621,134705007132872),(1622,37783101313559912312864800),(1623,1094503917571203273),(1626,936828446482432033),(1628,1094503917638443182),(1629,1040445877025063113),(1632,133605831139541),(1633,1094495119531794579),(1634,12953190454),(1635,9298244509316899528908),(1636,133605092483219),(1637,1094507216374653102),(1639,103916332540050),(1640,864770298594459679),(1641,121510196502728),(1642,113260301303855),(1644,34156139369260888915304480),(1645,1085494518957662415),(1646,15436873824),(1647,116009685147786),(1648,309514329630138468605683433504),(1649,1094503917571096746),(1650,14020088505352482938909),(1651,309519165923712737481087778833),(1652,113253321924639),(1653,123615100291544634567647238),(1654,114859759342597481028821024),(1655,37781330205425513064038426),(1656,123709890822301),(1657,123709018407069),(1658,11806208973589042167833),(1660,98967590600758),(1662,113253321793553),(1663,11744493598),(1664,43434333552657),(1665,5111523776171343925250159546908719),(1666,10670833718),(1667,4295409694),(1668,53329938096145),(1669,120960977551507),(1670,12952453150),(1671,8634058125027915120778),(1672,1589821252104241226),(1673,113260301574191),(1674,7674741838960152158348),(1675,869298643206905910),(1676,139102986313901),(1677,5111761502069282085085689812615227),(1678,133605830910133),(1679,113259361779759),(1681,15436333086),(1682,7674777865008324853814),(1683,869296444452053046),(1684,1040448076048335047),(1685,1008893188419747873),(1686,309519165923766777377276010522),(1687,1139531116342476954),(1688,4665429634943577759864229121458310),(1689,118210788909194),(1690,8265082710607321956496),(1691,67707778714526292569571424),(1692,98416425255046),(1693,1094498968695120058),(1694,1094498968359354514),(1695,1053962173465280650),(1696,118211392749703),(1697,1094498968963571890),(1698,1094498968963571893),(1699,8966135553749580988562),(1700,579422437386256546727319494803),(1701,118211392823431),(1702,8043748777478558138458),(1703,1040455772025503878),(1704,720663362091008139),(1705,11806749441829015871520),(1707,76171182131344440615600298),(1708,968361341193633816),(1709,1040455773166624934),(1710,120410416431258),(1711,1040449725651321031),(1712,8523413693780991524998),(1715,127008023109782),(1716,98967590625448),(1718,96718677547955175890878481),(1719,117657945956491),(1720,132506655146150),(1721,16980025497),(1722,1013431426220679325),(1723,1013431426086076573),(1724,123708950970525),(1725,123708951314577),(1726,139104530292962),(1727,129207784546474),(1728,1080977169931173935),(1729,113260302041135),(1730,927828394321231919),(1731,113261375897744),(1732,1139539912234213546),(1735,8264843975289668640829),(1736,1135039612953428137),(1737,12987070831177165439005),(1739,14631485530),(1740,134154445988024),(1741,8486497687635838484680),(1742,927847086958313519),(1744,837768498281513018),(1745,810742502202261534),(1747,9298244509318241452204),(1748,1094503917571063974),(1749,1094503917638443174),(1750,995415378779332754),(1751,7416311777694326096007),(1752,1139539913509134509),(1753,8707921672962383143112),(1754,8707854107422428856401),(1755,1085495068646342832),(1757,12322906976431257542726),(1758,8634062630277010899082),(1759,79170139242543),(1760,9298172442926768193692),(1761,139104530301116),(1763,9335151511563211866284),(1765,1135028616763613340),(1766,968389379210018962),(1767,123709286916241),(1769,139104530292967),(1771,990912328102027403),(1774,10603913246),(1775,12987016787981905813536),(1776,1094498969366208720),(1777,309504657079788838461712367642),(1778,7416311777694326096017),(1779,1094498967956816050),(1780,132506990731440),(1781,1049465722005807314),(1782,7490215850328657715346),(1784,132506252443860),(1785,10604142622),(1786,16241639454),(1788,117658348216350),(1789,1099005867662516396),(1791,12765628834750780792858),(1793,132506788806686),(1795,134156727967975),(1796,1445717610041507888),(1797,1085466478256726161),(1798,9298140884736309698590),(1799,127558852821179),(1802,127008761045161),(1803,8117274542246028476477),(1804,9298212923638247186507),(1805,118207903088787),(1806,1049465171444646094),(1807,557128634464950065476003823750),(1808,7121294485151041167390),(1809,16913318012),(1811,869296444452093982),(1812,129203219914782),(1813,1053962173465305226),(1814,6678437513345541177480),(1815,118211594494136),(1816,900812294585450633),(1817,6789217058629136621704),(1818,113259361779743),(1819,123709353820320),(1820,815239504021627016),(1821,8892375602350840471697),(1822,716156463526002742),(1823,37783211921949165929889821),(1824,129207314800794),(1825,981899631557959818),(1826,309519165923789313519502458912),(1827,7084252339176946802713),(1828,7121168378859754864656),(1829,8892267487368991449233),(1830,8707921672960638042284),(1831,127556033904821),(1833,129207314800841),(1834,9298240006267967209642),(1836,1058472370632253579),(1837,12765628834200420999194),(1840,128103306305670),(1843,995415928602190022),(1844,124806650757288),(1845,98967590600871),(1846,1099011914909573335),(1847,133605361377415),(1848,1012654900665982928595003260938),(1849,1058466323049701515),(1850,716158662750707862),(1851,37783101309053563100954672),(1852,16980287672),(1853,14027399352),(1854,9298240006267967250602),(1855,8855148803289835233310),(1856,5829869268256850755614),(1857,1040418382992457758),(1858,15503728809),(1859,1094495120404078731),(1861,810742502202212376),(1862,1053941280395296874),(1863,1080950779504353327),(1864,927840490828922958),(1866,1139509673315336247),(1867,264946977058585753522872246294),(1868,126453636219014),(1869,139101912760504),(1870,981870484633411611),(1871,1085494518957326504),(1872,12953460851),(1873,139104530268344),(1875,133052987965608),(1876,1053944571010342955),(1878,1008905284121591904),(1879,711654509138894875),(1881,1008893188151312417),(1882,1035926881885814886),(1883,15348200029416728420384),(1884,1085495067438088337),(1885,1094502817254269082),(1886,1094495120404390089),(1888,1008919572671488031),(1889,11806425149670160719904),(1891,833265447470293131),(1893,16242098231),(1894,1062978719373934731),(1895,1080969473349263407),(1896,8855301948225745174700),(1897,279807093454708262015361998880),(1898,102266662445195),(1899,594274090083935937877033230476),(1901,123709018071193),(1902,1067467472507240593),(1903,963857191340261423),(1904,123709823811791),(1905,123315045737123898500644930),(1906,1058470171944280203),(1907,7895990152011029422129),(1909,104576695564622343550132250),(1910,7896048723000072126550),(1913,12765583798204147130397),(1914,106390084321065885076029457),(1915,9298140877039728304144),(1916,1085496717913841871),(1917,279803768724178326555694850080),(1918,963883579619328031),(1919,1094503917570875561),(1920,981863889644150815),(1921,1085496716705767594),(1922,927827288299634705),(1923,64684172933940255078326358),(1924,16309035189),(1925,123708950970513),(1926,927843788423381039),(1927,123705796829329),(1928,96768768655403),(1929,1884374),(1931,1067482319001608397),(1932,15101198369),(1933,14462504088657352523800),(1935,123709286514833),(1936,720655664368648273),(1937,76472675437228434505547921),(1938,981886983952621703),(1939,8707655931444491026493),(1940,837719562094108699),(1942,7674750846159474008204),(1943,66498483964537087903039633),(1944,66196547657538609962229900),(1945,55617266144289887205113992),(1946,76472675473257231524511897),(1947,118477903405421912725274630),(1948,1139544312159510685),(1950,7674566196924947456136),(1954,16308936857),(1956,8855491110951476633678),(1957,64684505060910222651138134),(1958,1134986279256711215),(1960,7859141725703172726920),(1961,309517351981630540618521763869),(1962,810742502202245148),(1963,134155922120857),(1964,7859141725703172726934),(1967,9298244509318241558704),(1968,9298212975316300472413),(1969,8744535901644524716168),(1970,1945623766286172220),(1971,596758434082315237256351776912),(1972,9335110971468507898056),(1974,133606233538741),(1976,1139543212379734221),(1978,98967926169768),(1979,128105185681579),(1980,1884275),(1981,6862891410292029530143),(1987,8892353066758370107560),(1989,9335101967019038744765),(1990,10551974491763392094230),(1991,8966099522201434030248),(1992,8855491099955487432747),(1993,15771877406),(1995,1135020366399406204),(1996,8855148809893817745441),(1997,1008893184392421393),(1998,309514329630138465305269288977),(2000,864774697848676383),(2001,711652310518341665),(2002,15436283928),(2003,981883686357368922),(2004,711654513232846881),(2006,9298086840441269624910),(2007,869293696008462448),(2009,9298240005716868702286),(2010,940910601039015841510602686524),(2011,927847080649941023),(2012,465519862336850895076083253388),(2013,869295894763380881),(2014,8043649714780571410522),(2016,127007485648977),(2017,76171182131337843545833642),(2018,8154384211972057038987),(2021,9298140900131283918875),(2024,9298212957725321977899),(2026,1058470170803527819),(2027,66498041368780108440174737),(2029,9298244509318174482601),(2030,7600743167640612773912),(2031,58337459990950886725853323),(2035,927825088202604561),(2036,927825095785963544),(2038,8043618171438351753274),(2039,123709353623709),(2041,9297870667660967288857),(2042,8264843959342521901081),(2043,67706967192906584519057504),(2044,8486484144393913065499),(2045,1035941170838233105),(2047,14428987415),(2048,1094495670428688586),(2051,711652313672572952),(2052,279806791223248854758038175773),(2053,981871590654828571),(2054,708171221535739103332985470998),(2055,9298240006262598221958),(2056,864778000075071521),(2057,55616380669045303061651592),(2058,7084387477404552478753),(2060,114363102224523),(2061,100949475383920686996774982),(2062,932356187030601873),(2063,56825306493165181198278795),(2064,1139544310817661106),(2065,56825306493165181198278796),(2066,8265069192108837552161),(2067,1139531116342124698),(2068,8486367051903113371681),(2069,58034269170230913495998497),(2071,7674638254519522304140),(2072,132505379922118),(2074,1302574),(2075,7084401006901038776476),(2076,133605830647955),(2078,856725236946700783730016108570),(2079,1085496716705276043),(2081,968389932321726615),(2082,1094506666283147464),(2083,133605092925590),(2084,8966131047950527881366),(2085,8634067138824709456011),(2086,7859263322892843270280),(2087,995411530085949640),(2088,7453326872378002735243),(2089,76171255940832136789590160),(2091,1040449725315235974),(2092,13577312604388730609711),(2094,8117553796213143863435),(2095,8929264587998345420939),(2096,1581102),(2097,113262650966160),(2099,702645114417717281),(2100,8966171583096624423118),(2101,5111761502066994175337067939487770),(2104,8966158071747718054092),(2105,8559852250736550707232),(2108,7707939643711617809718839538794561),(2109,9298244509318174752942),(2110,123709823377561),(2111,8966153565948933161160),(2114,1139544311152779416),(2115,8855432569110029525192),(2116,8523413693780991402118),(2117,8634058125027982229642),(2118,118211594559689),(2120,1661864000654606384),(2121,3772884750793626197420324711481376),(2122,1414215499172503602),(2124,9298240006266356580493),(2125,5111761487557965824537955056091168),(2126,64078972100324597892792456),(2127,76473450479738995181469900),(2134,981863889644412959),(2135,12765561280206010277919),(2136,68008940267284168001929247),(2140,15436611648),(2144,37782879758955350617096239),(2148,15436824666),(2157,8634085138376321482785),(2158,11677589535),(2166,309517351981630540618521722909),(2167,1035933477612822561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e448983cf007d 0x24860158cb484f3 0x27ec499ccf10b71 0x258e1eb803e928b) (w 0x4c24b7c56d0b55 0x25e601f8eed005e 0x111433383d50605 0x254a181c60704c2)) (q (w 0x18cc16384ab0cbe 0x18a4181809b013a 0x60c1e78eed005e 0x132c12088ca8607) (w 0x21ec04d809d05ce 0x12ac20c46338306 0x1ec2d68447126e 0x1b844ab856d166a))) (q (q (w 0x252418186331036 0x84017838702be 0x1c6c5198eed0046 0x266c3d8871f14a6) (w 0x4cc43d80e5034a 0x36d2181c18704f2 0x15b459a85ad088e 0x28cc13c86e112ae)) (q (w 0x10664cd87b10e36 0x121c04e84a31df9 0xc0c2058419091a 0x60c0c385b91296) (w 0x57c4a4897901be 0x3bb4011802f070e 0x21ec01f80e5034a 0xdcc13c813312c6)))) (q (q (q (w 0xbc1b9812e8607 0xc0e01f83031dda 0x3740c18f631145 0x694072812b0833) (w 0x242a251c13304f2 0x2ecc1ae83e7058e 0x12ac21984750efa 0x1b444b785ad0a1a)) (q (w 0x10ce2b685530aa2 0x1062286cee712a5 0xd0c78346338056 0x1b7c3198131033e) (w 0x242c25585ad0ace 0x18ce0158279058e 0xf9c1ac84190261 0x1ec421989570c66))) (q (q (w 0x266c51987fb0eca 0x253431484a30e36 0x21ec13c89271142 0xe1c0af89490266) (w 0xac18188e512c6 0x18e44a5803f1dda 0x3c8462c44199226 0x3c842d6443381ca)) (q (w 0xd641f3876d13e6 0x255c2b68433025e 0x9e40c181870dc2 0xac0af89490266) (w 0x267c1f344339dda 0x4c4095835901ca 0xac09982790866 0x258c1c3887b1dda))))) (q (q (q (q (w 0x244c31c894b007e 0x113c28644338832 0x60c45180a5026e 0x3bb401580df01ba) (w 0x1b844ab4137858e 0x26c62c81890ada 0x4ac48580e50956 0x106421982c7026e)) (q (w 0x4cc43d82791226 0x258c1c3815f1292 0xfc776802b0606 0xfc1e786391296) (w 0x6261da8f4a826f 0xc0e03484d70149 0x4c220cc0d9032d 0x21c117443386e6))) (q (q (w 0xcc0f284328947 0x102c21c80268867 0x26c02e80690436 0x7940908255049e) (w 0x9e06c80df0066 0x26c130806915ed 0x14364e1824089af 0x8426b82e71196)) (q (w 0x794013812f0222 0x36406f887b0066 0x8c22240278866 0x1a4097821b0816) (w 0x27412a825900ba 0x37c06c80270146 0x258c01981e50866 0x10ce1ea803e804f)))) (q (q (q (w 0x24dc09783591df5 0x27422789c312a6 0x244c242840b006a 0x44413d83cf00b2) (w 0x37c06c856713da 0x9e403381950336 0x9c0c489631296 0x10cc09b88cb007e)) (q (w 0x228a26bc1e50c72 0x9c0f286339c72 0x494068481b89ae 0x102c290851b0696) (w 0x27b418c881b006a 0x6640ca849300ba 0x62426b88a301ba 0x79409b803f004e))) (q (q (w 0xac03386328633 0x79409b81950632 0x4de01f80270312 0x228c033850d0139) (w 0x21ec09b80df01ba 0x10cc465802712c6 0x9e18c802b03ca 0x4de4a886b711dd)) (q (w 0x3b7a0c4c33f1c9d 0x27540c488a30f42 0x62635a8a3b12a6 0x18dc0b180cd043d) (w 0xc442688ae514c2 0xf5c4a986b51dbe 0x12a2188c3d5000a 0x347414580571622)))))) (q (q (q (q (q (w 0x15e1ea82250d3a 0x270c2ff869b0d79 0xc6613d90191ad2 0x1d0c1f3834f0575) (w 0x170437a434b8ede 0x1f543f386110cba 0x254c31582cf0696 0xa9c6e18de9144a)) (q (w 0x3c4c13c82210546 0xf3c48988e51d96 0xe1413183d5000a 0xc6476f434f807e) (w 0x3c4c02b834f0516 0x141eb88e51d96 0xa2e09b803f07aa 0x18ac4ab83b71b85))) (q (q (w 0xb343a643198c52 0x1a1464842cd858e 0x254c0c4838f1712 0xf5c4728ecb1e26) (w 0xa2c01f83d5000a 0xc6470483e68313 0x1b0445185ef06b2 0xc6613c8b070d7a)) (q (w 0x230c76f80271075 0x1f9c1d3876f10b6 0x17bc35d865d172e 0x1a145128c770c56) (w 0x3c4c13c83190d32 0x141e7891307ae 0x3b2c01f831b07aa 0x9c42d434f91ca)))) (q (q (q (w 0x230c3858edf1076 0xf5c47282790ede 0xf5400283cf1226 0x2e345654027807e) (w 0x9c3ea87e7164a 0x244c1ea8005059a 0x239435a803f079e 0xb341a7838e870b)) (q (w 0xf3c48983d5000a 0x4dc47286b5007e 0xc62145c1890516 0x239476583b30d32) (w 0xd3e01f83cf1226 0x1a5434685c10709 0xd3c512862b0d9a 0xe0c76187670ff6))) (q (q (w 0x4dc0c4828b0722 0x141668ecb04f2 0xfc1e7891307aa 0x173a0c4c8e50d6a) (w 0x8fc1d183a5086a 0x2fa4366865d0cbe 0x200c6d98d7f0c52 0x1a5434d840b0fce)) (q (w 0x1f846228953004e 0x17146658a251a3a 0x3b2c78988a10676 0x244c1ea8005059a) (w 0x239435a803f079e 0x41e42b88d968517 0x27b4776816910b6 0x2b2c2558ae514c2))))) (q (q (q (q (w 0x1b2401387e71006 0x1409b86b5059a 0x19641e7891307aa 0x3c4c14581890622) (w 0x9e01f88e51d96 0x1a646e382250631 0xc4432c802712ae 0xa2c09b8189070e)) (q (w 0x3b2c35a8f13059a 0x141e7891311ca 0x14120803f07aa 0xfc1eb83d510f6) (w 0x88c11282fe804f 0x6261b48f6c82d3 0x2ae35e80ab0d89 0x129425384551a51))) (q (q (w 0x12ec2d642419386 0x1d7c3178a168517 0xc4625885ae859b 0x251218cc2250df1) (w 0xe342b0433b83d2 0x10e46f3434f8d0e 0x169a1c2c9a90b8a 0x16e21c3c1f703c6)) (q (w 0x14fc3be438d95a2 0x339c46f44338a7a 0x135e26c8ad08927 0x14362ae8ded0ac1) (w 0x14fe4c4857110c5 0x26022d3cfa1122d 0xb3c15d45cf89fa 0x18ce50588b68577)))) (q (q (q (w 0xa3231bc6ad015d 0xb1480c82a70c36 0xa9e37b8b70851b 0x1a1637082a50c41) (w 0x5345898b6518b1 0x129c012828c8d0f 0xbb475c8847094a 0xa14313402589a2)) (q (w 0x1184139428d88ca 0x1bd6062872e84e7 0x3792153c2a71d85 0x76c2dc46f783ca) (w 0x1c2e4e18ac08df3 0x1592016c02d0139 0x2102397c563151e 0x1d3644189690376))) (q (q (w 0x20fc43f81b90b4d 0xb3c56545a7a022 0x1f5635780ae8f43 0x5ca3c4ccf10f11) (w 0x74c7ee481b936e 0x21ee28e850890b7 0x248a450c8b11701 0x250a451c98d059e)) (q (w 0x21ec36048b796b2 0x2396706887e9197 0x1d444e6815b163d 0x363c48b490b835a) (w 0x6b404d89cc9227 0x252682f8d5a926f 0x252e44189b518b1 0x17e003805f0ca1))))))) (q (q (q (q (q (q (w 0x25c449d8f5310bd 0x295c480895912d6 0xb3c315891c8ca3 0x196e330865b1146) (w 0x266c09d879b1809 0x9fc1f8479b9406 0x1d9c3fd86d10f36 0x2e242b887d50eca)) (q (w 0x220c58283a70d2a 0x1d9c3cd87fb10ea 0x9fe2b886b30eca 0x1a5c3f488910e4d) (w 0x1b4414f85190ba6 0x5fc0be8b0519da 0x4ec3cd87110ff2 0x15c435786b71bba))) (q (q (w 0x2c6c1d383e5048e 0x5fe35b827f11be 0x204213fc56d11a9 0xf9c1638bfd109a) (w 0x6540338b0a853f 0xed40d2813307aa 0x266c3b2829e8a33 0x48c09081250a32)) (q (w 0x42c072887106b2 0x287400d8130853f 0x6e08581e5032a 0x238c04382e10009) (w 0x47c04d809d1386 0x19c0f2801b01be 0x21c200dc10b10e2 0xa7c00d88110dc6)))) (q (q (q (w 0x6e35b8529076a 0x22c085c3d51615 0x14665dc8546853f 0x154431587870091) (w 0x14ac19a87710a9e 0x377c25b84b90a7a 0x1eec40185ad0b56 0x23ac47086af0f5a)) (q (w 0x1662024c56d0d6e 0x3d640cd89c30fea 0x8641b1883303ca 0x1fc4718359065a) (w 0x1404389c71d86 0x694099814707aa 0x23c4024876f0e46 0xa7c40880670a32))) (q (q (w 0xa3c3ea86c90a92 0x3c4c44888e110e2 0x6c1da88eb0a52 0x23a450f817f10a2) (w 0x68c59c401b8d6e 0x15b400d852d0a5e 0x6e35b887111d2 0x238a14fcbcb0c31)) (q (w 0x7b47f7819d833a 0x6c25183d51616 0x5fc35b887110a2 0x21c63088e28037) (w 0x14661ea80051616 0x29540a580f30349 0xe8c1d287310432 0x1dbc3a1872307ca))))) (q (q (q (q (w 0x1243c488e88a57 0x36ac20b88ef0a56 0x238435987d50bd6 0x23c416788eb1122) (w 0x14a478986b711c6 0x12ac0f680a28a5f 0x1f9c02487a111d2 0x224447086b30a56)) (q (w 0x12616786b711d6 0x102c24a84911c2d 0x36cc39e81570186 0xa1c10586931602) (w 0x39545a98c4504c6 0x94402481370b8a 0x14bc114824d046a 0x21c04182cf11c6))) (q (q (w 0x23c41ea80051616 0x1b2411f85ff0a32 0x1adc2948f130faa 0x1094204908a8093) (w 0x56c0ab81790a0a 0x30c02b838e8187 0xc6c002808711c6 0xf5468e85c502c6)) (q (w 0x3c4c0248cf90f2a 0x1adc294887110a2 0x5fc00d87d50a92 0x6e35b88dd143e) (w 0x2cc2024c9bf0951 0x12420540578c66 0x58e5e087668187 0x129a0bcc5850a0d)))) (q (q (q (w 0x8dc62942299386 0x101c351872a846f 0x101c2798d2e847f 0xa8624c82a084a3) (w 0xfda18dd0270ea1 0x20521c7c2f506da 0x5bc42a88750362 0x1256358861c82df)) (q (w 0x3212014c6b10051 0x1a6434545078812 0x14ae33286dc8a33 0x1aaa0f8c1f1071d) (w 0x2904825438f83b2 0x14f6520905c8a5f 0x421a2e9c57121d9 0x34386461d880e))) (q (q (w 0x17e110805e8c67 0x352234bc4072089 0x101c6cd46ab8192 0x97612e885c8d67) (w 0x1c2a101c2030e49 0x13344be46dd880e 0x13c62b684f08e17 0x1c361b683670015)) (q (w 0x2e22388c9c72069 0xecc73447258d32 0x12446e143b3876e 0x298444947278dbe) (w 0x10840038d328e57 0x1292398cd611ab6 0x14d23a1c999192e 0x1a0c3d547718d06)))))) (q (q (q (q (q (w 0x1e260f785b88f0f 0x75e4b881e303ad 0x12c43c2c62b0f09 0x1f566fc88828f37) (w 0x1a3a234c48308d1 0x405448047e98a1e 0xde634d83788feb 0x21367d48ff5107d)) (q (w 0x2eb20b1c16307c9 0x3ddc335485d8cae 0x35fc31e83df0cde 0x5c4026819e8cd7) (w 0xabc0cc417182ee 0x8e412684c0855f 0x24e40a688fa8983 0x53472d48a390f2))) (q (q (w 0xa7614e8820929b 0x1a4a144ced50511 0x25924a8c501063e 0xac43f749579c32) (w 0x258e5158ae71722 0x25e60d6819b0ea1 0x427a172c2e51b0d 0x2d0c6ef497d8cd6)) (q (w 0x2b9c1588b90930f 0x263e1a88c929317 0x251a4dfc0fd2025 0x3f406849ed8ada) (w 0x214c1d3890c81a3 0x5c40cc49f59486 0x27b64f6893882e3 0x102c34f83830dbd)))) (q (q (q (w 0xe0e2da85350872 0x198432e84b11f65 0x187c5f486268dbf 0x2b0c65585b4942b) (w 0x17dc26685071712 0x287662686248a0f 0x217c48b81c9103d 0x17e434541cb8396)) (q (w 0x247c25889108bf3 0x28ee2338c4e943f 0x182406582230641 0x13e429086c30d1e) (w 0x31bc2e2840b0e5e 0x2e4a397c46117c2 0x2422397c72f0916 0x2dfc50a4a3d8962))) (q (q (w 0x18f42574a418b8a 0x290e34e87e0895f 0x34e4062820f0d25 0x2d8c23385390ac2) (w 0x4aa522d00109fa 0x2852531c02b03ba 0x32c4f24a6b9486 0xa6c37640cb819a)) (q (w 0xf8c12386d119da 0x29142e3424787ca 0xdf41848d430537 0x29ee27e85610266) (w 0x119c0638e6f0419 0xdf40998ac915fe 0x1a2c34785c70612 0x29ec2b386cf0d2a))))) (q (q (q (q (w 0x29ee3fd8a0909fa 0x80a53fc39920e5 0xdf41bd80470522 0x170c0018202808f) (w 0x2d8c74085388007 0xdee20a90308523 0xdfa541c02b17f9 0x2b3a368c6d1152e)) (q (w 0x5cc25284a7090a 0x348a30ec61d151f 0x1dc2bd857920e2 0x336a2bdca230c3a) (w 0x288c35e80770f0e 0x37d4568857b1c06 0x187431b88828c3b 0x2a9e4f481808f0f))) (q (q (w 0xeac16389ff10e9 0x180c6d185670fda 0x1b0436286950d3a 0x285c678884b1116) (w 0x171c542840b035a 0x16cc7c987870c3a 0x368c178887493ff 0x1aec34e8e3f0ce6)) (q (w 0x1da339c3590d2a 0x97433987fd151e 0x2a14205849113fe 0x6b42d98f930b8e) (w 0x285c4458ad10ace 0x1e1c30e8cf11096 0x97455387d484bb 0x9763c3857b0c3a)))) (q (q (q (w 0x15ee21f86690c11 0x4aa2d9c0791095 0x421a0c12f0682 0x3abc429461d84aa) (w 0x19ce74e88ff0276 0x20423c3c5fd142d 0x239a3eac8df037a 0x1f0c3d249ff9e52)) (q (w 0x2a9e848865e951f 0x235a557c2cf0cbd 0x12944db8ab3882a 0x126429580f1094e) (w 0x2b06564807681e3 0x418256bc6751905 0xf3c40985d304d6 0xd3430a8de895c7))) (q (q (w 0x1bec3ed8811053a 0x18a43d688250ede 0x50c5db8dff042e 0x20541d385710896) (w 0x11ec307461595c6 0x190c342447588ea 0x37a42468b2888f7 0x1a3c1c486c08d0b)) (q (w 0x2a4c437869b09f2 0x22121c4c4610992 0x15dc25d8e771f26 0x39fc44588870742) (w 0x3e6c2d9808b00f2 0x1f0c19f87a48117 0x40e2264cae71452 0x120402d45b38b8a)))))))) (q (q (q (q (q (q (q (w 0x12060a6875480b7 0x19aa437ca3500ed 0x3f6c7c3466b9886 0x33e06786c095c7) (w 0x20ac41f81cd106d 0x2bbe0e2885e95d3 0x2b42402c80506fd 0x262c2644af78c5e)) (q (w 0x18ec608909e8993 0x2c4612a8eb4960b 0x4fc6db8b670c7e 0x1b142038af5080a) (w 0x320c30086bd0d3a 0x2a2e12f8a8a9657 0x415a3eac7d510e1 0x1b644f14a499492))) (q (q (w 0x34d4245855c8db3 0x2ce675e84fd09c6 0x66a5a1c0ff0355 0x3402e80e1068a) (w 0x307463789b8868b 0x2d362038e4109f2 0x1c9a5a9c14d0aa9 0x115c4f747278d32)) (q (w 0x1b04292840a96b3 0x26744d145259cf6 0xb1c793499d9926 0x18925b2c3e707c6) (w 0x2ada5b4c4652032 0x12825c9c0c9018a 0x14d423b851d08b2 0x6b457985bc972b)))) (q (q (q (w 0x1e0a579c75102de 0x186572845900c2 0x21423c1c62f0719 0x3e2c6fd4b9b8d6e) (w 0x1d4c0748364973b 0xc9c10c87050dde 0x37a461043658162 0x33d436680f90c52)) (q (w 0x1ba437687090662 0x224447583990dca 0xb4c16c82c711c2 0x359c6c8823a8663) (w 0xcc4079803f1a82 0xb1447187650ff2 0xdf403d80751362 0xddc131826f06ca))) (q (q (w 0x1e400286c90c16 0x238444888eb0732 0xb4c16c82c701ca 0x432434a88fc85a7) (w 0xcec6a386c111d2 0x359c42885c71302 0x2a401f883302f6 0xcc405380f301ce)) (q (w 0x238c0398075011a 0x1c543b287f900f6 0xb4c1bf875b1362 0x3941cc860b06ee) (w 0x1abc07c408d86b2 0xd8c3a38709062a 0xc9c1b286ef0dd2 0x26c41be80750162))))) (q (q (q (q (w 0x33bc3b2826f04d2 0x23ac1cc808d07ca 0x33e2046c8e11122 0x18a433682e305d2) (w 0x17dc192832b0d9a 0x2a63578c21062a 0x13a486487370949 0x34ec3498d431526)) (q (w 0xfc6b385c71302 0x1d22054c3090152 0x2af4366867b0a2e 0x1d1c05488f10c56) (w 0x1cc03a80b10dde 0x1fec03d837d11c6 0x1d943b389b11406 0x1e4002860b06ee))) (q (q (w 0x39447088910732 0xb7404688f080e7 0xe640398c9907c6 0x2363f98f7880e7) (w 0x155434a860d0d99 0x3c4c6a390c90d1a 0x23405787f30b8e 0x29c05c860b06b2)) (q (w 0x23c43a2808d062a 0xb6416e83590dda 0xf8c1348309064e 0x1d941bf837d1932) (w 0x266c5048a330ff6 0x224403981a50e36 0x1ce1cc837711d6 0x1cc02282750349)))) (q (q (q (w 0x14cc69e40738732 0x1304226408d9a9e 0x102c26487351996 0x41c2054cb47091a) (w 0x6a458788270d36 0x31f2058c4fd15fe 0x26a46d583d9084e 0x113c1ec80a881f3)) (q (w 0x2c403b8de91652 0x10e43b88c288153 0x2aa13acb670816 0x2e245718683182e) (w 0x17dc07c8a3914f2 0x39aa169c7f304aa 0xb4c2f3907b05c6 0x29e43f980f904aa))) (q (q (w 0x2a207cc5f71472 0x3e46db8b291526 0x1adc01385f71772 0x9d2054c6b1015e) (w 0x2e2451c840b195e 0x3e62fb86851772 0x9d67358e691ae1 0x9d417182f107b5)) (q (w 0x3e43f98a7904aa 0x1ac405786b7004e 0x102a054c0a906ee 0x112169cd7f1a76) (w 0xd446f140458732 0xe6402289a306aa 0x21bc5d08a9285b3 0x305c7d2431580ee)))))) (q (q (q (q (q (w 0x1ad40da81c71106 0x18720e3c6b7004e 0x4fc338877f055a 0x39bc3e685c71476) (w 0x180471786bd0686 0x2caa195c4fd18de 0x168a198cad10afa 0xd9620284071866)) (q (w 0xcc41b2888d16dd 0xcac27e87cd0b8e 0x9c05486b506ee 0xcae35880af0d6e) (w 0x1f345b783890b8d 0x9c27e832b1d7a 0xddc35880af0d6e 0x1fa4360432b8152))) (q (q (w 0x14e4549869b0663 0x3c0c2578f7486cb 0x1a6c34e840b0fda 0x430448d44af8662) (w 0x1ad417182f1000a 0x1a42260c2c70152 0x1fb228bc6c10a1e 0x1a742058eb50982)) (q (w 0x2cb430185170d36 0x260c25782cb0b8e 0x14d429c852b082a 0xcac03b83650932) (w 0x2bc1bb80a90d6a 0xd9635b80270d62 0x13d4549837b209d 0x9c195807706ca)))) (q (q (q (w 0xcae35880af0d6e 0x14e21b2c4c30fe1 0x12be27a869b0662 0x119456a85178816) (w 0x171c69d8cc68bcf 0x9c1b2852b0bce 0xddc35880af0d6e 0x1dfa1b2c4990152)) (q (w 0x2a4c2058a6d16fa 0x1ad45d185e7895e 0x1adc013837706ca 0x187605486b1015e) (w 0x130475a869d019d 0x2d1424386030cde 0x102463989830c3a 0xb2c19584c3080a))) (q (q (w 0x1ad42f38ba50b8e 0x1adc013837706ca 0xd9605486b1015e 0x2c42260c6030f01) (w 0x209c36286710d3a 0x15143f545e79c3a 0x1db44f985ab0a86 0x43bc611847314e6)) (q (w 0xdac1cc840b1f4a 0x1b0448d860106b2 0xc9434e8f090d7a 0x43242b684c11d6a) (w 0x24b42f384fd09ea 0x9c2da896906ca 0x2bc26489830d6e 0x2a435a832b0d62))))) (q (q (q (q (w 0x179e1e990ee864b 0x7344108e4b10c1 0x1ad41e9891b03aa 0x3eec4104603835a) (w 0x6d40df837110c2 0x180c441874d2052 0x2a419585b512d2 0xeaa301c3250d6a)) (q (w 0x2bc6478e1d09ea 0xeae35b80270d62 0xc1c02283552019 0x24b41bb886114a2) (w 0x1ad444188ad12e6 0xbcc033902e8c3b 0x220c49f807b1042 0xd941d5891b0c3a))) (q (q (w 0xc944c589830c06 0x16d44b486b1015e 0xbce05486b50656 0x4040998e751ff1) (w 0x1bec0218c928c3b 0x18742a887ad0ede 0x2bfc27490c90ada 0xe641798101182e)) (q (w 0x25a41b283ab1236 0x260c35b80270b6a 0x2bc19583251316 0x180c05486b50d62) (w 0xdd45fc8a728087 0x8941ee839906be 0xc944c589830442 0x1ad435880af0656)))) (q (q (q (w 0x2a40218fa50c06 0xeae1e9891a85e7 0x16d44b4856d05e6 0xcac192898b1306) (w 0x2a435a86b1015e 0x13f414d87cc85e7 0x1ac405786b7004e 0xa6e19580a906ee)) (q (w 0x2a414d82f32191 0xb2c223880c85e7 0x220c0758e971626 0xa6c864856d05e6) (w 0x260c30180431f4a 0x16d44b483251316 0x24fc19586b1015e 0x10e35a80a906ca))) (q (q (w 0xa6e57a84d920fd 0xa72179c40720fd 0xd94179844f1ff6 0x1adc01386b1015e) (w 0xc9605486b50086 0xeaa301d08d16dd 0x1a4635a861d83aa 0xf4c0028d6d1235)) (q (w 0x16b43dd876f07b2 0x13244c1856d0d22 0xa6c4b484ab0656 0xd94179844f053a) (w 0x1adc01386b1015e 0x1ad419288830086 0xe6437f43258152 0xcae3dd876f0756))))))) (q (q (q (q (q (q (w 0x113c1928b392191 0xd94021829b05e6 0x2bc35b80270152 0x111c3f140438d62) (w 0x5643a68ac11bbe 0x28ec3bf8cc901fa 0x159c2028a390b46 0x29145b78e1d081a)) (q (w 0x171c57f89911cde 0xddc49f87cd0962 0x9c27e80430526 0x25a435880af0d6e) (w 0x2b943bf40a98d6a 0x26e455b8b930916 0x1f345e885c70816 0xc9627e8aff1cde))) (q (q (w 0x1adc01383770152 0x2a635a86b1015e 0x171c287872f1371 0xbcc6608aff0d1e) (w 0x2a4203869b136e 0x9c27e804306ee 0x2a635880af0d6e 0x246c38d81e32019)) (q (w 0x21844668e3f14f6 0xd642b3857f035a 0x38bc4c18a450b7a 0x1a5434c85c70c06) (w 0x1f34192840b01ca 0x2f1434b85390662 0x1adc01384fd0152 0x10c1bb86b1015e)))) (q (q (q (w 0x15c45ed40a98d6a 0xc961bb8861119a 0x1a5419286f91231 0x24fc864843f0d7a) (w 0x180c27484c91306 0x1dc2da8dcf053a 0x1ac405782f30152 0xcc635a86b7004e)) (q (w 0x220c7d283990901 0x1e240ed81e91236 0xcc45758695064a 0x16d42dc860309d2) (w 0x13244c190c90086 0x1adc01380a900ee 0xcc635a86b1015e 0x4041ec8d5113dd))) (q (q (w 0x377c22381ad21de 0xb2c50189f30a9e 0x1b3c5e787f91002 0x9c35a891b0732) (w 0x10c14983770d6e 0xd9605490c90ada 0xdc40f88fbb1d69 0x23f43a690290722)) (q (w 0x20843d887f91bbe 0x220c857807b1406 0x305a240c9690ada 0x377c1b290ef0d06) (w 0xe64367880113e6 0x1adc01386b51236 0x10c14986b1015e 0x1a5405490c90ada))))) (q (q (q (q (w 0x10c149848107a6 0x13244c1893f2192 0x1adc01380a900ee 0x1a5435a833112d2) (w 0xd9635880af0d3a 0xa740e8832b1bbd 0x1dfc7d280e1071e 0x10c1498cc9182e)) (q (w 0x25a42b682f3127e 0x13244c190c90662 0x1a7435a80a900ee 0x9c1b284e916c6) (w 0x74635880af0d6e 0xc8c3a68c8f2051 0x387407281d11106 0x43241b284e90a72))) (q (q (w 0x2a403b84c91306 0x1ac405786b7004e 0xa4c19889690962 0x74635a893f0086) (w 0x13a440081c70315 0x218446683250d9e 0xa4c1bb869503a2 0x25a42b6893f0086)) (q (w 0x13244c190c90662 0x1adc01380a900ee 0x62e35a86b1015e 0x1b041b883d30e99) (w 0x141cc82b4838f 0x71c48d902907b2 0x62c02182930962 0x13244c1833112d2)))) (q (q (q (w 0x1adc01380a900ee 0x1ad449f86b1015e 0xb6c1a68046838f 0xf8c6768ec3157a) (w 0x10c149839919c2 0x43242b686b512e6 0xf4c44140478152 0x387427490af03a3)) (q (w 0x1fec023891b0d7a 0x1ecc3b786fb1406 0x71c6ef87bb0f62 0x25a4258856d0316) (w 0xa4c26489830662 0x1ad449f90c90086 0x1ac405780a900ee 0x333a0c5c6b7004e))) (q (q (w 0x1a6428c868d0a02 0x10fc07885c6838f 0x9c51c8aeb019e 0x62c02183770d6e) (w 0xad635880af0d32 0x1143b3898f1345 0x220c814814d045a 0x2a486486b1015e)) (q (w 0xad44c1891b0732 0x734479432b8d6a 0x29b4232900e8663 0x2df421f85c718da) (w 0x2bac0678b070d7a 0x1ac405786b7004e 0xad40c5804306ee 0x120607589a286cb)))))) (q (q (q (q (q (w 0x1e414e41d183a2 0x3e943bb88828a1f 0xdc40f188611ff2 0x1c8c649891b03de) (w 0xd6436588030ede 0x16f43628567035a 0x260c0c580a91dc2 0x1a6c34a86b5056a)) (q (w 0x1a4635880af06ca 0x246c1b881d11f49 0x260c05490c91926 0x7461ac86b5056a) (w 0x108c1928d510efd 0x40460b853b09d2 0x1adc0138cc90bce 0x2a486486b1015e))) (q (q (w 0x1ad415a89830316 0xc960d683650d2a 0xc9419583710e99 0x1c8c3b786c503a2) (w 0x25a42b686cb1006 0x1a5405490c90d22 0x1ad415a898306ca 0x1dfc5be87b883a3)) (q (w 0x18ac1658b6914da 0x1adc01381d10c52 0x260c0c580430526 0xd9434d86b5056a) (w 0x11f20e8c6b1015e 0x102c30484570442 0xf44536877f16fa 0x18a431582cb16d2)))) (q (q (q (w 0xa4c1bb86b7004e 0xad44c1818b0086 0x1ac4057869b0d6a 0x171a192c36503a2) (w 0x13a43e68e2f15fa 0x1fe44da8a03215e 0xcac19286cb1702 0xddc35b80271106)) (q (w 0x1a540c580430526 0x17bc35880af0d36 0x15b41b281d10d76 0xad44c180a92192) (w 0x11f61e9832b8d6a 0x179e1498717172d 0xb2c5c58a6d0efd 0x246c1cc85e70c56))) (q (q (w 0x9c1958cc908fa 0xa4c35880af0d6e 0xad44c1818b0086 0xd940e886bb0d6a) (w 0x3fe416e816283a3 0xc8448d829d119a 0x33240f181e103b6 0x4324021829306ee)) (q (w 0x1a7415a89830152 0x62c34d8ee10ace 0x7444b485bd035a 0x1adc01383650d6a) (w 0x268a0b1c6b1015e 0xe640228a7306a2 0x1a5435a82b51306 0x2a4864814d06ca))))) (q (q (q (q (w 0x200c39184808657 0xc940fa86cb1f4a 0x58c441832b1236 0x3b842de8567035a) (w 0x2a486481d112d2 0x1ad415a89830316 0x2bc1b2869b0d2a 0x13a485741638d62)) (q (w 0x3943d885391406 0x5340df894b0b5a 0x10c35b80271106 0x15b44e1829d0956) (w 0x1a6c0b1817312d2 0x62c35880af06ca 0xad44c180a92192 0x11c1d541d18d6a))) (q (q (w 0x1ecc3b786fb0ff6 0x15b425585ad0f76 0x1a6c0b1817312d2 0x62c35880af06ca) (w 0xad44c180a92192 0x74430e81d10d6a 0x5cc4e18969053a 0x1a6c0c586b502c6)) (q (w 0x11e35880af06ca 0x41c0828167041d 0x2a627e8aff161e 0x20a20b1c1d91aa1) (w 0x324c1f3898d05ba 0x71e0e38ae68317 0x13d4061c4210185 0x1fa436141d18f56)))) (q (q (q (w 0x13d46f58d3a856b 0x351c054850c864b 0xefc008432b89fa 0xde429a43658776) (w 0x177c3e643ab8816 0x177c4a844218a6a 0x16b2210c5350842 0x1d40a4447d919e)) (q (w 0x7b47874075834a 0x16e426b85bc83db 0x14360c7813089af 0x179e30c85f70bc9) (w 0x16f22acc55907c1 0xf3c41a460983ea 0x18761d383a1106e 0x20c2348c07b1059))) (q (q (w 0x7b440346bb810e 0x1be60f190068d97 0x1eb4337876f0181 0x2edc0a185530c52) (w 0xdea060c3990ae2 0x76c3484553880e 0x37c427a86028d23 0x20aa37fcab50b6a)) (q (w 0x1bfc31b46918d22 0x78c41647099082 0x1dbc58d807b106e 0x69c4164715835a) (w 0x201c71d86ba8e2f 0x2bfc38b88391fce 0x180464189fb00ee 0x1ace38481810d66))))))))) (q (q (q (q (q (q (q (q (w 0x20b458d813b133d 0x6b41f781a7106e 0x14e4360835901ca 0x27a455a851b0a42) (w 0x33c441e882b0fee 0x2ad4266855312ee 0xc52359c8490d66 0x7456846bb9322)) (q (w 0x14d428d86bb184a 0x7dc37c401d8b6a 0x2b444378c808d77 0x1acc2da801d0836) (w 0x1c5430e8f64803b 0x2d8441c86910ae2 0x7426f88070d66 0xd6434a85b91092))) (q (q (w 0x1acc3f98b891902 0x14f437a882e8c3b 0x2b44279853916c6 0x136457a861d107a) (w 0x2bd45dc801d09a6 0xc5200ec6b3003a 0x31c19044d98afa 0x13d419e85390706)) (q (w 0x16d46f884d32042 0xdec03b438389b2 0x1bfc50b857d0b16 0x21021bdc01d0706) (w 0x13661bd83838c6e 0x14e45b180c5105d 0x134c27982510a7a 0x742be85b51be2)))) (q (q (q (w 0x285c2ca8df089a7 0x134c26c801d184e 0x1dc56d401d86f6 0xc946b0808d14d6) (w 0x32e42e28b7f1d76 0x28e21bdc00d000e 0x2124269c4c90f0e 0xb3c1bd88432182)) (q (w 0x1ac41ec80af1062 0x20dc00e88451f4a 0xdee41983d7106a 0x212226ccebd15a1) (w 0x210c2dc90852182 0x3e945668ce300ee 0x2bc1ec8831059e 0x59c02a80530d62))) (q (q (w 0x20d441b883306f6 0xdee00e884507ae 0x2bc39a8cc9105d 0x20cc2c5c6b1008e) (w 0xdee1eb837b106a 0x187605786b11065 0x20dc0ef81bd0d95 0x21ba31bc37b105a)) (q (w 0x17f42058ad10916 0x1a462b38a7f064a 0x1a6c7708dcf1fd1 0x18741bd882d0d7a) (w 0xb7440346b38b6a 0x17bc19284111b9e 0x1a442da84ab0d66 0x20d441b84d31092))))) (q (q (q (q (w 0x74422861d0c6e 0x3b0c11743259f4a 0x77c0d2899b0eca 0x211457f857f01ca) (w 0xdec4168837003a 0x2b0c0e8401d864a 0x7600e80771f4a 0xa61bd80291065)) (q (w 0x128c41c401d803a 0x264456884150823 0x20b4415813b107a 0x21ba09dc32506f6) (w 0x33c47d28077098e 0xa409d861d8afe 0x1874415401d803a 0x212441b801d074e))) (q (q (w 0xa465184108053 0xe9c415857f19e2 0x20b441b8849003a 0xe0a00ec32506f6) (w 0x742be8a17184e 0x2b1442781088053 0xa403b84c716fa 0xdec00e8a170afa)) (q (w 0x20b42678410803b 0xdec00e85b5064a 0x743718806803b 0x76192837b105a) (w 0x16e2014c4d900ed 0x20e400e80290d76 0x414c20184e48277 0x1ac405743258916)))) (q (q (q (w 0x4ee419813b06f7 0x20e409d86bb0b79 0x2d742e3401d803a 0x134c34c8a8f019e) (w 0x28d47d240cf9e12 0x13d41bd413b803a 0x5cc7d287ab0707 0x76419801d0276)) (q (w 0x2ba09dc2ed1d71 0x15ac50944039b52 0xd141c744118ad2 0x18766b78162868b) (w 0x18de41d86b71065 0x20ea348c727015d 0x20cc0d58d590d6e 0xdea359cfa3035a))) (q (q (w 0x18740cd86bb80ee 0x3e8c41986b300ba 0x187624c8549035a 0x54c35b858b1075) (w 0x162e7d188330c3a 0x2e441ac8629154d 0x3a8c42d82cf00ee 0x20ec2ff8845015e)) (q (w 0x1adc7d280430d62 0x3e8c1ec88311066 0x3a2c1c884990a92 0x1fd42c583c7078a) (w 0x3e8c1ee8ae907ae 0xb4a2c5ca75107e 0x210c1318caf0b8a 0x2bc16784f1097e)))))) (q (q (q (q (q (w 0x3e9402186b1108a 0x20c41cc86b71076 0x21241eb83d90fea 0x3e8c1ee88330b16) (w 0x1b740e842d3907e 0x1adc24a8fa51076 0x1a468a44959066 0x102a262c4c50092)) (q (w 0x2ba2c5c9c3146e 0x125441c461d9afa 0x6aa169ca7505a6 0x28ec1bd44959ab2) (w 0x21147308da686f7 0xb1c167805f0136 0x210c00388492182 0x1624128834480bf))) (q (q (w 0x125402e837b00be 0x20c431b83d70fea 0xb4c41e815507b2 0x29d47d18ae91066) (w 0x17e41f81ad07ba 0xdee2c3858320e1 0x2ba31bcd43015d 0x2974253422d845a)) (q (w 0x1b2e1e988848d67 0x6060c080291901 0x158236ec0eb0039 0x6242e546f98afa) (w 0x2ba384c5f720f6 0xf4c6d146938d26 0x16f43ab85b88e2b 0x1a841de471783ee)))) (q (q (q (w 0xe6c186837c877b 0x1a8662a80ae8737 0x2e42393c9e5015d 0x1b74618472f80ee) (w 0x1cde35780268dbb 0x1d7a3a2c6b111bd 0x1d26785878300ee 0x1d24511474d9442)) (q (w 0x2e6c13c4753835a 0x5bc0d981df0e92 0x5bc3a981ad0ea2 0x9d23a9c75103be) (w 0x1d323abc61914f2 0x77c0b781ad0ea6 0x17c41b474d8ea2 0x226c0ea801280bf))) (q (q (w 0x1d6e68d88f68ea7 0x3742208e310259 0x201a3b8c2231c66 0x20b20dcc80b0372) (w 0x6e60dc81cf037a 0x1c2e2e2870b1705 0x1e123bbc14d1165 0xbbc4eb4781836a)) (q (w 0x1e1e51680ae8f07 0x3a423dcc5c51485 0x1e0c5ad8e851e12 0x275c17a87148fd3) (w 0x1e0c3f480871e12 0x1c5475080ae8e2b 0x13f627e80ae8e2b 0x2ba18ec31d015d))))) (q (q (q (q (w 0x1a34057469d8d3a 0x1a2e34580ae8d1b 0x2ba347c68f015d 0x273c05745c58b8a) (w 0x172e33a85ca8f07 0x1422341c683015d 0x1a6405745098cea 0x1a7e34f80ae8d33)) (q (w 0x2ba27ac4f5015d 0x13ec05744f989f2 0x142e33a850a89f7 0x2ba281c503015d) (w 0x1a6c05745018a02 0xc7e18f80ae8d37 0x2ba113c675044d 0x19d42e447e99592))) (q (q (w 0x1fae33a8ade8b93 0x2ba3f6cb03015d 0x2ebc05747f79722 0x20365e280ae900f) (w 0x2ba415c6751849 0x26a405748319772 0x43e08780ae9077 0x2ba420ca85015d)) (q (w 0x160405748439602 0x211666080ae8b03 0x2ba427ccaf015d 0x1004057485b9996) (w 0x21be33a8c268803 0x2ba459c991015d 0x19d464f48cd98ba 0x23ce33a8c64919f)))) (q (q (q (w 0x2ba3fec7fd015d 0x2f4405749199986 0x236e46d80ae927f 0x2ba4a5cd47015d) (w 0x1f8405749819a8a 0x263e5f180ae8fc3 0x2ba4c8cd1d015d 0x19d463f499f98a2)) (q (w 0x26d670380ae9353 0x2ba4e7cde1015d 0x2e0c05749d79456 0x27ee73780ae93cb) (w 0x2ba509ce6d015d 0x34ec0574a2b9b86 0x28de61d80ae945b 0x2ba522cd3d015d))) (q (q (w 0x312c0574a519d0e 0x29ee75d80ae94eb 0x2ba542cebd015d 0x316c0574ac995fe) (w 0x2b6e57380ae95ab 0x2ba514ca29015d 0x374c057478b8f16 0x2b9e67180ae95bf)) (q (w 0x2ba552caa5015d 0x19d47534ae99dfe 0x2bfe58a80ae95fb 0x2ba34bc697015d) (w 0x41240574b01a042 0x1de03b80ae9607 0x2ba3e6c7cd015d 0x40040574b07a0d2))))))) (q (q (q (q (q (q (w 0x283e50780ae9623 0x2ba58acf39015d 0x41c40574a7994f2 0x2cae66480ae9637) (w 0x2b8215fc675057d 0x3e3c0574ae18cea 0x1f4e3e980ae9673 0x2ba28cc519015d)) (q (w 0x22640574a399472 0x2d7678480ae9133 0x2ba1c2c385015d 0x6240574b679b56) (w 0xd3e1a780ae8313 0x232a5bbcb77015d 0xa7c05748cb8cea 0x1d063a080ae853f))) (q (q (w 0x2ba0bcc67502f1 0x19d44a447258e4a 0x21ee33a887a9293 0x2ba1bcc379015d) (w 0x262c0574b6b96d6 0x32e06580ae9317 0x2ba3d2c7a5015d 0x2b040574a8f951e)) (q (w 0x290652080ae9583 0x2ba521ca43015d 0x1f0c057496392c6 0x28ee51d80ae8f87) (w 0x2ba1c4c389015d 0x17e4057495192a2 0x29ae53580ae8bf3 0x2ba18ac315015d)))) (q (q (q (w 0xcac05741c7838e 0xcc619880ae8657 0x2ba5bec6751901 0x2c405745b38b66) (w 0xeae1d580ae8163 0x2ba046c08d015d 0xad4057429b8536 0x7460e880ae856b)) (q (w 0x2ba264c4c9015d 0x411c05744af895e 0x3e607c80ae9703 0x2ba179c2f3015d) (w 0x2d3405740a98152 0x108621080ae969b 0x2ba09ac6750269 0x144c05746ff8dfe))) (q (q (w 0x136626c80ae8a27 0x2ba269c4d3015d 0x19d419240298052 0x33e06780ae864b) (w 0x2ba28bc517015d 0xef4057437b86f6 0x19d639780ae877b 0x2ba397c749015d)) (q (w 0x3d1405747498eae 0x1d363a680ae8eaf 0x2ba385c70b015d 0x2bdc3af40af8f72) (w 0xca41cc8aa68f73 0x184a57bc96d12e2 0x13f46de46138fa2 0xe8455f837e8fa3))))) (q (q (q (q (w 0x3a5c1c1430ae2 0x14e25c8c2e705c2 0x26bc3ed4b9789fe 0x2a5e54b86cc935f) (w 0x38d24d9c9b30b59 0x13a44a64b9b8d62 0x15bc4d9837e973f 0x1b724d9c143072e)) (q (w 0x74c16946dd83ea 0x2e8635888dc85a7 0x238a5d1c6b111e1 0x2ebe47788f12036) (w 0x2ece43181b51109 0x1de61e187791a4d 0x20425dcc1b51a19 0xe9c6824bbf859a))) (q (q (w 0x2f0e04983f69783 0x2f0a08dc11b11c5 0x70441988df06e2 0x63404d4bc58376) (w 0x6ec0e98d069793 0x7140d78d069797 0x23a42c98bd190a2 0x23a25ebc8331796)) (q (w 0x7340e48bbf977e 0x6d40d88bbe97b3 0x2efe5ec88df1a1a 0x34244744bd997ae) (w 0x2f6e5ec88510b26 0x354437b80d91125 0x39ec36b827097c7 0x17404e843f0d7a)))) (q (q (q (w 0xd406b8be31c7a 0x61c37b42719832 0x30641388b4301fe 0x27402e8e3c830f) (w 0x12245fe42718356 0xf0c5e183671a4e 0xd40c3858f11be 0x30642c98bdb1022)) (q (w 0x6b45eb8bd910a2 0x12240938bfc830f 0x2f0c1b387791a4e 0x6b42c788df0786) (w 0x1b1236bc2cd030e 0xbfc3bcced104b2 0x113c1e983d91e46 0x3b4409742ff81be))) (q (q (w 0x54c71e83d91a32 0xf4c06f844f05fe 0x33e412a812885ff 0xe3c1e283c71c7a) (w 0xbfe04d82ff033e 0x6ac06b818314c5 0xbfe17f805d1c7a 0x35c0c18e3d14c5)) (q (w 0xbfc04e827100ba 0x3c8c79a8cf885ff 0xbfc015803301ae 0xbfe0c381ad0dae) (w 0xbfe17f8bbf10a1 0x1b5e17f8bd11065 0x237c0e9878d11d1 0x1b5c17f883307a6)))))) (q (q (q (q (q (w 0x6ec31a88e894c7 0x20cc36b8a6310e2 0x23a217fc1ad05fe 0x6b443881bf0b72) (w 0x61e17f8811030e 0xf645af463587a6 0x237c0ea88e90e42 0x1b240d681870c6a)) (q (w 0x23a20c3c2ff1022 0x1d7c40842ff9772 0x6d40d8883311d2 0x21441e98871035e) (w 0xbfe17f88508c6b 0x20446e785210455 0x16f40d788330362 0x21440d682ff0c6a))) (q (q (w 0x1d9217fc3d310e2 0x255446e86af141e 0xf6401388c107ae 0x146c29088f1182e) (w 0xd642de8dc109be 0x239c3af8567074e 0x71441987b911ea 0x6b40c381b310e2)) (q (w 0x73447481c91022 0x6ce42882ff11be 0x20cc3dc8e371b81 0x20440d68187038a) (w 0x237c0e688e90392 0x6ce0d9885105fe 0x237a0e2c50d0b6d 0x4a471e858f0126)))) (q (q (q (w 0x163c46f41c9835a 0x3740c1848904e2 0x28c02e81c50392 0x7160d981ad013a) (w 0x224c46f8b430b1d 0x6340c180d907ee 0x4c40d9805d035a 0x373a04bc097035a)) (q (w 0x6cc0d680971ea2 0x7260d68130812f 0x9c615483d70795 0x6b40cd848b0a49) (w 0x38f409742ff8366 0x163c13882ff02a6 0x72406e848911be 0x71404b809b0c72))) (q (q (w 0x25e0d98187035a 0x26c04e844f1da1 0x60c5a18892838b 0x6b471e812b01b2) (w 0x163a0c1c1b300ba 0x349c46f81830c72 0x60e04b81b300ce 0x6cc0e4c1ad1e1d)) (q (w 0xbfe15483ca84e3 0x26c1eb8e2d2046 0x9c42c78e3d02a6 0x6cc0c381ad07ba) (w 0x137e04b81210306 0xd9c286c4890135 0x137c46f4635835a 0x137e0c180970c6a))))) (q (q (q (q (w 0x390c55383531431 0x6ac46e81550732 0x23c42c783d71aa2 0x270c2278dcf19f2) (w 0x27416382550956 0xd640c388f50136 0x37c1a08183012e 0x6cc0d684df0256)) (q (w 0x25c28688de812f 0x6b40c184df0682 0x60e31c81b2812f 0x102c154848b0141) (w 0x1a3c1a3869b19f2 0x31bc6d686af199e 0x3ec013838f00ba 0x6ac08f81011c7a))) (q (q (w 0x1e5446f858f01ae 0xd40d981ad1a2e 0x60c04b80330056 0x47c80f8e3c81f7) (w 0x6cc0d680d70356 0x25e07d80970056 0x23a404b8bc510e1 0x25e0d680fb0306)) (q (w 0x41f447440d7998a 0x35c46f87d503aa 0x46a06bc0971022 0x23a46788edb098e) (w 0x6cc46f87d503aa 0x3ee06b80971022 0x204407d83d116bd 0x343208dc8e3012e)))) (q (q (q (w 0x20440c1c8e9037e 0x25c0d9811b1aea 0x60a06bc0fb01ae 0x204407d80d70c12) (w 0x73c6824097812e 0x20cc40881b710e2 0x23a206bc271012e 0x25c41980d71796)) (q (w 0x7bc6bb8788812f 0x3ee67f88c081af 0x204408dc07d1a01 0x6720c1c8e303da) (w 0x20442dc858d0236 0x8ca08dc1db03da 0x23c436086bd05ba 0x1eac5b08ee10a3a))) (q (q (w 0x33f42da84ab012e 0x4d4408878911be 0x21c4357802703da 0x3b8209acf790236) (w 0x6762e287e10d36 0x18ac64c839917d9 0x25c34a869911ea 0x23d425584928367)) (q (w 0x23bc2698cf30f12 0x25c5618cf1033a 0x7b4408813511ba 0x2f9c4d1419d91e2) (w 0x33c42bf841511ce 0x1d9434b899b1dc2 0x25c16e8c991e26 0x204409a811b10e2)))))))) (q (q (q (q (q (q (w 0x16d20e7c8f103da 0x73c47a85931036 0x23740ce80d711be 0x73e1e18ada833b) (w 0x46c438819d1c69 0x15fc03b419d83da 0x130430080aa83ab 0x35c266833b19e6)) (q (w 0x7b4085819d0306 0x2412085c11b10e2 0x262c5158315076e 0x10c35a86b10c92) (w 0x2dea08dc6b7004e 0x19244c58a2b0552 0x240208dc6b10236 0x60e47b8853039a))) (q (q (w 0x3a0cec6b704f1 0x4a119c36706da 0x61a138c8ab037e 0x41469b41878d62) (w 0xc56358809685bb 0x245a1a9c1d315dd 0x17e02f83531c8e 0xc6a1a9cfa910fd)) (q (w 0x31c564431b8df2 0x27a1c7c94b0c6e 0x12cc47888111c16 0x1f8c2d6409f8962) (w 0x237a04fc097013e 0x37340f18bc114e6 0x1b142de83590246 0x42c2be885111ea)))) (q (q (q (w 0x238c028809f11d2 0x24fc449840d087a 0x111c54289fb1166 0x1fa4587840b0ace) (w 0x25c53d87ed0ac2 0x284c34a898109fa 0x171c1c78637063e 0x18dc1a78a12813f)) (q (w 0x39cc04f41e3871e 0x2c3c4fd8b1b1126 0x18dc18f84fd1592 0x27ec4cf409f871e) (w 0x27a1a7c38f02d6 0x27e0f1834f1082 0x27ec44980c51591 0x13f4588856100aa))) (q (q (w 0x12ac62c887083c7 0x4cc4498d2502ce 0x171c4748ab71726 0x25c49f87ab15a2) (w 0x78c2b3809f09fa 0xd3e56480e513f6 0x15f44f186eb11d1 0x1fec3d88ce511ea)) (q (w 0x2cc4314871b1336 0x237443888510c4a 0x39cc0b38a3b14a2 0x25c2ad80c51126) (w 0x3944fd81e30ace 0x180c70e88e31592 0x13f41a7809f0b8a 0x20437883e08927))))) (q (q (q (q (w 0x12742d584ad010a 0x1c7c4cd87910f62 0x377c2a187d88967 0x1ec43fc85ad0b56) (w 0x265409f88f089bf 0x162447a84df145e 0xf5446e8b3110a2 0x23ac25980871182)) (q (w 0x159c04b88e11122 0x182c072840d03c6 0x10ac21788e30c06 0x111c1a788b30b8a) (w 0x3f441980a70c2e 0x27c107810510e2 0x119c69c868f0d2a 0x27ec56484930fd2))) (q (q (w 0x2f34598413f89fa 0x21c46083d511ba 0x42c2be885111ea 0x21c434a813f11d2) (w 0x83c69c81050d1e 0x25c24987e908ce 0x78c2b3809f09fa 0x238c56480e513f6)) (q (w 0x2c4478413f869e 0x27cc5988ddf10e2 0x1b3c40188010e46 0x2b240728567012e) (w 0x2b44474834f11c6 0x23d463788510742 0x27c2e3841b144e 0xad2058c1e31166)))) (q (q (q (w 0x13f446e80b10d2a 0x27c2e385df1592 0x238c15c813f1166 0xbb4342409f869e) (w 0x5640ae88928163 0x78e3d1889a827f 0x9d2017c02f0251 0xae63f98b890686)) (q (w 0x2aa174c2e905c6 0x2b5c433434f8532 0x27d456989228927 0x137e3fc8c868967) (w 0x159c6ef450d8ede 0x163681588aa8ab7 0x12822c7cd110b59 0x2db2250c553138a))) (q (q (w 0x11340e84553829a 0x154c4d145939292 0x113427c840a8aa7 0x2a6c54480490b96) (w 0x1540cb45ed8bda 0x154c480463580a2 0x79458f463992b2 0x1bae35784f88daf)) (q (w 0x12ce25989f511ed 0x8c01085ed1e25 0x3c4a37cc0c90222 0x12a423787218806) (w 0x8400385050812 0x44401186f90a16 0x3bdc2d646f98192 0xf3c4e64795903e)))))) (q (q (q (q (q (w 0x12ac223858e8f47 0x163e0118a890952 0x1be427a85330451 0x12a42328e988fab) (w 0x14cc06481031492 0x15b42c747d98df2 0x28e48648e230fc7 0x1f5475984e919ba)) (q (w 0x102c21f80210806 0x29b427a85330092 0x3243ec81090df2 0x18e43398c588fab) (w 0x7fc0378a571be6 0x3941ea817707a2 0x4240038eb309d2 0x32443d8a9d088e))) (q (q (w 0x21f4706858e80df 0x1f8c551417790fe 0x140bb8f011502 0x12ac52e8a9d00de) (w 0x4247598a6d0952 0x1024064887b09d2 0x1f54415851b0a3e 0x4a037c6f90a66)) (q (w 0xf5400280791532 0x16b43d389008027 0x225c2b6868682ef 0x4c54c88ab1422) (w 0x4c54c88a68027 0x4c54c87628027 0x7fe13887628027 0x2a7435942719532)))) (q (q (q (w 0x1bc08182710026 0x146c064887b01ca 0x1be429987d51056 0x87410f8afc8027) (w 0x324081806f8436 0x23d2138c6f90faa 0x18e63f1858f8d62 0x18e4343c6b111d1)) (q (w 0x1ace35888e68c73 0x4243ea84e90c72 0x1b6a31cc0c904e2 0x18e44db8d5b0c2e) (w 0x42453684d10952 0x146c064887b04e2 0x1be429987d51056 0x20d2009ccdf0026))) (q (q (w 0x20f2138c8730376 0x4a30bc87d0376 0x14cc54c87d5062a 0x1be42998a9b0df2) (w 0x18e64dd86f88027 0x337c3b1cd5b1ef1 0x13f42e5863908c6 0x34fa31cc0130df2)) (q (w 0x1ad444147a78a66 0x231434186bc8fab 0x129c27a80c3087e 0x37cc37c8d230a66) (w 0x25942a9890c8187 0x239c2a988dc8fb3 0xf444e687e38d62 0x358425483d5088e))))) (q (q (q (w 0x129c7bc84d10b96 0x206e6b0823c9003 0x1d4241ac02107aa 0x206c41a87e307a2) (w 0x12a422380550dae 0x424253880114ba 0x13a40728d330042 0x4c2e580c90186)) (q (w 0x14cc415851b0a3e 0x1d423f1c6390df2 0x1d8a400c1ad0c6a 0x4c37c85cb0fc6) (w 0x8e412786c28ec7 0x358434185930bc2 0x1f8e00384a707aa 0x206e37c85330ec6))) (q (q (w 0x206c371c6e30539 0x424061815b0dae 0x8e240dc0c9000e 0x1104098824f07aa) (w 0x129c00381d10b26 0x8a437183cf03fa 0x1d8c27a80c31036 0x1c08486f90a66)) (w 0x1fd8192 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,18943649122957368540276134029824450600),(2,1425454),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,8670978636972389810327),(12,968361891486449817),(13,58034269075629479643529248),(14,123709487775768),(18,1085481322133446801),(19,1753174),(20,8302030246898474532978),(22,7674750846158937096327),(23,55616823422429918951276679),(31,14362820694),(32,145656971797817566969107077688709546737681),(33,16173719607),(34,86745039536134485736423450),(35,15435522103),(36,13893214406),(37,8855446083207043825808),(43,37781108803955435071840278),(45,9887873682463994781706),(47,1008911880117485601),(48,936862535705043083),(53,76472122120488911333630093),(55,80273610948723),(56,62871669612204502599942280),(57,309517350985362219609727647761),(58,7890565457472423925014783756255249),(59,995415378846400626),(63,14942159963120948469778),(68,193138595101796551330933850118),(69,623994323613861535828511416337),(70,4685796232327918636607165634232434),(71,111225787599529900205940815),(72,1085491220019667089),(73,12953460790),(75,442401),(79,120410952581174),(84,8375808215993789177970),(85,127556235100312),(87,129208119894130),(88,1085494517548048529),(90,1271288134118283426971757827006145081196797986),(93,127242468005662085500534803),(95,8117414157133615882380),(96,4888575735318684794046332956573725),(97,950373331433087006),(101,139098623991922),(103,1139534413736394866),(104,64987511238522682488291475),(105,62266173684730159453765679),(107,123708951240861),(118,117657944973335),(119,117658348617751),(120,1139539912771109071),(122,1013430876330533009),(124,1085494518219145330),(125,3624255518),(133,15100780598),(135,9335020892325443477618),(139,4612122915974116999197),(140,1139543212379873485),(141,139104395567159),(154,123705595158582),(155,15705227370),(157,1085495067438080145),(159,986374640459890742),(164,117570471193471488694116358),(165,122407096840658888262115334),(167,309519165923793816569373777949),(176,123709018071185),(177,716158662482206859),(178,8523413693231168536710),(180,1080969475833340078),(183,864778000343892001),(184,4462669911486872350414054800654482),(185,123709286916303),(187,58490575534829019647631834137311305750),(188,9335038907277064642675),(191,58034269075629479643316253),(192,623994625882493686855409189064),(193,8265006138415385100321),(195,16979484705),(196,127556302315634),(197,792357796324364807038459904032),(201,1044962121572753543),(206,14361747489),(217,606625077805141433188625072176),(220,711652313672458273),(226,4300346260868479114723735360340104),(227,9335070435773527834738),(228,123705595404321),(229,1008911880117420065),(231,1139531664957087858),(232,1040449725315743858),(234,8302030246898272804978),(235,9298028296396704841807),(239,864778000343957537),(241,58034195383254618657792033),(246,15100780689),(248,869298093518168209),(254,4543804508613734521263346494374027),(255,67705675727151245697269793),(256,10847144912192706764806),(257,262473513392659557448776220682),(258,2028404386284037923462673126735878),(259,194621209362531),(260,91819019944070),(261,94018043199622),(262,98416089710726),(263,124804368777350),(267,309519165923766794971609792538),(268,14905419600110310195234),(269,92918531571846),(270,95117554827398),(271,99515601338502),(275,1062974317032202355),(277,16376144025),(278,1032479775902164654429017956383),(279,1531950),(280,118211795427475),(281,869296444452053131),(283,1040455772226838663),(284,95668787273862),(285,126455112851590),(286,126455515504774),(287,139102919499964),(288,1040451924674601105),(290,197919140020263),(291,64475265903537215234865257122017591328),(293,31738066224965565326655522),(296,1139531116678127770),(302,1013431425616298014),(312,6862900447730471485473),(313,1058470171944542347),(314,1085494515870302376),(316,14362001441),(319,37782510941182860168790047),(321,123708548309137),(324,6862999541770848927915),(325,12987016787981905428497),(326,1058470171138973835),(328,7933045794488676597790),(329,16108011632),(331,13578424996245335941165),(332,139104396042409),(333,72846267147483441855578226),(334,15436218384),(335,1085494518890209394),(336,139104395845824),(339,279807093454649707523289243680),(343,5111711971772808855189187672096916),(345,9002520058712981635104),(346,9003056058545015545970),(348,132506654703784),(349,11142342363015744405542),(351,8892393617848190492787),(356,247614909629780805311978291224),(357,15705358442),(358,139103321661585),(361,8264825945497660825633),(364,309512515282083773737479692314),(366,8265109706363072757856),(370,7600927850414539522192),(372,132506654744751),(373,968389380619354264),(377,1035946126091075698),(383,9298023808194401697969),(385,72845344589573134576918664),(386,123709018071191),(387,2535548817783202240660741470543901),(392,12987016787981637378080),(394,942113),(395,11289920815357093109778),(396,1139542662825083061),(397,76472638710391065552306209),(398,99517816004722),(399,102816350888050),(400,102266662445202),(401,309514329630138465305336471574),(402,594279229088765124254954029171),(404,9298240005718076661856),(405,544759813907214513786699530354),(407,4612122915974116933661),(408,40543766306322926686809543506871648285),(409,8855450586807208124623),(410,63140865383266934065693321275441217602),(413,132506251927705),(414,139102986346675),(416,815239503753166984),(418,4462655047742924050855373231497355),(420,34458075608697675058839570),(421,130868618297737561342558240),(423,9335137996366081949848),(425,8264852999535111446558),(434,869298643206906003),(444,1040448626005434482),(445,8523391177982414659698),(448,20771479611373918284407259527203119136),(449,118211795902519),(450,71032952232056091825291378),(451,1013416029835616310),(452,8892389109850986635378),(454,123709756604576),(455,1017933926738903154),(457,15200626076826045120544),(461,11585073224685896048666),(463,8265069192108703334433),(469,8523364151436110266482),(471,9335137982619569078350),(473,1139535512979595432),(478,9335133493863415980146),(495,8707921672962785812686),(496,123314123386405014953541657),(504,8855491084563197567006),(505,344406301646218893783781659643416981807256),(506,12952657937),(512,1062978720179503218),(513,1058472919313989746),(519,16617114724944771795730637837180223498),(520,117269494288334069109948482),(521,12027736550504451858438),(524,66496823744058005826723980),(527,321263112565330333312722423503567937839244),(528,8597223188074167689330),(537,123314123386405015691821122),(545,8855446047466539458593),(548,57491443542417847953778846112267059206),(550,127007620407462),(551,132505379938449),(552,1085494517749383337),(553,454634856505781752285016908601761049657410),(564,1053962173599563979),(570,1630361895557537869),(571,132505312788664),(572,12986944727088460570656),(573,1139539913509404845),(574,34155991763780352531103776),(575,8855486620552029077654),(576,86441553675610017862246425),(580,869293696008462390),(585,76171219006820939109875827),(586,7932820615056996778008),(592,8892299034010014236811),(593,12550004767),(599,118211795697778),(601,1135012671697158205),(602,309519165923766788373600247825),(607,37781330205429361757511722),(608,16174940329),(610,7637875372410832879761),(612,16980344946),(617,139103724904562),(619,132506252435616),(620,8302030249097900466290),(622,1085494517279613073),(623,124531165899514514426519584),(627,123709756276893),(629,132506251952273),(632,571966081251154743316013768764),(634,118211795902578),(636,120410819158130),(637,117112149532786),(638,120410953375858),(640,118211661160562),(641,120410684416114),(643,1085496718316544207),(644,981901281160478835),(645,981902380672106611),(646,130881420653400880151224352),(647,126453501255711),(649,121510330515570),(650,8671010166568163827896),(651,968386083493986418),(652,139103389237362),(658,114912656818325),(661,16980516942),(663,1053963273782313099),(667,968389382095683719),(670,990912328639283339),(671,9298212941231439978587),(675,132505379643537),(681,27506087995559712257204246),(684,136129065463146919049809389030130734678022),(685,12987503185538090393632),(701,1049465171041722536),(704,1139540462795399282),(709,968390482010407057),(710,67706930159792552986853409),(711,16912449651),(712,2973983),(713,8523364150886555500683),(714,139104396042453),(718,896344759624742151614636867626),(719,34156139337730741036646417),(723,1008911880251703329),(724,896306371543924372040243961903),(728,7707909931336695836263705259753531),(729,1058472916428152946),(733,7674638254519522304135),(735,8855419053355559501905),(737,282280554095039643588122443794),(738,129208120270962),(739,15705358563),(740,15436898419),(741,15705333875),(742,26296350451642499535708185),(743,126458535796947),(744,307042076882487431396084695084),(745,37782879876059936313393181),(748,711652314142883979),(754,8560329705974331482318),(755,8892371099301103386797),(756,7600900817820719300686),(758,571994494623927941041799487623),(762,1621353597059530792),(764,623995533130323776481479319666),(769,1035946125889773774),(772,123709018349721),(777,1562808451506716714),(778,356564514194065579107261063184),(779,8043492068447883051041),(780,132506654998701),(782,139103993348210),(791,123708548259985),(792,118210990121095),(793,8634062628076712550547),(794,8117481711128026448011),(795,1017933926738837618),(796,8265127749352642822295),(802,1058458625931436205),(805,11585037196439035723823),(807,9298240007368015610001),(808,5111746643766496111482519551737903),(809,27808651491859996669722653),(810,127006881996969),(813,7464550728467797665528642026471471),(818,16980517057),(821,8892389113699075989684),(825,8043618172539943247899),(826,9335115470670290075762),(827,66497856761726133561598091),(828,4612203982417885093917),(830,940939013525403965817992208413),(832,116010960453811),(833,134705409843314),(834,132506654974128),(835,15033327712),(836,8634058098081557733406),(837,134155586912370),(838,134155586650226),(839,134154512908402),(840,139101979770994),(841,124258908258418),(843,131956832116850),(844,16980549746),(845,16443416690),(846,16443154546),(847,139104664330354),(848,71335294367430789385797746),(852,72544293924475519219761333),(853,70730278001249820706267283),(857,14630674522),(860,1765473732937826358),(861,995415378846400567),(867,126455918198952),(869,128655813328926),(872,37782916774041237999403034),(875,66496713050082214595928203),(876,9335137998015416565948),(878,8301904116411758010391),(879,7464550728467797728579036809797680),(881,126456387731487),(882,14351864145614343323654),(883,1035945575932575878),(884,14499438098204019736582),(885,120410819158103),(886,14315123789751604543522),(887,14942159955973048975366),(888,15089733908562725388294),(889,123616834470152191827386402),(890,120960977133715),(891,7416298266895443984529),(892,963886332626845847),(893,3547451),(894,37782916774058281973399612),(895,8892366595152122929266),(896,3318029),(897,9298167906338033598497),(898,14499591230488700059682),(899,1013431426891784399),(900,76171219020334485361565870),(901,40047760311273757084720126559883165810),(902,869296444452053127),(903,309519165923766780676683456544),(904,11806632341641634447392),(905,3416349),(906,113262651121711),(907,139103321989265),(908,3023135),(912,1058463573465153650),(913,3547423),(914,139104396042354),(915,139102315233394),(916,14499591248083033849922),(917,8523332624585558409270),(918,3187015),(919,8302003195060381950066),(920,1040455773166624942),(922,127008022716551),(923,1753203),(924,9298244509318241714383),(925,3219811),(926,19647258394225192691089440),(928,1032495794575179479080858001434),(929,130306356666570),(930,12885844032),(932,1085494517749317746),(933,3383607),(934,864778000343646241),(935,7932964730244871307328),(936,1008911880251736097),(937,58033826439365945212018721),(938,2398346975798534291481),(939,12147957874),(941,5111761502069282085085691826634816),(942,1135030266232520905),(943,123709823328401),(944,3350845),(945,8265091718353312211059),(948,16980345013),(951,3547457),(952,63173163291923003515019408),(953,111234162421339913628229664),(954,1040455773166362759),(955,94905288935630121780789279),(956,8855301943827497320617),(957,14942313105852063088706),(958,15052993570294320398402),(959,1035908187906162790),(960,309519165923789306921090277405),(961,842271545871089778),(962,309519165923789306921090285597),(963,1062978720179241074),(964,123709823656093),(965,8338910223695174844530),(966,139103321694353),(968,3481935),(970,871585958248666644077842006032),(972,139103321710737),(973,309519165923789306371334471709),(974,1080944184179867760),(975,2892119),(976,111225787599529898595065903),(977,1008909131472568353),(978,1139509673315336306),(979,70730204196261876338974858),(981,127008023134415),(983,1053922586415644778),(987,3023201),(988,123709756219537),(990,264946977058590268120166260767),(991,1135020364116910111),(992,927827288299659292),(993,16979927154),(994,896308694488260742),(997,1040446426377871494),(998,1017931727380103282),(999,3416427),(1000,70730241089747271422132338),(1001,68312352552529565769334898),(1002,126454440845342),(1003,15436562490),(1004,5111707018196975146580953457221654),(1005,11585118278274758623261),(1008,134156191023218),(1009,571993285698108326414033969266),(1012,986406529451376754),(1013,138554036093043),(1014,1017933926604423282),(1015,98968060395688),(1016,114363102503051),(1017,16175128760),(1018,8265006138415116664865),(1019,139104060407922),(1021,3416445),(1022,9003029041347177382002),(1023,7932820613957418115208),(1024,554663636010172039685301428257),(1026,37783211921946417352228890),(1027,1139540463198052466),(1030,1013430327111688306),(1031,27808651491857247890653210),(1043,1099010814659674318),(1045,981902930495455347),(1047,684627416971264024),(1048,132506655039602),(1053,1058473471284658290),(1056,124259646742642),(1057,124259109585010),(1058,124259244089458),(1059,1085497266461343889),(1062,8264852999535111446559),(1063,1058472920455127154),(1069,1085496718316126322),(1070,623994324019996184319509495980),(1078,596756919013758955509357445152),(1079,1040451375120064627),(1085,1103501769634365555),(1092,86446239720617418101612566),(1094,129207314809039),(1095,130306826453197),(1097,80273610948662),(1099,837749804301860922),(1100,1139543211977187442),(1101,864771402066083904),(1103,927821796849270862),(1104,326705303069922623958370387649535482232862),(1105,8043708259925788049435),(1107,981864992377716826),(1109,1008886590141939808),(1111,34156139261156903793066016),(1112,8855364983771751915550),(1113,120410953269362),(1114,8043645193034236903457),(1115,8855365002462174257199),(1116,16174620825),(1117,11584848044704326213661),(1119,1135006073687965820),(1121,96718234826095207838384153),(1124,12765664863547799822362),(1125,981900729592725619),(1126,777500097263769101223275757627),(1127,138552492499059),(1128,127008022667399),(1129,720663362091008147),(1130,29319845736439718850330655),(1131,1058462474557808840),(1132,16980091061),(1133,990912325082046578),(1138,9298167939323516395550),(1145,981902930294153331),(1150,14020088509750865256508),(1157,554663635604321152065554440225),(1161,8265006121920630620221),(1164,986399381619105906),(1168,7674534665130150518817),(1177,123708481208477),(1179,67706930240863943483523105),(1186,132506251952285),(1190,104576031409769848825667615),(1191,9298086840439994327101),(1192,1017931725836279922),(1195,9298212975317508284491),(1201,9335070435771178877042),(1207,12987070831177367224352),(1211,123709756670152),(1212,554663635604325655665584472097),(1214,76473450479738995181469876),(1215,1008911879848984609),(1219,13392845157603515949088),(1221,139102986281074),(1223,76171182131349938308202610),(1224,124257364779122),(1225,864786795631353905),(1226,12322934001327489499206),(1227,13893189713),(1228,13893189833),(1229,3383583),(1230,309512515282083774287235506198),(1231,68312389324379838768627766),(1232,12802603372845937917984),(1233,10551947470165694996502),(1234,129206509478033),(1235,8264979067335235330075),(1236,138554036166771),(1237,3383599),(1238,12986944725439260139551),(1239,37782326473739374294351901),(1240,3383611),(1241,240187873635531824351873859613),(1242,134156191064178),(1244,1058466873409683663),(1246,118211393175687),(1247,64986551913254707258335368),(1248,13614206068893428342816),(1249,116562259992721),(1251,11806425149669892284448),(1252,954876934013632657),(1253,118210788794503),(1254,1008911880251637793),(1255,1017937225139748978),(1256,123708951281809),(1257,1080987619922919581),(1258,132506654843053),(1259,139103388975218),(1260,118211527385238),(1261,102266997989522),(1262,139104596893867),(1263,2629947),(1264,309514328670813196232205615135),(1265,1139543212648366288),(1266,71032952232058840738758770),(1267,3121505),(1268,132506252337312),(1269,12952387614),(1270,9298140911124588765262),(1271,8670987639222433071242),(1272,6973580914923319853086),(1273,3514721),(1275,1445708812874547232),(1276,29319845686888028321480733),(1277,120410952753266),(1278,3121473),(1279,981886976972283931),(1280,123708548587665),(1281,3383643),(1282,2892123),(1283,2842939),(1284,3416379),(1285,2580767),(1286,707150362641645626),(1288,1134987379708313724),(1290,1058470170803470504),(1291,139103322218696),(1293,11677196305),(1294,71335294236808805858263178),(1295,8855365002463449587776),(1296,14362869824),(1297,14362591262),(1298,16913186940),(1299,139103053766856),(1300,16980050034),(1301,139104060145778),(1302,1017931727581429874),(1303,3383631),(1304,29319698112917294823981078),(1305,3416411),(1306,127008023118031),(1307,1139534962686836850),(1308,16980443250),(1309,8670956121169920614514),(1310,8855274878243026100282),(1311,8670893046035924484235),(1312,1058472919582539890),(1313,129207784349810),(1314,1017928976990093426),(1315,13893156939),(1317,8670987641972487217325),(1318,132505849684173),(1319,132505111175335),(1321,3481969),(1322,2170465435547780508135207559380998),(1323,1135030266030686301),(1324,129206173802669),(1325,1135039063399211180),(1327,3383659),(1328,127007553347719),(1330,11806208971939372072977),(1331,6494024117452704669832),(1332,34156139382775536758947882),(1333,1058470170803372146),(1334,118211460325511),(1335,986406530189934742),(1336,7084382987553988771984),(1337,37783211921949166198521888),(1338,1139540462795292786),(1339,7674750867052342616200),(1340,132506654777458),(1342,8265123235304366096417),(1343,8559852250736550699040),(1345,53199119357155449502834823),(1346,986406529921523826),(1347,3121521),(1348,114363102060679),(1349,128102769434758),(1350,8265127720761850642528),(1351,139100301918322),(1352,19647258443765338347929626),(1353,132505379938511),(1354,1058466323385409671),(1355,1418702609883955260),(1357,129207314800838),(1359,1139531116342493384),(1360,968389381894381715),(1362,990912327095312498),(1363,34156139261156903793131568),(1364,32644945066126123295170586),(1365,139104060407989),(1366,11585073225236054728730),(1367,13577312604387119996975),(1368,7121204408759574691976),(1369,8670938105125499658439),(1370,132506252443855),(1372,139102516641949),(1373,1080943079768596527),(1374,14020088508102268911676),(1375,7708172341677700124820318760296474),(1376,8154429267762761384050),(1377,127008694198473),(1378,118211393167510),(1379,8302003220902328230038),(1380,120410952876146),(1381,13577366650333239574576),(1382,127008023109834),(1383,968390482010407111),(1384,123709890977992),(1386,1139534963089514610),(1387,138554639982707),(1388,116562259968199),(1389,139102986403954),(1390,121510196510920),(1391,139103993389170),(1392,1135039612752388211),(1393,623994626214580122774450634929),(1394,114363102093451),(1395,1058472919582457970),(1396,1058472917770510450),(1397,134156526600392),(1398,1013427028307992727),(1400,58337054090517623562469515),(1401,7932964729695451136033),(1402,132506252378321),(1403,41875550224953368170963243486224515120),(1404,15101173920),(1405,139104060407869),(1406,98967590600819),(1407,1099007517198532722),(1408,1139528917520367730),(1409,8302003222002040750194),(1410,76473450479738995382894798),(1411,8634067138824910782578),(1412,79168461463583),(1413,95667175735327),(1414,995408229403074696),(1415,120410617782426),(1416,990912328974811250),(1417,27808651491856696322809878),(1418,1139539909952118898),(1419,1292566082363932698),(1420,8634067138824709456076),(1421,8523382168583935721586),(1422,1099005317906882770),(1424,73752592532275843088703636),(1425,1085497268139204777),(1426,13356005721448725102666),(1427,1080977166776803382),(1428,132506654998704),(1429,118208171499634),(1430,9298244509318241820880),(1431,13577312604388730871887),(1432,10551803340134145040406),(1433,711654513233231905),(1434,12765709902292852490266),(1435,13960339531),(1436,8043744285425212391538),(1437,13024333670019635044434),(1438,1139539913509396685),(1439,127008023109779),(1440,55616491349509745386070151),(1442,9298244509318241714379),(1443,1008923428546789520),(1444,126457662005279),(1445,132506252337354),(1446,581898015011997952938223919218),(1447,1878069771875614780),(1448,118211594543305),(1449,12765556771658043711519),(1450,13356465095208189386826),(1451,126457662914607),(1452,71032730763038616022532234),(1453,15436726350),(1454,12953493618),(1457,14430126215),(1458,792352958149339777467081490464),(1459,1058473471284396146),(1460,1062978718636040331),(1461,124259109847154),(1463,1035946125889749192),(1464,111225344855148633803726895),(1465,1562802403186180128),(1466,9298244509318174712016),(1467,76171219020334484220420210),(1468,130307229122760),(1470,1135039612752470131),(1471,15503999145),(1472,118211795402866),(1473,940939013525403961419945697309),(1474,8560329705974331457736),(1475,1040455772629491847),(1476,16376537319),(1477,129206576603275),(1478,13892198475),(1479,9335151511563212128460),(1480,810745251450986635),(1481,1058466322848080019),(1482,74055598750427297581826187),(1483,120410952876179),(1484,122407096840666035289055259),(1485,113259362279455),(1486,76473561142189587007250604),(1487,104579868404599722252656671),(1488,12483190842),(1489,16107069552),(1490,132506923425997),(1491,3514715),(1492,986403780672577675),(1493,9003002017000365203609),(1494,8707921672962785788108),(1495,827016490425814922734827257910),(1496,129758144512075),(1497,8633787881006215995425),(1498,123709286867144),(1499,4612172457219889520669),(1501,104576695564619044209549341),(1502,15680295474736128606282),(1505,869298094524858422),(1507,72846525446938669354721487),(1508,57128238951367436309504136),(1511,309519165923766794971811274812),(1513,1445706064028385306),(1514,16980050101),(1518,4612208486017445355549),(1519,1292568831210225696),(1520,9298240006267967611082),(1522,76171182131347190535807180),(1526,1445724207648178236),(1527,13577366650333239771216),(1528,9335133493865228107976),(1529,1022604971449958754996294475818),(1530,1139540462795325640),(1531,15503532185),(1533,958521),(1539,1139543212648267957),(1540,544757697290793403921059741836),(1541,14429085767),(1545,29319808829428677921341469),(1547,118211594150041),(1548,139103053611165),(1551,8597011493599558443158),(1557,1558361475721682970),(1558,127008761372873),(1559,127008023060630),(1562,132506990485680),(1563,118210788843673),(1566,1058466873409265803),(1567,1058466873409249419),(1568,596756919013758955509357436960),(1570,127008761307337),(1571,869298643206905995),(1577,127008761258150),(1579,127008022642823),(1580,29319845686869884500394006),(1584,132505044066449),(1589,64079857652130375701569672),(1591,121510733349021),(1592,1044962122310992040),(1594,76473561092630749182853276),(1595,127558852821166),(1596,1085496717980852429),(1597,132506789249228),(1604,986399382491603098),(1605,1139539913106604205),(1606,9335110968169972957372),(1607,15570837657),(1609,11806479192865622130720),(1612,11806479192865622065184),(1618,1139539913106366621),(1620,12952657951),(1622,37783101313559912312864800),(1629,1040445877025063113),(1635,9298244509316899528908),(1639,103916332540050),(1640,864770298594459679),(1641,121510196502728),(1642,113260301303855),(1644,34156139369260888915304480),(1646,15436873824),(1647,116009685147786),(1648,309514329630138468605683433504),(1651,309519165923712737481087778833),(1652,113253321924639),(1653,123615100291544634567647238),(1654,114859759342597481028821024),(1656,123709890822301),(1660,98967590600758),(1665,5111523776171343925250159546908719),(1669,120960977551507),(1670,12952453150),(1671,8634058125027915120778),(1673,113260301574191),(1675,869298643206905910),(1677,5111761502069282085085689812615227),(1679,113259361779759),(1681,15436333086),(1685,1008893188419747873),(1686,309519165923766777377276010522),(1688,4665429634943577759864229121458310),(1689,118210788909194),(1690,8265082710607321956496),(1692,98416425255046),(1696,118211392749703),(1701,118211392823431),(1702,8043748777478558138458),(1703,1040455772025503878),(1704,720663362091008139),(1705,11806749441829015871520),(1707,76171182131344440615600298),(1710,120410416431258),(1711,1040449725651321031),(1712,8523413693780991524998),(1715,127008023109782),(1716,98967590625448),(1719,117657945956491),(1720,132506655146150),(1721,16980025497),(1724,123708950970525),(1725,123708951314577),(1727,129207784546474),(1728,1080977169931173935),(1729,113260302041135),(1730,927828394321231919),(1731,113261375897744),(1732,1139539912234213546),(1737,12987070831177165439005),(1739,14631485530),(1740,134154445988024),(1742,927847086958313519),(1744,837768498281513018),(1745,810742502202261534),(1750,995415378779332754),(1751,7416311777694326096007),(1752,1139539913509134509),(1753,8707921672962383143112),(1755,1085495068646342832),(1757,12322906976431257542726),(1759,79170139242543),(1765,1135028616763613340),(1766,968389379210018962),(1767,123709286916241),(1771,990912328102027403),(1775,12987016787981905813536),(1780,132506990731440),(1791,12765628834750780792858),(1796,1445717610041507888),(1798,9298140884736309698590),(1799,127558852821179),(1802,127008761045161),(1805,118207903088787),(1807,557128634464950065476003823750),(1808,7121294485151041167390),(1809,16913318012),(1811,869296444452093982),(1812,129203219914782),(1813,1053962173465305226),(1817,6789217058629136621704),(1818,113259361779743),(1826,309519165923789313519502458912),(1828,7121168378859754864656),(1830,8707921672960638042284),(1833,129207314800841),(1836,1058472370632253579),(1840,128103306305670),(1843,995415928602190022),(1844,124806650757288),(1845,98967590600871),(1848,1012654900665982928595003260938),(1849,1058466323049701515),(1851,37783101309053563100954672),(1852,16980287672),(1853,14027399352),(1854,9298240006267967250602),(1857,1040418382992457758),(1858,15503728809),(1861,810742502202212376),(1862,1053941280395296874),(1863,1080950779504353327),(1864,927840490828922958),(1866,1139509673315336247),(1868,126453636219014),(1869,139101912760504),(1871,1085494518957326504),(1876,1053944571010342955),(1878,1008905284121591904),(1881,1008893188151312417),(1882,1035926881885814886),(1883,15348200029416728420384),(1888,1008919572671488031),(1889,11806425149670160719904),(1891,833265447470293131),(1894,1062978719373934731),(1895,1080969473349263407),(1897,279807093454708262015361998880),(1899,594274090083935937877033230476),(1902,1067467472507240593),(1905,123315045737123898500644930),(1906,1058470171944280203),(1909,104576695564622343550132250),(1913,12765583798204147130397),(1914,106390084321065885076029457),(1915,9298140877039728304144),(1916,1085496717913841871),(1921,1085496716705767594),(1922,927827288299634705),(1925,123708950970513),(1926,927843788423381039),(1927,123705796829329),(1928,96768768655403),(1929,1884374),(1931,1067482319001608397),(1932,15101198369),(1933,14462504088657352523800),(1935,123709286514833),(1938,981886983952621703),(1942,7674750846159474008204),(1943,66498483964537087903039633),(1944,66196547657538609962229900),(1945,55617266144289887205113992),(1947,118477903405421912725274630),(1950,7674566196924947456136),(1956,8855491110951476633678),(1958,1134986279256711215),(1960,7859141725703172726920),(1962,810742502202245148),(1963,134155922120857),(1967,9298244509318241558704),(1968,9298212975316300472413),(1971,596758434082315237256351776912),(1972,9335110971468507898056),(1976,1139543212379734221),(1978,98967926169768),(1980,1884275),(1981,6862891410292029530143),(1990,10551974491763392094230),(1992,8855491099955487432747),(1993,15771877406),(1995,1135020366399406204),(1996,8855148809893817745441),(1998,309514329630138465305269288977),(2002,15436283928),(2003,981883686357368922),(2004,711654513232846881),(2006,9298086840441269624910),(2007,869293696008462448),(2009,9298240005716868702286),(2010,940910601039015841510602686524),(2011,927847080649941023),(2012,465519862336850895076083253388),(2013,869295894763380881),(2014,8043649714780571410522),(2016,127007485648977),(2017,76171182131337843545833642),(2018,8154384211972057038987),(2021,9298140900131283918875),(2024,9298212957725321977899),(2026,1058470170803527819),(2027,66498041368780108440174737),(2029,9298244509318174482601),(2031,58337459990950886725853323),(2038,8043618171438351753274),(2041,9297870667660967288857),(2043,67706967192906584519057504),(2047,14428987415),(2052,279806791223248854758038175773),(2053,981871590654828571),(2055,9298240006262598221958),(2060,114363102224523),(2062,932356187030601873),(2066,8265069192108837552161),(2068,8486367051903113371681),(2074,1302574),(2075,7084401006901038776476),(2078,856725236946700783730016108570),(2079,1085496716705276043),(2081,968389932321726615),(2086,7859263322892843270280),(2088,7453326872378002735243),(2091,1040449725315235974),(2092,13577312604388730609711),(2096,1581102),(2097,113262650966160),(2099,702645114417717281),(2101,5111761502066994175337067939487770),(2109,9298244509318174752942),(2110,123709823377561),(2116,8523413693780991402118),(2121,3772884750793626197420324711481376),(2122,1414215499172503602),(2124,9298240006266356580493),(2125,5111761487557965824537955056091168),(2126,64078972100324597892792456),(2134,981863889644412959),(2135,12765561280206010277919),(2136,68008940267284168001929247),(2140,15436611648),(2144,37782879758955350617096239),(2148,15436824666),(2157,8634085138376321482785),(2158,11677589535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e27a875701c5 0x3cf2114c7e30dc5 0x47c07182291386 0x30c29981fd023a) (w 0x42437c876309ea 0x28e2071c0c9000e 0x122c2058599087e 0x2baa08ec4f5094e)) (q (w 0x47407141fd8d32 0x1be429987630c72 0x5de59d817681c7 0x92416b839d0dd9) (w 0x2fbc5658abd00ea 0x3f2c3918a530ff6 0x13243dd87b50f66 0x23fc4b085ad18b2))) (q (q (w 0x256c4af8959103a 0x270c0bb8929114a 0x128427484a70956 0xb7c046407589ea) (w 0x2d74360800f0d06 0x245474283711fbe 0x295c4b28ef719ce 0x258425384c91386)) (q (w 0x257c4ac88ff2192 0x47403a84f50942 0x38c06480070212 0x4c31c80c30ec6) (w 0x5de07286f90a66 0x2432114ca470aa5 0x8a4480856d0992 0x47403a84e902ee)))) (q (q (q (w 0x18e4061876301c6 0x39437c85330026 0x23a42b68e2282ef 0x1f5c86480470992) (w 0x1d40bb84ab146a 0x30c3b180e3023a 0x1be429980130c72 0x3cb4205407581ca)) (q (w 0x270c4e4845900a2 0x30e02387d680a3 0x1a0c06183d11ac1 0x27343d183710d82) (w 0x1d40d6809700a2 0x14cc06480070212 0x1d637c876309ea 0x1d431c80130f4d))) (q (q (w 0x2a4c54440138df2 0x13d4064806e80eb 0x14cc00984a702e6 0x1ac4085406f8df2) (w 0x1b0426783ef03f2 0x147403781030b72 0x131c0b98cd309ea 0x1be429984a70952)) (q (w 0x410c37c406f8026 0x232c09185b881c7 0x5cc27984f50a36 0x42400986f901c6) (w 0x4e064806f000e 0x1be0098aed02e5 0x1be03783050025 0x247c47b87851245))))) (q (q (q (q (w 0x38e42a8917123a 0x4762d7879f0a61 0x23a2091c5571b59 0x7e603781778d6e) (w 0x102c4b88b551859 0x159c27a84c912d2 0x297c2a786b10d6a 0x13a438887651406)) (q (w 0x9261c184a08453 0x25644b5822912da 0xb74231846508b2 0xd7c0fc80270a66) (w 0x4c4748917107e 0x2a4a0fcc44700de 0x8a629984a70706 0x8a416bc6b7004d))) (q (q (w 0x15b429588f48453 0x40d2182cba70a9e 0x2044182876d14ca 0x118c25388e709a2) (w 0x126408385331126 0x111c00980c909d2 0x124375846e860b 0x4346b7802300ea)) (q (w 0x3241148305004e 0x12423b407583f2 0x8a6064810d0046 0x2e54449835f105d) (w 0x8a408385330d82 0x4c064807506b2 0x14cc124874e80eb 0xb5c03a88df0026)))) (q (q (q (w 0x1c8203ac07511be 0x324086850b0046 0x1d42328cdf08c2 0x92682b8e988453) (w 0x1d42328229020e 0x92203ac0130192 0x8a600981070192 0xf6411c824f1b31)) (q (w 0x42242e5868303a2 0x3bd20e8ca350b26 0x388c127cacb0f6e 0x10fc14e89931472) (w 0x129c7bc84ab1386 0x3de427a840b07b2 0x74416590c90526 0x8a4231846508b2))) (q (q (w 0x7e400981070a66 0x17b4687407580ea 0x43401180211e26 0x74603a8d6f0192) (w 0x7e620484550a09 0x744230850b0e41 0x1d408680210046 0x1d600983d30192)) (q (w 0x87410d821f1671 0x32423084650a16 0x4c03a810101fe 0xd641cb8330821b) (w 0x23a442888dd0ade 0x1adc5108d970d82 0xf4c1eb81a70c6a 0x1414237851f0a3a)))))) (q (q (q (q (q (w 0x48c013806f0a16 0x4c03a810103f2 0x224a086c10d0192 0x9c08684630d6e) (w 0x32403a810101fe 0x6a46ae40758026 0x173c78940ff8026 0x3fe03a80fe821b)) (q (w 0x88c63886630d51 0x2e2c7ea8321199e 0x100410582851086 0x48e2038ae70b8a) (w 0x18ac25284ab1959 0x23a447888f50ada 0x1adc09b8b890992 0x147421681231b2e))) (q (q (w 0x36b42858505080e 0x3242998023004e 0x12a407f807500de 0x1cc43bf407580ea) (w 0x83c35b86b504f2 0x25c00980c907b2 0x41c16b40c980ea 0x1d404b80130192)) (q (w 0x334c28f86348193 0x25fc02f84cb0b16 0x12a4253804907a6 0x6b40378d6f0a66) (w 0x1be00980c900ea 0x4c037810105ad 0x93a009c075012e 0xa74711806f8976)))) (q (q (q (w 0x337414982cb2192 0x118c0ae856480eb 0x3fe0098b508193 0x260a0e8c0130a69) (w 0x257448288211f3a 0x12ba0fcc88312d2 0x12945498f79079e 0x1eac7bc42298f56)) (q (w 0x93e00381110026 0x239c46e832311e9 0xc16438809711d2 0x299c25581f90d6a) (w 0x323c12f80592032 0xeec52c800f03ce 0x13c84c40598786 0x2b940298fc2809f))) (q (q (w 0xfac1e1804f00b2 0x144a02cc3cf14b2 0x37c112819f0642 0x14c312874314b6) (w 0x2da20fcc04f15ca 0x66c28b84910916 0x1f342e3804f03f2 0x3232027c0130f56)) (q (w 0x1640278c19021e 0x93c1e787cd0b8e 0x35c0f380e50452 0x4c06480ff0f56) (w 0x13e00381110212 0x171c1e7824f0f99 0x4c3d5804f08ca 0x418a027c0070222))))) (q (q (q (q (w 0x418a02cc1310066 0x42401980c9809e 0x142403b41f9800e 0x1741e883008453) (w 0x3f7c623819500c6 0x4240f3812503f2 0x2bc411941f9800e 0x4240f381f90262)) (q (w 0x3eec6c341f9800e 0x93e0f383f705be 0x1960328fc50335 0x93c00781f105c9) (w 0x48402781e707ee 0x1c08481f901ba 0x63455880c8849f 0x7e408f824f188e))) (q (q (w 0x636003810903ce 0x311c0c2823300b1 0x26a02cc1e7077e 0x41820fcc12507da) (w 0x3240fc83f70e2a 0x63402c804d03ce 0x1660038109009e 0x98427a80370815)) (q (w 0x3261c2823d0c06 0xde01b803309c5 0x8f42058c3f10dd 0x4c413080df0322) (w 0x19c431e80c9006e 0xcec0038b231ebe 0xbdc1fb83c307a2 0x4c201bc1e706da)))) (q (q (q (w 0x3262058b6f0a3e 0x97c06483031b05 0xc8401b85fb0c0a 0x88c1b682f7079e) (w 0xde1e8800503ce 0x1b140038a8b1c65 0x3f7c17d82f1001e 0x18c06940c983ce)) (q (w 0x324092823305e2 0x1641e88005006e 0x44408481e7009e 0x40c10e4037800e) (w 0x16663c866a809f 0x2cb2031c4c30e71 0x1c2457140c98916 0x359a069d07b1bd2))) (q (q (w 0x23e2088c7ab0026 0x21da092c3d50086 0x10c47c808707ae 0x4964928125000a) (w 0x63635b8111124d 0x1adc4934125824a 0xff41fd8b528323 0x14e40728c5883f3)) (q (w 0x93e34d840a847b 0x49609286b51259 0x70440b8f0f1255 0x243c43b874d037a) (w 0x44449241bd835a 0x24b41eb8877010e 0x97e35b89270d6a 0x231a130c2350805))))))) (q (q (q (q (q (q (w 0x58440b425f84be 0x21dc03e892b0956 0xfe40438995093a 0x161458d416187f6) (w 0x18a436d86750b02 0x5843c787cf0c1e 0x24941ff83fb0d32 0x2f9478b861e82c3)) (q (w 0xf4c43b42df88c2 0x24d2172c8c7010e 0x97c47c90c102c2 0x49449888c7059e) (w 0x102c1318d7e82c3 0x171449a8845097e 0x5844978adf109e 0x1ac4172890f059e))) (q (q (w 0x231c09289310186 0x64424c825f11f2 0x97c0c680c282c3 0x24920b0c161124a) (w 0x3943c88d67132a 0x6f40fc85530f52 0xf441ec88f910ee 0xff41fd83f907aa)) (q (w 0x1ac40b081251262 0x1adc49386b5125a 0x177c51c8934831b 0x1e3c3e788b3164a) (w 0x24bc0888925132a 0xfe41ea838f0b8a 0x49449883ff07f6 0x24a435a892d02c2)))) (q (q (q (w 0x1ac435b8927031a 0x17141ea838e831b 0x29ac243840a8323 0x2ba442783df13a6) (w 0x15c449788570b8a 0x28cc3e7854f164a 0x16d4255849d0f1e 0xfec1fc892900ee)) (q (w 0x49449883fd07fe 0x24d4088892502c2 0x1ac435b892709a6 0x63449586b5125a) (w 0xf5420d8516824b 0x24ac092880d1166 0x1adc4968927031a 0x4960b086b50d62))) (q (q (w 0x8f20b0c4f916d5 0x22320c6c5670956 0x1dc2da41bd8712 0x49609288e083f3) (w 0x17f4535869b1769 0x20ec12985c50fc2 0x13ec5b5423d8806 0x97e36985b484a7)) (q (w 0x342828e0f1489 0x105c21d841b08d6 0x17146bf8ae70816 0x1a6c4da42e5847a) (w 0x1a7c63a42e585ca 0x1394205878d03ee 0x16d42dc833d0872 0x1b4c03b87fc85e3))))) (q (q (q (q (w 0x48a178c2f11082 0x285c34f8aff09f6 0xbc421284170816 0xb9430d85c50716) (w 0x48e11e86410c76 0x1a344218ad904bd 0x8f42e286410246 0x97e0b983de8247)) (q (w 0x97c178c6a10b69 0xbde2e28123100e 0xbdc180c41711ad 0x8f409188070802) (w 0x97c18082f08247 0x97e200823d0b8a 0x21045d6849f0b69 0x1714200825f0812))) (q (q (w 0x17144e7425f847a 0x1c2c1c58a2c85e3 0x21044c78ab505e2 0x171420384091086) (w 0xb9412f861b0246 0xbc45bc825e85e3 0x93415e8c7085ef 0x314c21d898f1b6e)) (q (w 0x48c11e85c5080a 0xbc4172825f0c36 0x39c738412385ee 0x373c2da423d824a) (w 0xaf603b84c884bf 0x25a172c6751441 0x2f7c0d242f18d6a 0xc0622d840a85ef)))) (q (q (q (w 0x5b2181c4f30815 0x1c20b6c5631a16 0x2c5c0d2407183f6 0x20540db887483f7) (w 0x20a20dcc1b9106e 0x6ec0db897103da 0x102a0dbc88b1fe6 0x2902198cb81185e)) (q (w 0x1714198845f1486 0x8e41108288867b 0x1a4c5b3831d0586 0x82c28089510842) (w 0xcc46bf8c57067a 0x76446942898b8a 0x254c35b88f08587 0x4945cc81a48663))) (q (q (w 0xe0e5828c06867b 0x1faa1c2c6950d19 0xe2e5948389968e 0x25f21cec5410b5d) (w 0x49420743838706 0x166c245806087d7 0x270c5c543ed80ee 0xfe6213840287df)) (q (w 0xfee00283d71d1d 0xfe662b802107f1 0x4b21fec3d7110d 0x3640f487ff04b6) (w 0x64e2ff819287ff 0x6c44b687b91049 0x21944438f99036a 0x1adc56489528363)))))) (q (q (q (q (q (w 0x23c435888f1018a 0x171459f846c8807 0x103e1c787e9161e 0x1adc4a98b3f0fa1) (w 0x140c34985c511e2 0x340048ba30f06 0x254a210c2930806 0x140c47886b7081e)) (q (w 0x3414984211746 0x7041fe44038806 0x21940d8805687fb 0x3f429c41b1910e) (w 0x3e3450588ba881f 0x109e0d681aa8843 0x2caa0eec1dd0355 0x414144443b8d62))) (q (q (w 0x15b44fb8c92887f 0x11ae0f48d7888b3 0x1a6c6e7817309c9 0x8ac2de8af91cf6) (w 0x8f20fac1f506e2 0x342115c1a50102 0x49452a446f8a02 0x127e09286ee88ef)) (q (w 0x1dea250c1250de1 0x4943be44bf824a 0x131e09287288987 0x1ba2265c1250dc9) (w 0x49419a44e3824a 0x114e0928452866b 0x33aa0a5c1250295 0x49405a44fb824a)))) (q (q (q (w 0x142e0928ee2816b 0xc1a1c0c1250701 0x49403f4307824a 0x816092820480ff) (w 0x17420a4c1250291 0x494020451d824a 0xf8609283e08083 0x10ca164c1250591)) (q (w 0x4940444433824a 0x104609284108113 0x250a092c1250ab1 0xcc414983fb0222) (w 0xff448f433187aa 0xf5401243fb92da 0xff60d0884c804b 0xda28fc1a10ce5))) (q (q (w 0xff41a94037801a 0xb4e2d282d286a7 0xa82114c2291b59 0x133419942a18cca) (w 0xff632c865a8667 0x357214dc4cd0535 0x1abc01f453188c6 0x2aac69886e08aa7)) (q (w 0x2a7c51384f30e86 0xf440ae83d51332 0x1c2318acd00a6 0x1d44785816e8aaf) (w 0x2b347bc4559835a 0x199c162456588c6 0x88c112823b0cae 0x168c31285130642))))) (q (q (q (q (w 0xe3c568848b0b8e 0x5742ab85651622 0x2664006800700a6 0x118c56683d5094a) (w 0xde22abc4631aba 0x9c357837989f2 0x160667388108acb 0x4dc512909311e1)) (q (w 0x164e01386b71442 0x237c46e858111e9 0x164a2c0c8f111de 0x12ac25485651386) (w 0x1c2ab86e7094a 0x5740b3855908c6 0x15722acc3d102d6 0x2a4c1bc8b7d15c2))) (q (q (w 0x1b9c25284a90ab2 0x156623180070aae 0x29d21d7c499075d 0xebc5f8848d02f2) (w 0x12944cc8559144e 0xf440b3855708c6 0x23d43c088e882f3 0x156647788dd10a2)) (q (w 0x9c0bc86af15cd 0x1c02984630dce 0x5e62318d5d0aae 0x23c4474828b1021) (w 0x5bc3048b328517 0x23722abc57f0e0e 0x27a045c8110116 0x9cc72c85c90186)))) (q (q (q (w 0xe3a139c53102d6 0x118c00386e71ef2 0x9cc2e3853102d6 0x3de41c78f1284e7) (w 0x25a2c9c5c70acb 0x29d404545cf8d6e 0x9043a18a9302e6 0x5e400286b706f2)) (q (w 0x26640b3816b02ba 0x2b3401384a50952 0x1abc139853108c6 0x118c1398acd004e) (w 0x5e627e85608117 0xbbc45f870d1e65 0xac034809b05ea 0x6fc0e088291246))) (q (q (w 0x222c0d689710e06 0x2844318840b15f2 0x6dc4248b81035a 0x9ce2808538837f) (w 0x388a0dfc58f037e 0x255c3ec437998ae 0x251c29a84e909fa 0x17ac2fe85170092)) (q (w 0x222c4248e23036e 0x41c08180230042 0x388a010c37901ca 0x1f22010c02107f2) (w 0xba41c54023897e 0x1f0c23f40498bee 0x171452241b79472 0x23dc0e0887286f3)))))))) (q (q (q (q (q (q (q (w 0x222c0e089228717 0x19c1e3819e88c7 0x22e4353827488ff 0x39a450a44a99712) (w 0xdfc50388c8897f 0x17461428ecc8a63 0x92a2f6c105172d 0xf9c188832d086e)) (q (w 0x92e3b287b107ca 0x1142196d0ad1145 0x147432f445185f2 0x17ee3c987e71b76) (w 0xd8408a89a30751 0x1dbc39183e507ce 0x1c640d241158bf6 0x12842fa81470cc2))) (q (q (w 0x4541088213047a 0x1cb43b087c70826 0x15ac20883e1098e 0x15142a1856d0ade) (w 0x45604280810962 0x8462d68a050891 0x2ee06a80bb0e39 0x35648a814d11ed)) (q (w 0xd02109c4e31e6d 0x21ca1a0c1030056 0x12bc4e143a99ef6 0x19c17786b10142) (w 0x3acc1e780971c4e 0x181c2054413835a 0x1b043628da30d36 0x1a74347444996ba)))) (q (q (q (w 0x1314224431d863a 0x3ea42098fbb0d62 0x169404b81ad1d66 0xfda209c3d30376) (w 0x27ac2098e210e2a 0x6ec71381ad1f52 0x2fcc3fc444987a6 0xe3c1bd86cd0b82)) (q (w 0x9ac35f86170d2a 0xfc42ff888709e2 0x3e4c0618043110a 0xfdc1c889f1062a) (w 0xf74713844905ea 0x9c42098879012e 0x3acc7d489eb079e 0x6ec0d683d30b4a))) (q (q (w 0x31bc54280a08377 0x9c62578c0900ee 0xefc03382ef0d62 0x3ea41e781bb044a) (w 0x6b420983d31d66 0xfda0ddc5a5012e 0x2d721b7c2f506de 0x3a1406143dd862a)) (q (w 0x25c1ee8e8b079e 0x270c05041bb8376 0xbbc257827184e2 0x8941e783bf00ce) (w 0x3acc0d683150376 0x6ee1e98fa90b4a 0xc921eec01d107d 0x9c20c0c8cf0302))))) (q (q (q (q (w 0x1ac475684af00ce 0x3fda209c36907d2 0x104c224c3f71f76 0x25c0dd81ad079e) (w 0x6ec7428cdc8827 0x2d72209c1ed0826 0xbbc0f68ead0d62 0x6ec04b841305ea)) (q (w 0x131e2e28c708827 0x138e2dc8a0104b9 0xf440028f0b0f81 0xd4c0d684e3035e) (w 0xf4c0dd83dd0826 0x2ccc06b8d82835f 0xf4400281af1d66 0x23cc0ea41af87a6))) (q (q (w 0x16f406b81bb99e2 0x13920eac5b90afe 0x16f457c8dcb0666 0x6b40ea85b9030e) (w 0x7542ab818083ab 0x6b42dc81870b7a 0x6044f490628303 0x88c70f4181835a)) (q (w 0x144c1e789db0642 0x5cc07e81030a46 0x16f42dc80291606 0xa60d681af0302) (w 0x6bc01486b10e5d 0x86a014c097035a 0x4a20c0c103006e 0xdb44df81811792)))) (q (q (q (w 0x6bc17a81f10066 0x276420541d5835a 0x48404d80a300d2 0xfdc0b880df024e) (w 0x36423f80108447 0xf0c1fb83670446 0xeec1df88be85eb 0x19c05f82228667)) (q (w 0xfdc1b388bf017f 0x6bc0ea82f50666 0x2fc7d34223835a 0xbd67de83f706ce) (w 0xd9c75683bf017d 0x88c17a856d0892 0x7540d681af0052 0x1ac41c740bf8ace))) (q (q (w 0xbd604b82239cd2 0x8721a9c1af06ce 0x5640ae83531506 0x6b41fb80bf03aa) (w 0x10e40514353835e 0x49c090840b0a76 0x66c7eb806901be 0x6b40d783f706a6)) (q (w 0xefc11141218ace 0x2fc09081278776 0x25a05fc1d5012e 0xfda090c1d5024e) (w 0x6b4090812786e2 0x49c0d74121835e 0x4c44f4223835a 0xf440028087148a)))))) (q (q (q (q (q (w 0xd4e0058e690d62 0x1fe4556838511f9 0x42bc3d68a030df6 0xf766d0814d1cd2) (w 0xd4c1ee84e90a71 0x3ef466783331d5a 0xefc7108c4706ca 0x88c1c883c30776)) (q (w 0xa404b80bf0242 0x2d0205fc3cf03aa 0x3f409641218206 0xdc096422381ba) (w 0x3740908223043e 0x294c36f412186ce 0x42bc3d482491cfa 0x1a4c64784e90bde))) (q (q (w 0x3dd445f856d058e 0x4400787ef1cd2 0x3e9c18a87a50016 0x3ebc6d18ead05ea) (w 0xa41e781211b42 0xbec0ea81ad035e 0x3ab2008c0bf05de 0x2fe7aa8da3036a)) (q (w 0x48684e904d0a71 0x7c405f82ef024d 0x4401481af035a 0x22820f8c3e903ab) (w 0x1b0408885ef0d2a 0x10c647888707e2 0xea42bb8f930186 0x25c1e083ad0e06)))) (q (q (q (w 0xa443f81d5035e 0x7c60f880111096 0x4c458080db199d 0x1f0c1e640db98d6) (w 0x446d183cf0447 0x25c35881f103aa 0xbbe5d9896a83e3 0xc54111c223017d)) (q (w 0xbd60ea80290022 0x159c52b84471621 0xbbc1948d2d1552 0xcce381896d10be) (w 0xac4199878719b9 0x1417a83c1054a 0x217c480813907a2 0x7541c880290022))) (q (q (w 0x30a17ac31503e2 0x2cba199c0970f0e 0x21642f786cd150e 0x1b040888c8f0d2a) (w 0xbbc31580c306e2 0xa9415887030666 0xa40d780970782 0x88c0da88650722)) (q (w 0x754014801105ea 0x6d61e7831503e2 0x28b429a85df16dd 0x30d4337844f09ea) (w 0x75415888470cda 0x6d41e782fb062a 0xcc1b680da836b 0xf3c0da80bf079a))))) (q (q (q (q (w 0x6bc0d681d5062a 0x1b02008c0290022 0x2fe0d7801106ce 0x4405f83150d39) (w 0x3f401b821e8023 0xd9c3b8812d14da 0x34ac0028d8301ba 0x6b40d780290022)) (q (w 0xbc00540bf87a2 0x7fa017c1030e1a 0x34ac0d780fd006e 0x3c9206dc0290022) (w 0x95c1fb41b5879e 0x2a820eac36d0252 0x3340ea87ff0f8a 0x1340da80db03fe))) (q (q (w 0x6bc0d68199033e 0x75601480111a56 0xd940f8c36d0259 0x7541df802f01b6) (w 0x2fc01480111a56 0x4b2111c1ad035e 0x36c11181ff0466 0x34ac0ea83bf005e)) (q (w 0x6bc05f80290022 0x5640ff41d5835a 0x4b2111cd2b02ba 0xefc01780db07d2) (w 0x4469581af035a 0x102a119c0bf0052 0x4ac018801f14de 0x88c081802f00da)))) (q (q (q (w 0x7541198199033e 0x4469581af035a 0x36ba018c0bf0052 0x10f429d406d8206) (w 0x1b406d812b03ab 0x34ac0d781ad18de 0xc601880290022 0x6b40ea81f10071)) (q (w 0xe606d8011035e 0x36c01c83710251 0x65201cc1af035a 0xefc01882ab036a) (w 0x34ac0d680bf005e 0x6bc01c80290022 0xe401783bf024e 0x4469581af035a))) (q (q (w 0x7fa017c0bf0052 0x307a018c00b001e 0xe664783710302 0x4bc29d801f1515) (w 0x36c01b804e81b7 0xdc464780390062 0xbc06c80bf035a 0xa40088d2b035e)) (q (w 0xa622e8c888023 0x30a008c3d30021 0x26a017c09707ae 0x2152018c0a3091e) (w 0xde83388150386 0x29da017c735005d 0x19c205800b083a 0x16f44e6403980d2))))))) (q (q (q (q (q (q (w 0xbc00881ad1242 0x16dc0168cf0809f 0x6b402785a70372 0x169a016c02f0022) (w 0xbc00881ad0b7a 0x33c40c7806c809f 0x37c01c406d8b6e 0xac1a0812f0256)) (q (w 0x13c081806d139a 0xbc00881ad005a 0xb42de8750805b 0xb60178011035a) (w 0x240201cd02912d1 0x7b40dc404f8716 0x28e2d3806d83be 0x6b44e6893302dd))) (q (q (w 0xb4220802f0022 0x169c0f681de817f 0xbc00880bf0056 0xbc008806c817f) (w 0x33c4114853680db 0x37c0b985b90afe 0x40c095802d0012 0x48405f81ad00da)) (q (w 0x240d6806d0206 0xbc401c4009817e 0x169c0818c57005b 0x2601780090022) (w 0xbe27f81590abd 0x240178dd70b19 0x2b02017c0110ea2 0x1634045815d062a)))) (q (q (q (w 0xbc00887510012 0x36437b8c6e8073 0x169c017803901fa 0xbe00889cd0ea2) (w 0x13fc0ac831b037d 0x1d442d3800d01fa 0x118c4b840398022 0x57418a817880db)) (q (w 0xe4036858d0b12 0xe600887510012 0x1b5c0cd80dd05fd 0x10e473380bf80ba) (w 0x102c01a809d0136 0x6b402e845d1e62 0x444e687510b4e 0xd43ff41038d92))) (q (q (w 0xce4157412198de 0x13fc06881210332 0x6b4081858d01b2 0x27343a885a70012) (w 0x1632068c6c90022 0xe4068815d02b2 0x240088751005e 0x15fc0d685b8805f)) (q (w 0x1ee40b74039805e 0xbc01c801103be 0x13646e78324805f 0x16f42bc84d70e0e) (w 0x125201cc1ad0b72 0x44455889b03a6 0xe40d685ed0012 0x2c6c2e340d1805e))))) (q (q (q (q (w 0xe3c51d85830b0e 0x34404b86b102f2 0x34400c805e81a3 0xbc01c81ad0022) (w 0x5540f18a8c8033 0x17b401c801902ce 0x660048011005e 0x640ba843b012d)) (q (w 0x17c08081ad0356 0x270c252402f8022 0x3b740218ed68073 0x27401a840b092e) (w 0x218c278886881a3 0x346c0e68443008e 0x123431287f70966 0x3444ec844f0816))) (q (q (w 0x2e041f68039073e 0x60c00c88b50d62 0x13402a809707b2 0x72c01781ab00a6) (w 0x6b4008805f0202 0x18943fb86508207 0x3444ec840b091a 0x6401c86b107da)) (q (w 0x15404b83d9000a 0xbc0d58053009a 0x6b402f81010396 0xbe00881830206) (w 0x25c01786b11701 0xbe008805f0202 0x12ba01cc2c31155 0x1d3a026c0970d62)))) (q (q (q (w 0x440808d4d05a6 0x25c6b380c280ab 0x270c030858a80bf 0x17e00c805f00aa) (w 0x27405082570075 0x3460a9834480c3 0x16643ae848b00c1 0x1740688077030e)) (q (w 0x240d6810100aa 0x240d6806080ab 0x1860178069080a 0xf2a081c1510831) (w 0x25c0d6819f1d2a 0x9ac3d741218022 0x15b41cc88050512 0x275c29d8a110856))) (q (q (w 0x2410780111136 0x10141c283d9000a 0x40c106820f114e 0x240b181ad00d2) (w 0x225c04b80190d62 0x58c0d680690206 0x1a32093c05f0012 0x11c424b86d50d62)) (q (w 0x4cc0cd83cb1afe 0x87c106821d024e 0x6b4081820f0416 0x25c00c80090022) (w 0x49e034816300be 0x49a094c151084d 0x15404b80610d76 0xbc00c804d00be)))))) (q (q (q (q (q (w 0x225c08187f480c3 0x305c1694103835a 0x4a4453889b0a12 0x58c00c80090022) (w 0x6ac0c286e0824f 0x1416790c11422 0x188c0908e8d07b2 0x87c10e821b0f3a)) (q (w 0x6b444d820f0416 0x58c04b80090022 0x123408181271656 0x1842458483089e) (w 0x58c004801100d2 0x64026805f00aa 0x106c0614061805e 0x226c1698c370816))) (q (q (w 0x2400882c3114e 0x1540b180970032 0xbc00c804d00be 0x58c01c405580c2) (w 0xe601780550012 0x34435d84c50b15 0x15401c810105ba 0x640d68097009a)) (q (w 0x234c4554039805e 0x25fc0808d510012 0x1d4a026c1ad0022 0x6b46a8804d11a6) (w 0x444bf81010012 0x2be2017c02f0072 0x16e201cc02f035a 0x2b72026cd790376)))) (q (q (q (w 0x1560808c1713b2 0x13402a80370039 0x16f40d685b90022 0xbc00c81ad0072) (w 0xe616790c0806f 0x640d686bb0b71 0x3c64267802f012e 0x1d32017c02f006e)) (q (w 0xbc01bc011062a 0x6b402640558392 0xbc02a816f0032 0x23942a740558022) (w 0x112c3c78a33129a 0x1064284405f9b76 0x186204848b091e 0x3461e383c5001d))) (q (q (w 0x102c270863f0951 0x37c36b4103891a 0x49e2278b7d0243 0x1b5c05f811f126d) (w 0x89c09384e10916 0x1742d381ad07be 0x16341bc89cd0ea2 0x6408180fd0a66)) (q (w 0x169c21c80090856 0x2fe01780550022 0x102403080cd0a11 0x14e41448ae109c2) (w 0x1d442d381ad017e 0x6421c80090856 0x18601780550022 0x21455382db0409))))) (q (q (q (q (w 0xca44b6834d04d2 0xdf41bf896710fe 0x10c2258399166a 0x152c55e8886817f) (w 0x163401e80bf029a 0x28cc3fd853901fa 0x1e3c02184e90df6 0x436c6dd805f0f26)) (q (w 0x12ac036839900c2 0x6453e804f0b4e 0xbc0088055204a 0x18604b8009081a) (w 0x306405fc6b10991 0x1d4421c809700c2 0x186017801100aa 0x1ac4081c4f50a69))) (q (q (w 0x273404b844f024f 0x3b1c71941298022 0x436a04ccb910132 0xb14225823b0f0e) (w 0x123409980530aaa 0xd408f84e1032e 0x6b404c809b0066 0x1d4402e90250b4e)) (q (w 0x2f3c741412b939a 0x1bb20a8c88711ca 0x2bdc265826905b6 0xd34185830f21b6) (w 0x1ddc1bf805315ce 0x1bec0cb8635010a 0x4ac04d87ad023e 0x25b404380050132)))) (q (q (q (w 0x7040a688a912ce 0x2fc036839902a2 0x6b441582290186 0x409400c8a7d0956) (w 0x17401e85a7012e 0x163409489cd0ea2 0x13a429d804f0012 0x4401780550a6a)) (q (w 0x18404b812700c2 0x49c07e853a824f 0xbc02a85a700c2 0x386c0cb40618022) (w 0x1bdc04a840b0916 0x36407e81ad0ffe 0x1544e687510b4e 0x1d1204ac02f0022))) (q (q (w 0xb9403641278022 0x100486d87bd0ada 0x102c241848d024e 0x12ac20684390856) (w 0x245c8128a7d009e 0x15403088750032 0x4a60088009005e 0xe442008bcf21b5)) (q (w 0x102c31a8171091a 0x26404d8035023e 0x1b42b68087000a 0x409453e81ad017e) (w 0x113c48f8875122e 0x2542c6805d00c2 0x25c4e687510012 0x4401780550b4e))))))))) (q (q (q (q (q (q (q (q (w 0x13a429d801900ee 0x13c02381290a6a 0x440178055012e 0x25600c81291056) (w 0x1dc27a869b1755 0x1d440308095024e 0x6400880550b4e 0x11c04b4055805e)) (q (w 0x1540178111009e 0x1a6c34740618022 0x11ac0b7409589ea 0x15403084cf0372) (w 0x2b1202ac02f0022 0x15478c406181fe 0x9601280048133 0x9ca05fc11f0139))) (q (q (w 0x16f401640ff81fa 0x3cba016c011035a 0x8c429c840b019a 0x28208fc0fd01b2) (w 0x154016412785fe 0xcfc093402d805e 0x14e409680cd032a 0x36407e8055035a)) (q (w 0x306420580690022 0x6b437b811f0462 0x1ffa066c0d901fa 0x27341ff853b0f8a) (w 0x2400881ad019a 0x3f457980fd005e 0x1da066c02f0022 0xb400c8111062a)))) (q (q (q (w 0x40e5908102823f 0x193c55482ed0009 0x40c20584970c52 0x112c1a3833f025a) (w 0xaa486d80d1001e 0x2845738033006a 0x4cc0298391013a 0x6b40cb880102e2)) (q (w 0x6453e804f00aa 0x1740168111204a 0x1d4400480cd0b1a 0x440178099139a) (w 0x2fa016c315023e 0x163402e8055035a 0xb44e68009019a 0xbc00880990ea2))) (q (q (w 0x29412a812e809f 0x34409340538066 0x1540d6804f00a6 0x24066858d00ba) (w 0x1d4401680dd139a 0x13e01780110132 0x3c20582ad083d 0x2740508033006a)) (q (w 0xb406e80df009e 0x27342c6805d023e 0x440d680990ea2 0x15401780190012) (w 0x2642d34019819a 0x66008802f0032 0x3cf2016c9a50b15 0x31bc2c68035150a))))) (q (q (q (q (w 0x57c27e8179081e 0x1d442d38009035a 0xbe00c8011139a 0xfbc02e80770335) (w 0xd600c81ad02b6 0x1e0c0ab80d908dd 0x169c00c80090b1a 0x1492004c0110ea2)) (q (w 0x27340d6809d038a 0xfbc03b890b00ba 0xed41d8800f0066 0x27342d3802f006a) (w 0x24008875107aa 0xa1c02e8a3f0032 0x643a8800902b6 0x355a01ac011139a))) (q (q (w 0x1dc1da8465207e 0x37c087890b032a 0x169c0d68287006a 0x17400c815b005e) (w 0x444e687510012 0x1748288018806b 0x444e687510012 0x3741d88194809f)) (q (w 0x239473b806c80a7 0x25e404383910772 0x37c4e1902500ee 0x95425583fb0262) (w 0x299c04e82c705f2 0xa04002800f0066 0xd486d802f04f6 0x56c4e6805d00a6)))) (q (q (q (w 0x442d387510012 0x270a02ac1ad0032 0x26c23482551ea2 0x142019c033013a) (w 0x19403b80df159e 0x3c1da819b032a 0x14c02a804f0066 0x240ad805d006a)) (q (w 0x169c00c81ad005e 0xc5400889cd0ea2 0xdc273804c8013 0x2600481ad0b7a) (w 0x22007c04d0b79 0x2842004c01907ae 0x12c4453896319c2 0x1dc10f821b059e))) (q (q (w 0x10c358879d071e 0x83c44b88930012 0x226c1ec8005113e 0x3584023401187a6) (w 0x22ac44b820f0022 0x461ec83d71126 0x29fc04e82590af5 0x145c2b680690062)) (q (w 0x132400f841d11ea 0xf4c46f80090a76 0x6ac0aa8d4100ee 0x43247bc81d9020e) (w 0x5541eb804719ba 0x1cd40ec81070356 0x1cd43eb40198022 0x461eb80110032)))))) (q (q (q (q (q (w 0x4600881050585 0x6617c86690155 0xbfc154877901a1 0x340ec81691f72) (w 0x58c080805d02a6 0x1b1412d80aa803f 0x7c04d402f9cc2 0xf4c1eb81d9005e)) (q (w 0x40402e800707b2 0x27200fc01102c6 0x7c017809b0032 0x17400383d303b2) (w 0x1e00881630202 0xb2a008c5670a5d 0x2c6a00cc1370222 0xc61d5801f880e))) (q (q (w 0x644a080870d95 0x2c6a00cc3d1000a 0x289a019c6b10152 0xd62648a390bfa) (w 0x6a01bc39507c9 0x93a026c1a104fe 0x20c42a3404f88ae 0x14e24f873280a3)) (q (w 0x4ea02ac9a712b1 0x2c0b2405d8bee 0x21442b788d48017 0x1adc6cb88e911ba) (w 0xb8c337406d807e 0x23bc3cd88f08133 0x26e47188dd10a2 0x14e2052c6b71c69)))) (q (q (q (w 0x241a054c8ef173e 0xfa05fc9011dd6 0x33607280f70512 0x9e2068c6b7007d) (w 0x67206cc0090b9e 0x44401f40dd8012 0x12c4125866081bf 0x12b42ba85ac8207)) (q (w 0xdc3ee8102820f 0x20410140378eca 0x43e35888e28207 0x1fb427c85b306f1) (w 0x1c1c65d411f8b8a 0x105c80e412795a2 0x158401483028253 0x14c100402982ba))) (q (q (w 0x4ae02281a480a7 0x4b6106820f0c6d 0x1bb2097c56f0ca5 0x4c60a6814912b6) (w 0x2b1a09dc455171d 0x2fb41f1414988ae 0x8320a9c62902a3 0xa0abc6930a5e)) (q (w 0x3b0c19382d505b6 0x28243b287771932 0x268c0fd871b1336 0xe0a68399133a) (w 0x52658181490949 0x2b3a0acc4471af5 0x102a0adc53b1702 0x2cdc060415d958a))))) (q (q (q (q (w 0xc8c5c68b1282c7 0x29c43f941658ada 0x12630c8b290092 0x23cc69a82bf1b0d) (w 0x5a631d838313c6 0xfc0b483890091 0x1262fb81a10d5e 0x278c35e86a3089d)) (q (w 0x186422882b882d3 0x14e4072830482df 0x5bc255817195c2 0x68435886af007e) (w 0x12602485f702d2 0x361a0b4c5950815 0x9345558e6b05c6 0x1a147b886470916))) (q (q (w 0x35c40d08c2d02d2 0x1fcc1748a7082d3 0x17dc2f285e71652 0x293c16082fc82df) (w 0x5a41c486191652 0x172c6b885f702de 0xbb474f41698092 0x113a0b7cb2908a2)) (q (w 0x41ea0b7c16f0b2a 0x5a40b78b2905da 0x5c20bac0490b96 0x124c0ba84ab0d62) (w 0x1242e5816902de 0x18fc73540498342 0x2d9c02c8bad16fe 0x5a62fb80af0b8a)))) (q (q (q (w 0x1afa0b7c4c10e91 0x1e520b8c69d06d6 0x1db44f98d8500f6 0xb1c17483e7000a) (w 0x1fcc1ac81a101f2 0x5d4052803e82eb 0x1240b784ab0e4a 0x3c340218cd482eb)) (q (w 0x68459482ed000a 0x20c4227418182ea 0x12602481750302 0x1a1c0bac6b1164d) (w 0x1ac44ff41818092 0x13bc18980ba8307 0x494265822b0de6 0x4542b584110986))) (q (q (w 0x150c04080850422 0x32945d740bb8a8a 0x1e4416488510862 0x159c2b4856b0ade) (w 0x4564d18c590e3e 0x178c44982770589 0x394109853b014e 0xb840408085022a)) (q (w 0x20cc6b988d115fa 0x175435888910176 0x23aa092c5ff0a52 0x2ec42aa41878d62) (w 0x14ec05484e90bbe 0x3943148a030a72 0x28c466c86b10f62 0x61c2f78125135a))))))) (q (q (q (q (q (q (w 0x2a65d081830d66 0x84c29c80a710f5 0x28c2053c52901ca 0x20404280a7022a) (w 0x14a40558afd0226 0x224447386bd0d4a 0x2bec1f140a78d62 0x26b43dd876f161a)) (q (w 0x20cc2e580bb0c82 0xdcc70a82e704b6 0x1ac44738891014e 0x1b141ac85290baa) (w 0x21bc35e86a30816 0x2a45d08183030e 0x1245cd81811746 0x68434383db021e))) (q (q (w 0xb6c1f340a78aa6 0x14e45018c2a8153 0xfc2d680e50f62 0x53413f856d0646) (w 0x5d45d0858f0d66 0x29e02480a70d0e 0x34205dca3d11f5 0x44e474810f857a)) (q (w 0x1322087c10f11b9 0xfc08ac8d50ace 0x365a087c10f057a 0x43e089810f057a) (w 0x126c1a889a11669 0x12c44c680451346 0x27f46494113829a 0x268c06683511f6a)))) (q (q (q (w 0x251c1cc814d008a 0x16fc05d811313da 0xd740544113964e 0x86414b82468153) (w 0x33b40a584cb0f92 0x33462c4125828e 0x2a40428125017e 0x280c52987fb0102)) (q (w 0x1ec43da87b30ede 0x23742b685ad0f76 0x225448688fb1212 0x23ba054c5d51206) (w 0x15b410b803f0512 0x23c4072839904fe 0x68418288f511c6 0xd4419140bf829a))) (q (q (w 0xa14508412588b2 0x1f3420585011afe 0x5d62e2884f108a 0x255c3ec8c0b0939) (w 0x1e44002802102ea 0x4944d1871f010e 0x13a4206805e8043 0x3344c485390a76)) (q (w 0x4940d0802101ca 0x4944a38125144a 0x43c08980a9017e 0x34e428086928043) (w 0x102c6bf8285114e 0x213c14483f9108a 0x279c2d8405f8b8a 0x21409840a98b5a))))) (q (q (q (q (w 0x130a05fcc9306b6 0x294c042877309f6 0x2fa092c0bf0ed6 0x4ac09287bb0ede) (w 0xb5405485750ae6 0x257c31588af05b6 0x2294043800500be 0x23fc1cc896112b6)) (q (w 0xb142f186bc80bf 0x5444f0869504c6 0x141a88355058e 0x18ac1c0853b115e) (w 0x17c07280cd12be 0xe644b088e712b6 0x24e44b28d9711fe 0x29c08781130042))) (q (q (w 0xb6447440218092 0x24044ac805512e2 0x86053810f0042 0x19c431e86010a2d) (w 0x15622780498cde 0x15202fc0211ef1 0x11c71a405585da 0x1f5c78982f300aa)) (q (w 0x17c01081a107b6 0x15b41168eb680ab 0x2d6c1498e230732 0x1f5c78980770992) (w 0x8402f80552192 0x1eb4501850c80ab 0x388c225856d166a 0x1f5c0a682cb16b6)))) (q (q (q (w 0x3c4c2e38077038e 0x8402a805f2192 0x158a02ac02119ba 0x101400f405f97c2) (w 0x4cc54b837c803f 0x1a2c2b083090d2a 0x10cc08e40a78d26 0x5140d184fb07d6)) (q (w 0xdf2054c081010a 0x1c6c3798a09064e 0x28c40d282f70866 0x13f434c8826817f) (w 0x44e20688b2821f 0xdac6f4864919f1 0xa643f982e90156 0xf6c358811d8bee))) (q (q (w 0x4ae0a98de8824b 0xba41cc83590d2a 0x4c647a87f31712 0x68409283db0d62) (w 0x17242b241259742 0x49602a8125028b 0x190c3608185206d 0x8fc12884f30a4e)) (q (w 0x289c2058bf50d46 0x83c0c98afc829b 0x17445558d0b1916 0x289c0a6864108b6) (w 0x190c2e841538b96 0x19543528d331cd6 0x17f420d86bd0bd6 0x54e2e583db02a6)))))) (q (q (q (q (q (w 0x5d659e8c2d0299 0x18340d28fff1329 0x22bc548899b145e 0xf8478d4181806e) (w 0x28c418686f30e0a 0xb6c09c842105ee 0x864189849e8307 0x26c41cd88bb010a)) (q (w 0x1b141ac8b650eca 0x224c01e82c50bc6 0x39429c853b09fe 0x4e40c082db0306) (w 0xe441e382a510a2 0xa3c170864d0dc2 0x11cc3b48afd00d6 0x1dd46168a2717e2))) (q (q (w 0x1ec40888eb1c2a 0x23bc2ea889111e2 0x1ac40d0815302ea 0x1ac44718b2721ba) (w 0x154c02a81251742 0x83a01ec055028a 0x2d8c29086f50a7a 0x1ae2798b1d0a72)) (q (w 0x1fac0c0c5fd0815 0x3c440fd406b80d6 0x60c4288c890266 0x14ec16382d501ca) (w 0x17bc2f085df2136 0x1024239845b0fd6 0x2244475806b080a 0x237447a839911e2)))) (q (q (q (w 0x1c2035cb270b96 0x2c3c01d8c6f09c2 0x14e406280fd0ac2 0x684772900f09fe) (w 0x424090846c8077 0x13cc29c855f0d56 0x1b32038cc6f0816 0x1dbc3fd8c9317f6)) (q (w 0x17bc04787e70fbe 0x102431583990fd6 0x23bc2ac813f00e2 0x30b470a87750076) (w 0x2044043800500d6 0x23d44788b2700f6 0x49402a88e311ba 0x154c35881a1007a))) (q (q (w 0x3d9a01dc055028a 0xf6c4478b110162 0x13f42fb83ab0192 0xe3c2e2801f006a) (w 0x31642b3832a807b 0x2c3c0998a0d018a 0x177c15a869b1636 0x2b244fd88b301ca)) (q (w 0x2ec1c784fd0a92 0x29cc1a681b080d7 0xad42b3837b0d2a 0x39410785df0a5e) (w 0x13f456489fb1166 0x26341cc84030b8a 0x83a038c1a1006a 0x4cc0628c590022))))) (q (q (q (q (w 0xad434d8b1b161e 0x2b2445980e50bbe 0x464fd85c509fa 0x4252038c0710962) (w 0x200c1a68b0f0df6 0x1a6c36681511636 0x22cc2ef82b50d2a 0x23e1cc84fd1592)) (q (w 0x1ac03889471e92 0xe3c01a85c5007a 0xec02a81a1013e 0x13744f28b76807b) (w 0x294035c5f705da 0xec0d083db0e4a 0x3ba038c03d007e 0x4fc24180bf0b76))) (q (q (w 0x15842ae8b190266 0xb1c44888eb0342 0x1dbc6a986c2814b 0xc4466c87bb0bde) (w 0x1a0c05480bf0a5a 0x15cc2ba80a509d2 0x18ac72288af0ace 0x23ac2e281370136)) (q (w 0x23d41cc8e351122 0xfc46e88f1006a 0x1eca04dc8e3164e 0x17e46ef8695169e) (w 0x16cc2b040a58ace 0x116c53540b1948a 0x140c80782370816 0x3b9408f80a50162)))) (q (q (q (w 0x237447a839911e2 0x10bc5c240a59c2a 0x128466c850b0bde 0x2a405f80f30a5a) (w 0x15cc2ba80a709d2 0x18ac72288af0ace 0x224447580a5026e 0x23c401a88f50732)) (q (w 0x14040808511ba 0x238c593803f19aa 0x1c435b809b0342 0xec02a803d007e) (w 0x1c604f8f12807b 0x2be4007851b0b41 0x39436e85390b72 0x22240f7800e8103))) (q (q (w 0x32a4471400f8102 0x16e45008ad08103 0x238c1c38e35010b 0x2160fb80848137) (w 0x38d433e871711e9 0x15c433d89ae814b 0x1c5c71a40a797ba 0x14e427480a711ea)) (q (w 0xfc09a885111ce 0x292054c8dd0d5e 0x1c6c5048a330ff6 0x214405480e51112) (w 0x1ac409a88e711ba 0x3e067800e814b 0x2074411861503ad 0x48c2d2807b1012)))))))) (q (q (q (q (q (w 0x16e40fb8789019e 0x29435b803f00ee 0x25045c188588153 0x2a449c89470163) (w 0x1dc3c480cf0246 0x1c6c3fd8a331412 0x29435b803f001e 0x24345dd88528153)) (q (w 0x2a447f88fb120e 0x33c3c4871b1466 0x1adc01f8077001e 0x3e04080a50246) (w 0xc627e880d0061 0xc401f86b719d1 0x1ac400783d1000a 0x16fa007c00f0136))) (q (q (w 0x3d2204dc5af12de 0x16ac19a86290802 0x266c22387fb0f62 0x2c4c25b84b90e36) (w 0x250c4d183230ada 0x24e449e893b128e 0x296021800f1952 0x71c56d898b1739)) (q (w 0x3eec06d40a98d32 0x21646478e9103ce 0xc1c3ab8bf706e2 0x24ec44e89471072) (w 0x3ac1aa8ca9127a 0x2a400780a501ca 0x32a447d400f80ee 0x1ac404080d1001e)))) (q (q (q (w 0x13cc6af400f8102 0x39aa052c5390a76 0x2b2401f40bb846a 0x167205fc0e501ee) (w 0x34c13581a50b22 0x2c3c44780190266 0x7c1d585c10b8a 0x1427e838f006a)) (q (w 0x2fc06888fb07a2 0x20400786b11952 0x345c0f38bc2801f 0x4442a940bf86e2) (w 0x1b02064c00f018b 0x90458540d38d36 0x34c079c3d101b7 0x3de00780c906e2))) (q (q (w 0xdc406980f3001d 0x3ce06481a101de 0x3f61b887f303e9 0x23a413f8a2911e9) (w 0xdc407988e701fa 0x3240d0803f01de 0x3c0728d6711ba 0x159c46d872a81e7)) (q (w 0x22c1ce85ab0956 0x160c2b040fd8a82 0x69406d813309f2 0x36e07e87bb0e46) (w 0x22340b686990275 0x16ac6c9856711ea 0x266c25587b11652 0x214409c8f8d1462))))) (q (q (q (q (w 0x3dc419854101b6 0xfc07988dd0342 0x32404983d10116 0x3d458440db801e) (w 0x36c4748ac315a2 0x36e00783d1000a 0x1b447a8567039d 0x23742d2827f11aa)) (q (w 0x23d2036c8e7007e 0x23bc5c180f589a6 0x23a406b812310a2 0x282451987fb00da) (w 0x36c47389a30e36 0x3cc46e80c9001e 0x444068800f0222 0x34e4349400f801e))) (q (q (w 0x2824058406d8026 0x26e2058c7fb1466 0x41ea064cb7d15c2 0x3a068c5cb07a2) (w 0x35e7bc800f81b2 0x9c206dc00f0b25 0x122467c8067145a 0xdbc5e180bf06d2)) (q (w 0x1b44408839103d6 0x18ac01f906b00f2 0x171c47a827f0ada 0x35c00c826b001e) (w 0x27fc47388e9000a 0xc82033c8f101b6 0x3c4c28c89d70a02 0x3c2e38067077a)))) (q (q (q (w 0x19e00780c301ae 0x3c03380091e25 0x1ec419a896e80cf 0x266c25c84b70ff6) (w 0xf4403340bf8e36 0x36e00780c280cf 0x33a403c802d1021 0xf4406b8005095e)) (q (w 0x3c78980db00ce 0x240078f12805b 0x102c5a6842c80cf 0x27fa079ce531536) (w 0x36c00785c70aca 0x111c3098b3481ef 0x134442384a50c52 0x23d458582fb19aa))) (w 0x3dc2b2866511ce 0xf44002826b01b6 0x3c0d085c70032 0xf7805a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,1393951762444975517780758790507484058292051990),(2,1425454),(3,1008924524702572689),(4,1761313),(5,571996610354788217590283305126),(7,127006546542623),(8,38386063027552198591786770724750098463),(9,14161666199),(12,15705055338),(13,58034269075629479643529248),(14,123709487775768),(15,1040451924875878514),(16,4685791281475193810644015610331167),(17,1625854446699905096),(18,132505043869742),(19,1753174),(20,8117553798961519894667),(22,8855446067812470579231),(23,105563317936262),(24,1040455223679311986),(25,69823841890960829098221623),(26,139103724855410),(27,68457533947777467473525530541443792928),(28,37783101309038718284652591),(29,4543769840549461799902350890237983),(30,4685791277847899815895538187108383),(31,14362820694),(32,17780392065163277217872536828129804305),(33,16173719607),(34,86745039536134485736423450),(35,15435522103),(36,72846451569884332842942578),(37,8855446083207043825808),(38,58033051464419825246535711),(39,9039963055843190571122),(40,1085494515400319090),(41,252556089988697558548417167366),(42,554663031657942712200563261471),(43,37781108803955435071840278),(44,1085496717980836020),(45,9887873682463994781706),(46,1085494517682266257),(47,76171182131347190535766170),(48,14430101705),(49,9298244509318241706189),(50,61964384996721368115658891),(51,106115354599455),(53,623994626103823085592447688818),(54,8338860649461973041266),(55,309519165923789312967666040849),(56,126458534969398),(57,309517350985362219609727647761),(58,5111761502069724888022544980246560),(59,995415378846400626),(63,1823983689890258962),(64,113262650114079),(66,123709756547217),(68,23575750736072334194589702),(69,14698537099),(70,4685796232327918636607165634232434),(71,2576045083211428748200535086885793461483003936),(72,1085491220019667089),(73,12953460790),(74,118211795632242),(75,442401),(76,1085497266528444589),(77,871582331249792817666055667744),(79,120410952581174),(81,105563720712225),(82,1040451924875903126),(83,4612203982417817985053),(84,76473081477297477588041842),(85,127556235100312),(87,129208119894130),(88,1032512722525215793708379258939),(90,155186539809358292502740654338078587346978),(93,1040430481513177223),(95,390664928725145997276324010898577760591904),(96,4888575735318684794046332956573725),(97,15436562487),(98,127007486066803),(100,76171219024838086733979763),(101,139098623991922),(102,71032915135853724371771415),(103,1139534413736394866),(104,9298244509318174482547),(105,14295695474),(106,8043645209524696244251),(107,106115355271199),(108,33),(109,106115354779679),(110,450593),(111,127007486066774),(113,41875550224953371713215537228148113440),(118,117657944973335),(119,117658348617751),(120,1139539912771109071),(121,4766935775472798587275838187880562),(122,1040455217303142454),(123,70730425458097817773367327),(124,1085494518219145330),(125,3624255518),(127,118207768846450),(129,2150183029873137746955755455840287),(131,12987070831176561827872),(133,15100780598),(134,15436832979),(135,9335137989218182742130),(136,15503909071),(137,120410952581191),(138,626432117843339661728895205407),(139,4612122915974116999197),(140,1139543212379873485),(141,139104395567159),(142,9335137995813708750902),(143,8671010166568230797426),(145,1058472921126355058),(147,8523409193480704614602),(148,1040445326933696657),(149,4888632695975550689373696960167968),(150,8080642258478279213170),(151,29319808766378283138105373),(152,623994626103647367683625107488),(164,8670983142771040370802),(165,14942272545964605792262),(166,626468692350947068931248488634),(167,309519165923793816569373777949),(169,5132021626636643368359633903403123),(171,579424250811919991410277793906),(172,123708950847563),(173,968387733029568626),(174,968390482010407062),(176,124259512524914),(177,4888575760102918551304436952858653),(178,512544958775088601273431482390),(180,8892389116448660373618),(182,66499000662538279307149450),(183,132506654998642),(184,127555496779890),(185,123709286916303),(186,626468692793718474543522644154),(187,15033172055),(188,990912328974418034),(191,58034269075629479643316253),(192,128108608520396),(196,127556302315634),(197,792357796324364807038459904032),(198,547234484875516184432147161114),(200,8671010166568364925042),(217,606625077805141433188625072176),(219,9335133491665868865650),(222,1085496717511090290),(232,118211393142935),(238,716157013416132753),(246,15100780689),(250,1080987618580308082),(252,8302016736099525312626),(253,18136064199188913963876374),(254,1139542662556745842),(259,194621209362531),(260,91819019944070),(261,94018043199622),(263,124804368777350),(267,309519165923766794971609792538),(268,14905419600110310195234),(278,1032479775902164654429017956383),(279,1531950),(284,95668787273862),(286,15089589791725851959306),(288,1040451924674601105),(290,197919140020263),(292,968387729137156230),(297,124259109331058),(302,1013431425616298014),(303,123709823811729),(304,8671010155020405497970),(314,1085494515870302376),(321,123708548309137),(324,1058472920454709362),(325,106394327572128235501568032),(326,1058470171138973835),(328,7933045794488676597790),(329,16108011632),(332,139104396042409),(333,8892366595151787335794),(334,15436218384),(335,1085494518890209394),(336,16980517071),(339,279807093454649707523289243680),(345,9002520058712981635104),(346,9003056058545015545970),(349,11142342363015744405542),(350,1139530566922256498),(357,15705358442),(358,139103321661585),(363,1753143),(367,9298240006267967594703),(373,968389380619354264),(379,19647258430245742634549270),(384,1058466323184050376),(387,309515236545769524621889232925),(392,12987016787981637378080),(395,11289920815357093109778),(396,1139542662825083061),(398,115460868825202),(399,102816350888050),(400,102266662445202),(401,309514329630138465305336471574),(404,9298240005718076661856),(406,539804123671036396590470520859),(407,4612122915974116933661),(408,16107659376),(410,7707625168855826912316079257256008),(413,132506251927705),(414,1002817873374779577945752330262),(420,34458075608697675058839570),(421,130868618297737561342558240),(423,9335137996366081949848),(444,8671010161618616205426),(445,8523391177982414659698),(448,2535581007247792759326507889188896),(454,123709756604576),(455,1017933926738903154),(457,15200626076826045120544),(469,8523364151436110266482),(471,1139543210768990366),(473,1139535512979595432),(503,1058462474557333643),(504,8855491084563197567006),(505,344406301646218893783781659643416981807256),(506,12952657937),(508,1058472920454586482),(510,911200039874616583717674156079),(519,118211594100883),(543,8671010164365583343730),(550,127007620407462),(551,132505379938449),(553,55497419007053436558229603100800909382),(556,309514329630138468605683499040),(570,1630361895557537869),(571,264949393471234821048244518918),(572,12986944727088460570656),(573,1139539913509404845),(574,34155991763780352531103776),(576,86441553675610017862246425),(593,12550004767),(599,118211795697778),(601,1135012671697158205),(602,309519165923766788373600247825),(607,1058456975187476648),(609,1837523629186318408),(611,8671014676762310541426),(612,16980344946),(617,139103724904562),(623,124531165899514514426519584),(629,132506251952273),(634,118211795902578),(636,120410819158130),(638,120410953375858),(640,118211661160562),(643,1085496718316544207),(647,126453501255711),(650,8671010166568163827896),(652,139103389237362),(654,37480722275694266527842348),(655,981886983817388059),(661,16980516942),(664,284754017687187867269845041178),(671,9298212941231439978587),(675,132505379643537),(681,14362820723),(685,12987503185538090393632),(690,126459005591738),(704,5111761502068322764295470989099040),(709,968390482010407057),(713,128658297282746),(719,34156139337730741036646417),(723,1008911880251703329),(724,896306371543924372040243961903),(737,282280554095039643588122443794),(738,129208120270962),(739,15705358563),(740,15436898419),(741,15705333875),(742,26296350451642499535708185),(745,37782879876059936313393181),(748,711652314142883979),(756,7600900817820719300686),(758,120410952949907),(762,1621353597059530792),(780,132506654998701),(782,139103993348210),(791,123708548259985),(793,8634062628076712550547),(795,1017933926738837618),(802,1058458625931436205),(805,11585037196439035723823),(818,16980517057),(827,66497856761726133561598091),(828,4612203982417885093917),(832,116010960453811),(833,134705409843314),(836,8634058098081557733406),(839,134154512908402),(840,139101979770994),(843,131956832116850),(844,16980549746),(845,16443416690),(853,70730278001249820706267283),(860,1765473732937826358),(867,126455918198952),(872,37782916774041237999403034),(876,9335137998015416565948),(879,7464550728467797728579036809797680),(893,3547451),(894,37782916774058281973399612),(895,8892366595152122929266),(896,3318029),(903,309519165923766780676683456544),(905,3416349),(907,139103321989265),(914,139104396042354),(915,139102315233394),(919,8302003195060381950066),(922,127008022716551),(923,1753203),(924,9298244509318241714383),(925,3219811),(926,19647258394225192691089440),(928,1032495794575179479080858001434),(929,130306356666570),(933,3383607),(938,2398346975798534291481),(939,12147957874),(941,5111761502069282085085691826634816),(943,123709823328401),(948,16980345013),(953,111234162421339913628229664),(954,1040455773166362759),(955,94905288935630121780789279),(961,842271545871089778),(962,309519165923789306921090285597),(965,8338910223695174844530),(972,139103321710737),(976,111225787599529898595065903),(978,1139509673315336306),(987,3023201),(988,123709756219537),(991,1135020364116910111),(993,16979927154),(997,1040446426377871494),(999,3416427),(1000,70730241089747271422132338),(1001,68312352552529565769334898),(1002,126454440845342),(1003,15436562490),(1005,11585118278274758623261),(1008,134156191023218),(1014,1017933926604423282),(1015,98968060395688),(1016,114363102503051),(1017,16175128760),(1019,139104060407922),(1021,3416445),(1031,27808651491857247890653210),(1048,132506655039602),(1053,1058473471284658290),(1056,124259646742642),(1057,124259109585010),(1058,124259244089458),(1063,1058472920455127154),(1069,1085496718316126322),(1070,623994324019996184319509495980),(1078,596756919013758955509357445152),(1079,1040451375120064627),(1092,86446239720617418101612566),(1094,129207314809039),(1097,80273610948662),(1100,1139543211977187442),(1101,864771402066083904),(1103,927821796849270862),(1111,34156139261156903793066016),(1112,8855364983771751915550),(1113,120410953269362),(1115,8855365002462174257199),(1116,16174620825),(1121,96718234826095207838384153),(1126,777500097263769101223275757627),(1128,127008022667399),(1132,16980091061),(1133,990912325082046578),(1138,9298167939323516395550),(1161,8265006121920630620221),(1164,986399381619105906),(1186,132506251952285),(1191,9298086840439994327101),(1192,1017931725836279922),(1207,12987070831177367224352),(1211,123709756670152),(1219,13392845157603515949088),(1221,139102986281074),(1224,124257364779122),(1227,13893189713),(1229,3383583),(1231,68312389324379838768627766),(1234,129206509478033),(1236,138554036166771),(1237,3383599),(1238,12986944725439260139551),(1240,3383611),(1241,240187873635531824351873859613),(1246,118211393175687),(1248,13614206068893428342816),(1249,116562259992721),(1251,11806425149669892284448),(1253,118210788794503),(1254,1008911880251637793),(1256,123708951281809),(1258,132506654843053),(1259,139103388975218),(1262,139104596893867),(1263,2629947),(1266,71032952232058840738758770),(1268,132506252337312),(1269,12952387614),(1270,9298140911124588765262),(1271,8670987639222433071242),(1273,3514721),(1276,29319845686888028321480733),(1277,120410952753266),(1279,981886976972283931),(1281,3383643),(1284,3416379),(1290,1058470170803470504),(1291,139103322218696),(1293,11677196305),(1294,71335294236808805858263178),(1295,8855365002463449587776),(1296,14362869824),(1297,14362591262),(1298,16913186940),(1300,16980050034),(1301,139104060145778),(1303,3383631),(1307,1139534962686836850),(1308,16980443250),(1317,8670987641972487217325),(1318,132505849684173),(1321,3481969),(1323,1135030266030686301),(1327,3383659),(1328,127007553347719),(1332,34156139382775536758947882),(1333,1058470170803372146),(1337,37783211921949166198521888),(1340,132506654777458),(1351,139100301918322),(1352,19647258443765338347929626),(1353,132505379938511),(1354,1058466323385409671),(1362,990912327095312498),(1367,13577312604387119996975),(1369,8670938105125499658439),(1372,139102516641949),(1373,1080943079768596527),(1374,14020088508102268911676),(1375,7708172341677700124820318760296474),(1377,127008694198473),(1380,120410952876146),(1381,13577366650333239574576),(1384,123709890977992),(1386,1139534963089514610),(1387,138554639982707),(1389,139102986403954),(1391,139103993389170),(1392,1135039612752388211),(1396,1058472917770510450),(1397,134156526600392),(1402,132506252378321),(1411,8634067138824910782578),(1412,79168461463583),(1415,120410617782426),(1418,1139539909952118898),(1422,1099005317906882770),(1426,13356005721448725102666),(1427,1080977166776803382),(1429,118208171499634),(1432,10551803340134145040406),(1436,8043744285425212391538),(1442,9298244509318241714379),(1444,126457662005279),(1445,132506252337354),(1451,126457662914607),(1452,71032730763038616022532234),(1453,15436726350),(1464,111225344855148633803726895),(1465,1562802403186180128),(1466,9298244509318174712016),(1467,76171219020334484220420210),(1471,15503999145),(1475,1040455772629491847),(1476,16376537319),(1477,129206576603275),(1481,1058466322848080019),(1490,132506923425997),(1492,986403780672577675),(1493,9003002017000365203609),(1499,4612172457219889520669),(1502,15680295474736128606282),(1507,72846525446938669354721487),(1513,1445706064028385306),(1514,16980050101),(1529,1022604971449958754996294475818),(1531,15503532185),(1545,29319808829428677921341469),(1547,118211594150041),(1548,139103053611165),(1558,127008761372873),(1559,127008023060630),(1566,1058466873409265803),(1568,596756919013758955509357436960),(1570,127008761307337),(1577,127008761258150),(1580,29319845686869884500394006),(1584,132505044066449),(1591,121510733349021),(1594,76473561092630749182853276),(1595,127558852821166),(1597,132506789249228),(1604,986399382491603098),(1612,11806479192865622065184),(1635,9298244509316899528908),(1639,103916332540050),(1640,864770298594459679),(1642,113260301303855),(1646,15436873824),(1648,309514329630138468605683433504),(1651,309519165923712737481087778833),(1660,98967590600758),(1665,5111523776171343925250159546908719),(1670,12952453150),(1673,113260301574191),(1677,5111761502069282085085689812615227),(1679,113259361779759),(1681,15436333086),(1686,309519165923766777377276010522),(1696,118211392749703),(1701,118211392823431),(1703,1040455772025503878),(1716,98967590625448),(1720,132506655146150),(1727,129207784546474),(1728,1080977169931173935),(1729,113260302041135),(1732,1139539912234213546),(1739,14631485530),(1742,927847086958313519),(1750,995415378779332754),(1752,1139539913509134509),(1753,8707921672962383143112),(1759,79170139242543),(1765,1135028616763613340),(1766,968389379210018962),(1767,123709286916241),(1775,12987016787981905813536),(1791,12765628834750780792858),(1796,1445717610041507888),(1798,9298140884736309698590),(1802,127008761045161),(1809,16913318012),(1812,129203219914782),(1813,1053962173465305226),(1818,113259361779743),(1826,309519165923789313519502458912),(1828,7121168378859754864656),(1830,8707921672960638042284),(1844,124806650757288),(1845,98967590600871),(1849,1058466323049701515),(1852,16980287672),(1857,1040418382992457758),(1869,139101912760504),(1871,1085494518957326504),(1876,1053944571010342955),(1882,1035926881885814886),(1888,1008919572671488031),(1889,11806425149670160719904),(1895,1080969473349263407),(1897,279807093454708262015361998880),(1899,594274090083935937877033230476),(1913,12765583798204147130397),(1916,1085496717913841871),(1921,1085496716705767594),(1922,927827288299634705),(1927,123705796829329),(1929,1884374),(1935,123709286514833),(1958,1134986279256711215),(1963,134155922120857),(1968,9298212975316300472413),(1972,9335110971468507898056),(1980,1884275),(1992,8855491099955487432747),(1993,15771877406),(1995,1135020366399406204),(2002,15436283928),(2006,9298086840441269624910),(2009,9298240005716868702286),(2011,927847080649941023),(2016,127007485648977),(2024,9298212957725321977899),(2026,1058470170803527819),(2029,9298244509318174482601),(2038,8043618171438351753274),(2052,279806791223248854758038175773),(2053,981871590654828571),(2055,9298240006262598221958),(2074,1302574),(2078,856725236946700783730016108570),(2092,13577312604388730609711),(2096,1581102),(2109,9298244509318174752942),(2110,123709823377561),(2125,5111761487557965824537955056091168),(2135,12765561280206010277919),(2136,68008940267284168001929247),(2140,15436611648),(2144,37782879758955350617096239),(2148,15436824666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124549844f1c69 0x36c7bc8093095e 0x3c4c07b800f005a 0x1f5c0078cdd001e) (w 0x3c3eb402d801e 0x10540e8815c81ef 0x36c03840fd8816 0x3ba090c00f01ae)) (q (w 0x68407281f50292 0x1b3a092c0d7005a 0x388c34a83a10ae2 0x1fec03080cf15d6) (w 0x2144444871b1e26 0x49406d810b11ce 0xb400780d70242 0x36c04040f781ee))) (q (q (w 0x24c02440f781ee 0x3dc06b84cd01b6 0x2040078f13005a 0xa6c0fc408181b6) (w 0x20206bcf130127 0x13ac6c1406780ce 0x42a040c3d1000a 0x3de007802d0186)) (q (w 0x388c2b88d2d20c1 0xb2c86480cf10a2 0x3de406182930fae 0x147c033800f005a) (w 0x251a007c12101ee 0x202033c9390162 0x3c01681a113d2 0x1406d8b08801f)))) (q (q (q (w 0xb400781f707a2 0xb627c8560801f 0x20606186b701bd 0x3432037c2d100dd) (w 0x103a058c00f0102 0x19c47d40cf89fe 0x3c1e98f9280cf 0x37e01a80c281b7)) (q (w 0xdec0bc80290521 0x30c511801f09fa 0x37c44587851096 0xa6007888710e6) (w 0x30c51180770151 0x261c2d440a9801e 0x21f4054888b1c1a 0x21fc44388b10052))) (q (q (w 0x3c439801910f2 0x27ac43980db0086 0x2c400786b107a6 0x146200cc00f1a1a) (w 0x27aa014c9d70d02 0x3c1400240a980fa 0xfc40483d90222 0x2a440540b18d6e)) (q (w 0x1184045816c8153 0x8e206dc461024e 0xadc1ed40df856e 0x486525800481ef) (w 0x31da092c2b710b5 0xadc4f74127856e 0x4de15b8d4e826b 0x3a7a09dc2b71dad))))) (q (q (q (q (w 0xadc726413f856e 0x5465748004828b 0x120aec2b720f5 0x1dd4002416d9c2a) (w 0x61614680048307 0x2d62046c2b70119 0x2e1c0024187856e 0x6460c88004831f)) (q (w 0x120c9c2b71435 0x264002405d80ba 0x65615b84c68133 0x120cbc2b71439) (w 0x474002406b80d6 0x160988004823b 0x62079cba501e5 0x17f474d401981ba))) (q (q (w 0x2e734800a8263 0x6600c800f1a19 0x66e2a08111004d 0x2a20cecb731bfd) (w 0x3c7144085810a 0x2046c1419f87a6 0x6438b83d320c2 0x212c78780a8835b)) (q (w 0x21443e8689176e 0x3922042c88b07e2 0x21cc43c808507ea 0x67c04085a5001e) (w 0x2161e98019035a 0x17dc14f818904e9 0x30c3328fdb01a2 0x6600c819f010a)))) (q (q (q (w 0x3432042c679014d 0x3dc007c00f0032 0x29e81a88728033 0x3f2054c00f1b39) (w 0x108c4e540d1895e 0x102c5e3888c81ef 0xa84230861f15ae 0x18fc04c41898b92)) (q (w 0x82c5c985388133 0x118454a84f30c4e 0x18a437e419f8116 0x6b63138621088e) (w 0x6be4d8876509bd 0x3ca0d6c2630359 0x31ec36240f3a06a 0x12ac04c40d381a6))) (q (q (w 0xd641b984591672 0x273204cc75701a6 0x1c40a40d3a06a 0x6d60ed84b28363) (w 0xfe4144843f0119 0x4c4362408d8b8a 0x1b8461e81968263 0x65e320858508b6)) (q (w 0x39ac50a84610015 0x5d423d8b7f0ed2 0x3102005c00f0afa 0xdac13a41758ada) (w 0x14e20dcc7f317ee 0xb5a0ddc10115c2 0x13c53541bf8222 0x484205404f8fc2)))))) (q (q (q (q (q (w 0x1b414482530fa6 0x5440c78185201e 0x1b62e28c4505be 0x3c47b803d1201) (w 0x24540c88a208243 0x245c4918a1f0646 0x1ac40c882d6831f 0x3c0c780210186)) (q (w 0x20409080cd15be 0x30c358860b1d06 0x2a401e8ec08043 0x3c74180810042) (w 0x8606186b10c16 0x82046c08d05ad 0x1ac4010808d206a 0xc416b40218186))) (q (q (w 0x1ac406180210246 0x94c0c3840a8043 0x195c0a2408d801a 0x141411284090153) (w 0x2341bc878b0642 0x2b7c16f8c4500da 0x374010408d8b8a 0x119c0b3805e8043)) (q (w 0x65411080a880bf 0x4d422d840b0bfa 0x171456f811f00be 0x102c21c816e80bf) (w 0x1f8441d80590d36 0x171401085f7015e 0xc62010c0c30d62 0x1664eb80290672)))) (q (q (q (w 0x171a054c6b10042 0x8435880a909a6 0x47e0888120819b 0x1f5c013903510e6) (w 0x4d606681218d6e 0x1f5c35b811f004d 0x5160aa8178823f 0x12cc28f8fed042d)) (q (w 0x84483800f2162 0x12d20b3c8ff121a 0x76c40980b11fda 0x16e40b3887303c2) (w 0x44401888fb00ee 0x1adc3eb80270242 0x241c3588135121a 0x242400788f70042))) (q (q (w 0x27cc2ad87f68163 0x3b0c153876d0c52 0x159c3148ed28243 0x4841c88adb1456) (w 0x9c08888fb0243 0x1ac405485c70d6e 0x242400788f70042 0x23fa09ac9010162)) (q (w 0x12cc2b3856d028a 0x44447d82a71da6 0x21cc35b87d7004e 0x4d4486862b023e) (w 0x8448386b11202 0x2c4484800f11ee 0x22ba066c0cd023f 0x21c2558873036a))))) (q (q (q (q (w 0x1dc47d85b90b6a 0x1adc01380310222 0x334486862b0186 0x1ac405882cf023e) (w 0x3c47b8021120e 0x1d0a058c0dd1212 0x44415e40cd890e 0x1ac40078a21006a)) (q (w 0x47e01080a90b8e 0x171a09ac00f0079 0x51601080a9037e 0x21fc443812110f1) (w 0xd403b416790ea 0x1adc01381878992 0x2a42e386b1028a 0xe44b840a98042))) (q (q (w 0x46008838e8073 0x245406a856d0339 0x4444888a1f0022 0x30c81a8a2110ea) (w 0x248c010891d0d62 0x4600789170152 0x4406ac0091441 0x13e45d54011801e)) (q (w 0x516120869b0b06 0x6840c7c1111b39 0x3c00880c31442 0x1f40d880e28323) (w 0x21d40888911143e 0x840618a210322 0x4400789170152 0xf2008c00f01aa)))) (q (q (q (w 0x3c44580d58222 0x4400780d481c7 0x64635b80270186 0x2394047c08f071d) (w 0xfc404088791c8a 0x38c1cc81911d06 0x4405486b10042 0x9c05890350186)) (q (w 0x35444340818d6e 0x40d435b80270102 0x206008800f0186 0x21fc088808f00a9) (w 0x5dc0139035008e 0x3c040832912e2 0x8405480b10d62 0x8c12240818022))) (q (q (w 0x26ac21b85110576 0xdc1888ddf0c5a 0x4444a386df16e2 0x3f441a587bb0fce) (w 0x2c44c488bd12f6 0x30c2ea80210152 0x9c0408011059e 0x44c22940238d6e)) (q (w 0x338421b85731ec2 0x12c41888ddf020e 0x27cc08889410dbe 0x1db44ba8a2f14a6) (w 0x326486087650ed6 0xb3c35b80270046 0x4405480b10d62 0x8e06180210102))))))) (q (q (q (q (q (q (w 0xcc2ef869b0569 0xe3c27e8ac91166 0x1c43285d312c2 0x4444a18135110e) (w 0x430455d86b7004e 0x8c4c689851f22 0x2a405886b10186 0x8e01080810022)) (q (w 0x8c4b6803912d5 0x2a405880210102 0x3342008c0dd0022 0x44468d891103da) (w 0x288402388750062 0x84007811f206a 0x8e00880b10d62 0xd441be89df0315))) (q (q (w 0x339c443403386aa 0x69401cc8851016 0x402c7cb80450066 0x3c3af81e90966) (w 0x40d401080a90046 0x1dc2da84ab0b72 0x2c402380310222 0x1ac400886b7004e)) (q (w 0x1d54240832c8067 0xd7c0c587651336 0x3e5c1cc8033003a 0x9c02380310222) (w 0x40d435880110d6e 0xe401180b10152 0x2a401180211f2e 0x1dc2da84ab206a)))) (q (q (q (w 0x2c402380310222 0x1ac400886b7004e 0x14e405e8dcc8047 0x373c34d84f50a4e) (w 0x1dc2da80330046 0x11c01380310222 0x2c435890350d6e 0xce00c80238022)) (q (w 0x4304539853f12bd 0x17bc35e86951e9a 0xf943b58a5307fa 0xd7c3b380671b02) (w 0x3b3c2598d1b07ca 0x12ac00e81e103b6 0x1dc2da907d0b72 0x9c26980310222))) (q (q (w 0x8c01986b7008e 0x2c43588021001e 0x28a2008c0dd0022 0x764eb8029066e) (w 0xaf2011c299027d 0xce0888029821e 0x30c2fb81b9069d 0xe6008811b001e)) (q (w 0x331a022c1db1289 0x19e3f68047949a 0x1aa023c161008d 0x23da02ec0d300ba) (w 0x1ae008800f0086 0x2404088803d014d 0x3c35b8043004e 0x20603580110186))))) (q (q (q (q (w 0x1ac4040800900b9 0x440618039001e 0x1a0c60b837480bb 0x1fcc5c48a7904aa) (w 0x44401e887301f2 0x1adc02180271202 0x5742e5806b001e 0x30c01c801100ba)) (q (w 0x16d2021c0dd0042 0x1ac44188af516ea 0x4406180210072 0x15dc62040118086) (w 0x83c1048d708043 0x13345a28b4a8073 0x17600981b68087 0x13244ff80f1031a))) (q (q (w 0x21c44748f13013e 0x447bc801d0b8e 0xa2c4d2815a80d7 0x15b411680e50f66) (w 0x3c4c04f88e702ca 0xe6443888e91ef2 0x237c46e806b11ea 0x42ba040c011001e)) (q (w 0x280c04487770172 0x1fe413780150df6 0x1cc55e86d11006 0x239c4ff81650ada) (w 0x171c47785650c56 0x23c444884990102 0x23d41cc887111d2 0x3c46f88dd00d6)))) (q (q (q (w 0x31400ad0350022 0x1b656f806c80d7 0xfc01a811511cd 0x4447488dd0222) (w 0x1d62040c01500d6 0x15744668447177a 0xc24183885118de 0x13e40b0868f0b82)) (q (w 0x23ac44884070d36 0x204425d85808113 0x23e00888f1001e 0x13447380890481) (w 0xe640478111007e 0x3c46f808111ea 0x23bc47488f111ba 0x4400a806b00da))) (q (q (w 0x25a00ac01101f6 0x25c00a404d8022 0xc47a40158022 0x52447381fd01ca) (w 0x23ac305809f00c2 0x237c3568f1311e2 0x5447688dd001e 0x25c00880fb0022)) (q (w 0x56440840038022 0x1cc2c990c9176e 0x4e400e88f50c56 0x3de408588510b8e) (w 0x237c46e88f111de 0x4400a8003001e 0xe026801101f6 0x42c06d87370245)))))) (q (q (q (q (q (w 0x4400a80030222 0x133c4bb406ba06a 0x1cc0bf881111ce 0xfc06284d311ea) (w 0x21c409c81111586 0x5408588510006 0x23bc46e800f11be 0x25c81a801100d6)) (q (w 0x2e940c440038022 0x14e427b8892802b 0x239c0b280e51a82 0x6b4298406b833e) (w 0x239c4ff84ed0ada 0xe64035803f002a 0x61446f88dd11ea 0x14ac56b840b0b92))) (q (q (w 0x3c5d280110932 0x4447488710006 0x2640778164802b 0x5406880f311ce) (w 0x23d446e88df11d2 0x21c424c8ba50a56 0x560088003001e 0x237c77c816311cd)) (q (w 0x126429588f511ba 0xc00784cd10a2 0x40d400880150216 0x12642958004802b) (w 0x237400788df0006 0x5600a806b8022 0x1cc099806713fd 0x20447bc801d11ea)))) (q (q (q (w 0x3c46f8003004a 0x442e388ef11ba 0x1ac00880fb002a 0x214422380c08007) (w 0x56266810b1696 0xe00880970005 0xc6200ec1110119 0x14ac0ae4025999e)) (q (w 0x6400140678b96 0x166c58a8a8e80d7 0x27741e4406d8992 0x1b46c486910b2e) (w 0x1a6400784c9095e 0x176c2ee8a6880db 0x16aa039c2cf0576 0x27cc3fd8081866a))) (q (q (w 0x1f943ef84b9096e 0x1542044c65d08fa 0x266c501833d0166 0x1fe041814b00fe) (w 0x1ec43fc83930101 0x17c410c807f0103 0xe941d180890be6 0x23e6d684c88107)) (q (w 0x18a023c5c7008d 0x3c46f40638bee 0xfbc02540998022 0x140418e404b88ca) (w 0x1324036804b1126 0x352c00884af013e 0x2cac124404b80d6 0x23d467084ab1716))))) (q (q (q (q (w 0x27c4738d4b0096 0x23a44788f13059e 0x1ac001801111ba 0x23d2025cf790132) (w 0x23c4477838100b2 0x237c46e88eb11d2 0x3de40018011001e 0x72025c04b0b8e)) (q (w 0xc8200ec04b018a 0xd40474025804a 0x9608880250e4e 0x2144419819b1825) (w 0x132202cc1d903ba 0x12ec4d988511832 0x23a40d580591022 0x31c393405991e2))) (q (q (w 0x38ac02c40138026 0x32c01a801311ce 0x23d40628025001a 0x3aa447782cf0702) (w 0x237447588e911e2 0x1ac008800f11be 0x36001801d0096 0x4940ba80c911cd)) (q (w 0x2e94068401391ea 0xa840098f131ef2 0x237400788df0006 0x2a4c3f840138022) (w 0x192c1848095198e 0x239c2b681af1ef2 0x23d41cc88ef0116 0x3de4595401d8222)))) (q (q (q (w 0x4446a5801d1126 0x21440aa802c803b 0x159c2bb88e7198e 0x19c620817500c6) (w 0xa8447a801d1e26 0x237c46e88e90026 0xc24c8011001e 0x2e2a006c00d00d6)) (q (w 0x352c595824902e6 0x340358f130d2e 0x18457540139ef2 0x23bc16781b31e26) (w 0x3c46f88dd11e2 0x4c7bc80030022 0x239c00a88f48027 0x2374789809f0a56))) (q (q (w 0x1264008800f11be 0x4e7bc8013001a 0x5c0294015818a 0x2d409e81410486) (w 0x3aa44778a910e7a 0x214404682cf072e 0x237444888f10216 0xc008800f11be)) (q (w 0x3400981110baa 0x46439c4003802a 0x141c00a88310816 0x2b0c00184cd0bee) (w 0x4404b800d0026 0x21c401d88e88007 0xc008800f11be 0x15401e8070801b)))))))) (q (q (q (q (q (q (q (w 0x3c46f887111d2 0x3600680030022 0x65c0524013a06a 0x1c4288ef311ce) (w 0x14e4274807d1022 0x4400188e311ba 0x17f420d8444802b 0x53200bc7350f96)) (q (w 0x38200ec00f032e 0x2f5460c81991572 0xe441cb835910a2 0xaea012cec3138e) (w 0x151428e800104ca 0x377c23c83110a86 0x294c4f98aaf0cc2 0x239c012876b0eda))) (q (q (w 0x20cc0178017003a 0x41408081a70352 0x26ac39a86c9002a 0x237435680371406) (w 0x2244167800311c6 0x3c46f8f790c16 0x30f444940018022 0x17bc47389a90bda)) (q (w 0x447a909b19c2 0x3de439a82cf11ba 0x237c4788003164e 0x440068013001e) (w 0x159c33f8bf28003 0xe5c4fc88e70c96 0x204400388512012 0x475488ef00fa)))) (q (q (q (w 0x237435680371362 0xb3c471800d1122 0x237c0018013164e 0x154c00888f1001e) (w 0x23d2000c01111d2 0xb3c4738ce10242 0x23744718b27013e 0xc008800f11be)) (q (w 0x5678980130002 0x3384477805f11cd 0x2c9c09088f50702 0x4446e88eb11c6) (w 0x54000800d0006 0x23c40098099059e 0x600888e90022 0x3de4006c01100e1))) (q (q (w 0x1a5c03b825e8027 0x5e4088f13002b 0x4443888e300f6 0x4c7bc80030002) (w 0x18bc12e875e803b 0x7681a801c804b 0xb647686ad00e1 0x1ab4009807d002d)) (q (w 0x400888e311da 0x360a009c01d0006 0x54c0054015802a 0x2e357803f001e) (w 0x29456884d50b69 0xa540814017985e 0x19ec3fd86cd06c6 0x7ec02b871b06c2))))) (q (q (q (q (w 0x5c0728b3105ee 0x1ee4419800b11ea 0xe5c00188e311d6 0x214409c800f11be) (w 0x4446e88710216 0x2e30586af007e 0x1da46e786a318e9 0x21447a8a170b6a)) (q (w 0x3c00588e710de 0x44085885111ba 0x1aaa005c6af007e 0x2b4408485b509aa) (w 0xfca00bc7b9002e 0x16e46e78e790d46 0x23d41668a170b6a 0x30b400b88e7010a))) (q (q (w 0x2c2e5816d0306 0xc00786af007e 0x42c42888dd0026 0x1452005c0110002) (w 0x58450a87b906ea 0x17140a88123015e 0x5ec02d817c802f 0xdf438085c3015a)) (q (w 0xd843898a090432 0x9a4137871b06c6 0x20cc2e68b3105ee 0x27c3dc803f01da) (w 0x237c1cb88eb1122 0x42c4288139001e 0x76008881111ba 0x1cec47a8207029d)))) (q (q (q (w 0x175429486b909a6 0x3d2017c10b10a2 0x239c017803f02fe 0x2c00b88ef003a) (w 0x21c4428807b1022 0x44007810b11c6 0x6400980010006 0x2c00888f08017)) (q (w 0xe3200bd0350017 0x347a00ec1e10506 0x426a017c0030022 0x26a42f788df059e) (w 0x1e642de85b90956 0x2c008800f03c2 0x5c01780170002 0x12ac16782b2802f))) (q (q (w 0x3c7c2de875b0d36 0x784001800f09a6 0x7409181ed206a 0x4c00080170016) (w 0x23c40059035005e 0x1c2000c04d0022 0x3c02a88e90076 0x2e04c80030022)) (q (w 0x1ab4789800d0125 0x4001801111da 0x2e00888710016 0x472006c01111b9) (w 0x140008011001e 0x4008800d0132 0x4404b800b0032 0x36fa005d035000b)))))) (q (q (q (q (q (w 0xc471803f000e 0x6ec214400d8022 0x27542f5844d0db2 0x9d406f85cb0c32) (w 0x17dc0018bf7024e 0x43f98b890686 0x114357800c8027 0x3600580050002)) (q (w 0xa6412a812b11e9 0xfc39a80130156 0x2e241ac86950d5e 0x237442883970fe6) (w 0x17dc008800f11be 0x2c00680050002 0x40d2006c04d1ef2 0x4947894013805e))) (q (q (w 0x3481a8011013e 0x200bc001000a 0x2d1200cc00d0e4a 0x2c1c2b18811089e) (w 0x23d4620856700fa 0x5c78985f70032 0x1404f8155206a 0x3c46f800d0002)) (q (w 0xc471809711ba 0x340a00cc01111d2 0x140008029000e 0x237400788df001a) (w 0x239c474800311c6 0x1e00580110032 0x17dc0ba8a3911e9 0x6447380071e26)))) (q (q (q (w 0x3c46f800d0002 0x44474809711ba 0x660068034800f 0x164c00c802111e9) (w 0x3c46f8001002e 0x2144474809711ba 0x12200bc011000e 0x32642d682c70956)) (q (w 0xc243a087670f66 0xa447a81af0fb6 0x400181691e26 0x3c46f8397001a) (w 0x50c474856f012e 0x214446e801711ce 0x40d200cc011000e 0x23bc225812f1d52))) (q (q (w 0x214400b88e70032 0x237c00288e9000e 0xc47188dd001e 0x7400940078022) (w 0x35a009c005000e 0x1c00680030246 0x3c4a006c0130002 0x5e57a88310536)) (q (w 0x3aa40488567101d 0x23bc225800b005e 0x4c4738143001a 0x1c0228851072e) (w 0x3c46f88dd11c6 0x1400080030022 0xe04785188003 0x2002c3770001))))) (q (q (q (q (w 0x1e0c000400784fa 0x360b580008017 0xc5a007c15f0001 0x8bc0004011800a) (w 0x661eb80008027 0x200ec3cf0001 0xedc0004021863e 0xde48c8000805f)) (q (w 0x201dcba90001 0x267c000403d9322 0x1167398000807f 0x2024cad50001) (w 0x1914000404b954a 0x14e2f48000809b 0x2020c0050081 0x18cc00040559faa))) (q (q (w 0x16002801a80af 0x200dc3b30001 0x254400040599b62 0x17e198800080b7) (w 0xf92000c4a30001 0x42c42888f5074e 0x146cb406191be 0x4a002c027144a)) (q (w 0x44439b40639b3a 0x3de400986b119aa 0x1ae66a801280cf 0x1b616783a7115d) (w 0x152038c8d90631 0x3edc009405588ca 0x3c0948c8880f7 0x15dc1d3870e80fb)))) (q (q (q (w 0x4c011815c810b 0x19e00c80668047 0x1714144805b0211 0x344c013408d87f2) (w 0x19c0468013011f 0x29ac2fe8300811b 0x2d5a048cb7f032a 0x2d6a046c013011a)) (q (w 0x19c01a40978002 0x23c0338186806b 0x15c2ec40998026 0x26a02bcac90fa2) (w 0x12dc02b89ed066a 0x69456587730266 0x266c3fd8a5313e6 0x1d943b3876b0eda))) (q (q (w 0x17c45b8fb31186 0x18c2d380670026 0x25044a3893b127a 0x238c41c80eb011a) (w 0x17dc17c80aa8137 0x1e440c809b01f2 0x26403380130002 0x26604b8013011e)) (q (w 0x19c009802902cd 0x17c4e08b708053 0xa4204dc01307e2 0x15e27e8057001a) (w 0x153c2a280b70691 0x2394344896f207a 0x27cc083805710fa 0xf9c3b2876d1406))))))) (q (q (q (q (q (q (w 0x222c04d80f9058e 0x19c35a88830052 0x21e444085a7011a 0x18c438835f10fe) (w 0x2645118099105a 0x135427a83aa8053 0x20642da8dcf09b6 0x2d6c018807900ee)) (q (w 0xa400980670002 0x2aba02bc013011e 0x5c1f8805f1382 0x1dc44585b50956) (w 0x1ad4441803109a6 0xd7c00980671446 0x288a00bc871105a 0x15c43a80170012))) (q (q (w 0x2600c808d0052 0x5e03388990991 0x35a420285ff13c9 0x171401e800710ba) (w 0x15e03380928053 0x18e033811100b9 0x19c03182eb0e4d 0x2acc25340638012)) (q (w 0x4da046c173094a 0x3da420b8c530176 0x171451b884300b2 0x982047c0670026) (w 0x16400587ef084a 0x1714047804900aa 0x18c789404980ce 0x2415080090092)))) (q (q (q (w 0x15608880088093 0x1c451487c306e9 0x241d7804900ce 0x1662e282de8093) (w 0x18e3d087b71359 0x2c942b38a5f0101 0xfc10785c111b6 0x18c25584b914c2)) (q (w 0x2144408807d088e 0x66c315832f0b3e 0x23a447788f5059e 0xb5c475883311e2) (w 0x4c03380590116 0x12402a8a211446 0x274440a403f8012 0x21d444d842500f2))) (q (q (w 0x18ac7e0806c80c7 0x23bc47a889310a2 0x4c35b88f10216 0x2b0c568804b00c6) (w 0x4c0458059007e 0x2402a80270092 0x12402a800500ce 0x13445a2807c807f)) (q (w 0x1e408b881110a2 0x289441988e90336 0x1fcc1ac80270d6e 0x4c09285f70222) (w 0x17dc021404b80ce 0x10e0338013024a 0x2884021804b1445 0x2401f80490222))))) (q (q (q (q (w 0x1240048111000a 0x403c4de8f12807f 0x19c0248461006e 0xde01f80090116) (w 0x19c27e805b1b99 0xfc01b85c71e26 0x10e03381bc806f 0x240338037008e)) (q (w 0x42e201bc03f0092 0xbac04a4047807e 0x12e4d2858b09ea 0x4c35a80791042) (w 0x12c408405580ce 0x154033801300f2 0x3e4c025c03f0012 0xd5c10a801080b3))) (q (q (w 0x1f2421a82450bea 0x2b2c82c81470e8e 0x1d2c52981a5067a 0x22b43b2876b1336) (w 0x3ac35a835f1186 0x18ac00982cf00ce 0xe8c2a6870e8023 0x175c2f98219164a)) (q (w 0xcf4039905904ce 0x26ac52f8a53034a 0x18ac3b2876b1336 0x1fc2f8808080c7) (w 0x23a410c856d0112 0x1841b18361074a 0x19c03183e707ca 0x22443158013059e)))) (q (q (q (w 0x15cc55f406191d6 0x1e40d183a3097a 0x11d423b87970986 0x17c42eb85f3047a) (w 0x1cc565905904da 0x280c52f87fb14a6 0x1d943b3876b1356 0x3a431582cf07ce)) (q (w 0x175c82c406381ce 0x26ac3e787dd0c22 0xd8423b80730e7e 0x3a4073806306c6) (w 0x224447588ed00c2 0x3e94864862b0022 0x2424c82cb1c46 0x17c02c8d230026))) (q (q (w 0xfc02480471e26 0x151c75a4011806e 0x21142a38cf8806f 0xda023c067007a) (w 0x1542e3803d108a 0x1ad403c829d18c2 0x11a01bc0670026 0x171c023cb0918c2)) (q (w 0x4400980370096 0xfc6918009007e 0x64051803f1e26 0x69405f8c588013) (w 0x5cc44640118ada 0x13f458783aa806f 0x2200fc067003e 0x5840484009803a)))))) (q (q (q (q (q (w 0xfe03385c50026 0x2a3c00d86431455 0x2403387570f86 0x33c022812c8037) (w 0x19c00489fb09fa 0x29aa022c03f1e26 0x2fdc205900f08be 0x2442783f900b6)) (q (w 0x652024c0670b8a 0xa45bf8d7f0302 0x1f8434d80490026 0xa60338adf0b8a) (w 0x31146d980cd0815 0x17143f0869b0052 0x1872014c067008a 0x348a00dc0670036))) (q (q (w 0x11f2024c029012e 0x12e2b682cf132e 0x388c35a90c91236 0x3f422b805f0026) (w 0x64c4d2881e80ab 0x432402588de80b3 0x11402c80551c46 0x17bc02f801b0026)) (q (w 0x13425f83730d8a 0x1a5c07e84570eae 0xa4004804900ce 0x11400d80051f26) (w 0x19c09280128053 0x1260148097008b 0x3f4232800b0129 0x18fc781862501ee)))) (q (q (q (w 0x1e0338009000e 0x3c4c45c87570d8e 0x11400480670092 0xa40228d230052) (w 0x19c01f81228053 0x1a5c01b8d82807f 0x1ee401f80670026 0x360a01bc0290012)) (q (w 0x1ee400980370086 0x5201bc0290012 0x1a5c046801300ce 0x39a200ac03f00ce) (w 0x15c6e5804f000e 0x5419d86ff1172 0x6c01f80670eae 0xdc00d80050012))) (q (q (w 0x3fc00440078052 0x364003401580ce 0x1ec0888a20800f 0x7c00680388037) (w 0x19c00489fb019e 0x19c1bd8178801b 0x6c85c401f801e 0x3eb438789468037)) (q (w 0x17c0008941129e 0xd4000c0130222 0x44449d402985ae 0xde0bb8087004e) (w 0xb5a014c0130052 0xb5a006c029001a 0x1462006c00d003e 0xa62e38067021a))))) (q (q (q (q (w 0x55c01d84850b45 0x13f406786370016 0x19c0b0800913f6 0x3401485c71e26) (w 0x2c3c07e8b488017 0x171c0b0801309fa 0x2c0078f1300ce 0x2e003801b001a)) (q (w 0x4c03c81451021 0x21c471800900ce 0x23d4009808510a2 0x3647788f1006a) (w 0x3e2bb83a710d9 0x2ddc02882f91cd1 0x19c2fb81710046 0x8e584801b8012))) (q (q (w 0x4c46f800d006a 0x1c00588e9005a 0x146c58e82d68017 0x28e42fe840b1082) (w 0x262c0178a2b0922 0x1c434c8f570f4a 0x4a006c0670012 0xa60058005031e)) (q (w 0x1c00680010009 0x25ac387896c8003 0x295c00089711226 0x2c00680290026) (w 0xe4433b4001800e 0x227c037870f1032 0x27b402989391282 0x234403b87bf010e)))) (q (q (q (w 0x24088801500be 0x34002801300ce 0xa40008037000e 0x2c0038013001a) (w 0x46c7ab8b388003 0x17dc0b886990066 0x360a006c00900ce 0x444418816f089e)) (q (w 0x3400280670026 0xaf2000c00b0002 0x1464010800300ba 0x922001c06713ae) (w 0x274151802b00ca 0x44099813b0142 0x4c033805f002a 0x36034800903ca))) (q (q (w 0x271c27481a317a5 0x3407283510a72 0x1c3c07e89c30722 0x15b45ad897310c2) (w 0x21c35a862b010a 0x337486480751c46 0x17c42282cf0596 0xc85c801300ce)) (q (w 0x171c00180050b8e 0x36003800b0002 0x19c01e811b151d 0x1e42a3829c8023) (w 0x211435a8eb50026 0x19c01e80091172 0x1c00085c7001a 0x171c0068011000a))))))))) (q (q (q (q (w 0x600580070002 0xd642f78e09138d 0x1a4431481311472 0x3d5c3d2802f1456) (w 0x19c00480710d32 0x3600988f1059e 0x3b4c002811111c5 0x3447a856d0c56)) (q (w 0x23bc47388df11e2 0x28e2006c013000e 0x342fb802300ce 0x1c3a006c013000e) (w 0x23d42b6862b0106 0x19c4788003059e 0x4c47388eb1122 0x11c035401191da))) (q (q (w 0x342e380111e26 0x446f88e911de 0x600380130016 0x4c0b381111445) (w 0x3b4a005c00100ce 0x44400f88791c1a 0xfc40428a231096 0x4c443800b1116)) (q (w 0x4442887f10ea 0x7c511400b800e 0x21e40888004801b 0x3443e8e0d0082) (w 0x3c425801b1016 0x21ac00587251116 0x221443f887500ce 0x21c43ea80070002)))) (q (q (q (w 0x134a000c0d90002 0x19c264400b80ce 0x3e0888d82801b 0x2c00040118026) (w 0x342be80028017 0x1c00585c7002e 0x1adc58440038002 0x4c01887b9004e)) (q (w 0x1e000800900ce 0x19c0f9872f0009 0x2e00080090006 0x1c00280070022) (w 0x1ee400540038006 0xc28780010012 0x3c51140038026 0x1f540098009004a))) (w 0x364000800310e2 0x1d0032 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h59 h91 h95 h97 h108 h114 h124
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),(R u124 Z2690 124)⟩,⟨⟨(R u7 Z315 7),Z3973,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1063,(R u34 Z1923 34),(R u59 Z2928 59)⟩,⟨⟨Z545,Z4056,Z545,Z545⟩,Z1231,Z2106,Z3378⟩,⟨⟨Z701,Z4155,Z701,Z701⟩,(R (R Z1473 u31 31) u61 61),Z2361,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3912,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),Z1789,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z403 u71 71),Z3995,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1100,(R (R Z2005 u111 111) u119 119),Z2998⟩,⟨⟨Z594,Z4076,Z594,Z594⟩,(R Z1282 u91 91),(R u98 Z2160 98),Z3465⟩,⟨Z724,Z1510,Z2380,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3934,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z971 18),(R u98 Z1838 98),Z2787⟩,⟨⟨(R u65 Z440 65),(R Z4017 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u95 Z1160 95),Z2039,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z626,Z4109,Z626,Z626⟩,(R u82 Z1328 82),Z2230,Z3540⟩,⟨Z787,Z1541,Z2488,Z3773⟩⟩,⟨⟨⟨Z277,Z3955,Z277,Z277⟩,Z1021,Z1892,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z509 u66 66),(R Z4036 u91 91),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1211,Z2058,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z656,Z4129,Z656,Z656⟩,Z1406,(R (R Z2325 u111 111) u125 125),Z3604⟩,⟨Z812,(R (R Z1628 u31 31) u64 64),Z2624,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R Z2696 u114 114)⟩,⟨⟨(R u7 Z323 7),Z3978,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1070,(R u98 Z1938 98),Z2958⟩,⟨⟨(R Z559 u91 91),Z4061,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1235,(R Z2115 u97 97),Z3424⟩,⟨⟨Z706,Z4161,Z706,Z706⟩,Z1478,Z2365,Z3668⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3917,(R Z164 u2 2),(R Z164 u2 2)⟩,Z917,(R Z1794 u97 97),Z2753⟩,⟨⟨(R u1 Z408 1),Z3999,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1113 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3010⟩,⟨⟨Z612,Z4083,Z612,Z612⟩,(R u18 Z1296 18),Z2170,Z3491⟩,⟨(R u95 Z762 95),Z1525,(R (R Z2456 u47 47) u64 64),Z3738⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3939,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z983 18),Z1854,Z2794⟩,⟨⟨(R u65 Z447 65),Z4022,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1186,Z2043,Z3177⟩,⟨⟨Z632,Z4114,Z632,Z632⟩,(R u82 Z1334 82),Z2276,Z3561⟩,⟨Z791,Z1547,(R (R Z2538 u97 97) u114 114),Z3799⟩⟩,⟨⟨⟨Z288,Z3960,Z288,Z288⟩,Z1032,(R Z1899 u97 97),Z2904⟩,⟨⟨Z517,(R Z4041 u91 91),Z517,Z517⟩,Z1215,Z2064,Z3319⟩,⟨⟨Z663,Z4135,Z663,Z663⟩,(R u124 Z1433 124),Z2330,Z3616⟩,⟨Z816,(R u95 Z1633 95),(R Z2644 u123 123),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3901 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z886 18),Z1764,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u7 Z362 7),(R Z3983 u91 91),(R u7 Z362 7),(R u7 Z362 7)⟩,(R u18 Z1077 18),(R u98 Z1948 98),(R Z2962 u123 123)⟩,⟨⟨(R Z564 u91 91),Z4067,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1248,(R u34 Z2128 34),Z3451⟩,⟨Z716,Z1500,Z2370,Z3684⟩⟩,⟨⟨⟨Z176,Z3922,Z176,Z176⟩,Z941,(R u34 Z1801 34),Z2762⟩,⟨⟨(R u1 Z420 1),Z4007,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1120 82),Z2019,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z617 u108 108),Z4095,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u18 Z1303 18),(R Z2192 u47 47),Z3498⟩,⟨Z779,Z1532,(R Z2461 u64 64),Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3944 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z999 82),Z1875,(R Z2801 u114 114)⟩,⟨⟨Z455,Z4026,Z455,Z455⟩,Z1192,Z2047,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z645,Z4119,Z645,Z645⟩,(R u59 Z1351 59),(R (R Z2299 u47 47) u61 61),Z3579⟩,⟨Z795,(R u127 (R u95 Z1588 95) 127),(R u34 (R u18 Z2560 18) 34),Z3806⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3964 u91 91),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1044,(R Z1904 u97 97),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z524,(R Z4046 u91 91),Z524,Z524⟩,Z1223,Z2088,Z3327⟩,⟨⟨Z667,Z4140,Z667,Z667⟩,(R u124 Z1439 124),Z2339,Z3620⟩,⟨Z820,(R u95 Z1640 95),Z2653,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 (R Z900 u2 2) 18),Z1779,Z2733⟩,⟨⟨Z398,Z3987,Z398,Z398⟩,(R u18 Z1088 18),Z1958,(R u124 Z2992 124)⟩,⟨⟨Z586,Z4071,Z586,Z586⟩,Z1267,(R u34 Z2137 34),Z3460⟩,⟨Z720,Z1504,Z2376,Z3697⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3928,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z964 u91 91),(R u98 Z1826 98),Z2778⟩,⟨⟨(R u1 Z426 1),Z4011,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u7 Z1135 7),Z2028,(R (R u59 Z3042 59) u60 60)⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,(R u82 Z1319 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3525⟩,⟨Z783,Z1536,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3949,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1009 82),Z1882,Z2859⟩,⟨⟨Z486,Z4031,Z486,Z486⟩,Z1199,Z2054,Z3223⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,Z1394,Z2309,Z3594⟩,⟨Z805,(R u127 (R u95 Z1599 95) 127),(R u59 Z2602 59),Z3816⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3969,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1053,(R u34 Z1911 34),(R u59 Z2915 59)⟩,⟨⟨Z536,Z4051,Z536,Z536⟩,Z1227,Z2096,Z3337⟩,⟨⟨Z671,Z4147,Z671,Z671⟩,Z1455,Z2356,Z3637⟩,⟨Z824,(R u34 (R u1 Z1663 1) 34),Z2679,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R u124 Z2691 124)⟩,⟨⟨(R u7 Z317 7),Z3975,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1064,(R u98 Z1932 98),Z2946⟩,⟨⟨Z547,Z4057,Z547,Z547⟩,Z1232,Z2109,Z3385⟩,⟨⟨Z702,Z4157,Z702,Z702⟩,(R u95 Z1474 95),Z2362,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3913,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),Z1790,(R Z2749 u119 119)⟩,⟨⟨(R Z404 u71 71),Z3996,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1103 82),(R (R Z2006 u71 71) u111 111),(R u124 Z3003 124)⟩,⟨⟨Z597,Z4078,Z597,Z597⟩,Z1286,(R u98 Z2161 98),Z3467⟩,⟨(R u7 Z735 7),Z1513,Z2381,Z3730⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3935,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z972 18),(R u98 Z1841 98),Z2788⟩,⟨⟨(R u65 Z441 65),Z4018,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1166 95),Z2040,(R u124 (R (R Z3121 u108 108) u123 123) 124)⟩,⟨⟨Z628,Z4110,Z628,Z628⟩,(R u82 Z1329 82),Z2236,Z3543⟩,⟨Z788,Z1542,Z2512,Z3774⟩⟩,⟨⟨⟨Z281,Z3956,Z281,Z281⟩,Z1023,Z1893,Z2897⟩,⟨⟨(R Z510 u66 66),(R Z4038 u91 91),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1212,Z2059,(R Z3229 u128 128)⟩,⟨⟨Z657,Z4130,Z657,Z657⟩,Z1411,(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z813,(R (R Z1629 u31 31) u64 64),Z2630,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z862 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700⟩,⟨⟨Z353,Z3980,Z353,Z353⟩,Z1072,(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z561 u91 91),Z4062,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1236,(R Z2116 u97 97),Z3434⟩,⟨⟨Z713,Z4162,Z713,Z713⟩,(R u95 Z1484 95),Z2367,Z3670⟩⟩,⟨⟨⟨Z172,Z3918,Z172,Z172⟩,Z922,(R Z1795 u97 97),Z2755⟩,⟨⟨(R u1 Z411 1),Z4000,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1114 82),Z2011,(R Z3016 u114 114)⟩,⟨⟨(R Z613 u108 108),Z4085,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u18 Z1297 18),(R u59 Z2173 59),Z3493⟩,⟨(R (R Z772 u71 71) u111 111),Z1526,(R (R Z2458 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3940,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z985 18),Z1866,Z2795⟩,⟨⟨(R u65 Z449 65),Z4023,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1189,Z2044,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,Z1337,Z2283,Z3572⟩,⟨Z792,Z1548,(R (R Z2539 u97 97) u114 114),Z3800⟩⟩,⟨⟨⟨Z289,Z3961,Z289,Z289⟩,Z1038,(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z518,(R Z4042 u91 91),Z518,Z518⟩,Z1217,Z2070,Z3321⟩,⟨⟨Z664,Z4136,Z664,Z664⟩,(R u124 Z1436 124),Z2331,Z3617⟩,⟨Z817,(R u95 Z1634 95),(R (R Z2645 u119 119) u123 123),Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3902,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z890 18),Z1770,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z391,(R Z3984 u91 91),Z391,Z391⟩,(R u18 Z1082 18),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z565,Z4068,Z565,Z565⟩,Z1254,(R u34 Z2131 34),Z3452⟩,⟨Z717,Z1501,Z2371,Z3688⟩⟩,⟨⟨⟨Z184,(R Z3923 u91 91),Z184,Z184⟩,Z950,(R u34 Z1810 34),Z2767⟩,⟨⟨(R u1 Z421 1),Z4008,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1121 82),Z2020,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,(R u18 Z1305 18),Z2211,Z3505⟩,⟨Z780,Z1533,Z2476,Z3759⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3945,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1000 82),Z1877,(R Z2802 u114 114)⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,Z1196,Z2051,Z3220⟩,⟨⟨Z646,Z4120,Z646,Z646⟩,(R u59 Z1356 59),(R (R Z2300 u47 47) u61 61),Z3582⟩,⟨Z796,(R u127 (R u95 Z1589 95) 127),(R u34 (R u18 Z2561 18) 34),Z3808⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3965,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1046,Z1905,(R Z2911 u128 128)⟩,⟨⟨Z525,(R Z4047 u91 91),Z525,Z525⟩,Z1224,Z2091,Z3328⟩,⟨⟨Z668,Z4141,Z668,Z668⟩,(R u124 Z1440 124),Z2341,Z3632⟩,⟨Z821,Z1644,Z2654,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3907,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z901 82),Z1780,Z2736⟩,⟨⟨(R Z400 u71 71),Z3988,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u18 Z1089 18),(R u7 Z1962 7),(R u124 Z2994 124)⟩,⟨⟨Z588,Z4073,Z588,Z588⟩,Z1268,(R u98 Z2148 98),Z3462⟩,⟨Z721,Z1506,Z2377,Z3703⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3929,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z967 u91 91),(R u98 Z1828 98),Z2781⟩,⟨⟨Z429,Z4012,Z429,Z429⟩,(R (R Z1151 u31 31) u55 55),Z2031,(R u124 Z3112 124)⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,(R u82 Z1322 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3527⟩,⟨Z784,Z1538,(R (R Z2485 u111 111) u128 128),Z3764⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3950,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1010 82),Z1886,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z489,Z4033,Z489,Z489⟩,Z1200,Z2055,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z652,Z4125,Z652,Z652⟩,Z1395,Z2311,Z3595⟩,⟨Z807,(R u95 (R Z1600 u91 91) 95),(R u59 Z2603 59),Z3823⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3970,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1057,(R u34 Z1917 34),(R u59 Z2916 59)⟩,⟨⟨Z539,Z4053,Z539,Z539⟩,Z1228,Z2100,Z3339⟩,⟨⟨Z692,Z4151,Z692,Z692⟩,(R (R Z1469 u31 31) u61 61),Z2357,Z3639⟩,⟨Z826,(R u34 (R u1 Z1666 1) 34),Z2680,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3881,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2692⟩,⟨⟨(R u7 Z318 7),Z3976,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1065,(R u98 Z1936 98),Z2947⟩,⟨⟨Z551,Z4059,Z551,Z551⟩,Z1233,(R Z2112 u97 97),Z3405⟩,⟨⟨Z703,Z4158,Z703,Z703⟩,(R u95 Z1475 95),Z2363,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3914,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z910 82),Z1791,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z405,Z3997,Z405,Z405⟩,(R u82 Z1107 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u124 Z3004 124)⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,Z1288,(R u98 Z2163 98),Z3488⟩,⟨(R (R Z747 u31 31) u47 47),Z1515,Z2435,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3936,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z974 18),(R Z1850 u108 108),Z2789⟩,⟨⟨(R u65 Z443 65),Z4019,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1178 u71 71) u119 119),Z2041,(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z630,Z4111,Z630,Z630⟩,(R u82 Z1331 82),Z2241,Z3553⟩,⟨Z789,Z1545,Z2525,Z3793⟩⟩,⟨⟨⟨Z282,Z3957,Z282,Z282⟩,Z1025,Z1894,Z2898⟩,⟨⟨Z512,(R Z4039 u91 91),Z512,Z512⟩,Z1213,Z2060,Z3317⟩,⟨⟨Z658,Z4132,Z658,Z658⟩,(R Z1418 u60 60),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z814,(R (R Z1630 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3899,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),Z1746,Z2710⟩,⟨⟨(R u7 Z356 7),Z3981,(R u7 Z356 7),(R u7 Z356 7)⟩,Z1074,(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z562 u91 91),Z4064,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1242,(R u34 Z2119 34),Z3439⟩,⟨⟨Z714,Z4164,Z714,Z714⟩,(R u95 Z1485 95),Z2368,Z3680⟩⟩,⟨⟨⟨Z174,Z3919,Z174,Z174⟩,Z934,(R Z1796 u97 97),Z2756⟩,⟨⟨(R u1 Z414 1),Z4005,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1115 82),Z2013,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R Z614 u108 108),Z4091,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u18 Z1299 18),(R u59 Z2180 59),Z3495⟩,⟨Z777,Z1528,(R (R Z2459 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3942,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z997 82),Z1867,Z2799⟩,⟨⟨(R u65 Z450 65),Z4024,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1190,Z2045,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z634,Z4116,Z634,Z634⟩,(R u59 Z1345 59),Z2285,Z3574⟩,⟨Z793,Z1551,(R u34 (R u18 Z2551 18) 34),Z3801⟩⟩,⟨⟨⟨Z293,Z3962,Z293,Z293⟩,Z1039,(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z519,(R Z4044 u91 91),Z519,Z519⟩,Z1218,Z2076,Z3323⟩,⟨⟨Z665,Z4137,Z665,Z665⟩,Z1437,Z2332,Z3618⟩,⟨Z818,(R u95 Z1637 95),(R (R Z2646 u119 119) u123 123),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3903,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z891 18),Z1777,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z392,Z3985,Z392,Z392⟩,(R u18 Z1083 18),(R u98 Z1950 98),Z2965⟩,⟨⟨Z575,Z4069,Z575,Z575⟩,Z1259,(R u34 Z2132 34),Z3456⟩,⟨Z718,Z1502,Z2374,Z3690⟩⟩,⟨⟨⟨Z185,Z3924,Z185,Z185⟩,Z953,(R u34 Z1811 34),Z2768⟩,⟨⟨(R u1 Z423 1),Z4009,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1126,Z2021,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z619,Z4101,Z619,Z619⟩,(R u18 Z1306 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3521⟩,⟨Z781,Z1534,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3946,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1007 82),Z1880,(R Z2804 u114 114)⟩,⟨⟨Z462,Z4029,Z462,Z462⟩,Z1197,Z2052,Z3221⟩,⟨⟨Z648,Z4121,Z648,Z648⟩,(R u59 Z1357 59),(R (R Z2302 u47 47) u61 61),Z3589⟩,⟨Z797,(R u127 (R u95 Z1594 95) 127),Z2594,Z3809⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3966,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1051,(R u34 Z1906 34),Z2912⟩,⟨⟨Z529,(R Z4049 u91 91),Z529,Z529⟩,Z1225,Z2093,Z3333⟩,⟨⟨Z669,Z4143,Z669,Z669⟩,(R Z1441 u91 91),Z2343,Z3633⟩,⟨Z822,Z1649,(R Z2671 u60 60),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3908,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z902 82),Z1781,Z2745⟩,⟨⟨(R Z401 u71 71),Z3993,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u18 Z1094 18),(R (R Z1979 u47 47) u55 55),(R u124 Z2995 124)⟩,⟨⟨Z592,Z4074,Z592,Z592⟩,Z1271,(R u98 Z2151 98),Z3463⟩,⟨Z722,Z1507,Z2378,Z3704⟩⟩,⟨⟨⟨Z194,Z3930,Z194,Z194⟩,(R Z969 u91 91),(R u98 Z1829 98),Z2782⟩,⟨⟨(R u65 Z434 65),Z4015,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1156,Z2033,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128)⟩,⟨⟨Z624,Z4106,Z624,Z624⟩,(R u82 Z1323 82),Z2224,Z3536⟩,⟨Z785,Z1539,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3765⟩⟩,⟨⟨⟨Z275,Z3951,Z275,Z275⟩,(R u82 Z1011 82),Z1887,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z497,(R Z4034 u91 91),Z497,Z497⟩,Z1202,Z2056,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z653,Z4127,Z653,Z653⟩,Z1399,(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z808,Z1606,(R u59 Z2609 59),Z3826⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3971,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1058,(R u34 Z1918 34),Z2922⟩,⟨⟨Z542,Z4054,Z542,Z542⟩,Z1229,Z2102,Z3341⟩,⟨⟨Z694,Z4153,Z694,Z694⟩,(R (R Z1470 u31 31) u61 61),Z2358,Z3641⟩,⟨Z827,(R u34 (R u1 Z1668 1) 34),(R u124 Z2681 124),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3895,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R u124 Z2693 124)⟩,⟨⟨(R u7 Z320 7),Z3977,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1069,(R u98 Z1937 98),Z2948⟩,⟨⟨Z556,Z4060,Z556,Z556⟩,Z1234,(R Z2114 u97 97),Z3417⟩,⟨⟨Z704,Z4159,Z704,Z704⟩,(R u95 Z1476 95),Z2364,Z3665⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3915,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1792,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,(R u82 Z1109 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u124 Z3007 124)⟩,⟨⟨Z605,Z4081,Z605,Z605⟩,(R u18 Z1290 18),(R Z2166 u108 108),Z3489⟩,⟨(R u95 Z756 95),Z1516,Z2453,Z3735⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3937,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z981 18),Z1852,Z2793⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,Z2042,(R (R u124 (R Z3123 u108 108) 124) u128 128)⟩,⟨⟨Z631,Z4113,Z631,Z631⟩,(R u82 Z1332 82),(R Z2247 u60 60),Z3560⟩,⟨Z790,Z1546,(R (R Z2537 u97 97) u114 114),Z3794⟩⟩,⟨⟨⟨Z287,Z3958,Z287,Z287⟩,Z1027,Z1898,Z2901⟩,⟨⟨Z513,(R Z4040 u91 91),Z513,Z513⟩,Z1214,Z2063,Z3318⟩,⟨⟨Z659,Z4133,Z659,Z659⟩,Z1432,Z2329,Z3615⟩,⟨Z815,(R (R Z1631 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3900,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),Z1751,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u7 Z361 7),Z3982,(R u7 Z361 7),(R u7 Z361 7)⟩,Z1076,(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z563 u91 91),Z4065,(R Z563 u91 91),(R Z563 u91 91)⟩,Z1247,(R u34 Z2125 34),Z3445⟩,⟨⟨Z715,Z4166,Z715,Z715⟩,(R Z1498 u125 125),Z2369,Z3682⟩⟩,⟨⟨⟨Z175,Z3921,Z175,Z175⟩,Z935,Z1799,Z2761⟩,⟨⟨(R u1 Z415 1),Z4006,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1119 82),Z2016,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z616 u108 108),Z4093,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u18 Z1302 18),(R u59 Z2186 59),Z3496⟩,⟨Z778,Z1529,(R (R Z2460 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3943,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z998 82),Z1874,(R Z2800 u114 114)⟩,⟨⟨(R u65 Z452 65),Z4025,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1191,Z2046,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z639,Z4118,Z639,Z639⟩,(R u59 Z1350 59),(R (R Z2297 u47 47) u61 61),Z3575⟩,⟨Z794,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2557 18) 34),Z3803⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3963,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1043,(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z522,(R Z4045 u91 91),Z522,Z522⟩,Z1222,Z2083,Z3325⟩,⟨⟨Z666,Z4138,Z666,Z666⟩,(R u124 Z1438 124),Z2333,Z3619⟩,⟨Z819,(R u95 Z1638 95),Z2647,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3904,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z894 18),Z1778,Z2732⟩,⟨⟨Z395,Z3986,Z395,Z395⟩,(R u18 Z1087 18),Z1955,(R Z2989 u60 60)⟩,⟨⟨Z581,Z4070,Z581,Z581⟩,Z1260,(R u34 Z2134 34),Z3458⟩,⟨Z719,Z1503,Z2375,Z3696⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,Z962,(R u34 Z1813 34),Z2776⟩,⟨⟨(R u1 Z424 1),Z4010,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1129,Z2025,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z620,Z4103,Z620,Z620⟩,(R u82 Z1316 82),(R (R Z2218 u108 108) u111 111),Z3524⟩,⟨Z782,Z1535,(R (R Z2483 u108 108) u111 111),Z3762⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3947,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1008 82),Z1881,(R Z2805 u114 114)⟩,⟨⟨(R Z483 u2 2),Z4030,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1198,Z2053,Z3222⟩,⟨⟨Z650,Z4123,Z650,Z650⟩,(R Z1362 u31 31),Z2307,Z3591⟩,⟨Z804,(R u127 (R u95 Z1595 95) 127),(R u59 Z2596 59),Z3813⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3967,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1052,(R u34 Z1910 34),(R u59 Z2914 59)⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,Z1226,Z2094,Z3335⟩,⟨⟨Z670,Z4145,Z670,Z670⟩,Z1447,Z2345,Z3635⟩,⟨Z823,(R Z1658 u128 128),(R u124 Z2678 124),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z903 82),Z1782,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z402 u71 71),Z3994,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1095 18),Z1985,Z2997⟩,⟨⟨Z593,Z4075,Z593,Z593⟩,Z1280,(R u98 Z2152 98),Z3464⟩,⟨Z723,Z1509,Z2379,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3931,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z970,(R u98 Z1837 98),Z2783⟩,⟨⟨(R u65 Z437 65),Z4016,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1157 95),Z2034,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z625,Z4108,Z625,Z625⟩,(R u82 Z1325 82),Z2228,Z3538⟩,⟨Z786,Z1540,(R (R Z2487 u108 108) u128 128),Z3767⟩⟩,⟨⟨⟨Z276,Z3952,Z276,Z276⟩,(R u82 Z1012 82),Z1888,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z498,(R Z4035 u91 91),Z498,Z498⟩,Z1210,Z2057,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z654,Z4128,Z654,Z654⟩,Z1400,(R Z2324 u111 111),Z3602⟩,⟨Z810,Z1620,Z2623,Z3827⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3972,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1059,(R u34 Z1922 34),(R u59 Z2927 59)⟩,⟨⟨Z543,Z4055,Z543,Z543⟩,Z1230,Z2103,Z3359⟩,⟨⟨Z695,Z4154,Z695,Z695⟩,(R (R Z1471 u31 31) u61 61),Z2359,Z3642⟩,⟨Z828,(R u34 (R u1 Z1669 1) 34),(R u124 Z2682 124),Z3877⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
