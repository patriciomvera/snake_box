import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2539022 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 35737416622121) (lf 972895731106496662) (lf 3490139)) (node (lf 3422773267) (lf 66524816023593) (lf 1908965) (lf 9664462864)) (node (lf 1288047087694594062) (lf 15503794375) (lf 64329148424243) (lf 13825064995)) (node (lf 7046832169) (lf 114363102445710) (lf 3490079) (lf 14362001475))) (node (node (lf 2885804043) (lf 92487031301390908245950482) (lf 14564376776) (lf 3211625)) (node (lf 118209782210711) (lf 102816351084699) (lf 127558852821190) (lf 14362001432)) (node (lf 53328528793617) (lf 14564270279) (lf 68727597867093) (lf 11677728814)) (node (lf 58827831861259) (lf 63228026200147) (lf 3277107) (lf 13825409102))) (node (node (lf 25840603750411) (lf 7852236853) (lf 53332555816989) (lf 3424627)) (node (lf 50029859659795) (lf 68723570810909) (lf 13355929156955920744490) (lf 113260167282716)) (node (lf 417827) (lf 128656686547147) (lf 1711436585662906428) (lf 15369420854)) (node (lf 3288702989) (lf 5973385299) (lf 3408193) (lf 133055537627226))) (node (node (lf 82209907429036952849072140) (lf 101167352135846) (lf 1585320401323098192) (lf 3441021)) (node (lf 1286173) (lf 696397) (lf 876591) (lf 10603749406)) (node (lf 10847144907794660253730) (lf 14832771277) (lf 3244303) (lf 133053390143546)) (node (lf 3288719375) (lf 14564368533) (lf 3342667) (lf 983141)))) (node (node (node (lf 1237135) (lf 11215841098488869093392) (lf 53332287348821) (lf 3375457)) (node (lf 117110136348821) (lf 12416614568) (lf 7047274595) (lf 128652524994576)) (node (lf 87971601793174) (lf 15503909063) (lf 1666395090623021106) (lf 15435874339)) (node (lf 11879653543) (lf 53331750412361) (lf 3227941) (lf 15704342595))) (node (node (lf 5033517067) (lf 133603213615283) (lf 1558296054712647706) (lf 3359083)) (node (lf 48929945346057) (lf 102816283967642) (lf 127008761233574) (lf 15435874328)) (node (lf 35736342732817) (lf 15638143177) (lf 134706483601589) (lf 128654538260526)) (node (lf 129205167038635) (lf 102157552558725185994768402) (lf 3408183) (lf 14362124374))) (node (node (lf 10671497359) (lf 12148170901) (lf 68725987057749) (lf 3252619)) (node (lf 50031738707987) (lf 103915929829532) (lf 129758144512202) (lf 10469810204)) (node (lf 434217) (lf 6241755211) (lf 3195139) (lf 12214796342)) (node (lf 11879686315) (lf 6241853525) (lf 3522881) (lf 1876064))) (node (node (lf 114910844690577) (lf 100617260679318) (lf 1859683) (lf 9663873040)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 1648375744579616814) (lf 10603986974)) (node (lf 12282306727) (lf 5436465227) (lf 3277077) (lf 13825065024)) (node (lf 11142049619144025096206) (lf 1761367) (lf 3162451) (lf 128658296356966)))) (node (node (node (lf 1630359) (lf 11879686289) (lf 66526426882121) (lf 3490145)) (node (lf 47830836387863) (lf 32439015923739) (lf 57731273252903) (lf 10469212184)) (node (lf 1318945) (lf 4899528713) (lf 134156727894194) (lf 1015843)) (node (lf 15637815465) (lf 14027448525) (lf 3162407) (lf 117661569302606))) (node (node (lf 9887797121271134789642) (lf 133053390684339) (lf 120960977617098) (lf 3211631)) (node (lf 84628054252200188107194376) (lf 35738222026781) (lf 13282128667113555558440) (lf 1015832)) (node (lf 53328528744465) (lf 50032947060747) (lf 1693419988130267192) (lf 102266795671606)) (node (lf 128654538801323) (lf 133605092925651) (lf 3211577) (lf 133055269191766))) (node (node (lf 113810124972175) (lf 16443220149) (lf 121510733455517) (lf 3449251)) (node (lf 102815008792731) (lf 1441187618913386528) (lf 1941613) (lf 133051376877596)) (node (lf 1876137) (lf 5436448781) (lf 3293443) (lf 113262180548666)) (node (lf 15906250925) (lf 6241820693) (lf 3227973) (lf 983136))) (node (node (lf 7674638256168252850312) (lf 35737953558569) (lf 128658297356515) (lf 95667175669776)) (node (lf 103914386186381) (lf 47834058006599) (lf 1941681) (lf 128653464518686)) (node (lf 127005875364007) (lf 5302214671) (lf 3490073) (lf 827456)) (node (lf 792729753094504590) (lf 1540279456911376406) (lf 3359063) (lf 133056611369066)))) (node (node (node (lf 40133852274697) (lf 63225878454323) (lf 66526963769417) (lf 3228003)) (node (lf 47832446984211) (lf 11584825526706189451290) (lf 128108608643271) (lf 12482723864)) (node (lf 18144022437905) (lf 7047159881) (lf 68727597867123) (lf 11677491246)) (node (lf 1400875) (lf 941365585509941392) (lf 3326251) (lf 15369617486))) (node (node (lf 1171471) (lf 4094107701) (lf 1810525) (lf 3342703)) (node (lf 32437673631771) (lf 68723570860061) (lf 1925227) (lf 100066027552796)) (node (lf 10805821584) (lf 129206509478091) (lf 68727329235005) (lf 117659958689846)) (node (lf 4094009387) (lf 133055269994707) (lf 3506491) (lf 14630559834))) (node (node (lf 13892968591) (lf 1396146674501828630) (lf 121510666272924) (lf 3219847)) (node (lf 102265185861787) (lf 614467) (lf 15906726093) (lf 95668115193886)) (node (lf 125356406571176) (lf 14027432139) (lf 3514795) (lf 12483076154)) (node (lf 26941189349415) (lf 16443416787) (lf 3162439) (lf 15704342629))) (node (node (lf 5570207763) (lf 66524279136281) (lf 860261) (lf 9664225296)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 15638077617) (lf 11677319203)) (node (lf 3288670247) (lf 114912858300559) (lf 3359007) (lf 16241279040)) (node (lf 96768768655502) (lf 118211661586583) (lf 3539287) (lf 16241361010))))) (node (node (node (node (lf 1237129) (lf 35737416622097) (lf 118761685827734) (lf 3539291)) (node (lf 5570256915) (lf 66524816023577) (lf 1941733) (lf 9664503824)) (node (lf 1288047087694561294) (lf 127008023109831) (lf 1666395641519816786) (lf 14362001443)) (node (lf 3825541129) (lf 113813011087502) (lf 3522847) (lf 14630469699))) (node (node (lf 5033287691) (lf 92487031319405306755432466) (lf 14564360392) (lf 3228009)) (node (lf 14429905047) (lf 103366643826858) (lf 127558852821158) (lf 14630469656)) (node (lf 53330676293663) (lf 15638012103) (lf 68727597867061) (lf 11677769774)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 3309875) (lf 13825441870))) (node (node (lf 43432789794827) (lf 7852171285) (lf 68725718605909) (lf 3506547)) (node (lf 32437673615371) (lf 68723570745373) (lf 130307900334283) (lf 117658213859356)) (node (lf 811043) (lf 128657491853515) (lf 1711436585126035516) (lf 126456051843126)) (node (lf 7315267629) (lf 6241820755) (lf 3440961) (lf 14630715482))) (node (node (lf 82209907429036952849072136) (lf 101167352135830) (lf 1585320401323098144) (lf 3506557)) (node (lf 33537319477275) (lf 11953940565911115726914) (lf 843855) (lf 113260301500446)) (node (lf 100617059377319) (lf 15906611405) (lf 3457297) (lf 12483231802)) (node (lf 3154468903) (lf 16443482325) (lf 3391821) (lf 1876088)))) (node (node (node (lf 1368207) (lf 11879702701) (lf 53332287348809) (lf 3408225)) (node (lf 1237015) (lf 1531963) (lf 57731273482279) (lf 133050571571216)) (node (lf 87971601793166) (lf 1646665) (lf 134706483716307) (lf 15704342563)) (node (lf 12416524455) (lf 53331750412305) (lf 3260709) (lf 16241279043))) (node (node (lf 42332338626571) (lf 133603213631667) (lf 1558296054712582170) (lf 3244397)) (node (lf 84628054144109948558278664) (lf 1548349) (lf 1908841) (lf 15704342552)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 134705476960436) (lf 133052584837166)) (node (lf 129205167055019) (lf 102158438002440724053245970) (lf 3424567) (lf 15369683030))) (node (node (lf 11745239183) (lf 16443154611) (lf 68725987057741) (lf 3375481)) (node (lf 50031738707979) (lf 35738222010417) (lf 129758144512170) (lf 15369207836)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 3227907) (lf 12214829110)) (node (lf 12684992683) (lf 7852466261) (lf 3547567) (lf 15435874400))) (node (node (lf 6493974569610265067656) (lf 1515577) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 88521223397525) (lf 1876181) (lf 1941737) (lf 10604027934)) (node (lf 127005875314855) (lf 5436465223) (lf 3326229) (lf 14362001472)) (node (lf 97318524510375) (lf 48934106587159) (lf 3277139) (lf 133056342933606)))) (node (node (node (lf 1630375) (lf 11879653521) (lf 66526426882073) (lf 3514795)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 6913024071) (lf 10603446296)) (node (lf 18144022470681) (lf 5973352521) (lf 134156727763122) (lf 100067235512366)) (node (lf 12416524425) (lf 14027448521) (lf 3309863) (lf 119860592590926))) (node (node (lf 95118293082253) (lf 1482805) (lf 120960977617050) (lf 3244399)) (node (lf 1269787) (lf 68723839311931) (lf 15638257865) (lf 86871887822876)) (node (lf 53330676293657) (lf 50033081278475) (lf 1693419988130136120) (lf 12214337590)) (node (lf 128655344107691) (lf 133605361361107) (lf 3359035) (lf 14362280022))) (node (node (lf 113811198713999) (lf 9002857885867424759956) (lf 121510733389981) (lf 3506553)) (node (lf 120407194837147) (lf 1441187618644951072) (lf 68726792478765) (lf 10469965852)) (node (lf 1482925) (lf 7315628109) (lf 3326211) (lf 117660227125306)) (node (lf 12684992653) (lf 7852433429) (lf 3260741) (lf 1015904))) (node (node (lf 1543675923) (lf 35737953558553) (lf 133056343867619) (lf 100065222246416)) (node (lf 121508719763613) (lf 56630687899719) (lf 15906513073) (lf 133051511095326)) (node (lf 15503581351) (lf 5302181903) (lf 3522841) (lf 1876032)) (node (lf 96768768688294) (lf 1540278906820018198) (lf 3408215) (lf 15704457322)))) (node (node (node (lf 1188989886728896521) (lf 32439284424723) (lf 66526963769369) (lf 3309923)) (node (lf 47832447049751) (lf 1414162721943142426) (lf 128108608643239) (lf 524312)) (node (lf 35736342749209) (lf 5973286921) (lf 66528306159701) (lf 113261375242286)) (node (lf 32438747504683) (lf 1728595) (lf 3359023) (lf 126457662455886))) (node (node (lf 17043571204107) (lf 3825639445) (lf 53332555817045) (lf 3482023)) (node (lf 50029859676187) (lf 68723839311925) (lf 7315742819) (lf 102265050841116)) (node (lf 10805805200) (lf 129207314784459) (lf 68726792364093) (lf 119858981978166)) (node (lf 3020251149) (lf 133055538430163) (lf 3522875) (lf 15369715802))) (node (node (lf 113811198828687) (lf 1396146674501730326) (lf 121510263619740) (lf 3375485)) (node (lf 119857371906203) (lf 680003) (lf 15906726061) (lf 100066161770526)) (node (lf 1368103) (lf 14832738507) (lf 3547567) (lf 15369453626)) (node (lf 3288719403) (lf 14295916693) (lf 3211591) (lf 15705350250))) (node (node (lf 1812127763) (lf 35737953542169) (lf 893029) (lf 113259361976336)) (node (lf 1302559) (lf 127007486189767) (lf 1712305) (lf 12214255651)) (node (lf 7046766631) (lf 113813078204559) (lf 3408159) (lf 983104)) (node (lf 96218677297294) (lf 118761685926086) (lf 3359067) (lf 1015928))))) (node (node (node (node (lf 1368201) (lf 35737416605713) (lf 118211594469526) (lf 3244381)) (node (lf 5570453523) (lf 66524279021593) (lf 2007269) (lf 15369109520)) (node (lf 1288046537603203086) (lf 14430101703) (lf 1666395641519816754) (lf 14630469667)) (node (lf 7046897705) (lf 1712209) (lf 3178789) (lf 786499))) (node (node (lf 2885902347) (lf 102816619602099) (lf 1794139) (lf 3309929)) (node (lf 117659959279767) (lf 103366643826842) (lf 1044962122311188646) (lf 786456)) (node (lf 35736342732825) (lf 14564335817) (lf 112434528969722038816768052) (lf 15369355310)) (node (lf 102816082665643) (lf 50033618214931) (lf 3326259) (lf 119861129461846))) (node (node (lf 43433863667727) (lf 12416622771) (lf 68725718605901) (lf 3539315)) (node (lf 50029859659787) (lf 103916399665309) (lf 130307900137643) (lf 119857237147676)) (node (lf 368675) (lf 128657491869899) (lf 3162371) (lf 128655075131446)) (node (lf 4094009357) (lf 7852433491) (lf 3473729) (lf 14630748250))) (node (node (lf 82209907429036952849055752) (lf 828762948696850582) (lf 1585320401323032608) (lf 3539325)) (node (lf 51131384569877) (lf 1679561) (lf 843823) (lf 117658348077086)) (node (lf 11745435815) (lf 8707854109071898132620) (lf 3522833) (lf 12483264570)) (node (lf 3154468879) (lf 16443416725) (lf 3457357) (lf 1015909)))) (node (node (node (lf 1630351) (lf 11879702697) (lf 66526963769431) (lf 3440993)) (node (lf 17044108140563) (lf 33539064487963) (lf 7047274567) (lf 9664659472)) (node (lf 87971601760398) (lf 5436416071) (lf 133605898215603) (lf 16241279011)) (node (lf 15637749927) (lf 53331750395921) (lf 3309861) (lf 983107))) (node (node (lf 24740957921293) (lf 102266796671155) (lf 1558295504352788506) (lf 3309933)) (node (lf 84628054252200188107210772) (lf 35738222026805) (lf 66527500755017) (lf 16241279000)) (node (lf 53330676293661) (lf 1663051) (lf 66528305946681) (lf 11677925422)) (node (lf 102266259734699) (lf 102158438020455122562727954) (lf 3506487) (lf 126458199326806))) (node (node (lf 13892722831) (lf 12685090997) (lf 68725987057693) (lf 3408249)) (node (lf 85231410240267290920763402) (lf 1441187618913452080) (lf 129758144315562) (lf 126454307012636)) (node (lf 1417385) (lf 6241787981) (lf 3260675) (lf 12482773050)) (node (lf 15906218155) (lf 5973385237) (lf 3178821) (lf 15704342624))) (node (node (lf 7674566190327676371080) (lf 35737953558581) (lf 106994141370980030466244642) (lf 86871082516496)) (node (lf 103914654638235) (lf 125358554317000) (lf 15906709681) (lf 15369224222)) (node (lf 15503532199) (lf 5436465167) (lf 3375385) (lf 14630469696)) (node (lf 97318524510351) (lf 1540279456911474758) (lf 3293523) (lf 15436021862)))) (node (node (node (lf 891803995751956616) (lf 1466419) (lf 66526963769429) (lf 3539297)) (node (lf 30238650327059) (lf 1414163272303001626) (lf 6913024039) (lf 11677319192)) (node (lf 35736342749213) (lf 7047094345) (lf 133605831098546) (lf 102266258800686)) (node (lf 15637881001) (lf 14027448465) (lf 3244331) (lf 13825212494))) (node (node (lf 94568470151309) (lf 3825639475) (lf 120960977551514) (lf 3285391)) (node (lf 17044376608787) (lf 68723570860085) (lf 15638257833) (lf 10469269532)) (node (lf 53330676293649) (lf 99740291179273090748661770) (lf 1693419987324829752) (lf 12214362166)) (node (lf 1417261) (lf 133605361377491) (lf 3391803) (lf 14362312790))) (node (node (lf 11745353871) (lf 1499191) (lf 121510666338508) (lf 3539321)) (node (lf 120409073885339) (lf 11806208974138999439392) (lf 68726792233005) (lf 10469998620)) (node (lf 1876141) (lf 6241755149) (lf 3350935) (lf 119859250413626)) (node (lf 8707709976289488486540) (lf 14564368595) (lf 3293509) (lf 15435874405))) (node (node (lf 1812111379) (lf 66524816023607) (lf 133056612303075) (lf 102264245534736)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 1908945) (lf 10604183582)) (node (lf 15503646887) (lf 12322785372643846045710) (lf 3244315) (lf 15435874368)) (node (lf 792729753094504590) (lf 119311441748167) (lf 3424599) (lf 15704490090)))) (node (node (node (lf 109962438246537) (lf 63225878470707) (lf 66526426767385) (lf 3342691)) (node (lf 12282224791) (lf 103916399648939) (lf 128108608413863) (lf 548888)) (node (lf 53328528793625) (lf 7047028745) (lf 66528306159669) (lf 117659421818926)) (node (lf 58827831877675) (lf 50033618231379) (lf 3211569) (lf 128656685744206))) (node (node (lf 25840603766799) (lf 7852204085) (lf 53332555817037) (lf 3359091)) (node (lf 50031738724379) (lf 68723839311917) (lf 7315742795) (lf 10469507100)) (node (lf 319523) (lf 129207314800843) (lf 1711436585663037532) (lf 12214599734)) (node (lf 7315234859) (lf 133055538446547) (lf 3350935) (lf 126458467762266))) (node (node (lf 1187857) (lf 1396146124410372118) (lf 53332555800657) (lf 3391869)) (node (lf 119859250954395) (lf 811075) (lf 876647) (lf 102265185058846)) (node (lf 30239724216359) (lf 15906480331) (lf 3211529) (lf 126456320278586)) (node (lf 26941189316623) (lf 14832836821) (lf 3342663) (lf 16241279077))) (node (node (lf 3422740499) (lf 66524816023605) (lf 958565) (lf 117657408552976)) (node (lf 17044242358287) (lf 13893181639) (lf 129757943038128) (lf 12482723875)) (node (lf 3825606697) (lf 114363102478534) (lf 3440927) (lf 1015872)) (node (lf 1450033) (lf 972895731106496662) (lf 3391835) (lf 1450033))))) (node (node (node (node (lf 1630345) (lf 35737416572945) (lf 1777753) (lf 3318163)) (node (lf 10182981059645553156114) (lf 94298575369917379513745432) (lf 1892455) (lf 126453501706256)) (node (lf 88521357615255) (lf 15503843527) (lf 1666395641519685682) (lf 786467)) (node (lf 7046766601) (lf 53331750412365) (lf 3195173) (lf 15435874371))) (node (node (lf 5033385995) (lf 133602945179827) (lf 1558296054712647754) (lf 3342697)) (node (lf 31338296188951) (lf 103366643761306) (lf 127558852591782) (lf 1875992)) (node (lf 53328528777241) (lf 15638077641) (lf 112434676543674628493180980) (lf 126455514972206)) (node (lf 129204361732267) (lf 63228026183699) (lf 3359031) (lf 14362083414))) (node (node (lf 9961593105863934074890) (lf 12685058227) (lf 68725718605853) (lf 3309941)) (node (lf 50031738740763) (lf 103916399599773) (lf 129207851638955) (lf 10469769244)) (node (lf 368681) (lf 5436448843) (lf 3187075) (lf 133053121708086)) (node (lf 7315365933) (lf 5704933397) (lf 3506497) (lf 827488))) (node (node (lf 97317584773257) (lf 101167352037526) (lf 1585320401054597152) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 647215) (lf 119857371365406)) (node (lf 127005338443943) (lf 1695823) (lf 3178773) (lf 548928)) (node (lf 3154436111) (lf 9003002018649834406036) (lf 3539279) (lf 1876092)))) (node (node (node (lf 1368215) (lf 11879702673) (lf 53332287348761) (lf 3473761)) (node (lf 30238650343447) (lf 33539064422427) (lf 7047274535) (lf 9664692240)) (node (lf 87421510402190) (lf 7047028807) (lf 134156727894226) (lf 983075)) (node (lf 12416589993) (lf 53331750363153) (lf 3326245) (lf 1015875))) (node (node (lf 42334217707533) (lf 133053122248883) (lf 120410684874907) (lf 3342701)) (node (lf 84628054252200188107210760) (lf 35738222026797) (lf 66527500754985) (lf 983064)) (node (lf 35736342700049) (lf 50033081294923) (lf 1693419988130267224) (lf 11677958190)) (node (lf 1053944579064430763) (lf 120410953392339) (lf 3522871) (lf 128657222615126))) (node (node (lf 96217938927759) (lf 16443187381) (lf 105180088500219139439820828) (lf 3424633)) (node (lf 85232590957988797898440714) (lf 1441187618913452064) (lf 129207784521898) (lf 128653330300956)) (node (lf 1482921) (lf 7315529805) (lf 3285391) (lf 12482797626)) (node (lf 12685025453) (lf 7852499029) (lf 3195205) (lf 16241279072))) (node (node (lf 7674638247921714299016) (lf 66524279136309) (lf 133606435250403) (lf 9663963152)) (node (lf 121506840682651) (lf 1630279) (lf 1941713) (lf 126454441230366)) (node (lf 12282355879) (lf 5302214727) (lf 3424537) (lf 786496)) (node (lf 97318524477583) (lf 1540279456911474710) (lf 3342675) (lf 15436054630)))) (node (node (node (lf 22541666230281) (lf 32439284441139) (lf 66526426865689) (lf 3162467)) (node (lf 47830836371475) (lf 1414163272302936090) (lf 6912794663) (lf 12214255640)) (node (lf 53328528793629) (lf 5436416009) (lf 2007157) (lf 11677466670)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 3309867) (lf 13825253454))) (node (node (lf 112161729937549) (lf 7852171315) (lf 120410617757850) (lf 3309935)) (node (lf 17044376608779) (lf 68723570860077) (lf 1049465172316979368) (lf 95667980976156)) (node (lf 88521357631633) (lf 120410416455883) (lf 68727329366109) (lf 113261912113206)) (node (lf 3288703019) (lf 119861130461395) (lf 3440955) (lf 14630518874))) (node (node (lf 13892837519) (lf 1396146674501828646) (lf 121510666338460) (lf 3187075)) (node (lf 120409073901723) (lf 581699) (lf 13429720636300764741676) (lf 10603487262)) (node (lf 1876149) (lf 100344827939109294114947084) (lf 3449251) (lf 12483035194)) (node (lf 1433647) (lf 14832804051) (lf 3342661) (lf 15436914790))) (node (node (lf 3422724115) (lf 66524279136297) (lf 827491) (lf 9664200720)) (node (lf 8117414157133615939732) (lf 12027736546106405347394) (lf 1908913) (lf 10604216350)) (node (lf 1384489) (lf 114912858300615) (lf 3391773) (lf 15704342592)) (node (lf 96768768688270) (lf 119311441748119) (lf 3490135) (lf 16241328242)))) (node (node (node (lf 1812062219) (lf 63225610002451) (lf 119311374647496) (lf 3178857)) (node (lf 14429708439) (lf 103916399583387) (lf 127008828350631) (lf 13825064984)) (node (lf 35736342749201) (lf 14027399367) (lf 68727329415221) (lf 119858445107246)) (node (lf 58827831894059) (lf 63227757764691) (lf 3162419) (lf 133054732320846))) (node (node (lf 43432789811215) (lf 4094074901) (lf 68725987057755) (lf 3391859)) (node (lf 32437673615379) (lf 68723839311901) (lf 7315742763) (lf 10469531676)) (node (lf 352291) (lf 119860593524939) (lf 1711436585663037500) (lf 12214640694)) (node (lf 4094042157) (lf 1744981) (lf 3375425) (lf 128657491050586))) (node (node (lf 44533509398543) (lf 828762948696850582) (lf 53332555735073) (lf 3416479)) (node (lf 119859250970779) (lf 630857) (lf 876623) (lf 10603724830)) (node (lf 56628540153895) (lf 13758980237) (lf 3178765) (lf 128655343566906)) (node (lf 3288719399) (lf 16443449557) (lf 3162443) (lf 16242221170))) (node (node (lf 5570224147) (lf 35737953443865) (lf 1876195) (lf 119856431841296)) (node (lf 1288047087694594070) (lf 127008023060679) (lf 1990771) (lf 524323)) (node (lf 3288670217) (lf 114363102478478) (lf 3473695) (lf 13825065027)) (node (lf 35737416622125) (lf 118761685926038) (lf 3440987) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb23fec3b507f5 0xc7c1bf47ff864a 0x199c2bc48018706 0x3fc401c5bf0af3) (w 0x201e20d86a8900b 0xb42404c6670b7d 0x31c07f480b9006 0x17262ad85c8901b)) (q (w 0x201c3e5480f85a6 0x15642e348078fda 0x193a408c58105a6 0x20562e188138ca2) (w 0x128240bc0c70ead 0x199c2cd481988de 0x206e328860c8b37 0x207e233881d8c9e))) (q (q (w 0x48c23348218a66 0x20962bc86089047 0x14ca413c6670c95 0x199c2d948298506) (w 0xb4a415c6090b67 0x169a416c533102a 0x106c3504827904e 0x20c619e8430905f)) (q (w 0x10c2419c26b04c5 0x241c04835876a 0x20e61ac87fe906f 0xa0c355483b8702) (w 0x160e2ad8582907b 0x2106063883f8202 0x7ea421c1990995 0x1640b788458356)))) (q (q (q (w 0x212620986a4908f 0xe0a425c22b0545 0x26c406484d85de 0x21461778380909f) (w 0x214e36c81ab0db9 0x48c42ac0c70201 0x20ee41d838290af 0x2166091811f0d01)) (q (w 0x444233840d105d 0x21760b984a690b7 0x16142cfc6570b3d 0x43a42fc14b0442) (w 0x9d412b48618142 0xffc1ef850e90c7 0x127425b48658762 0xacc16648678646))) (q (q (w 0x21ae127852a90d3 0x21b608e808f0205 0xa4c437c5b30b7d 0x21c609182b3059e) (w 0x174241cc3d51071 0x113c17186050c92 0x18160b884a2889f 0xb44439c8030205)) (q (w 0x197432f860a90eb 0x21e602d810a90ef 0x21ee389805b0e6d 0x171c43ec6130c21) (w 0x16aa440c46510ff 0x16ae12d85578aae 0x1702441c82508c9 0xb44442c65d0cbe))))) (q (q (q (q (w 0x222633385fa910f 0x15642dc488b8c12 0x16d632f85b4911b 0x2234300488f8af6) (w 0xb8c2aa85d6911b 0xc0c1be48918b1e 0x169e33385a69127 0x14ca44ac82704b5)) (q (w 0x169c2df4897902a 0xa5244dc25b1133 0x15642d6489d842a 0x22862c0825b113f) (w 0x15f4451c6510be9 0x17c2453c3f1114b 0x22ae32588a98cce 0x1eca456c5570af9))) (q (q (w 0x22be3b5873904ea 0x1d22458c17104d1 0x22ce39e8739081a 0x197245ac8a90c11) (w 0x15642c048b78cbe 0x1dbc13a87d08ab3 0x7da45cc73d0b03 0x153c2d048bb80b6)) (q (w 0x5622a7c58b0446 0x173417148bd8f56 0x23063f38158917f 0x163a461c4e50961) (w 0x175c2aac14b0aaa 0xfc211dc2e30476 0x1214288458f8be2 0xb42463c47f118b)))) (q (q (q (w 0x6ac0f948c990fe 0x23360d584cc9197 0x132a467c05b021d 0x197c2fe48d188de) (w 0x145246ac5f311a7 0x12d425348d788de 0x229c08148d982ce 0x23760b884a691b7)) (q (w 0x1b8a46fc17103f5 0x1bc2470c6ef09c6 0x1b52471c6e309be 0x1cba472c2b30562) (w 0x1fd2473c6b7057e 0x1da2474c6cf057e 0x23b638b88eb89ce 0x1eb2477c8110205))) (q (q (w 0x143a478c79109c6 0xa8a479c47f090a 0x103439648f5844a 0x1f3247cc71d11ef) (w 0x23f639088fb89c2 0x1b1c3e984470f6d 0xe4c259832a91ff 0x18a633386288657)) (q (w 0xb4a480c3070701 0x194432049038406 0xd0a482c5b70c83 0x199c31e490786b2) (w 0xd02484c5bf0c7b 0x242e219843706b6 0x16a2486c885059d 0x14d2487c63f0cbe)))))) (q (q (q (q (q (w 0xe141c049118c96 0x91412682a49227 0x245e4378294922b 0x4cc3504919859e) (w 0x247632b85449237 0x247e0a580010b0a 0x14ca490c51b0a65 0x146437a49238836)) (q (w 0x18fe32f863e924b 0x1a92493c8270a65 0x9d43bb49298506 0x249437b492b8fe6) (w 0x151c2a28000924b 0x151e00883808a8b 0x14d2496c5190a0d 0x6ca497c25b104e))) (q (q (w 0xa0c35049318392 0x116e1eb845a9267 0x24d613982750d5d 0xb3c49bc86f052d) (w 0x1d8c0cf872c9273 0x1c4c13a8716833f 0x35402c81ac9277 0x24fe1c982ec927b)) (q (w 0x13222adc55b0b75 0x9e449145bb867a 0x11ce23f84729247 0x4324a0c5b30cb5) (w 0xcf41c1494380ae 0x251e13a82d2928b 0x7ea4a4c81d0a69 0x7da4a5c15b0332)))) (q (q (q (w 0x9d436f494d8356 0x72c0e781f6929f 0x254e0c481f692a3 0xe024aac21d0529) (w 0x195c2f449578726 0x177a4acc5cd0bd3 0x14643d145df8cae 0x257619e843692b7)) (q (w 0x96a4afc4ab0949 0x9e43bd496182b6 0x15c007810e92c7 0x259e005838092cb) (w 0x4ea4b4c42f021d 0xed421b496b81a6 0x25be181838292db 0x101244ac8950a61))) (q (q (w 0xbb24b8c00f0026 0x16c1bf497387ba 0x25de17c837c92eb 0xe0a4bcc0570ed1) (w 0xc841ff497b8026 0x25fe1ad843292fb 0x100a4c0c33705d9 0xc1420248399072)) (q (w 0x26160a682889307 0x14ca4c3c3d705d9 0x262e28c89898826 0x17324c6c05b0705) (w 0x17361718001123a 0x85e10b821b123d 0xaa210dc22b04d1 0x22440a5491d8456))))) (q (q (q (q (w 0x11c623f84709123 0x1162464c8c908c5 0xffa22bc45705d2 0xf8c287498f876a) (w 0x264e1d984331323 0x10124cac33d06f9 0xf4339497d92fa 0x153c0a549978e26)) (q (w 0x3fc41284628a9f 0x25fe4bf84369333 0x11ca4cdc09101fd 0x197c2bd499d893e) (w 0xa544478100933f 0x2ba4d0c2b3023e 0x1732142c017050a 0x129a197c32f0666))) (q (q (w 0xa5a193c327063e 0x22b408149a3911e 0xafc16749a584b2 0x225e44b82ce934f) (w 0x14ba4d4c0d70549 0x128428784ab0a2e 0x26b645a84669357 0x267c2fe49af87e2)) (q (w 0x31c215880d133f 0x26ce41284669363 0xfc1c589b58202 0x26e605c80fe936f) (w 0x26ee17683af067d 0x10aa4dec3030809 0x254c0fd49bf887e 0x2706445846292a7)))) (q (q (q (w 0x184c32149c38852 0x17824e2c6010a06 0x419a85530b7a 0x27261158714938f) (w 0x14424e5c0510701 0x34c08549cd8456 0x14a426d8158939f 0x274e08e869493a3)) (q (w 0xa9a44fc89f0bed 0x9624eac7150556 0x206c23149d7915a 0x125c12e481b8bea) (w 0x26c30886130b5a 0xfbc452810293b3 0x26ce4d980fe93b7 0x229e04d88a701fd))) (q (q (w 0x5ac4eec4b50945 0x27861c4846693bf 0x118c4f1c43f0e5d 0x2764333858e93cb) (w 0x163e04d84630c12 0x1a524e9c9d30db1 0x175c17149d98836 0xfc405386948baf)) (q (w 0x182c2f9853308c6 0x14f432e865f0c9a 0x29e28b872f087e 0x1c5c4f3c1330d29) (w 0x5640b689dc93d3 0x5b40a689d082db 0x2746237850f0a52 0x14f24f5c8850a85))))))) (q (q (q (q (q (q (w 0x138c39349ed90ee 0x24c09989ae93df 0x17de30985f693e3 0x269a4f9c4e30e35) (w 0x27de30a89f58b92 0xffa2d7c5cb0b5d 0xdf24fcc3fb0022 0xe0a4fdc37f001a)) (q (w 0x27f64c183050012 0x27ea4ffc2b30e2d 0x1c9c271871b09de 0x14bc24680a69403) (w 0x14f432e865f0c9a 0x1cbc3968517087e 0x1c82053c7270e42 0x27e438e80a711f2))) (q (q (w 0x2804261850f07be 0x118a053c4d10e3e 0xcf44f9465d93ee 0x29e39380a71402) (w 0x27de29a848f10c5 0x29a500c81b07e1 0x1b62053c72513a2 0x4024e8c67100a2)) (q (w 0x99a501c465104a 0xbb2502c0130022 0x1c940538a0789b2 0x1454125852a814f) (w 0x282e2378a098a1e 0x2cc07180f70d6d 0x10a4071c1110556 0x196c2ff89e50a86)))) (q (q (q (w 0x17d433386510c12 0x1c6c17a83ed0be2 0x1c7447c84ef13f6 0x10fc1d883db07ae) (w 0x1c9426c872f05da 0x1c9c053839b09a2 0x48436c49e58e42 0xe0402680570ce2)) (q (w 0xbbc17a871b141b 0x23e4277846307da 0x199c32f86090be6 0x10fc21385fb0bfa) (w 0xbb41d8871d0e5e 0x1c944f2832d06ba 0x1c8439380a70736 0x279604d80fe8bfb))) (q (q (w 0x1c7c39283b3140d 0x1a522fec0a70bfa 0x181c3234a078506 0x283e17185270baa) (w 0xfba508c18f04cd 0x9a2509c60d1146 0x6b42674a158022 0x28660b584a2942f)) (q (w 0x128a2e8c5d105c5 0x28762508a1b8026 0xc1c2544a1f8956 0xc1c4b384a89443) (w 0x285a512c46f1447 0x12d40ac8229067e 0x289250bc46f143a 0xf642888a1709de))))) (q (q (q (q (w 0x136c26c82ed0766 0x17f423780a70e4a 0xe1419689fa814f 0x17fc23084270bfb) (w 0x17d433386510c12 0x27c4e945f18be2 0x199e28b85408beb 0xb8a4e9c0c70855)) (q (w 0x207429745d58baa 0x48c09a89d0942f 0xce41c889fa93a3 0x1c9c4f9872505da) (w 0x25664ac82e2944b 0x17ea300c6130c01 0x26c12c45fb9012 0x424004810a9013))) (q (q (w 0x163a514c0d1144f 0xe144fd458f8246 0xa9c4f884c71457 0x34451480f30d2a) (w 0x8ac389858f0db2 0x1c6c10a871d0e4e 0x118c415829481e7 0x11824f8c123018e)) (q (w 0x6641c282931056 0x2802516c4cd13f6 0x1c4c34a80930266 0x434077810e9403) (w 0x1b64500809d00ae 0x3cc38a82b313e2 0x85438e842508b2 0x3be390843f0e36)))) (q (q (q (w 0x8ac38a82b313e1 0x10fc10a858f0e26 0x1c5c500871c81e7 0x43c07580dc88b3) (w 0x8ac04e8057021a 0xba407783e708b2 0x1b6421f8425144a 0x1c8447c871701e6)) (q (w 0x144c28789ef0e36 0x2522075c7270e3a 0xa0c0998463091a 0x23e438b80eb0d2a) (w 0x1c9c3968721087e 0xcfc26440eb8e5e 0x26fc071854081df 0x18342ff866108c6))) (q (q (w 0x281c38b40e3887e 0x3ce328864f0a66 0x183407185fd08c1 0x23e44f980f3087e) (w 0xf941f1872f0e42 0x1cb451280eb0a2e 0x24ec4fb40eb8e4e 0x3aa22cc7170e26)) (q (w 0xacc4e440eb8842 0x194c2d682cf08b2 0x118c30886130b8e 0x1a5438b82830266) (w 0x144c10a89f9080e 0x1c8421f87270e5a 0xf7c4fc442181d6 0x1cbc0758a250842)))))) (q (q (q (q (q (w 0x108640a82ce81d7 0x28b438a44598a6a 0x133421b88e70542 0x20c419e843908a2) (w 0x23e438b84e30e36 0x29c28982150e42 0x3ac38f8727144a 0xf8c41889f28b1f)) (q (w 0x1c7c3938a250b1e 0x27cc393458f81d6 0x18461ee89f88bfb 0x1c7c2c785fd1062) (w 0x14ba075ca2501d6 0x1cb450e88f90956 0x16dc4ff82988b1f 0x27e42c7864f0ca2))) (q (q (w 0x264c05982a10e2a 0x145410a85170332 0xcfc287872f07be 0x26aa14cc72105d2) (w 0x38c328864f060e 0x1cb4287851711f2 0x17f618183fa81c7 0xa6419e871f01c6)) (q (w 0xf7c1f283e30e5e 0x1324196850f11a2 0x1c8407580a708de 0xa664a0854081c7) (w 0x11bc39280e31411 0xa0c44b40e381d6 0xf9601f810081d7 0x21aa327c48110cd)))) (q (q (q (w 0x12142954867890a 0x12de24084b68a57 0x12c20d1c13f0345 0x11f429344b188f2) (w 0xcd616c83348a4f 0x88a292c47d0a49 0x50411042238282 0x135e23d84d68443)) (q (w 0xea21d6c2db0759 0xb6c1d543a985b6 0x58609e81608757 0x11aa17bc2d705ed) (w 0x50c236446b8286 0x11b623c88c28287 0x217a195c2fb0655 0xb644e3485f8282))) (q (q (w 0xcbe16c832e90d7 0x22a8c5510001 0x152400045538aa6 0x152e2a580008a93) (w 0x52a000c54d0001 0x161c0a5454d8b0a 0x161e2c4814a8b0b 0x52a2c4c58b0295)) (q (w 0x173c171414b8b1a 0xb8e2e982e28b17 0xd5a2c6c5e506ad 0x18cc27443578bc6) (w 0x174e31884e88b9f 0x13a22f1c63709d1 0x197c2bb44e98c72 0xd5e32f83568aef))))) (q (q (q (q (w 0x158a2b7c6510add 0x18ec2c645638c76 0x15c630985708b1b 0x15ca2b2c5cb0ac9) (w 0x195c30b45738b96 0x176632b85d88b97 0x15222c8c6570b21 0x19642c245498cb2)) (q (w 0x162e32c858a8b0b 0x188a2f2c6490c31 0x19242a546138c92 0x161e32485868a97) (w 0x22e8c6490ba1 0x18d42c440018c6a 0xb8e31a82e28b13 0x15422f6c6070bd9))) (q (q (w 0x181c2ea45518c0e 0x15ae2de856a8bab 0x16922ccc5bd0b31 0x16f42a945a58b7a) (w 0x11ae16e846a8aa7 0x11aa0a1c2dd0285 0x11dc0a1446b88ee 0x11d623f84748287)) (q (w 0x26da2dec18d0c9d 0x120c0b646078242 0x996132871282db 0x8b230bc2ef06f9) (w 0xc241db461982ea 0x18c64a0853e8c47 0xb3a319c00b04d1 0x12bc44846358562)))) (q (q (q (w 0x72c0d84637895a 0x168a31cc2a9054a 0x22ac1f745a38aa2 0xcdc4fd463b8a66) (w 0x193e26e87268c93 0x1452328c3d71321 0x1b621ecc51107b2 0xd0c1be46578202)) (q (w 0x40c04b85528cb3 0x230e15e85548cbf 0x26f2473c0110219 0x11a450f49918736) (w 0x271e2a9861c936f 0x129a4e4c39b0a25 0xbbc4f8c4ab02b6 0x20ce10a883293e7))) (q (q (w 0x1adc15980d50e29 0x143a4fbc9a7059e 0xc2420249ff8a2e 0x28962e482ce9403) (w 0x150231dc0930c75 0x24c1f74887910e 0x18ee13c863a945b 0x276a517c5d50c49)) (q (w 0x28c620980910232 0x26de28189b70a5d 0x18b626b85d50c59 0x18842584a33838e) (w 0x271c2354a358b0a 0x124e2498502938f 0x43251bc33d0869 0x10bc4fd4a398092)))))))) (q (q (q (q (q (q (q (w 0x28f608c899a9477 0x21aa51fc09d0219 0x8542824a418696 0x291645b853e9487) (w 0x2792523c0b30869 0xe6c1ff4a498166 0x293632085fe9497 0x10124e2c9c5084d)) (q (w 0x4b44644a4f801a 0xeae4ac83aa94a3 0x1182529c4710a1d 0x228c30583ed06d6) (w 0xfb252ac5ff11a6 0xda41b78461116a 0x12c21b7ca55084e 0xcb42134a55830a))) (q (q (w 0x38c237839b0992 0x2966174842294af 0xfea52dc133059d 0x71c26b4a5d8776) (w 0x135a52fc53d0a82 0x12cc2504a618c56 0x27643964a6385fe 0x12c416f8a5e94cb)) (q (w 0x8e42aa86270c5e 0x14bc29981c7030a 0x22dc409853d0a82 0x299e230860b0c1a) (w 0x279c23180f30c19 0x299438b872f0a32 0x279e4f1872d01e7 0x29c531c46f14c5)))) (q (q (q (w 0x29ae39589ef14d3 0x29ac536c4df0e51 0x2c002806c94d7 0xe2c08884a90ce2) (w 0x182c23084630612 0x1324469835f06b2 0x138c393846f14ae 0x1c9407183b105da)) (q (w 0x279c3958a6514d6 0x29ac53189ee94d7 0x29ae53689e70e56 0x29c1738a0b13dd) (w 0xe6c4f3872b0e4a 0x2994535871d06de 0x11bc39349ef94da 0x38c17280ef09c6))) (q (q (w 0xe6c395842506ce 0x1c744f78a6d06de 0xdbe53289e714d6 0xdba4f3c46f0991) (w 0xbfc253436f93c6 0xfc403f83ac93c7 0x12cc40c407f87da 0x112439749ef814e)) (q (w 0x29c18089ee94d7 0x1fa536c4df0e52 0x25661b5838912b2 0x1c9417683b301c5) (w 0x12cc180881894df 0x29b44f3833b14de 0x10ca536c4df0e52 0x29542994a7181a6))))) (q (q (q (q (w 0x20fc36c4a558a5e 0x295405980d30caa 0x162c1cd86210866 0xdb41c4845f07da) (w 0x10e438c872306d6 0x22c0ba826688bf 0x188452a483f87e2 0x20fc17886218b16)) (q (w 0x1c8c299826b1276 0x42a41fc7270e32 0x19c4539c0d30092 0x208c08881350db2) (w 0x20fc329887d08ce 0x23e438e871708be 0x1cb439585190896 0x29b4397844d0d6e))) (q (q (w 0xdbc27187270e3e 0xe6c53886d888bf 0x18841c489b71046 0x18fc306864b0e2e) (w 0x117c2f988a31152 0x113422585190d6e 0x1c8c536872b0e5e 0x23e421c872d0e32)) (q (w 0xdbc38f84e30e4e 0x2141d4445f94d6 0x18f441fc5050a06 0x17a428c86210c96) (w 0x298c07149b7917e 0x186c2354a6b876a 0x13224dbc5d5136e 0x119a536c4d90676)))) (q (q (q (w 0x29c6329887d13d2 0x29d61848971094d 0x724338839709f9 0x35436c81ad0c0e) (w 0x133421a80b301a6 0xebc17684d90676 0x29c429784ab14ea 0x1adc4db830b0712)) (q (w 0x1c94226844b0a32 0xfa421c87190e46 0x137c3948a6b0e56 0x112438f84e30e4e) (w 0x117c1b7872d0e5e 0x1b61af806c8617 0xc2a22fc0a31401 0x27e2185c72d13b2))) (q (q (w 0x22dc52f49b7876a 0x1744310862b0c9a 0x184c31545d18a32 0x192c309ca5f14aa) (w 0xfb42f988a9116e 0xe241c385d1073e 0x146426f84e306d6 0x137c271851914ce)) (q (w 0x1be438c87230e5e 0xe7e185871d0e5a 0x138c31088ab12b1 0x189a2e8c3870712) (w 0x71c11c81850aaa 0x1504297853314aa 0x22a445b864b0a7a 0x282c1cd83ed0be6)))))) (q (q (q (q (q (w 0xdac27185d1077e 0x29cc36c45d18712 0x1c5c09681230d6e 0x228c30684630222) (w 0x19c42e8852112b2 0x1c8c39283870716 0x1c7439686f90e32 0xc2c26f87290e5e)) (q (w 0x138c393839f0e56 0x1c9a2e8c36f0e3e 0xcec537458f8b1e 0x20644f784b313ce) (w 0x163c1cd89fe92b3 0x1834454881307da 0x1c742e884610c12 0x1ca44ac82ef08de))) (q (q (w 0x1cac271872709be 0xdbc38f830b073e 0x22dc4098612873f 0x163e28c860b0c1a) (w 0xe1c2c789e908c5 0xb8441f458f8712 0x172c315846b14be 0x52c2a685870bda)) (q (w 0x14cc0e381850472 0x204c2a0853d0a5e 0x182c306863d116e 0x14642c784610c12) (w 0x1cac1f486f90e46 0x1c9c26f872914d6 0x1cb4397871f09c6 0xb861b7839f0616)))) (q (q (q (w 0x1504185c87708c5 0xb3c43f846286df 0x282c17380e2873f 0x2764170458f8e4a) (w 0x164c0b042e18e5a 0x17b650984628ba3 0x14aa309c2b114a1 0xd6c077495984a2)) (q (w 0x100a077c46f13ce 0x91c11749d98612 0x27be15489e9854e 0x3fa4ffc2e514b1) (w 0x9e412c4a139106 0xb843904a518e26 0x144c059889c85c3 0xe6c1f64a598866))) (q (q (w 0x299e1a0843494bf 0xbb2535c22b04c1 0x68a538c45308a2 0x27622cac5870b2a) (w 0x21dc2a14a73813e 0x99c122823094eb 0x2740ba8a7784d2 0x29ee26c84c894f3)) (q (w 0x1ffe1ee83610ffd 0xb4253ec2b3059d 0x8bc1514a7f8566 0x2a0e15988c89503) (w 0x2a0a486c90d0a81 0xaac5124a858266 0x2a1e04780fe944b 0x291a1b0c36105d9))))) (q (q (q (q (w 0x8ac1524a478872 0x2a2e1db850e9513 0x2a360a185cb0a99 0x42a30bc32d0c2d) (w 0x109a547c051026e 0x22a444483ed0c2e 0x2a4618184a08c2f 0x19c402885f50219)) (q (w 0x44408e81310db2 0x34c028810a8beb 0x4c436c86b70ce2 0x1a54088811d024e) (w 0x2a561ea88309527 0x195e01c80570cad 0x21ac2ee82df05ed 0x9c435c07b0aa6))) (q (q (w 0xfbc1f684270852 0x2a660e681ac952f 0x82610485850b39 0x167618288370805) (w 0x177e45f85df0669 0x9c1f6886b07dd 0x21ae2078a2c906f 0x10d2516c9d11201)) (q (w 0x242024a9b94e2 0xfb254ec4270736 0xe8c54b4a9f85ee 0x2a561ee8a94952f) (w 0x1c8253dc33914f5 0x3ce396872b01e6 0xcf44188a3b0869 0x21de43b85409543)))) (q (q (q (w 0x2cc1f686571099 0xcf441884350736 0x2a8e1818966909b 0x118a552c5190a81) (w 0x2cc0804aa7903a 0x2aae28082589553 0x1c7a556c09b0205 0x8d442f4a939526)) (q (w 0x2ac6196837e955f 0x149217cc2f901c5 0x25ca292c5d50c8e 0xcf44fe4ab386b6) (w 0x27c429a4ab5876a 0x8ac389893b10c6 0x14ca49dc717042a 0x1c5c2898517140e))) (q (q (w 0x9041e5852493e3 0xfea292c5430a7a 0xf5407142f985f2 0xce619c837c87f7) (w 0x167249fc391127d 0xec439282ed0722 0xe4c4bb42f985f2 0xe044e8846292ef)) (q (w 0xfb430b82ef0c12 0x17c638b871d0be2 0x224a407c80f0c29 0x295c38f4a078686) (w 0x295e55a8a6914c6 0x281c1da80091379 0x295e181838114ae 0x1c9417683b101c5))))))) (q (q (q (q (q (q (w 0xdf41968a9c94c7 0x298c17383211076 0x29a63928ab50e3e 0x29a454ec4dd0e51) (w 0x18244448a570e4e 0x27fc34a85f508c6 0xb8438d80f30e42 0x28c52845f5880e)) (q (w 0x11c410a89bd0116 0xf7c2d7850f0a26 0x298c30a86950762 0xe441c9846105da) (w 0x1c8439285f5070a 0x1cb4170871b01e6 0xba420f45f5880e 0xc1c32c4a5185ca))) (q (q (w 0x295e170871b084a 0x10cc05986571201 0xf542c78a570e3e 0x163e170871b07ba) (w 0xc84253800b1075 0x1c942c7841f0966 0x2944170871b01e6 0x118c30a85830bea)) (q (w 0xb422c7c4070e42 0x7f438b8a7f13aa 0x282426184c709fa 0x2cc07182e70652) (w 0x1c7c30b842b0736 0xb8438d8725067a 0xcb444484070e5e 0x163c39389fb153a)))) (q (q (q (w 0x118c30a86090b92 0xb8438d80f30e42 0x163e2fa871d080e 0x1c844eaca2d0e2d) (w 0xfee1fd841e945b 0x294a506c3211419 0x107c1fd83df07aa 0x1c6c2c78a2d141a)) (q (w 0x17d4079872105c2 0x150c25f82928b1f 0xc1c49d4a0d8566 0x1c6c38b8a0d0e2a) (w 0x11c4289821505c2 0x156c45b88130a1e 0xf7c1ea87290b5e 0xfec30a860b0c1a))) (q (q (w 0xe141c98461083e 0x1c8420385f50b1e 0x1cb4170871b01e6 0xec449f43fb8e5e) (w 0x163e39285fd0b3a 0x2a7417c83930b39 0xb8438d858f0e4e 0xcf42f8871e85f3)) (q (w 0x38c1cd88f913f6 0x26c00582648b1f 0x15c29a86d904d6 0x13241c1848d0a1a) (w 0xbbc045832d106e 0x10a41f683ef084e 0x1c7c45488891026 0x118453786090c1a))))) (q (q (q (q (w 0xe6c2c783850722 0x1c6425c80e3014e 0x1c74170871b0df2 0x283438a40a791f2) (w 0x38e4f882151276 0x16bc39787290e2e 0x182c45b86150ab6 0xc1c231860d1026)) (q (w 0x27ea132c2e10e36 0x185c38f83b31302 0x118c30482650736 0x2754170871b0e4a) (w 0x23e438e82e10e36 0x29c394864f014e 0x1374071872684cb 0x2c1c140e38e2e))) (q (q (w 0xecc38f8427065a 0x1c6c25380e30736 0xc1c26e872705c2 0x1c6c1c882ed09ea) (w 0x156c2d7872505c2 0x182c45b88890c2a 0x1374393860d1026 0x9941c284610c12)) (q (w 0x23e439780a70e52 0x1c5448e8712814f 0x38e08188550136 0x131c07180570db1) (w 0x10ac1cd80b31412 0xcb419e871f0c2e 0x1c941c0837d0072 0xbf444482e10e36)))) (q (q (q (w 0xb8438d839305ce 0xcac00284a681c7 0x137439384b305f6 0x18242c180e30e52) (w 0x23e438e84630c2a 0xb8438d82f9014e 0x274417e838081c7 0x29c1c980e30e2e)) (q (w 0x3cc39083fb05f2 0x29e39682e10e36 0x2a5a071c35b130d 0x118c30488a91112) (w 0x99610a850881e7 0x207a17cc40d08cd 0x244a195c52f070a 0xc1c1c143fb85de))) (q (q (w 0x160c454884c8b1f 0x1c8423386150c12 0x29c21c8aa1070a 0x23e42f8c2e10e36) (w 0xe4c17683af0e3a 0x1c9455088310722 0x29c21f871f0872 0x17d6170871b0e42)) (q (w 0x1cb455185190655 0xc0c54884a90956 0x1ca439787210c9e 0x2994170871b0e3a) (w 0xc54310432b8e42 0x182432584670a5e 0x12ac18384a08c2f 0xe1451146218a5e)))))) (q (q (q (q (q (w 0x1884329887d08ce 0x1c8428c82e10e36 0x1cbc2fa84750e5a 0x17d4394864f0e56) (w 0xcac1f488f90e5e 0x1cac39085f508ea 0x15c087432b8e5e 0x22c48989b28beb)) (q (w 0x1b6418289830012 0x101c21980b301a6 0x1adc21c89b7076a 0xcac170871b089a) (w 0x29c397843f0e3e 0x5d451046218e42 0x5d418384a68c9f 0x12cc4b384a68e53))) (q (q (w 0xecc17683070726 0x1c9421a8433066e 0x145c29c8a588e4b 0x15e42da872d0c2e) (w 0xe0451d86570af6 0x2cc24387190e46 0x1c9418380d50e2a 0x1adc19584490896)) (q (w 0x1cbc21f871f089a 0x1c6c05384390e42 0x8d4110465785c2 0xacc4fb85a1052a) (w 0x40401d87170002 0x25c2e485830ab6 0x26cc33886150136 0x195c1c2839508ce)))) (q (q (q (w 0x35406987150db2 0x1be438c87250166 0xcac310871d09fe 0x113435b82e10e36) (w 0x1c84397843f0e3e 0x2a7211ac0a70872 0x1c7411a87270be2 0x1cbc21f871f0c42)) (q (w 0x1c7447b80a70e42 0xeea11ac7210c42 0x285c233432b87aa 0x18862ec8a9e8be3) (w 0x1c6c397843f1525 0x1c84053823505c2 0x8d61d183ee814f 0x225a170c3a307d9))) (q (q (w 0x23541f946578a32 0x223414b4671884e 0x1c5610a82608df3 0x11c238dc08f1349) (w 0x1c7e0d581f902e6 0x100a390c519110d 0x1a409d4723860a 0x1c96099869680d3)) (q (w 0x1c9e35c844d0e95 0x2324396c43f0e95 0x1cda397c2a70556 0x1cda40fc74509be) (w 0x10fc541483789ce 0x221e4078466909b 0x106c34b488d8506 0xf3411d48f78e92))))) (q (q (q (q (w 0x39c0be81c106a2 0x6dc14b40e781d2 0x1cfc37d817d0296 0x706101873281d3) (w 0x10e421f84350e75 0x1cdc27387128477 0x19721a8c05700aa 0x144c3a343cd889a)) (q (w 0xafc22688c88cbb 0x244e141874891f3 0x118c30a85c9134e 0x1a5c35c8733089a) (w 0x6ac154493b826e 0x10fc4408a7e9303 0x274600781f8930f 0x7060fe81c10e26))) (q (q (w 0xd342c5855d0035 0x118c18a83c5030e 0x14d429980af08ce 0x204c2b7887d07de) (w 0x16fc2e185c71152 0x1cd43a4828305a6 0x1ce420781330e7e 0x1a5c04f808b0e7a)) (q (w 0x275610781f8830f 0x1cda0c3c1870e65 0xc03849f18702 0x1c4c1ca883680e3) (w 0x3c1a881fd03f2 0xd4408381fd00e2 0x27de15c854280e3 0x1c63398071030d)))) (q (q (q (w 0xc1420183d51075 0xe541c041879306 0x1d2420d893a941b 0x24ee34b81110e96) (w 0xd44038810d0e7a 0x138c3a140718ce6 0x2764511c737142f 0x22cc1a88741030e)) (q (w 0x217a516c107080e 0xa541028207046e 0x1d2c1598a850a82 0x1a5c4e183a50746) (w 0x2cc39f80d10e62 0x22dc30a855b00e2 0x4ec51684630c16 0x28ee038805d0e72))) (q (q (w 0x270c3a1839b1401 0x28ec0c3873709c6 0x2cc1a88741145a 0x1cea516c72d020e) (w 0x1c402e8a2d12d6 0x1ae4309873092d7 0x4340e089cf01ae 0x52a516c35100e2)) (q (w 0x9ec13f8087005a 0x159c03280af0156 0xcbc2a885450032 0xe0c39b838b0666) (w 0x10ac1d2839d065a 0x2224516873b1386 0x185430485650ae6 0x1cfc37d873508c6))))))))) (q (q (q (q (q (q (q (q (w 0x1c40e0808b0166 0x27c39c840f0022 0xd444b5810d0d2e 0x1c9a016c72d0033) (w 0x64016873b139e 0x1cf4399835112d6 0xb64f58a7e8033 0x6434b812f0e65)) (q (w 0x146432e401980e2 0x13541ab40658a2e 0xeb422283310056 0x17a42a282e30b12) (w 0x146404385670ad2 0xc4412183c700f2 0x2bc05683ef0a66 0x15cc4548813050a))) (q (q (w 0x1854304860b0c1a 0xae2078467135e 0xac1c2838b13e1 0x3843a587490506) (w 0x1bec39a805d0276 0x42c088808b0e7e 0x27c39c80110e66 0xd4400c810f0d2e)) (q (w 0xac49d86728057 0x1cf41a880190216 0xae28c87488033 0xe7a038c33d0e75) (w 0x1d0a03cc41b0506 0x13843a240ab89ca 0xa1647b84628383 0x265c39b839513f5)))) (q (q (q (w 0x18542c18101008a 0x1c4c00c86db0e4a 0x1c9447b84668623 0xb3c13e80e8865f) (w 0x16d42df874914fe 0x4042ea857b0af2 0x27ec39b80450712 0x1cc4159832f070a)) (q (w 0x112c35c873b01aa 0xa14226843f0892 0x1cfc39a80b30622 0x1c4c00c86db0e4a) (w 0x1c94188828481d3 0x154a188c0e90476 0x1ae2197c0bf0186 0x31405b873b1536))) (q (q (w 0xcc600c86db0e82 0x11453888010e6d 0x1ae408184350072 0x30405a807b0e76) (w 0x2d600c86db0e82 0xb3a199c39313f5 0x20da1a8c27d0576 0x1502199c7130666)) (q (w 0x8f615d82cf047a 0xd5e0ff82010a99 0xaf42a682810e91 0x8f41ab82d105a6) (w 0x2d419983310a8a 0x182c2e48583116e 0x8ec18882850c2a 0x1bec39a871301d2))))) (q (q (q (q (w 0x29fa05ac7250e7e 0x8ea074c2b3126e 0x247a038c43f00e2 0xaf414080c50182) (w 0xb44169823d0856 0x182c2e48889116e 0x1bec39a86150c12 0x118c00c86db0e7e)) (q (w 0xcb4038874911ee 0x1c6392833d0e76 0x150c0be81c3123d 0x1cd415382ab059e) (w 0x22dc11e873f0df6 0x8ee30a85c90c16 0x6ac389854506ad 0x1cd4038823d0476))) (q (q (w 0x18542e4873f0df6 0x314059860b116e 0x26fc06387310182 0x1cec3048889065a) (w 0x1ccc00c86db067a 0x131c0fd40718e96 0xcc60b984a90623 0xcce06080c50aa1)) (q (w 0x9ee156827b059d 0xe760ff82010295 0xe7e15382470551 0x140a1d2c4f30701) (w 0x217438943c78a32 0xca427184e70e86 0x16438945658642 0xcf43a2865d89c2)))) (q (q (q (w 0x10fc39d883b06fa 0xc9419082e70e82 0x1c9e3a585650e6e 0xe043a1800b094d) (w 0xca42b28737064a 0x1c4231472d8642 0x14c36d86730242 0x1d0441d837d10f6)) (q (w 0xc9419082e7080e 0x1d1439385650e6e 0x1cb4272871309ba 0x19741c045658e7a) (w 0x19763a284df0e6e 0x10cc393c0b3052d 0xf7c1ea850e8e5b 0x11bc53682ed10f7))) (q (q (w 0x1c94038828491ef 0x1d2c399873d087e 0x19744ca837d0e76 0x6ac11d872e850b) (w 0x1cc405980c1018a 0x6436d88550202 0x18542c184e70e26 0x1c943a5843f08c6)) (q (w 0x1cc211dc73d0e66 0xdc40fb89d30356 0x1824444823b0072 0x6436d843f08c6) (w 0x1ccc39e87250e96 0x1cbe2738713041e 0x182430b844b08c5 0xcc401c81010af2)))))) (q (q (q (q (q (w 0x10cc3a380b30a32 0x1cbc39d88f70862 0x101c39f87350e82 0x6436d865d0aca) (w 0x1d0c1ea83dd077e 0x1d24273871309c6 0x1ccc39e87250e96 0x1cea30bc2850e6e)) (q (w 0x181c05984330476 0x1cf430b8673007e 0xf741ea82850e6e 0x6436d865d080e) (w 0x185e02581f8850b 0xa162b282850845 0x197617485650845 0x1cec36d80c70c0d))) (q (q (w 0xe64397873a91ef 0xa143ff84070862 0x197417683d506ce 0x2aa249bc7410aca) (w 0x7dc2c184330072 0x1cbc26386150e76 0x1ccc25081231046 0x13d436d873d0732)) (q (w 0xe14203801909f6 0x1d0c1b382850ffe 0xf54273871309c6 0x1d042b2865d05da) (w 0x3f44d74399926e 0x24de04886968cbb 0xa9a49dc20f03ed 0x11bc43d496b8356)))) (q (q (q (w 0x27ae1c882ec932f 0x233430a88410e61 0x19cc09084ef08ce 0xe439e838500a6) (w 0x1d2c05a87329083 0x1cf436d83831082 0x10fc0388822816b 0x19cc3a587330242)) (q (w 0x1cf405a8385072a 0xe6439b8285080e 0x27aa05ac0190db6 0x1d041428565152a) (w 0x1cea1ccc3990e6e 0x14ba05ac399016a 0x128425587490a32 0x13743a1874708ea))) (q (q (w 0x13e40fc43998e8a 0x82c0fb449b8936 0x126e24d885c9083 0x1c4c1cc887b00b2) (w 0xbb426e874309c2 0x1d2c3a085650722 0xe14233860d1026 0x1cf41ca86730242)) (q (w 0x1d1426f8737050a 0x26321ccc407016a 0x10941cc86db0686 0x1cdc1c884e10e26) (w 0xa1405a874509be 0x10c41bc849a8733 0x13d4250449b9356 0x1c4c24d84751357))))) (q (q (q (q (w 0x119c306881309c2 0x19cc00c86db0242 0xe1439e8407072a 0xf541cc873b0e92) (w 0x137c39b839105da 0x1d1426e87430aca 0x1d0414287ff016a 0xa1600c86da816b)) (q (w 0x7e21ccc01303f5 0x3400989fb09f6 0x1ccc392846300e2 0x1d1a038c74b087e) (w 0x1ce420f82e1132e 0x1c4c27287430606 0x118c30488a900e2 0x1d2c399843f0e4a))) (q (q (w 0x2d41778565080e 0x2a54182841e80e3 0x2d42b280710e76 0x107e414869680e3) (w 0x14fa038c0710e79 0x24c40fd449b897e 0x146443b472583f2 0x137418387429053)) (q (w 0x1c603880b50e8a 0x1b6a43bc09111b5 0xa9c05980d10c0e 0xafc39886b90356) (w 0x17241688a7f0556 0xe2c09a84670c2a 0x7f410787330ce6 0x1cec21f853c91b7)))) (q (q (q (w 0x2cc3058433116e 0x24c61c5860708ce 0x1cec21884c31439 0x146449886730e5e) (w 0x1b6c39987470246 0x13f400c84d1132e 0x1d14203874b11b6 0x1c4c271874309be)) (q (w 0x1d24038873709ce 0x159417683d507ba 0x146420f44c38e82 0x1d1420389970e8e) (w 0x1d24271874309be 0x1cdc3a0856505da 0x101c411881d00e2 0x130c39983850e96))) (q (q (w 0xacc32b441f850a 0x127400681f88987 0x101c3a5841f11b6 0x1d0c26f8745016a) (w 0x1cdc273871309c6 0xe411d441f80e2 0x126453681f90e76 0x138c3a184fd093a)) (q (w 0x1d1426c84e70e26 0x236c3a5423b89be 0x1d1427387130476 0x10c447b423b89be) (w 0x233433987310032 0x8ec3ff8359072e 0x107c26c8a5107ea 0x1d1405a84070e82))))))) (q (q (q (q (q (q (w 0x1cdc273871309be 0xe02038c73d00e2 0xf541db40b580b6 0xe5e45489108477) (w 0x118c1fac88b084d 0x10b446a83ec883f 0x132c1ae833e8933 0x1d040ac4565899e)) (q (w 0x43400684028e27 0x1ffe0b381f28e5f 0x3d407b81d3006d 0xc14026838081ef) (w 0xbb41ee843283a7 0x236e15f890c9117 0x100a47bc39306f9 0x56c4974911801e))) (q (q (w 0x24c625084a90956 0x222a4f5c08f0d49 0xffc190888b92fe 0x226c169497f880a) (w 0x27c619584029137 0x10dc21a83d706c1 0x8b218fc31f06c3 0x28b628a850f0496)) (q (w 0x2634483c9070701 0x20e641c83809477 0x29461828983131a 0xed4287824b0a29) (w 0x294c116851494a7 0x5c41334a57876a 0x16c04f8a5094c7 0x226e139889a94a3)))) (q (q (q (w 0xb42532c3950cfd 0x100a534c2b10252 0x29be182898307aa 0x240251fc057147d) (w 0x2a642644a8380ae 0xc0c2544a85899e 0xe0c18f837e9527 0x24164828506863f)) (q (w 0x1332283c21d0a0d 0x2a661968a9789a2 0x1f5a54ec21d04ad 0x2a8623f84811522) (w 0xc0c4b788391379 0x25be18184a69073 0x2a8e19483230805 0x2aa62df85a704ad))) (q (q (w 0x2ad6005800d0951 0x10141ff82ff1115 0x222e1018a7e85ff 0x2ac254bc199152d) (w 0x2741334ab1870a 0x2ae61eb83b8956f 0x9a24abc2fd12ad 0x2af60fd8abb8542)) (q (w 0x2afe265835d099d 0x1b1a560c09b07dd 0x48433b4ac3857e 0x118a562c76f0dbe) (w 0x136c2654ac7889a 0x2b2e04d89a49593 0x7ca566c7df02b1 0x562567c1f70016))))) (q (q (q (q (w 0x1dcc0ac4ad18dda 0x14441ec886695a7 0x2a9e553853295ab 0x1daa56bc46f0951) (w 0x128a17ac77505ea 0x9341514ad988de 0x63c0c581f295b7 0x2b7e1eb83b695bb)) (q (w 0x2b860fd81a70e49 0x2b8e0d28951054d 0x1b5256dc24515b5 0x1a42572c43f0882) (w 0x1a8a573c6d30836 0x43a574c7c30836 0x2bb604f8aeb80aa 0x9a2577c519154d))) (q (q (w 0x5bc0fd4af182de 0x2bd621f89c295e7 0x2b94362844d0f89 0x2bde4ad879e95cb) (w 0x159240dc81b0469 0x3c08645658356 0x133a57dc84515f3 0x145c4e44afd8356)) (q (w 0x2bfe2408a1c9393 0x7e247fcae511fd 0x2c0e55a8b0182e6 0x2742554caa90599) (w 0x69c56449d18012 0x2c1e20d8692960b 0x5360a681b315b9 0x1a4a584c03903ed)))) (q (q (q (w 0x3542194b0b8266 0x2c3e21f86e6961b 0x139c37183910671 0x1acc09386928673) (w 0xca419088189623 0x27760b389dc9627 0x282258ac19504cd 0x1bb419f82e90c46)) (q (w 0x1b6258bc46f060e 0x2c5456881a709ce 0xecc2878529045a 0x287458b833b05da) (w 0x1bb418080130022 0x2c5618386e308de 0x2c5414584e710a5 0xeda429c3070dc6))) (q (q (w 0xc2418082ed0676 0x1bb4429851507b2 0x2b240b6485388de 0x132c1d9850f0a52) (w 0x214c55f830105da 0x2afc19f846f0dda 0x214e183846f10a6 0x2c5623783b71411)) (q (w 0x13b411481f90359 0x133c4f381cd02da 0x2c5423783d9156a 0x1bb41848a1d093a) (w 0x5b224ec85308de 0x5b61d9850f0a52 0x1bb40b68a6d05d9 0x214c26789e7039a)))))) (q (q (q (q (q (w 0x18ea0b6c49d08de 0xc040b6449d8826 0x8a40b981ac82db 0xce417641ad8a22) (w 0x206436c86ed0966 0x12a40a981ad0a52 0x12a40b9846f02da 0x14aa0d6c16d08de)) (q (w 0x186419cc51107b2 0x6340d68ad10352 0x5b440c846f0952 0x5b42758818835b) (w 0x5b623781ad0996 0x21220d6c33d06fd 0x103c3e844ed881a 0x1e9a30cc4ed0d5e))) (q (q (w 0x18643d9863b905e 0x1ab420787ce8db3 0x8c611882608ddb 0x7c60cc803903e1) (w 0x1a4a417c16d0de5 0x6340fc48498126 0x44c54348538322 0x10e421988fe8227)) (q (w 0x17862cc85e0950f 0x216433681350dd1 0x24de49b873890b3 0x8ea1f0c3e10845) (w 0x2164562423b87ee 0x13b6276863a958b 0x2bc231dc1a71081 0x23cc50448418146)))) (q (q (q (w 0xeae16d83aa9413 0x23e22efc2d90bbd 0x11e431b48f9825a 0x1e609980788c6f) (w 0x11a51dc05b1475 0x293a023c54b0ac2 0x5bc53b45618012 0x2b460478698949f)) (q (w 0x286a578c4390865 0xc7a50dc81908de 0xe2c3474b15867a 0xe2c3604b178f46) (w 0x241334b198cd6 0xbbc19684989637 0x49c35e449986fe 0x16142d88286963b))) (q (q (w 0x16c602b8956850f 0x151a58fc16f156d 0x1f8c0ac4b2180b2 0x1ec428c87b49647) (w 0x2c9e21f877c964b 0x2b3a594c4f30991 0x240fc4b2b8356 0x69e0d381f2965b)) (q (w 0x16f60fc85bd0701 0x1a4a597c22b15a9 0x14643f34b318826 0x564599c7e30fbe) (w 0x2cde23f8158966b 0x163a59cc22502b1 0x4c1c04b3b80b2 0x2cfe1da850e967b))))) (q (q (q (q (w 0xaa415382c71671 0x29ac00782629683 0x2ce41314b438456 0x25ca5a2c00f02d2) (w 0x25ce1ff84050642 0x2d1e10a82ab0545 0x257a5a4c4130469 0x2c58d495f85de)) (q (w 0x2d2e0b882609637 0x2ce2578c39b15e1 0x2d36131826702d6 0x272621489c90a81) (w 0x2d3e379816d0de1 0x9e42098093125d 0x2d460508a62925f 0x2cda5a9c21d04b1))) (q (q (w 0xa6a56ecadb15ba 0x10c4059839b120a 0x60c4484905886a 0x22463ed81588307) (w 0x1fa25aac79902b1 0x1b125abc4e509c2 0x19042be4b598172 0x2d660638b5896b7)) (q (w 0x2d760ad819903e5 0x2d7e04d808f0d41 0x49e09581270cd1 0x2d8605e80c70d65) (w 0x1d4a5b1c0bb0d75 0x2d9634c86dd0122 0x56249bcb5f126d 0x1f5c0ac4b5f8f92)))) (q (q (q (w 0x25fe1da897e96cf 0xc8e19183290ff9 0x25b41918ab3136d 0x96a191c3b50866) (w 0x25c442247fd8136 0x422559c3b50ac2 0x46c3524b698012 0x2db61ca84fc96d7)) (q (w 0x2dbe139811b059d 0x99a5b8c4f10995 0x131c0fb4b73968a 0xe0c49f84fb07b2) (w 0x68a5bac0590702 0x2dde1498295004a 0x23ba5bccb6b0edd 0x141a5bdc203007a))) (q (q (w 0x13843ce45078746 0x8ac2894b7d89ce 0x26160a9898496ff 0x1e9c3d986d91119) (w 0x5940fc4b818d42 0x16f42628b6c9707 0xe5402981f706fe 0x16f602d810c898b)) (q (w 0x2a3628c85231519 0x1ed41598b2b0ea5 0x70c5464b6d8ed6 0x296a5c2c5410a86) (w 0x14d435086550b92 0x1e9c3d984af0502 0x2e1e0fe8b6d0ed6 0x2e145c4c4490ba9)))))))) (q (q (q (q (q (q (q (w 0xe341c788b70296 0x225c2f8864d04fa 0x4d41028a8d0a5e 0x23c424484c50cfa) (w 0x121c38187a90f02 0x1dac3da87a70f66 0x1c745c381fd16da 0x296a5c2c7af09ca)) (q (w 0x1b645c24b878506 0x112c26a8542970b 0x2a340a1861b0baa 0x50e20c84150a32) (w 0x13245c5c33d0f49 0x15045c6c4d1087e 0x24f40d64b8f8a7e 0x133c21a8385127b))) (q (q (w 0x1e9443e833d08ce 0xb4421c843f0b8e 0x131433e81351192 0x1dac47c86c3160a) (w 0x23c45b687b50f4e 0x1e9419e88f0898b 0x13243a98135109a 0x83c27881ab0cfa)) (q (w 0x11a436c84c516e2 0x1ed43d387af090e 0x96a262cb850ed6 0x16fc11185a700fa) (w 0xce25c2c2cd1552 0x2aa45c282150466 0x230e15d88c28673 0x1ecc554cb870d41)))) (q (q (q (w 0x139438e4b918f4e 0x2b6c14444c5898a 0x14d440a82cc9727 0x2e565b88ace902b) (w 0x2e5e15987530356 0x2e6628b89cd1649 0x4b43728a290d85 0x1d4c16981110246)) (q (w 0x13742624b9b90d2 0x2e7648d8a7e898b 0x175a5c5c9bf1715 0x2d0a5cfc44b0892) (w 0x10644f04ba1965e 0x2e262258b8893c3 0x15041a785210ba9 0x27845c484650a86))) (q (q (w 0x1ea43c085cf1236 0x14fa5d1c2b30f4e 0x2e3628c8aa5171a 0x1ce40bb82271179) (w 0x66c56488630aaa 0x854149819903c6 0x1ea428b85230a22 0x1ec45c782b30e06)) (q (w 0x2e8c2738791171a 0x16cc45b887d0f66 0x16fc2e085c70b4e 0x187430d87af08d2) (w 0x1e9c262846b0bca 0x1e9c5ce81778566 0x146419c4b9d8ea6 0x14fc39c88af164a))))) (q (q (q (q (w 0x1ecc268815b02e2 0x6ac2658b7103e6 0x16943d787ad08d2 0xa2c262846b0c3a) (w 0x12ac40a4339973a 0x56c0ae84a30286 0x2e6439c88af170a 0x1c0c3d487810a46)) (q (w 0x18742d287ad08d2 0xa2c3d384c508d6 0x1ecc19c871d173a 0x1e443d98b8d171e) (w 0x1e9c3d7846909ce 0x170445b83390e3a 0x1ecc36c85328287 0x8540ae88628673))) (q (q (w 0x2c945cc85110e72 0x1ecc14083390a2e 0x170c40985bf0b4e 0x2e742348b970e3a) (w 0x1ea415e85550f5e 0x1c0c262846b0c3a 0x1a820a1c1430576 0xaec15e855504fe)) (q (w 0x1c0c3d48b9b05a2 0x1e9c0a183399236 0x50e262846b0c3a 0x173c2a189e11711) (w 0x1c740d584cb09a2 0x1ebc23487a90f02 0x131423585e50c36 0x106425845a58f66)))) (q (q (q (w 0x2a3413e88970a62 0x169410081ff06ae 0x172c30f87030f52 0x170445b84c508d6) (w 0x171c43e85c31026 0x50c3d3891b0f66 0x1c720bbc1770ea6 0x5dc5b682bb06ae)) (q (w 0x172c3d787030f52 0x50c0fe84c508d6 0x5dc1598b9082ef 0xb3c0b888ae8b4b) (w 0x1c740d58b6d03e6 0x1ecc48d835106ae 0x5dc2d287530f4e 0x1ebc3d687030f52))) (q (q (w 0x7f4262846b0b96 0x5cc51041438286 0x13843c8871d02ef 0x13143d6846909be) (w 0x2d2c45741438286 0x131648d82cf04d6 0x1ed22d2c4e10e39 0x24dc37241438286)) (q (w 0x9dc13785548b9f 0x50e0a1876a8c3f 0x28da381c0830755 0xe6c281481581aa) (w 0x2a3602c8844946f 0x11343d288150d85 0xa6a5c2c439087e 0x2cc5c54b8d8332)))))) (q (q (q (q (q (w 0x2e2e19684c7054e 0x2d0a5c7c08b04d1 0x24025c8c2d304d6 0x5c45464b99809a) (w 0xb4c5c888ae951b 0x13c0854b918ed6 0x2e8e2c88160973b 0x2e7a5d2c9850365)) (q (w 0x27841714ba78aa6 0xea441885eb0f22 0x10fc22584490f4a 0x15041cd80850872) (w 0x1ec459285030a0a 0x1e9c0a187a90f02 0xbb2042c7b30f6a 0x29b455a83310602))) (q (q (w 0x145c2a0843f0f4a 0xa4c10a83d90a22 0x1eac46884c90332 0x1ed43b582b30f4e) (w 0x13ac0b984a28603 0xeac21343018602 0x3241a784150832 0x3a44c3884d087e)) (q (w 0xcb419e81990f4a 0x1ea426884c90996 0x16fc44487b30f4e 0xcc63b587b514fe) (w 0x1641d5c95705d9 0x10fc28787a50766 0xcc429f85430a2e 0x1eac18088f114f6)))) (q (q (q (w 0x22dc2df85b30566 0x246c3da8a7f0b82 0x261e27f876b0f4e 0x1b9410a8b8f10e9) (w 0x66401c805b0526 0x16cc15981f303f2 0x246c3da8a7f0b7e 0x1a825c7c76b0f4e)) (q (w 0x2c8413446a180f2 0x82c27d88bd044e 0x23c40b78b8f041a 0x21f4042898708de) (w 0x18f42e088b70b8e 0x1ed41598a7f0b7e 0x2e3e3b587a71236 0x27ea5d4c05903f1))) (q (q (w 0x2ea427d80590622 0x8540098b748623 0x1ce4188815b10c6 0x169c3d987ab171e) (w 0x2144c3846f11e2 0x170445b85c710fa 0xacc53f85bf0c7a 0x1dac3d3891b0f6a)) (q (w 0xecc49f89fa8623 0x26fc3818426930f 0x1334196833d0f4a 0x1e9c3d484d1069e) (w 0x13c446647038f6a 0x150c1558b6d1716 0x119420a84190e06 0x1ed44788b8508c6))))) (q (q (q (q (w 0x1dac3d3891b0f66 0x222445b887d0356 0x2e442df85c10b8e 0x1dac3d3891b08de) (w 0x2e5427f83110ea6 0x1c0e18887530356 0xaac31e8a430545 0x22bc5cd890d0b7e)) (q (w 0x246c0a18b85151a 0x1d4c0d5876b0f4e 0x1ec43d98b250622 0x1ea638184730f6a) (w 0x21f44318b470109 0x171c2d3863d116e 0x22bc5cd85bf0b82 0x1ecc0ad81710e72))) (q (q (w 0x6ac3b587a71236 0x1ed438183110ea6 0x19f41c58b808e73 0x1e4439c81f3041e) (w 0x1e9c48d84730f52 0xc443a981ab0ed6 0x29142e047398e06 0x132c16884d10f53)) (q (w 0x1c0c5928739172e 0x246c18887530356 0x1ecc3b587b50f4e 0x1c0e27287ac8623) (w 0x1ce6188871d08de 0x1e941d98ab50755 0x150c28b843f0a1e 0xcc42e088b70a7e)))) (q (q (q (w 0x13fc3d387ab14fe 0x29ec3da876b0566 0xcc63b587a71236 0xcc41d5c4e70f21) (w 0x1ce4188871d0e06 0xc44381871c8663 0x290e01c89008e07 0x664510815b03d2)) (q (w 0x132c2758a1c83d3 0x2e14232838503d2 0x166c48d83110e3a 0x2e6c2e3887d0b7e) (w 0xcc43a98ba1115e 0x1ed43d3876b0e72 0xc4438e83ab0e06 0x22dc43e808483d3))) (q (q (w 0x16fc2e085c70c7a 0x1dac1598a7f010b 0x1dac3d3891b0f6a 0x28ac232433183d2) (w 0x1ed45cd85c710fa 0x24cc3d3876b1236 0x2e143d9876b098e 0x135a1d5c7b50f4e)) (q (w 0x119429e862f069e 0x172443e865b0672 0x1ed432286430c7a 0x1e9c3b5891b0972) (w 0x8541d582a28673 0xaac15e83390a0a 0x2c940a18b850e42 0x1ed40f487b10f66))))))) (q (q (q (q (q (q (w 0x1dac19887531236 0x26ac48041e98f4e 0x1e440f48ab5060e 0xc4438e870309ce) (w 0x1ebc26e87ac83d3 0x164392431183d2 0xe0219cc1730663 0x7ec0fb849f09f6)) (q (w 0xc440f483388757 0x138426f871d0f22 0x129a2cdc1e90f5e 0xc1c38f870389ee) (w 0xeaa390c17300b2 0x1e440bb872100b2 0x7a43d784df0757 0x1ebc2d283110b36))) (q (q (w 0x9ac38a41e983d2 0x261c418431182e2 0x10e421f87a5067a 0x166e3da87a70f56) (w 0x1642d2c16f03f1 0x1ebc2cd86a08e2b 0x1e9c3da82b30f66 0xce43d646a18ed6)) (q (w 0x1d4c35084b909ba 0x16cc45b83008673 0xc0623785bf0b82 0xb3c2628227115d) (w 0x2c144ee88bd0602 0x23c426f87af08de 0x1d4c15983390f22 0x1dac3d3891b0f6a)))) (q (q (q (w 0xce658d85a48603 0x1ed43b582b30109 0x1ecc3d78aa9010b 0x1e9c48d87b50566) (w 0x1cb43d244c58ed6 0xe6c21c843f097e 0x22dc28185410a7e 0x16fc2e085b30c7a)) (q (w 0x1dac15987a70286 0x1ecc59287b10f6a 0xacc3d984c51552 0xc043b587a70f6a) (w 0x166c33341438ea6 0xa4c23782150a22 0x76c3d787ad0f22 0x22dc27084e509ce))) (q (q (w 0xacc2df85c10b66 0x50c38e87b50ea6 0x1e9c554876b03d2 0x1ed43a982b30f66) (w 0x246c04243018ed6 0x1ebc554876b0f4e 0x1d4c15987a709c2 0x1dac0a1871d0f6a)) (q (w 0x1eba042c7b30602 0x2140f481fd1656 0x137c1d587ac8287 0x216042814309ba) (w 0x1e440a1c3951731 0x1394273867d0f5a 0x2143b5871d0406 0xcf44fd408583d2))))) (q (q (q (q (w 0xc06061854483d3 0x14221d5c58714c1 0xf641db43a98752 0x234c4e444c58a2a) (w 0xe40fc4587916e 0x19f60ad88628b37 0x1a86063843f1425 0x21522c8c5910a99)) (q (w 0x16cc4aa471d9612 0x16d44aa47218b7e 0x9dc0ae82568e5b 0xc0605f830082bb) (w 0x11aa39cc0950a89 0x14123d3c54d0b96 0x186c0a5846b0a3a 0x1ebe02085508f57))) (q (q (w 0x161a457c7390a99 0x31c44e843f018e 0x7240e884cc8b0f 0xa4c0408aae9237) (w 0x27445314933852e 0x26ae0ca8a18930f 0x272636885190da9 0x28663f884df0f3d)) (q (w 0x88a510c2750d71 0x10fc3e145a38b46 0x14e42994a2b8ff6 0x298632582cf148b) (w 0x80c4a34a8d8b7e 0x10341c587a0928f 0x33a554c46308ca 0x150a067c54b0aea)))) (q (q (q (w 0x9b41ce85d5069e 0xb5c16d83f29613 0x2d1e0fc80a6964b 0x7f401c815b03ba) (w 0x50404085a283bb 0x168e02c8b008103 0x9c45b6c20705a5 0x26c4eb89e496eb)) (q (w 0x2e0621f854093af 0x1b025c2c03d10e9 0x11bc3fa4b8b857e 0x2e3e27184df0fde) (w 0x5b6471816d11c1 0x1b325c8c8a91581 0x56c4224b958952 0x102c1c489ae972f))) (q (q (w 0x1640fd42f185e2 0x2e161018b849737 0x1a325d5c4e70f29 0x2aa65548463081a) (w 0x2c663698b1905f1 0x11343fd8b1705f1 0x1e6a554caa91632 0x266258cc4e709ca)) (q (w 0x103c34d49998176 0x10fc1c58792975b 0x1a5a5d7c46308ce 0x1a6a489c9351226) (w 0x33a4b1c93512c6 0x24dc4244bb18e0a 0x137c355484987d2 0x84410981589767)))))) (q (q (q (w 0x2ed617782e08427 0x1f7a4ccc4411331 0x10fc33f48f391e6 0x10fc3b64bb78d1e) (w 0x2c3e58786f69773 0xb425ddc4df0f11 0x16d42df829703b6 0x1bba5dec57b0af2)) (q (w 0x5ac1184bbf969e 0x7840f280e88463 0xacc0638bbd10aa 0x11f423c852e9783) (w 0x1e9404d873a9787 0x15041a78a328f4b 0x22643fe4a338a7a 0x16aa5e2c12305a6))) (q (q (w 0x2e7a2d5c57d03be 0x92c0ac4bc79186 0x2f2606387308497 0x2e7a0cfc19f0fe5) (w 0x136c0ea4bcb865e 0x332019c0330352 0x14d2066c54b0aea 0x1b4a0eac275081a)) (q (w 0x9d43d044db9442 0x9d4591454b8e6e 0xe8c28445758e26 0x10fc3df4713843a) (w 0x32c2a84a218fea 0x7240ac40c98192 0x2f3608b89b88197 0x2f3e091811d0d35))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(12,12215115830),(21,819723859510845494),(22,309517654212968340240143351840),(25,71031328720401077758042257),(35,193138595101796551330933891082),(50,63475320946320323218677814),(52,114910844690588),(54,62871706699349633019265160),(56,14564114486),(60,4464548965583463874585),(63,846853145309220565352855535686),(64,34456821090472030252523530),(66,1753174),(83,1425454),(85,126456051449903),(90,936862535235526815),(100,14942272563558670942235),(101,1026919682966642856),(102,163425615864568328805763137546),(103,222849156487367541195838472202),(113,1026942225236975816),(115,212523165492200682788326650029407069528578917757329434),(116,37781330205425513064038426),(117,36574286084320138514137113),(119,73450951463264434129682638),(121,1282437145588709876344517400990511179273355296),(123,66498447071048940483936400),(137,10551785325185745502233),(147,79171347030045),(161,15503843473),(165,14905419600110310195234),(166,1053944579802652841),(174,11437526291494759424041),(176,1324114368627277863),(182,133604488495134),(187,127008761307311),(193,16617053857906804222971016431100248073),(195,1026938926433222798),(207,1053944579064004651),(209,10994736874783114616842),(211,1058442681200779430),(214,1058466322915647630),(224,128655074705455),(233,118211460325521),(234,113643491624268673533354039),(238,3288653839),(244,129207314809039),(248,792729752825061391),(260,247603725700719154157431570448),(265,125356406612113),(267,2028404386284037923462673126932490),(269,1094477526070509718),(272,11289920813158069854226),(273,11289920815357093109778),(280,73148535320217816925634729),(282,12618090910408166268950),(285,119861331779735),(286,114859759342597481028821024),(293,1103507265045233832),(306,1666430276136091730),(317,11806208973589042167833),(322,12214255646),(323,2028399433919380983149711151349784),(332,1418702609883824188),(368,12618090910408166268998),(369,14794739153262386675778),(376,3579060206902842753046),(378,1035945567341568064),(379,1468229558850879559),(380,12987052816778589241376),(383,69823878784448976383066262),(384,14351864159359312584731),(389,1715924790516842528),(392,1040432130981044275),(399,8412701699742960402574),(401,8966167083895043580058),(403,127007620407462),(405,133055538471123),(407,15089733922307694649371),(408,1053956124741853350),(409,14942272563556993196059),(410,12175328513094859710474),(412,101167352119471),(424,11806479223652350337056),(427,117269494144196338226946082),(432,8412701700842472407194),(439,37783211944482009621430304),(459,1544801199621603384),(460,109413152407694),(462,122105197422654854925770786),(463,102816485294234),(466,1067466924429287566),(468,7505328435577908255056601729613842),(469,269902968788123804504984715298),(470,12470512453668838203410),(483,13651153631026661310546),(486,37782510927659966457446429),(492,133605831123122),(496,14564262037),(498,10551893412126692425745),(506,1589821252104241226),(509,113808983597127),(527,29319845736440270149992480),(528,1697892797673570336),(551,2028478672963555933725056765018140),(555,14832844956),(556,36573843362462369485094944),(557,121510196510876),(559,127008023134391),(565,194620672491619),(566,1621353595046060072),(568,15705358563),(569,16242229475),(570,16242262243),(585,13651113095330674655303),(588,4219253764885110406635521900691482),(589,14020088509751536091179),(590,4464634531228745654297),(600,1621353597059530792),(603,128108541313192),(609,309521584070535900715809177632),(610,1094498968896454834),(619,1639370194860736556),(621,819740898450939932),(628,1837526928929177646),(630,14362288217),(643,111829918476942290041921591),(658,517249969341432039186687935647780430217282),(659,13724936101522781667380),(661,16443408564),(674,1751936541212688394),(675,114363102060686),(676,1769950939722170378),(677,927841584031473721),(678,14315123789751604543522),(679,2312442300355490579888528234397714),(680,1823994135250616330),(681,1842008533760098314),(682,15089887040847405711394),(683,3449143),(684,3514655),(685,3547451),(688,14430126223),(689,3481873),(690,8670987648019868377263),(693,3350805),(695,3449113),(696,3514649),(697,3547417),(698,6715425585332478287929),(699,3416349),(700,3383583),(704,6442917943),(705,3547423),(706,14499591230488700059682),(707,8458542304514273450104985848602655),(708,14794739135668052885538),(709,14499591248083033849922),(710,128452353245149422426865676),(711,127007486197902),(712,10884029392041627942946),(714,2150183021712667094620374800023562),(716,3350827),(717,96768768655375),(718,118761685909711),(719,3186995),(721,127007485984943),(722,100617126535310),(723,3383607),(725,10588683330128273858582),(727,3547447),(728,13893181599),(729,3383611),(730,3416379),(733,1062978719844098255),(734,932341340871843990),(740,3547457),(741,3187043),(742,247613398103517356855681761290),(743,963870386419318807),(744,1819510327638032423),(745,1765469334891249710),(746,14942313105852063088706),(747,15052993570294320398402),(748,3187015),(751,262473514573395310948597170186),(752,2711851),(753,1819512530419695662),(754,3252579),(756,3187027),(758,29319845722928921511723030),(760,36574286156395326617550880),(762,113810125045910),(763,3514711),(765,2842945),(766,1040450275608510671),(768,3514715),(770,1044962122311065775),(771,3579064710499651502097),(776,121510465020114),(777,29319845722916825340444701),(779,96768768655505),(780,729175),(783,123617129618052973334986786),(784,963220717485135060304172531784),(785,1040451374918820039),(788,3383659),(790,269902968788159846498022473772),(792,1418702609883955260),(793,100617260548239),(794,11806208973589243494429),(795,2454431560583041301546289728946210),(796,1053945129088696474),(797,129204361732238),(798,3383667),(799,3416435),(800,3449203),(804,120410483581133),(807,127008761307319),(808,133605831188693),(811,309521584070535900715876286496),(812,8634058125577939419334),(814,1967611635298214628990811881299983),(815,8296213655892576140887563882840074),(819,1711502556964552764),(824,27808651550416138681237526),(830,11437733493362508881970),(848,309514329630138465305336471574),(876,1753177),(886,133048558100567),(892,1562782060006162458),(897,127006882013350),(905,111829881506892948957519927),(906,113811735838895),(909,16926990841650492131713038),(910,708154901664426648692720926751),(911,8375664079363223412878),(912,11843327642267988451354),(913,118761685901462),(914,1053944579131490446),(915,1414215499172503594),(916,127558852665527),(918,15385102504420222361626),(919,972895727750733974),(924,117570471175457090184601610),(978,8043744286519219970071),(979,262474119626695491017844785186),(980,1445724207648178236),(981,549957784193497929607120731413282958934050),(983,122406174417886809864421391),(1022,11437373169657520111647),(1023,1040428282691272873),(1024,113813011112078),(1025,2629919),(1026,1445673074652561430),(1027,15435874393),(1028,11437373169657520209951),(1029,1292568831210160160),(1030,10551947470165694996502),(1031,1589806406348177440),(1032,1292568830941724704),(1033,3449209),(1034,8670960626971927077021),(1035,837722313356206107),(1036,1094503917638443206),(1037,284755528881373903497283764246),(1038,3088737),(1039,128656686366774),(1040,36574286124865180886564896),(1041,12986944725439260139551),(1042,2892063),(1043,3088695),(1044,13023964332520536506428),(1045,2892091),(1046,36574286084320138245832736),(1047,1058472916629209118),(1048,1058466873409683663),(1049,100615380738099),(1050,1094495670428688586),(1051,113261911916591),(1052,8523422700980246069390),(1053,8412692695292820635790),(1054,1053908840372248633),(1055,916177787583101432530488442964),(1056,118209782366383),(1057,129758144512043),(1058,1058448728514674830),(1059,1058459724436398255),(1060,819741999438946327),(1061,1094478076094898346),(1062,309514329630174497402702397472),(1063,86441553801713007995387935),(1064,114363101986887),(1065,128104850071694),(1066,10551947470165694996494),(1067,86441775180659589822799886),(1068,86871082803233),(1069,12987471686730588627024),(1070,127558852591791),(1071,282280554095039643588122443794),(1072,968374535870169230),(1073,11437526296992653131814),(1074,1094498968695120022),(1075,16443408569),(1076,11806479192865622130736),(1077,12618009843415447429145),(1078,10551974489564368805902),(1079,2629947),(1080,309514328670813196232205615135),(1081,1445673074652528654),(1082,19647258394216945615552526),(1083,26599578080260235488075790),(1084,932341340871843994),(1085,133605831155925),(1086,3514721),(1087,2892097),(1088,1445708812874547232),(1089,1292586425543950368),(1090,3121473),(1091,29319698112935438443741216),(1092,3383643),(1093,96718677547955175890878481),(1094,299610809205174961963494801433),(1095,2580767),(1096,1053941280395296874),(1097,1040449725382910154),(1098,36574286156372784414244886),(1099,36574286084320138514333728),(1100,2629943),(1101,19647073926779507122053142),(1102,1414228693312036890),(1103,2810167),(1104,1292563883072208918),(1105,3449175),(1106,2810143),(1107,26599578080272879938953242),(1108,3383639),(1109,3088727),(1110,2547999),(1111,16616688722534411402086030355577626634),(1112,1040432131183337622),(1113,117659958714422),(1114,2892119),(1115,3416445),(1116,12214599737),(1117,932341891634380959),(1118,963869287847886934),(1119,14315123807345938333762),(1120,98967590600828),(1121,123617277192009961460531234),(1122,133606032556210),(1123,16309330098),(1124,29319845722916825407553568),(1125,1058448728581857446),(1126,1062978718233223343),(1127,932341340804694166),(1128,1094504467595583658),(1129,3416411),(1130,2842967),(1131,1094503917571162290),(1132,127006881996969),(1133,37783211921949165929889821),(1134,1044962120432017583),(1135,1040432130981970062),(1136,126457662914590),(1137,128656686170142),(1138,85766269542459),(1139,109412145684622),(1140,1053928081825734717),(1141,13824950319),(1142,13825851456),(1143,19647110820264355939139598),(1144,126458200178774),(1145,15369650290),(1146,846779546565255338),(1147,113813011112134),(1148,4612122915974116933661),(1149,15704260655),(1150,15704899680),(1151,14631010397),(1152,127007553347726),(1153,11806208971939372072977),(1154,544759813427198308464242081834),(1155,8634058125027915120782),(1156,3039553),(1157,1053962723422486682),(1158,37783211921949166198521888),(1159,3039543),(1160,118761685827751),(1161,12214345785),(1162,102816753819802),(1163,1445688469694595098),(1164,19647258443769736931311642),(1165,129206173704365),(1166,1094477526070542490),(1167,247607957051759260403119570954),(1168,13872496542212319518776),(1169,13872496542762679066649),(1170,86869271273502),(1171,1400686012351053880),(1172,66526896463929),(1173,128649974456375),(1174,13651153631026661179442),(1175,4464580488031405129753),(1176,571996609764109550677930729494),(1177,52174511276858908223245567086349860904),(1178,4362543159),(1179,117659958239255),(1180,19647258443769736394440730),(1181,96218677125262),(1182,581898014827530504505419604123),(1183,125358554357967),(1184,3121467),(1185,113810192195734),(1186,1058466322848465038),(1187,96718529974000387191210001),(1188,1589837195895308344),(1189,96216797241383),(1190,1058448728581857422),(1191,711635265403674654),(1192,103915594293390),(1193,96218677321870),(1194,11585073225236054728730),(1195,13893181582),(1196,16443408573),(1197,927808051544481870),(1198,1058466323049865370),(1199,1040455769877454919),(1200,1396207697464320022),(1201,466999),(1202,113810661957786),(1203,114363102445735),(1204,8080624275417260540046),(1205,1058449279075868826),(1206,1094495120404332698),(1207,1044962121573064870),(1208,14430126247),(1209,8412710711340798935190),(1210,936862535503962271),(1211,118211393175753),(1212,87420771614784),(1213,113813010833550),(1214,118211594494102),(1215,8966144560948835467414),(1216,1058448728716075162),(1217,118211594543254),(1218,1515693),(1219,1040432681274704047),(1220,13872496542762007986201),(1221,113643639274792352479641625),(1222,932356186829086879),(1223,1094495120471548054),(1224,1040449725315334227),(1225,1094498968963555482),(1226,1058466322915647686),(1227,1094503917571219669),(1228,29319808829410534100279318),(1229,10551929440923711389721),(1230,133056142303399),(1231,2842911),(1232,309504657042854804172140847118),(1233,1292566082363932698),(1234,16926990841650492131688462),(1235,11806479192865420607517),(1236,986391685037965471),(1237,1040455771153162409),(1238,1544788004408262688),(1239,29319698144468883111936022),(1240,27808651491856696322809878),(1241,29319698112917294823981078),(1242,29319698112917294823981070),(1243,133605361385687),(1244,10551803340134145040406),(1245,68916704768358342830153928),(1246,1040449725517127830),(1247,12765709902292852490266),(1248,1562802403186245664),(1249,29319845736440270149648410),(1250,35063091961364546388115530),(1251,32040297801471359153487882),(1252,1089956879851757596),(1253,936862535235395729),(1254,1099011914909311159),(1255,986376289995956366),(1256,11812593815),(1257,12765561280205473407007),(1258,96218408689806),(1259,26296202859679909463449626),(1260,127008090284182),(1261,26599578134303431016497166),(1262,127008761045161),(1263,127008761110697),(1264,12987052816778052313120),(1265,1044962121573015718),(1266,10551929453568162258970),(1267,1094504467595583690),(1268,8929066404873313271962),(1269,52780249374743),(1270,1589839395724034140),(1271,1089973926376063130),(1272,8929206034605851328662),(1273,127000640020519),(1274,15975443353523779272733),(1275,14020088505352482938909),(1276,14497276114),(1277,13960339658),(1278,118211594543306),(1279,1777869),(1280,127008023134358),(1281,29319845686869884500393998),(1282,13356171447),(1283,70730683825120790760251596),(1284,133605831114962),(1285,8966176092744169717970),(1286,113812742217870),(1287,2515308503280075497729613917339700),(1288,824256049930616982),(1289,29319845686869884500394006),(1290,109413689344166),(1291,126456051654710),(1292,133056612122738),(1293,133606435258599),(1294,15571149026),(1295,15503999081),(1296,1053962166686457949),(1297,126457663111222),(1298,1950162546862784544),(1299,10738720922),(1300,102815075917981),(1301,119854821285981),(1302,1094498968359354550),(1303,13318999627365622546498),(1304,36573216146123571549315086),(1305,63140865388218089759925032312006836290),(1306,259998239548003133278107533346),(1307,1666447868389384290),(1308,87971601760401),(1309,8634058125027579388063),(1310,10551929440373620023313),(1311,113811735707807),(1312,32947139645564276338475018),(1313,127007553347599),(1314,113643639274780257918885944),(1315,120410079993883),(1316,10552235715936553009183),(1317,118761685434451),(1318,3039579),(1319,1089973376687399062),(1320,1026938926433427615),(1321,1094498968963571893),(1322,113652309244507546731610184),(1323,8966135553749580988598),(1324,777500098112323837167787278395),(1325,11806353092076122865689),(1326,8929206035155875692742),(1327,1540347076943732806),(1328,8357145076113027251948350610014240),(1329,1040432681274695830),(1330,981899631624142864),(1331,8634067138824441004186),(1332,11806208973588706598929),(1333,1094477526137757862),(1334,129207784661197),(1335,118211795869846),(1336,1026942225773822109),(1337,127008090284191),(1338,1589839395187032124),(1339,1089973376687325334),(1340,1089998115900416159),(1341,129207784562893),(1342,11806479192865622130720),(1343,11806479192865622065184),(1344,8929070911221921120426),(1345,127007553347743),(1346,1058470170803519662),(1347,115459191160925),(1348,1094478076094898330),(1349,9003105606939157643476),(1350,1020100375767547252664519032864),(1351,932332544577454225),(1352,1044962122311327951),(1353,1040455773166624934),(1354,1058466323519676623),(1355,129206173147179),(1356,129204025663563),(1357,8412701696994047139994),(1358,11437499272096421175334),(1359,846849518089030855946956030024),(1360,125908511481958),(1361,128107534688406),(1362,14020088512500852293692),(1363,36574286124867380446691360),(1364,106393072887286448926679072),(1365,93696068076206599713513494),(1366,10551929453568162258958),(1367,282280554205729115229634494482),(1368,113808983597131),(1369,8966176086146227331247),(1370,15503999119),(1371,101167352037535),(1372,133055739773139),(1373,6899906536318566621334),(1374,56524034363536096271450254),(1375,129207784546474),(1376,12617969311018801094687),(1377,702630267789516861),(1378,10604380193),(1379,12987070831177165439005),(1380,129207784284330),(1381,26296202859679909463449614),(1382,1089970077414260850),(1383,11812593834),(1384,837701420219359255),(1385,98967590600768),(1386,133605830893746),(1387,1094503917571063974),(1388,1094503917638443174),(1389,102816753819818),(1390,8375664084311025746090),(1391,121510666354899),(1392,837765749569536142),(1393,842269349196808334),(1394,119857237205085),(1395,85768417255452),(1396,119853277724761),(1397,96217939001494),(1398,118209245339802),(1399,309521584070576447957808644128),(1400,120406858768467),(1401,100617059385486),(1402,37782510941183411468107802),(1403,1089984367642452046),(1404,91819959640206),(1405,8670811983991813693582),(1406,1058470170803527855),(1407,15504023778),(1408,127005405601934),(1409,127008761053359),(1410,129207784300717),(1411,711635268088307742),(1412,2329486767356351424437063343924869841002446768916767563810),(1413,711622071800832030),(1414,990912328639144093),(1415,981871586695684126),(1416,711654509541335070),(1417,1094503917571219657),(1418,8670996655768945770638),(1419,927820696397815889),(1420,15436726319),(1421,12349530255),(1422,702614872478982169),(1423,101167352111263),(1424,114363102257303),(1425,98967590600824),(1426,188022327369750),(1427,53332555817024),(1428,1058470171273412785),(1429,129205167063215),(1430,96768768655511),(1431,1094498966815842487),(1432,711635267551420446),(1433,16242221173),(1434,1089970077414260853),(1435,124806650757288),(1436,8412557571359201657000),(1437,127007486197935),(1438,114363102191758),(1439,1099011914909573335),(1440,68915671624569631903293594),(1441,133603213639863),(1442,8412557571909225906343),(1443,96768164479022),(1444,103367622207080622914215958),(1445,1040432681274720431),(1446,69823878640316744065187990),(1447,1040418382992457758),(1448,8523364137141049614495),(1449,11437499272096421175318),(1450,927840490828922958),(1451,15705358383),(1452,981870484633411611),(1453,3039519),(1454,96768767647783),(1455,98967590600800),(1456,711654509138894875),(1457,6862891406993494630427),(1458,963872585442344983),(1459,1035926881885814886),(1460,87971601793167),(1461,52780920479775),(1462,11806208971938969419793),(1463,11806208974138932191257),(1464,129207784317098),(1465,8412557571909225906326),(1466,11806208971389213605905),(1467,777516413555760094553181634604),(1468,6442721311),(1469,19647110815760756311769105),(1470,15705161775),(1471,1099011913835569335),(1472,14020088509750865256508),(1473,96768768680078),(1474,19647258389713345988182033),(1475,11806461196059701379097),(1476,122408351372412926619615298),(1477,7600761188634916823101),(1478,1414224295198343194),(1479,133605897502799),(1480,15237406969485557424159),(1481,102816753729704),(1482,8338820125312871612444),(1483,1058448728514478119),(1484,127007553347729),(1485,113811198918822),(1486,788217906391629969),(1487,123315045737123898500644930),(1488,133605830910135),(1489,1751956333227474983),(1490,128655344214187),(1491,2535548817784198423396313035063306),(1492,113811266068646),(1493,13825212463),(1494,53332287348800),(1495,871575681714698272472981307409),(1496,539769060394598570915472228362),(1497,15704121368),(1498,12618469225971206258775),(1499,981863890114289680),(1500,981853444753825856),(1501,15704121411),(1502,86742825904327641916506138),(1503,711631420401696798),(1504,37782289463144991374442527),(1505,206716307021912),(1506,240186664156269352916145717279),(1507,20771215915288153484462613428554760226),(1508,6863008500583537827867),(1509,20771215915288153484462610128207863835),(1510,10551974491763392094230),(1511,6509830175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539022,get4 s2539022 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539022 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aba585c1231615 0x45c3484bd18122 0x1e82588cb11023a 0x1d8a5e9c69f0836) (w 0x106c3344bd58836 0x11945e9838b0d1a 0x4c43354bd788c6 0x1fea093c1270d22)) (q (w 0x1a625ecc6b10836 0x11343694bd597aa 0x1b0422687a297b7 0x118c21f8b1697bb) (w 0x10fc5ec4bdf88ce 0x103c3da4be197ae 0x2f6c3fd4be38d62 0x2f7e5f08bde97b7))) (q (q (w 0x2a125f0c0910d55 0x139c3714be5867a 0x8d4452880c97cf 0x2fae004821a97d3) (w 0x28225ccc3851731 0x2ba45d7487b90f6 0x2f5c5ef8bb70f8a 0x1d9406387c4975f)) (q (w 0x1e7c1c5868a97af 0x8c60a7823097db 0x20ea5f7c3030805 0x1394377483b8606) (w 0x2fce05d875497e3 0x1b125fac4e50d51 0x128a5fbc9b9101a 0x2ada5fcc16b0322)))) (q (q (q (w 0x27451c4ab782ea 0x2ff61da856097f7 0x2122191c4810645 0x844019484984aa) (w 0x84623d862c8067 0x2ec21d5c47b0755 0x47c5c2462d8f06 0x2ec608f8b7a970b)) (q (w 0x143a0a0c141042d 0xb1c019421788de 0x266608b89988067 0x299a1e6c12d0799) (w 0x242c1dc83d705d2 0x158400689f08773 0x7360e6815893e3 0x2f636680bd0f79))) (q (q (w 0x1d5a465c1631195 0x1fba3a9c753081a 0x1faa533c7f509ba 0x1e525ffc7f109ba) (w 0x1e8a600c7cb09c6 0x138c3434c0389c6 0x10343da4c05807e 0x10fc23147b58fa6)) (q (w 0x1d7c26e875c980f 0x1b3426e86ce9813 0x1ef426e87be9817 0x303e01e8688981b) (w 0x1b1a608c43f0f79 0x2e414a4c1395ce 0x292a60bc2b9182b 0x137c3cd4a4b880e))))) (q (q (q (q (w 0x300e60187ee9833 0x22f4591840d16bd 0x306e01c894496bf 0x30761cd84391061) (w 0x1c9260fc7530ec5 0x6940ac4c2182b6 0x2f3c58586de9847 0x309e0988676984b)) (q (w 0x30a63a681330d31 0xc2e21f830b1701 0x10d41cd84390bd9 0x309c34d45ed886e) (w 0x10341ff8084984f 0xf142ef4c2b880e 0x1b8a1e2c42b0852 0x1a422efc7690246))) (q (q (w 0x1dda616c12d0266 0x2d5c0534c2f89ba 0x30ce26e86f09863 0x29a617cc2f0ee9) (w 0x13943de4c359632 0x2bbe21f8aee986f 0x1aa261cc4e50fdd 0x2db261dc6ab09ba)) (q (w 0x13943ae4b6d8502 0x1d742718750987b 0x3106271869e987f 0x58e106816303e5) (w 0x1faa621c4e5014d 0x14641b74c4589ca 0x31262728774988f 0xe2c33a4c4b814e)))) (q (q (q (w 0xbd617a8768989b 0x1fa2627c2030d0d 0x24fc1be4c199832 0x299c15f8c0a98a3) (w 0x315615c8c4698a7 0x1e72415c82b052d 0x306660c84dd09c6 0x19a2619cc330ddd)) (q (w 0x1152334c1350266 0x14c49d46518ca2 0x316626e87f298af 0x316e3d084e30fd9) (w 0x161a62ec4e50fd9 0xa5262fc5b50566 0x171c2dc82cf1066 0x2a1418384729067))) (q (q (w 0xcc2630c33d128a 0x63c6114c6382de 0x260a632c1f903f6 0x8c21ddca6f0776) (w 0x2cc4aa42319356 0x29be4e88a6e9357 0x173a500c08b1401 0x22c4de45cf9092)) (q (w 0x28e604f8a389093 0x17d2397c09f0e5d 0xb744e34c67813e 0x31a64b18732938f) (w 0x31ae00680090805 0x19aa636c08f0d61 0x10a2637c11f022a 0xfc3474c71818e)))))) (q (q (q (q (q (w 0x31d6159807898e7 0x1f343bb87f30d56 0x31e603c869e98ef 0x1dda2efc5df0f29) (w 0x1a8a63dc7cd0246 0x1edc3e1876d18ea 0x31fe63d86f098fb 0x32063bb81330d55)) (q (w 0x1a7a641c2791261 0x321e3d08c858506 0x32265b7808f1009 0x322e17282e708a9) (w 0x1da41598c790f41 0x31da63cc4390f2a 0x31de63c843909be 0x1a0263ccb7d014d))) (q (q (w 0x4be33486a5025e 0x2102334c4df0eed 0xd8c1ad84c90a1a 0x2841ff83d708aa) (w 0x3bc5ef8c00991b 0x11542e3836310fa 0x27e448983d714fa 0x30d421c8c7d191a)) (q (w 0xf5c22a836301de 0x4dc3974bdf93f2 0x2f7e63b845717be 0x1cbe5ef81110e5d) (w 0x3bc5efc4e30ee9 0x27e41eb845506c6 0x1cbe63b872f0ed2 0x132263bc4df0f45)))) (q (q (q (w 0x38c22a8363171e 0x31dc3fa89f907ae 0x1cbc3d187e71916 0x19a6334876881c7) (w 0x1cbe3df84df0f25 0x317c5c7c5c114f9 0xf9263bc7950a96 0x1f343448c5f0af6)) (q (w 0x2e3a63ec0c709be 0x1d143f98c5f04ea 0x2e3e63b84df0f9a 0x9ac0f981991271) (w 0x30645c7898702e2 0x31c1598b7d014e 0x11bc1b186509273 0x227428940ef81de))) (q (q (w 0x19941eb83e30ab6 0x13441b1854308aa 0x220c1f243e38872 0x2f7c3b443e58716) (w 0x1e4c27187bc8ca3 0x31c37c8c70913b 0x170462f87948df3 0x7f41078a7f18fa)) (q (w 0x24e65be80a71272 0x24e42ef84df18f5 0x133249cc16d0cd2 0x11541f1819906b6) (w 0xe6c1eb82b30df2 0x24e407789f90ca2 0x38c21c816d018e 0x1efc07787bc81c7))))) (q (q (q (q (w 0x38c3c984df09c6 0x1e8c26f87f481c7 0x3bc27187ee87c7 0x38e07187a307c6) (w 0x57e13b815f04b5 0x15ec2c3c5b50b0d 0xf7464584228df3 0x274a071c0e307bb)) (q (w 0x1f32211c1231382 0x45437449399902 0x2706588876f0d8e 0x30943b78b6b0dd1) (w 0x1e5426f87cc9623 0x2e3e45080fe96d7 0x1dba5efc27d0a99 0x31de0978c5f984e))) (q (q (w 0x1e8a63dc91305a5 0x137c3af4b8b9716 0x139c0534c7d8ea2 0x32361ee8a729917) (w 0x2762611c2291845 0x4e41078c8f93a2 0xf761ee8c79191a 0xa92646c0e318f9)) (q (w 0x40a611c2a71846 0x16bc12d82d303ba 0x185404785c90b06 0x152c39b8baf0d3e) (w 0x40c10288ae9923 0x22dc11e8b7505a6 0x185430585c90b06 0xfc1f28465018a)))) (q (q (q (w 0x1a243a282750716 0x2eec38587d90fe6 0x5b45b58c9109be 0x323451484390cd2) (w 0x21021f2c45707ba 0xf941f148af8456 0x185a1f2cc8d115e 0x137c448461782e6)) (q (w 0x22be10786169123 0x22bc56243e587ca 0xf746468a2907ca 0xf7663c872f08ae) (w 0xf960ba80a30435 0x306222bcc290ead 0xc2442e43dd87ba 0xc240b984a89453))) (q (q (w 0x2eee0688aec96eb 0x38c1ee80ef187d 0x30a60fe8ace81c7 0xd6e1b1835b1199) (w 0x30d21b1c3d70c21 0xd8c22a80e306b6 0x19b2071c3dd01de 0xb4a077c6b30252)) (q (w 0x179431541299852 0x1f4409186f486b7 0xf760fe889a86c7 0x11563b488ef0dc5) (w 0x1e82077cc6f01dd 0x137c3f945e595ee 0x250455246118f42 0xda4501462b852a))))))) (q (q (q (q (q (q (w 0xdb4232436986e2 0x22242c186090202 0xda61b4842b0c06 0x9a413582151231) (w 0x2bca1b8c17114c6 0x24435648cd8012 0x25060fb80a69233 0x173e49b85cf0db5)) (q (w 0x1d72501c8a507e5 0x2d8a57bc6cd0572 0x40a5b1c0ff101a 0x244f84c29807e) (w 0x2896512861493e3 0x29f261ac87f08cd 0x402637c8551006 0x29a605c8a691006))) (q (q (w 0x1ab2391c0a30e45 0x119263cc7f70836 0x402646c387087a 0x3545a04c918172) (w 0x324e09986ac9683 0xf0e1e180830b99 0x17361e880750b99 0x3fa61acc351205)) (q (w 0x1d604680ad00ea 0x1f02046cc930ef1 0x2343e74c93818e 0x32560d58952811b) (w 0x1ff264bc59d0f61 0x265264cc57d0aae 0x230a190c3250642 0xb4c167832582f2)))) (q (q (q (w 0x326e21f8426932b 0xe0a64ec2350ed9 0x5bc1334907920e 0x22ae4558988993f) (w 0x22aa650c5190ef9 0x109a455cb490a32 0x12a2651c5f311a6 0x13dc2514ca582e2)) (q (w 0x4165018104994f 0x29a654c3a30859 0x267c2164cab841a 0x18ee31d8158933f) (w 0x1cca656c1fb014d 0xa5a657c69b0126 0x31a2658c1c7037a 0x21140534c699226))) (q (q (w 0x31c4cf88549967 0x32de1d18428996b 0x1dbc3ab86350d8d 0x2fdc5b187549973) (w 0x2fde26e87cc96c7 0x32ee047811b1135 0x1da2644c11b1911 0x6ac0944cbd990a)) (q (w 0x32fe048869e8253 0xfba660c54b0ed1 0x68a661c4130122 0xa41a483350bc2) (w 0xa54638842d0372 0x190c2ad86010536 0x6e606385090c8a 0x29a19ac11b1335))))) (q (q (q (q (w 0x178648183498252 0x23ba408c8110201 0x5cc5cd4cc584e6 0x28d60c08a34998f) (w 0x205233ec2150cf9 0x12f4215481594e2 0x2a5c14b4cc98a86 0x29a4fbc2b913ee)) (q (w 0x102c2eb4a979736 0x103c2334ccb8812 0x119c45a8234999b 0x8fc48f4ccf881e) (w 0x1d4056817f037e 0x2f7a0bfc0af05a6 0xb441678205040e 0xe341c788be847f))) (q (q (w 0x2f7e08a8634923f 0xb3a668cab511bd 0x2014167417f82fe 0x15f44518cc299a7) (w 0xe8c6514cc38746 0x111c3674ca385c2 0x9d43a64cd58fea 0x2345564cd78ec6)) (q (w 0x1dba66cc7470de6 0x24a43e84cdb979e 0x33761a983aa9253 0x16d445b849b0525) (w 0x1ffe10687fe8937 0x337e1f8889f16a5 0x226453e4ce18126 0xf041d64ce396a6)))) (q (q (q (w 0x1ab21d6c3f107e6 0xdcc1f843c184e6 0x339e41c87b099cb 0x339a674c2ad0295) (w 0x339e3ef808b0136 0x33ae379886d0d59 0x2002036c35900d9 0x23c4774801867a)) (q (w 0x16c66c4ced84e6 0x26c5018aac99df 0x10d422d843699e3 0x33ce105815888b7) (w 0x33d6112816303e6 0x2e0266dc11b19b5 0x1daa442c2d1110a 0x1ba264ec779193a))) (q (q (w 0x2b0c3b74cf7961e 0x1bbc5c286869587 0x6ac2654cf98eea 0x33f611584c499f7) (w 0x22c16788050de9 0x2016535821b04d6 0x22c16788730de9 0x21ce535821b04d6)) (q (w 0x29ae0c5891502b1 0x103c67fc09307e1 0xe0c1ac83809a03 0x341600989669a07) (w 0x31c663885011701 0x16d446988b7052a 0x10fc42a80c70af6 0x297e1778a5e9a0f)))))) (q (q (q (q (q (w 0x4405384a71631 0x63c0ca821b13a2 0x1e4a684cb4302d2 0x2cc06a839b15ea) (w 0xa24127891516fe 0xf343608b431a12 0x103434f81330506 0x1e8c3b487950f22)) (q (w 0x310c3cd4d098f42 0x342411583e51082 0x342627287ca87cb 0x18b2685c4e1014d) (w 0x251460380750082 0x1b6437a8873100a 0x4404e8009014e 0x21f410d88cb0146))) (q (q (w 0x63c07085790ade 0x16fc2e185c702d2 0x93452d81590592 0x8ac463828b0556) (w 0x26143fd877b04d6 0x1c8c36c462d9686 0x171c43e8467080e 0xe141ca868d0bc2)) (q (w 0x18b442584c713f6 0x1dec5a1826b1742 0x18b65d084710d5e 0x129c00484f51201) (w 0x20160ba83070436 0x4d41b18bfb0d19 0x18b63bd862d0222 0x21ce0888a3f1589)))) (q (q (q (w 0x4444398bfb1849 0x4c008821a9197 0x30960b78c42930b 0x21146214d0d8eea) (w 0x3434621c21b0012 0x34365d084710eea 0x28962338a251095 0xe041c18385098e)) (q (w 0x9ac05180090db2 0x2892687c9851686 0xe1404284c7081a 0x2c68281870706) (w 0x232c6868d0f04d2 0x9ac11588c70c5a 0x2e8440284711686 0x30943e5462d930a))) (q (q (w 0x11c431687cb1886 0xf94316cba1100a 0x20160058bea87cb 0x72c5358b371189) (w 0x9340c5822b123a 0x72e5e78b788317 0x98c134818b1511 0xa7c567418b8456)) (q (w 0x231620684628457 0x35c02a809d021d 0x73624181cc9197 0x2b22512c39b1721) (w 0x46c6764a6b8352 0x165609f85949513 0x28d2534c11514d1 0xb6c1e14a3588f2))))) (q (q (q (q (w 0x265609e89948787 0x2c221e2c47d0789 0x202c0804ac98596 0x212405c03d0406) (w 0x1645c14b0993ca 0x2e0e45d80a696f3 0x1b6a5c8c40d154d 0x7fc51a494f929e)) (q (w 0x2fae43f88c4979f 0x166a0eec1dd0ff9 0x9e4553459b83fa 0x2fce5ac8bf2984b) (w 0x1622621cc730ded 0x1a8a639c201047a 0x11942078be3087e 0xda25f1c3e908ce))) (q (q (w 0x25246034ced8176 0xacc37c88569293 0x215e047869e8df3 0x3416351808f0e75) (w 0x1fec35889230e95 0xa0c3b14d0d8fa6 0x31c3a84d0f8d32 0x2842688c6e30f26)) (q (w 0xd8c3bd4a118312 0x344e4a786f486c7 0x14aa66bccd70e61 0x9d453e452b87be) (w 0x345e047869a9a2b 0x1d9268cc43f0f45 0x346e47286bb057e 0x33ca68ccd190f25)))) (q (q (q (w 0x80c33f4cf3841a 0x347e09b8bfa9a3b 0x10de21a8ab9086d 0xeaa016c2b30059) (w 0x73426741c7838e 0x13843bb41cd8992 0x29c04f88ce9573 0x348e21283429a43)) (q (w 0xe0c1778bad07e1 0x119430488a91a46 0x444053805b087e 0x96a691c76b0116) (w 0x31a42288b0d1842 0xe6c04e87330276 0x18242d788a907de 0x1db45d684670c2a))) (q (q (w 0xe44690876b1a46 0x233c045893f072a 0x29c02d83850ee6 0x30ba1c8c1110972) (w 0x25a2228c72502e6 0xdfe02d837f1642 0x75c1c8c3910ef9 0x25a61bf876f0eee)) (q (w 0x35c217897b0e49 0x1dba4b4c05b12d2 0x257459087770722 0xe460eb88cf10f2) (w 0xe4406b805b08a1 0x664415846488a3 0x1df40fd876f0572 0x20c41c280130872)))))))) (q (q (q (q (q (q (q (w 0x44422881ad128a 0x35c3a680b300b6 0x11461c880d30d7a 0x3c00889450e49) (w 0x35c22889431057 0x25a21c8c05b0722 0x16c4678011128a 0x1a40fc44518722)) (q (w 0x10bc1bf83830026 0x114402d80d30722 0x43406b882a80d3 0x1a602d80690216) (w 0x4341c084fb13a1 0x16c086801100b6 0xe8c496877c86ff 0xe463a6821d0ef6))) (q (q (w 0x9c1c8828b0199 0x109c21487330132 0x222431e8873193a 0x4ac09086091152) (w 0xe141ca867708c2 0x23b41d183e909fe 0x1dbc3bd840d01e6 0x139c270876d0dfe)) (q (w 0x3363b380a709ca 0x1fe2095c0131089 0xa5c14d82b3043a 0x11461bb8b288723) (w 0x11863a1809b0ddd 0x20ae1f788a516c5 0x2e7a452c0591001 0x25a623184670712)))) (q (q (q (w 0xa4c01281b70b29 0xa0c37a4b0d852a 0xc4c0734b298d26 0x2eb60d8884a81cf) (w 0x101c20689b70109 0x113e1a9844e9843 0x1aea64ec3a30939 0x2d643aa80bb16c2)) (q (w 0x1dec5b786ae8177 0x1a8c139876c96b3 0x2f265e4873a96c3 0x1af2598cb310de9) (w 0xdac4114d218506 0x18242be88a307e2 0x39c2314d238af2 0x182416882cf08ca))) (q (q (w 0x15ec2bc85770b7e 0x348434840e78562 0x1dec4b18a5a8aef 0x275c37449638d5e) (w 0x13c42664a5b8e7a 0x4c4834d21867a 0x349e02d81fb1a4b 0xc8654a832105d9)) (q (w 0x2e5e01c8b970e99 0x16bc436880d04b6 0x301c3be4d298b06 0x106c69486151a57) (w 0x23c66d8c690ef6 0x33a694c69b0e66 0x3fc03a8b53003e 0x160c2b985af10da))))) (q (q (q (q (w 0x146456385330caa 0x106c37f87670efa 0x2e5a03ac08f19b6 0x16bc436825b16a6) (w 0x1d2067c08f0b06 0x1dec69480cf0c2a 0x1d634d8c690e66 0x33e32a8ca11245)) (q (w 0x1045cbc3170b99 0x21b407f80af015a 0xd3406785830ae6 0x1d9c3b8846708c6) (w 0x23c66d841b0dfe 0x21b40f3825a819f 0x33c30a85830b5e 0x1a6c0478075014e))) (q (q (w 0x1d663487330ef6 0x1df2067c299052d 0x29a14cc6bd0572 0x139432882b980b2) (w 0x3456b886d8eea 0x121c3284cdb8016 0x34b6462877a9a53 0x141a697cb150ed9)) (q (w 0x2c4c17645078a32 0x21740534b13932e 0x18542ad82929a63 0x279c1bb88189a67) (w 0x27f41ea8c6a86ef 0x1dcc49f83050706 0x13d41bb8c4887ab 0x10fc066437789de)))) (q (q (q (w 0x26d2066c76f084a 0x1dbc36f8ac5007a 0x25e42c749fd8cee 0x2cc1b3838513fa) (w 0x163c2d180a68b1f 0xf54239876b081a 0x13ec19e83610992 0xe4c1ca877b0ede)) (q (w 0x1cca2c7c4ef0ee6 0x26d44f280390b4a 0x103423386150b06 0xbc2c645a58ef6) (w 0x15345cf88bf09aa 0x9bc17985450aa6 0x26bc0af80830076 0x26c5608aad0ffa))) (q (q (w 0x5bc1c18733065a 0x1640fc815b0026 0x1bfc3b387710eea 0x16bc2c1860f0efa) (w 0x119c30488a90c2a 0xbe2d2877b081a 0xcb42e984d30981 0x1534250838308d2)) (q (w 0xbbc3b485450a92 0x20c01d826f04ee 0x2ab43fe89af1852 0x664399809b1582) (w 0x7e40fb815b02e2 0x1df437f87670ee2 0x18542d7858303ae 0x119c30486291152)))))) (q (q (q (q (q (w 0x2372041c487081a 0xe45568733001a 0x119c30a85830106 0x1da2041c385081a) (w 0x57e3ba84e300b2 0x160c556816f0e65 0x1dec20684670c2a 0xba0afc15f03f2)) (q (w 0xfc3b4893f077e 0x2b142d2808302be 0x13ec1c287730dbe 0x19dc3bd876f09ea) (w 0x20e4b281f8805f 0x2cc4df832d12f5 0x1df4034876d0106 0x103423386091112))) (q (q (w 0x7e43b783850ef6 0x20e328805b09f6 0x20e04180551601 0xbe27d802f18be) (w 0x432041c4fb0105 0x13c041811113a2 0x2c44041c02f09f6 0xbd432e815e84df)) (q (w 0x1b7c13785a50c2e 0x103401783950106 0x1dbc27d838507d2 0x28a4328402f8ef6) (w 0x20e017876b09ea 0x20c3b98a6f127d 0xbe27d802f0ed6 0xbc041c39511d9)))) (q (q (q (w 0x1db20afc76f184e 0xddc3bc858f019a 0x29c3be84e10eee 0xde441c40cd805e) (w 0x1dcc272877507aa 0x27c137c02f014e 0xbd601788ec85e7 0xf54232833d1771)) (q (w 0x13842bc87770c12 0x1dac137808b0206 0xe1401e82f5019a 0xbc053877d0ede) (w 0x1b7a0afc67702be 0x3343b5815f05e6 0xbc041802f11da 0x34c5b489ce805f))) (q (q (w 0x3360268a0c8107 0x1dd427289d5014d 0x13406683070026 0x44451f8b10819b) (w 0x364538883082bf 0x9be1738b150766 0x29a173c0c70859 0xbd655c82f398c6)) (q (w 0x1b7c1bbc09d0be9 0x1df21bcc0b3018e 0x182469543d5937e 0x1dbc20783d51112) (w 0xcb451f81110d36 0x1d3419e876d06f2 0x152651e869a87ab 0x89c679458d8b06))))) (q (q (q (q (w 0xe8c3bc85150b1f 0x1634301842d0736 0x1db41bc83d50dbe 0x1dcc196833d098e) (w 0x1640fc874d0cee 0xf5617a816f1736 0xa6c2dc85590a91 0x6643a68677042a)) (q (w 0x34b22a4c16f1736 0x18543b78873164e 0x25d22c6c6770b1a 0x163436f45a5805e) (w 0xf561ea876d0b4a 0x1b7c008854904d1 0x5bc1ea8069128a 0x34ba1eac2f500b2))) (q (q (w 0xf543b980b306f2 0xde617a874d00b2 0x312c1eac02f1201 0x2c66d8a768a93) (w 0xbd41bc85490012 0x192c650853085eb 0x8543bd85090c7a 0x9a4255846904d6)) (q (w 0x21b43948ab51636 0x1de41d180090016 0xde61b382f507ca 0x29c1bc83d51891) (w 0xde63b6876b019a 0xde419e802f13f5 0x1dac06682f5108e 0x11d43278c2e805f)))) (q (q (q (w 0xbd4017836707ca 0x30ea066c76b019a 0x30cc2df8579066a 0x2cc06a80ef05a6) (w 0x7f41358c65122a 0x22343e542f583f2 0x1f321bcc6a90fda 0x13743f986ab111a)) (q (w 0xe1442c861906f2 0x7f4112825f1642 0x11d4327805903f2 0x5bc1b383e5108e) (w 0xde4106815886f3 0x1640fc8b9b034a 0x5bc46582f502de 0x211c23a864f00b2))) (q (q (w 0x1f6a17ac36707ca 0x11d432787d709ba 0xde61b383e5108e 0xbd61bc82f50109) (w 0x2d5a1bbc0d706ed 0xf9423a83798c9e 0xd9c06682f5014e 0x27ec27a872887ab)) (q (w 0xafc3f74549867a 0x139434386cd1016 0x35407780b3014e 0x15245f8833d086e) (w 0x33417a80a707aa 0x3be1bb836707ca 0x4c0088abb099d 0x15244a2843708e6))))))) (q (q (q (q (q (q (w 0x1341b383e5067a 0x4c4ea8c3085eb 0x11d4327804d0702 0xe541b383e505ea) (w 0xafc36640ef81de 0x6545c942f58fde 0x24044fd8b1b098e 0x1ca4327847509ea)) (q (w 0x2ce21eac36707ca 0x24319865914d6 0x13d4172895705fa 0xd9c1f28473096e) (w 0xf5407781950902 0xbf620683ec85cb 0x2c6c50284f50701 0x65c59c42e585ca))) (q (q (w 0x2dcc5a2800304c2 0xc27287d68007 0x211c05384fb14d6 0x340c1c083830686) (w 0x11cc0778b1b140a 0xb941b383e507aa 0x4d421f8b908007 0x1f243f387e31666)) (q (w 0x17820cbc6850f76 0x146430a8bff0b92 0x2852130cb91118a 0x211c6328907044a) (w 0x1fb2112c05902de 0x10fc272868704c2 0x21cc6848c39186e 0xf940cb8225014e)))) (q (q (q (w 0x214001826b06ce 0xe1ea80ef019a 0x1eb43f682f90f95 0x9a40ca8b38832f) (w 0xa112c48104ce 0x21441704261872a 0x192c4c58c3885cb 0x311414182e51152)) (q (w 0x13436c8c37010a 0x3345fa80ef0006 0x18b4053826118ba 0x3bc130890081df) (w 0x2752077c003009a 0xc02680ef02de 0x1362728b668007 0x3be53e88031019))) (q (q (w 0x151a130c03d0d1d 0x2f043de42e58012 0x28c4c143d58dde 0x3ae27680ea896f) (w 0x2b922a3c9e50d65 0x2a1a2a4c439086a 0x1b1a2c6cae5076a 0x137c36045a5985a)) (q (w 0x178603c86908ba7 0x2a12307c9f90109 0x138436686cf08de 0x7e2316c0a709ca) (w 0x18ce0b98ab5194e 0x2e4468d8cfd09b5 0x1b5436288ff0616 0x10341f486bd185a))))) (q (q (q (q (w 0x2e7a32cc6d30d8e 0xfb4431830d132a 0x2a1c152839b042a 0x103436a86bf0d92) (w 0x151a32ec6d30d8e 0x22a432e80b301ae 0xaac2e485830b5e 0x225c41086550c96)) (q (w 0x1ae426d8b910a66 0x103435e8c2d1742 0x151e32c86d30d8e 0x151c68d8577112d) (w 0x1b1c20686bd185a 0x15dc36945478da6 0xc3403d8ba68cb3 0xfbc4628467004a))) (q (q (w 0x21f414a829307da 0x16fc2e385b31152 0x196453e465d881a 0x1b2435d8d1b0cba) (w 0x30b436a86bf0d6a 0x85436986bd0d8e 0x145c287839b0a22 0xbbc5ca465d8a8e)) (q (w 0xfb40ea815b0922 0x169c454881310c6 0x103435e85bf0b86 0x28d2342c6d30d8e) (w 0xfb40ea8491061e 0x16bc454881310c6 0x118c30a86090c1a 0xb3c16982bd0a72)))) (q (q (q (w 0x2e8435c84db0d0a 0x143c10a839b0cba 0x151c28b85230a22 0x1b5436986b5081a) (w 0x124635e86c7185a 0x107c03d80270a89 0xed436288ff1386 0x22c2a688651412)) (q (w 0x1b24431825902f2 0x30b436986bf0d6a 0xaec24880850d8e 0x136c35c86d5057a) (w 0x143e35e8d1b1742 0x21f43258a4508c5 0x1b4c28785ad0b4e 0x136c3638c2d0daa))) (q (q (w 0x143e35e8d1b1742 0x301a29cc87b13f1 0x30b436a850f101e 0xed4362839b0d8e) (w 0x136c24880850a72 0x143e35e8d1b1742 0x107c28780270101 0x239415d8c131386)) (q (w 0x1b1c61684ff0d7e 0x1b1447f839b0d7a 0x12440428539076a 0xed447f85e10daa) (w 0x1af424880850a72 0x1b02013c6d30d8e 0x139435b449189c6 0xb4c0ee8aac8a1f)))))) (q (q (q (q (q (w 0x7762e485830b5e 0xcc436045398caa 0x86c27084df0d6e 0x9c23781750d9e) (w 0x1adc6798ba88663 0x89c27184e50d82 0xcc436686cb04d2 0x151c0b7850e8a8f)) (q (w 0xb92198c3310d9a 0x139c33586c1072a 0x143e04586bd1762 0xe0442e8c050d81) (w 0x7f427d84f711de 0x143c35b89d113aa 0x4404e85770d66 0xcc4045800f0012))) (q (q (w 0x1af436386d3185a 0x143e2d286bc8663 0x664260c4c10d9d 0x10c4151832d098e) (w 0x23fc29d82ab0c52 0x2a9c44b864b0872 0x9c23486d30a66 0xcc426d86d50d8e)) (q (w 0x10c628985170d7a 0x14ee203840d0c1d 0x14ec44b84311a35 0x1b1c36985130a2e) (w 0x14ee35e833109b6 0xbbc1b583830d81 0x21f41f6805508ce 0x171c361862d1152)))) (q (q (q (w 0x30841da842f0b7e 0x1aec06c80dd14fa 0x136c36a86c70da6 0x151e1cd86bd0662) (w 0x17860ee85f91581 0x1b1c36288ff1385 0x1acc2f086c28c5b 0x1ae431680d7076a)) (q (w 0x2cc35e833109b6 0xc1424845e18736 0x2144ec84030d9a 0x151c2f08407081a) (w 0x143c36386d30a76 0xcb426384c08923 0x21f423185370a92 0x225c2df85c70c52))) (q (q (w 0xa940cc82ab059e 0x9c23486d30552 0xcc426d86d50d8e 0x123417b44c18d7a) (w 0x1b0c2ed83ed06d6 0xc54225858d0b16 0x21f429a846708c6 0x171c29088a91026)) (q (w 0x29f444b85bf0b86 0x304c26086bb1a36 0x1b4c35f86c90736 0xcc426d86d50d8e) (w 0x1306248850f0d7a 0x2a1c28b8ae7154d 0x1b4c24884c10a26 0x1af419884db0d8e))))) (q (q (q (q (w 0x77c35b44918a1e 0x218c359810f00aa 0x17242d781dd05a6 0x1ae454384630c2a) (w 0x143c35e833109b6 0x12442868c2b042a 0x77636986c7004e 0x153424781df1745)) (q (w 0x218c29a82bd0302 0x16bc40982cf05a6 0x185430685230b92 0x29f2260c463154e) (w 0x35c35d8d1b122e 0x275c35984c111fe 0x1ad436481dd0166 0xcc426d86b90daa))) (q (q (w 0x30ac10a850f0d7a 0x1b1c01384910a1a 0x138c36641dd8da6 0x260c18485378d82) (w 0x14340ee8085080a 0x1302013c0270922 0x96461685a7151a 0x1b4c35a86c9042a)) (q (w 0x136c35c86d50d8e 0x9c04586bd0662 0x22a42e48a6083bb 0x178421844918bf2) (w 0x1af41558d1b054a 0xfbc361443183ba 0x1b5447f8491076a 0x144c1cd80270116)))) (q (q (q (w 0x1b4c21888970a2e 0x77435e833109b6 0xb3c2e3887d08c6 0xcc426d86c70862) (w 0x1b1c2878ae70d7a 0xfac31e892c804f 0x43a0eecce30b7e 0xcc602a816f157a)) (q (w 0x1b0400183770775 0xdde04e802709ce 0x2741bb83310d6d 0x1b5468d865686ef) (w 0x9c3688c130da6 0x1af41bb86590b4a 0x8541cd892c86ef 0x26a406b863d0866))) (q (q (w 0x346c325843911fe 0x195c2998aa70556 0x1b1c28786d51392 0x304c36980270da2) (w 0xdde35e837709b6 0x4a423a86331815 0x14cc68d86550b92 0x1b4436a89c90cae)) (q (w 0x10c660986d3004e 0xe1436781e90d81 0x208427084e711fe 0x9c36389c9154e) (w 0x1ada013cc130da6 0x15dc35e80270862 0x9e1bb89c10da6 0x259a1bbc87f14f9))))))))) (q (q (q (q (q (q (q (q (w 0xc0c5488a9309f2 0x130600781868863 0x29e2005ca930016 0x143665280110662) (w 0x9a450882450195 0x25220f5c1eb163e 0x22ec308450f8836 0xb4444c825c8a77)) (q (w 0x233c0ad81110116 0x151e30881fb10f2 0x1fb22a4c05b0c21 0x151c26e874911be) (w 0x1bd40fe87f30a92 0x66437a877b0a76 0xa3c14880b3033e 0xc0407f419f8ec6))) (q (q (w 0xa4604e8330851f 0x2b1a29dc4e10fe1 0x1bb42334547881a 0xe540f4853a8a93) (w 0x139c3cf453b8e56 0x1fe229dc72b0a76 0x1bb464b4577887e 0x1cc043458b880e)) (q (w 0xc7429080af0162 0x14cc2b489a7146a 0x8f463982830a1e 0x1c340ff87f90fee) (w 0x121c3e0872b0fba 0x22dc30a85730b92 0x118c30688130c16 0x1fda2c6c7790266)))) (q (q (q (w 0x163416985a58506 0x4cc23186150b92 0x31143e085770ef2 0x106c3fb45778e56) (w 0x14ec35685770b1b 0x15de2d287788a77 0x14d41e78a2f08d9 0x21f423187f70a66)) (q (w 0x240c2e185c71026 0xe341c7858b0aee 0x4cc3ee878b070a 0x14ec34587790d5a) (w 0x106c61a446d8e56 0x1fdc2bbc1330506 0x1ab4395846d0b4b 0x1e7c29d868b0ef2))) (q (q (w 0x1a2c1c585a488db 0x149a2edc72b0ef2 0x15ac3238087079a 0x1cc29985d70baa) (w 0x2bc05887f707a2 0xe341c7858b08c6 0x5243ee878b070a 0x170c2b78813002e)) (q (w 0x1e7c48185c710fa 0x11b413f81330d16 0x1cac356853b0bb6 0x14ec34585a50ef2) (w 0x1f3c35687790e56 0x5c02a8afa802f 0x2c64ea813a80e7 0x12920a4c2d10ef1))))) (q (q (q (q (w 0x28645ff82e509f2 0x2744007801108ea 0x24422427f802e 0x5c13f83d1801e) (w 0xf061e0874684ff 0x1e7a236c27904b5 0x2dd43f5452789c6 0x2574293453b802e)) (q (w 0x2294293456b8a76 0x1f7c2b583af05da 0x1ec429d8a6d002e 0x27408186f28a4f) (w 0xa4c10a88b10116 0xb3c2df85790b66 0x7cc13580390332 0x11cc0b8898703f2))) (q (q (w 0x223c648453b802e 0x7f40a4456b982e 0x135c2cc862e8293 0x104c67f458b8346) (w 0x16c08086f28b33 0xf022d2c0170072 0x1fac167826b130e 0xa5c2d984e30b7e)) (q (w 0x5c07482b303fa 0x3fa2edc79f0ef2 0xf022f0c5a519ce 0xf0600b8bff02e2) (w 0xf061e080131289 0xd1c0e184bd0755 0x10fc11e84650a86 0x8f6167817d137e)))) (q (q (q (w 0x7e411e83c10f81 0x16fc32d85a5059e 0x16cc2ac860110fa 0xacc0fe82970b72) (w 0x1f3c2ed877901d2 0x8f63fc80170e1a 0x25aa1e0c0930f61 0x12f63b08981048e)) (q (w 0x22c22edc23d0ec1 0x29f43b04629848a 0x18b604680170252 0x9ac13a83390e8d) (w 0xce600b87790c5a 0x1d1a317c2750c59 0x9ac00b8271193e 0x2cf40fc464784fe))) (q (q (w 0x5c01c8cee8cb3 0x5c1078bec8cbb 0x1641c1466b86ce 0x133a342c33d060a) (w 0x226a348c98d133a 0x1d1c21887790782 0x16c0fd88df02b6 0x5c23a8a1917fe)) (q (w 0x26fa1e0c1fd011a 0x2343fc8a7f0bf6 0xcb419e87c10ef2 0x5c02d81fb0d22) (w 0x66435683c103fa 0x119a1e0c08d047a 0x29fc2e3887d0b1a 0x19ac3bc84318ff2)))))) (q (q (q (q (q (w 0x23435683c10f3e 0x3444b543c183fa 0x4ec039458d858a 0x83c56680170b1a) (w 0x1ce00b820d0416 0x35c2c6c307120d 0x28645ff805b119e 0x1ce00b827f00e6)) (q (w 0x7f404684310d59 0x1ec213fc7790cd6 0x2c8457683850a92 0x9cc16985c710fa) (w 0x1e7c04e87470ef2 0x15408786ad04fe 0x1cc3b083c10166 0x1ce046801703fa))) (q (q (w 0x8f213fc01713a2 0x1d840cc808d0166 0xf0600b88bb0356 0x5c1e0827f119d) (w 0x168c5ff427f80e6 0x1cc00b827f0783 0x5c4e88aea84ff 0x664567443180e6)) (q (w 0x5c21880b3047a 0x1d82218c073011a 0x9fc50c84311656 0x26ba039c073002e) (w 0xf0450c427f8dda 0xdb413f43c1802e 0x1f0458a879f06e6 0xe44a68761018e)))) (q (q (q (w 0x1f7c04d89e519b2 0x1cc379808d002e 0x176a13fc7470782 0x10c60fb894d0332) (w 0x15260d589e91301 0x9fc3d88c8f002d 0x1d1c0398cea84ff 0x1fe42e483388bb7)) (q (w 0x2341b684670c2a 0x2c5464985e08bf7 0x1fda2f0c08d0fbe 0x1d842f0879f0bf6) (w 0x101c2ed8039129a 0x1cc379801704fe 0x1fda13fc7470782 0xf0419cc7f90672))) (q (q (w 0x9fe13f85790b7e 0xce62bc85bf0671 0x15e429389190205 0xacc3e085bf0a76) (w 0x8f43fc80c70c5a 0x1de403986f3011a 0x7e401c898704d6 0x7cc0d587610332)) (q (w 0x5c1e0827f02e2 0x138c38a879e84ff 0x14ee00b827f0fd6 0x15e43e0865d0a4d) (w 0x18bc13a85bf18de 0x1fe403986f3011a 0x1fdc01c87610e8e 0x1f04063823c8a4f))))) (q (q (q (q (w 0x1f7c0fb8b150332 0x1cc379808d002e 0x1fac271879f0782 0x149c3bc423d84fe) (w 0x1e7c2398761047a 0xf0413f87eb09c6 0x5c29d85490a76 0xce42d2423d8782)) (q (w 0x1e7c11e80b3011a 0x9fe5ff87eb09c6 0xf060468431002d 0x8f40598bff04fe) (w 0x9fc2d1801684ff 0xe419c810084ff 0x2cc13f8a190782 0x1cc379808d047a))) (q (q (w 0x71418d8182847b 0x18c23283c906aa 0x15fc2b189b500c2 0x60e08085790c12) (w 0x2f1c0e2c6470ec1 0x1e2c38687f914fe 0x7f43bc82d30fba 0x1a2c1c7808d0292)) (q (w 0x9fe11e8017041e 0x1de416982810fed 0xce611e81fd011a 0x1e2c292852d0a79) (w 0xce40e387f90fba 0xe3c1c6827f08c6 0x18240a482d30306 0x15ec2bc88b70b7e)))) (q (q (q (w 0x1f743c5870d0202 0x7f403986f3011a 0x83c34587790972 0x82c1068acd0466) (w 0xe920c1c23d002e 0x121c23984cb0026 0x1d8427481ab108a 0x5243fc8a7f1186)) (q (w 0x2340eb87dd0e1a 0x5c3bc84b903fa 0x1f020a4c79f047a 0x119c6038385035a) (w 0x29fc0e241c7811a 0x18542e482d30292 0x1de40fe808d038e 0x31e43fc879f047a))) (q (q (w 0x1a2c0c18039007e 0x1cc3798017041e 0xcf448d4149847a 0x25ac3b080c70f82) (w 0x1cc3798017039e 0x60e0a480b3047a 0x1f0458a81ed1a41 0x1bcc05987df018e)) (q (w 0x8f400b814900e6 0x5c1068acd097a 0x60c0a480b3047a 0x71617d88f68307) (w 0x119c232831b1795 0x171c2b1887d00c6 0x1c343fc8a7f0b8a 0x7f404687dd0f16))))))) (q (q (q (q (q (q (w 0xfc3bc866b0292 0x8f400b820f0d16 0x60c3cf80730de6 0x8341058acd097a) (w 0x8f400b81490166 0x11d4319801680e7 0x119a00bc07317fe 0x228c30483f107f6)) (q (w 0x1f3a039c57d0af2 0x6242534017802e 0xd2c2c5408d8322 0xb421581bd0052) (w 0x52653f85bf1112 0x82c5a58adb15a5 0x7cc3b98cf50ffe 0x40a0c1c1ab02e2))) (q (q (w 0x83c1b986770232 0x192c2c188a907e2 0x1dec20985350caa 0x1dac01784ab0ed2) (w 0x210425386df0d36 0x9ac4e88011013a 0x5c44588b4b0116 0x27440088702805f)) (q (w 0x1c5c0c1817114ee 0x2b4c0e888d08233 0x89c58181910196 0x5c43b98ad908de) (w 0xbe38b8119005e 0x1c5c4c382450511 0xbc23a823103da 0xbc0b887250e2e)))) (q (q (q (w 0x2fe44e841198e2e 0x4640d28b39044a 0x11d430281710ee6 0x22c208cc717005e) (w 0x11d465281190022 0x334208cc717005e 0x1c5c08c802f08ea 0x60e02c87168233)) (q (w 0x60e0c1802f0cd1 0x6265a5858f130d 0x1b7c3b5839b1461 0x1c9404e884116fe) (w 0x93c458877b0d36 0x6241068ad3044e 0x60c46f81f90392 0xbc38b81710ee6))) (q (q (w 0x1da20c1c6770232 0x1b7c06681c7807e 0xe4392821b013a 0x60c33b8119005e) (w 0x71a0e7c71702e2 0x28446e86df0606 0xe40fc8a110322 0x89c420419182e2)) (q (w 0x7240e7819115a6 0x60c01c88df03f2 0x46438b81710cee 0x60c10787168307) (w 0x7e402986688323 0x5c401781830322 0xed452c402f8e2e 0x5a0c8c5170307))))) (q (q (q (q (w 0x64400b41838306 0x71e1e880a68323 0x72654e8b5d0525 0x139c35481430d3d) (w 0x27420a1c69509ca 0x50c027810d041e 0x73e56b80168287 0x74621d843d117d)) (q (w 0x4bc35281431615 0x76414941438222 0x26da0ecc21d153a 0x310435441ed9626) (w 0x8f62c380168463 0x93e339803f0e6d 0x9fe346803f0f41 0xc6e35184130f85))) (q (q (w 0x5a125c4850495 0x6ac62c43398a2a 0x13045cd438f8fda 0xe3e02c87e3071e) (w 0x1f8c4a28a5101bd 0x1fb21d2c30500b2 0xe3c1d283c198b2 0xe9651587d0871f)) (q (w 0x15ec19688d30856 0x1d2400989e50706 0xfa400180591736 0x31644a287c30166) (w 0x1643f6838f0f66 0xfee6638b9b0026 0x16fc2d38c6904b5 0x7ec0fe815b05a2)))) (q (q (q (w 0x1d243bd82ab03ee 0x164579443180b2 0x23d431d44318862 0x1fb43f184dd0fe6) (w 0x12f602c843111be 0x18ea260c431054d 0x1f8c65480170452 0x85412e85ad0c02)) (q (w 0x251419682a30f86 0x1d242188c590706 0x7bc0ad80b3097a 0x1ecc3f68013159e) (w 0x2e6c66384c1071e 0x12f602c89528863 0xa9c591805912a1 0xfea153c4bd073e))) (q (q (w 0xfee15380fb06c6 0x44421880930d5d 0x5bc3d989430e92 0x7ec663838f001e) (w 0xa9c1fd86f500b2 0x30ac23142a7897a 0x22a46728aac871f 0x26c30a86090b06)) (q (w 0x234c45b8cc887f7 0x1e4c5e087508863 0x1a6a25ec4e70f46 0x70c1d544c18286) (w 0x31c159829489d3 0x14961628b368a2b 0x149e5058529042d 0x2bf455f80d5067d)))))) (q (q (q (q (q (w 0x33cc114847305ea 0xaac59582a312d6 0x1fa219fc1ab0fae 0x29c26f84e31656) (w 0x47c343452989ce 0x14a40fe820f05a2 0xd9c27380a7067e 0x171c26f84e30fd2)) (q (w 0x8741368b0c867f 0xdb44d7452982fa 0x103c691810306e6 0x82c0d343738122) (w 0x30041b986a8834f 0xdce271836711e2 0x14ee1c588831851 0x2a9a2a4c8d1002d))) (q (q (w 0x1bd22bfc5e51a32 0xed400b4587960e 0x89e1138016876b 0x5a114c229002d) (w 0x144c00b45118a22 0x11be23780168a27 0x5a23ac4ff08e9 0x13fc117450b8a16)) (q (w 0xec61d88016845f 0xef21d9c3b3002d 0x25b400b43bd89fe 0x11ce27f84728b17) (w 0x5a2c7c993002d 0x282c00b421b8436 0x176e27f8a5c8b4b 0x5a2f0c819002d)))) (q (q (q (w 0x279c00b43d987b2 0x18b627f8a788bf7 0x5a317ca59002d 0x265c00b463b9516) (w 0x197652b80168c8f 0x29da335ca53002d 0x2b5400b467789fe 0x1a4659780168d17)) (q (w 0x5a34aca1b002d 0x2cfc00b46ad936e 0x1ade5a180168d6b 0x5a361c4ff1669) (w 0x212c00b46c9939a 0x1b465bf80168d97 0x5a376ca2d002d 0x263c00b46f39566))) (q (q (w 0xc8e19180168e07 0x5a386c97f002d 0x5b400b44c5898a 0x85e10b801682db) (w 0xeea38bc4ff13e1 0x13fc63043bb89fe 0x38e07180168e57 0x5a3a3c835002d)) (q (w 0x13fc2f247619846 0x1dae48e80168bcb 0x2a021dcc4ff0771 0x235c00b477389fe) (w 0x1e2e56c80168ef3 0x5a1f2c3e5002d 0x13fc4f7418b8316 0xcae27f832a8f3f))))) (q (q (q (q (w 0x5a3d8c805002d 0x261400b47b3918e 0x10de27f84368f83 0xe423e7cbad002d) (w 0x308400b439189fe 0x1be637c80168fbb 0x5a3efcb13002d 0x13fc52747e799b6)) (q (w 0x143627f850c8fd7 0x5a137c26f002d 0x13fc08c47f197fa 0x6260c480168233) (w 0x5a0f6c1ed002d 0x13fc2bf40178a4e 0x149e02d883889ff 0x15fe3e48a511801))) (q (q (w 0x4a2198c09f0661 0x1f0c60685c904ea 0x118c4e186150eda 0x6408880b30afe) (w 0x43420381730662 0x25c41cd8055013e 0x4c4888aed01ae 0x2bb406b8bbb11fe)) (q (w 0x15fe1828a3a8663 0x15fc60c84f71451 0x35c19881f9108a 0x242a198c05515da) (w 0x1794298457f876a 0x723fbc7690a96 0x129c194808d00ce 0x29cc08681f9002a)))) (q (q (q (w 0x27c02a81730612 0x760928026802b 0x44404f80550219 0x236318829280cf) (w 0x50a044c08901f1 0x330c4cd40f98266 0x2a94227853e824b 0x47414241438a32)) (q (w 0x1962142c6970e7a 0x2e42029c053072a 0xca63b1875719ae 0x113e32a85350c21) (w 0x14c2318c1a5159d 0x1e843b484218842 0x9d421046599982 0x1fe60b082568843))) (q (q (w 0x1dba3ffc1330d51 0x76260801d163a 0x20163a284dd0e85 0x24dc407c0710d59) (w 0xac3128a549033 0x1d2439a873f1712 0x2a744878712906b 0x72610e81c8908f)) (q (w 0x11d2425c1ab08e9 0x10343084845908a 0x5cc0fd485196d6 0xe8c435485980aa) (w 0x8344488b5490bb 0x21ae13a82ce90cb 0x212e663884b02ed 0xf8c66a84470ba5)))))))) (q (q (q (q (q (q (q (w 0xf8c4288656888f 0x31a430882ab0cd2 0x7dc14f810b0222 0x6ac42c41f7929a) (w 0x2162439c6690ba7 0xee4397487b853e 0x170445b8aa5088e 0x260430883e305a2)) (q (w 0x91c0fb81fd10e6 0x42c08882ab058a 0x7de425808510f6 0x2c8c0ac80eb0d4d) (w 0x7e2123cad30d86 0x91c64a816710ca 0x21ec085811103ee 0x128a0fbc84b0556))) (q (q (w 0x32540b3885308ea 0x2cdc57f8158848f 0x26a43974247848e 0x141428182150746) (w 0x14cc18c8a34888f 0x172432582cd0fee 0x12ec22386450c7a 0xf8c28c866909a6)) (q (w 0x137c66087010c22 0x204c42885328977 0x12ec3fbc53f0cc2 0xf8c28c84df1982) (w 0x1fdc30844bb8c22 0x262c35547f787c6 0xd6c26b48538c22 0xb3422381c308d6)))) (q (q (q (w 0x195432585c90c7a 0x184428c835310a6 0x70c2088a3486b7 0x204c16685330a62) (w 0x2a9433286610b92 0x1c2c49587f706b6 0x19a428c84bb0e8a 0x8cc243861107c6)) (q (w 0x174c042884b048e 0x257c29841f783ee 0x170c454881307e6 0x1cba123c2d30b7e) (w 0x91c1cd83a31216 0x41e23a8111020e 0x91e47484df1715 0x42c634808b020d))) (q (q (w 0x146412380d1021e 0x7f430883e30cd2 0x174c042817303f2 0x41e02a884b03ee) (w 0x41c0b888450a19 0x119a083c0a700aa 0x346c14c41f78716 0xa665f5886a848f)) (q (w 0x29a1adc0790d4d 0x13943ed83f399f6 0x111e241847f09ba 0x16ea25dc5a71539) (w 0x13226bc48308fe 0x120423f80a7143a 0x1360aa815702a2 0x111c17784a10fad))))) (q (q (q (q (w 0x11fc2d685f707da 0x24c353450d8902 0x15d45af850d04b2 0xe6c3d9821515a6) (w 0x55435a88bd11e6 0x1b243a0815102ae 0x1e62286c47f090a 0x342c27387db09ae)) (q (w 0x14e429944d7814e 0x1f5c42587988a73 0x33ec3ed844709be 0x14342ddc48308fe) (w 0x2d7c65144d789ae 0x734550832d117a 0x342c27387db0f32 0x55c3eb84a105de))) (q (q (w 0x12040aa815108fe 0x139405387c9087e 0x54446084d70f76 0x16ec053815702aa) (w 0x1e642238aa08943 0x13467d87db09be 0x11fc26b84a10c76 0xbae24182eb090a)) (q (w 0xcf43dd843f06b5 0x138c3ed8799039a 0xacc3e4847f09ba 0x5540ab815115a6) (w 0x54446082eb0eb6 0x7363f1815702aa 0xd6e0ab822d0f65 0x16d43ed88430525)))) (q (q (q (w 0x87454e85a90936 0x1d042ba835b0d86 0x128c0ad804d0c0a 0x120423f81cd0fae) (w 0xbac3ad82b30906 0x5540a888c115a6 0x28c3f5404d82ae 0x55605183ba82a3)) (q (w 0xcb43738cf70ce1 0x30cc1c1848d128a 0x2ca4454864b0a6a 0x4400483ef0dea) (w 0x1b7c1cd808b1662 0xfba0abc6e50dde 0x2ca425581cd872e 0x22c59887290dea))) (q (q (w 0x55c37286df0736 0xbae1fa846482af 0x55c1adc3f70e45 0xe5e0268c5082af) (w 0xfd640680c7133d 0x30c2223cbf70f95 0x244a2847f98c6 0x30e2240c35b0006)) (q (w 0x29c272875d07aa 0x1b6407a882a8907 0x2144ea80370272 0x2406f848315c2) (w 0x55c1cd808b0006 0xba456f80cd001e 0xd6c24083b707b6 0x73c1a1838281eb)))))) (q (q (q (q (q (w 0x55e1db83bd05d2 0x11d419383b305d9 0x12a44a282e51a06 0x240ab804d0012) (w 0x2c44007835b01ea 0x1edc1fa875681eb 0x29c6858c0e82af 0x3d600880f4864f)) (q (w 0x1d321a1c7b50ff5 0x1192123c2471a36 0xbaa1adc681176e 0xb941c18385065a) (w 0x292175c0090022 0x10fc17540a581ea 0xec449f859c876f 0x120602680a507ee))) (q (q (w 0x55e0ab80bb1425 0x1a4c36e827319c5 0x55c36f86db0dee 0x37c09c80f711fe) (w 0x2b141cd808b07a2 0x2c3c17540df865a 0x2dea07bc6e90dce 0x1cec33f876d16c2)) (q (w 0xf41018cc48273 0x1d2c347877d02af 0x55c3b742eb8d62 0xedc39e86810d4a) (w 0x29c07b813905d6 0x16741c1838501be 0xe6c0458ac50012 0xf5c1ed82e901ea)))) (q (q (q (w 0xfdc1fc84810bb6 0x1d436f40df814a 0x2941ca81d280eb 0xcf462840df81be) (w 0x2941fc80df075e 0x24fc17240df809a 0x13405283af01eb 0x26004890681ef)) (q (w 0x2207ac04d01e9 0x29406f80f707f2 0x27c06b83bc8013 0xe5463b40a5944e) (w 0x3de2e48a7c81bf 0x29209cc09d0011 0x17465c82230276 0x21c00d80e10562))) (q (q (w 0x16142b485a10aba 0xc741e980770b12 0x9640c081bf0482 0x31ec43580af015a) (w 0x17e42e485730b5e 0x1f441f7849d039a 0x1c1c1cd808b0c32 0x1a943b782730f8e)) (q (w 0x6e09c80090e7a 0x2400d809f0109 0xfbc1c289ac8037 0x22c04286d905ca) (w 0x6c004809f0736 0x2404f86d88037 0x1a8c0988a64814b 0x42c059842d0f6e))))) (q (q (q (q (w 0x2941f785f311a6 0x15c088839b0116 0x2404f801b010a 0x10bc08540a5865a) (w 0x441728383014a 0x6c088800900ae 0x6e02682ec8013 0x1692052c04d1375)) (q (w 0x1340ac4131809a 0x5660268a7082af 0x29420c3c04d030d 0x13441c41bf809a) (w 0x906026836083a7 0xbfa175c04d063d 0x13449f42ed809a 0xc7e0268b3885ff))) (q (q (w 0x2d321b0c04d12e5 0x13438643b7809a 0xf46026883a877b 0x1d821edc04d1535) (w 0x13410943f7809a 0x10be0268b408427 0x32a240c04d1029 0x13467a40cb809a)) (q (w 0x12160268cf28907 0x1f7a24ec04d1629 0x13400544a1809a 0x7ae02681ea8017) (w 0xc82137c04d04dd 0x1340f64321809a 0x5e026801683db 0x149a0c4c04d0311)))) (q (q (q (w 0x914345404d809a 0x11b6049846c848b 0x26c5ef88031371 0x2e5c0574115822a) (w 0x2efa254c34d015a 0x135e0538d0b09ca 0xf1e16d82dd078d 0x2fba286c40f0d39)) (q (w 0x1dfa293c5fd0012 0x13ec480455d89be 0x342c2bac0590b46 0x24c34e455d8aba) (w 0x142432185f7164a 0x161616d82dd043a 0xcd4146c28d1011 0x1d9c34e827316de))) (q (q (w 0x162608e869c866b 0x1de458289dd0495 0x92e1da846f042e 0x16760948a7d0e9d) (w 0xf1c1258c9b0f05 0x16742df88890c7a 0x1d9c3c6878f04ea 0x15743c482db05b2)) (q (w 0x192c491869c8497 0x92c3c245a38c7a 0x1d9c68a878c8497 0x83c4a6874f0f1e) (w 0xe401f85c90cf2 0x26c5928cf10bf2 0x1e142c4824b0f02 0x15743c482db05ae))))))) (q (q (q (q (w 0x160c2d783348497 0x26c59285f90b92 0x128219ac5270f02 0xe5a2c4c46f14f6) (w 0xc0c19e85a5952a 0x16140dc87810f06 0xb7419a8589043a 0x75c2ae878905b6)) (q (w 0x1d3a0dcc24b0efe 0x15743c481b91656 0xf1c484859c8497 0x1e343c7854904ea) (w 0x15743c481ab09e2 0x1d9c1078679023e 0x6e43a7411f8496 0x139c3bf411f823e))) (q (q (w 0xb6c16c82e68373 0x1afc08b87848497 0xbec3c0815919e2 0xf5c17f83971126) (w 0x12744ae84350072 0x1e2416d82d7067a 0x29b40f642e78aba 0xc0c2d241ed88de)) (q (w 0x41219ac33d0a4e 0x1e0404d83071836 0x1dfc17380b3066a 0x1e2416d82d709ce) (w 0x41608f87190aba 0x19c43c7843f0f09 0xb6c16c82d70136 0x107a173c1050f06)))) (q (q (q (w 0x1e145888397887e 0x101c16d82d90f1e 0x3ec17387810a4e 0x1c640dc81050f06) (w 0x19f42884105823e 0x14cc25585170f16 0x22a42d7864b03aa 0x9d420683ed0bf2)) (q (w 0xb5c3b3878d0f0a 0x15743c4846f05b6 0x1624293411f8f02 0x1c64273877f05cf) (w 0x414370811f0662 0x1a721ebc55d0f12 0x1e3c159843f00f2 0x1e0c3b3878d0f0a))) (q (q (w 0x15743c4846f0cba 0xf5e1eb874f04aa 0x47a2a4cb870d39 0x19c2ce411f87ae) (w 0x149c3bf84e70e32 0x14cc203840d0f02 0x191431e85c90c96 0x1e3c13a83c70a32)) (q (w 0x47c3b3878d0f0a 0x15743c481050dc2 0xf1c28c85a280cf 0xb6c16c8c9a820b) (w 0x1e3420d869c823f 0x25dc0ac43d78f0a 0x15761da833d1062 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(1,117661637238967),(4,14161666199),(5,127008761372879),(10,127008022847647),(11,1058472920119418994),(12,12215115830),(13,14228750536),(14,1277985),(19,1277980),(21,819723859510845494),(22,37782916774043986778521632),(23,127005874454574),(25,1058448728380383377),(35,193138595101796551330933891082),(38,8523364149784896331926),(41,113811266068625),(50,63475320946320323218677814),(51,15502696503),(52,986402129592967232),(54,7564079388915934544008),(56,14564114486),(57,710640149700285549333606301718),(58,8670789456644807598144),(60,4464548965583463874585),(63,846853145309220565352855535686),(64,34456821090472030252523530),(65,120407261962397),(66,1753174),(68,66498779238556251163148428),(70,37783211994004011390222378),(82,7933050324479871901896),(83,1425454),(85,126456051449903),(88,788221205060747406),(90,936862535235526815),(93,8043618172539943247899),(94,8486484144393913065499),(100,14942272563558670942235),(101,98967926169768),(102,117661637206080),(103,37783211921946417352228890),(111,14027448353),(113,995415378846400626),(115,390660774542806199975480254115423709274138),(116,37781330205425513064038426),(117,64681995983901793487945753),(119,309512515282083774287235506198),(121,1282437145588709876344517400990511179273355296),(122,14228775063),(123,15975443353523980795936),(124,6510092321),(130,4612231017210728439863),(131,69823362131476081516896302),(137,10551785325185745502233),(138,26296534919090934823247901),(140,1040432126954569774),(143,1558314197057232963),(146,299616249482075199291347124249),(147,85771571437601),(148,96722736381154319414001696),(149,1058455326389821582),(151,9664208929),(152,1058472920253874290),(156,116012369764503),(160,247607957310063223078939590666),(161,4237311749011185027091816076414821594164592668),(164,170158797597620390137328398109107162447898),(165,14905419600110310195234),(166,1053944579802652841),(168,968376186748395635),(170,981902930159788147),(171,12081004712),(172,121510733349021),(174,11437526291494759424041),(175,13893034017),(176,1324114368627277863),(177,100617059385513),(182,113260301795358),(187,127008761307311),(191,239478555724302879372056982676053456799775627191435274),(193,777500097263769103972054827067),(195,118211392749710),(196,1040432681274695794),(197,842273745968218226),(200,777492843671939859775008243771),(203,12987543773460409483296),(207,8633913962000344662043),(209,10994736874783114616842),(211,129204361732262),(214,1058466322915647630),(220,13824974895),(223,118211392954527),(224,128655074705455),(226,127007486197961),(227,129205166858286),(228,6369444191570174390306302847287351),(229,270367),(230,36573843362474465589395478),(231,1058472919313989746),(232,117269494288334069109948482),(233,1040449725315334286),(234,113643491624268673533354039),(236,6369444173129812637842476311650351),(238,3579439765654531617179110517549393493321203744),(244,129207314809039),(245,6752305564330484818070),(246,1058472920723677298),(248,792729752825061391),(251,12986944725439192760337),(260,247603725700719154157431570448),(264,32947139672586426409041964),(265,12081045649),(267,1099007517198532722),(269,842273746773524594),(272,11289920813158069854226),(273,11289920815357093109778),(274,8597025012095827361942),(275,100617462112370),(276,102816485367922),(277,851283145722814619),(279,100067639189619),(280,15436726296),(282,12618090910408166268950),(285,119861331779735),(286,1032479775902164654429017956383),(287,7870367244415686452791706793541649),(288,986403230916870298),(290,124257230561394),(291,12483526717),(293,1558295503346032671),(295,7600878292668978028559),(304,648586519216644111),(306,1666430276136091730),(311,581898015011997952938223976562),(317,11806208973589042167833),(319,927820696128839695),(322,12214255649),(323,2028399433919380983149711151349784),(326,767549120744280908782603853851),(327,963203791195364248659031220246),(328,102816619552927),(332,299610809352780439751368302624),(339,932347938948333688),(348,13892706350),(368,12618090910408166268998),(369,14794739153262386675778),(370,13960339607),(371,1058472920455176306),(373,986402131404865678),(374,8523382168583801094294),(376,3579060206902842753046),(377,1053956124741918766),(378,1035913683047817277),(379,1468229558850879559),(380,12987052816778589241376),(382,12618117935304398225478),(383,14228791503),(384,14351864159359312584731),(389,37783211944481459865616416),(392,1040432130981044275),(397,119852807954519),(399,842273747646120104),(400,1058466323519627468),(401,1049459124130234482),(402,1012672734756945604285275889698),(403,1053937979980242959),(404,56221765749391227049426976),(405,119861331779699),(407,15089733922307694649371),(408,118210050777247),(409,14942272563556993196059),(410,1058472920723677391),(412,124258908258418),(415,15791448857819310727199),(417,14362312793),(420,96722736381093845670412320),(424,11806479223652350337056),(427,117269494144196338226946082),(429,12987489691780497276944),(432,995413729243398294),(433,10604183585),(436,29319845736435318991872026),(439,37783211944482009621430304),(440,4685689757393953241241532473016346),(441,8486466087661722664991),(443,13023964301730452537376),(444,1053966571511668783),(447,113811198836895),(455,106393220434204796455190560),(456,94904919883651758474739738),(459,37782510941183411468451872),(460,109413152407694),(462,122105197422654854925770786),(463,102816485294234),(466,14630715485),(468,7505328435577908255056601729613842),(469,32947139636544433371283490),(470,846853145309220564801958363154),(472,118211795902578),(473,120410819158130),(474,120410953375858),(475,8523238036351483216022),(476,8634062632476034154611),(477,981902930159517811),(478,986406526230118514),(480,15705358456),(481,247616118444883924500303011850),(482,57491484122092335728539755907505143818),(483,1666400589724934211),(486,4612122915974116999197),(488,8523373161384681005198),(490,4665493998454194643506903682244640),(491,729155),(492,124259109585010),(493,986399382491603098),(494,53497365842395795596451862),(496,14564262037),(497,15705161852),(498,102816619053134),(505,1062978719843835950),(506,27506087995559712257204246),(507,6936818041063652671602),(509,106690950599804599530684447),(527,29319845736440270149992480),(528,36574286156377732552253472),(529,240188176272918688670088126495),(535,8080516178031825715357),(536,126035128862779262621941786),(539,986405979695562867),(547,15705358432),(551,15939040835254534996024),(552,8670987643072133259441),(554,510079051633395754579089604622),(555,12482723873),(556,36573843362462369485094944),(557,986400482137440410),(559,127008023134391),(560,8486322015906839584791),(565,194620672491619),(566,11437526309087280939033),(567,129208120270962),(568,15705358563),(569,15436898419),(570,15705333875),(575,1053968770534949047),(576,8670956116774760177821),(577,6899906540717217235110),(578,12081045679),(584,849264650346164774728439889952),(585,13651113095330674655303),(588,4219253764885110406635521900691482),(589,126035128903319903525101618),(590,1058466322848104590),(592,1058472920589369458),(596,25577393817150391245302906748612852972202871668746),(600,1621353597059530792),(603,118211594543287),(605,15237528551280588808230),(606,65894058065260926329946143),(608,270360),(609,309521584070535900715809177632),(610,1017933376915914866),(619,95668115750942),(621,819740898450939932),(628,32947139636544433706827810),(630,14362288217),(639,4422075361466498960470792552775712),(643,916113412467674390415538610231),(645,134705409843314),(646,53332287348803),(647,309521583664748077784295014425),(648,134155586650226),(649,134154512908402),(650,94905288935630121780789279),(658,8375673092609590755485),(659,127008090284239),(660,427413762655321143917864083924467887513646),(661,16443449524),(667,126457662898204),(668,2454458790730544387276827103854623),(669,29319845682366284872990737),(674,1751936541212688394),(675,106390084357094681826557981),(676,11806461196059835637820),(677,927841584031473721),(678,14315123789751604543522),(679,2312442300355490579888528234397714),(680,1823994135250616330),(681,1842008533760098314),(682,15089887040847405711394),(683,3449143),(684,3514655),(685,3547451),(686,8670956121173276205170),(688,14430126223),(689,3481873),(690,8670987648019868377263),(693,37781108803955435071840270),(695,3449113),(696,3514649),(697,3547417),(698,15503843503),(699,36573585072016539659739153),(700,3383583),(703,8634062633025789968498),(704,6442917943),(705,3547423),(707,86867928883230),(708,1058472920589394034),(709,986406529451376754),(710,1053969321029132430),(711,1017933926604423282),(712,10884029392041627942946),(714,262473513392659557448776220682),(716,12618117929805699014681),(717,96218407903247),(718,792352655991469147989219934240),(719,3186995),(723,3383607),(725,10588683330128273858582),(727,3547447),(728,13893181599),(729,3383611),(730,3416379),(734,932341340871843990),(740,3547457),(741,3187043),(742,2028471240184721324206693776793610),(743,117659959279639),(744,1819510327638032423),(746,14942313105852063088706),(747,15052993570294320398402),(748,3187015),(751,113260301500449),(752,1058473471284658290),(753,1819512530419695662),(754,113257550340174),(756,3187027),(758,542278793642921171429886263318),(760,36574286156395326617550880),(762,113810125045910),(763,3514711),(765,1062978720179503218),(768,3514715),(770,1044962122311065775),(771,3579064710499651502097),(775,14497235030),(776,15705161848),(777,29319845722916825340444701),(779,127005405601937),(780,729175),(783,123617129618052973334986786),(784,963220717485135060304172531784),(785,1040451374918820039),(788,8523229028602338467990),(789,309521584070553912365539541018),(790,1040433780786192499),(791,777500097263769101223275757627),(792,102816149790893),(793,15503999151),(794,11806208973589243494429),(795,2454431560583041301546289728946210),(796,1053945129088696474),(797,9003029041347177382002),(798,3383667),(799,3416435),(800,3449203),(803,1058472920589443186),(804,120410483581133),(807,127008761307319),(808,15436726336),(811,309521584070535900715876286496),(812,62266394847470969388761120),(814,8338914727845095194738),(815,8296213655892576140887563882840074),(819,1711502556964552764),(820,15705161792),(821,1017933926738862194),(827,837770147146154099),(834,1058466323385409711),(837,124257230536818),(840,1017916332539568242),(842,129208187412594),(848,309514329630138465305336471574),(854,120411020517490),(859,102816686727282),(869,846779546565165170),(872,1098993770350174322),(876,1753177),(886,1017928976990388338),(889,8670956121171934175346),(892,309519467786282299260091490318),(897,986407080079573106),(905,111829881506892948957519927),(906,113811735838895),(907,119861197004915),(909,16926990841650492131713038),(910,708154901664426648692720926751),(911,8375664079363223412878),(912,11843327642267988451354),(913,118761685901495),(914,1053944579131490446),(915,1414215499172503594),(916,127558852665527),(917,71032472508611137922777203),(918,15385102504420222361626),(919,128657491869786),(924,117570471175457090184601610),(931,990912328974811250),(937,963872582959571002),(949,842273747041992818),(953,6936818044912748806259),(965,1058473471284396146),(975,842273197286178931),(978,8043744286519219970071),(979,262474119626695491017844785186),(980,1445724207648178236),(981,549957784193497929607120731413282958934050),(983,122406174417886809864421391),(984,102816619290738),(986,117656066662489),(992,109413957820530),(999,70729097265501268822294642),(1006,986354846498824281),(1011,129202213765184),(1013,837770147750133875),(1016,120410952818802),(1020,767611684168065468537604784168),(1022,11437373169657520111647),(1023,1035883995898322977),(1024,1058466322848489614),(1025,2629919),(1026,128658296979510),(1027,15435874393),(1028,11437373169657520209951),(1029,19647258389713345988214801),(1030,10551947470165694996502),(1031,986406528108871734),(1032,19647110820264355939172366),(1033,3449209),(1035,837722313356206107),(1036,8080493622092751953943),(1037,284755528881373903497283764246),(1038,3088737),(1039,128656686366774),(1040,36574286124865180886564896),(1041,12986944725439260139551),(1042,2892063),(1043,3088695),(1044,13023964332520536506428),(1046,36574286084320138245832736),(1047,1058472916629209118),(1048,1058466873409683663),(1049,1059731987518848873676346228762),(1050,62477407509958680832727770880264437814),(1051,113261911916591),(1054,1053908840372248633),(1055,916177787583101432530488442964),(1056,118209782366383),(1059,284755831075917288663650066470),(1060,1040449725517127703),(1062,309514329630174497402702397472),(1063,86441553801713007995387935),(1064,128656685604951),(1066,10551947470165694996494),(1067,927784407883046935),(1068,127005338452127),(1069,12987471686730588627024),(1070,103367400765086945107173401),(1071,282280554095039643588122443794),(1072,968374535870169230),(1073,11437526296992653131814),(1075,16443408569),(1076,11806479192865622130736),(1077,11806461178467179749408),(1078,15436210240),(1079,2629947),(1080,309514328670813196232205615135),(1082,19647258394216945615552526),(1083,26599578080260235488075790),(1084,932341340871843994),(1086,3514721),(1088,1445708812874547232),(1090,309520072249192106574746091552),(1091,29319698112935438443741216),(1092,3383643),(1093,96718677547955175890878481),(1095,2580767),(1097,1040449725382910154),(1098,36574286156372784414244886),(1099,36574286084320138514333728),(1100,2629943),(1101,19647073926779507122053142),(1102,126458468614234),(1103,2810167),(1104,1292563883072208918),(1105,3449175),(1107,26599578080272879938953242),(1108,3383639),(1109,309521584070549423609117614102),(1110,2547999),(1111,15503581329),(1112,1040432131183337622),(1113,117659958714422),(1114,2892119),(1115,3416445),(1116,12214599737),(1119,14315123807345938333762),(1120,98967590600828),(1121,123617277192009961460531234),(1122,12987052816778924843040),(1124,29319845722916825407553568),(1126,100617059385495),(1127,932341340804694166),(1129,3416411),(1130,2842967),(1132,127006881996969),(1133,37783211921949165929889821),(1134,1044962120432017583),(1136,126457662914590),(1137,128656686170142),(1138,85766269542459),(1139,109412145684622),(1141,13824950319),(1142,13825851456),(1143,19647110820264355939139598),(1148,4612122915974116933661),(1149,15704260655),(1150,15704899680),(1151,14631010397),(1152,127007553347726),(1154,544759813427198308464242081834),(1157,1053962723422486682),(1158,37783211921949166198521888),(1159,3039543),(1161,12214345785),(1162,102816753819802),(1167,117269494288329120636485649),(1168,13872496542212319518776),(1169,13872496542762679066649),(1170,86869271273502),(1171,1400686012351053880),(1172,6442983481),(1173,128649974456375),(1174,13651153631026661179442),(1175,4464580488031405129753),(1176,571996609764109550677930729494),(1177,52174511276858908223245567086349860904),(1178,4362543159),(1180,15704342561),(1181,96218677125262),(1182,581898014827530504505419604123),(1184,96768432914478),(1185,113810192195734),(1186,1058466322848465038),(1187,96718529974000387191210001),(1189,96216797241383),(1191,819742001720664094),(1193,96218677321870),(1194,11585073225236054728730),(1195,13893181582),(1196,16443408573),(1197,927808051544481870),(1198,1058466323049865370),(1199,1040455769877454919),(1200,1396207697464320022),(1201,1441217857966276663),(1202,113810661957786),(1204,8276094665860160089353458796740640),(1207,1044962121573064870),(1208,14430126247),(1211,118211393175753),(1214,118211594494102),(1219,1040432681274704047),(1220,13872496542762007986201),(1224,1040449725315334227),(1228,3579078226246335963158),(1229,10551929440923711389721),(1232,309504657042854804172140847118),(1233,1292566082363932698),(1234,16926990841650492131688462),(1237,11585253399457786454071),(1239,29319698144468883111936022),(1240,27808651491856696322809878),(1241,29319698112917294823981078),(1242,29319698112917294823981070),(1246,1040449725517127830),(1247,12765709902292852490266),(1249,29319845736440270149648410),(1250,35063091961364546388115530),(1251,3911169165216524156938),(1253,936862535235395729),(1256,11812593815),(1257,12765561280205473407007),(1258,96218408689806),(1259,26296202859679909463449626),(1260,127008090284182),(1261,26599578134303431016497166),(1263,127008761110697),(1264,12987052816778052313120),(1265,1044962121573015718),(1266,10551929453568162258970),(1269,52780249374743),(1270,1589839395724034140),(1273,127000640020519),(1274,15975443353523779272733),(1275,7708093146764150929878369727389722),(1279,1777869),(1280,127008023134231),(1281,1292580927314640918),(1282,13356171447),(1283,70730683825120790760251596),(1286,113812742217870),(1287,2515308503280075497729613917339700),(1289,29319845686869884500394006),(1291,126456051654710),(1294,15571149026),(1295,15503999081),(1296,1053962166686457949),(1297,126457663111222),(1298,15237960912789815353375),(1299,10738720922),(1300,127558852731055),(1301,119854821285981),(1305,63140865388218089759925032312006836290),(1306,31738066224962816346259490),(1307,1666447868389384290),(1308,118208238706833),(1309,8634058125027579388063),(1311,113811735707807),(1312,32947139645564276338475018),(1313,127007553347599),(1315,120410079993883),(1316,10552235715936553009183),(1317,118207567044691),(1318,3039579),(1322,113652309244507546731610184),(1325,450657930411919904025178538010),(1327,1540347084392824919),(1329,1040432681274695830),(1331,15705358460),(1332,19647221500728248306376718),(1333,129207784399021),(1334,129207784661197),(1337,127008090284191),(1338,1589839395187032124),(1341,129207784562893),(1342,11806479192865622130720),(1343,11806479192865622065184),(1345,127007553347743),(1348,2398324453952106733582),(1351,932332544577454225),(1352,1044962122311327951),(1353,1040455773166624934),(1355,113810863341614),(1356,129204025663563),(1358,11437499272096421175334),(1359,846849518089030855946956030024),(1361,128107534688406),(1362,14020088512500852293692),(1363,36574286124867380446691360),(1364,106393072887286448926679072),(1365,93696068076206599713513494),(1366,10551929453568162258958),(1367,282280554205729115229634494482),(1368,113808983597131),(1370,15503999119),(1371,127005942538399),(1372,15703998511),(1376,12617969311018801094687),(1377,85770296361021),(1378,10604380193),(1380,284361177655804617240852458975203837999482091549876258),(1381,26296202859679909463449614),(1383,11812593834),(1384,837701420219359255),(1389,102816753819818),(1390,8375664084311025746090),(1393,842269349196808334),(1396,119853277724761),(1398,118209245339802),(1399,309521584070576447408052830240),(1400,120406858768467),(1402,37782510941183411468107802),(1403,8486340029207381065789),(1404,91819959640206),(1406,1058470170803527855),(1410,129207784300717),(1412,10552501410720838311962),(1414,52174349017582079009859655311515041832),(1415,981871586695684126),(1416,1294369),(1419,927820696397815889),(1420,15436726319),(1424,114363102257303),(1428,86865781137438),(1430,96768768655511),(1437,127007486197935),(1443,96768164479022),(1444,103367622207080622914215958),(1445,1040432681274720431),(1447,1040418382992457758),(1448,8523364137141049614495),(1449,11437499272096421175318),(1451,15705358383),(1452,1441217855483207711),(1453,3039519),(1457,86446239720617418101612566),(1458,963872585442344983),(1461,15705161824),(1462,11806461178465904492561),(1464,129207784317098),(1466,127008761372847),(1467,777516413555760094553181634604),(1468,113811266068649),(1470,15705161775),(1472,14020088509750865256508),(1473,932341891298746414),(1474,2398346971400487747601),(1475,11806461196059701379097),(1476,122408351372412926619615298),(1478,1414224295198343194),(1479,16926990787607296603275286),(1480,36574286124867380379582496),(1484,127007485730897),(1486,788217906391629969),(1487,123315045737123898500644930),(1490,128655344214187),(1492,113811266068646),(1493,13825212463),(1495,12987489725869653237792),(1497,15704121368),(1498,12618469225971206258775),(1502,86742825904327641916506138),(1504,37782289463144991374442527),(1505,206716307021912),(1506,240186664156269352916145717279),(1507,20771215915288153484462613428554760226),(1508,8043618185727237677083),(1510,10551974491763392094230),(1511,259998238514953939953316651042),(1512,65976536391703),(1513,113256207949902),(1514,102261091672122),(1515,981886981669904411),(1516,8322293849),(1517,85769960824925),(1518,927827291655610446),(1520,1053900592759693335),(1521,12987489665942444179488),(1522,8670987648569691291822),(1523,113260301246494),(1524,284753715345052498618726211606),(1528,126454440779806),(1529,8043618171432042995739),(1530,15435423768),(1533,100616052662417),(1536,15436726368),(1537,15436726396),(1539,12987070831177367224352),(1540,128658297012282),(1541,128658296766492),(1542,128658297274458),(1544,8486484127351483146333),(1546,11584825526706189361181),(1548,15705358542),(1550,1058466322847604819),(1551,117660227149882),(1554,299616551934913580619228512281),(1556,10551893412126692392977),(1557,945838393240854617),(1559,15705358400),(1561,128658296782878),(1564,15436054575),(1566,126456319918127),(1567,126457663143994),(1569,711647914283884559),(1571,309521584070576447957808676896),(1572,15435563055),(1574,6862837367098044964922),(1575,8486150848332190588975),(1577,1053968767111405629),(1578,2535600816706162261670368614023197),(1579,113811198918801),(1581,15436726392),(1582,15436021807),(1585,1053956124741918895),(1587,118211392823450),(1588,1491001),(1589,14497276047),(1590,68173412163607),(1591,309512515282083774287235506190),(1592,517286689366230118061172669833153459150879),(1594,37783396411922745173434393),(1595,1179681),(1597,1441251940679155744),(1598,128656686399546),(1599,128653464518689),(1600,128649974784033),(1601,571996609764109550677863374870),(1602,927808048926826553),(1603,113254932684857),(1604,2398346975798534291481),(1605,1425487),(1606,12986944727088460570656),(1607,1040450275608232111),(1608,10551803340134145040398),(1610,1058448728514699406),(1612,10588822942266880737311),(1614,36574286205931623916429337),(1615,101167352111254),(1618,1040455772025577647),(1619,127008761061542),(1620,12765664862997775466522),(1621,11879653422),(1622,93469629595694),(1623,100061397123095),(1624,1414190210337841178),(1625,1058448727910498350),(1626,27506087995559712257204238),(1627,12765664863547799822362),(1629,2398324453952576544793),(1630,113257818472505),(1631,927789357228875799),(1632,113261912113209),(1637,123314123386405015691821122),(1638,12986944724889504055321),(1639,284755528844462396549617623062),(1641,19647258430245742634549270),(1643,102266795671609),(1646,32947139713105627036581922),(1647,284752808613717738307371589654),(1648,284752808613717738307371589657),(1649,309519768837001462063827255318),(1652,1000285777286429109445917474850),(1654,29319845736435318991872029),(1659,119857371389982),(1660,69519064447542895225200662),(1664,12618009843414642122777),(1665,113813212414094),(1666,981884780364947479),(1667,2535585955985303143781221217329166),(1669,1425515),(1670,206720400851060),(1671,102258943934521),(1672,8043708259925788049435),(1673,100066161795102),(1674,96718677800160054364004384),(1675,35188063330327),(1676,981897974974750798),(1678,8043428983966091583535),(1679,100615985537169),(1681,710606902247952746125117874198),(1682,1053962173465026702),(1683,8634058125026035843231),(1684,13825269824),(1688,127558852591662),(1689,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539022 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0c21f80f9083d 0x1afc271877f0aba 0xb6c16c83d7079a 0xf5e3c787850ece) (w 0xf5c2c2c4dd0f11 0x4442de45a38f0e 0x96c2ce86e10116 0x123c38c877f0ffa)) (q (w 0x13743c484e509c6 0x17242d7864b03aa 0x10341f685f91152 0x9d408285a30f02) (w 0x1d9c3c687850f1e 0x19c3c382db05ae 0x133c0598b8c80cf 0xbf2082c33d0482))) (q (q (w 0x61a17ec2db05ae 0x342c3c445a380b2 0x143628683ec8b4b 0x1e3434e828307ad) (w 0xf5e3b381ed0f0e 0xd7c33c821300dd 0x19ac303800706b2 0x101c202877f0682)) (q (w 0x1ab405184b708e2 0x19c39a87f108be 0x2cc3a386e10f0a 0x1e1eb83b50866) (w 0x86c1b0845301b1 0x1cd44b880a3077a 0x1e00383b500ce 0x1afc13583cd0f1d)))) (q (q (q (w 0x10140698407140a 0x1c05083bd0e06 0x19c39a8767076a 0x35c0c540078f0a) (w 0x1d3c159854880df 0x17e42e4809d00de 0x1d9c3c6878f05fa 0x1e0403387350f0a)) (q (w 0x22d4462406f800e 0x84e3c6818b85fa 0x10343b384910f1d 0x1dfa0c5c2fd0316) (w 0x1e1c271834183d2 0x9ac0c487870b0a 0x208c1c281230316 0x103417e88a90c12))) (q (q (w 0x1bc37080070f02 0x19c39a87670f0a 0x1694273834086b3 0x208c1c283590e32) (w 0x103417e88a90c12 0x1bc37080070f02 0x1e3c687850ece 0x55a037c20d03f1)) (q (w 0x2c144ef868b044e 0x1e2438c846f0312 0x19c39a84df09ce 0x235417e420d8efe) (w 0x1e0c3c78785023e 0xbf63c0878d000e 0x73a106c20d0a4e 0x191c098862302ea))))) (q (q (q (q (w 0x83400380670e6a 0x1f3c12683b68263 0x89c0a988b1035e 0x6243e781ae82eb) (w 0x144c1ef886712b2 0x54c11381750476 0x5360a6828882eb 0x53410d823b0da1)) (q (w 0x14ac68581710312 0x1c033873502ea 0x5360988789041a 0x1e120bacadd0d21) (w 0x21a42df8889023e 0x7f410581750e9e 0x5c40c481f304d6 0x1e0c03387350ece))) (q (q (w 0x534685878f000e 0x1c62003c1310f12 0x138c272877f0b46 0x1e1c03387350146) (w 0x100a003c2fd000e 0x19dc4b880130656 0x28400380d301a2 0xe5a098c0670e6a)) (q (w 0x1e0c0a6c78f080e 0x1e243c383350a4e 0x16c38c8d0b09ca 0x1d3a0d7c2db05b2) (w 0x179c3c7826b01ee 0x1c641ba8b510662 0x138c273838b0f0e 0x4dc33c81af0efe)))) (q (q (q (w 0x218408480390222 0xb6416b80a10262 0x3de03387350ece 0x1e3400383c70f1d) (w 0x103c1f685f30c7e 0x1e0416d82d70d3a 0x2e7207bc78501ee 0x6bc0e94109826e)) (q (w 0x1c64273877f0263 0x19c39a80a11162 0x1e3c2268212835f 0x6bc3c08767025a) (w 0x1d9c07b86bf025a 0x5bc05841af8f0a 0x27402d810d01ee 0x19c39a84e50e32))) (q (q (w 0x1e1a058c4e30efe 0x1e02058c0b1035e 0x6be16d82d70a1a 0x19c39a80a10261) (w 0x1e3c135859c8263 0x1e2438c8a63041b 0x4c43bf84df09ce 0x1cd43b381af0142)) (q (w 0x4143a740a180ce 0x1e0c06b8801035a 0x16c46780b3085a 0x1e243bf8719013a) (w 0x11cc26e84e309ca 0x17dc30080a10f0e 0x191432185c90ab6 0x4b405882150a12)))))) (q (q (q (q (q (w 0xb7416c80f70d7e 0x19c39a876705b6 0x3052050c785000e 0x14643c640b18562) (w 0xb643c7843f138a 0x1e1400382db05ba 0xcf457e87ea81ef 0x1c23980f70f06)) (q (w 0x138c3bf84dd0f12 0x1cd43c384e50e32 0x24f406c410580ce 0x13242678b0509de) (w 0x1e0c19e895d15fa 0x1c23980a101ee 0x139438c84dd0f12 0x19c39a81050272))) (q (q (w 0x3de3c384e30efe 0xe445181d3035d 0x92c65a808b0bfe 0x48c16d82d907ea) (w 0x1e143b380a10dc2 0xe5433c410581ee 0x1b8401c803d035a 0x2cc4ae403d8142)) (q (w 0x4b6045813901fe 0x2cc098c1c507b5 0xf464881010d7e 0xcd40d785f90b06) (w 0x48c0828783067a 0x1e143b380a10dc2 0x10ca01ec74f01ee 0x6e2052c33b014a)))) (q (q (q (w 0xcd4001403d807a 0x19c39a84e70efe 0x149a01ec03d01ee 0x48c16d82d9029a) (w 0x1e143b380a10dc2 0x6ba082c78301ee 0x4143c7811f11aa 0xf43c184e70efe)) (q (w 0xf60eb85a50f0a 0x9ac31f82651695 0x1e040d7818b0be6 0x137c3bf8a930f1a) (w 0xb6c16e84b908ea 0x2843708123000e 0x1c640b887850ece 0x19c39a80f7007a))) (q (q (w 0x14d41358a62820b 0x25bc20384ab0146 0x19e208fc1710a4e 0x261c045820f1852) (w 0x284370812314c6 0x1e1403387350ece 0x1b84091820d01ee 0x1c643c287670142)) (q (w 0x4160828789007a 0x4143bf811f0f19 0x160c2fb864b035e 0x1914321863d0b92) (w 0xb6c16e82150a12 0xf438c8785000e 0x1e033873501ee 0x160c169859b0205))))) (q (q (q (q (w 0x21040d741058b92 0x22c13581050bf2 0x48c00388b11696 0x1e143b380a10dc2) (w 0x1c64033873502e2 0x402003c0f7007a 0x1ba01ec043018a 0x2094603406782ce)) (q (w 0x28629283f680df 0x1ac04584e519f1 0x64c053846f0436 0x5d43488169031e) (w 0xaac3d886b702ae 0x1ca45be406b8d96 0x1a440ca80a708e2 0x1adc0ab806b02ea))) (q (q (w 0x3b407882c5058e 0x28d2035c0d10d96 0x3b629a85330a3a 0x27c078c049021d) (w 0x41606c843481ef 0x3254571839f02ad 0x15c0c3410f8356 0x4e619e858a823f)) (q (w 0x301a0a6c9a301fd 0x283a0b3c43f13da 0x5a6003843d0876 0x139c68c841f0f25) (w 0x43456241759756 0xcb40ba811100da 0xed405384d90bf6 0x73c20280050736)))) (q (q (q (w 0x101c32384a107a2 0x27641848ab516ea 0x2bd43b6400588de 0x22c0e9406d8ede) (w 0x96c0c5c08502eb 0xb4c2df85a70ffa 0x64e01c81e703c2 0x65608185ab11dd)) (q (w 0x64c47785ab1559 0x113462a41938136 0xe4059810e835f 0x3fa0dccaad13ca) (w 0x278a0e9c259115a 0xc240e7420d9546 0x1dca007c005001e 0x24ca109c2c70352))) (q (q (w 0x156c16882cf02fa 0xa3c48f423b8b92 0x2094462424b800e 0x99631384b0849b) (w 0x2c216bc9271011 0x29f216ccbcd111e 0x2ab216dc43f1102 0x15ea16ec86b1006)) (q (w 0x8dc0b442fd8862 0x18242998463180e 0x15f42bc830d1026 0x279445389b313ae) (w 0xc540b4433b8136 0x14d42318c07046e 0x15e440986090a66 0x3fc4d981d30afa))))))) (q (q (q (q (q (q (w 0x600380008683 0x154a1acc0070aa1 0x1c32f435f800e 0xb8e00382e286c3) (w 0x22fa1bac0070ba9 0x1c2eb4397800e 0xf460038544878f 0x3ca199c0070665)) (q (w 0x1c19740f3800e 0xf5e0038636865f 0x2e22108c0070421 0x1c5cf43df800e) (w 0x107e00387ae87eb 0x502216c0070e71 0x1c1804141800e 0x10ee0038ac88603))) (q (q (w 0x202229c0071465 0x1c0644081800e 0x128600385cc8193 0x332a0bfc00702fd) (w 0x1c48f44b7800e 0x11e003804689b3 0x39a277c00712d1 0x1c14740e7800e)) (q (w 0x14360038bc6851f 0x50a0e8c00703a1 0x1c2544143800e 0x1ae035876a800f) (w 0x16bc254c21504b1 0x149628b86150a26 0x182405680e508c5 0x44c2be85790ade)))) (q (q (q (w 0x48c139808f1912 0x44e0708bf281cb 0x14ea05dc0fb0175 0x45c67641218242) (w 0x84e0a98212822f 0x1ba2295cbbd1921 0x14ee3b786811016 0x151604d8a0313c9)) (q (w 0x1fca2a4c44d1219 0x1d143bb875f1a2a 0x87c12e45518fea 0x29c5f28b568aa7) (w 0x16161da84328adf 0x248410f83d1072d 0x1c94053421f84b2 0x9d455585328b17))) (q (q (w 0x2c5c09a88868b37 0x6dc557413580ba 0x12c4ea459d82fa 0x16ae05181868b4b) (w 0x9614980250529 0x118a2ddc72105a1 0x22a443e83ef15e2 0x12822dec5bf0b8e)) (q (w 0x118c2338317087a 0x15c443e80af015a 0x9640e9801f0b5a 0x7e047811d0e36) (w 0x118c23380c5000d 0x15c42ac887d01fe 0x270a003c08f023a 0x88c062843d0a02))))) (q (q (q (q (w 0x15a42cf83d105c6 0x1dc1e980870ace 0x47405780ad063a 0x87c0404077846e) (w 0x119c062843d062a 0x15e430a80ff08c6 0x8dc03b856d0ae6 0x194c2d689230a6a)) (q (w 0x474047801f000e 0x185c32840078836 0x83c63b813306ce 0xdfc3b4401f98ee) (w 0x2c440998111003e 0x1dd41ca8a82803f 0x29c272813311da 0x7e63b801f1622))) (q (q (w 0x130203bc46f0dd9 0x48c3be401f803e 0x70c11d40878dee 0x4ce2458504823b) (w 0x304210fc08f03a5 0x88e68c8c0309c6 0x298a10fc279043d 0x252c14d42378c52)) (q (w 0x87410f423b90c6 0x2554437886a843f 0x278421681d0863b 0x1f942ac887d007a) (w 0x1a6201ec43f0e22 0x7463b18bd5184a 0xe5c1b6842d0205 0x156443e8c8d08ca)))) (q (q (q (w 0xb4c51a853087a7 0xf4e1e985c70ca6 0x1d3221ec5d9072d 0x3a245c76d018e) (w 0xfe40e744a18e2e 0x5743d3850487f3 0x10a4526892c82bb 0x100c19584048983)) (q (w 0x7ec0c780ca8657 0x21c3e940cb83f2 0x63e2038526810f 0x29a0fdcc57014d) (w 0x28e463b4405841e 0x28e2280c1111622 0xbbc66f4567826e 0x15a61c2845d0702))) (q (q (w 0x12dc1f8830d08cd 0x33322b6c44b07ea 0x12a4289459f90fa 0x118c2928b908953) (w 0x17362d782588a4b 0x1eda12ec21d04b9 0x1b143b687c511f2 0x175610580a68ba7)) (q (w 0x29a0d2c1a5014d 0x2d6c28345d795c6 0x8d43e145d9909e 0x1d603a876e846b) (w 0x176e1118c751805 0x2d4c1b5859f0b59 0xddc603459f99c2 0x176e2ed8c3e86ef)))))) (q (q (q (q (q (w 0x125e2468497125d 0x2624121831702d1 0x2bc2318c071786 0x15cc304864b015a) (w 0x34044d785f91152 0x6e405340ad8126 0x4a440181b882d3 0x43c05341b9814e)) (q (w 0x28416383f6821f 0x4a609486dc8143 0x1464079849305c1 0x18f4454843f0746) (w 0x119a121cc070c12 0x348c1fd810306da 0x228c2cd83ee858f 0x23b2170c8130aae))) (q (q (w 0xe5a249c0a7097a 0x1eda25ec07f0bd2 0xb2c2944557902e 0x166e05989b48a53) (w 0xf440a582af047d 0x18542e48b6d06b2 0x181c23380bf0186 0x1bec39f86730716)) (q (w 0xb1c3a645e78e6e 0x17ce04d8c1f0ea2 0x8d645182e10469 0x12ac29a88271539) (w 0x97604d825c8bef 0x90c18582b30dfd 0x2fa22fdc40d0a32 0x13743a245fd8136)))) (q (q (q (w 0x118661984610136 0x4a2105c20b0c61 0x32c53141299a2a 0x149451286088bff) (w 0x10fc126884e8a4b 0x188e13a833a849b 0x2b04233830d0785 0x112c061887d07e2)) (q (w 0xa6466985c70922 0xc3613a82b31a2a 0x1cc445985e70e91 0x268434645e78e66) (w 0xc32314c7630dea 0x26c16387970e02 0x19a4308881f18fa 0x2312163c16d10a2))) (q (q (w 0x26c40c463194ea 0xc36206830c8c6f 0x19422c8c5910ff1 0x3264556433f867e) (w 0x5c411b85fe8c7f 0x191e23786328bff 0x1d243fd82b312a9 0x22c1b8465f8ef6)) (q (w 0x1db408d86a286e3 0x2ec1b88b628237 0x19ae04586768177 0x22bc0b886750242) (w 0x4863ab8765087e 0x19c63e883a506d1 0x19e61b38baf0fa5 0x16d407783110a29))))) (q (q (q (q (w 0x1ed2188c80d0af6 0xabc10a80ed1082 0x66416782d30536 0x83c4c381f304d6) (w 0x1f4c388867913c2 0x204c2df86090622 0x15ec2be85790b6a 0x5c408c8487101a)) (q (w 0x29c09080c70ce2 0x29c0b8866b09ce 0x28841b4412189ce 0x10541e9466b96d6) (w 0xaec15e80c50832 0x10fc4868369154e 0x1cc466b87650a32 0x1d6437e874d0ec6))) (q (q (w 0x1642062c4870eae 0x16b41698a9d02f2 0xabc156803d0b8e 0x87413a831d03a6) (w 0x10fc38887e50e96 0xf606384e706d2 0x1cf41e9c2b30639 0xf6063803d0fa6)) (q (w 0x1df433cc43f06d1 0x19c401e867d8ede 0x121c09080c5018e 0xc4201ec0fb1622) (w 0x31606382b306e2 0xbc3238c7d07c6 0x17cc0424121814e 0x1c34c43118eae)))) (q (q (q (w 0x1d9421f811706e3 0x1bf43b1873119ae 0xf409087570eb2 0x1d2a08bc36709ce) (w 0xd022f9c73d0cf2 0x1f945ec86b1011e 0x141fc86ec8cf3 0xd045c787b502b6)) (q (w 0xd063f287d308de 0x22c04d80050109 0x140778340800b 0x19aa002c275018e) (w 0x19f21a0c4df06ce 0x19c42f98341000a 0xf40908117018e 0x2e9201ec36709ce))) (q (q (w 0x5c40c481f30c8e 0x2c4401e4117841e 0xa0c32b403d81f6 0x4863e186a315d2) (w 0x22dc0a180e10175 0x170420e84170af2 0xa0c53e88970b7e 0x146415986a30242)) (q (w 0x1f0c3aa87b90f8a 0xcbc1fa81428177 0xc641e488b70226 0x225c48685c1063a) (w 0x146468a82b30842 0x2ec39d82750f8a 0x1f0c3aa87b90e0a 0x1db4397811b0c8e)))))))) (q (q (q (q (q (q (q (w 0xd9c27380a7007a 0x1cdc68a87a2807b 0x2ee3b487510f42 0x38601c8a0d064d) (w 0xe144518bb506f9 0x32d44da857d065a 0x46e1d180c710aa 0x296a141cad11261)) (q (w 0x22cc206821d04ea 0xd0624c8380864f 0x8fc5b682af19d1 0xec2e483d106b2) (w 0xe5417c86730c2a 0x46c01c8341070a 0x1cf439f86fb012e 0x3ec19385fd17d2))) (q (q (w 0x1cda01dc3a3018e 0x124c15980c5063a 0x1d4468887a10f46 0x2a9a11fc0fb0ed2) (w 0x101c3ab843f1a1e 0x22aa193c7630a4e 0x21434c8d0f16ca 0x1d8c28c80fb064e)) (q (w 0xf411f874d0eca 0x2f0406280a6864f 0xf463bd87fb0683 0xe141ca82611369) (w 0x28c11b88c084c3 0x5c446c80c5034e 0x12841c041a78606 0x69c0538bc104c2)))) (q (q (q (w 0x149c2038303018e 0x69c1a087d2834f 0x8de05189bc834f 0x69c3be806d0736) (w 0x69e2938407018e 0x1ac2130c261014d 0x214092869b0682 0x1fd20d3c0c7034e)) (q (w 0x46a1fcc7770682 0xd0c04281f90072 0x181454984f70fa6 0x342c08c8171018a) (w 0x69c23a83f909c2 0xf411f832707a2 0x213c01c818a818b 0x16e42ac8855101a))) (q (q (w 0x46e06387490cbe 0x87c35883d30d35 0x1df20c5c52700e2 0x21401d87330bb2) (w 0xc9c063811b0316 0xee01e823f018a 0x1d143e6840d114d 0xd043d140c58fe6)) (q (w 0x322434f411b8ed2 0x1e8c159811b0e6e 0x3ec3b487511a22 0x11bc327411b807a) (w 0x69e6318d0a8317 0x46c0c581f98ebe 0x307c603423f8076 0x342c1fc43278eae))))) (q (q (q (q (w 0x46c0c5823f18c6 0xf341b8423f8076 0x1d5c37e8759080e 0x1d8c3b2873119ae) (w 0x27fc50343418e9a 0x3bc3e943d18a4e 0x31a44de808b1366 0xf441c282ff0762)) (q (w 0x31c2938589080e 0xe144248a1287f3 0x1b41e8843f0736 0x31c29384070ede) (w 0x16241a083f90efa 0x8fc08d803b0a4e 0x7540c0854e80db 0x204c15e82d31012))) (q (q (w 0x30429185c90b5e 0x2e4430a860d0532 0x307c193843f0676 0x1bf43ac80850eae) (w 0x1d943988cd70ec6 0x30611f803b0e9a 0x163fd80050e95 0x1d2a19dc46f02ed)) (q (w 0x1f941a187d30c46 0x31bc4df88b88683 0x234c4e983a50682 0xe419688550af6) (w 0xf46063838106fa 0x213a1a0c3410ff5 0x31c3a483a505fa 0x301c218860a85fb)))) (q (q (q (w 0x31c459873d087e 0x105e04d80ee87f3 0xacc17e83f904ea 0xf4417780c50682) (w 0x9343b740c5818e 0x936399877d0ef6 0x8fc04280c5818a 0x46c036833b0182)) (q (w 0xfe43a242fd8076 0x3bc35088b887a3 0xd0415983d10136 0x10344d940ef818e) (w 0x1ccc3bd876f0136 0xcec17e838501de 0x1b404280c1018e 0xbf611f811b0076))) (q (q (w 0x161268bc10009 0x3141c280ef1571 0x1b404280c1000a 0x46c01d82fd014e) (w 0x4843db4005847e 0xee3e287550566 0x1e4c01d818b18c5 0xec0c587bf1a16)) (q (w 0x143b6803d0f26 0x101c0ad85f68077 0x1b62938a931522 0x338c32b818f0f49) (w 0xf43c987c50566 0xec39d82750eaa 0x306002876d0f86 0xe041ae81ef09f9)))))) (q (q (q (q (q (w 0x25bc1c28a071126 0x1edc2558d0b08ce 0x101c2c485350f7e 0x1eda062c5270606) (w 0x31404287a5061a 0x170c2e3881310fa 0x9d406087c51a2a 0x1db43e1803b0e76)) (q (w 0x1c143dc87930eaa 0x160e5803d000a 0x307a01dc20f00a5 0x21201ec4070a4e) (w 0x101c20680c18a4e 0x3be2ff80a6818b 0x19da08dc555096d 0x112c232418b82e2))) (q (q (w 0x5c42d2418f870e 0x18245ea846683df 0xe2c04581030af2 0x1d4433a818b007e) (w 0x139c05381710b4a 0xfd211fc7510eae 0x1a0c07f89e1065e 0x15e443e84650cde)) (q (w 0x16fc2e3836d007e 0x9361598a7f10ea 0x2cb427b801111b9 0x140a17ec1710316) (w 0xcee219839b138e 0x18f445b8aa50872 0x170405980c3017e 0xacc445880b0b7e)))) (q (q (q (w 0x1e8433d85e50f46 0xbf405384e70e02 0x8fc00284b9090e 0x2fc19d41ef83de) (w 0x12e408080b30186 0xb442df863d0af2 0xcee235883e85fb 0xcbc30e85ef0ada)) (q (w 0xbf40f2829701fa 0x21f42a084390892 0x16cc454863d116e 0xb442df85c10b8e) (w 0xbf615984b9084a 0x14fc2a0835119b9 0x15ec2bc88b70b7e 0xacc5c3869e86bb))) (q (q (w 0x150410c8cdc870f 0x16cc45b82930a7e 0x76c1c385bf0b82 0xacc17e820103fe) (w 0x1e843ca85e50f46 0x29c27387970e02 0x12e4243823f03de 0x22c4ec41ef800a)) (q (w 0x2074298421991de 0xaec2868a3508ca 0x189211fc8210832 0x24341c3c4b107be) (w 0x814103823f0842 0xc4420384190432 0x121c3b285191042 0x1cc43b186fd0eb2))))) (q (q (q (q (w 0x1d441c5803f19ae 0x8660f786750eae 0x63c2af81bb0061 0x21f4216829300c2) (w 0x171c06185b30ac6 0x18a443a85bf0b8a 0xe2c53482b314fe 0x1a3413f87fb043a)) (q (w 0xc607d870f0e92 0xf1c030835508c9 0x1054197856310fa 0x4d42e285c70832) (w 0x2c5c13a881105a6 0x1d2c38887e50d1e 0xd8430d833a80c3 0xf1c1ba81450bd6))) (q (q (w 0x112423d821105c6 0x14fc0c789e10186 0x22dc43e8101154a 0x17042e385790c7a) (w 0xacc28c8a7f0b7e 0x3f4126406180c2 0x1841278c4307a6 0xd62018c0fb0062)) (q (w 0x16cc0128061817e 0x8741e982b30bc6 0x2ec39b87a30b7e 0x121c01887010f42) (w 0xa3a018c005084a 0x16e42a68559085a 0x81c102852904da 0x68c1ac8596828b)))) (q (q (q (w 0x2fc0a288710347 0x87410286290186 0x1d24346827f0ff6 0x51607d87e10e1e) (w 0x164c3d5890f0ff1 0x181c20389d88377 0x2540dd83590186 0x2b2c4d280850116)) (q (w 0x87413a8205040e 0x1d2c38887e50d1e 0x9f432b424d890e 0x22c4ec85e71166) (w 0x814103835d1852 0x12e437d80710ce6 0x146410c82b303de 0x6dc1ef81ba84ff))) (q (q (w 0x11e40c08319027e 0x10844388657121a 0x146413f821d04ea 0x514243824d0566) (w 0x12e40f782190062 0xf4c07e8ce2849b 0x9341278c4304ea 0x864018814501f6)) (q (w 0x18207ec4b903de 0x1e8c1e985e30186 0x51407e87010e6e 0x7bc25c84870062) (w 0x22dc0a140318432 0x1862e083c90632 0x15ac32b890d0842 0xacc28c821d1a2a))))))) (q (q (q (q (q (q (w 0x1f4c39e88b9007e 0x1f1c3e887950d02 0x1e8c10182fc807f 0x1e5c380867b0bca) (w 0x86401f803109ce 0x7bc0028425090e 0x186c2f4833a8063 0x278420a8375072e)) (q (w 0x204c43e8533031e 0x170c2e383e90c7a 0x121c16983110b7e 0x1d443ac8005084a) (w 0xfe3b185190eae 0x108420c8181070d 0x3f628c8657121a 0x22520a1c3f508c9))) (q (q (w 0x8240c0817915a2 0xaec37e875900ba 0x3f42738765057a 0x1d5c3b28519007e) (w 0x1d443b1873119ae 0x7bc25c84870eb2 0x271c284403f8062 0x12e421c84330736)) (q (w 0x6f41c48210828b 0x150401684650796 0xa4c0c781451192 0x16cc31e88b710fa) (w 0x171c05980c3017e 0x29fc2dd85bf0b82 0x606159821d0972 0x196c0e181450a85)))) (q (q (q (w 0x16dc2d982090c82 0x12e40be852904da 0x30c05982b3043a 0x6dc0d14145817e) (w 0x30c05f814510e2 0x5160c0821d0972 0x17bc224846b0751 0x2541af84650c3a)) (q (w 0x3fc4f2804306da 0x156443e86410202 0x51432f85b90b6e 0x1c3c3f084b9084a) (w 0x139c3a4821d0ff6 0x17ac19d41458f42 0xf7c171840d0c36 0x63c4f08449106a))) (q (q (w 0x22dc409887d154a 0x17042e185c70c7a 0x6f628c873f0b7e 0x50e1b6832f0285) (w 0x21445988351189 0x50c081808b13b2 0x21f4409829713c2 0x198c33085830ab6)) (q (w 0x70c0db853f0cca 0x29fc53e817d0412 0xacc28c81bd06a2 0x1cfc37d80710e96) (w 0x50e25c8425090e 0xe42052c0a507b5 0x294059881103e2 0x21436a820d02b2))))) (q (q (q (q (w 0x2024058815b0116 0x169c2d9886316a6 0x9d410e82d30b7e 0x27845ec80ec814b) (w 0x16b42d3887d0c96 0xab41048179153a 0x9d402e8487055e 0x6ea058c7e50e22)) (q (w 0xa4c0bc81b706b2 0x16fc2d385b310c6 0x30c05f80b110d6 0x9d410e84b9090e) (w 0x68a058c7e50e22 0x16d408083910086 0x2a742d685a90ab2 0xab404a820902f2))) (q (q (w 0x2c418e81d3055e 0x12e438887e5014a 0x874053820f00ba 0xd7c1fa404384ea) (w 0x4fc20c8479014b 0x108448680c3017e 0x14641e988710cae 0x9d402180b18566)) (q (w 0x5142738143043a 0x7bc018805d007e 0xf0a021c487000a 0x30c49684190896) (w 0xf4c31e8657121a 0x1e8c2df821d0566 0x2ec39b8cc10bca 0x51402187970e02)))) (q (q (q (w 0xc401f805d090e 0x182018c00503de 0x195c210890d0172 0xacc28c83d31a2a) (w 0x1f443e9873d1172 0x7bc01f80310f8e 0x322a018c005084a 0x29a01fc0310c8e)) (q (w 0x10f454f40438c8e 0x23141cd8315069a 0x21f410b853505f2 0x145c29088a91026) (w 0x225c2df85c30b8e 0x1034159848714fa 0x7b43d18085190e 0x1e843a88797000a))) (q (q (w 0xc6018803f0f2a 0x1a3440580b3086d 0x21da01fc0a7067a 0x1b64357803905de) (w 0xfc1ca81ad06fa 0xcd4042833d0aea 0xfe3b187fb0566 0x17c202ec39503d1)) (q (w 0x7a41c287290956 0x1fac13040618a32 0x20c40f480b30012 0x3b619e815907b6) (w 0x4040c581e1014d 0x10e430980e7025a 0x3b436a81050172 0x1843b287110fca)))))) (q (q (q (q (q (w 0x3ec19a8085081a 0x14aa073c33d038a 0x2e421c80cf03ca 0xacc07d86c7020a) (w 0x14ea076c5190eae 0xf6c0f480b3072a 0xacc2ba80a701da 0x71407387d30eae)) (q (w 0x1419e80fb007e 0xe142cd40e78062 0x12076c72b0072 0x292201fc031007e) (w 0x26c17085ed0afa 0xf43988335010a 0x2cc4eb4105867a 0x1d2c1ed821d04ea))) (q (q (w 0x1d2a09fc2b3048e 0x50e2068c470532 0xcf459d413f827e 0x7a40768434828b) (w 0x21409f840d0872 0x39c0828145066a 0xc4002833d038a 0x26c671403f807e)) (q (w 0xcd404280ed8fa6 0xfc3ab873d1172 0xfe07380050062 0x2f92073c09b05c1) (w 0xc401f846f02ee 0x46403a4031800a 0xfe01880fb11d6 0xdac1cb8301114d)))) (q (q (q (w 0x231417c818f0892 0x1ccc31b82f107f6 0x21420688eb005e 0x1401f81ed0efa) (w 0x1dec3a687710dfe 0xfe01887690ede 0x2143be840d00c1 0xfc3b7877b066a)) (q (w 0x3ec03a8031000a 0x2cec5f240318062 0xfc19e803108de 0xecc03b4031800a) (w 0x3ec5888030807f 0x1de65280a68063 0x278422481c30421 0x29fc552853f031e))) (q (q (w 0x194c2e488b710fa 0x146415986550c9a 0x41441e8530820b 0x11d430284ab09be) (w 0x85424d41058a32 0x14bc135864d1696 0x4143ce8bd30986 0x12ac1f182b30a32)) (q (w 0x31f430884750c0a 0x292082cb7d014e 0xf8a052c7d90e16 0x207c10e82750162) (w 0x18445b58c7d020a 0x19a407d8b110062 0x9d403640b18062 0x193a082c52700e2))))) (q (q (q (q (w 0x174412e413f88ea 0x16fc06185a706b2 0x46a0a2c2d10b76 0x11942a1834f09a6) (w 0x1a3208dc6650c2a 0x14e0fe820500a6 0x18242b6811b08c5 0x15f42bc85831146)) (q (w 0x14c2aa854d051e 0x26c3f9870f0fc2 0x9b413887fb0566 0x2fc0a240538e92) (w 0x1c3c13880530b76 0x338c3fd82b30e92 0x2dd4042809b0ff6 0x1fcc3a484e11a16))) (q (q (w 0x11d424387630fa2 0x46e01880b1027e 0x15b20a2c3030505 0x21404d87fd064a) (w 0x16bc43e82d3028a 0x195432984910b92 0x146432b8533154e 0xf43988cd70eca)) (q (w 0x11d43ac86fd0eae 0x46c01880b1027e 0x23142b482f8828b 0x39c565860d0072) (w 0x244a073c21d0136 0x5de01880b1027e 0x103426180e70e95 0x39c076873c81cf)))) (q (q (q (w 0x514082808502ee 0x2c409f84750236 0x3b607d8b110062 0x4663bb84e10231) (w 0x1ccc3bd8c6900d9 0x146463482d680db 0x1b4042840d0efa 0x11d408c8733043a)) (q (w 0xc43bd874d0162 0x1842036c0ed0ede 0xed411b40b18062 0xc40d387f281db) (w 0x17245ac41198162 0x101c21c84630c2a 0xe145908d0a8237 0x46c2c280b31366))) (q (q (w 0x26f404587fb0566 0x1d8c29383b5080e 0x1d2400280310fe6 0x6740d081408237) (w 0xb6408a814d04e2 0x2e604d80b90562 0xe431f805310e9 0xe4c253838102b6)) (q (w 0x1d2404d82fb0966 0x532029c7fb0566 0x7d421981990166 0x129c17f84f90766) (w 0x1640b983071202 0xacc685805302b2 0x26c05c86d30ff6 0x1d8c3f0811b010a))))))))) (q (q (q (q (q (q (q (q (w 0x143a480310fe6 0xd8c3e881190162 0x31f2029c06d01f6 0xed422f40b18062) (w 0x29a05cc06d000a 0x297c3174115822e 0x2314255843911ba 0x16cc454887d089e)) (q (w 0x16fc2e385c90a2e 0xf8c1598a7d112e 0x2df4053818904d6 0x1b40188005081a) (w 0x14c05c80850162 0x3ec588803116d6 0x2cc5008cd28173 0x9d41f182b30afe))) (q (q (w 0xf8a08bc80f076a 0x2c408b8085058e 0x1b4018800501f6 0xc45b580b900a6) (w 0x31fc26f85de8163 0x2c601880fb0162 0x40c1f882ef01c1 0x185430485831152)) (q (w 0xbe45cc86888173 0x29c20680b9170a 0x1fd41598be11a16 0xc40fc8c631a16) (w 0x2e600280ed010a 0xc405c8c6311f9 0x2c44058805300da 0x12fc08e40b981f6)))) (q (q (q (w 0x231431888c90c2a 0x92411640ed8566 0x17c4032851707ce 0x6c1c284ab0766) (w 0x255c6818901094e 0x10e402c830702e6 0x1c40428d0b01da 0x1cfc3a288b30e96)) (q (w 0xb92032c80f0e62 0x101c05989b3070a 0x25ba076c08b0a4e 0x26f4076832312e2) (w 0x149446240ed876a 0x279208bc09b081a 0x10cc02c80b300e6 0x279402c80728233))) (q (q (w 0xbfc48040738136 0x2cc21983b300b2 0x1ce21c840d00e6 0x45c0398193014d) (w 0x19413a80ed010a 0x14c05c80b10062 0x12a2032c00500da 0x26f4299808b0a2e)) (q (w 0x1ce29383b5080e 0xbdc0bd84110a69 0x17bc2c983ad02c2 0x2fc19783590bba) (w 0x26c4f287fd0186 0x22a44098073010a 0x16fc2e185790b4e 0x22e427087d31a2a))))) (q (q (q (q (w 0x1f343ab87070e7a 0xc4212848700ca 0x14c05c80b106ce 0x23f2029c00500da) (w 0x48c07d8ac50076 0x14e01880b100a6 0xc43bb84e1005d 0xc4334402f80a6)) (q (w 0x1dbc076806580a6 0x2c6029800500da 0xecc4ed82ff1485 0xe4c0ac40b98736) (w 0xe435e82ef0702 0x22a40818bcd07e2 0x231430a86090b06 0x2e408c840d0872))) (q (q (w 0x2c4042840d0136 0x1dec3a6806d1a16 0x1ccc3b780310eee 0x140328053005e) (w 0x2b1401d8d0a800b 0x14c3bb8065000a 0x8ea002c03101f6 0x1272017c5a70b66)) (q (w 0x285c05d40538166 0x10342e4808502a2 0x2434623866504ea 0x146458c80a7154a) (w 0x30fc60182b318b6 0x1034642865680cb 0x30040a8808506e6 0x300c1598b19014e)))) (q (q (q (w 0x9d407e406d987e 0x1f5438487430302 0x218a058c2b309c6 0x16fc10e848f0b4e) (w 0x2ec3cd87370cb2 0x194111806d0162 0x316c60085190566 0x1b60028c3f1806)) (q (w 0x2c653f81fd0e29 0x222445b8c710a29 0xacc2df85c10b66 0xc4c1a383c48173) (w 0x301c2328b810046 0x180443e865b13a6 0x2c432f85b90b66 0x28ac0638d070172))) (q (q (w 0x1fec15983670f86 0x291c2a140238ec6 0x17042d988b7052e 0x2cc58440ed8b7e) (w 0x150c21c84350d0a 0x16e42d985590cb6 0x29fc05887490a52 0x13440cc80ed14fa)) (q (w 0x8c19e84c9099e 0x1fec27282b3014e 0x11cc3f087ed0ec6 0x90a011c4b9000a) (w 0x3f637e8085183e 0x123c12d808b1855 0x204c21385310736 0x182430685af1112)))))) (q (q (q (q (q (w 0x844232834b0c2a 0x106420a853d08a6 0x82208bc43f154e 0x14c425783d7071a) (w 0x198443e881308ca 0x105427281170cc6 0x119208bc43f154e 0x171c45b887d08a6)) (q (w 0x106408b82d30b82 0x2a9c15d82bd082a 0x5443988cd7121a 0x1bf43ac843f01fa) (w 0x1d7427280a70a32 0x7a4279871481fb 0x124460e83ee822f 0x21460f809b0652))) (q (q (w 0x45c3428cd70e62 0x3f43aa833d0992 0x1d7428c84e5014e 0x12e400284730eca) (w 0x466036802306ce 0x54404281250d61 0x1ac208dcbd70f8a 0x29c08d874b043e)) (q (w 0x143f78bd709ca 0x46e08c806d0046 0x55404285fb0241 0x47615983670972) (w 0x6dc1a882810b29 0x2e4486873f0042 0x341c44283d3019e 0xacc28c80c7087e)))) (q (q (q (w 0x16fc24784ba8173 0x1cec13a8d150842 0x48615985190f7a 0x4740908bc10171) (w 0x8c25c80050236 0x21205cc11900da 0x39e13a80e70d0a 0xf6c31889770109)) (q (w 0x2cc21a845b0872 0x14fc332855b052e 0x39c3a5802b0566 0x133c26881170332) (w 0x29b42b7833d0992 0x11cc01181190172 0x1c72011c06d000a 0x6640a4858303fa))) (q (q (w 0x146455280cf0cca 0x24a205cc0a70566 0x12b410840e78046 0x204c29f85311962) (w 0x17042e185b3116e 0x110c0738a7d0b7e 0x1edc2ab80b9088a 0xacc3e885190972)) (q (w 0x1f2c27287570fa6 0x22e205cc0050046 0x6640768a7d0162 0xcf426484cf09a2) (w 0x139415980a70172 0x8c3ab87cb0fa6 0x8e002847300da 0xf02036c00514ce))))) (q (q (q (q (w 0x3062058c0050046 0x126c05240b988fe 0x170406180bf0632 0xf4c21084c3121a) (w 0x201410e82751a2a 0xacc05885190172 0x140118c0900da 0x8e0028023088e)) (q (w 0x1df2036c7a9059d 0x11241eb40a58046 0x122c436849c8163 0x1461786510166) (w 0x8452040e78046 0x40414d89bf0a7a 0x160c2ad86010cb6 0x10fc32286430c7a))) (q (q (w 0xa413b85948043 0xa6c4df85310053 0x15f42da88d31026 0xc141fe40ed8af6) (w 0x26fa08cc167080e 0x222454e829b0052 0x185430485af0ab6 0x87431582b7056a)) (q (w 0xc4c1084029887e 0xa42328463069e 0x3b407f808b0232 0x8428284950912) (w 0xadc1cd83a70742 0x87431584c1056a 0x17ec04281510e66 0x1d343b886ff087e)))) (q (q (q (w 0x138c26e86510a32 0x863ba84e5014e 0x10e42d9865b0a79 0x1ccc10e89050536) (w 0x13240cc84d1022e 0x843b6833d099e 0x14643a6847301ce 0x30bc328877b014a)) (q (w 0x8c3ba84e5014e 0x86011876f000a 0x1a645ea80e5000d 0x8e3b186fd0eb2) (w 0x210413382270195 0x32a014c0a302de 0x9a2052cc9f02de 0x2960b780a5044e))) (q (q (w 0x7a2065c7f10051 0x1f42072c2f9070a 0xacc406857b047a 0x29fc03e859c81cf) (w 0x16fc28a829714fa 0xacc2bd85790b6a 0xe42d5407d818e 0x1f84073807d0202)) (q (w 0x9543b187c3018e 0x12e02580a680fb 0x29a073c715014d 0x11ec29f40ed814a) (w 0x2c84052411788fa 0x46638a805909f6 0x1cc437e875906e1 0x1d7427280a70232))))))) (q (q (q (q (q (q (w 0x44c3b18757187e 0x16424e41138eaa 0x30fc05981130237 0x1d7427280a71812) (w 0x10a45258c068227 0x15ec2bc88d30c12 0x8c3ab411d887e 0x46466b81130e62)) (q (w 0x30fc3ae84e5014e 0x4e2011c0050042 0x392090c55d01b2 0x48404289e5104a) (w 0x8c3aa875701f6 0x4643988cd70226 0x30fc60484e5014e 0x8400287630eba))) (q (q (w 0x28e0518c9e8047 0x44e13a8a171981 0x1f145eb86790fa5 0x29c08c874b04ea) (w 0x1fec60187ef09ca 0x16f2091c0050042 0x3ec09041258166 0x4b402c80a4827f)) (q (w 0x21ac14689e4814b 0x16bc052874b04ea 0x39430a85c90b06 0x29c09f80850fa6) (w 0x1fbc6018a6709ca 0x8400287fb0246 0x31bc35140a58046 0x28c014826b0072)))) (q (q (q (w 0x8f42e080ba8053 0x8424982b30052 0x31c1b48c5b0bb6 0x141118023113a) (w 0x32141bb4029814a 0xda40148085081a 0x31c0528c5b0446 0x30040118005113a)) (q (w 0x17044b14029800a 0xacc03e823d0e92 0x840148023014a 0x266c357407d8f86) (w 0x31c159823d0af6 0x1f4403e80850f86 0x1f601180a50042 0x16aa051c4e507a9))) (q (q (w 0x6dc104405980b2 0x1194296805f019e 0x17043058a7f180e 0x1bec21f86f9047a) (w 0x9f45e4873b0e7e 0x17e159828104ea 0x10541fa824b08c9 0x123c19784590832)) (q (w 0x16fc2d3857904b6 0x22dc08b85c710fa 0x11c1598a7d0b82 0x29f42df85790206) (w 0x168a023c0bf0186 0xd9c05380470116 0x8f439d87050f7a 0x28c02f8a7d0b82))))) (q (q (q (q (w 0x334a023c2b301f6 0x170411e80471a0a 0x28c159805f14fa 0x3224352404781f6) (w 0x16402385570e7a 0x28c05382b300fa 0x3ec0028023014a 0x13a2023c0210052)) (q (w 0x213431884230696 0x9f439d86fb087e 0x1034159828104ea 0x1cec3d2830c80bf) (w 0x17c1bb87050f72 0x22e420b405f881a 0x46402f87b70e7a 0x29c01084b900fa))) (q (q (w 0x1401180a50146 0x11c042802901f6 0x2e414c88048053 0xf046068447087e) (w 0x1402380850052 0xa601180a50566 0x15640cc88cd1065 0x2f4405980ff029a)) (q (w 0x46c07d8121010a 0x17e01c8100808f 0x1f607d855d01b1 0x6dc2a185550ad9) (w 0x18242668a7f09a2 0x66445b88a30b7e 0x15f42bc827104da 0x2794669814d0af6)))) (q (q (q (w 0x1d2403e80850136 0x29c08d80b3008e 0x316c3e884e5067a 0x1f8438787ed0782) (w 0x17a426c40478566 0x22a443e807f05f2 0x12342df85c70a42 0x19ec22c8a7d112e)) (q (w 0xdcc3cd8797190a 0x1f742d280cb010a 0x300421282b302de 0x144c21c866680fb) (w 0x96405982150b0a 0x225a051c3b519a6 0x36420381590322 0x22c1de870312fa))) (q (q (w 0x3ec1da880f0146 0x16fc2d985a70566 0x28e53e85c1116e 0x103405fc12519a5) (w 0x29f405180850c6e 0xacc600807d0226 0x8c0528029008e 0x127203ec0050042)) (q (w 0x2cc2f640a38072 0x30c14b40c781fe 0x217c2d081b70002 0x2c3406380970442) (w 0x17242c1855b14fe 0x1bec45980e50c2a 0x9d413e88b90e7e 0xcf425c82b30502)))))) (q (q (q (q (q (w 0x2ab405980a28003 0x21f4072873d13ca 0x29f42df85c70af2 0x46434280850002) (w 0xa402381d700fa 0x140108023014a 0x904059880a8003 0x7a41ca83930d0e)) (q (w 0x29c58c84e5067a 0x29401482b30002 0x2fa000c0050046 0x9d4042840d08c2) (w 0x2e4402865d1a2a 0x11c0008471088e 0x294159800501f6 0x601080290046))) (q (q (w 0x2ac44d840238efa 0x1f9c68b843f0d42 0x139405381190e66 0x1db43ba874d0ca2) (w 0x400280230ede 0x140008c2f0042 0xbfc3f3826e8047 0x19443f380fb035a)) (q (w 0x8c00280010042 0x72c0028001185e 0x10ac54c85428003 0x8622e8452800b) (w 0x118a011c825018d 0x8a014c9db183a 0x8e19e80e5081a 0x14143e285190f85)))) (q (q (q (w 0x342c64088fc808f 0xfc536801a80fb 0xe641c1403f88de 0x28e4038c06812f) (w 0x1c4a052c15b08d9 0x11b435140b9938e 0x16c57c8724817f 0x1d54193876480b7)) (q (w 0x28e05187bc8187 0x12063c40d0485 0x2bdc05e82970332 0x11a002c7bd0eba) (w 0x2312023c21d0e26 0x201a05ec7a11a32 0x167a065c4070a4e 0x123c54e40cf84f2))) (q (q (w 0x1fbc3fd82790a6a 0x204c30a85af0d62 0x21743e240d98c1a 0x24c06740fb8d62) (w 0x33e35887fb0f46 0x14c2065c0cb0db1 0x87428c8a9d0266 0x46e0d580a68227)) (q (w 0x29a090c16f014d 0x594053412382e6 0x15602a80a6824b 0x6c2096c1f3014d) (w 0x5c4053413383ae 0x13e02780a6827f 0x29a0a0c953014d 0x1c7c053414591b2))))) (q (q (q (q (w 0x5360df80a68293 0x29a0b0ca3b014d 0x15940534165959e 0x5c649d80a682df) (w 0x29a0b9c9d1014d 0x1bcc05340b5816a 0x5e656e80a682ef 0x29a0bdc1d717c9)) (q (w 0x75c395416382c6 0x6061fb80a682fb 0x29a0c4c1d70c71 0x323c053418b8c2e) (w 0x64651480a6831f 0x29a0c9c879014d 0x2d2c053419d8456 0x68e24180a68343))) (q (q (w 0x29a0d3cb79014d 0xdfc053406980d2 0x6c624280a68357 0x29a095c12b014d) (w 0x7ac05341b79a4e 0x6f614880a68377 0x29a0dfc633014d 0x2bb405341c39752)) (q (w 0x74e15380a68397 0x29a0e4c1c9014d 0x2dd4053404d809a 0x7ae10580a683cb) (w 0x29a00ac015014d 0xcc405341ed90b2 0x7c60eb84d683df 0x29a0f9c575014d)))) (q (q (q (w 0x284053406780ce 0x42608480a68143 0x29a094c129014d 0x75c03e41f58b4a) (w 0x3860eb80e080fb 0x29a02dc05b014d 0x1640534097812e 0x46608c80a680b3)) (q (w 0x29a0a8c151014d 0xbc053403b8076 0x29e34280a6805f 0x11ba0ebc5010109) (w 0x3020fcc4690e26 0x11b2060c407081e 0x1a4a104c59913e6 0x3240a5420b993a))) (q (q (w 0x664268808c8193 0x23619e84cf0992 0x21f405380e50109 0x1bd453e85c709ca) (w 0x436f86dd1a26 0x29c02e8ac4814f 0x17600086ef0dd2 0x17467b80790d25)) (q (w 0x1bdc15986f50dd2 0x238400086df0dba 0x70a02ec00104aa 0x2cc2fa40798026) (w 0x29e5a9802f0116 0x1a6a0a5c87d01c9 0x31a429a848f08da 0x185430685af1026)))))))) (q (q (q (q (q (w 0x534042840d118a 0x1394034876d087e 0x1dbc3ba805d04aa 0xf5a106c6510efa) (w 0x146c2338535071a 0x159c6868bd90d1e 0xabc15686090c96 0x2cc18e802f048e)) (q (w 0x9d412a809f0bea 0x1d9410e871100ae 0x33342b488c4805f 0xd0c35880d90126) (w 0x15c13a802f010a 0x23fa017c7ef0eca 0x18d414c85c70296 0x36613a86d511ca))) (q (q (w 0x52e02b80d30939 0x52c3e284970159 0x2141a180d90d62 0x1d943f7802f029a) (w 0xbe02e820d04ea 0x6b44a2845100f1 0x12e423980fd0eaa 0x2b203cc05706ce)) (q (w 0x1a643aa850f091a 0x1d4c1e686bb0296 0x1d7403c814d010a 0xbc02e820d04ea) (w 0x2345c087bc80f3 0x11cc10e85190226 0x1ef424780be811b 0x10340ea80e506ee)))) (q (q (q (w 0x204c43e814d010a 0x16fc2e185c70b4e 0x17401780791a2a 0x27da017c20d04ea) (w 0x1d1c36680b30872 0x28c19e855d0272 0xddc3de4079810a 0x23403c840d01ca)) (q (w 0x22dc409887d09ca 0x171c2d385b30c7a 0xacc2df85c10b86 0xbc61c8c3d1a2a) (w 0x300c017c20d04ea 0x106438483c280f3 0x44c012892d0896 0x87403283d30986))) (q (q (w 0x18f42d985a704ea 0x45c2e188130b7e 0xacc68a85c1116e 0x2f7404f838e80cb) (w 0x2361da81cb01a6 0x23604685db0d3d 0x34c36687dd0799 0x159c34340a38396)) (q (w 0x88c23280050716 0x1604684e30146 0x1fc246836b0f35 0x112418a83970bd2) (w 0xbe40ea83770896 0x14042840d118a 0x204c43e811700ca 0x16cc4548889116e))))) (q (q (q (q (w 0x16fc2e085c30b8e 0x9d403c8d150566 0x174106802f187e 0x12f2002c02f1632) (w 0x225c2df83cf1152 0xbe13a886b0532 0x127404b81990e4d 0x123c22c4065867a)) (q (w 0x21435284ed08da 0x169c60084e5029a 0x1f4c68a82b30b7e 0x9d400287570f96) (w 0x34a2002c05d041a 0x13943ba81110356 0x3e4002805d0eea 0x4c4e54079800a))) (q (q (w 0x13c3ca8b47072a 0x1dbc09784e3080a 0x1e43e584e50f96 0x316a002c05d000a) (w 0x1740028085029a 0x1f0c30c8c068027 0x16cc43e805700ca 0xb3c2df85c718b6)) (q (w 0x24d43fd82b30fa2 0x1f4402e80f90026 0x1394002877b0ec6 0x1412002c0050fda) (w 0x2d4a009c47d08ee 0x26ac2fa405d995e 0x338c2df808b0b66 0x1732032c2b314fa)))) (q (q (q (w 0x1ac42fc82730126 0x103c40d407981f6 0x1460288c7680ff 0x23617280dd0be9) (w 0x28e16788991011 0xb3205fc0690dbd 0x6640fe829310de 0x1bda06eccad168e)) (q (w 0x1bd44a780c50986 0xc436f86dd04aa 0x161c26140f9800a 0x1bd44a780fb8dee) (w 0x7c37486df04aa 0x51c5bb40fd8dd2 0xd642c985970ff2 0xc407e86dc8227))) (q (w 0x7a43a840fd800a 0x10fc1c2838b0eaa 0x19d45ea81d11042 0x335c3b187570ace) (w 0x12f84aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,117661637238967),(2,129208052826167),(3,164713282907300581937537245383196120678425),(4,14161666199),(5,127008761372879),(7,129208120172658),(9,203417369485362),(10,127008022716462),(11,1058472920119418994),(12,12215115830),(13,14228750536),(14,1277985),(15,794657),(16,63140865388218089759947553059124158536),(17,4766908537161725260207902129643542),(18,1414163272303001611),(19,1277980),(20,479156623139417778155876111317073861459982),(21,819723859510845494),(22,37782916774043986778521632),(23,90553363750259384712343385261445972170757882067214368),(24,129208119935007),(25,1058448728380383377),(29,13892722734),(30,1040445325859037242),(31,71032915284519799867490418),(33,129208119345198),(35,111833681612737175081148471),(37,9731956782),(38,8523364149783822516270),(39,87420906364974),(40,113810124955681),(41,1058466322848006171),(42,10671480878),(44,118211393019950),(45,8634008573884255952942),(46,767577834724871221374016225335),(47,1288108110657085466),(48,319903810806420710790350677079479454203936),(50,4198852490671563435545028974796832),(51,127004935569454),(52,986402128518447150),(53,842273747042017394),(54,37783211994006760236449824),(55,10588994101595125514272),(56,14564114486),(57,62480003920862672815812206777862651959),(58,1058445978594336832),(59,1040455772025577518),(60,539779338072021887310604197938),(62,15703859233),(63,284755528881373902943836905494),(64,4206118886174890352650),(65,120407261962397),(66,1753174),(67,10604216353),(68,66498779238556251163148428),(70,8043717278671794593948),(75,932356184949768238),(80,68613440102104832433602606),(81,215421214094086426220741001247),(82,11437733493363985276953),(83,37728467910889924920074605698529372680103653687342),(85,126456051449903),(86,164715609056293214608402239853931062886425),(88,20771641865699894035115444214281109538),(90,936862535235395630),(92,503637012845616319352831089184252593586186),(93,11806844050964147191840),(94,106393515834298360130027552),(95,986402122142957598),(96,1040445319886348313),(97,12987489730270518001696),(98,1040445321497026649),(99,20771641890459601515178759533948583968),(100,247615513096422299863840210971),(101,13892370521),(102,117661637206080),(103,4178483422242183260276797097828384),(108,319899821844436034226771980979230912995360),(110,411039012307689548601446776878),(111,14027448353),(112,8634008580473741369359),(113,995415378846400626),(114,871580820129416288927610495008),(115,113811735838766),(116,37781330205425513064038426),(117,64681995983901793487945753),(118,824241204711276590),(119,1040432129304018990),(120,87421510402193),(121,156547503123621811077211596800599508926496),(122,14228775063),(123,118208171557009),(124,581894387238194213651885776928),(125,3204920333626667264047494847528990),(126,1058448177617592375),(130,4685796232328693435870563699007547),(131,69823362131476081516896302),(132,716158662750642222),(135,1058448727105191982),(137,28685426392421414464849089134966413815331487367178),(138,8523233532199549419566),(139,208915598712892),(140,113811735330862),(141,129205167022126),(142,710642567847198789508945674266),(143,118211392823446),(144,12282290222),(145,15503515694),(146,11342766126),(147,85771571437601),(148,435600478936107654096075691201383096385566),(149,1058455326389551150),(150,96768433111086),(151,39050433554808444084022277700718092320),(152,8523382164185217736858),(153,128654404575279),(154,510068776465049429567603081233),(159,127005875298350),(160,93469830922286),(161,3691698164114307475834812584394784),(162,127006881947694),(164,8375664079362954739758),(165,1058466322848145565),(166,118211392823342),(168,968376186747904046),(170,981902930159788147),(171,12081004712),(172,121510733349021),(174,276895188119542529707702894009510433681369394770706466),(175,13893034017),(176,8634058125027579256878),(177,100616723832878),(178,11812552750),(179,37783211994024354503131168),(180,708172733762614003680923615263),(182,113260301795358),(183,8670987648019868377134),(184,93468220309550),(185,11812397102),(186,1040449725315268631),(187,8670956121171933675566),(188,8375664084310824402990),(189,8670987648569691291695),(190,71032472508611135775072303),(191,29233222134314316329594321042099601097795785900042),(192,6936818037214422122542),(193,777500097263769103972054827067),(195,118211392749710),(196,1053945129088532527),(197,127005405356078),(199,1040450275608231982),(200,127558852730926),(201,932333094467485742),(202,160949132097927575430135726094),(203,12987543773460409483296),(206,851283145722650670),(207,8633913962000344662043),(208,1040432681274720302),(209,6899906540716881657902),(210,102815948431406),(211,113811266019374),(215,309521584070576445756839034909),(216,12081045550),(219,8634058125025700208686),(220,4766829272729370187430001906024479),(221,6752305562130656182318),(222,102816619421742),(223,15503999022),(224,128655074705455),(225,113811265994798),(226,127007486197961),(227,129205166858286),(228,6369444191567960533318928238567470),(229,118208171556910),(230,36573843362474465589395478),(231,1058472919313989746),(233,932347938612379694),(234,113643491624268673533354039),(235,704545),(236,6369444173129812637842476311650351),(238,3579439765654531617179110517549393493321203744),(242,127008761372718),(244,129207314809039),(245,12550774830),(246,127005002817582),(247,118210050646062),(248,86869069389854),(249,15503843374),(250,11141259310),(251,12986944725439192760337),(252,916146661986501892092209881143),(253,113810863169582),(260,846844687145160997130964754457),(261,391225626700386098492039684126),(265,8670811987840976789619),(269,842273746773524594),(274,8597025012095827361942),(276,102816485367922),(279,100067639189619),(280,15436726296),(282,1042411403778606690308607893526),(287,766338323979404698059998567592840815534500389121257914400),(289,170161290366645055612344402610657182367776),(290,124257230561394),(291,12483526717),(295,7600878292668978028559),(306,1837526379173314600),(317,11806208973589042167833),(322,12214255649),(323,2028399433919380983149711151349784),(332,299610809352780439751368302624),(348,13892706350),(365,309514329630138468605683499040),(366,299607786041985620508739362830),(368,1042382087327481035551121268758),(370,13960339607),(371,1058472920455176306),(373,986402131404865678),(374,8523382168583801094294),(377,1053956124741918766),(378,1035913683047817277),(380,12987052816778589241376),(383,14228791503),(389,37783211944481459865616416),(397,119852807954519),(398,299616248522722925113529073690),(399,842273747646120104),(400,1058466323519627468),(405,981902929555538035),(409,1824007879146070043),(410,1058472920723677391),(412,124258908258418),(415,15791448868271919063071),(416,35560540592837951690526592687690473498),(417,14362312793),(420,96722736381093845670412320),(424,11806479223652350337056),(427,117269494144196338226946082),(429,12987489691780497276944),(430,390664928867130291536367067595805743661088),(431,224852409729034),(439,37783211944482009621430304),(442,1824012830304206920),(443,309514329630174497402702463008),(444,1053966571511668783),(459,1747451636638908488),(462,122105197422654854925770786),(463,102816485294234),(466,14630715485),(469,32947139636544433371283490),(472,118211795902578),(473,120410819158130),(475,8523238036351483216022),(476,8634062632476034154611),(477,981902930159517811),(480,15705358456),(481,247616118444883924500303011850),(486,4612122915974116999197),(489,309521584070432314625576140826),(492,124259109585010),(494,53497365842395795596451862),(496,14564262037),(497,15705161852),(498,102816619053134),(505,1062978719843835950),(514,11879456814),(527,14942074387581001416719),(535,8080516178031825715357),(539,986405979695562867),(541,34712057819312087065533747433459632737751801389090),(547,15705358432),(551,15939040835254534996024),(554,510079051633395754579089604622),(555,12482723873),(565,194620672491619),(566,11437526309087280939033),(567,129208120270962),(568,15705358563),(569,15436898419),(570,15705333875),(576,8670956116774760177821),(584,849264650346164774728439889952),(590,1058466322848104590),(609,309521584070535900715809177632),(610,1017933376915914866),(621,819740898450939932),(631,1010265462141132823407404638240),(639,4422075361466498960470792552775712),(643,916113412467674390415538610231),(645,134705409843314),(647,309521583664748077784295014425),(648,134155586650226),(649,134154512908402),(659,127008090284239),(667,126457662898204),(668,2454458790730544387276827103854623),(674,26297162157928485549760538),(675,106390084357094681826557981),(676,309520072249075010235386822685),(677,927841584031473721),(680,11806970151753713795104),(681,11437499269896189689875),(682,15089887040847405711394),(684,3514655),(685,3547451),(688,14430126223),(689,3481873),(691,118208171581585),(692,281777395940179522902717084389051325669398),(696,3514649),(697,3547417),(699,36573585072016539659739153),(700,3383583),(703,8634062633025789968498),(704,6442917943),(705,3547423),(707,86867928883230),(709,1053944578527313966),(710,1053969321029132430),(711,1017933926604423282),(712,421967084667289578646179748031015021772834),(716,12618117929805699014681),(723,3383607),(727,3547447),(728,13893181599),(729,3383611),(740,3547457),(741,3187043),(743,117659959279639),(745,981870486714253360),(746,11879686190),(747,842268248410013742),(752,1058473471284658290),(754,113257550340174),(762,113810125045910),(765,20771641890459601515178759533948788768),(775,14497235030),(776,15705161848),(783,123617129618052973334986786),(784,963220717485135060304172531784),(790,1040433780786192499),(791,777500097263769101223275757627),(797,9003029041347177382002),(798,3383667),(804,120410483581133),(808,15436726336),(814,8338914727845095194738),(815,11585374999400195514394),(820,15705161792),(842,129208187412594),(876,1753177),(913,118761685901495),(916,127558852665527),(918,15385102504420222361626),(919,128657491869786),(949,842273747041992818),(965,1058473471284396146),(975,842273197286178931),(992,109413957820530),(1016,120410952818802),(1023,1035883995898322977),(1026,128658296979510),(1033,3449209),(1037,284755528881373903497283764246),(1039,128656686366774),(1040,36574286124865180886564896),(1044,13023964332520536506428),(1046,36574286084320138245832736),(1047,1058472916629209118),(1051,113261911916591),(1059,284755831075917288663650066470),(1062,309514329630174497402702397472),(1064,128656685604951),(1067,927784407883046935),(1069,12987471686730588627024),(1072,968374535870169230),(1073,11437526296992653131814),(1076,11806479192865622130736),(1077,11806461178467179749408),(1086,3514721),(1092,3383643),(1099,36574286084320138514333728),(1100,2629943),(1101,19647073926779507122053142),(1102,126458468614234),(1103,2810167),(1104,1292563883072208918),(1105,3449175),(1108,3383639),(1113,117659958714422),(1115,3416445),(1116,12214599737),(1121,123617277192009961460531234),(1122,12987052816778924843040),(1133,37783211921949165929889821),(1136,126457662914590),(1137,128656686170142),(1139,109412145684622),(1141,13824950319),(1148,4612122915974116933661),(1149,15704260655),(1151,14631010397),(1152,127007553347726),(1157,1053962723422486682),(1158,37783211921949166198521888),(1162,102816753819802),(1170,86869271273502),(1171,1400686012351053880),(1173,128649974456375),(1174,13651153631026661179442),(1175,4464580488031405129753),(1178,4362543159),(1180,15704342561),(1184,96768432914478),(1185,113810192195734),(1186,1058466322848465038),(1187,96718529974000387191210001),(1194,11585073225236054728730),(1195,13893181582),(1196,16443408573),(1197,927808051544481870),(1199,1040455769877454919),(1200,1396207697464320022),(1202,113810661957786),(1224,1040449725315334227),(1228,3579078226246335963158),(1247,12765709902292852490266),(1253,936862535235395729),(1261,26599578134303431016497166),(1263,127008761110697),(1266,10551929453568162258970),(1269,52780249374743),(1274,15975443353523779272733),(1294,15571149026),(1295,15503999081),(1296,1053962166686457949),(1297,126457663111222),(1299,10738720922),(1306,31738066224962816346259490),(1307,1666447868389384290),(1311,113811735707807),(1322,113652309244507546731610184),(1331,15705358460),(1333,129207784399021),(1334,129207784661197),(1337,127008090284191),(1341,129207784562893),(1342,11806479192865622130720),(1343,11806479192865622065184),(1345,127007553347743),(1348,2398324453952106733582),(1351,932332544577454225),(1355,113810863341614),(1358,11437499272096421175334),(1362,14020088512500852293692),(1363,36574286124867380446691360),(1364,106393072887286448926679072),(1366,10551929453568162258958),(1370,15503999119),(1371,127005942538399),(1372,15703998511),(1377,85770296361021),(1378,10604380193),(1389,102816753819818),(1399,309521584070576447408052830240),(1415,981871586695684126),(1416,1294369),(1419,927820696397815889),(1420,15436726319),(1428,86865781137438),(1444,103367622207080622914215958),(1447,1040418382992457758),(1449,11437499272096421175318),(1451,15705358383),(1461,15705161824),(1464,129207784317098),(1470,15705161775),(1473,932341891298746414),(1480,36574286124867380379582496),(1495,12987489725869653237792),(1497,15704121368),(1506,240186664156269352916145717279),(1511,259998238514953939953316651042),(1513,113256207949902),(1516,8322293849),(1517,85769960824925),(1518,927827291655610446),(1521,12987489665942444179488),(1523,113260301246494),(1528,126454440779806),(1530,15435423768),(1533,100616052662417),(1536,15436726368),(1537,15436726396),(1539,12987070831177367224352),(1540,128658297012282),(1541,128658296766492),(1542,128658297274458),(1548,15705358542),(1551,117660227149882),(1559,15705358400),(1561,128658296782878),(1566,126456319918127),(1567,126457663143994),(1571,309521584070576447957808676896),(1572,15435563055),(1574,6862837367098044964922),(1575,8486150848332190588975),(1577,1053968767111405629),(1581,15436726392),(1582,15436021807),(1587,118211392823450),(1588,1491001),(1589,14497276047),(1590,68173412163607),(1595,1179681),(1597,1441251940679155744),(1598,128656686399546),(1601,571996609764109550677863374870),(1602,927808048926826553),(1619,127008761061542),(1620,12765664862997775466522),(1621,11879653422),(1622,93469629595694),(1623,100061397123095),(1625,1058448727910498350),(1627,12765664863547799822362),(1629,2398324453952576544793),(1630,113257818472505),(1631,927789357228875799),(1632,113261912113209),(1639,284755528844462396549617623062),(1643,102266795671609),(1649,309519768837001462063827255318),(1659,119857371389982),(1664,12618009843414642122777),(1666,981884780364947479),(1673,100066161795102),(1674,96718677800160054364004384),(1676,981897974974750798),(1678,8043428983966091583535),(1679,100615985537169),(1682,1053962173465026702),(1688,127558852591662),(1689,1589803657770450986)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539022 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x34c3a881091899 0x10fc1c2875503d2 0x21460f8b911042 0x335c3b18757025e) (w 0x152435d410984aa 0x1d9428c8109048e 0x1d5c3b1874d19ae 0x16bc02e410984aa)) (q (w 0x146420685330caa 0x95400a877d010a 0x1dbc3bd825518d2 0x17607e8109000a) (w 0x1642097c0d30395 0x185410282070b5e 0x1f943888baf026a 0x13209acbd90d1e))) (q (q (w 0x1474410404d813e 0x2f640268b17026a 0x2eba026c275090e 0x345403285c710fa) (w 0x9d410e812f009a 0x941e1892c809b 0x10742d9863d06a6 0x130c2df806d121a)) (q (w 0x345428c82b307a6 0x1a9438387c70fa6 0x9d410e8567009a 0x33c0a58078809b) (w 0x9d410e840d0986 0x34540ee84c280f3 0x13404280790fa6 0x44a026c275043a)))) (q (q (q (w 0x2d4c012813d00f6 0x16fc2d385b3153a 0x134123886b063a 0x1424384b904ea) (w 0x17407e8109043a 0x18c05486ae809b 0xd7c01c838b09de 0x101403d80dd0d1a)) (q (w 0x9432f815b03fa 0x158c43e8a9d0392 0x17142e385a70b66 0x29f467187a10b7e) (w 0x1c3c10e825500ca 0x24d43fd82b30fc2 0x42402e804d0fa2 0x10140c5404d81fa))) (q (q (w 0x136002804d18ee 0x7e40ea815b12bd 0x18f4409886307da 0x16fc2e185a71152) (w 0x11ac0ef884680bb 0xb4c15683570b96 0x12e41d1805d10d6 0x17613a821d090e)) (q (w 0x18e069833d086d 0x16bc2ad81d910d1 0x5ea03cc2b30b92 0x18f40ae407b88d2) (w 0xadc30a86090b5e 0x14641858c07056a 0x12e419a877d0eda 0x8743b886ff090e))))) (q (q (q (q (w 0xcf406981308153 0x6bc3b686bd019f 0x2a4042877d0bf6 0x1dbc27388eb018a) (w 0x1dec3a6804d0972 0x2a600280310dbe 0x10fc1c281e90ea9 0x1d9428c8aa71042)) (q (w 0x335c3ab8751007a 0x3e437140d38ec6 0x37600280310dd2 0x16cc14981e310c5) (w 0x1e8c2df82b30b4e 0x2ee27382550176 0x18f4284809f1321 0x272a07cc9470b7e))) (q (q (w 0x3e434780fd872a 0x41420384690986 0x87412a85270606 0x33c3e240f984ea) (w 0x1f941a180d900ba 0x17604287d30e22 0x1e41f586451259 0x21402e84c319c6)) (q (w 0x1413a80bb01f2 0x13427380dd043a 0x301c0ed8d3280bb 0xcd420387c3109a) (w 0xacc27387a10a4e 0x33e02b817c8177 0x19142d980250171 0x338c03c85bf0132)))) (q (q (q (w 0x266159821d14fa 0x15541ab84d50059 0x186c30e85cb06ea 0x2e621d8464805b) (w 0x172443e865b14fe 0x11c32286430c7a 0x9c4136802d08d6 0x3cc204840b0132)) (q (w 0x21406787c3074a 0x1f443d087fb0176 0x37402e870f0fc2 0x12e412a80d3043a) (w 0x139c0548005090e 0x7c3b7402d809a 0x141403d87b6808f 0x146403c86450a0e))) (q (q (w 0x9d400f87950fa6 0x11c273821d03ae 0x136016804d08ae 0xb4026801f0fa1) (w 0xfc2598a1c805b 0x287c29a403f88de 0x2a0a026c40d08de 0x31a4026405d85fe)) (q (w 0x1034603860d1026 0x2143b7877d0eda 0x13203cc03f001e 0x1d5c061860d1026) (w 0x13601f800f010a 0x3c0428a1f03a9 0x1ee016800508de 0x16bc16981df04ad)))))) (q (q (q (q (q (w 0x85403d86550b92 0xb4021846f07b2 0x346203dc275000a 0x18ec28b8b9100ba) (w 0x3c042846f00f6 0x95402184e7007e 0x140168031105e 0x78c12b407b84ea)) (q (w 0x8542d385b30526 0xacc68a83d90b7e 0x1ec3ca87d300ba 0x139c03c8275009a) (w 0xc4417804308de 0x13612a8005005a 0xb6c03cc3851505 0x196c05c82d080f7))) (q (q (w 0x32204cc5bf0c12 0x16cc14982950336 0x2642058c068153 0x9c413680a90c12) (w 0xefc1ec821500f6 0xacc27387a100ba 0x1c3c3f087d10ff6 0x1f0c1d287630ef6)) (q (w 0x214237803f009a 0xc44178043001e 0xfe12a8005005a 0x1360ad84ab0f15) (w 0x2a0a02ec89f04b5 0x7c273879501be 0xfc018882f0086 0x1fa002c005005a)))) (q (q (q (w 0x7e34d8caf087e 0x162a016c04f18ed 0xb4086808b12c2 0x162a018c111000a) (w 0xf744a0403f80ae 0x142c581b302b6 0x1fe1578a3480f7 0x9d410e85a7014d)) (q (w 0x17468040a780ae 0x1763ab86990126 0xf04619827500c9 0x30246178a670002) (w 0x1ffa032c0051832 0x24e42238c2f09ba 0xc2032c00500ca 0x12b40174031926a))) (q (q (w 0x754206844b091a 0x109432e80850532 0x204c223806508e2 0x170445b81170b86) (w 0x30cc02d81111a2a 0x95460c8b570002 0x30bc60482b30782 0x212054c00514ce)) (q (w 0x2a451088c5029a 0x171c43e84470fd2 0x30cc02d81111a2a 0x299c60c8b570002) (w 0x141e08c09185e 0x2e617780b48153 0xe142258315005e 0x65c14c81d5081a))))) (q (q (q (q (w 0x11c4212865d010a 0x170c409844700ca 0x22dc08b85c710fa 0x16c0888d150b82) (w 0x30645ab80011866 0x302415983c104aa 0x13740028a67185e 0x32c60340658152)) (q (w 0x2a426e8065181a 0x111c68a85c710fa 0xf04619805b0222 0x2d5c6178a670002) (w 0x1960028c191812 0x212054c8c304c9 0x2fc00a876d003e 0x1df436f876f09c2))) (q (q (w 0x1412a87770cd2 0x166200fc00100ca 0x1a6424883850172 0x14645538821010a) (w 0x1b74270803d03ca 0x1d943b18cd70eae 0x19412a875f18fa 0x7c00284750002)) (q (w 0x1ac40498568807b 0x21430482f9118a 0x79402b8275014e 0x1f4c1f187fb0dee) (w 0x79403240a788ea 0xf0a05cc00508ea 0x24b403683530822 0x67c28c8aa50986)))) (q (q (q (w 0xa4c0128013027a 0x18f445b8a9d12aa 0x16fc2e085a70b66 0x874000800514fa) (w 0x2e404289350566 0x40328005014e 0x130a009c03d003e 0x1fd43f9892b018a)) (q (w 0x4c2708b7d11f6 0x194002801f007a 0xf8c02d80868027 0x7e002807d0222) (w 0x1f4562803b11c5 0x16a4059872c804b 0x94018802d0216 0x115c023801f0566))) (q (q (w 0x14009811100fa 0x2942c540138002 0x301c30a85af0d36 0x15c00a876d010a) (w 0x1b7c3b780c5017e 0x14334877d0ef6 0x31f200ac00100ca 0x28d200fc005029a)) (q (w 0x169c18785bf06a2 0x11b402e892f1136 0x162c03d815b036a 0x1a6400f80850126) (w 0x1d8c66b86dd00ae 0x95437e8c7d0eca 0x40328487000a 0xc5c03f401f802a))))))) (q (q (q (q (q (q (w 0x2bc17c886b04f6 0x169c2b8887d0b7e 0x11b4497889b0b5a 0xfa018c09304ea) (w 0x214358803102b6 0x1fec37b80c5029a 0x1438887d307c6 0x540008065090e)) (q (w 0xae41c04031803e 0xd3418a802f05de 0x119c2318085070a 0x21f4373853500e6) (w 0x171c1bb85a71026 0x29f406285bf0b86 0x1bd437586e911c6 0x19400282551a26))) (q (q (w 0xc415980130002 0x2f4a017c015003e 0xf6308841b1766 0x1cbc28b84390305) (w 0xf41bb889708c6 0x16fc2e385b310fa 0x2dac30882751a2a 0x119a01ec2b3029a)) (q (w 0x171c01fc87d00f2 0xf463486d914fa 0x4c00a801f0062 0xbc12a800500ca) (w 0x1a941048534808f 0x169c45488130db2 0x1f4453e85bf0b86 0xf404280471172)))) (q (q (q (w 0x5400f8031005e 0x95400280650026 0xe5c1b58620808f 0xbe41cd831507da) (w 0x16cc43e844f0c5e 0x112c397847d0a2e 0x172421c84910892 0xddc44b85bf0b8e)) (q (w 0x214413a8d150532 0x2140238b6b0c22 0xc4159802f007a 0x121c0028015003e) (w 0xfa00ac0650026 0x15443f985c7018a 0x13845be88fb03e2 0x40028255002a))) (q (q (w 0x162a009c0650026 0x1f4012802d0246 0x403280050026 0x1417986da800b) (w 0x6ec54b40138002 0x6200ac12101ce 0x30434b401f800a 0x1b6a012c43f01e6)) (q (w 0x1400c80050002 0x3a402986e6805f 0x7f40cc86f70486 0x39c15c8cad081a) (w 0xd9c02c8121010a 0x1b7c37a84b9005e 0x1ba400086d70dba 0x52009c0130002))))) (q (q (q (q (w 0x4640178013013a 0x57c1424013805e 0x2fc4009c0050026 0xc600f80158002) (w 0x4a01ec09d023d 0x15dc354403f987a 0x3341c283950d0e 0x13943e587ed007a)) (q (w 0x11e00a80310026 0x1fbc68f8c4f1099 0x11c0f4808d0f7a 0x13943f687cb081a) (w 0x3340428013007e 0x2d5c00a8031007a 0x28fc00a40318026 0x140188111050a))) (q (q (w 0x311c0308b0e802b 0x1ba406286f70566 0x1b7437a8015105e 0x400286db0dbe) (w 0xf627086f08063 0x2c4400080130062 0xc600280190027 0x5439484f51505)) (q (w 0x61a009c0310026 0x3ba00ac057013e 0x154076403180aa 0x4c470403f813a) (w 0x3ec37440478002 0x2ca436e86f5022a 0x1400086db0dbe 0x4371804709ce)))) (q (q (q (w 0x29f437b40478026 0x7da029c6df0dba 0x171c43e86e90b0e 0x1b8c36f8b2900a6) (w 0x4023866d0026 0x1451140019622 0x146407540478026 0x316c60182310566)) (q (w 0x5440098651187e 0x4c58c4047808e 0x18b40004047808e 0x7e0238001003e) (w 0x11e3b68b490d35 0x40888bfb18ed 0x16002801f050a 0x140178b19007d))) (q (q (w 0x1df200fc0130002 0xfe3bd876f0a8e 0xc6000809d0061 0x277c55b82450511) (w 0xbc00f800508de 0xc40098b7d0002 0xa2c000c02f003e 0xcf415c8096800b)) (q (w 0x2009c0010236 0x8a4000401f8f3e 0xc61628000805f 0x2029c1a90001) (w 0x354000405b8236 0x18606b800080bb 0x2032c2a10001 0xa8c000407381a2)))))) (q (q (q (q (q (w 0x1f6152800080f7 0x203fc2a90001 0xa740004087834a 0x24e14f8000811b) (w 0x2052c21b0001 0x5bc00040a78292 0x2e66598000815f 0x205dc5d70001)) (q (w 0x2b6c00040bf922a 0x30e18f80008183 0x2062c3b70001 0x5e400040c982ee) (w 0x2060028080819b 0x2019c0330001 0x62400040cf8302 0x34e3b5800081a3))) (q (q (w 0x206ac42f0001 0xfcc00040d78902 0x3761a4800081b3 0x206fc3e50001) (w 0x68c00040e7833a 0x3ae535800081d3 0x2076c7c10001 0x89400040ef8256)) (q (w 0x3ee0de800081f3 0x2001c0030001 0xe7c0004105838e 0x44e0e980008213) (w 0x208ac1eb0001 0x41c000411783de 0x2860508000820f 0x2035c06b0001)))) (q (q (q (w 0x5a4000410f821e 0x46e10980008233 0x2002c005000d 0xcfc00040078372) (w 0x2ec0a081568003 0x4ae1968096823f 0x1d243a585470d71 0x16602c8002825f)) (q (w 0x11941e0882914cd 0xe0421983850872 0x69a098c305075e 0x11340a141359956) (w 0x9c1e08a67185e 0x21409a81570062 0xbac19b801b0262 0x16c08a82b912ae))) (q (q (w 0x111c60c807d0556 0x9d446d413980b6 0x302c6178519089a 0x111c40283c114ce) (w 0x16c09c813d80ba 0x255c324801a8273 0xecc60c82b905fe 0x11c409c81418672)) (q (w 0x564629413980b6 0x6c1d781310866 0x14e2098c2eb066e 0x299c13a840d0a32) (w 0x21461988050782 0x16c4ab8c2f0262 0x306409c80650572 0x3062098c05b088e))))) (q (q (q (q (w 0x23409880cf026a 0x4c602d813900ca 0x11cc06c84f102c9 0x279436f40d98262) (w 0x17242c182d10e66 0x22e4003876e8273 0x1854554873d0dd2 0x101406480850272)) (q (w 0x2cc02e80e703fa 0x1e03d807f0556 0x6c40ab81250259 0x36400380c9805e) (w 0x1e09881150026 0x1c098813d003d 0x32423881408027 0x45409880070026))) (q (q (w 0x48412f40079622 0x1ec16480c1020a 0x3540b285d50186 0x1a009c05b02c6) (w 0x4c60c407b80b2 0x70a003c00700f6 0x47a009c2b91a4a 0x61a03dc1090572)) (q (w 0x100a02fc11d00be 0x43a060cc6b01de 0x3fc08180b30072 0x14c422580b08187) (w 0xaec45b88130a7a 0x1b42e085c3057a 0x1db428c827501ba 0x1cec38287bd0f8a)))) (q (q (q (w 0x10041bd810e80db 0x109c215839b0166 0x31b406140b1865a 0x9d406e85bf0af2) (w 0x22c05840c98efa 0x2142c188890186 0x101c20686650cb6 0x146421f81670a7a)) (q (w 0x2c4064874a8163 0x132c26784d100da 0x1b602d811308e6 0x16fc2bc8d050185) (w 0x1cec3b6827501ba 0x17e082805e8163 0x1ec05981130192 0xd043be40c980b6))) (q (q (w 0x4642bc8609180e 0x2cc0648085081a 0x44c03680b100f6 0x17a036c00700b6) (w 0x17e02d807b0166 0x4044df80390255 0x185430485831112 0x10fc02f8085118a)) (q (w 0x2cc058806d0e96 0x16c089800700f6 0xe6c203860e80bf 0x21f42148c07118a) (w 0x4a42df85c71112 0x1ec0598d130dbe 0x1b6c3738b0f0dee 0x1c02d811300be)))))))) (q (q (q (q (q (q (q (w 0x15e44f580c280bf 0x22e43b780dd0b7e 0x17e02f86e90e7a 0x16c02f81fb1589) (w 0x1b623980ae80bf 0x301c04584070181 0x171c2bc887d0186 0x194413a80dd0b7e)) (q (w 0x2f203dc89d18b6 0x15e42ac86090002 0x300c03d80850232 0x1c02f88e11446) (w 0x5c2000c05f1802 0x16c0008ac50096 0x1aac26e80ca8003 0x9d4553804b8836))) (q (q (w 0x299c28c843f185e 0xf0202fc3c1181a 0x7f4009404b8096 0x301c30a85c905a6) (w 0x30bc0258275181a 0x400383c114ce 0x42238001100a 0x460c803b158a)) (q (w 0x2bc009c0590003 0x36a01dc00708e6 0x16c01d80d300d6 0x3062000c001000e) (w 0x7a000c0010026 0x1832003c06100b6 0xf0420688c505c2 0x64219843900d2)))) (q (q (q (w 0x2142fa808b0012 0x408b800700c2 0x111c00080071832 0xee2009c001000e) (w 0x1c00981110326 0x1e000811700c2 0x16c0368b711705 0x17c00c401388e6)) (q (w 0x111c00080070026 0x306400080070026 0xee00080070026 0x12e02b88e702c1) (w 0x4c01d81111832 0x43a003c001000e 0x4d40ab401380aa 0x2ec0048339005e))) (q (q (w 0x4c23880570bea 0x3064000800700c2 0xee00080610026 0xcb447f842b0ba5) (w 0x222402b805b012e 0x214206885b0c12 0x1cc059803b022e 0x44c009816503fa)) (q (w 0xe1402d81051286 0x402b80ef016a 0x1724301842a80bf 0x23fc561876f05aa) (w 0x17c3db85810fa6 0xec02b8097065a 0x7f403980b30032 0x16c000801302ca))))) (q (q (q (q (w 0x14dc20688f880bf 0x3004601865118b6 0x1cc0b281fd00be 0x45c042805b0026) (w 0x19426240138002 0x45c00885f508e2 0xec00981b702c2 0x4c60c8001000e)) (q (w 0x444016810a800f 0x12a009c001000e 0x41460c402d820a 0x49c027810d005a) (w 0x44401d801300e6 0x432009c001000e 0x4c6008057005a 0x401d80070222))) (q (q (w 0x48405c8c18800f 0x1c000805900aa 0x2344ac85108003 0x4044f2824e800f) (w 0xb6023877a8027 0x151a01dc12f0e79 0x1df435e876f0c12 0x11e55682dd0af2)) (q (w 0x22cc39e844d188d 0x12e3a4874b0d72 0x6fa027c31b0ba5 0x15602d800108ea) (w 0x7cc0004059803e 0x19a463480a280bf 0xbbc2a280b70102 0xe405384f71a62)))) (q (q (q (w 0x207c013805b008e 0x21c0ab80a10466 0x16c03e82ab11c6 0x340a24047810a) (w 0x11c308406780ce 0xe6c1d9800700ce 0x17c000890b0afe 0x1e02c807d00b6)) (q (w 0x13d401a83650035 0x6440fa84b309d6 0x94428983b10246 0xd604380010062) (w 0xd4023c06702ad 0x1f4043800101c6 0xd602d834500b2 0x207c308829916d5))) (q (q (w 0x11a034c8ff0cd2 0xd404280690062 0x403e82ab000e 0x1e02f808700b6) (w 0x40468067019d 0xd45888006806b 0x48c096400780b2 0x400381090362)) (q (w 0x64427b80a6800f 0xf3201ac1bf0fe2 0xf8c5b5885104ea 0x16640f86110cd2) (w 0x1740138035010a 0x15402f805b000e 0x4040b640358002 0x94c135844f0b06)))))) (q (q (q (q (q (w 0xf8401c85610a16 0x13dc0c780a7080e 0x6440ab84ab0966 0x21c05981bf00ce) (w 0x16c00380650126 0x176000805500be 0xf8c5b5885100dd 0x1b8a009c0130e5e)) (q (w 0x7d40098b4f09be 0x16c00380b30246 0xd4000805500be 0x2b12003c05d010a) (w 0x4003812303ea 0x4e27b8d30800f 0x32da006ccad001a 0x59201ac04f11fe))) (q (q (w 0x1c0008123001a 0x1dc00880f8800f 0x16c04384750946 0x360008007027e) (w 0x17540d080cd194d 0x4fc006812d01d2 0x5ca006c001000e 0x3405280ed0026)) (q (w 0x1e0008007027e 0x41a004c0090be9 0x1c08b8001022a 0x40438046801b) (w 0x4e000800703da 0x944289800900b1 0x33c0188027005e 0x4c08b8085029e)))) (q (q (q (w 0x1c000800d0086 0x9c0f980588013 0x34021800900e6 0x1c08b8001010a) (w 0x1aa2000c00701f6 0x228408140079512 0xc640544009811e 0x192c43585310a66)) (q (w 0x1aa2006c2750b7e 0x79c00340139976 0x1dd437780010026 0x1aa41398008800f) (w 0x1c00081df03c2 0x154a003c7750dde 0x13940034009812a 0x2c4400080ab0002))) (q (q (w 0x3628c800c800f 0x78412d889918f5 0x2009c93503ce 0x23ac0004027906e) (w 0x15e4100800c8087 0x1c043cb810308aa 0x1e8c2a587a110ae 0x121c000804309ce)) (q (w 0x360008be7000e 0x186c1ff846b146d 0x14cc20f808b080e 0x18f4409800904b6) (w 0xb4c2df85c30b4e 0x12e424387691982 0x2602287a10e02 0x11b42098279124d))))) (q (q (q (q (w 0x78400480850d3e 0x1142f287a103ce 0x2f9c000800d000e 0x260008b7d0002) (w 0x36000801300e9 0x9cc04789990009 0x1df43e287d30ff6 0x101c38887e50d62)) (q (w 0x1a9457786ae800b 0x24d40ca808f1a0a 0x149c203800500ea 0x1c0048001066a) (w 0xd0c17087fa800b 0xfc35e40138efa 0x102c2048098807f 0x1f840148bdb057e))) (q (q (w 0x9d445c84db0e1e 0x35c009803f032a 0x26c000833d038a 0x2ab42bc86090afa) (w 0x24d40ca4013810a 0x15f44518013005a 0x14042809b155a 0x1600380090002)) (q (w 0x2400381750019 0x31c3bd40138072 0xa637f876d0ede 0x4c042809b0019) (w 0x6142974005800a 0x4e1838944801b 0x13843bb892b0329 0x1ddc4958bc4805b)))) (q (q (q (w 0x13840f381e111f6 0x2c042809b005a 0x24002800108ea 0xb7c52a4005800e) (w 0x61430f83ab0c4e 0x14f429782390586 0x22dc4098c47154e 0x1acc305860d089a)) (q (w 0x1bd406b840d01ca 0x71437286e9124a 0x24243833d066a 0x1c37b86eb0dae) (w 0x2a9a005c4b9000a 0x101c49286f51a26 0x1c29386e919ee 0x2600580050012))) (q (q (w 0x1b94492820b0de9 0x1400586e70012 0x160008005007a 0x341434009804e) (w 0xb0c16088131722 0x244306844d057e 0x8c07286b90096 0x1d2401588b301ae)) (q (w 0x1cfc37d833d038a 0x1c429380850e96 0x9439d400b8e7a 0x1bec243873d0016) (w 0x149c04283670e96 0x240e084b900e2 0x400380050db6 0x5ac0298156800b))))))) (q (q (q (q (q (q (w 0x98c134807f017e 0x24b41cd82ec800f 0x2003c007042a 0x127c075400989ce) (w 0x9ac20180c504ce 0xaec1b7890d080e 0x1054010400b8a3e 0xb2c299823f0832)) (q (w 0x15f41ae88b71026 0x784081400d8af6 0x860ff8201001a 0x204c011cbd30a65) (w 0x1e843b482d30b86 0x1e844ad8769190a 0x121c0008021004b 0x256c3b487010f2e))) (q (q (w 0x12e400487a30f42 0x8e01187a08043 0x314552803317b9 0x196c011826b0596) (w 0x256c003863d0c96 0x80c33d87a30f42 0xe72003c7690002 0x34643c9800b0666)) (q (w 0x2cc65f8085000e 0x22c3d187010f2e 0x402003c7690002 0x804006800703c2) (w 0x1e5c243800103fe 0x1e844ad87690e02 0x8401284b90f46 0x45be80050012)))) (q (q (q (w 0x458c80090f2a 0x1c5f38000800f 0x1c8c1908154800f 0x1419a81548013) (w 0x29ec004400b800e 0x1c002800b08e6 0x2423a83788013 0x260008007000a)) (q (w 0xa005c0290ef9 0x2c4400280070012 0x1e184832a800b 0x7c11781530265) (w 0x27c1dd400981a2 0x76039801c801b 0x1e04f8061000d 0x8604586d90469))) (q (q (w 0x8e33d82031059 0x152c53980f7080e 0x92013c5e50f42 0x2184024867b0406) (w 0x1c0028001004e 0x4dc33d4025800a 0x20b436082030106 0x13fc3d185e5079a)) (q (w 0x8a013c7a10a96 0x27465e85e501e2 0x943c8840d004e 0x2c6400287a111d6) (w 0x8e00084e70f2a 0x1e4c360844101e5 0x1034011806100e6 0x1e543d080250f22))))) (q (q (q (q (w 0x144758b190e02 0x427384e109ca 0x1834010873a8047 0x2140458be31036) (w 0x1f441d181cc8043 0x22421c80210f6e 0x12ac25a81570062 0x12940658c690016)) (q (w 0xc042808b12ca 0x4ec172838518ce 0xba401b80570216 0x862fa801101fa) (w 0x1ef43e58ccf0d51 0x18c08d84c70042 0xe1409d8009003e 0xb9404280fd0706))) (q (q (w 0x42c04580f50022 0x15c2fa8c670006 0x139c27084e5000a 0x3472004c0230002) (w 0x1f42008c0351952 0xec1ad8465128e 0x180c44485c90c12 0x21447f800b0022)) (q (w 0xe541c18003065a 0x24041838007070a 0x15c03980610166 0x427084e70012) (w 0x32003c0050046 0x27d2005c00500c2 0x102c30188890132 0x3cc65b87ef05ea)))) (q (q (q (w 0x2c00187ad0e86 0x29ec220801b077e 0x1c243ba87cb0d9a 0x1c23987bd0faa) (w 0x16c403980610166 0x139427084e70012 0xe00280230002 0x15c001858d16ad)) (q (w 0x4011800900c2 0x4445134003800a 0x1400e80050006 0x14408540038006) (w 0x2002c01d0222 0x12d434a400796fa 0x3ac00b800982ae 0x5fc34f400b88de))) (q (q (w 0x160c2b987970e02 0x17e402080450b92 0x2c1cd83ef13b6 0x2c4463486d90086) (w 0x173c042882f0002 0x458c8003001e 0x2c27380de8017 0x45be80030002)) (q (w 0x96c02685348017 0x17e445485af0c96 0x11bc64182ef1a02 0x3c58c400d881e) (w 0x45be80030002 0x6c2598694801f 0x11bc030858f14da 0xbc00440118006)))))) (q (q (q (q (w 0x11bc0758011098a 0x2c0078b190006 0x2003c0070002 0x79c44d40099572) (w 0x22005c19503c2 0x26003800305ce 0x13843bb800d0edd 0x31a40008009010a)) (q (w 0x37c399808f0ef6 0x1a6c001800706ce 0x260008c490dbe 0xc2378ab50025) (w 0xbc0c68156801b 0xc1c26285e1039e 0x23c0ca400f81d6 0xc0c355874501c2))) (q (q (w 0xc1b380df05ce 0x1d12008c00109c2 0x4e27086ab0016 0x4c237800d001d) (w 0x31a400080110b9e 0x24003836701be 0xc00081f10006 0x1aa4047800a801b)) (q (w 0x31a400084e50e86 0xd9c06f800d0012 0x2004c003000e 0x2c44004800303e2) (w 0xc1c27a85e08013 0x15da005c0031506 0x1cc547868900f2 0x32c47d83cd0d9e)))) (q (q (q (w 0x1ddc35587f30fea 0x121c634800b09c2 0x1c1b380df0002 0x3124005c0090006) (w 0x15c24e400d8002 0x3174000400f80c2 0x1c00a80088023 0x17245e78c7a8027)) (q (w 0x2e4430a830f0a46 0x10fc2878c07015a 0x438487ef0f7a 0x13943e584130006) (w 0x4c00780850002 0x31a400680110012 0x1c1b380df0016 0x2c0008bf50006))) (q (w 0xd9c06f80090032 0x2c5ab8003000e 0x1c00480050002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h67 h73 h76 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539022 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1187,(R Z2220 u123 123),Z3739⟩,⟨(R u1 Z423 1),Z1412,(R u98 (R u82 Z2583 82) 98),(R Z3909 u112 112)⟩,⟨(R (R Z748 u31 31) u47 47),(R u67 Z1782 67),Z2922,Z3993⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3465,Z4081⟩⟩,⟨⟨(R u1 Z206 1),Z1259,(R (R (R Z2274 u76 76) u112 112) u124 124),Z3794⟩,⟨Z557,Z1490,(R (R Z2641 u119 119) u123 123),(R Z3929 u76 76)⟩,⟨Z786,(R u98 Z1827 98),Z2977,(R Z4025 u112 112)⟩,⟨Z1043,Z2070,Z3559,(R Z4112 u124 124)⟩⟩,⟨⟨Z314,(R u18 Z1306 18),Z2333,Z3837⟩,⟨Z631,Z1519,(R Z2725 u61 61),Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1901 u69 69) u97 97),(R (R Z3200 u61 61) u64 64),Z4043⟩,⟨(R u18 Z1088 18),(R u34 Z2119 34),Z3615,Z4130⟩⟩,⟨⟨Z377,(R (R Z1389 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3876⟩,⟨Z671,(R u34 Z1723 34),(R u63 (R u55 Z2821 55) 63),Z3967⟩,⟨(R Z940 u3 3),(R u98 Z1942 98),Z3385,Z4062⟩,⟨(R u55 Z1139 55),(R u98 Z2158 98),Z3670,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1205 u56 56),Z2224,Z3758⟩,⟨Z504,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u55 Z2595 55),Z3913⟩,⟨(R (R Z773 u95 95) u111 111),(R u67 Z1792 67),(R (R Z2938 u59 59) u61 61),Z4005⟩,⟨(R u82 Z997 82),Z2016,Z3491,Z4093⟩⟩,⟨⟨(R u1 Z213 1),Z1268,(R (R Z2299 u47 47) u61 61),Z3801⟩,⟨Z574,(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),(R Z3934 u76 76)⟩,⟨Z791,(R u98 Z1839 98),Z3001,Z4029⟩,⟨Z1058,Z2086,Z3574,Z4116⟩⟩,⟨⟨(R u67 Z331 67),(R u82 Z1322 82),Z2341,Z3854⟩,⟨Z637,(R (R Z1552 u96 96) u126 126),(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z3319,(R Z4048 u124 124)⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3619,(R Z4134 u112 112)⟩⟩,⟨⟨Z399,(R (R Z1393 u95 95) u123 123),Z2488,(R Z3895 u76 76)⟩,⟨Z695,(R u98 Z1739 98),(R (R u55 Z2829 55) u56 56),(R Z3972 u112 112)⟩,⟨(R u67 Z951 67),(R u55 Z1961 55),Z3417,(R Z4067 u96 96)⟩,⟨(R Z1150 u31 31),Z2170,Z3697,Z4153⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u120 Z1224 120),Z2231,Z3762⟩,⟨Z519,Z1464,Z2604,(R Z3918 u76 76)⟩,⟨Z777,(R u34 Z1803 34),(R (R Z2960 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u82 Z1009 82),(R u120 Z2040 120),Z3498,Z4103⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1286 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3820⟩,⟨Z591,Z1503,(R Z2670 u56 56),(R (R Z3939 u76 76) u126 126)⟩,⟨Z795,Z1861,(R (R Z3093 u59 59) u64 64),Z4034⟩,⟨(R (R Z1072 u69 69) u81 81),Z2093,Z3582,Z4121⟩⟩,⟨⟨Z335,(R u82 Z1332 82),Z2362,Z3861⟩,⟨Z647,(R (R Z1630 u31 31) u64 64),Z2753,Z3958⟩,⟨(R u82 Z909 82),(R u34 Z1918 34),Z3325,Z4053⟩,⟨(R u82 Z1115 82),(R u34 Z2135 34),Z3635,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨Z404,Z1399,(R (R Z2537 u81 81) u97 97),Z3900⟩,⟨Z705,Z1751,(R u128 (R u120 Z2900 120) 128),Z3976⟩,⟨Z961,(R u55 Z1974 55),Z3437,(R Z4071 u96 96)⟩,⟨(R Z1176 u95 95),(R (R Z2195 u47 47) u59 59),Z3716,Z4159⟩⟩⟩,⟨⟨⟨Z159,Z1242,Z2240,Z3769⟩,⟨Z528,(R Z1472 u61 61),Z2623,(R Z3924 u76 76)⟩,⟨Z782,(R u34 Z1813 34),Z2966,Z4020⟩,⟨Z1023,(R Z2059 u112 112),Z3525,Z4107⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2329,Z3825⟩,⟨Z621,Z1510,Z2700,Z3944⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),Z1881,Z3196,Z4039⟩,⟨(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3595,Z4125⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1364 u31 31) u59 59),(R (R Z2379 u112 112) u126 126),Z3868⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 (R u1 Z1666 1) 34),(R u120 Z2782 120),Z3963⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1932 98),Z3337,Z4057⟩,⟨Z1130,(R u98 Z2151 98),Z3642,Z4143⟩⟩,⟨⟨(R u1 Z415 1),Z1404,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z722,Z1777,(R u120 Z2904 120),Z3981⟩,⟨(R u18 Z971 18),Z1988,Z3460,(R Z4076 u96 96)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3724,(R Z4166 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1190,(R (R Z2221 u111 111) u123 123),Z3741⟩,⟨(R u1 Z424 1),Z1413,(R u98 (R u82 Z2586 82) 98),Z3910⟩,⟨(R (R Z749 u31 31) u47 47),Z1789,(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨(R u18 Z984 18),(R (R Z2010 u111 111) u119 119),Z3467,Z4083⟩⟩,⟨⟨(R u1 Z207 1),Z1260,(R (R (R Z2275 u76 76) u112 112) u124 124),Z3795⟩,⟨(R u67 Z558 67),(R (R Z1495 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),(R Z3930 u76 76)⟩,⟨Z787,(R u98 Z1828 98),Z2978,Z4026⟩,⟨Z1046,Z2076,Z3560,(R Z4113 u126 126)⟩⟩,⟨⟨Z315,(R u18 Z1308 18),Z2335,Z3840⟩,⟨Z632,Z1520,Z2732,Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1903 u69 69) u97 97),(R (R Z3201 u61 61) u64 64),Z4044⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3616,(R Z4131 u124 124)⟩⟩,⟨⟨Z378,(R (R Z1390 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3878⟩,⟨Z674,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2823 55) 63),Z3969⟩,⟨Z948,(R u98 Z1948 98),Z3395,(R Z4063 u124 124)⟩,⟨(R u55 Z1142 55),(R u98 Z2160 98),Z3672,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u120 Z1212 120),Z2228,Z3759⟩,⟨Z512,Z1447,Z2598,Z3915⟩,⟨(R (R Z774 u95 95) u111 111),Z1799,Z2946,Z4007⟩,⟨(R u82 Z998 82),Z2020,Z3493,Z4097⟩⟩,⟨⟨Z251,Z1274,(R (R Z2300 u47 47) u61 61),Z3813⟩,⟨Z587,Z1500,Z2647,(R Z3935 u76 76)⟩,⟨Z792,Z1850,(R (R Z3017 u124 124) u126 126),Z4031⟩,⟨Z1064,Z2088,Z3575,Z4117⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1323 82),Z2343,Z3858⟩,⟨Z638,Z1617,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z3321,(R Z4049 u126 126)⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3620,(R Z4135 u112 112)⟩⟩,⟨⟨Z400,Z1394,Z2511,Z3896⟩,⟨Z698,(R u98 Z1742 98),(R u128 (R u120 Z2896 120) 128),Z3973⟩,⟨Z952,(R u55 Z1964 55),Z3420,(R Z4068 u96 96)⟩,⟨Z1156,Z2174,Z3703,Z4155⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u120 Z1227 120),Z2233,Z3763⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),(R u55 Z2606 55),(R Z3919 u76 76)⟩,⟨Z778,(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨(R u82 Z1010 82),(R u120 Z2043 120),Z3505,Z4104⟩⟩,⟨⟨Z287,Z1288,(R (R Z2325 u111 111) u125 125),Z3821⟩,⟨Z618,Z1504,(R u120 Z2679 120),Z3940⟩,⟨Z796,Z1867,(R (R Z3094 u59 59) u64 64),(R Z4035 u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2096,Z3589,(R Z4122 u124 124)⟩⟩,⟨⟨Z336,Z1337,Z2364,Z3863⟩,⟨Z648,(R (R Z1631 u31 31) u64 64),Z2762,(R Z3959 u124 124)⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3327,Z4054⟩,⟨(R u82 Z1119 82),(R u34 Z2137 34),Z3637,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z1400,(R (R Z2538 u81 81) u97 97),Z3901⟩,⟨Z713,Z1754,(R u120 Z2901 120),Z3978⟩,⟨(R u67 Z962 67),(R u55 Z1977 55),Z3439,(R Z4072 u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3718,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1247,Z2242,Z3773⟩,⟨Z531,(R (R Z1473 u31 31) u61 61),Z2624,(R (R Z3925 u76 76) u96 96)⟩,⟨Z783,(R u34 Z1814 34),Z2968,Z4022⟩,⟨Z1025,Z2064,Z3536,Z4108⟩⟩,⟨⟨Z302,(R u18 Z1302 18),Z2330,Z3830⟩,⟨Z622,Z1513,(R u55 Z2701 55),Z3945⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),Z1886,Z3197,Z4040⟩,⟨(R u18 Z1082 18),(R (R Z2115 u73 73) u97 97),Z3596,Z4126⟩⟩,⟨⟨Z346,(R (R Z1366 u31 31) u59 59),(R (R Z2381 u112 112) u126 126),Z3873⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 (R u1 Z1668 1) 34),(R u120 Z2783 120),Z3964⟩,⟨Z917,(R u98 Z1936 98),Z3339,Z4058⟩,⟨(R u55 Z1133 55),(R u98 Z2152 98),Z3644,Z4144⟩⟩,⟨⟨(R u1 Z417 1),Z1406,(R u34 (R u18 Z2560 18) 34),Z3906⟩,⟨Z724,Z1778,(R u128 (R u120 Z2905 120) 128),Z3983⟩,⟨(R u18 Z974 18),Z1997,Z3462,(R (R Z4077 u96 96) u124 124)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3733,(R (R Z4167 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1196,(R (R Z2222 u111 111) u123 123),Z3745⟩,⟨(R u1 Z426 1),Z1414,(R u98 (R u82 Z2587 82) 98),Z3911⟩,⟨(R (R Z750 u31 31) u47 47),(R u67 Z1790 67),(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨(R u18 Z985 18),Z2011,Z3488,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1262,Z2276,Z3799⟩,⟨(R (R Z561 u73 73) u76 76),(R (R Z1496 u95 95) u125 125),(R Z2643 u119 119),(R (R Z3931 u76 76) u112 112)⟩,⟨Z789,(R u98 Z1836 98),Z2989,Z4027⟩,⟨Z1051,Z2077,Z3561,Z4114⟩⟩,⟨⟨Z320,(R u82 Z1316 82),Z2337,Z3841⟩,⟨Z633,Z1532,Z2736,Z3951⟩,⟨(R u18 Z886 18),(R (R Z1904 u69 69) u97 97),Z3317,Z4045⟩,⟨(R u18 Z1093 18),(R u34 Z2125 34),Z3617,(R Z4132 u126 126)⟩⟩,⟨⟨Z379,(R Z1391 u123 123),(R (R Z2459 u47 47) u64 64),Z3879⟩,⟨Z690,(R u98 Z1735 98),(R u63 (R u55 Z2824 55) 63),Z3970⟩,⟨(R u67 Z949 67),Z1955,Z3399,(R Z4064 u126 126)⟩,⟨(R u55 Z1145 55),(R u98 Z2163 98),Z3675,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u120 Z1215 120),Z2229,Z3760⟩,⟨Z513,Z1453,(R u55 Z2600 55),(R Z3916 u124 124)⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1800 34),Z2958,Z4011⟩,⟨(R u82 Z1000 82),Z2026,Z3495,(R Z4099 u124 124)⟩⟩,⟨⟨Z261,(R (R Z1282 u73 73) u81 81),(R (R Z2302 u47 47) u61 61),Z3816⟩,⟨Z588,Z1501,Z2655,(R Z3937 u76 76)⟩,⟨Z793,Z1852,Z3087,(R Z4032 u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2089,Z3578,Z4118⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1325 82),Z2345,Z3859⟩,⟨Z639,(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3323,(R Z4050 u96 96)⟩,⟨(R u82 Z1109 82),(R u34 Z2132 34),Z3632,(R Z4136 u112 112)⟩⟩,⟨⟨Z401,Z1395,Z2513,Z3897⟩,⟨Z700,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 Z2898 120),Z3974⟩,⟨(R u67 Z953 67),(R u55 Z1968 55),Z3432,(R Z4069 u96 96)⟩,⟨Z1158,(R (R Z2191 u47 47) u59 59),Z3704,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1235,Z2235,Z3764⟩,⟨Z524,(R (R Z1470 u31 31) u61 61),(R u55 Z2607 55),(R Z3922 u76 76)⟩,⟨Z780,(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨(R u82 Z1011 82),(R u120 Z2047 120),Z3521,(R Z4105 u112 112)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3823⟩,⟨Z619,Z1507,(R u120 Z2680 120),Z3941⟩,⟨Z797,Z1875,(R (R Z3096 u59 59) u64 64),Z4036⟩,⟨Z1076,Z2102,Z3591,(R Z4123 u126 126)⟩⟩,⟨⟨(R u67 Z343 67),Z1341,(R (R Z2376 u112 112) u126 126),Z3864⟩,⟨Z654,(R Z1632 u64 64),Z2773,(R Z3960 u126 126)⟩,⟨(R u82 Z912 82),(R u34 Z1923 34),Z3328,Z4055⟩,⟨Z1126,(R u98 Z2145 98),Z3639,Z4141⟩⟩,⟨⟨(R u1 Z411 1),Z1401,(R (R Z2539 u81 81) u97 97),Z3902⟩,⟨Z719,Z1763,(R u128 (R u120 Z2902 120) 128),(R Z3979 u124 124)⟩,⟨(R u67 Z963 67),(R Z1980 u47 47),Z3445,(R Z4073 u96 96)⟩,⟨(R Z1178 u119 119),Z2198,Z3719,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z1248,Z2243,Z3774⟩,⟨(R u67 Z555 67),Z1478,Z2630,(R Z3926 u76 76)⟩,⟨Z784,(R u34 Z1815 34),Z2969,Z4023⟩,⟨Z1032,Z2065,Z3546,Z4109⟩⟩,⟨⟨Z308,(R u18 Z1303 18),Z2331,Z3833⟩,⟨Z628,Z1515,(R u55 Z2703 55),(R Z3946 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1892,(R (R Z3198 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2116 u73 73) u97 97),Z3613,Z4127⟩⟩,⟨⟨Z353,(R (R Z1367 u31 31) u59 59),Z2446,Z3874⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2817 55) 63),Z3965⟩,⟨Z922,(R u98 Z1937 98),Z3352,Z4059⟩,⟨Z1135,(R u98 Z2154 98),Z3651,Z4147⟩⟩,⟨⟨(R u1 Z420 1),Z1407,(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨Z735,(R u67 Z1779 67),(R u120 (R Z2908 u119 119) 120),Z3985⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),Z3463,(R (R Z4078 u96 96) u126 126)⟩,⟨Z1182,(R Z2218 u111 111),Z3735,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1199,Z2223,Z3756⟩,⟨(R Z484 u2 2),Z1415,Z2594,Z3912⟩,⟨Z751,(R u67 Z1791 67),(R (R Z2935 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨(R u18 Z986 18),Z2013,Z3489,Z4091⟩⟩,⟨⟨(R u1 Z212 1),Z1265,(R (R Z2297 u47 47) u61 61),Z3800⟩,⟨Z571,(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R Z3933 u76 76)⟩,⟨Z790,(R u98 Z1837 98),Z2990,Z4028⟩,⟨Z1053,Z2083,Z3572,(R Z4115 u112 112)⟩⟩,⟨⟨(R Z323 u3 3),(R u82 Z1319 82),Z2339,Z3848⟩,⟨Z634,Z1534,Z2745,(R Z3952 u112 112)⟩,⟨(R u18 Z890 18),(R u34 Z1906 34),Z3318,Z4047⟩,⟨(R u18 Z1094 18),(R u34 Z2126 34),Z3618,(R Z4133 u112 112)⟩⟩,⟨⟨Z396,(R (R Z1392 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3881⟩,⟨Z694,(R u98 Z1736 98),(R u63 (R u55 Z2826 55) 63),Z3971⟩,⟨Z950,Z1958,Z3412,(R Z4065 u96 96)⟩,⟨(R u55 Z1148 55),Z2166,Z3688,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u120 Z1218 120),Z2230,Z3761⟩,⟨Z518,Z1455,(R u55 Z2601 55),(R Z3917 u126 126)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),(R Z4013 u124 124)⟩,⟨(R u82 Z1007 82),Z2029,Z3496,(R Z4101 u126 126)⟩⟩,⟨⟨Z263,(R (R Z1285 u73 73) u81 81),Z2320,Z3817⟩,⟨Z590,Z1502,Z2656,(R (R Z3938 u76 76) u124 124)⟩,⟨Z794,Z1854,(R (R Z3092 u59 59) u64 64),(R Z4033 u126 126)⟩,⟨(R Z1071 u81 81),Z2091,Z3579,Z4119⟩⟩,⟨⟨Z334,(R u82 Z1329 82),Z2351,Z3860⟩,⟨Z643,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3324,Z4051⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3633,(R Z4138 u112 112)⟩⟩,⟨⟨Z402,Z1398,Z2525,Z3898⟩,⟨Z701,Z1746,(R u128 (R u120 Z2899 120) 128),Z3975⟩,⟨(R u67 Z960 67),(R u55 Z1970 55),Z3434,(R (R Z4070 u96 96) u112 112)⟩,⟨Z1161,(R (R Z2193 u47 47) u59 59),Z3706,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨Z158,Z1236,Z2239,Z3765⟩,⟨Z525,(R (R Z1471 u31 31) u61 61),(R u55 Z2613 55),(R Z3923 u76 76)⟩,⟨Z781,(R u34 Z1812 34),Z2965,(R Z4019 u96 96)⟩,⟨Z1021,(R u120 Z2053 120),Z3524,Z4106⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3824⟩,⟨Z620,Z1509,(R Z2697 u124 124),Z3943⟩,⟨Z805,Z1880,Z3194,Z4038⟩,⟨(R u18 Z1077 18),(R (R Z2112 u73 73) u97 97),Z3593,(R Z4124 u112 112)⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1363 u31 31) u59 59),(R (R Z2378 u112 112) u126 126),Z3866⟩,⟨Z660,(R u34 (R u1 Z1663 1) 34),(R Z2776 u56 56),Z3961⟩,⟨(R u82 Z914 82),Z1929,Z3333,(R Z4056 u112 112)⟩,⟨Z1129,(R u98 Z2148 98),Z3641,Z4142⟩⟩,⟨⟨(R u1 Z414 1),Z1403,(R u34 (R u18 Z2551 18) 34),(R Z3903 u96 96)⟩,⟨Z720,(R Z1769 u3 3),(R u128 (R u120 Z2903 120) 128),(R Z3980 u126 126)⟩,⟨Z970,Z1985,Z3452,(R Z4074 u96 96)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2200,Z3722,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1251,(R (R Z2270 u112 112) u124 124),Z3793⟩,⟨(R u67 Z556 67),Z1481,Z2636,(R Z3928 u76 76)⟩,⟨Z785,(R u98 Z1826 98),Z2972,Z4024⟩,⟨Z1038,Z2067,Z3553,Z4111⟩⟩,⟨⟨Z309,(R u18 Z1305 18),Z2332,Z3835⟩,⟨Z630,Z1516,(R u55 Z2704 55),Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1900 u69 69) u97 97),(R (R Z3199 u61 61) u64 64),Z4042⟩,⟨(R u18 Z1087 18),Z2117,Z3614,Z4128⟩⟩,⟨⟨Z363,(R Z1388 u95 95),Z2450,Z3875⟩,⟨(R (R Z670 u69 69) u73 73),(R u34 Z1719 34),(R u63 (R u55 Z2820 55) 63),(R Z3966 u96 96)⟩,⟨Z926,(R u98 Z1938 98),Z3372,Z4060⟩,⟨(R u55 Z1136 55),(R u98 Z2157 98),Z3661,Z4148⟩⟩,⟨⟨(R u1 Z421 1),Z1411,(R u98 (R u82 Z2577 82) 98),Z3908⟩,⟨(R (R Z747 u31 31) u47 47),Z1780,Z2912,(R Z3987 u96 96)⟩,⟨(R u18 Z982 18),(R (R Z2008 u111 111) u119 119),Z3464,Z4079⟩,⟨Z1184,(R (R Z2219 u111 111) u123 123),Z3737,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
