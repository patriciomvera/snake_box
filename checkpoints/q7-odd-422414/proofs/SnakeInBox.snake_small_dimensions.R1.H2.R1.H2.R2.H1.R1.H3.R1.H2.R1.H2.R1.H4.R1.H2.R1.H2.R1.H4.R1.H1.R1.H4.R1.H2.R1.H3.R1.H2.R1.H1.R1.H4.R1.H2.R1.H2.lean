import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369715802) (lf 155655) (lf 155655)) (lf 96768768688294) (lf 5704933397) (lf 3326251)) (node (lf 1812111379) (lf 101167352135830) (lf 139103053766813) (lf 3457387)) (node (lf 1288047087694594062) (lf 12953559217) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 100067236446375) (lf 7315529805) (lf 7852597337) (lf 14631223386))) (node (node (node (lf 1171597) (lf 16107044965) (lf 1171597) (lf 1171597)) (lf 62126769446929) (lf 119311441649815) (lf 3522875)) (node (lf 17044108140551) (lf 33539064422427) (lf 1585320401323098144) (lf 3449251)) (node (lf 35736342749209) (lf 1745101) (lf 132507057873101) (lf 95668115193886)) (node (lf 15637881001) (lf 1504245711217672206) (lf 2072801) (lf 15369453626))) (node (node (lf 13758603405) (lf 1466419) (lf 123159866671304) (lf 3424585)) (node (lf 50029859659795) (lf 68723839311931) (lf 133056343867619) (lf 105562780467216)) (node (lf 106113677910173) (lf 5436416009) (lf 16175177961) (lf 11677319203)) (node (lf 129205167055019) (lf 53331750395921) (lf 3547567) (lf 138551351017536))) (node (node (lf 113810124972175) (lf 93091568025198314593337364) (lf 68725987057755) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 127558852591782) (lf 12482723864)) (node (lf 434217) (lf 12175256455500821782594) (lf 133605831098546) (lf 113261375242286)) (node (lf 12685025453) (lf 8855446076609906966728) (lf 3440927) (lf 15436726350)))) (node (node (node (node (lf 2617368583) (lf 16242131034) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 14564368595) (lf 3440943)) (node (lf 3422773267) (lf 1515577) (lf 123709890863261) (lf 3309933)) (node (lf 88521357615247) (lf 12953460897) (lf 129758144512170) (lf 10469531676)) (node (lf 3288670247) (lf 14832738507) (lf 1711436585663037532) (lf 1884342))) (node (node (node (lf 1269903) (lf 16912449637) (lf 1269903) (lf 1269903)) (lf 106114751783081) (lf 118761685827734) (lf 3440961)) (node (lf 14362591383) (lf 1414162721943142426) (lf 15101305049) (lf 3391869)) (node (lf 53330676293663) (lf 1468213065706651654) (lf 130307900154029) (lf 10603749406)) (node (lf 32438747504683) (lf 936862535504150670) (lf 1843393) (lf 16241868858))) (node (node (lf 43431850270727) (lf 133602945179827) (lf 1558296054712582170) (lf 3408207)) (node (lf 10671595675) (lf 68723839311925) (lf 860261) (lf 119856431841296)) (node (lf 123708011454623) (lf 15638012103) (lf 132507057660081) (lf 1753123)) (node (lf 1417261) (lf 123709085573325) (lf 3277077) (lf 15033172035))) (node (node (lf 13892968591) (lf 16443154611) (lf 68725987057749) (lf 3473761)) (node (lf 121508719763613) (lf 9298023808194401697964) (lf 7584161833) (lf 1753112)) (node (lf 1482921) (lf 13893214411) (lf 13724936101521842143284) (lf 11677769774)) (node (lf 15906218125) (lf 8855446076609772716176) (lf 3178789) (lf 138552290541646)))) (node (node (node (node (lf 1122313) (lf 128657893703776) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 14832836821) (lf 3162419)) (node (lf 15944596496403) (lf 35737953443865) (lf 9298167940976811344076) (lf 3457393)) (node (lf 87971601760398) (lf 680003) (lf 1941613) (lf 123155772080156)) (node (lf 11879653543) (lf 14027432077) (lf 16980549869) (lf 16912924796))) (node (node (node (lf 1663131) (lf 1982694) (lf 1663131) (lf 1663131)) (lf 132504104607919) (lf 53332287332377) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 103366643826858) (lf 15101272225) (lf 3539325)) (node (lf 35736342732817) (lf 127008023109831) (lf 1974385) (lf 123155906297886)) (node (lf 10994520702001000833058) (lf 1712209) (lf 3195139) (lf 14362869824))) (node (node (lf 25840603750407) (lf 133053390684339) (lf 120960977617098) (lf 3162451)) (node (lf 14698127515) (lf 106115557187757) (lf 1908965) (lf 131951059927056)) (node (lf 1008911880453079196) (lf 14027399305) (lf 16174948529) (lf 1884195)) (node (lf 3288702989) (lf 132505178595529) (lf 3424537) (lf 16107044931))) (node (node (lf 114910844690577) (lf 12685058197) (lf 123709890978005) (lf 3162467)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 128108608430249) (lf 1875992)) (node (lf 1876149) (lf 129207314800843) (lf 1103514964915290292) (lf 131953073193006)) (node (lf 1360113478899417126) (lf 133605092925651) (lf 3309861) (lf 1876182)))) (node (node (node (node (lf 9740205152083120300038) (lf 1884261) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 62126769446957) (lf 14832803989) (lf 3359035)) (node (lf 117110136348821) (lf 106115288719541) (lf 9298154428528259072156) (lf 3178869)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 68727060930637) (lf 131951865233436)) (node (lf 12416589993) (lf 1695823) (lf 16980353213) (lf 14362820666))) (node (node (node (lf 10537279629) (lf 138554169589866) (lf 10537279629) (lf 10537279629)) (lf 132503030800529) (lf 6510288921) (lf 3342661)) (node (lf 50029859676187) (lf 1548349) (lf 13060772240729089523746) (lf 86871082516496)) (node (lf 53328528744465) (lf 1646665) (lf 1657386792527921232) (lf 128653464518686)) (node (lf 12550774955) (lf 62128917192783) (lf 3326211) (lf 15436611648))) (node (node (lf 10671497359) (lf 4094107701) (lf 120410617757850) (lf 3391835)) (node (lf 14698373275) (lf 139100906021045) (lf 128108608413863) (lf 10603446296)) (node (lf 352291) (lf 8560262142083443769480) (lf 133605898215603) (lf 12215238702)) (node (lf 11879686315) (lf 132505178595473) (lf 3391773) (lf 119860592590926))) (node (node (lf 7674638256168252850316) (lf 101717107957911) (lf 139103053766869) (lf 3342691)) (node (lf 1302559) (lf 1441187618913386528) (lf 1925227) (lf 1982488)) (node (lf 100617059377319) (lf 1053962173398221003) (lf 958521) (lf 12886392896)) (node (lf 97318524510375) (lf 133055538430163) (lf 3309863) (lf 1982678))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15436824666) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 96768768688270) (lf 5973385237) (lf 3391789)) (node (lf 1812127763) (lf 828762948696850582) (lf 139103322218709) (lf 3506539)) (node (lf 1288047087694561294) (lf 12953559201) (lf 1630361895557480490) (lf 12215091228)) (node (lf 126455515512999) (lf 5436448781) (lf 7047159865) (lf 15033876576))) (node (node (node (lf 1269901) (lf 16108003440) (lf 1269901) (lf 1269901)) (lf 106114751783085) (lf 118211661586583) (lf 3350935)) (node (lf 1252013892092182534) (lf 1414163272303001642) (lf 1585320401323032608) (lf 3187075)) (node (lf 53328528793625) (lf 1876173) (lf 132507057873069) (lf 12215107614)) (node (lf 15637749897) (lf 114912858300615) (lf 2072769) (lf 15436562490))) (node (node (lf 95118293082253) (lf 32439150206995) (lf 1794139) (lf 3293515)) (node (lf 50031738740763) (lf 68723570860085) (lf 133056612303075) (lf 9664225296)) (node (lf 123705863954589) (lf 99135754527527676485877768) (lf 132507057856721) (lf 1490979)) (node (lf 15772016811) (lf 62128917192777) (lf 3383707) (lf 13825065027))) (node (node (lf 113811198713999) (lf 12416622771) (lf 53332555816989) (lf 3375457)) (node (lf 121506840682651) (lf 106115557073053) (lf 127008761233574) (lf 12885426200)) (node (lf 434221) (lf 12175328519691929477186) (lf 2007157) (lf 14362722350)) (node (lf 11879686285) (lf 8855378520966094717072) (lf 3473695) (lf 128656685744206)))) (node (node (node (node (lf 4764852231) (lf 138553095848026) (lf 4764852231) (lf 4764852231)) (lf 35737416622125) (lf 14832804051) (lf 3457327)) (node (lf 5570256915) (lf 35737953542169) (lf 139103322218653) (lf 3285391)) (node (lf 88521357582479) (lf 869298094524989600) (lf 129758144315562) (lf 113260167282716)) (node (lf 3825541159) (lf 15906480331) (lf 1711436585663037500) (lf 15704965226))) (node (node (node (lf 1400975) (lf 16913309820) (lf 1400975) (lf 1400975)) (lf 97318524493969) (lf 118211594469526) (lf 3473729)) (node (lf 84626873552489231146975240) (lf 103916399648923) (lf 15101305041) (lf 3416479)) (node (lf 18143888220177) (lf 118211393167559) (lf 9298240007368016167116) (lf 113260301500446)) (node (lf 58827026571307) (lf 114363102478478) (lf 138554573062336) (lf 138550948364346))) (node (node (lf 25840603766799) (lf 133603213615283) (lf 1558295504352788506) (lf 3457359)) (node (lf 102815008792731) (lf 68723839311917) (lf 893029) (lf 123154966773776)) (node (lf 106113677893777) (lf 13490512009) (lf 16175145169) (lf 14630469667)) (node (lf 3288703019) (lf 132505178595533) (lf 3211543) (lf 1876035))) (node (node (lf 113811198828687) (lf 12685090997) (lf 68725987057741) (lf 3490145)) (node (lf 121508719730829) (lf 9298010295745849426076) (lf 13282160193960214593576) (lf 14630469656)) (node (lf 1876137) (lf 129207314784459) (lf 139104664576213) (lf 15369355310)) (node (lf 8707709976289488486540) (lf 1728595) (lf 3195173) (lf 14631485530)))) (node (node (node (node (lf 13745036271623) (lf 131956428636256) (lf 13745036271623) (lf 13745036271623)) (lf 35737416622097) (lf 16443449557) (lf 3309875)) (node (lf 29139004497941) (lf 4362543145) (lf 8265136760400524181660) (lf 3482023)) (node (lf 87421510402190) (lf 811075) (lf 68727060930667) (lf 15369207836)) (node (lf 12416524455) (lf 15906611405) (lf 16980549821) (lf 105565599039546))) (node (node (node (lf 1663147) (lf 16913318012) (lf 1663147) (lf 1663147)) (lf 132503030849681) (lf 5973385241) (lf 3178821)) (node (lf 84628054252200188107194376) (lf 103366643826842) (lf 15101206689) (lf 3383707)) (node (lf 53328528777233) (lf 117661570236615) (lf 62129722695761) (lf 10604027934)) (node (lf 10994736874783114616866) (lf 53331750412365) (lf 3227907) (lf 119859653066816))) (node (node (lf 43432789794823) (lf 1482805) (lf 990912328639266970) (lf 3277139)) (node (lf 120409073885339) (lf 106115557187741) (lf 1941733) (lf 16241524752)) (node (lf 1008911880453079184) (lf 15638143177) (lf 134706483716307) (lf 15704342563)) (node (lf 7315267629) (lf 114912858284177) (lf 3490073) (lf 1982531))) (node (node (lf 6493974569610265067656) (lf 16443220149) (lf 123709890977997) (lf 3195235)) (node (lf 8117414157133615939724) (lf 35737953509409) (lf 1080992019110461640) (lf 1884184)) (node (lf 125356406571176) (lf 14698537163) (lf 1135041811574325428) (lf 16241770542)) (node (lf 1360113478899417102) (lf 133605361361107) (lf 3326245) (lf 1884374)))) (node (node (node (node (lf 110512261177481) (lf 1884389) (lf 110512261177481) (lf 110512261177481)) (lf 62125695672337) (lf 16443416725) (lf 3391803)) (node (lf 14228553877) (lf 106115288719529) (lf 9298167940976408625308) (lf 3252619)) (node (lf 35736342749213) (lf 1679561) (lf 68727060930605) (lf 16241623068)) (node (lf 11879653513) (lf 1504246261309063238) (lf 139104664395965) (lf 119859250413626))) (node (node (node (lf 11611021453) (lf 16242311280) (lf 11611021453) (lf 11611021453)) (lf 8855301943827497320616) (lf 5973286937) (lf 3162439)) (node (lf 50029725442067) (lf 35738222026805) (lf 1594329250314862626) (lf 95667175669776)) (node (lf 53330676293657) (lf 7047028807) (lf 1657386792527921200) (lf 131951999451166)) (node (lf 129205167038635) (lf 53331750412305) (lf 3350935) (lf 128655746220096))) (node (node (lf 11745239183) (lf 3825639445) (lf 1810525) (lf 3473755)) (node (lf 981886983952629915) (lf 103916399599773) (lf 127008828350631) (lf 286744)) (node (lf 417827) (lf 1663051) (lf 134156727894226) (lf 102266258800686)) (node (lf 12684992683) (lf 123709085556881) (lf 3490077) (lf 123159127523406))) (node (node (lf 7674638256168252850312) (lf 101717107859607) (lf 121510733455517) (lf 3309929)) (node (lf 18144022454287) (lf 1441187618644951072) (lf 58830516477995) (lf 16912449560)) (node (lf 127005338443943) (lf 6241755211) (lf 860249) (lf 1491011)) (node (lf 97318524510351) (lf 1744981) (lf 3326247) (lf 16913186940))))) (node (node (node (node (node (lf 1006706695) (lf 128657491050586) (lf 1006706695) (lf 1006706695)) (lf 96768768655502) (lf 6241820693) (lf 3359023)) (node (lf 3422740499) (lf 101167352037526) (lf 123709890928797) (lf 3539307)) (node (lf 1288046537603203086) (lf 12953526449) (lf 130307900137643) (lf 102265050841116)) (node (lf 126456052383911) (lf 7315628109) (lf 1693417238545760312) (lf 1491045))) (node (node (node (lf 1400973) (lf 1982565) (lf 1400973) (lf 1400973)) (lf 97318524526737) (lf 118761685926086) (lf 3375425)) (node (lf 118209782210711) (lf 1414163272303001626) (lf 1585320401054597152) (lf 3219847)) (node (lf 35736342749201) (lf 125358554317000) (lf 139104127639757) (lf 102265185058846)) (node (lf 8560118009301034123400) (lf 113813078204559) (lf 1974497) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 1378130076700524562) (lf 1558296054712647754) (lf 3342667)) (node (lf 50031738707987) (lf 68723570860077) (lf 1876069) (lf 113259361976336)) (node (lf 106113677910161) (lf 14027399367) (lf 16175177937) (lf 12482723875)) (node (lf 15772115115) (lf 53331750363153) (lf 3178761) (lf 1753155))) (node (node (lf 11745353871) (lf 12685058227) (lf 68725718605909) (lf 3408225)) (node (lf 121508719730843) (lf 139100905971869) (lf 1908841) (lf 548888)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 8389566549) (lf 119858445107246)) (node (lf 15906250925) (lf 8855446076609906966672) (lf 3490079) (lf 131955220676686)))) (node (node (node (node (lf 2617434119) (lf 15369764960) (lf 2617434119) (lf 2617434119)) (lf 62125695688749) (lf 16443416787) (lf 3506479)) (node (lf 5570453523) (lf 4362543157) (lf 139103053717661) (lf 3375473)) (node (lf 87971601793174) (lf 581699) (lf 1062978719843958954) (lf 14362574876)) (node (lf 3825606697) (lf 14832771277) (lf 1711436585662906428) (lf 16107618416))) (node (node (node (lf 1663119) (lf 15705358442) (lf 1663119) (lf 1663119)) (lf 132503030849705) (lf 1777753) (lf 3506497)) (node (lf 84628054144109948558278664) (lf 103916399583387) (lf 15101304993) (lf 3473789)) (node (lf 35736342732825) (lf 127007486189767) (lf 9298240007368016167084) (lf 14362591262)) (node (lf 58827831877675) (lf 114363102445710) (lf 3162371) (lf 12885450816))) (node (node (lf 43432789811215) (lf 133603213631667) (lf 121510733439179) (lf 3490127)) (node (lf 120407194837147) (lf 68723839311901) (lf 958565) (lf 15436218384)) (node (lf 123705863938193) (lf 14564335817) (lf 16175145137) (lf 15033172003)) (node (lf 4094009387) (lf 114912858316945) (lf 3277079) (lf 1884227))) (node (node (lf 1187857) (lf 12416622741) (lf 68725987057693) (lf 3514795)) (node (lf 6936696433977169445004) (lf 9298023808193998979228) (lf 132506789404873) (lf 15033171992)) (node (lf 1482925) (lf 14698520779) (lf 139104664576181) (lf 15436464174)) (node (lf 1433647) (lf 1522262859110170642) (lf 3227941) (lf 15034138720)))) (node (node (node (node (lf 22541666230281) (lf 16242180192) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 14564368533) (lf 3391797)) (node (lf 46731190542357) (lf 4362543129) (lf 9298167940976811344028) (lf 3506545)) (node (lf 1318945) (lf 630857) (lf 62129722712109) (lf 15436316700)) (node (lf 11342766217) (lf 15906480269) (lf 16980484317) (lf 12482797626))) (node (node (node (lf 909820593553129612) (lf 131957099724906) (lf 909820593553129612) (lf 909820593553129612)) (lf 106114751766673) (lf 6510288969) (lf 3195205)) (node (lf 1269787) (lf 103366643761306) (lf 1013430876934635680) (lf 9663873040)) (node (lf 53330676293661) (lf 126457663258823) (lf 62129722695729) (lf 15369224222)) (node (lf 102816082665643) (lf 53331750412361) (lf 3260675) (lf 123158187999296))) (node (node (lf 43433863536647) (lf 3825639475) (lf 120960977617050) (lf 3342675)) (node (lf 12550660251) (lf 139101174472891) (lf 2007269) (lf 138548129792016)) (node (lf 1008911880453062800) (lf 14564270217) (lf 134706483716275) (lf 16107044899)) (node (lf 7315365933) (lf 132506252353743) (lf 3522841) (lf 16912449603))) (node (node (lf 7674566190327676371080) (lf 16443154581) (lf 139103322218715) (lf 3228003)) (node (lf 8117414155484147122316) (lf 1441187618913452080) (lf 8855486620552901755048) (lf 15704342552)) (node (lf 1368103) (lf 15772278987) (lf 958569) (lf 138550143057966)) (node (lf 1360113478899384334) (lf 133605361377491) (lf 3162407) (lf 15705227370)))) (node (node (node (node (lf 13422952585) (lf 15704342629) (lf 13422952585) (lf 13422952585)) (lf 62126769446953) (lf 119311441748167) (lf 3473723)) (node (lf 1237015) (lf 105565532881064) (lf 1843297) (lf 3375481)) (node (lf 53328528793629) (lf 1745097) (lf 110016382146554406048989228) (lf 138548935098396)) (node (lf 15637815465) (lf 1504246261309063182) (lf 1139544861982818492) (lf 123157785346106))) (node (node (node (lf 13758505101) (lf 138554572243056) (lf 13758505101) (lf 13758505101)) (lf 8855234388183685070992) (lf 123709622509781) (lf 3211591)) (node (lf 50031738724379) (lf 35738222026797) (lf 133606435250403) (lf 12214992912)) (node (lf 53330676293649) (lf 4899528713) (lf 1657386792527724592) (lf 16241639454)) (node (lf 15772000427) (lf 62127843434513) (lf 3482023) (lf 131954281152576))) (node (node (lf 13892722831) (lf 7852204085) (lf 53332555817045) (lf 3490139)) (node (lf 1286173) (lf 139100906021037) (lf 127558852821190) (lf 11677319192)) (node (lf 811043) (lf 50033081294923) (lf 134156727894194) (lf 105564793733166)) (node (lf 11611234445) (lf 123709085524113) (lf 3359007) (lf 13825253454))) (node (node (lf 7674638256168252833928) (lf 100617327796375) (lf 139103053766861) (lf 3359083)) (node (lf 17044242358287) (lf 11806208974138999439392) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 127005875314855) (lf 5167996941) (lf 860217) (lf 13825917006)) (node (lf 97318524477583) (lf 5973385299) (lf 3244331) (lf 123159932829786))))) (node (node (node (node (node (lf 1543626759) (lf 131956025983066) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 7852433429) (lf 3408175)) (node (lf 5570224147) (lf 100617260679318) (lf 139103322218701) (lf 3244397)) (node (lf 88521357615255) (lf 12953526433) (lf 129758144512202) (lf 105563585773596)) (node (lf 1384489) (lf 14027432139) (lf 2072701) (lf 1876150))) (node (node (node (lf 1663117) (lf 1982693) (lf 1663117) (lf 1663117)) (lf 132503030849709) (lf 118761685926038) (lf 3408193)) (node (lf 12215107735) (lf 1414163272302936090) (lf 12986944727638820388896) (lf 3375485)) (node (lf 53328528793617) (lf 1630279) (lf 139104127639725) (lf 105563719991326)) (node (lf 1400875) (lf 114363102478534) (lf 1974465) (lf 131953878499386))) (node (node (lf 1171471) (lf 102816619602099) (lf 1558296054712647706) (lf 3359055)) (node (lf 10404224882845128286226) (lf 68723570860061) (lf 827491) (lf 14362476560)) (node (lf 123705863954577) (lf 14564270279) (lf 16175177905) (lf 13825064995)) (node (lf 1053944579064430763) (lf 62128917192721) (lf 3293453) (lf 14630469699))) (node (node (lf 13892837519) (lf 12148170901) (lf 68725718605853) (lf 3440993)) (node (lf 103914654638221) (lf 139100905906333) (lf 7584161865) (lf 13825064984)) (node (lf 1417385) (lf 129206509478091) (lf 8389566517) (lf 123156980039726)) (node (lf 15906349229) (lf 8855446076609906933904) (lf 3522847) (lf 16242032718)))) (node (node (node (node (lf 4764917767) (lf 15436873824) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 14295916693) (lf 3522863)) (node (lf 1220629) (lf 3825639449) (lf 139103053652125) (lf 3408241)) (node (lf 87971601793166) (lf 614467) (lf 129207784521898) (lf 119857237147676)) (node (lf 3288670217) (lf 15906513101) (lf 1711436585126035516) (lf 1982646))) (node (node (node (lf 1400987) (lf 16108011632) (lf 1400987) (lf 1400987)) (lf 106114751783057) (lf 6510288981) (lf 3522881)) (node (lf 84628054252200188107210772) (lf 846779546229620890) (lf 15101272273) (lf 3506557)) (node (lf 53328528777241) (lf 127008023060679) (lf 9298240007367613317292) (lf 119857371365406)) (node (lf 58827831894059) (lf 113813011087502) (lf 3187075) (lf 113262583201856))) (node (node (lf 43433863553039) (lf 102266796671155) (lf 121510733373595) (lf 3539279)) (node (lf 12550643867) (lf 106115557187765) (lf 1876195) (lf 128652524994576)) (node (lf 123708011454621) (lf 15638077641) (lf 132506789224625) (lf 1876003)) (node (lf 4094042157) (lf 123709085573321) (lf 3375385) (lf 15704342595))) (node (node (lf 114910844559503) (lf 16443187381) (lf 68725718491165) (lf 3539297)) (node (lf 8117288054694580748428) (lf 1581121) (lf 132506789404841) (lf 827416)) (node (lf 1876141) (lf 15772262603) (lf 134706483601589) (lf 128654538260526)) (node (lf 26941189349391) (lf 120410953392339) (lf 3260709) (lf 1753189)))) (node (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688721) (lf 16443482325) (lf 3473717)) (node (lf 10182981059645553156114) (lf 3825541145) (lf 9298167940976811278492) (lf 3539313)) (node (lf 18144022470681) (lf 696393) (lf 68726792478765) (lf 128653330300956)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 16980484285) (lf 113262180548666))) (node (node (node (lf 1207006483456327693) (lf 16242262122) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 106114751733905) (lf 53332287234073) (lf 3293509)) (node (lf 32437673631771) (lf 102816283967642) (lf 1859683) (lf 85771570872336)) (node (lf 35736342700049) (lf 126458200129735) (lf 62129454063665) (lf 15436333086)) (node (lf 11745468587) (lf 62127843434569) (lf 3293443) (lf 15369502784))) (node (node (lf 43433863667727) (lf 4094074931) (lf 120960977551514) (lf 3359067)) (node (lf 14698143899) (lf 103916399665309) (lf 128108608643271) (lf 10469212184)) (node (lf 319523) (lf 15638012041) (lf 134706483585203) (lf 1982499)) (node (lf 90673421238059478307651596) (lf 123709085573265) (lf 3244315) (lf 14362984526))) (node (node (lf 7674638247921714299016) (lf 101717107957927) (lf 123709890977949) (lf 3309923)) (node (lf 8117414157133615890572) (lf 1441187618913452064) (lf 1080992018976014504) (lf 16107044888)) (node (lf 1324080283297005574) (lf 15772377291) (lf 958553) (lf 12483739706)) (node (lf 1360112928808026126) (lf 119861130461395) (lf 3211559) (lf 16107880560)))) (node (node (node (node (lf 13423149193) (lf 15705350250) (lf 13423149193) (lf 13423149193)) (lf 62125695639569) (lf 119311441748119) (lf 3506491)) (node (lf 17044108140563) (lf 1531963) (lf 1585320401323098192) (lf 3424633)) (node (lf 18144022437905) (lf 1876169) (lf 139104396091627) (lf 10603487262)) (node (lf 12416524425) (lf 1504246261309030414) (lf 2072817) (lf 12483076154))) (node (node (node (lf 11611119757) (lf 16913416316) (lf 11611119757) (lf 11611119757)) (lf 8855301943827363070096) (lf 123709622509769) (lf 3342663)) (node (lf 32437673615379) (lf 35738222026781) (lf 128658297356515) (lf 102264245534736)) (node (lf 88521357631633) (lf 5973352521) (lf 1657386792259289136) (lf 138549069316126)) (node (lf 12550791339) (lf 62128917192781) (lf 3514795) (lf 16241918016))) (node (node (lf 96217938927759) (lf 4094074901) (lf 53332555817037) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 127558852821158) (lf 1490968)) (node (lf 434211) (lf 58829979639883) (lf 134156727763122) (lf 11677491246)) (node (lf 15906218155) (lf 132506252353681) (lf 3408159) (lf 15369617486))) (node (node (lf 1543675923) (lf 101167352135846) (lf 121510733389981) (lf 3391851)) (node (lf 1288047087694594070) (lf 12953559225) (lf 1630362445917470762) (lf 10469269532)) (node (lf 127005875364007) (lf 6241787981) (lf 729145) (lf 1753270)) (node (lf 792729753094504590) (lf 7852433491) (lf 3309867) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9a420c3f50849 0x1d72421c6cb042e 0x1b02422c2170442 0x211642286bb042a) (w 0xc92423c3b90735 0xd141d54849869a 0x1acc2ee484b875e 0x3fc427c625109b)) (q (w 0x214e21c86f290a3 0xbe242ac6b30c49 0x216607f8857909e 0x1bda42dc853101d) (w 0x3fa42ec8130872 0xac1d5485f8186 0x218e1e683aa90c3 0xbec317c5c10c5d))) (q (q (w 0xbec2df862c90cb 0x1a8434f48678bca 0x21a6061879c8d3f 0x1372435c34d0881) (w 0x1acc302486d897a 0x21c609484a490df 0x21ce40180c30f45 0x40c43ac84d0cc5)) (q (w 0x21e6359861890ef 0xf1c366487b8cc6 0xf1c35c487d905e 0xcc43c4487f8e76) (w 0x220e0c982809103 0x1ba2302c8550c09 0xdc422848858872 0x222625e87f2910f)))) (q (q (q (w 0x13da445c2890501 0xe1c424488d832e 0xc92448c3ad111f 0x1acc346489386d2) (w 0x225e01683ac912b 0x22661e683d30649 0xcda44dc2950de9 0x179a44ec3af1096)) (q (w 0x30c08085e78b82 0x22860d382b4913f 0x1a32451c24d0501 0x85417d48a590de) (w 0x201c2318718914f 0x182c34985e29153 0x22b609c86e29157 0x22be1e381390949))) (q (q (w 0x4a4458c0c30201 0x224644883ae9167 0x22d6417817d0f19 0x5f427081a104fd) (w 0x22e60d781f2916f 0x22ee09481250d95 0xbec25285830a7d 0x160e31286630d1a)) (q (w 0x44245ec3d70759 0x12f440148bf828e 0x1a8c30848c19012 0x18460b282450bd2) (w 0x156a461c0a50225 0x23161f884270826 0x15ca463c2c105e9 0xb0c2c548c984de))))) (q (q (q (q (w 0x13a429d48cb8ace 0xd3421448cd8422 0xb428548cf868a 0x402469c20311a3) (w 0x98c12748d59156 0x236643c862491af 0x4a416082f70546 0x16f430581f491b7)) (q (w 0x237e08185e311bb 0x137a447c409111d 0x213c08148e182fe 0x177408148e385f2) (w 0x21dc25145dd8b86 0x1aa4355866491cb 0x23a6035810e91cf 0x1dd2475c0650eb1))) (q (q (w 0x19b433548ed80ca 0x128c478c62d11df 0x192e349864a91e7 0x1834326c66d0c99) (w 0x23de43a84a291eb 0x23e635486ab0c4d 0x198c47dc6b30cad 0x23fe2df861e91fb)) (q (w 0x177c30dc6ab0c35 0x23fe47f865c9203 0x240e06780d10f35 0x18e2482c8fb0d4d) (w 0x241e2f983190b76 0xc92484c331074d 0x115a241c4870906 0x242e23e836586ca)))) (q (q (q (w 0x182a486c8f105f1 0x2374315460b8b7a 0x243e1e4832491bb 0x183a488c2410549) (w 0x6dc101460f8b82 0x24560bf82869227 0x1aa248bc47d0649 0x16fc2f249198d56)) (q (w 0x1796033810e8b7f 0xc6248dc7f102e5 0x20ac0b9491d8c66 0x5942dd85f2923f) (w 0xc6412d86390b77 0x248603482068be7 0x43a491c37308ad 0x13542ae492580ca))) (q (q (w 0xac2494c4cf124f 0xada495c2b3005e 0x354087892d8056 0x24c64378662925f) (w 0x1943b0493383ea 0x704100493580ce 0x24e60328112926f 0x704285493b81aa)) (q (w 0x24fe25e8508927b 0x8124a0c8dd05f1 0x1acc323494382fe 0xe7c4a3c663128b) (w 0x252e35586589293 0xeb24a6c4bd0ac1 0x192c2f1494f8662 0xeb401683a692a3)))))) (q (q (q (q (q (w 0x25561b9845092a7 0x81a4abc17f09c1 0x256e019895982fe 0x1a41d683ab066e) (w 0xb0415f871c866f 0x257e15f871492bb 0xb343ba49618f46 0x219c08149638e02)) (q (w 0x133c26a855a92cb 0x25a60df820292cf 0x2dc38a496b80d2 0xac24b6c7a30e6e) (w 0xfa24b7c2cf048e 0xeb41d7834d070e 0x25ce2de869092e3 0x25d6018850b0985))) (q (q (w 0x1c4440b84670ff9 0x76c0f3850a92ef 0x134c1c7852e92f3 0xc7419083e892f7) (w 0x25fe359867c92fb 0x260616381af054d 0xbea4c1c21305f5 0x229429d498591ba)) (q (w 0x940158072930f 0x19f642a867c9313 0x1a9a42ac8f905ed 0x9ac159498b92fe) (w 0x2364152498d84c6 0x4ec374498f85ee 0x264e35185ac9323 0x26560b280030bd2)))) (q (q (q (w 0x6bc0fb41ab8356 0x7cc30282f8932f 0x16bc2d680029333 0x16be48c868e8b5b) (w 0x1ba24cdc6ab0c0d 0x236417b499d852a 0x236646c82a6933f 0xc924d0c033056d)) (q (w 0x170431049a387a2 0x130626784c08b83 0x143a310c8790d4d 0x14224d2c02f0062) (w 0xeba4d3c1a70a22 0xb428749a986e2 0x225432349ab8056 0x16f62de862a8c8f))) (q (q (w 0x1a4244ac1c10405 0x14f417d85bd8b7a 0x26b610b81f08d23 0x114448bc479122d) (w 0x26c63498680935f 0x78410149b38c3a 0x64410149b583b6 0x26e60d78500936f)) (q (w 0x26ce28089b3054d 0x5524ddc6ab0cfd 0x22940f949bd87b2 0x19fe4cd867e937f) (w 0x194631986a30ca1 0x266e3b882130da1 0x266a4e0c1ed042a 0x144c2c7499b908a))))) (q (q (q (q (w 0xcac21e83249387 0xcd24e2c42b084e 0x271e2158427068e 0x272621f832b0851) (w 0x14f24e5c3f508b1 0x261c0fa49cd8a26 0x220e4418182930f 0xc924e7c331075d)) (q (w 0xb1c38349d188e6 0x80c017810e93a7 0x275e208832493ab 0x27661c688cf084e) (w 0x8fa4edc32b074d 0x223c21449dd82da 0x104c1aa8324911f 0x10f421f832493bf))) (q (q (w 0x278e120828693c3 0xc924f2c1670539 0x11c44e849e78816 0x27ae0e1820693d3) (w 0x14f21e7c3cf121d 0x64c0c1490f937e 0x27be441828693db 0x170e2e186a70b1d)) (q (w 0xc6400189930c65 0x24400b80130c67 0x4ac05780b1012a 0x166c1398572812b) (w 0x264e02c810e8b37 0xada4f8c24d050d 0xb4415a49f3849a 0x241e483816493eb)))) (q (q (q (w 0x27de02c8147021d 0xc9225fc4cf097d 0x12824fcc16b0036 0xc8424b490d921a) (w 0xf1c2524495892a 0x27ee3368694892f 0x156a4fec3f5084d 0xfcc22a89ff882e)) (q (w 0x280e1b883a69403 0x28162158347084d 0x281e10482031335 0x3fc504c8750941) (w 0x114405a845b1417 0x1152506c3f51396 0x1582507c4590712 0x136c2604a11849a))) (q (q (w 0x284e35585de8983 0x5600a82970161 0xa5e1a7834509c1 0x114250ac901054d) (w 0x286622a8a178062 0x15c250dc2cd05ed 0x195a2abc2690aae 0x170e22285718b86)) (q (w 0xee41ce8947093d 0x287628984fc8caf 0x67c50fc34b003d 0x196650986589443) (w 0x284e061844910be 0x288e1af80b90891 0x34c22c80330569 0x1a04349865a944b))))))) (q (q (q (q (q (q (w 0xd7c340c503088a 0x9a413982b08d27 0x28a643a84a4944f 0x2dc07f4a2b8202) (w 0x28be00f807c945b 0x1122518c3310855 0x26dc1034a3388c2 0x16a42d082ec936f)) (q (w 0xc401483aa946b 0x111c47e84a0946f 0x28ee126875a9473 0x19aa51ec5250a0d) (w 0x87429d49fb93f6 0x2906126855c947f 0x43a51fc4e9147d 0x148c27b4a43819a))) (q (q (w 0xe6a522c56f02e6 0x3fa523c4a5128e 0xee429c4a499452 0x1c8406487009497) (w 0x27ca526c123025e 0x13bc26f4a4f838a 0xed42524a5182fa 0x295621c84a094a7)) (q (w 0x1b7252bc1910305 0x18e418c4a598872 0x1d7409d86dc8c73 0x2976033811294b7) (w 0x162252fc8f90b1d 0x18bc50d4a6191ce 0xb40874a638cde 0x298e53184a094cb)))) (q (q (q (w 0x127a533c2c70549 0x93a534c53913f6 0x14bc0b98a6b94a2 0x29b625e81df038a) (w 0x13bc26f817d0eb1 0x211c3b8852302e6 0x162435486ab0c92 0x1aa6288876b08c2)) (q (w 0x291426f827d0301 0x16942974a45897a 0x1aa43b38a4502ce 0x1d84536850f06b6) (w 0x109421383270662 0x15bc2b1876b0642 0x15ac3ba85610826 0x1d8c3b684bd0ab6))) (q (q (w 0x285c50046a98eca 0x12f42ad84170d52 0xcd421246a98eda 0x285e0618a489403) (w 0x60a522c18304fd 0x15ca536c27f02d2 0x29be2ad856104d2 0x14943b68a71897a)) (q (w 0x1aa63b586a9064a 0x1b72539c8fd0945 0x6641424a75852a 0x29e614d827e94ef) (w 0x115a53dc17d09bd 0xe4c53ec50f005e 0xfce1f983250716 0x1abc53fc5750b11))))) (q (q (q (q (w 0x29a424f866b0cda 0xfdc48487610772 0x29643ba84610886 0xc941c58525071e) (w 0x1db435485110ed6 0xdd4199466b8ee2 0x77c27b850f09ba 0xccc26e4a8182ce)) (q (w 0x2a161f887629507 0x138a335c6a90cd6 0x14e2446c4dd111a 0xfd43b14a8789ca) (w 0x19ae354866b0eca 0xbdc544c5790b15 0x186435986250d4e 0x1c8416080c3054e))) (q (q (w 0x4543ad81130eba 0xac0e2802f0b52 0x143c3ba84b5034e 0xe2c2928393071e) (w 0xfc420e8423064a 0x12f435485110ed6 0x1ace13982b28c33 0x186422183f70d51)) (q (w 0x12f4446866b0ece 0x14ba545c76d0ed6 0x2a2c1908a810b42 0x223433587670c32) (w 0x18663b6876b097a 0x1dac30c83f30ec9 0xfce3b684bd0d52 0xfcc2908a850649)))) (q (q (q (w 0x14321f9c6a90ed6 0x30c154450d86de 0xdac23984508c33 0x13d60cb84f48cd7) (w 0x1122354c14d0d75 0x11042124a818186 0x2a3622084269517 0x156a31bc6370631)) (q (w 0x2a462b18a8f896e 0x2a4e14a812d05ed 0xe7454ac9470945 0x49c54cc04d152f) (w 0x194418c4a9b8776 0x2a764a484a48ca3 0x116232ec66d0cb9 0x286c3804a9f81b2))) (q (q (w 0x2a8e21e8a009543 0x1424552c0330a0d 0x2aa653a875c954f 0x1092555c3b10a7d) (w 0x2abe3b18aad8662 0x2a9649f84bd1549 0x402558c3f30eda 0xc9c1cf4ab3809a)) (q (w 0x232626a88c8956b 0x13ca2b9c4d50ae5 0x134427b44f389a2 0x14be269852e89ef) (w 0x14b2295c4d30a55 0xbbc4cd452d89a6 0x277e26a89de9337 0x166a2abc4d50aad)))))) (q (q (q (q (q (w 0x5640d9459b882e 0x132626484ea8367 0xca2275c4cd0ad1 0xc3c1b14329861a) (w 0xd86187836086c7 0x1472122c15b0489 0xc441f6451d8996 0x6c60ac81b087db)) (q (w 0x12ea0bbc15702ed 0x57425c44bb82ba 0x15a603289ea8973 0x1842503c2ef140d) (w 0x5640d5461182b6 0x16de2db80028357 0xa2dcc5b90005 0x16cc00145b18b62))) (q (q (w 0xe2da80028b67 0x5922dac5e902c9 0x17b40b245e98bd6 0x17b62f781648bd7) (w 0x75a0b2c5f102c9 0x185413041d78c06 0x98630b82608bdf 0xd0a18cc6350631)) (q (w 0x1aac2ec43438c82 0x75e35581d68bb3 0x17422f7c6ab0bdd 0x1a841a145d18d42) (w 0x174e33685d28687 0x17522edc66d0bb5 0x1a8c33845d58c62 0x180e351863a8be3)))) (q (q (q (w 0x19ca2fac6a30be9 0x1a942d846158d4a 0x17a635285e88b63 0x19d218cc6a50631) (w 0x1a6c2d946178d36 0x17ae34d85ea8b67 0x17b2001c68b0005 0x19842e345ed8d16)) (q (w 0x18c633086428b8f 0x18da2dbc6610b6d 0x188c2fd46358cc2 0x180631186008bf7) (w 0x12ea2dcc6230b71 0xc4c25c44bb8626 0x12ee26384ba8973 0x130a25cc4c70971))) (q (q (w 0x10342ab44c3899e 0x166e26a859a8aaf 0x1922311c02f12e9 0x2f453346379296) (w 0x190605287588c77 0x162a321c27911ad 0x19b615286618c42 0x1402338c2bf05ed)) (q (w 0x16f429e46738542 0x16dc309467585f2 0x102c4ff468b848a 0x157420685608d37) (w 0x1a8e4a881008d43 0x196422546a58742 0x163c4c58a1c8d57 0x1d944b184b706be))))) (q (q (q (q (w 0x116c23884850d36 0x2a8246bc7750a26 0x12d435d8121029a 0xec41de87210dba) (w 0x19343ac839b014a 0x287434286830c5e 0x16843ba85a50ee2 0x16a4554875d0ede)) (q (w 0x30c160866c92eb 0x2844052875b0e42 0x156c12085630eb2 0xc9c4ba84b70d42) (w 0xd7c3b18425084e 0x1dd42898a190eca 0x16943b8876111ae 0xc942d085a90eba))) (q (q (w 0x19b6558876f0ed6 0x19b446bc43d0ec5 0x19b63b58325150a 0x2aba4bac2cb0b75) (w 0x1db43368a8511ae 0x1122336c76b064a 0x119c05e858f120a 0x190439048d7858e)) (q (w 0x139c483464190be 0xa5417b49ff89d2 0x2a162338a2294cf 0x2232547c3eb151d) (w 0xe6c27e8327096e 0x14f4346894512fe 0x2a861d883db108a 0x29bc4bf84b709f9)))) (q (q (q (w 0x170c2c783eb0d4e 0x1dac22d848912c6 0x288a557c5870642 0x1c044b184670ae2) (w 0xef434845718b0e 0x1b7435d8845052a 0x1a4608a875d029a 0x51c317884505f1)) (q (w 0x119c2c787210d62 0x1a4438089630ae2 0x2a8455784b5022a 0x16943ae87710a26) (w 0x1db43b5835f0b52 0x161c558876f0cda 0x1a4619889528ae3 0x15c43b083c90ec6))) (q (q (w 0x157a2b8c66d0eda 0x12dc2b04aa18ae6 0x3cc138809a955f 0x162a55cc0ef156f) (w 0x4b450d4abb8b5e 0x1ac431786dd052a 0x1d7423382cd0b1e 0x24243b04abd8b52)) (q (w 0x290255fc35b06be 0x162c25b87590ac6 0x189c4bf8919143a 0x2b0628982f70c4a) (w 0xae4561c24d1255 0x2b063b78ac1158b 0x232c003809f0d15 0x246407f8101054a)))))))) (q (q (q (q (q (q (q (w 0x1894313884d10f2 0x1d6c06182c105ee 0x1d7c09087591582 0xa543b885130e82) (w 0x2ae2345c76f157e 0x12a425883210082 0x1a2c3904ac18192 0x1c043b186dd1582)) (q (w 0x16a4257875d157a 0x144c2b8866d0eda 0x15c6558876f0ee2 0x15c2345c3eb0abd) (w 0x1a8c1ce45718b4a 0x1a8a55ec04d0d47 0x2aba560c04d077a 0x1dd2557c24107d6))) (q (q (w 0x222a2b8c5710b42 0x144c46b488b8482 0x2b264dd84fc958f 0x1c0416080d30eb5) (w 0x1c82565ca1b05ee 0x4b40908701019a 0x18bc36e82951596 0xd6c25b84fd0d0a)) (q (w 0xfd4507845114de 0x1dd43b885130ec6 0x16a42d085a50eba 0xc84558876f0ed6) (w 0x19b42b8876508e6 0x15c631782f688e7 0x111a336caa905ed 0x11cc3b94acb8cba)))) (q (q (q (w 0x2b265648648959b 0x2b3e289835f0b85 0xbda568c64b0741 0x2b5607f8ad3909e) (w 0x1b7253aca7505f5 0x77c2974ad7826e 0x10a256dc50f15b3 0x18d43444add813a)) (q (w 0xc422a46898a3a 0x146c28c890695bf 0x2b8648c858a8a37 0x18ea571c5130a71) (w 0x115a572c65f0b82 0x109a573c35b016a 0x16f429f4ae987d6 0x119c2234aeb85f6))) (q (q (w 0x211453a4aed8172 0x53408a814f0eba 0x1196232863494eb 0x1954194831707d9) (w 0x2c04585b90c7e 0x2bbe42384450892 0x2432578c76b02e5 0x19441f64af3826a)) (q (w 0x2bd61af84448ca3 0x211c57bc00b0651 0x18fa57cc3b9073a 0xc9257dc00b0b72) (w 0x193a57ec48d091e 0x22c2dc4aff8c5e 0x1124580c00b0c7e 0x195c57c8847088a))))) (q (q (q (q (w 0x29a43b784e706be 0x1d043af851107e6 0xc842204b038772 0x2be425d8ac8960b) (w 0xc6431a863d0cee 0x2be609d82f69593 0x111419383eb0849 0xfe42124b07908e)) (q (w 0xcbc27684dc9613 0x12f419784dc9617 0x2c3e1af876e961b 0xfcc585c4bd1615) (w 0xe7457b839a9623 0x11244238b0115ef 0x1dbc1af8657088a 0xce419784e510da))) (q (q (w 0x1d7c2888b0314d2 0x2c063b683b90e82 0x1dbc1af8aef0cad 0x251447d8b01154a) (w 0x127c3b186630eda 0x1dcc3a0875f0772 0x169c52d4aef94b2 0x2c0e5888aa49603)) (q (w 0x1282588c5650b11 0xc5c57b4b139602 0x16c4329863d07da 0x1114005808b0006) (w 0x23ec1cd839d0892 0xc5e24f8663128a 0x140c15c88a10eb5 0x1dd425b858d0582)))) (q (q (q (w 0x169c2cf8a6f0eba 0x198c332897f1232 0x19441fd83ff1626 0x111405a808b07d6) (w 0x1d7c3b4876b0892 0x1dcc581876f06be 0x2c04250866311f6 0xd7c18b83b50766)) (q (w 0x1d8c3b68b030ede 0x1d7c52c8aef0ee2 0x141a18bc7730e82 0x2c341f94741897a) (w 0x18f457b835f0ede 0x14e427284e70632 0x1db43af87690a22 0x296e2d18a5a9143))) (q (q (w 0x228457b8aa5161d 0x18f43b883b90eda 0x22863af87690632 0x2bbe2b583f10ab5) (w 0xc5c230859f0ee9 0x21b43468a869607 0x2b2457b876f128a 0x18f41dc876d0ee6)) (q (w 0xc663af87690632 0x924543c56d0ab9 0x149c2788af1161b 0xd7c3b784bd10da) (w 0x1dcc19c832f0632 0x129218cc5110eda 0x14e434a88ef14b6 0x1dbc1af8ac909ce)))))) (q (q (q (q (q (w 0x1da4288831907e6 0x117422f87730ebe 0x296418b84610eea 0x1dc41dc87590ec6) (w 0x25cc45043199606 0x12943318669128a 0x1dc41dc833914b6 0x1d7415c866c8ed3)) (q (w 0x22862a98a8a8cdb 0x2234336859d0ad6 0x1dbc1af8a47064e 0x1294337862f154a) (w 0xc643b485a314b6 0x1db458187710772 0x11743ba8a590ec6 0xc5c22d845f08c2))) (q (q (w 0xc5e24e876b0ee6 0xc66290836b0a0d 0x28623b4c3470881 0x116c3b98ac987ea) (w 0xc5c3b287631607 0xe141bd84fc961f 0xe16197842486f7 0x2c4e2c688e70941)) (q (w 0xb044b18a250eb5 0x199448c858d0572 0x169c580875d0942 0x1282512c58707ea) (w 0x19ba58ac2f711e2 0x12842b8c2c10ae2 0x1d6c2d38b010eba 0x158c2bc855f049a)))) (q (q (q (w 0x1dcc1fa8759144a 0x29c418e8ab0944b 0x29fc29c4b018ed6 0x2464580876f0a26) (w 0x127c334866512e6 0x161c51287710772 0x1dcc1fa876d161e 0x289618b87650ec6)) (q (w 0x2d43ad803313e5 0x48c07f8a2d141a 0x27405286dd0e42 0x120419787010856) (w 0x19bc2f38a19122e 0x167c3b883b9093e 0x1dcc1fa8a250eea 0x1dac3b1876d0eb2))) (q (q (w 0xc5e58783170eca 0xc5a512c0d11395 0xc6c297431794b2 0x1d0428783f303be) (w 0xd2426f4a7f897a 0x23245364b0189c6 0xafc5794a6d8ae6 0x2c3e139857295e7)) (q (w 0xad258bc8f701fd 0x2d44884b19819e 0x231a58dc4550abe 0x2a4a58ec21d0526) (w 0x1d7436e870112c6 0x21b4289876e92c7 0xd14422876d0a7a 0x11cc1d883dd069e))))) (q (q (q (q (w 0xa4c10e82f49527 0x16342b385650a36 0x29d44b14b1f8b1e 0xb440dd82b492c7) (w 0x2c8628c853894eb 0x2c2618e832f1611 0x2aa43178ad705f5 0xf7434b86bb108a)) (q (w 0x2a4e239875d1526 0x40c380804d0d51 0x274052872115da 0xcbc212842907d6) (w 0x213447d876d0eb2 0x12d408a89630c4a 0x16943b287711526 0x11cc21f87751592))) (q (q (w 0xc5c3b387630ee6 0x2104197876c8d53 0x1d6a4b1c473087e 0xd6c0188a13149e) (w 0x2b143ad4a7f94fe 0xd7c2898a130b86 0x1c840908a7f0ede 0xfac04e80a50dba)) (q (w 0x1d6419784250852 0x1dc44b187650eda 0x10fc3ae87750b4a 0x1d9c3b1877308e6) (w 0x16a4354845b062e 0x9fa354c3170ece 0x16843544963849a 0xc9218bc3170ece)))) (q (q (q (w 0x2b62354c47f08f6 0x29fe283850f0726 0x17ae2f585fd0365 0x1b7402c81390d75) (w 0x17f608a8721021e 0xe7435dc6470a79 0x128c473858e9527 0x137a554c46d058e)) (q (w 0x98c1284ac58302 0x2ad256bc287050a 0x2ad60898429008e 0x2aa256cc5210a0d) (w 0xe344244b238a22 0xb0417b48498822 0x2c9e16082f8964b 0x13721b5c36b1479))) (q (q (w 0xc745664a3d89ca 0x2ca647f8446959b 0xb9617282e715e1 0x1632173c2c11219) (w 0x6ec158485590aa 0x23c42524af1849a 0x251447d8b069657 0x1292596c663160f)) (q (w 0xe341924b2f91de 0x2cce12682b29663 0x291259ac3b915c5 0x3f42234b37849a) (w 0x2cee2f885b49673 0xcc426e4b3d8972 0x48c52685fc967f 0x293620488868bfb))))))) (q (q (q (q (q (q (w 0x221a5a0c5fd0db9 0x24225a1c417081a 0x27ec29e4b45912e 0x2d263548456968f) (w 0x4125a5c3751211 0x21842874b4d8186 0x10445264b4f86ea 0xc5c3488760949b)) (q (w 0x2b661b38ad896a3 0x152c5a9c34f1119 0x2d5618e84928a97 0x16ea5a0cb410941) (w 0xbec5abc219043a 0x2d6e12a861096b3 0x11125aec35b0755 0x275a547ca1d151e))) (q (q (w 0xec455f4b5f8712 0x2d4c5a84abf94d2 0xcc43b584bd10da 0x2a3a5a8c3170ec2) (w 0x16242b18575157e 0x199447d897f1232 0x1dbc5a085130cc6 0x1dcc3ba877116a2)) (q (w 0x17f4506476f8ece 0x29436e83730e42 0x1d6404e83170ec2 0x1d941fa8a31141b) (w 0x1dcc3b3876f151f 0x1db43b183170ec2 0x217c51d855e8edf 0x1b74390856b0bfa)))) (q (q (q (w 0xd3404e80a51516 0xcc43b38aad1462 0xbec2be8aaa9477 0x1d741d7805d108a) (w 0x11142d18a5b06b6 0x25cc3488a3b07d6 0x19a431785e711f6 0x1dcc3b3866f0cc6)) (q (w 0x1d6418b87610662 0x2aac52d84a09557 0x1dc43b38a8f0ece 0xc5c3b087730ede) (w 0x217a3b7c76d0ec6 0xdd41d54a8f8bce 0x93444189f09557 0x218e1b388629107))) (q (q (w 0x1dbe3b38a590edd 0x268a55fc367074d 0x154c59f49a38796 0xf444ed4b41955a) (w 0x2196432866e93b7 0xc5c3b086910ed9 0x28c404e864096a3 0x2d4e12687588c83)) (q (w 0x1d6c3208a0d0ec9 0x157c25f8a3116a6 0x104c2f385fd0ab6 0x2ac433786dd07e2) (w 0xf2c1e8849f064a 0x1d9c3b58b510762 0xc5c3b0876f0ee6 0x268a1e5c763085a))))) (q (q (q (q (w 0xf46556869107e2 0xcac4a945fd8ed6 0x1d842fe876c8c83 0x1dcc1e58763062e) (w 0xe244f343cb8ede 0x1d6e120855c8bfb 0x1dbe29c89fb0949 0x1dd42308b030ec9)) (q (w 0x279e3b187670796 0xfe2506c3d31089 0xd4c4464ab18812 0x6440c04b0389ba) (w 0xe3c1c5890896a3 0x156445b82e50b3a 0xc6c190888d1516 0xb96198859f0ed6))) (q (q (w 0x14441928a0d0a79 0x19b451d859d07e2 0x19a431785e712e6 0x1a441d884a50cde) (w 0x1c0422d876b05ca 0x1d9c1e5876508c6 0x1d843b987710b46 0xb964f3859f062e)) (q (w 0x2d02336c8a11119 0x19b4348834d069e 0xcc43b582e50ad6 0x1d844f387730b3e) (w 0x1d9c52c8759062e 0x2922172c76d0ec6 0x116c564466d8762 0x1d8c17287730796)))) (q (q (q (w 0xf2e4fd853e85cb 0x1d9c1728a5b13cd 0x11cc320876285cb 0x1d8456683cf0ee6) (w 0xb96172876b062e 0x210218bc8ff054d 0x90413f47618656 0xf1c5a384968ecf)) (q (w 0x11b40998b128ed7 0x1dc61e584a48edb 0x22862b385650a35 0x14fa45bc0bd088d) (w 0x12f444648ff89ca 0x15cc0b6852e93cf 0x3240874a0d8b22 0x296609d86de9477))) (q (q (w 0x167c381846d0f21 0xee435e878d027e 0xad43bb4a5b8776 0x23ac1014a8b8572) (w 0x2b2610482150eb2 0x2b3628585470405 0x1dfa173c46105cd 0x219425248819102)) (q (w 0x1b7c1d88865852a 0x2d063bf87890d22 0x2d1e35e83d90d21 0x1d64109877f0f12) (w 0x82456482030f1a 0xeba5a0c0331682 0x2d060338b411102 0x2d4e17d857d0a7d)))))) (q (q (q (q (q (w 0x299a5b0c45b0b19 0x1ddc38186df057e 0x1af408781bf027e 0x884015802f0eb2) (w 0x25cc5a98ac9042a 0x129433786690c5e 0x2d8e5a0877d0772 0xeec52d89930d79)) (q (w 0x2d043be84a50942 0xbdc2bc858c94b7 0x167c31789190f22 0x12843c6866f0cca) (w 0x3543bb82bf16c6 0x1c0c06b878108c6 0x10e436f4b658192 0x17ca5b2cb6516cf))) (q (q (w 0x6340e883830806 0x1e2a0e8c0e101be 0x100e28885130a16 0x17ce17c8b271515) (w 0x14f41ce835b0805 0x7ca545c9730c96 0x18bc30785f3034e 0x1e342d387788be7)) (q (w 0x1e025b4c2170426 0x2dae22d846108ae 0x298a5b6c1370dbd 0x22bc36f4a6388da) (w 0x100c1de853c915f 0x2dbe033802d0efa 0x2dbc34b8b6d0be5 0xa44fb86bd0056)))) (q (q (q (w 0x1de43c8878d042a 0x11c2d485a10b4a 0x19bc5b584a296db 0x2d8a2f9ca590be6) (w 0x2d8e2cf878d16ce 0x11c52c85f30f22 0xeec5b48029005a 0x2db43c180670efa)) (q (w 0x22ba5b5c0590d7a 0x1e34545866916ce 0x1de42d185a70f22 0x1df45b483bb16d6) (w 0x164033802b0d7a 0x22be5b68783008e 0x10ac21683271539 0x22bc4754a8b884e))) (q (q (w 0x11844798b26915f 0x1c0c066878091d7 0x1d640178202819b 0x1b7a5b5c20916d2) (w 0x1abc47784a1025e 0xb1c201858e96db 0x2db42d1879116df 0x2bcc3bc85a70f1a)) (q (w 0x1de452c8b6496db 0x118c5b38b6c94b3 0x1e0406487030062 0x354017877701ae) (w 0x2dc625e850e96db 0x18bc593812d0dbd 0x119c201858f0d62 0x1de43c8895d0f1a))))) (q (q (q (q (w 0x1e0c2d485a10b4a 0x1ddc381878116da 0x324017803101ae 0x16843c84b6d81aa) (w 0x118c233878316e7 0x1e340178ac896eb 0x2b262d485a50ef2 0x1e25bbcb67093d)) (q (w 0x28ec3814b798046 0x163a5bdc8af08c6 0x2dbc3c64b7d858e 0x29642d185a70f22) (w 0x35401780310eee 0x199448c8a3b0e06 0x8245bc83b116ee 0x2b243c18b7b115e))) (q (q (w 0x35c3c04107820e 0x41e35e8b6d020e 0x1e0c0a28b650ef1 0x44408a86bd117e) (w 0x332083c8af020e 0x146a066c46d08c2 0x2daa28dc4e709d2 0x1e3a52cc107115e)) (q (w 0x14f428887890e82 0x25cc52c89cd0f16 0x1e04224835b0cd2 0x198c47d80b501ae) (w 0x169c3c683c70946 0x168c3c880cd020e 0x2c9a066cb650ef2 0xc43bb840314be)))) (q (q (q (w 0x1e3411080d5005e 0x1e045ba81070b4a 0x16a43bc82cd01ae 0x3343c185a10f22) (w 0x1e0a066c0c90e06 0x4e43bc84038b52 0x41c06686df026e 0xc9c4f38788819b)) (q (w 0x1e2c19c80170686 0x144c450878f0a36 0x1db42c785650ace 0x1e143a1877b0f0e) (w 0x5433289190cce 0xf1c253866f0baa 0x1c0c23685a70f1a 0x1b7c2d187910282))) (q (q (w 0x2d9c0a286bd013a 0x45408985a90f06 0x5645780cd021e 0x1e2c3ac8b691399) (w 0x5e15a81c5037e 0x5c3bb82c70029 0x129c33489730606 0x1af42d3878d078e)) (q (w 0x504381846d028a 0x4545b385a30f22 0x1e0c45780cd021e 0x14642c740158b52) (w 0x71415b401788de 0x9042dc82430eee 0x24c05585ef0026 0x14f429f85810a36))))))))) (q (q (q (q (q (q (q (q (w 0x25421d84330c72 0x1dec4e6878b002e 0x246404e87850e86 0x25cc31485d10c4e) (w 0x1b7c14a82fd0c56 0x1af42d2878d0442 0x1e441668115028e 0x1c0c00a87790b42)) (q (w 0x334089810f0286 0x22041d64013915e 0x1af400983bd0efa 0x16940a384b30f1a) (w 0x4e45780cd021e 0x43c08a8b671681 0x543bc88af019a 0x1b7a00bc0130f06))) (q (q (w 0x296c337862f14ce 0x22bc087811516ce 0x1de406680130f06 0x16f44e64093802a) (w 0x43c08a8b62812b 0x543bc88af019a 0x17ca055c0130f06 0xeec3ac8b69009e)) (q (w 0xad435e8033037e 0xb043818777027e 0xae40558791059a 0x1e0c00b877d0126) (w 0x43c00a87790026 0x1612009c8af019a 0x22430840158992 0x24e03483aa802f)))) (q (q (q (w 0x2ae21c82951629 0x5ca066c60503e5 0x16e2083c2db05ae 0xb2417b4243817e) (w 0x16321a1c28d05fb 0x97616482f704ba 0x10ce105820f0b69 0x10ee16088d9164d)) (q (w 0xc92060c0c10b6d 0x2bca237c489090a 0xa2c17b44c988c6 0x83c0b245198576) (w 0x99415b451b8416 0x5ca2f9c2b50bdf 0xa4c2dd476d8f0e 0x22be0fe8b509143))) (q (q (w 0x156a51ec4b71479 0x80a52cc4130812 0x84c4754a5b8466 0x12f452c4a67827a) (w 0x2bce03483ae9593 0x6164db8185040d 0x8124e8c41113a1 0x5ec26f4b418466)) (q (w 0x2d8e22d84a096a3 0x2d9625088fd0889 0xe725b4c24b0561 0x66c50f4947928e) (w 0x28ba5b5c07500f2 0x2db603e81a306ae 0x2b6e3a084bd15b5 0x8022c0c5810b11))))) (q (q (q (q (w 0x2f44c04b6f82f6 0x2de605c810096eb 0x270a5bdc1330df9 0x188616389810c42) (w 0xebc424802908a5 0x26fa229c373074e 0xbe24dfc9cd035e 0x9941764b7f91b2)) (q (w 0x10a25c1c1e11703 0x102c5984ab19562 0x552598c45908ae 0x9a412742318462) (w 0x81a5c2c5610ab6 0x223c1d64b87805e 0x2e2628b858a911f 0x15825c5c3f50ac1))) (q (q (w 0x2e361fa855b04d2 0x15825c7c1cd1329 0x2e361fa8b8d049e 0x2561108095164d) (w 0x1e625c8c17f0509 0x2e4e15c82c10566 0x137427181970301 0x2e5e09d86ea972b)) (q (w 0xbe25ccc1af03e1 0x1b2a5cdc2bf0262 0x854109881307b2 0x2e7e33f8500973b) (w 0x138a5d0c35309c1 0xd145984ba38662 0x43a598c3af0756 0xcbc1924ba581ae)))) (q (q (q (w 0x27344fd84a6974f 0x27ee288850a894f 0xfa255dcabb0a75 0x2cfc40d4ba9871a) (w 0x28c25d5c4cf09a2 0x223e19889cf111e 0x2eb6204841d1121 0xeaa302c60503e1)) (q (w 0xd6c2814baf86d2 0x2ece19884e09763 0x14ba5dac2c70e31 0x11042144bb783ce) (w 0x2eee272853a9773 0x26625dec32f0851 0x233c3204bbf8572 0xa8c0ba87668c83))) (q (q (w 0x1d9e30785c103e2 0x278a5e0c32d1741 0x7ac0b949e382ea 0x16c42fb81769787) (w 0x2ec04880de978b 0x14241c5850e8123 0x13c02b86b88177 0x1cac02586c4978f)) (q (w 0xef429f4bc7978e 0x1dbe1dc876e9793 0x251e1dc89470949 0x1ed439381270d81) (w 0x1cac05b870a9797 0x2dc38c4bcd8f2e 0x12825e7c7a70e76 0x148c2844bd188da)))))) (q (q (q (q (q (w 0x2f561dc839c97a7 0x2ec2848bb70569 0x1ebc02b8726976f 0x144435d884697af) (w 0xee4287850906b6 0x2f6641381728d77 0x2f6e114822302e5 0xe725eec7a102e5)) (q (w 0x80a31bc4490c6e 0x2f8615a8bdf8052 0x2f8e39a8173036a 0x5ca5f2c73502e5) (w 0x1a844644be78f6e 0x2c041994be98aba 0x2fb625e84e297d7 0xac25f7c4bd09bd))) (q (q (w 0x64c1004bf184d6 0x102c1fb4bf38332 0x2fde293850897eb 0x2fe60da89b50569) (w 0x7fa5f8c26317e1 0x1f920ffc1990326 0x1c725fdc3bb078e 0x1b5a5fec46108c6)) (q (w 0x10e43754bff8872 0x300e4a2839c9803 0x30162dd86790975 0xe72603c35f0735) (w 0x2b4432d4c0986be 0x2a32568c445064e 0x2a3618d832107f2 0x2ff4387846d1015)))) (q (q (q (w 0x43c01582b497fb 0xb44e54c0b81aa 0x1a2e2b1868a981b 0x303e18d831d0931) (w 0x1ce24bbcbfd12ed 0x4e43b54c118a26 0x29c2134c138872 0x6fc02d8202982b)) (q (w 0x30664dd8a1c982f 0x306e1ed83dd0649 0xe3c1a7854307c1 0x59c0b68be28a87) (w 0x115a5f1c1e703ca 0xc6c1f34c1d81a2 0x10e436c43e587ca 0x307e01782b287cf))) (q (q (w 0x812610c3b90945 0x6640c98bf30056 0x2ca605e8b289847 0x1cba612c13b0db1) (w 0xd7c2244c2786be 0x30ae06984549853 0x684616c35309ed 0x5dc0b08244985f)) (q (w 0x2242db85f90c26 0x7cc15182a70012 0x1894437887903e2 0x13fa0b0c1af05ea) (w 0x11843974c31835e 0x1bf409786d89867 0xd4c1a3886c986b 0x30e60be824e986f))))) (q (q (q (q (w 0x77c0e28a6b17c9 0x12f43a0850f15b6 0x79c07a86fc94d7 0x144429788d703d2) (w 0x13dc5624c3b8e7e 0x30fe198872c987b 0xfda620c1a10509 0x16445374c4386ee)) (q (w 0xc741978c430ab6 0x12f401985090e6a 0x2f8c1268ac49887 0x2f4c27b8c3b0e4a) (w 0x1a8434d850917ca 0x12f439a80bb064a 0x137c0be87229877 0x30ec0b3852f09de))) (q (q (w 0x2bbc2ad856f0836 0x1cbc018833307e2 0x2ec621832506ee 0x1cd41ad80330a12) (w 0x29aa277cc3f097a 0xfc4577855b0ade 0x15be25e83210d42 0x924535cbe90501)) (q (w 0x30ee0b484f7158a 0x93c0be8c4109bd 0x30ec2b98be50aba 0x14842928a6f0846) (w 0x714199856f064a 0x77c61f87350386 0x12f4277850f0e82 0x15be2d2873089df)))) (q (q (q (w 0x13be277832f0e59 0xc9261dc285049d 0x2b6a61fc52109da 0x15b461f84f70636) (w 0x2f94124855d0d42 0x70c0de8741172a 0x138c0cb87350066 0x3106277886d097a)) (q (w 0x310e2ae86a10ae5 0x1574622c2490e45 0x65c2938be50ada 0x1424277886d09c6) (w 0x93a2b6c4bd1882 0x2f8e0b6817f17c6 0x1ae45e38217130d 0x13944d5837500ee))) (q (q (w 0x13bc271817510da 0x310428485110a1e 0x15745f18721097a 0xc741a783570ae6) (w 0x21b4271819709ee 0x7940b6873b09de 0x15b405d852f03d2 0x15b625e8c410a12)) (q (w 0x30fc5f28c450d41 0x65c39a856d17a6 0x1424277886d09c6 0xeaa277c4bd1882) (w 0x18c1d5456d86e2 0xd3c27b472187ae 0x221644287ec930f 0xf8e18e832107c5))))))) (q (q (q (q (q (q (w 0x28025f1c35f1071 0x230a620c4250692 0xac1004c4580ca 0x946128827e988f) (w 0x312617182e117c9 0x812469c1c311a5 0x13bc39e4c47988e 0x230a626c7371897)) (q (w 0x1944b44c4f81aa 0x31460df82b492d3 0x314e22d845512ed 0x22ec35c813d0e61) (w 0x1e341dc877c9177 0x315e02b877c98ab 0x274262cc3b90949 0x134427a49d1887e))) (q (q (w 0x22ee45d8bca89eb 0x30fa311c4cf0c45 0x259c5374bcb89a6 0x1946188865094df) (w 0x21b2055c13b0155 0x7544834c3f8666 0x316e47784a083ab 0x31763f483bb0da9)) (q (w 0xa6c62fc29902e5 0x318e1af88d698c3 0xa02632c4d3154d 0xcd42144c6784ca) (w 0x31ae097870698d3 0x13da636c02f17bd 0x255a637c4df1602 0x28ea638c4e5064e)))) (q (q (q (w 0x1944ea4c7380ca 0x1b2c1de87da93ab 0x22fe02f88be98eb 0x14ba63bc1390db1) (w 0x138a63cc5090176 0xdd444e4beb97d6 0x130c2ac845898f7 0x31fe289876a98fb)) (q (w 0x140a640c35f0895 0x3240aa4c8386be 0x2bb4482858c990b 0xb441678172990f) (w 0xb3c60f896e9913 0x322e1268be8983f 0x3236621817d097d 0x2782647c24d12c6))) (q (q (w 0x6444b14c918912 0x133c6304c93966e 0x3256267817298c3 0x1f9a64bc24702e5) (w 0xad264cc6d3077a 0xfd42ad4c9b8062 0x327e05085b8993b 0x2a7a650c3750a1d)) (q (w 0x16bc4e64ca386ee 0x93415845af9386 0x10ac1a389d6994b 0xa44da49d7884e) (w 0x31e2653c2b1056e 0x7942844ca985a2 0x85c35c4cab98f2 0x32be0ce8c6e995b))))) (q (q (q (q (w 0x325a658c17f04fd 0x32ce140828502fa 0x2faa65ac5a90e61 0x5f439b4cb782fa) (w 0x32e616882cf17ca 0x1a2e223868b0b19 0x2f9414d8cb904fd 0x1cf265cc2d1059e)) (q (w 0x2dba65cccb9049a 0x13bc39c4cbb8452 0x32e43914cbd8e7a 0x32fe0528b909973) (w 0x33065f88bf31929 0x272a359c6b31481 0xbd2661c02f0066 0x1bc40b94cc591ba))) (q (q (w 0x332640f8172998f 0xa6c665cc951885 0x333e3ef8172999b 0x22c4668c0b70e1d) (w 0x2e7c45c4cd38202 0x2dc38b4b9f835e 0x186c15182a5035e 0x26ca66accd30bbe)) (q (w 0xd7c3fe49b3835e 0x30c6684cd78fb6 0x33661af8a1299a3 0x1e2a66dc04f0fcd) (w 0x128a66ec777035e 0x4bc35a4cdf88c6 0x30c37e41338266 0x2e43824ce1817a)))) (q (q (q (w 0x1e2c604877c99c7 0x47c09186ca99cb 0x7cc45588b099cf 0x33ae406817299d3) (w 0x5ca498c93103e5 0x23d41ce4ced9036 0x12c67448f583e6 0x283c4eb845499d3)) (q (w 0xd4c4204cef87ea 0xd344204cf18692 0xdcc6204cf3868a 0x2d7c34d884109ae) (w 0x283c4e58cf1064a 0x21da26bc3f508aa 0xe82507cc2100ae 0x92c5434c4180ae))) (q (q (w 0x6ee0dd8bf6950f 0x1bb25fbc21505f1 0x151c6554cf18242 0x6cc1514cab8a12) (w 0xe561ca852e99eb 0x237a67bc0570fb5 0x1142484cf980ae 0x259267dc0f101da)) (q (w 0x2f0a67ec2130096 0x1ef25e1c02b0042 0x231a422c9c1108a 0x66411d4a5f94be) (w 0x33fe2898c308477 0x340637981210e6d 0x340e15882770401 0x341616881b91949)))))) (q (q (q (q (q (w 0x321e1668467190d 0x2792683c24d0abd 0xc5c22449e582da 0x342e48882869a13) (w 0x343615d828d02c1 0x343e0f481e500f1 0x1ba43f6888510c9 0x30c025810090cb)) (q (w 0x33a60d78ce89a23 0x69c27d850f0fe9 0x290a27dc35b096e 0x159c59e4a4380b2) (w 0x16342c781d3167b 0x344e234863483a7 0x25d268ac29515f1 0x345437449758592))) (q (q (w 0x14ec1df81d49a2f 0xefc59041d58a7e 0x32ac0f38be09643 0x34660e0850918f2) (w 0x14ec68dc511154d 0x1fac521870c9a3b 0x1e62521c46108da 0x164c4954d1f849a)) (q (w 0x348e520824d1a43 0xbc5134d258efe 0x34a64c88b269a4f 0x34ae23584690c71) (w 0x31e23adc5630eb5 0x33d415181c9034e 0x34b64ce88c699eb 0x1594273837f0c69)))) (q (q (q (w 0x162c2c7853b0a7a 0x24644b98aa70a22 0x9fa697c6270c56 0x33d40bf824117d2) (w 0x1fd43f984b70ec6 0x33d625c86790c02 0x12dc3f787c51a5d 0x1fdc25c86770fea)) (q (w 0x1d9c3584d318b4a 0x34c46964d338b16 0x289a696c7990582 0x29041268c43038a) (w 0x1dfc3fc8d2d1a63 0x34b63fa8587096e 0x344a529c43514a5 0x92448d4d1388d6))) (q (q (w 0x8141d28bea9a6b 0x15042a684e30a0e 0x16ac3bf88e102fe 0x161c3f984b70ec6) (w 0x61c48d43a58fea 0x69c0d48bd3167a 0x157412082490546 0x12dc3a487ef0ac6)) (q (w 0x346c2c54b3d8fea 0x16ac3bf8b3d1a37 0x21e448c83a50ff2 0x161c25b86250c4e) (w 0xb0469487990fea 0x34b43f682ef0f32 0x1dfc69887f8967b 0x161c25b8b3d1a53))))) (q (q (q (q (w 0x345c3f64b3d8fea 0x34b610a87f70b4a 0xe943bf85a519e9 0x1fe431288790b0e) (w 0x232c235851c874b 0x1fdc2d287ed03a6 0x854107820b0866 0x1d243f782c1074a)) (q (w 0x185c34385f105de 0x189c48c8b3d0972 0xe960bf8c4683a7 0x34b43b144b98fe6) (w 0xb040e9877f0972 0x2cf41048d290f32 0x74e2c384b70fea 0x301228ec6770975))) (q (q (w 0x5fc65746178ace 0xbea343c3a511c2 0x240bb499d933a 0x1dfa59ec1f103e6) (w 0x1fcc25b8caf8d0e 0xa242bc8d3299eb 0x8540d7877f02c2 0x1e641608cf50ec6)) (q (w 0x1fdc28987490f8a 0x9cc4954cf583a6 0x29041268c4304e7 0x33d43bf87f91a5b) (w 0x12e267ac587096e 0x1fcc25b88e10a9a 0x16ec3588b889a67 0xa242bc82930ece)))) (q (q (q (w 0x6bc1608d0d02c2 0x163408a8a429713 0x1cb431286a705ee 0x90415188db10f2) (w 0xa342b386c71886 0x2e24219821304a6 0x1fbc3e282c1035e 0x1fb40e984b70e92)) (q (w 0x12ec2f886790b4a 0x1dfc3fc8d330ec6 0x1e620e9c58719ea 0x1dfc3fc81d31a5a) (w 0x1a1a0e9c4b70b0e 0x167c3f988db896e 0xa8c0d38ca09487 0x345a5c4c55d0482))) (q (q (w 0x61c6374cf58c4a 0x2e243eb4d2d82ea 0xc9c2dd86bb0576 0x2cf427181a70352) (w 0x92448d818702fa 0x2a9429385910aba 0x1d243f7886f10f2 0x16843f687f3096e)) (q (w 0x290c3b182150ff2 0x17ec2cf87f70efe 0x74c3fd84bb0cf2 0xaec45041a98f32) (w 0x85417c88a7057a 0x7c46968b3c8d77 0x21bc0d487f5035e 0x1fbc3cc86bb0c4a)))))))) (q (q (q (q (q (q (q (w 0x8543f984b70e92 0x1fdc3bf8a430ec6 0x12ec33c85fb0b3e 0x1fec2d087ed1322) (w 0x1dfc3fc8d2303a6 0x6a625b81d30ff6 0x1ac36381270e59 0x160424f41d380c6)) (q (w 0x347235dcd130b03 0x1cb2450c4df09ca 0x2cf43b14a4380ae 0x67463c84b9034e) (w 0x137c6378167030e 0x169c2d187f3096e 0x12ec33c85fb0efe 0x290a696c1a90f62))) (q (q (w 0xdd401887d70226 0x31e40b68c4304fa 0x7d40d380470a1e 0x5d40bf876303e2) (w 0x168c3f984b71a5a 0x1ec43fc877f0b4e 0x15942c24a438352 0x2c841e18635085e)) (q (w 0x14cc2c44d2d8a7e 0x15ec2ba8d13093e 0x23bc3468d2d09ce 0x183443789190d3e) (w 0x1f1452186070c12 0x1fec2d487ed0fde 0x19dc2d387f70b46 0x14ce0d487b10976)))) (q (q (q (w 0x1e643b181af1679 0x6740d08c8f0972 0x137c6378169030e 0x169c2d187f3096e) (w 0x19e42fd87f90efe 0x1fd40d487b10976 0x25bc20685728bf7 0x6bc3cc8a411422)) (q (w 0x5fc3b181f1034e 0x1fcc25b85fb02ea 0x1ec43fc877f0b46 0x1622206c7f50352) (w 0xf0c2ba85fb9a26 0x246434689cd0a76 0x144c206860710de 0x1fb43f787c50fea))) (q (q (w 0x1fdc2d187fb0b52 0x1ec425d86770b4e 0x1a3468e440d8352 0x290c299886f0afa) (w 0x169c3fb84b7081a 0x1f5a206c1a90f62 0x7bc5ea87f51942 0xa8c0d384fb035e)) (q (w 0x90412687990586 0x8342dd82531886 0x12e433c87630422 0x1fbc3bf87f90976) (w 0x16a43f684b70e92 0x169c3fb85a30ff6 0x103410481a90f62 0x344a27dc94510f2))))) (q (q (q (q (w 0x14d42c68585086a 0x9343cc88cb0586 0x185c2dd82531886 0x19e43b18211041a) (w 0x1fe425d84b90cee 0x1d243f787c50efe 0x1fec2d487ed096e 0x1ec42d387f70b46)) (q (w 0x1a7420682090352 0x1ba2108c4fb0d4e 0x1d8c10685bb051e 0x1dfc25d84b90cf2) (w 0x10341048211031a 0x6a43d885a70fee 0x329a0d4c7490fde 0x18bc4ce4211837e))) (q (q (w 0x1a1c3f9428f8d2e 0x15944ff42c38a62 0x162c465853b035a 0x24644b984ff06f6) (w 0x1894313862b12fe 0x144c16088c714be 0xb0e161877e86f7 0x5d427284df0fe5)) (q (w 0x232c6978164881b 0x25cc46686271232 0xc45db44b98c56 0x72425c879909f7) (w 0x7c40d3850f18f2 0x25cc3f988a102ea 0x1d243f787c50c56 0x12e62c387630a62)))) (q (q (q (w 0x14ce2be85791575 0x2a9c28884b905ea 0x161c69487990582 0xbd42be8d1c8973) (w 0x12e443786250d1a 0x1ec469487990582 0x12e63fa85870586 0x310a29ac1a71949)) (q (w 0x69c520824d144e 0x6a467f84ff0f32 0x1e62304c5130b0e 0xdec0f882b90a6a) (w 0x15d42be840d0b16 0x183c34686a70a76 0x1fe4304868512fe 0x6a43a487ef0f8a))) (q (q (w 0x144c16187630f62 0x228225cc77f0972 0x92448d817d051e 0x2a9429385910aba) (w 0x1fb44c887f30efe 0x1ec43fa87f90b42 0x2cf2147c4b90ff6 0x61c29ac5b50bea)) (q (w 0x7c428a817518de 0x14c40d78c311a1a 0x1e622c8c97f10de 0x1fcc3fc85911a46) (w 0x6a43a487ef0f8a 0xb0c3d8877f0ec6 0x164614784b90ff6 0x181c4dd83610a05)))))) (q (q (q (q (q (w 0x6bc31885f5167a 0x11743cc81650b6a 0x7542508d250a2a 0x15f42bf87f90a76) (w 0xa4c1df83c30772 0x229c2c182f9051a 0x1d243f787c51322 0x18942d087ed0352)) (q (w 0xa3c2c8868d0cc6 0xb0c3b184b90ff6 0x70c490428f8f62 0xd8603186c68587) (w 0x12e61d883c7075a 0xb345c980d30e19 0x164644487f88a2b 0x2192318c28f0fea))) (q (q (w 0xeb234ec7ed1322 0x5d426d81f5008e 0x246454488c690cb 0x273434b868f0c5e) (w 0x1292444c5130582 0x25cc477853f0af6 0x1dc2450c62b0c5a 0x228417d857d0afe)) (q (w 0x1fec2d087ed1322 0x14cc1bd48899112 0x1f141bdc2c10a26 0x14ce0d487490fde) (w 0xec425c832d066d 0x2d7219bc3b90fae 0x6bc45c8503008e 0xee43eb83370ec6)))) (q (q (q (w 0x1fec2d087ed0efe 0x1e6444483b10a66 0x2a2417a43378352 0x1a5c347862f1232) (w 0x162c47c82f48973 0x12e429d85750afa 0x69c3bf8ca50572 0x130c0d4851309fe)) (q (w 0x69c5d844b989f2 0x28dc4d083aa8a67 0xf1c3eb86c700ba 0x93434e83b10772) (w 0x1fec2d087ed0efe 0x130c25f83370972 0x21bc4bf863109f2 0x59219bc28f0f62))) (q (q (w 0xb2416587eb08ca 0x16242c5851506fe 0x15d427484e7049a 0x27341bd853b0f32) (w 0x1d243f787c50a26 0x154c4aa437b8352 0x117422d87eb0b3a 0x14ec0ea84a10a22)) (q (w 0xa4c2be857f0fae 0xf0c1dc82b904b2 0x26442c182f905f6 0xdec3fd85a10fda) (w 0x18c427c84c30efe 0x1894331868d0d4e 0x1fbc3e2828f066e 0x80a147c7b10e92))))) (q (q (q (q (w 0xdee4d583378386 0x1dfc3f985910d0d 0x8543b185310fea 0x32ba232c7b1051e) (w 0xa3c10a87630a62 0x244a25cc7f30f62 0xe943bf451580b6 0x82425c84bf0c63)) (q (w 0x1ec414782150ec6 0x80a147c46509f2 0x12e60e1846580d2 0xee41e383610fad) (w 0x13fc4bf868d139a 0x6a41008205034e 0x34d413f43618a26 0xd8418282290446))) (q (q (w 0x1a1c3fc85910fea 0x14c43bf87f302fe 0x168c3fd85a90fda 0x16e46954229851e) (w 0x16e431f832886c3 0x1b1c44284968d3b 0x16a43f681d300c6 0x2226638839e83a7)) (q (w 0x74c3eb83b9166a 0x25fc32688ef0d1a 0x1fd428984ff0d06 0x8142c881a7008e) (w 0x1dfc0bf86870402 0x16a43f685310352 0x82414785a30ff6 0x1ea0e9c7f30452)))) (q (q (q (w 0x22340a2854b06ae 0x15c193872d09ba 0x1fc45ea8847008e 0x8a62d487ed0a62) (w 0xb4c4e1846d0e19 0x2d3c3eb454b8572 0x144429e83b10772 0x25ec5a748a1954e)) (q (w 0x14a41ba8ada9227 0x32ac11449139226 0x69c363850f06b6 0x5d40fa81f1009e) (w 0x2a9448987d717d6 0x1a5c346860f128a 0x16a43f685311142 0x1fe43f981d30ec6))) (q (q (w 0x228614785a30b22 0x1f2489c913154d 0xd6c0f48a47022a 0xd141a58adb0a5e) (w 0x21b461f83270636 0x2a0a1a5c4e50af6 0xd6c56d831b09ee 0x292c34689450452)) (q (w 0x5f455385110696 0x244c3eb8beb0772 0x228410482170d8e 0x1fb42d185310b22) (w 0x1dfc0e987630b52 0x8a614787f90fe6 0x69c0d78ca50f31 0x10342c581f10572))))))) (q (q (q (q (q (q (w 0x183c289853b0aea 0x25fc353868d0d0a 0x1dfc11487f50c12 0x1fec0e987630ff2) (w 0x2c421a5c28f0b46 0x2c841e186351a26 0x1036353868d0a72 0x103429b84e70d75)) (q (w 0x347c621440d8d4e 0x10340b282531196 0x1a9c466834b041a 0x1a0c4bf88ef0d1a) (w 0x1d243f787c50c12 0x74c3b185a90fda 0x1fd428987f90efe 0xa3c2d187fb0452))) (q (q (w 0x162468985f88697 0x25fc30786a7167a 0x144c67f81af0d0a 0x32940ee8a2e8a6f) (w 0xc1c1828ccd065a 0x258c2708a7905fe 0x30620eec24d0b46 0x21941d3860706b6)) (q (w 0x93460f81dd09b6 0x1f5c36385370f32 0xee41e384e50aea 0x273429d83b10786) (w 0x6a43f787c5119a 0x74c3b185a90fda 0x144c3fc87f30efe 0x168c3fd82290fea)))) (q (q (q (w 0x32920eec34b051e 0x13fc3cc81a70a96 0x1a3c4bf891919fe 0x16a43f681a90d1a) (w 0xcb62d187fb0a26 0x1a9c20688cb02c9 0x33fc341897f11de 0xeb21a5c20d0a26)) (q (w 0xbfc495440d80ba 0x246a29bc24d12c6 0x307c29b817d1a0a 0x7741a58799049a) (w 0x1fd4289832d119a 0x1dfc3f987f90452 0x1fb43fd81d30ec6 0x1f1414785a90b46))) (q (q (w 0x74e0d487490fde 0x1fdc553854706f5 0x194422241dd83a6 0x3141c0842f086a) (w 0x10ec47582e708c2 0xd6c1b881a70fd6 0x1fbc28885070a12 0x189447d85a50fda)) (q (w 0x1ec42cf87fb164e 0x8a60e987f70b4e 0x24642c585631711 0x8a4312862710f2) (w 0x169c3d882c1164e 0x74c3fb859f0ff6 0x1ec42d287ed1322 0x8a60e987f70b4e))))) (q (q (q (q (w 0x128c1d880330125 0x1ec42d287ed1322 0x248c3f5428f8b4e 0x1fb4147845b08c2) (w 0x2d42cf87fb0b4a 0x1ec416081a7054e 0x1fdc2cf87fb0b4e 0x12e43fa428f83a6)) (q (w 0xa3c23242e78412 0x77625e81dc851f 0x1632196c0c91325 0x5ca1c0c90d0aee) (w 0xa8c0d38cb717a6 0x1fc42ae82410492 0x21e43f982290efe 0x1e6459387f90c4a))) (q (q (w 0x169c3d889911a52 0x167c3fd85a50fda 0x8a60e987f70b22 0x246411485631a35) (w 0x26443fd8b270c4e 0x169c3d885a50fda 0x1fd42c88d290f32 0x8a60e987f70b3e)) (q (w 0xce42a083711505 0x344c284850f0fd6 0x128428d81a708c2 0x21e447787630546) (w 0x904312862d03ba 0x159c2bb855d05ee 0x1fbc3e285630af2 0x26443f987fb0e92)))) (q (q (q (w 0x169c3d885a50fda 0x164469487990ff2 0x74c3fb859f0fea 0xf645a745098452) (w 0xb9c3b182130d8e 0x1fd42c885a70f62 0xb9e11481d30fee 0x7763fc81dd0fe5)) (q (w 0x2154357857f18b5 0x294c34445378b1a 0x18b448c88ef0b16 0x11ac2348d170c4e) (w 0x7743b1820b0a6e 0x8a428482e70fae 0x1fec3f787c50fea 0x16943f689910b3e))) (q (q (w 0x74c3fb85a70f62 0x15441b9809283bb 0x1e640e987f7051e 0xc9c1dd839a8453) (w 0x115c27086c706b6 0x311c068854d0466 0x1dfc0bf82290fae 0x11843f5845b0fe6)) (q (w 0x16943f6846d0e1a 0x74c3fb859f0ff6 0xa8c14980168453 0x6bc0b085170876) (w 0x8a43b18c311a1a 0x1d243f787c50f32 0x251443c81dd0352 0x18b4477862512fe)))))) (q (q (q (w 0xbe431389190702 0x1fec2d387b11322 0x1fdc2d287ed0b3e 0x14cc22b401783a6) (w 0x5c12680d3056e 0x118423687eb0e1a 0x25fc48c838108b6 0x6a417c86250c4e)) (q (w 0x26443bf859f0ff6 0x169c3d885a50fda 0x7740e987f70ff2 0x15e42bb8b14802f) (w 0x18c43f942298a6e 0x140a00bc0170412 0x21e44bf82a715ce 0x1741b983aa851f))) (q (q (w 0x6bc1478cf485cf 0x6a43cc80170ec6 0x11843f5845b03ba 0x169c3d889910452) (w 0x167c3fd85a50fda 0x115a00bc1d30fee 0x93406982b70066 0x11b43f5870d002e)) (q (w 0x1fec114845b08c2 0x1fb44c8877f0b3e 0x1fe42d387b10b4a 0x1e6200bc1d30fee) (w 0x5c15c82c11586 0x1fec3d8877f0ff2 0x74c3fb859f0b4e 0x2f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(9,1491103),(10,931039717146520359992090361896),(11,214),(72,703177750965524787600633831443),(73,114363102478511),(74,309519165923712737481087778833),(85,436899745752383513),(93,129207784546474),(96,122407096840658888262115334),(102,1445681871819456526),(131,1026924631440031901),(153,79171347030045),(176,2170381255323172849328379369218082),(178,14905419600110310195234),(187,161630893957126),(194,1035927981598785678),(213,2170465435547780508135207559380998),(216,1342104577880981547),(217,1342130966160048171),(221,1139539913509134509),(232,212523165492200682788326650029407069528578917757329434),(234,33615797792288566055551687413644021402669643268130),(235,126034501461787381667807244),(255,833262149740863630),(264,102816284008621),(276,4612122918173140287520),(280,72846045570359781772984464),(285,8855301948225745174700),(289,123615100291544634567647238),(290,168228769128466),(296,8929061902373466046630),(302,114859759342597481028821024),(304,128150416794022560659816468),(313,134702725243058),(331,127007620407462),(353,129206509232294),(370,1425454),(371,120410483581073),(382,11806479192865420779552),(395,1562782060006162458),(396,1085496717980950733),(404,179225227747334),(406,87971601817745),(411,129204428857486),(417,1441220604597805088),(421,1393950400318465137780649390790041596313534498),(432,2535548817784198423396313035063302),(433,1486246157188956235),(434,990912328437964954),(437,1139539913509396685),(445,129207784308911),(450,1040450275608510665),(458,1135039063398908045),(466,127005875372207),(485,1589832797848731696),(487,1026944424327389391),(488,73451135912689123112706255),(497,1080981022584717456),(498,1080987069898670224),(499,86867928883230),(502,185823102918674),(505,8966185102140568354862),(513,12953501792),(518,114363102445713),(537,117269494144196338226946082),(553,8412701705241055846598),(562,113811266068650),(567,1026944424931295389),(569,1094498417932353582),(577,1139536065151606984),(586,1135030266232520860),(587,12987016787981636993041),(595,2535581007247682056356713288040480),(604,129206509240495),(605,2900067),(607,15705358563),(608,133056142303399),(609,16242262243),(612,29319808829428677921341469),(619,8966167083895043580058),(629,1675407238955171892),(631,1094503917570736158),(633,131957033582792),(634,1080992019110232231),(635,131957033337000),(637,76171182131347189461901482),(646,1062978719843983530),(650,96768768712849),(652,11806208973589042167833),(653,122105197422654854925770786),(654,3309667),(661,1135039063399416012),(662,1135039063399415980),(663,1135039063399170220),(666,6125535304028468298201679662481442),(673,1067481219825541326),(683,16443400371),(692,129204361674911),(694,1058466322915647630),(695,132501755133982),(696,13023964301730452537376),(697,138554908508340),(704,940940819941187561208723243088),(705,124523528821360612035919904),(717,16443482301),(726,1751936541212688390),(727,37783101309053563100954672),(728,1769950939722170374),(729,1787965338231652358),(730,14315123789751604543522),(731,1823994135250616326),(732,1842008533760098310),(733,15089887040847405711394),(734,3023169),(735,3514655),(736,3547451),(737,37782916774058281973399612),(739,3318029),(744,3449113),(745,3514649),(746,3547417),(748,3416349),(749,3514653),(750,1860004240370614286),(754,113810192195738),(755,3547423),(756,14499591230488700059682),(757,262473513392659557448776220706),(758,14794739135668052885538),(759,851283146058317978),(760,3187043),(761,102816485294234),(762,3186983),(765,8215316761691995404733564278341698),(766,1026942225236975816),(768,3350827),(769,3187015),(770,1445681871819456550),(773,3481903),(775,3547439),(776,3689583029963033214994),(778,3219811),(779,37783248851484801260388386),(780,11584965138294637936671),(781,3416379),(784,309519165923766777377276010522),(785,133056746512539),(791,3547457),(793,247613398103517356855681761286),(794,14942313105852063088706),(795,27808651518889292021841934),(796,15052993570294320398402),(797,11585118278274758623261),(800,118211393167510),(801,102266997989527),(803,3023183),(805,3481935),(806,3514703),(808,3689727162745442861074),(811,34155733486843123370377230),(812,2842911),(814,3514715),(816,1418702609883955260),(821,1058469622188753101),(822,63169953139549035506647062),(824,11806208973589243494429),(825,109411771653769707727052827),(826,34156139261156903793066016),(830,2974017),(831,2973999),(832,32342381650910976496189482),(835,1080990919330029743),(837,7708172377343631389729685710012442),(840,127008023118031),(841,32342381650910976496230442),(845,133605831188693),(846,2656650938473884303366),(847,3449209),(848,133605831123122),(849,24181431311140196295327758),(850,23879015370781403396653070),(852,1026942225773822109),(853,1292583126337929242),(857,73450582312183786861117594),(912,1013423729169260689),(928,1094504467595583690),(941,133605830336563),(944,8966104026902922125513),(947,1072111691360620170398830813226),(948,123159866671303),(949,34156139337730741036646417),(950,100067639132328),(951,34156139369260888915304480),(952,34155991763778153507848224),(1056,1094495120471548102),(1057,8264925050529462878257),(1058,8855301942176215605295),(1059,12322934001327489499206),(1060,125359158403281),(1061,113813011112078),(1062,3383583),(1063,2629919),(1064,1445673074652561430),(1065,15435833433),(1067,1292568831210160160),(1068,19647258394216945615585302),(1069,15436873817),(1070,131956428636249),(1071,10551947470165694996502),(1072,114363102478507),(1073,1058459725644046478),(1075,1292568830941724704),(1076,8264979067335235330075),(1077,123159866671313),(1078,1094503917638443206),(1079,3383599),(1080,12986944725439260139551),(1081,1035947773545144347),(1082,2892063),(1083,1589788262728384526),(1084,3383611),(1085,2892091),(1086,1080990364070584401),(1087,8855148803293056737310),(1088,13893165238),(1089,8966153550553756844182),(1090,15034138713),(1091,1058466873409683663),(1092,827013768461013287109669806094),(1093,100615380738099),(1094,8855477612254001168582),(1095,8523422700980246069390),(1096,8412692695292820635790),(1097,1026937277166215368),(1098,1058448728581857422),(1099,114363102486726),(1100,1026937277300465809),(1101,128649974521913),(1102,1035945575932575886),(1103,15975290227836303171598),(1105,1094477526137757846),(1106,3023151),(1107,11806425149669892284448),(1108,8855419025868775497821),(1109,2482463),(1110,864744459064320017),(1111,100067437764751),(1112,10551947470165694996494),(1113,86441775180659589822799886),(1114,131952738099312),(1115,12765561280206010277917),(1116,11142315338119512449038),(1117,1008911880251637793),(1118,1013423728900579470),(1119,1013406134097330321),(1120,129207851761754),(1121,968374535870169230),(1122,1094498968695120022),(1123,11806479192865622130736),(1124,138554908508345),(1125,1711436585125765173),(1126,1657386792527454249),(1127,118211527385238),(1128,129758144053391),(1129,129758144102575),(1130,1364608281359892494),(1131,4612172457219889520669),(1132,1445688469694529562),(1133,1080990916444282979),(1134,1445681871819423758),(1135,14508844000472858901004302),(1136,1044962122311065775),(1137,19647258394216945615552526),(1138,29319845686869884500361230),(1139,3121505),(1140,932341340871843994),(1142,1134994526869356590),(1143,3514721),(1144,2892097),(1145,1445708812874547232),(1146,24181431311148993462222862),(1147,1292586425543950368),(1148,3121473),(1149,3383643),(1150,2892123),(1151,1657452763560935472),(1152,2580767),(1153,86322065391674),(1154,3121499),(1155,2028448957264014187371642338213922),(1156,1040449725382910154),(1157,1139531116141191322),(1158,29319845722916825407553568),(1159,34156139261147557071765518),(1160,1414228693312036890),(1162,1040432131183337622),(1163,1139536064883155144),(1164,3416445),(1165,117659825176744),(1166,14315123807345938333762),(1167,1135006073687965820),(1168,113811198918822),(1170,96218006151322),(1171,133606032556210),(1172,16309330098),(1173,12617998514),(1174,102816283836559),(1175,102816283885727),(1176,1589797059895312398),(1177,1589797059895279630),(1178,87420771614766),(1179,1058448728581857446),(1180,96217939001494),(1181,102816082550934),(1182,1062978718233223343),(1183,1094504467595583658),(1184,19647258394225192422604814),(1185,1040432131049119886),(1186,3383631),(1187,34155733468823776722681870),(1188,1589814654229069838),(1189,3416411),(1190,1094503917571162290),(1191,1040449725382910094),(1192,2744607),(1193,13960339654),(1194,120960977617103),(1195,1044962120432017583),(1196,1040432130981970062),(1197,1040443126635159694),(1198,1134992872366907451),(1199,1035913680564756539),(1200,1035930179346112573),(1201,1094477526137757862),(1202,19647110820264355939139598),(1203,16309330130),(1204,102816149790879),(1205,113812004274351),(1206,1035930179481075739),(1208,72543814295617704243101838),(1209,3481969),(1210,123617277192009961460531234),(1211,1135030266030686301),(1212,129206173802669),(1213,1135039063399211180),(1214,1080987070167130256),(1215,3383659),(1216,94905289007684416478355482),(1217,11806208971939372072977),(1218,19647110820272602746191886),(1219,131957033410728),(1220,792727553399988360),(1221,3121515),(1222,102816753819802),(1223,19647258443769736931311642),(1225,87971601793169),(1226,247607957051759260403119570950),(1227,11142315338119445266446),(1228,19647258394225192691040270),(1229,1080959577744744497),(1231,1418669620776599584),(1233,1085492868750647503),(1234,15772434587),(1235,129207783759915),(1236,1058466322848465038),(1237,15772434575),(1238,11142342353119804178449),(1239,9335079442422691348680),(1240,3481963),(1241,32644945066126123295170586),(1242,103915594293390),(1243,96218677321870),(1244,13355929156954310008879),(1245,3416427),(1246,72846045714492564115300508),(1247,309519165923712734181814820878),(1248,1080943079768596527),(1249,14020088508102268911676),(1250,68917073721256414755258518),(1251,1035946125889749142),(1252,1013428127551529110),(1253,1094495120404332698),(1254,13577366650333239574576),(1255,1040449725315760270),(1256,8412728729038447386839),(1257,7084252354570109820987),(1258,96768768606367),(1259,8412710711340798935190),(1260,8412710711340798976150),(1261,1085485721589465289),(1262,8855301946026721869968),(1263,134704738697353),(1264,1026944424662982860),(1265,100615380688935),(1266,12886417581),(1267,73451099037217024275710150),(1268,1026944424931451080),(1269,129204361674894),(1270,126456253759655),(1271,1035928531555958934),(1272,1094477526070509718),(1273,1094477526070542490),(1274,869297544030929050),(1275,123705729695889),(1276,954875282531164297),(1277,129206173646957),(1278,1094495120471548054),(1280,8486475169637500305608),(1281,1058466322915647686),(1282,118211594494102),(1283,8855202846491604951089),(1284,1292586425544015904),(1285,29319845722898681519357974),(1286,1103513866007642316),(1287,279803768724178316658479456278),(1288,1094498968359362743),(1289,27808651491856696322809878),(1290,1292566082363932698),(1291,240187873930747283524966146070),(1292,14765744338),(1293,11806479192865420607517),(1294,13356005721448725102666),(1295,13356040329),(1296,13356179593),(1297,104576031414278396255133725),(1298,1094495120404332701),(1299,134702725243050),(1300,1292586425275514912),(1301,29319698112917294823981070),(1302,10551803340134145040406),(1303,62871522110316105037914252),(1304,1040449725517127830),(1305,12765709902292852490266),(1306,1013413832088191132),(1307,13960339611),(1308,29319845736440270149648410),(1309,87971601817742),(1310,127006881423459),(1311,1657386792527601705),(1312,1099011914909311159),(1314,8486331036855090659496),(1315,29319698112943136233275424),(1316,29319698112917294823981078),(1318,1058466323519676623),(1319,1094503914618151066),(1320,1085494518957400233),(1321,1585320400450560032),(1322,1585320401322639385),(1323,126455716888743),(1324,133605831155925),(1325,1085463728873414798),(1326,113810125045910),(1327,309517654212968340240143417392),(1328,1589839395724034140),(1329,37782510927659966457446429),(1330,111611168940186),(1331,309514329630138468605683425297),(1332,34156139369260889183813712),(1333,9298253512116161364118),(1334,76171366576262230496919726),(1335,1135040711928479954),(1336,76171292811814382176207058),(1337,1562802403186180128),(1338,1058452027854921882),(1339,824256049930616982),(1340,869295345343209638),(1341,1044962122311065769),(1342,1058470172011749578),(1343,9298240006267967611082),(1344,12765561280205473407007),(1346,104576695564619044209549341),(1347,1139544311555645621),(1348,1711436585125773369),(1349,532377691032703401500782886926),(1350,8929233057853151486102),(1351,15975290227836303171606),(1352,133604756594787),(1353,34156139261164601313984526),(1354,1508759207657734176),(1355,29319845686895725909377038),(1356,240188175867049786649616834577),(1357,3579082724901046706193),(1358,29319698112943135964528654),(1359,120410617757883),(1360,9298253504421391925426),(1361,69521536631065378811396296),(1362,133606502392039),(1363,15839617250),(1364,37782916796570231252451357),(1365,129206576603278),(1366,1040450275608510671),(1367,133597307232307),(1368,8929206034605851328662),(1369,10551893412126692425745),(1370,827009236169709322316370542671),(1371,66498742218954119836770444),(1372,8117522243524672831628),(1374,24181431311140196295327761),(1375,1058460275534569670),(1376,34155069322960886986653713),(1377,133603280773303),(1378,8560329705972183711912),(1379,37783101309053012942479389),(1380,1094503917571219669),(1381,1932094823784398874),(1382,8892389100502855794830),(1383,309519165923766794971811274812),(1384,60147454136610015368790030),(1385,1292568831210225696),(1386,19647258430245742634549270),(1387,1089973376687325334),(1388,1085496717980852429),(1389,76171292834334579537576138),(1390,118761685827607),(1391,120960977617099),(1392,1878069771875745852),(1393,13577366650333239771216),(1394,12802603387139589029917),(1396,118761685434451),(1397,34155991687204313848217632),(1398,12765709898993713274909),(1399,1139544311555875029),(1400,8966176069101918019757),(1401,113813011087535),(1402,12765628834750780817487),(1403,12323893258702270578760),(1404,11806353092076122865689),(1405,12064490416065755627535),(1406,1139536064882999453),(1407,2744641),(1408,127008761258150),(1409,8855477612254001307846),(1410,123159866613960),(1411,8377170021389043374715695199281226),(1412,8929264583050610270409),(1413,8966203116541158547657),(1414,1139544311555612853),(1415,138554908508349),(1417,37783211944482009621430304),(1419,29319845686869884500394006),(1420,103366643761309),(1421,777500098112323837167787278395),(1422,11806479219254303875113),(1423,517282369375238866231122870084985850134562),(1425,71633466935078354268979229),(1426,11806479192865622130720),(1427,11806479192865622065184),(1428,11621863147636018077725),(1429,1445708812606111776),(1430,7160225445169943149278860122120266),(1431,1932097572362125344),(1432,8412701699742960402574),(1433,1094478076094898330),(1434,111225787599529900205940815),(1435,73450729886136926427529384),(1436,104575478007447634317598735),(1437,13097638680886774136866),(1439,1044962122311327951),(1440,1085463728604979342),(1441,1103511116020621519),(1442,1040449725382910150),(1443,8892371093253319475216),(1444,8412701696994047139994),(1445,1058472920455184591),(1446,10551947470165627813902),(1447,129207784571087),(1448,1044962122311000233),(1449,111232981829703800906448928),(1450,8265136760399987286172),(1451,123616834470152191827386402),(1452,8296297843674519892463142905856032),(1453,3689605547961170067474),(1455,1026942225639629000),(1456,1711489362825216060),(1457,1585388571379564576),(1458,29319845736440270149992480),(1459,12214607961),(1460,1094478076094881962),(1461,7674741838959682371724),(1462,8597119583838905966732),(1463,1040428282691272873),(1464,1094503917571096746),(1465,15100985468),(1466,94905289007702009469853725),(1467,1585367130902855760),(1468,10551947455322220896270),(1469,5829873742162616893457),(1470,14020088505352482938909),(1471,19647258443765338347929626),(1472,9298023808193931870364),(1473,9298023808193931911324),(1474,1094498968359354550),(1475,96218408771726),(1477,1094498968963571890),(1478,8966135553749580988598),(1479,2028404386888390116774549011972102),(1480,1040432681274695830),(1482,1040455772025569454),(1483,981838051121045537),(1484,11142315338119512449062),(1485,11806208973588706598929),(1486,67707557569739948162424879),(1487,32644945066125572801159182),(1488,1040450824424702118),(1489,1040455773166624934),(1490,120407261962382),(1491,8523422700980582056135),(1492,8855446083207178027152),(1493,15369691343),(1494,8412692696942356586638),(1495,114363102503054),(1496,1630414672719790122),(1497,1044962121573064870),(1498,8855139785649448001595),(1499,76171182131347188388020378),(1500,8265109735503419719830),(1501,1657452763561164848),(1502,1040450275608436886),(1503,57124143269719434202447886),(1504,1040450824827379878),(1505,71335035919336430667890831),(1506,2435150383157514223622),(1507,927828394320977935),(1508,13577312602188029493265),(1509,8892398125847945208020),(1510,7600896314770914394139),(1511,8855274911783164182555),(1512,12987070831177165439005),(1513,1085496717980573866),(1514,12322934001327489499150),(1515,7600923336362504347663),(1516,133052987965608),(1517,1026926829993599151),(1518,837768498281513018),(1519,96768768688283),(1520,846779546095444138),(1521,9298212923638247186507),(1522,810742502202261534),(1523,864790096045736000),(1524,1135040711928258738),(1526,1094503917571063974),(1527,1094503917638443174),(1528,102816753819818),(1529,101716571013289),(1530,121510666354899),(1531,11806425149670160719904),(1532,842269349196808334),(1533,1080977166776803345),(1534,1135026963334570077),(1535,85768417255452),(1536,119853277724761),(1537,1860030631871332366),(1538,3689794699695275442210),(1539,12322906976431257542726),(1540,12322906976431257542670),(1541,103366643679391),(1542,1094495120403939471),(1543,1135028616763613340),(1544,8633787863964255625246),(1545,4169450602747650056209),(1546,972895731106365598),(1547,102816149790865),(1549,1026944424327389329),(1550,120960977551517),(1551,869297544702107826),(1552,12987016787981905813536),(1553,12416573609),(1554,711622071800832030),(1555,8043492043707663343646),(1556,12765628834750780792858),(1557,990912328639144093),(1558,131957033476264),(1559,131957033476281),(1560,13355929156955920621615),(1561,8043492053604476100638),(1562,711654509541335070),(1563,1094503917571219657),(1564,8523233530552564129959),(1565,6863017556719449718934),(1566,72544072590563283458965672),(1567,73450914556265487358607560),(1568,12322780866295170981919),(1569,1135040711928217778),(1570,968374536943952026),(1571,11812593830),(1572,7121294485151041167390),(1573,129208119705630),(1574,15771877406),(1575,968376736504078478),(1576,103366643802266),(1577,9298167934925336166493),(1578,1080977172481187921),(1579,927841581950820367),(1580,12987016787981637378080),(1581,1932097572630626336),(1582,9298086833846011830353),(1583,8412584594056745943208),(1584,1022423230701822124),(1585,37782916841612276182507549),(1586,15772459234),(1587,851281496925184150),(1588,8486475169637231820950),(1589,7084252339176946802713),(1590,11812593819),(1591,1080990919329906854),(1593,96218006151325),(1594,8265069165717538734161),(1595,711622069653323793),(1596,9298240006267967209642),(1597,1058472370632253582),(1598,8634098664021563957402),(1599,309519165923789311318398599185),(1600,12765628834200420999194),(1601,13355924648408021327914),(1602,8265006124671691874448),(1603,37783211917454912755327005),(1604,1026926830597660840),(1605,9298253512116429856951),(1606,623995230677273731467394228391),(1607,623995230677291748065262600361),(1608,8412728729038313152669),(1609,73450729886136926427553966),(1610,124806650757288),(1611,8412557571359201657000),(1612,1089984369185923153),(1613,111613048217770),(1614,1099011914909573335),(1615,123615100178952994213257234),(1617,129207314825403),(1618,1094478076094898346),(1620,623994324019996170574473158826),(1621,1135036313881682090),(1622,5829819707764255350814),(1624,1040432681274720431),(1625,69823878640316744065187990),(1626,106113476067358),(1628,869298644481982494),(1629,1040437628540108969),(1630,127004197077022),(1631,8523364137141049614495),(1632,8375664084311025746090),(1633,133605361377451),(1634,19647258430254539801411598),(1635,98967590600728),(1636,1053941280395296874),(1637,9298253486827058331816),(1638,623995229164649726271867469996),(1639,927840490828922958),(1640,981870484633411611),(1641,86446239585456102966550542),(1642,38884340828257813667862648739894386702),(1643,8265123242997524987979),(1644,264946977058585753522872246294),(1645,1089984362675576847),(1646,1053944579600277547),(1647,12986944727088527310877),(1648,711654509138894875),(1649,6862891406993494630427),(1650,100953939941889617062133774),(1651,1008885483583037465),(1652,264946673646399610962649014289),(1653,1008905284121591904),(1654,126455918198952),(1655,8966144560948835467414),(1656,1008859097451470879),(1657,1094495120404390089),(1659,8265069139324829949967),(1660,23878056036510077672480790),(1661,41875225666782005104206695762565955729),(1662,19647110815760756311769105),(1663,109412398870107956040917039),(1664,126454440927265),(1665,56826413437437686773571754),(1666,1094480824873967789),(1667,1099011913835569335),(1668,27808651491857247890653210),(1669,94907429095759373452927002),(1670,264939118081437491310331551778),(1671,8744693534779314937998),(1672,86441553675605619815735313),(1673,122408351372412926619615298),(1674,1441205211435073561),(1676,9298240006267967332527),(1680,139104664117426),(1683,134702725243035),(1685,123315045737123898500644930),(1688,9298253517066849444023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e16981411815 0x142a0d4c47708ad 0x2f220e9c52106ce 0x1a841fb41dd8442) (w 0x252c345428f8ac2 0x11c10243679232 0xe6e48081048703 0x1fc003833f0c65)) (q (w 0x128c2c68383080e 0x37c08080ff0942 0x16fc47786a701c2 0xa9430f88790bb6) (w 0x38616380b708da 0xe0e0618461162d 0x288a200c4010ca1 0x118c45b44078cb2))) (q (q (w 0x212c5d483aa8877 0x2fe05f85ac8a13 0x2eea28bc4610b19 0x7ca299c4df0a22) (w 0x30c1b345379156 0x344c28d454188c2 0x30c48885408a97 0x15361af8a808a83)) (q (w 0x15460ec81e50a15 0x2d6a2c8c1af0545 0x22615382a30112 0x29ea2edc09d10bd) (w 0x15f429d46098342 0x994135827e8c63 0x18ce02b88b084cb 0x26e2344c46706cd)))) (q (q (q (w 0x5e4128468b86be 0x11845048d108d5f 0xb5c16d876c8d77 0x1d8e43b84a48e93) (w 0x13823b6c1bf1631 0x22ac0fb47ef864e 0xd9c2ef47f18206 0x172600185c890ab)) (q (w 0x20f2432c20505c9 0x9407a48a1878e 0x244e02588e291d7 0x244a294c5290a15) (w 0xee436849138426 0x282a491cbfb0d8a 0xeec3ec496f8172 0x264625084a508c2))) (q (q (w 0x1b7a4cecc570e45 0x15c08149a1852a 0x8ac0bc82049373 0xb7416c8cea93ff) (w 0x290e060851a9417 0x209a4b7c46312dd 0x13c4cc4a4b92ce 0x13c3604a7b8426)) (q (w 0xf2c6104a838f5e 0xd7c51943cb8772 0x1b5423086c89577 0x2c46619873e95cf) (w 0x201a58ac45b01e9 0x229a58cc7190172 0x2cf66108b2191e2 0x128a5aec40716f1))))) (q (q (q (q (w 0x179c5bc4b8988b6 0x299e1dd8a669727 0x2ea63ec80bd0e15 0xa12128c17d04a1) (w 0x7d417d81750512 0x2fae0be89629777 0x2c5a5fdc9730a75 0x11b438d4c198762)) (q (w 0x9a613481729867 0x1dda62bc20900f1 0x1140774c718186 0x172e2e580a29943) (w 0x22c2d985d7018d 0x4d409e86b68117 0x16ce2308832818f 0x175e16d82d717c9))) (q (q (w 0x329e3f185130fc9 0x32be38582d7199d 0x1ffc3a587c7120d 0x20843e88906996f) (w 0x117431c49078eaa 0x345e0ca818299eb 0x346e41c84611009 0x279a68ec0c50b6d)) (q (w 0x4743834d1f8636 0x18660d786189a47 0x288a692c4630e0d 0x7640b94d2988c6) (w 0x34be02b81f69a5b 0x197a699c0b70201 0x34a408e8b939726 0xd7c05c8ac09a53)))) (q (q (q (w 0x1ce468886ce9a6b 0x4746694d378f4a 0x1f64397870f00ae 0x23dc5bc4d398f36) (w 0x49c35b4d3b88c6 0x6046374d3d823a 0x404656873a8303 0x32b630785e703ea)) (q (w 0x20d269fcb791a71 0x1cfa6a0c7a7035e 0x26fa6a1c7ab1162 0x1f6c3658c75009e) (w 0x2e4e5c98a849a8b 0x2dee69e8b7b0d71 0x34f63cb80570e49 0x351e3f282170d89))) (q (q (w 0x1c126a4c4d302e5 0x352e6698d3f9a7e 0x243e0d38511121d 0x20126a6c1190e21) (w 0x49c6884d379a6e 0x19742df8a8115ce 0x1aee09386ba9a9f 0x354609481230dc5)) (q (w 0x1b62612c1291849 0x1b9c37586e10c66 0x48c08e86d69aa7 0x5ca61acc351aab) (w 0x10e43734d579046 0x1afc31986c89ab3 0x13a40ab8bc49ab7 0x13a610b853f03ea)))))) (q (q (q (q (q (w 0x2f163d38633100d 0x354a6aec80102e5 0x10e435a4d538872 0x12842518d590776) (w 0x1b5c09c86b69abf 0x77c3a041338266 0x10e437d4d6196e2 0x1c9469e8d3e9ac7)) (q (w 0x359621c86e09a7f 0x359e385846d0fd1 0x31726b4c04b0205 0x35ae25284a108c2) (w 0x35ac6af84611ac5 0x1fa402b8b789ad7 0xee442e4d6d8e3a 0x127425084a31ab2))) (q (q (w 0x31de0938c769adf 0x31dc35c81230d69 0x1c345ba87f49ae3 0x1fd63cc87fb0fd6) (w 0x2dd63ec804f0d91 0x1b245ba821703e9 0x9dc6374b75900e 0x1b9c097870a9ae7)) (q (w 0x127c1dc87f69aeb 0x24fc3fa861f11de 0x35de24e89770fe6 0x35e63f48ca70b1d) (w 0xd6c1af8d610f75 0x35f632c8c289af7 0x106404d4d7f8202 0x217a20cc0ed01e6)))) (q (q (q (w 0xa026c0c4611412 0x8d41854d838152 0x2e6439c4d858296 0x291413f84ef02ea) (w 0x1f625ccc1ed0492 0x1d8a6c0c7971b02 0x31fa6c3cbc71246 0x2a41424c7f842e)) (q (w 0x31fc4034d8982fa 0x161c2308ae71a36 0x363602586c89b17 0x2bc2698c4bd1a61) (w 0x156453f4d8f85a2 0x2e2a6c8c45708b2 0x31bc53888c504fa 0x364e1fa8967097a))) (q (q (w 0x116c07f88751add 0x364443ac451016a 0x29144e3809d06ee 0x169c00b83f51b26) (w 0x11626c8c1ed0246 0x104424d487590ea 0x12742168d870296 0x277c6c3886b00ea)) (q (w 0x9c21684131432 0x21d4420836d005a 0x15842af809d09b6 0xfd424e828104fe) (w 0x3fc02b8bcc93bf 0x19bc35485e70206 0x9f42708d6f065e 0x286467784d708b6))))) (q (q (q (q (w 0xfd44b388750062 0x136c52c8a6e9b2b 0x27414289fd0856 0x277e1fa89df1b2a) (w 0x365618e84131401 0x277c25f8c9d14de 0x364400b83f51b2f 0x11026c8c1230b4e)) (q (w 0x36544644d9994b2 0x157c13c89c69b2b 0x105c50c4d959b2a 0xe4c4eb4d9b9192) (w 0xc4011845103d6 0x325413c8cef1986 0x259c6cd855b0abe 0x5c18282ff07ea))) (q (q (w 0x31e26c8cd910532 0x366e0b384bd1986 0x27443ac37710e9 0x366e1fa8d9b138e) (w 0x169c00b83f51b2e 0x36460918d910536 0x12c1e38217137d 0x27460c8a36937f)) (q (w 0x306605a8183050a 0x28da5a1cb431191 0x2d0c2af827913b2 0x272c6c9845b1832) (w 0x259c2d38371110e 0x114c5564b4387ea 0x1a6c4aa44538662 0x114c60cc4bf14de)))) (q (q (q (w 0x2d0e1fa89671686 0x28dc6cbc97b0a15 0x30641b889cb1986 0x259c5a1816708a6) (w 0x36442d3801707ea 0x1fda60cc12303da 0x21343318c210b4e 0x1e643eb84610c66)) (q (w 0x34e26c8c7eb0ff6 0x19bc2f38d3f10be 0x2f742308a129a7f 0x35ba6cecd5d123e) (w 0x34fe24e89771a7e 0x367e6ad82171789 0x19bc30785e703ea 0x2f1c49187e1094a))) (q (q (w 0x352c59c8d389b43 0x19bc33185e711f6 0x12744bb8d3f1ade 0x12946b58c009673) (w 0x248c080884d0cc6 0x3dc05a814b178e 0xe4c2864d3981ea 0xfc0de8d390922)) (q (w 0x3002286c2e3093a 0x352e6b28d630706 0x333c664835f1b39 0x30044c84cc99aba) (w 0x357c6b58ae71016 0x21343318a549323 0x28e252ac49d12ee 0x2f7423080c30872))))))) (q (q (q (q (q (q (w 0x357e0918d5d123e 0x351a6a1cd431015 0x52c5174d6b873e 0x347c5064a2f846a) (w 0xfc4140855d0846 0x143268fc4d3097a 0x347c12481730136 0x169c25e8aa709a6)) (q (w 0x21dc4c8450d87e2 0x35646c04da3978e 0xb846644d818fd2 0x33e4104830b05c6) (w 0x5d46d1814b1b02 0x3326140827f013a 0x2f1c4918d6b03e9 0x25141938a2f19f3))) (q (q (w 0x19bc331888d0c1e 0x12441c68d6f0636 0x5d401f8d3908b6 0x26c637816f05c6) (w 0x332412485591abe 0x36441f8849d0a1a 0x30642d383eb1672 0x261c5b6450d8246)) (q (w 0x108c6d184e10086 0x1242517c287013a 0xfc2208d390636 0x28bc13d84db0852) (w 0xa6404d849d17d2 0x15646b9403f87e2 0xc1417f8d5f007e 0x2ce42868299060e)))) (q (q (q (w 0x48c60c8d9107d6 0x332469f403f8b4e 0xa042b0809d097a 0x231413e8c6e8a1b) (w 0x3612517ca71097a 0x136c2154d3985c6 0x368a6c2c2851ad7 0x36962d38d3f1a72)) (q (w 0x109c6c2832f1b31 0x5cc6d2809d0856 0x169c24e850d0492 0x1ec6d1450d92ce) (w 0xf84213809d1786 0xc84209801f0a56 0x157c25e88c9063a 0x23264b3849d17d2))) (q (q (w 0x19bc3cb889f0fb1 0x2f1c49189911516 0x14ac1f08bc300f6 0xcbc50f84410642) (w 0x9e4517842b084e 0xc1c18282ff1192 0xfc4b3850d0532 0x48c60c8d91093a)) (q (w 0x354c6d0403f8b4e 0x19bc14285e702ea 0x34e46d28991013a 0x169c0918b391abe) (w 0x5cc04e8da480f7 0x1ec1f58967138e 0x36440f68a450492 0x1ee01f81231832))))) (q (q (q (q (w 0x356c1cf830d09d1 0x179c4a28973178a 0x19a404f80a10c1e 0x368c3f0866f0cc6) (w 0x48c5e389231322 0xe3468781ea87c3 0x3dc01780290922 0x26c1f0804319f6)) (q (w 0xfac1f88b391abe 0x48c60c8d91093a 0xc1c14c803f0b4e 0x365403d82ff060a) (w 0x30646c8803f00f6 0x108c271403f8246 0xec45b6407b8ab2 0x10b421084a509c2))) (q (q (w 0x201c2a087a687c3 0xc9c1cf83b9107a 0x198c03d83e1084a 0x213415c861b0c96) (w 0x40c18585df0bc6 0x8dc01c80570296 0x169c6d18d811a7e 0x5f4142809d14f2)) (q (w 0x25ec46843e18536 0x52c01c807d00e6 0x7dc2d381a71a7e 0x310c0ba8195097e) (w 0x8dc0b3816914f2 0x40c2f1860b1b46 0x240a210cd8100ae 0x2d415287ab08c2)))) (q (q (q (w 0xfc420a8a0089d3 0x13a4077809b063a 0x52c01c830b0572 0x169c6b78d3f08b6) (w 0x186c33184210482 0x15c08185df109a 0x2746d18d81046e 0x10861f0829b02d2)) (q (w 0x179c0fa8d9f1a8d 0x2f1c4c8866f0c1e 0x233c4358c6889d3 0x13a40a5803900fa) (w 0xfac1f885a71672 0x271c0ba81950322 0xa6c24e8421050a 0x364401f807d87c2))) (q (q (w 0x228201fcc190246 0x12942508ae71b16 0x1afc30c86ce87c3 0x1704081804b0d92) (w 0x10861f0866f0bce 0x13a63d580c31015 0x108609184390841 0x143652a896d01fd)) (q (w 0x1e9440283831071 0x128c0258ae6913f 0x2134305866303ee 0x217c6c648a18bc6) (w 0x22860d788a10206 0x1afc6c58217094d 0x22843d58d650f4e 0xec44c3886d113e)))))) (q (q (q (q (q (w 0x9fc198817512a6 0x254a253c1ed148a 0x228619884e1130e 0x26ac43585590849) (w 0xdd44a983af12fa 0x233e43e84a49193 0x40c42686630872 0xfa455588d1808e)) (q (w 0x259c0b981bd0a52 0xdd4464832b0846 0x92413e88a10842 0x48c24e84a70482) (w 0x306401f8017013a 0x104c55644a78b4e 0xf4c19283f10abe 0x1744e783ad070e))) (q (q (w 0x2ab2517cbab0662 0x9f403d84e1185a 0x1ca517c331145e 0x7c11a81eb0606) (w 0x9c1e98d9d0a56 0xd6c1ba83870066 0x1742d383af075a 0x2f164b68b169673)) (q (w 0xec4bb80770762 0x259c0b982351a72 0x17459c8423143e 0x129c5178a450492) (w 0x12740f6809d0b4e 0x306401f80170246 0x30b65818428894f 0x28c41988bab0ab2)))) (q (q (q (w 0xa142d3818319f7 0x7b400b84a70502 0x48c28644a7807e 0x201c10b86c88a1b) (w 0xaa407e80c303e6 0xf8269fc60f0b82 0x6bc69f43e18872 0x19bc2f38d370f46)) (q (w 0x29ac120842107c2 0xf8625f8c190246 0x5cc6af83eb12cd 0x28841aa84289a6f) (w 0x25dc2504355803e 0x105c33180f50872 0xc942af884d0836 0x11c19584230206))) (q (q (w 0x12745558953146e 0x2392510c09d0246 0x212c07b804712ee 0x25f41f4809b0922) (w 0x142c0f48a210762 0x12fc1ba81bd0a52 0x274091849d1142 0x287c03948a1899e)) (q (w 0x228459c805d0076 0x9e413d8be9199a 0x169c14c8123013a 0x228617f8305060e) (w 0x239653584bd13dd 0x19bc2f38cd30f45 0x3dc02389770942 0x275c20a8aab085a))))) (q (q (q (q (w 0x7a419283e9084e 0x143c285832b0ab2 0xdd40de88c90a52 0x5bc4728cfb093a) (w 0x2ee2294c1231a6e 0xf84518833107e2 0xa6424e85290c82 0x228417f83070b4e)) (q (w 0x306401f84a7002e 0xec039452983da 0x14a469b835500ba 0x5c18383051142) (w 0xfc60c84a70532 0x129e023887686ab 0x12c36480c30d7d 0x2a82294c10301fe))) (q (q (w 0x2aac1d7897d0846 0x5f4468887786ea 0x5a4091849d14f2 0x2f12450c09d0b4e) (w 0xe4407b88e592ee 0xec44be83e90136 0xdd424e8aab0a12 0x694184830111a2)) (q (w 0xcac198801d09e6 0x1274450827d1192 0x5a401f8c190246 0xd5404e85a70536) (w 0x1274472401d802e 0x1d143ca85c8834b 0x144040825b012e 0x40c05880ad0546)))) (q (q (q (w 0x19bc2f385d50b82 0x9046a584a51492 0xae4008819514f2 0x3740a5830b00e6) (w 0xfec0d38025034a 0xec44bd83250a16 0x273c55588631096 0xdd400e823700ba)) (q (w 0xfc60c8123013a 0xd5414d816b02ce 0x109a008c0170b4e 0x25ec2208aa70ab2) (w 0x2c14297401d92fa 0xac2ac850b084e 0xcac00e8aab169e 0x1e8a00ec3751192))) (q (q (w 0x17040fb80fd0552 0x694252866f0c1e 0x2624213814b085a 0xc9428583f1034e) (w 0x218c42583b112f6 0xdd400e805d1556 0x9040ba81950322 0x44140828519f6)) (q (w 0xfc60c8123093a 0xd5414d816b02ce 0x29e2008c0170b4e 0x140a00ec169191a) (w 0x25cc29f810303de 0x19a458c8a5512fe 0x292444f814b0cc6 0x10b41d88073094a)))))))) (q (q (q (q (q (q (q (w 0xd6c01384e50346 0x138421283ad096e 0xcc403d8ba3139e 0x108402e82370246) (w 0xd2028c09d0482 0x292421280b50746 0x27e46a583f114b2 0x1e403983b1079a)) (q (w 0x12fc286814b0072 0x108411b805d00a2 0x3064091809d04fa 0x59c0e38017007e) (w 0x7412081ed0b4e 0x2eba028c3550022 0x231402e8325079a 0x33ec32084bf07c2))) (q (q (w 0x5c008801d00a2 0xfc1aa816b0b4e 0xfe14c8ccc8023 0x2c5c03988771245) (w 0x364011802912ee 0x65418182d3016a 0x324c4958a4f02d2 0x27400b8d31148a)) (q (w 0x363c01f89630502 0x146126849d0b4e 0x307c6218d051929 0xa6c6474097849a) (w 0x144056cc1f012e 0x48c0f68011049a 0x11b405b86208023 0x40c6a58a2880a3)))) (q (q (q (w 0x273c48480470762 0x30cc41f40fd86ea 0x213433188ce832b 0x1f9c1dd86d2834b) (w 0x12941dc8d66838f 0x15c4a341ef8942 0xcc45d58c2c84b7 0x1eac0d7883886ab)) (q (w 0x26a425384a48723 0xcc44a980fd0762 0xe8e09184391b0e 0xf3641d83b90fcd) (w 0xec41e683310819 0x26a407e43e1894a 0x11c02b87e70662 0x3f633785e70206))) (q (q (w 0xe8c07e843907c1 0xf3425240fd8246 0x40c02b87e68747 0xe8c1e6c66f0bce) (w 0x2c241b989088747 0x2cfc581888d130e 0xe8a1f0c3311756 0x3f426183e10872)) (q (w 0x44418809d0246 0x247207ec0170b4e 0x1f9423485ad076a 0x20f43e887551042) (w 0xd843f4437f86fe 0xf0c3ee87470f86 0x1284252837f0772 0xca418a836286c3))))) (q (q (q (q (w 0x18cc1cf863f0c8a 0x16e402b83b904b6 0x1f4c3d487570fce 0x198c2f389451076) (w 0x28418ac3610cde 0x13e409183a3013e 0xd8e00885a70872 0x10244358a0307f1)) (q (w 0xd8c51883310852 0x3f400b8011093a 0x1f9c0d78d2e86c7 0xc54337860f0f52) (w 0xe8c04f80a106c2 0x130c63781750246 0x10e42d3801106c6 0x441b184c306aa))) (q (q (w 0x3f607e80170b4e 0x3f607e80111061 0xa6c418816904a1 0x1d8a07ec01101fa) (w 0x307a128c0570772 0x6e415a4315848e 0x3fc4bb8a0886c3 0x34e453a80b501b2)) (q (w 0xd8e04e849d192a 0x9f449581c51951 0xd8e18a836318de 0x9f45ec82d11255) (w 0xd8c261831518de 0x24aa1b1c09d1b0e 0xd8e1b182ff04f2 0xdfe53a8c95176d)))) (q (q (q (w 0x143c2608ab11b09 0x7141bf80d90062 0xe8e1408285048e 0x32cc1f4c4d109b9) (w 0x33e40d389f5064e 0x32b44a281f7016a 0x129433786630c1e 0xa140ba8bc71246)) (q (w 0x364546852a8843 0x6e401d89f503d6 0x10845ec82d1046a 0xa0412383a30986) (w 0x2d41b041eb893a 0x129433785e70202 0x1f9c02b883b0772 0x7ac14c82ff17b2))) (q (q (w 0x3f42d3801706c6 0xdfa0f5c1230022 0xdd40e289cf0052 0x5c1f084c3062a) (w 0x169c07e801103d6 0x7ba0f5c0111062 0xc2a0f7c83b079a 0x8dc0f782d30296)) (q (w 0x365c48441ef9b0e 0x2e8c2618375038a 0x5f4659809d03de 0x20c414d816b02ce) (w 0x3f40f585a7002e 0x300a008c0110246 0x10a207ec6630776 0x71428741eb8662)))))) (q (q (q (q (q (w 0x4621c801083df 0x15c69e80c30fb1 0x200a11ac10301fe 0x10aa1b0c71512de) (w 0x22421b1c4270ed2 0xcbc56e437f8662 0xf3662d861e8747 0x2cea008c5a30021)) (q (w 0x232c46684bb041a 0x1ce42898cff139a 0x25fc4b98919189a 0x129433186690cca) (w 0x1c7c2d3873b0772 0x1cac392873f0e66 0x22944e644218022 0x2f9418582091732))) (q (q (w 0x15d42c544a79892 0x21e44b986a7166a 0x90415c85910c3a 0x129c11b801d0616) (w 0x1cfc27787390a26 0x34e42d3873b0772 0x129e00887250e6e 0xd2a260cd7317d1)) (q (w 0x25fc34689cd119a 0xa6c26084b71862 0x13bc39c8513094e 0xee4399871f0e52) (w 0x1c942d3873b0e6e 0x1ae439e80110e7e 0x108408a8c3518ee 0x108621c80110e56)))) (q (q (q (w 0x270c2c482c50c2d 0x25cc48c8cff119a 0x198c334866512fe 0x114a253c5130942) (w 0x2c44396845387ea 0x1cd42778739094e 0x1cec39f87330e3e 0x13ce21c873d0e6e)) (q (w 0x14365178cfb0501 0xd2c2b2857503a9 0x270c2c488cb0786 0x1a34353849f119a) (w 0x30c4341897f11de 0x5f451741d58a26 0x75425b8ba306aa 0x1cd439684531622))) (q (q (w 0x1cfc399871f0e52 0x1cf427787390e76 0x13cc63b86b90872 0x4439284210b4e) (w 0x7562d180110e6e 0x24aa210cce10549 0x75439e824d1972 0x12fc64540118022)) (q (w 0xb8461a41d595e2 0x85c49944f3998e 0x2a22b2c04b092e 0x92414085611a3e) (w 0x172625e8cc7154e 0x310c36b824101c1 0x1ad42e4816d1a72 0x12f463781750aca))))) (q (q (q (q (w 0x1b8437286db0dde 0x15962d386f70df6 0x9246c18b4313bd 0x118469c86eb198e) (w 0x14425386b50dae 0x7b42b286f5137e 0x1bec37086db0dde 0x159600885a70dee)) (q (w 0x36245d18d9b00f9 0x277a03ec17d097a 0x118437586e908a6 0x159403e86f5094e) (w 0x1bdc37886db0dde 0x4437086fb0b4e 0x14341dc86e6894f 0x21bc34686e9139a))) (q (q (w 0x9fc0d7817503e2 0xc2c12486f50412 0x1bec2798cc70b92 0x442d386f70dc2) (w 0x13ce61a8d39022a 0x2a9c012854316d9 0x362463c8ba309be 0x2a422a1c17d097a)) (q (w 0x1ba467f858b00f6 0x187443c89b10d4e 0x150c37a85130b22 0x9fc18582410572) (w 0x13cc0be8237050a 0x49c61a86b51a72 0x1bec37b84a7022a 0x169c008849d0dc2)))) (q (q (q (w 0xbae175830a80f7 0x129e38280b90f35 0xb8c64a8d49154d 0x1ec37c42e185c2) (w 0xd6c6a7407b8022 0x364c34a8d610dd6 0x85c03e853d0b92 0x1b8435a8127078e)) (q (w 0x2a9c28885a70dee 0x1ec24e88850022 0x8dc2a1407d897a 0x1f469c814b0b92) (w 0x1be42d38011093a 0x2d2c442407d8022 0x283c58b86e70762 0x3841208281013a))) (q (q (w 0x355436b846d016e 0x1b8437d86f700fa 0x127437786db0dca 0x1f62d3807b0022) (w 0x1bdc37a89bf0d69 0x3322171c6e10df6 0x331c27989df0492 0x34e424e88850a1a)) (q (w 0x1b8437b805117fe 0x1ec17186fb0dea 0x13ce00885a700fa 0xae42c885770cc1) (w 0x8dc00e830b0482 0x144c5ff814b09e6 0x1bec37b86f500a2 0x169c03e82e30dc2))))))) (q (q (q (q (q (q (w 0x4437c801100f6 0x1ee00886f280a3 0xc2c11e81d91955 0x14403d407d85c2) (w 0x59c11b82ea80a3 0x384389407b82d2 0x247c262874f0f96 0x8de120817317ba)) (q (w 0x1b6211ec513106d 0x14d2028c01100a2 0x1a9c46688cb0696 0x1a144bf860f0d1a) (w 0x1bd40d7851319fe 0x1bbc26084b7097a 0x331c0e486e50db6 0x1b8437d829b0532))) (q (q (w 0x4402885a70dee 0x4437c80110de6 0x217c38740518b46 0x2fac04b41c9945a) (w 0x1bcc00880510df2 0x25c37c42e18022 0x4402882e10536 0x14669880ac8023)) (q (w 0x67426f4097849a 0x23540f940ad82fa 0xb8e389817285c3 0xf32008c5a30021) (w 0x12744bb87f5110a 0xd2e2898c1285d7 0x6bc3b389cd1769 0x1adc1e38718879b)))) (q (q (q (w 0x13ce4e18806898b 0x2aa229ac0c90bc9 0x20b43fb87150a26 0x31fc3d3454390fa) (w 0x1fec2a186bf0f4a 0x150e099849d110a 0x1c5c38c82170799 0x164441643cd8d6e)) (q (w 0x17044b983cd058e 0x21f4252866f0cd2 0x1e9c10b834a8acb 0x172637086bf0f4a) (w 0x10ee6008ae50875 0x163a1e6c4c50799 0x24641e682c7047a 0x19bc334866512e6))) (q (q (w 0x172441d81950942 0x43211ec83f0266 0x29400b45e58192 0x440a085e50c8b) (w 0x5cc0188d608cc3 0x2a9c4d584d31186 0xa04142824902fa 0x5c34ac4bd014a)) (q (w 0x19c55546db8022 0x2944e3836312fa 0x1dac4d381f08dd3 0x22dc36446ef842e) (w 0x23ec37786bf0d6e 0x128433786630c1e 0xfac1fa855912ee 0xa0414281750dd2))))) (q (q (q (q (w 0x12743f9882f014a 0x1b6c33081330022 0x90421d47338b4e 0x1ba414089fd07d6) (w 0x2ffc6b28885014a 0x1b6c399842d1ac6 0x198400885a7093a 0x2d440f8cee8877)) (q (w 0x18ec1528591100a 0x9042e483cd058e 0x20f21e6c5c10502 0xf3436a8391135a) (w 0x19bc334860f12e6 0x33ec0ba8923094a 0x5c0528281050a 0x10ec33081330022))) (q (q (w 0x21ec31d43cd8b4e 0x90467d8c011322 0x2214052828113fa 0x10b46b18bff1aca) (w 0x169c008849d079a 0x18ea1e6c6610266 0x15945ff8c011652 0xfd441989770b92)) (q (w 0xa04537824107d6 0x150c25f80a5118a 0x1984099843b079a 0xf362d38011093a) (w 0x5043fc80a50bc9 0x230a0a0c3cd0022 0x7d428880470c46 0x1b4c37782170ed6)))) (q (q (q (w 0xa1433781750c1e 0x1fe40ca80a50942 0x6562d380111076 0xcc455389231645) (w 0x294142842909b6 0x358c5ff8d65110a 0x169c24e8195085a 0x5040998011079a)) (q (w 0x1b4c0278948832b 0xc9c4918d591ade 0x11b4052842906aa 0x10b46b18bff110a) (w 0x4cc0ca84c3047a 0x169c008849d0282 0x5061e68831079a 0x1fd20cac1450659))) (q (q (w 0xec424f866f0b82 0x35d4030810f146e 0x25dc44282eb1aee 0x35c1474061893a) (w 0x164088810f04fa 0x8f625e869518de 0x343a175c0591749 0x184296852b071e)) (q (w 0x44408780a5005e 0x1ec11e805905d6 0x5040088145032a 0x2943f940618b4e) (w 0x1840c18285047b 0x5140f6819500f6 0x442030c0110282 0x60e02c807b814a)))))) (q (q (q (q (q (w 0x440a280610ff2 0x12f426040618282 0x656033888e8283 0xfd406b896719dd) (w 0x1861838060879b 0x10ee08680290221 0x4400b84c1814a 0xd4400f406180c2)) (q (w 0x1b4a1a8c07300f2 0x7a41ca452b99b6 0xe560f6884483d3 0x145226bc4d109ad) (w 0x206c5ed4515844a 0xcb609f832c8a5b 0x319a2a1c2470d65 0x57430b456584d6))) (q (q (w 0x185e09289128b93 0x34d2311c12519f9 0x57c68646618232 0x38608e80e082bf) (w 0x1722359c169191d 0xb0452f45c9899a 0x1ba609a8a628db7 0x432377c11d1a75)) (q (w 0x293c00e473381aa 0x93404b8b3701aa 0x18400881ed0ff2 0x934682803e803b) (w 0x76030801d0ff2 0x230c01583030569 0x25c0848c4e812f 0x1ccc00e80610022)))) (q (q (q (w 0x4400e80a500c2 0x760ef81728023 0x35ba030c5a30021 0x1843f6409791fa) (w 0x2f438e41098b52 0x232c2638c0483bf 0x20442898cff119a 0x2f440147338e9a)) (q (w 0x5e449b474d8e2a 0x1d9e0bf8c6e8ec7 0x1cc23b4c3a505c9 0x1dae5bd86cb1a9a) (w 0x12823fac06918f5 0x210c409483788c2 0x310a422c1450292 0xc5612684bf062a))) (q (q (w 0x2bb2431c32715b9 0x158c64e486b91f6 0x2df4233858b1006 0x304c4074877858e) (w 0x52c0a786f30d9a 0x21dc4738bd0829f 0x139c2fd816490ef 0x246429c88cb0aea)) (q (w 0x87c334866512e6 0x1b3443e88cf0436 0x21dc38a814f0296 0x1f343a8880f10b6) (w 0x28020a7c1151032 0x86e1fa866b13c2 0xf8210fc1690d5d 0xf8659f8ba3032e))))) (q (q (q (q (w 0x1e7440881951a89 0x211440b8813101a 0x5260528149028a 0xd6c2fdc3f508a1) (w 0x18844d9845b12ee 0x204416380b70a26 0x1886388879d0e62 0x19ae16380b70549)) (q (w 0x204a357c0611029 0x1ff2310c8170c42 0x2042422cce908a6 0xc9243bc79d1a8a) (w 0x25144444385870a 0x248c6c086630796 0x285a1e5c8151322 0x204c42e88071246))) (q (q (w 0xf2e62683cb0f4e 0x1dd63ba8061102d 0x286443dc69b14dd 0x40bb487d87ea) (w 0x56c2f486110bee 0x131c2658c308003 0x73c12b81890002 0x22e430c82a703ee)) (q (w 0x186c4dd860b035e 0x606185df0bc6 0x30a20adc061101d 0x2f42318c2111fa) (w 0x95e0ad82e48313 0x23d2265c04f1171 0x18ca2f4c04f19ae 0x1aba2fbc0570002)))) (q (q (q (w 0x125a357c2e50b52 0x56c1f94497824e 0xc4285852f0636 0xc546c781c5149e) (w 0x1abc2d485a70b46 0x168c357824d00a2 0x56e2d4825680a3 0x169c2d186950291)) (q (w 0x14445be4149860e 0x7242ef8aa71232 0x24043194257813a 0xd5412087db0cd6) (w 0x25dc12bc2570502 0x1c4425e887d0ffa 0x1dd43ce85a70c42 0x1cc418381150b46))) (q (q (w 0x424357815b0292 0x14417280610b52 0x20444228876862b 0x1b2c3ce880d1026) (w 0x2a9c4b9853286ab 0x40c46f85e302ea 0x16fc68843f3813a 0x7d46c9860d0ffa)) (q (w 0xfcc142817502fa 0x210c0258355097a 0x1cc418a814b0d96 0x1dd408a83070292) (w 0x169c40981090b46 0x14417280610f3a 0x5260ad86af0b52 0x1ff44bb811704ad))))))))) (q (q (q (q (q (q (q (q (w 0x1c4425e887d0dda 0x1cc43ba879d0c42 0x56c35781490982 0x16a42d181090b4e) (w 0x95e02882e500c2 0x204c4218ce706a9 0x15c22987da862b 0x203442f81030ffa)) (q (w 0xdf42e3803686ab 0xb1410681d70cee 0x33fc28087330976 0x178c4dd891912e6) (w 0x20440d785130bbe 0x106415c89b2806f 0x273c0b4835b0062 0x11c02b87db0a1a))) (q (q (w 0x315a0ebc039020a 0xb43548b9f19e6 0xfd44e5845506b6 0x2d407d80c30ffa) (w 0xe401b835503ae 0x274376831500da 0x3743ce880d05ca 0xde40988110a26)) (q (w 0x5cc69c88431a89 0xa040be8cfb0492 0xb944088037050a 0xde3ce880d1026) (w 0x210c673804b07e5 0x2dac4f3406d8d96 0x34e4297897b0636 0x26ac55381e900da)))) (q (q (q (w 0x20342d388130b46 0x1842d486ed097a 0x5cc69c807c80db 0xa14140817d0492) (w 0x95c01b84bd00da 0x1304398880d0eea 0x169c0ad86af0292 0x1842d485a30212)) (q (w 0x106201bc05105ca 0xa6c14c83510052 0x1bb431083150086 0xa6c62f814105fe) (w 0x13043988037060a 0x2034357815b0292 0x14417280610212 0x16a42d385a30eea))) (q (q (w 0xb3c1688cca806f 0x9344b181791256 0x75401f40438b46 0x168c126804305fe) (w 0x2f6a021c0371062 0x5fc13f83a5048e 0x31840da8d0280a3 0x133c028830505fe)) (q (w 0xdc2d380430d0e 0x1b341a586f28087 0x824419882d105e 0x169c01b85a3045e) (w 0x1b6124852c80a3 0x1f61d88aab1245 0x3ee1ba8d971555 0xe0c46083f510e9))))) (q (q (q (q (w 0x3ec3d188330e6e 0x7e463c807d1ae2 0xa0413f809d03fa 0x1443f984c100da) (w 0xc24111822f1062 0x10c01b85a70b46 0x1b602187a280a3 0xeac03ec0330405)) (q (w 0x4261d8892300d2 0x14444e38559029d 0x6dc1018bc300d2 0x20cc40d882f19da) (w 0x1fcc13e85a900da 0xc2c1248c4702f2 0xdc02885a31062 0xddc25f406d8b4e))) (q (q (w 0x2d440189cb1716 0x20cc42d8a490706 0x29408487a30e6e 0x1b4140809d0fe6) (w 0xdc02185a90b4e 0x20c4028830b022a 0x8dc5f2406d8b46 0x360c0a0c2490a2a)) (q (w 0x52c0a28c4702f2 0xc2c08a883100da 0x168c01b804300a2 0x1e8c0e487368293) (w 0xebc6b7866f0bce 0x12fc5fe85610846 0x80c0e18cc30066 0xa0404e814900b6)))) (q (q (q (w 0x51462381790282 0x454418806d0296 0x169c2d180510616 0x311a028c043006e) (w 0x2f7c606406d82f2 0x15020a0ccc30406 0x199441988030b82 0x1e8c25287370cde)) (q (w 0xae402185a310a6 0x169c08483030982 0xc043f988310282 0x13046b8803700a2) (w 0x51602883030fe6 0xd420a4c05b066d 0x5e402d8203004a 0x1441808303188e))) (q (q (w 0x16a44078145006e 0x115c5fe83ca80a3 0x142c3b5852f0726 0x84014802d01da) (w 0x15a40e182c3008e 0x10c2d485a313d6 0x88c1848209013a 0x130c1338301045e)) (q (w 0x2e442678bdb0492 0x5fc343827f074a 0x205402885a7006e 0xe942678bdb0492) (w 0x1440bf827f0d0e 0x10e01b85a90b4e 0x1cdc46086ef0e29 0x2f7c0f480470832)))))) (q (q (q (q (q (w 0x6dc46981090406 0x2fa401f84bf0a2a 0x311c0a089d504ee 0xa6401b85a70b46) (w 0x10c17f8307060a 0xdc1d288310fe6 0x16a44078043060a 0xdc0218305074a)) (q (w 0x35446128726806f 0x10e09c86c0807f 0x1463c9813b0dc1 0x12fc084c5431885) (w 0x1cda0a2c24d149e 0x128433785e701fe 0xdc24e85aa8297 0x56e4778c58829f))) (q (q (w 0x301a0eac0d11691 0x10e437141d78772 0x5e40ff896283f3 0xb6416e802902e6) (w 0x9340df8ca5056e 0x245c1e983a883fb 0xdcc22c84570846 0xdc3dc41ff80ba)) (q (w 0x8de4418830841b 0xa543114257847a 0x9de37986cd0e6e 0xee402b85dd0b05) (w 0x23c58a429b842a 0x128416f8039011f 0x17444778361015e 0x1f84314862d03fe)))) (q (q (q (w 0x1cdc14a829b114e 0x2a413b881b0de6 0xb9412b8237013a 0x1cda12bc20d029e) (w 0x27411b42c386c2 0x35406780d90586 0x242c192425784ae 0x216c12b42c38656)) (q (w 0xb7c6054257893a 0x4d409d803f0dae 0x53c01b8257022a 0x69c5df420d841a) (w 0x1bf212bc2b70566 0xbe217fc0d5019e 0x83441743018c0a 0xc1614a86f8841b))) (q (q (w 0xa5442f884f114d 0x1e8c39b86f31006 0x7fc14d87e0860f 0xc1c13b881b0e6e) (w 0xdc11e80a90f72 0x27410682e5029e 0x8f631788a683ff 0x129413bc2951641)) (q (w 0x1ee424e885b0de6 0x164033892305ca 0x33d2089c0370226 0x129425085b90786) (w 0xefc14dc439013e 0x229c31688ef10e2 0x1cdc40182950142 0x1f3440c885b0de6))))) (q (q (q (q (w 0xb9424e83070ea2 0x19bc2be823c860f 0x8f610a84a50ee2 0x15fc29f85bd114d) (w 0x1ee2184c2150af6 0x7fc0898037060e 0x2584486430b841a 0x1f8218ac45b0902)) (q (w 0x115c1ad837304b6 0xc2212dc215062a 0xfbc16187e10772 0x10b400b84270852) (w 0x1ee440d873704b6 0xdc0ff81130616 0x44e10682e5029e 0x4ec01f89930d69))) (q (q (w 0x10c37141ff827a 0xfc08a89930087 0x44c0ffc11503fe 0x4bc3714113806e) (w 0x1c9a097c0c90e0e 0x324183425b9a46 0x85440184c90e2a 0xdc08987b90f46)) (q (w 0x20c2183c20d05ca 0xc5422887f307ea 0x1ee40188215060e 0xb9401b820d0226) (w 0x83624e885b029e 0xc1e2168427002d 0x4d401f80c90dad 0xdc3dc820d0276)))) (q (q (q (w 0x1fca089c82f0226 0x83608980651186 0x6fc15b824d1061 0x128415c808e8617) (w 0x198c01c82f7015e 0x69414a85d10c4a 0x3fc37985e1109a 0xd8a047c09d06c2)) (q (w 0x16e432a83ed07f6 0x217c4588007010e 0x28e433783eb0bce 0x696061849d0942) (w 0x189431c851916b1 0x3fc524884d0786 0x14642758584862b 0x2474317869f09ce))) (q (q (w 0x16b433786670d32 0xc5404f80a10536 0x117437980c3052a 0x30c04781a508be) (w 0x1d443f985871006 0x2aa047c8190f9a 0x116c24086f312c2 0x23a0d2c3f508aa)) (q (w 0x1e8c39b81a510b6 0xdc3dc87f31062 0x53c106830b093a 0x28dc3f0408f8226) (w 0x2f7a0a7c3b10772 0x25cc5a981a58412 0x129433786690c5e 0xdc3dc814f10b6))))))) (q (q (q (q (q (q (w 0x23c0178113093a 0x53e69287b2811f 0x96c09a81290df9 0x1ebc094872a841b) (w 0xa6e240845484b7 0xc2e08a8925007d 0xc563dc81290e6d 0x23c08980370615)) (q (w 0xc2e09d86d68227 0x4be09780c9026a 0xdc0478113007e 0x44e15f80aa811f) (w 0x31a2047c08f105d 0x271c1fc831d0812 0x311405280671106 0xcde3f987371186))) (q (q (w 0xd821a5c03310c1 0x6fc441809d10b6 0x51415982b705be 0xcdc24e8831049a) (w 0x12fc2cf8108866f 0x42612682b70382 0x11841aac2c10451 0xd8e2cf808e86c3)) (q (w 0x1e8c3dc83611066 0xcde19b837d806e 0x12e404985490a15 0x1b2049c1c306ea) (w 0x32ac1bd43cb845a 0xcdc401437b8386 0xf4e1a1854a866f 0x20c422a83f50fe5)))) (q (q (q (w 0xd544194337866e 0x5141f9c7a30f72 0x20c401b833708b6 0x268c1d3433786c6) (w 0x289c2cf8c4287f3 0x23c1268a41005e 0x114e25f8831066e 0xdf6229837d1005)) (q (w 0xfce1f985b31005 0x275c04e885b0295 0x114443e845b08fa 0xfd406b89670062) (w 0xdf405a849d0fe6 0x52e19b8831097e 0xbb40b48bf1166d 0xbc067892b12f2))) (q (q (w 0xdf6126859f0062 0xbc285851f07e5 0x20c40a5837d0062 0xdf601b808f066e) (w 0xc4014802f1599 0x23c19b837d08a7 0x15142b6437d8296 0x126c18e84111402)) (q (w 0x14843f983f508a2 0xbc068850b0a3e 0xcdc24e80310052 0xdf4418814b011e) (w 0x4f409d86b48297 0x1ce4614872a866f 0x52c01b81fe86fb 0xfc01b812e83ff))))) (q (q (q (q (w 0x4be0a5803703fe 0x1eda0a5c69b0921 0xb9a0ffc7350252 0x222c15242e787b2) (w 0x126e316861f05ee 0x1b9a25cc2410b21 0x30bc14144e78242 0xa0e5d1855909c2)) (q (w 0xada275c0d714b9 0x824623450d837e 0xf3c1f889c48a2b 0x85446e451f8792) (w 0xfa4581452d914e 0x93406a892c87d3 0xdc42614533989e 0x29fa29fc3e11212))) (q (q (w 0x152634d8a6f0bfa 0x1ddc04ac3bd0129 0x1e443be878b0d7a 0x4c435a454b8f1a) (w 0x4b409b86b68b0b 0x16162c286d68b67 0x21022dfc2cd1385 0x16fc3d545c7974e)) (q (w 0x177638287a50f4e 0xc921a2c3450849 0x16f417a45fd9046 0x181606a89f68b7b) (w 0x189447d84470f01 0x19564ac82e48c43 0x1e322c2c5b30b09 0x82410182e5042a)))) (q (q (q (w 0x1fa4614880a8ccb 0x77c40546679072 0x1a564cf82a683bf 0x23d2279c4f31009) (w 0x13ca34cc35f035e 0x24644a58667088e 0x194c0c685ec8d5f 0x2c9c12e81cb099a)) (q (w 0xbdc2c683ff07da 0xffe2898c6287db 0x1ecc3dd87af0f82 0x1cea266c7bd0e0e) (w 0x1cac39c86fd07fe 0x2341f643ff8e5e 0xa9c35782a502b2 0x189448c861b12ba))) (q (q (w 0x334c1f6c5df109a 0x1ada2f6c3ff19a2 0x111a329c1250236 0x217c32c86ef8186) (w 0x88414a86da8cb3 0x1f9436287af0dce 0xb0458f46db994e 0x1d4c40e87bb106a)) (q (w 0xc441af89190c4a 0x196450985df109a 0xb044e1473390be 0x2acc36786d10d82) (w 0x197c47d85e70d4e 0x27421383eb0dde 0x2aa399c0c30e66 0x1eec37a87358582)))))) (q (q (q (q (q (w 0x29463447539022 0x1dc605586e68ed7 0x205c3e0813d0945 0x1c9c39a86d88eeb) (w 0x96c3ed481d8e62 0x204409487ba84b7 0x214e09487b2908b 0x1ff43d987350dd5)) (q (w 0x27432e849a8e6b 0x214e429872e90c3 0x21c639f81230df5 0x189405e88fb1851) (w 0x126c3328b270e06 0x11c04e865d034e 0x17b466c8a811a12 0x13341ff8ce10582))) (q (q (w 0x270c3c645ed86be 0x3422332c8fb0d4e 0x1c9a43ac35f19c2 0x45e38386e3022e) (w 0x1b5a43bc1af05c9 0xb1c684487d8242 0x1eca444c35f017a 0x4ec37d488b972e)) (q (w 0x1ecc16084f2911b 0x228602788f4913f 0x1536403854d0e75 0x23ec1af86731851) (w 0x89c172467392fe 0xe4c34d8498914b 0x2222464caa5097a 0xb0453d48cb835e)))) (q (q (q (w 0xa5437348cf835e 0x21d60d7887491a3 0x3354319824110a9 0x1ce438b80570236) (w 0x21561608ce110ea 0xd9a43ac4cf18c9 0xc7424848d39222 0xb043b848d58636)) (q (w 0x169422d87db0f5e 0x23960d78a7a91bb 0x16442818aaf0889 0x23ec43c835f035e) (w 0xd84408459192fe 0xb0459386250b22 0x3f607e84a291cf 0x4a47ec3bb009e))) (q (q (w 0x244e071890b988a 0x125448984c10025 0xd8436549138b4a 0x18944d08b24925b) (w 0x60c3a982c10b22 0x239c109892d027e 0x125422d891305ca 0x116c39a88dd0b4a)) (q (w 0x4dc36545918b4a 0xcb419bc3370dda 0x169424a85910e6b 0xfac0fc8b648b23) (w 0x1ed43bc80a5084e 0x1ed23a9c7b306be 0x60c3bc48ad915a 0x1d4c08a88ad0d82))))) (q (q (q (q (w 0x116c46e85910f76 0x2a9419a45918b4a 0x10a420584910726 0xcd646a80a5084e) (w 0x169c2c885a50026 0x11140528ae88b23 0x1dd433188fb0f22 0xd7c40b8c5d0daa)) (q (w 0x1e423a9c32d0fd2 0x116c3a98839066a 0x164440585a5092a 0x8a43ed43358b4e) (w 0x1d4e6be8ab28b23 0x52a3bac8530ff9 0x52e55284bd0726 0x234a456c9110abd))) (q (q (w 0x234e312862710f2 0x23761dd88f71565 0x1e0c66c88611851 0x8a4430c0c31022) (w 0x239e160881d0b22 0xe9240ec45b1039 0x244e17289118466 0x34243c181af101e)) (q (w 0x2114061812906be 0x239c45d825b103a 0x1b0212dc45b0582 0x1ed446e86331226) (w 0x1de43dc803f0186 0x30c614865f0bce 0x1ebc3da87270f76 0x1bba12dc45b04b6)))) (q (q (q (w 0x1cdc18bc0c3062e 0x142c0d387b90582 0x102c24883930712 0x96c0a58a0107d6) (w 0x169419a88d508b6 0x1ecc429835484b7 0x169422d825b0ffa 0x12dc43d425b866a)) (q (w 0x96e2d3825a903b 0x8cc3c8894307e5 0x350c319804705ca 0xa7c333865f0bce) (w 0x1f0409488dd0daa 0x1fa439f880b0186 0x20ca422c45b102e 0xcd42d288450296))) (q (q (w 0x35e212dc5a704b6 0x1b6a19ac7af0582 0x1cac3be84c1028e 0xa7c2a587788db7) (w 0x211625684c08a97 0x1994614454b8a96 0xb0405e81310d9e 0xe164b383848ccb)) (q (w 0xe141f58acf0f15 0x199438184850912 0x13043bc878d0582 0x96c36d854b022a) (w 0x12245d3454b88b6 0x1c0c4b38425090a 0x144c56788d707d6 0x1e34160878b06be)))))))) (q (q (q (q (q (q (w 0x1302332c45b0ef2 0x19942a5887b828e 0x152e12d845b0db6 0xb0456783eb0709) (w 0x1c9c39c84850912 0x1b6c2a583ff0e76 0x15ca1ffc25b08b6 0x157c308841704a6)) (q (w 0x6b4120808d07d6 0x2c7415382a50dde 0x1a9c31785c111f6 0x1ebc19a82c10d62) (w 0x116c3ee87e50fc6 0x17b4367408d8186 0x3e432983ed1566 0x48435a41ad8186))) (q (q (w 0xce4399812504a7 0x158c2ae84cf064a 0x1a9c152858d0482 0x1bbc32f88fb0b82) (w 0x1214244838507d6 0x30c12d845b035a 0x2dac4ab41ad8582 0x8ac4ac84f7004a)) (q (w 0x12ac2568c4700b6 0x303c42a82e502fe 0x15c32a433588b6 0x10a404e8105008e) (w 0x1574267846f065e 0xa942c682410ac6 0x69c2ef85c10d4e 0xc5c357865f11f6)))) (q (q (q (w 0x12241c283eb0dde 0xb040d68335090a 0x30c07c825b08b6 0xb940c38766835b) (w 0x162416284b70b92 0x1a9c56784fd0d16 0x196c47d83eb1362 0xd7c2898c29070a)) (q (w 0x1ef43dd84850912 0x23433281ad099a 0x96c22d83ff0186 0x6b6607876a811b) (w 0x2940d681430bc9 0xa943ad858c835b 0xb1416087b8858b 0x197c47d85c10d4e))) (q (q (w 0x6b439b80c30dde 0x1a6c53783eb0f12 0x23622d808d097e 0x1bac09082951649) (w 0x18bc3c088450e5e 0x2343d9889f0d62 0x301a046c25b08b6 0x1a9c2128945064e)) (q (w 0xee456789c307d6 0xb163c1878d0f16 0x23612d808d0b55 0xdc3be43178b52) (w 0x1a9c2c08538866b 0x144c33986630d1a 0x1e0c3c6878b0772 0xc5c19a8037058a))))) (q (q (q (q (w 0xb16046825b08b6 0xb1418bc0370f01 0xd6c2e1408d811a 0x15e459242c587d6) (w 0x3134317811b190e 0xfac45b81ad0cbe 0x28043c487150f72 0x23422d8c0f1192)) (q (w 0x2b6c28882c4866b 0xb045528a71058b 0x116c41187bd105e 0x2a94162838487db) (w 0x340442f42c588b6 0x111c1f58427013a 0x1ac435385e711f6 0x1d443e68819163e))) (q (q (w 0x30c46987b90186 0x11bc0d68339189a 0x116c16287891036 0xcd4242848907da) (w 0x310a0d6c25b011a 0x2c04214816d04fa 0x2a9425e832f0a5e 0x1de43dc846f058b)) (q (w 0x12240d682c10f6e 0x6b612d808d066a 0x45418a81830d99 0x203c3dc83f3027a) (w 0x6b40a5829f0f12 0x133c62141ad811a 0x16a40d6431582e2 0x1b9c0918d6e866b)))) (q (q (q (w 0x1e221f6c7db0e56 0xcd40a583f3806e 0x2dd20d6c08d035a 0xb417281e500ee) (w 0x1ac41ab834f0c1e 0x5fc2c7852f10da 0xe4c0f4832f02ea 0x152453f8b010a22)) (q (w 0x23043c08803154a 0x7a6400845b0582 0x1ecc40185a90295 0x96c04681ad03d2) (w 0x2cd41938a3c811b 0x25fc4b98c0709fa 0xee435386ad128a 0x6b61af89c30a26))) (q (q (w 0x7a64e189051851 0xcd62ef861b0a81 0x1cfa1a7cc110e75 0x11c476809d020a) (w 0x1e440bf8959050e 0xe4415282e50482 0x34242f385c1034e 0x20e4333835f0cbe)) (q (w 0x116c46481df12ba 0x2343f4880b053e 0x1cfc090865883bf 0x1e4404e80a50df6) (w 0xe1419783eb0852 0x77c242848908de 0x234405882b08b6 0x4a45398a8083bf)))))) (q (q (q (q (w 0x198c4468c2086af 0x52c41c835f160e 0x1fa422d81df102e 0x23441e87c11016) (w 0x16a4046883304b6 0x1b5409c86fa83bf 0x198c6108871065a 0x52c41c835f160e)) (q (w 0x116c0ef8495102e 0x1fa412d883d1016 0x2360468833011a 0x46c43e41df8952) (w 0xffe2ac828684b7 0x133620888d50881 0x1ea046c1df011a 0x2bd439c407b808e))) (q (q (w 0x230c071811083bf 0xdc3c144fd814a 0x1506289868a8a73 0x152e3ec83b9100d) (w 0x28722a6c54d1069 0x6bc34a45e586be 0x1f8c15f812d052a 0x1ebc5d4870b0dce)) (q (w 0x109c0528b848bdb 0xa7c4b0849a8c23 0x196439546658f12 0x27433246678fb2) (w 0x19ce22386590cba 0x1ebc39581250d89 0x1a562d0808c8d17 0x1e0c3bc81350e05)))) (q (q (w 0x1b6e3b587888d5f 0x12fc57784930636 0x5ac2688ac48e67 0x167c0464751899e) (w 0x10a40238ad08ed7 0x20b405284fd06be 0x1f84401845b0f12 0x31140178958908b)) (w 0x17b417289350efa 0xbdb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,86744375570441421967319054),(1,1805979736741134342),(8,1135013221251162159),(9,1491103),(10,931039717146520359992090361896),(11,214),(14,1067478468093370536),(27,1581239),(31,105563720261665),(33,864770299802419233),(40,864793389546553377),(48,106115153797167),(54,100617126535337),(61,968374535937318927),(62,111612242813070),(68,777456570030584210928213245992),(69,205517995937372218446829543430),(70,76171292748756839694975035),(71,131956831871073),(72,703177750965524787600633831443),(73,132506923425967),(74,309519165923708233881460408337),(75,12803121364321205714976),(85,436899745752383513),(86,1040455771018895529),(93,129207784546474),(95,117570471193471488694116358),(96,122407096840658888262115334),(99,702640713217089569),(102,1445681871819456526),(105,106115422740637),(112,2535548817783202240660741470543901),(125,76171182131336742020923534),(126,240188175867049786649616719886),(131,1026924631440031901),(132,73451135908162981282046106),(137,3579082717203458662425),(139,864778000343236641),(151,15436537953),(153,85771571437601),(160,1094495120404119727),(162,9298253514315453096090),(164,129204428857489),(165,76171292811814381907845338),(167,8043645193034236928064),(173,15827815375332908326944),(175,32341200937675475013468207),(176,2170381255323172849328379369218082),(178,14905419600110310195234),(187,161630893957126),(192,8855477611151536537768),(193,968374535937319057),(194,1035927981598785678),(196,279806791223248854758038175773),(202,8523422700980246143126),(210,96218677207089),(212,1013430326238879898),(213,2170465435547780508135207559380998),(214,4685546137609459657245335354990652),(216,1342104577880981547),(217,1342130966160048171),(221,1139539913509134509),(227,1089984369185792081),(228,86446239585456102966550550),(232,212523165492200682788326650029407069528578917757329434),(233,1085496716705767594),(234,1026941125121343645),(235,100949475383920686996774982),(238,13577312602188029632529),(239,856725235175516114528133308446),(244,309519165923766794971609792538),(245,1040450275608486038),(247,129207784521915),(252,105559626555456),(254,9335147001363360571567),(255,1031429878388105249),(262,864778000343506977),(264,102816284008621),(269,4929207435027467398317500863725768),(271,8929061902373466005673),(276,4612122918173140287520),(280,72846045570359781772984464),(282,5801308950768048777592174132060182),(283,1035930730914758806),(285,8855301948225745174700),(286,34155733468824325874638880),(289,123615100291544634567647238),(290,168228769128466),(296,279803768576604364068803043350),(297,648554082684100624),(299,463043377573595008880301309966),(301,85766269313055),(302,114859759342597481028821024),(304,128150416794022560659816468),(306,103916131229862),(308,1103507265045233832),(313,134702725243058),(315,13023910258534118588441),(321,330794342172799683370721218246018749218966),(327,1094498968896454834),(331,127007620407462),(333,1139531116342124698),(353,626466576730762747728709083290),(354,41875611087040789124636490781003686071),(368,14508844018487257410519054),(369,810742502202245148),(370,1425454),(371,132505849684113),(373,120407261962385),(382,11806479192865420779552),(383,102814739316764),(384,19647258394225192691089440),(386,16240877625),(387,14094090329),(388,4169365025010022211616),(389,702614872546091036),(394,138554774429874),(395,14631313498),(396,1085496717980950733),(404,179225227747334),(406,10671595665),(410,710651029405472784137509625887),(411,123154966519841),(417,1441220604597805088),(418,972895731106586825),(421,13960339627),(423,8855491084563197567006),(424,6494010606653822582924),(426,4612122918173140279328),(427,240188176272882659873069162527),(432,4612122917623384465440),(433,139103657451617),(434,990912328437964954),(435,1032515441575152628765896966170),(437,1139539913509396685),(445,138554237534383),(446,856725236946700783730016108570),(447,69823878775441777262977166),(448,96768768655375),(449,309514329630138465305336471574),(450,73450766910246507417059532),(456,9298212957725321977899),(458,1080969473349263407),(461,1418650926796947470),(465,1040450275608436759),(466,127005875372207),(485,132503433502889),(486,1094495120403980438),(487,1026944424327389391),(488,73451135912689123112706255),(489,3568289389565677743199059641352937964952633376),(496,8929305122594753274063),(497,1080981022584717456),(498,1080987069898670224),(499,86867928883230),(500,1080990919330308294),(502,106394327572162324791525454),(505,1884353),(508,8892357580805170086086),(511,8966140052949014200470),(512,3689722655297255940114),(513,12953501792),(515,86744375574962615928217629),(518,114363102445713),(524,6936786507619185672332),(528,94906506713487256108621874),(537,117269494144196338226946082),(541,10738720918),(553,132506923163803),(562,113811266068650),(567,1026944424931295389),(569,1094498417932353582),(577,1139536065151606984),(586,1135030266232520860),(587,12987016787981636984849),(589,1059731987518848873676346228762),(595,8043618171433854951451),(604,11585361481450796834863),(605,2900067),(607,15705358563),(608,118209782218911),(609,16242262243),(610,8855139796093801996316),(612,29319808829428677921341469),(613,91277847339953085911261201),(614,1135030266232520921),(619,1094502817254269082),(627,927784408554151967),(628,9298140900131283918875),(629,120410416078998),(631,1094503917570736158),(633,940906974040123966614305194044),(634,1080992019110232231),(635,131957033337000),(637,76171182131347189461901482),(638,8154429255115492008078),(644,72543814313632103021019278),(646,102816284008602),(650,11745411121),(651,14020088509750865256508),(652,11806208973589042167833),(653,122105197422654854925770786),(654,3309667),(655,73450656270314461604733078),(660,708167595791243854139286085654),(661,1089984369185382415),(662,34154552733070276633559054),(663,1135039063399170220),(665,1094492919501873311),(666,113810192195741),(667,1292559484488859662),(668,15033966688),(671,73148867564292370530435279),(672,896306371543924372040243961903),(673,8966135536155247419546),(676,623995230898868873924032831688),(677,8855419053355559501905),(678,7018308004812538888719964559761467),(680,129206173704365),(683,16443400371),(690,103916131229846),(692,129204361674911),(694,1058466322915647630),(695,132501755133982),(696,13023964301730452537376),(697,138554908508340),(704,940940819941187561208723243088),(705,124523528821360612035919904),(706,85771571175457),(712,554659401891660909035727061024),(717,16443482301),(726,1751936541212688390),(727,37783101309053563100954672),(728,1769950939722170374),(729,702640711069343769),(730,14315123789751604543522),(731,1823994135250616326),(732,1842008533760098310),(733,15089887040847405711394),(734,1661864000654606384),(735,114852565058373786924490781),(736,3547451),(737,37782916774058281973399612),(739,601708682971479263127449272524),(740,563014281495674920),(741,1765424249612419078),(744,3449113),(745,3514649),(746,3547417),(747,6973711525362110013470),(748,3416349),(749,10552217703737335218207),(750,7707939643711617683618049972248634),(754,109412398870107956041179215),(755,3547423),(756,304929226402487328758542961326874851360785),(757,262473513392659557448776220706),(758,38884604653134077310457711420840198203),(759,851283146058317978),(760,3187043),(761,102816485294234),(762,3186983),(763,32342123337929554871451679),(765,1094495670428688586),(766,1080980472493310064),(768,3350827),(769,3187015),(770,123707608785041),(772,1040455771153162409),(773,3481903),(775,3547439),(776,73450582442805770187128991),(778,3219811),(779,2398346971400487747601),(780,94904624852840169098043423),(781,3416379),(784,11843791580102031720474),(785,2398328957001978265617),(791,3547457),(792,1657386792527536176),(793,86441553765684210439553055),(794,14942313105852063088706),(795,27808651518889292021841934),(796,15052993570294320398402),(797,11585118278274758623261),(800,118211393167510),(801,102266997989527),(802,12282224791),(803,3023183),(805,3481935),(806,3514703),(808,3689727162745442861074),(809,702640711069343775),(810,1040432130646196270),(811,34155733486843123370377230),(812,27808651527885493341773846),(814,3514715),(816,34156102417216046910119953),(818,1059746192618973083170769207322),(819,4422075372648214174119228535472150),(821,11585118260681968443421),(822,63169953139549035506647062),(824,11806208973589243494429),(825,38218469162522974323035586651310252058),(826,34156139261156903793066016),(830,2974017),(831,2973999),(832,32342381650910976496189482),(835,1080990919330029743),(836,1032515441575152628214060523546),(837,7600923336367873310753),(840,127008023118031),(841,32342381650910976496230442),(842,73450545571837270508027963),(844,264946674421302480245042307086),(845,133605831188693),(846,2656650938473884303366),(847,3449209),(848,133605831123122),(849,24181431311140196295327758),(850,23879015370781403396653070),(852,1026942225773822109),(853,1292583126337929242),(855,1008911881862348833),(857,76171292807286590339997865),(861,309514329630174494103362068497),(877,8486475169637231820959),(884,4612122915974116999197),(887,12765561280206010277919),(912,1013423729169260689),(921,2821375060959355365172322723379689075116335260),(922,1008893738242023457),(928,1094504467595583690),(932,851283146125410461),(934,1035947771532107803),(936,127008962429102),(937,264946977058585738679398121489),(941,133605830336563),(944,8966104026902922125513),(945,8670811988390934077609),(947,8855477611151603654824),(948,127005875372078),(949,73451135867647629213679675),(950,103366643802269),(951,34156139369260888915304480),(952,7600495458114960105532),(954,8265123235304366096417),(1015,127558852329543),(1016,14206428078128464511811598),(1018,1058472370632253615),(1038,1135040711592919139),(1051,12987070831177367224352),(1056,1094495120471548102),(1057,8264925050529462878257),(1058,38884584378153020957902770199210467410),(1059,12322934001327489499206),(1060,125359158403281),(1061,113813011112078),(1062,3383583),(1063,2629919),(1064,1445673074652561430),(1065,8043645194133748531233),(1067,1292568831210160160),(1068,19647258394216945615585302),(1069,15436873817),(1070,131956428636249),(1071,10551947470165694996502),(1072,318541515769219509869926084386765379207199),(1073,118761684787223),(1074,96768164479022),(1075,1292568830941724704),(1076,8264979067335235330075),(1077,15237573604870793191453),(1078,1094503917638443206),(1079,3383599),(1081,1035947773545144347),(1082,1925349),(1083,95664692748331),(1084,3383611),(1085,1013428125940572305),(1087,8855148803293056737310),(1088,13893165238),(1089,8966153550553756844182),(1090,15034138713),(1091,1058466873409683663),(1092,309517351981630540618521722909),(1093,981890278393331745),(1095,8523422700980246069390),(1096,8412692695292820635790),(1097,1026937277166215368),(1098,1058448728581857422),(1099,114363102486726),(1100,1026937277300465809),(1101,128649974521913),(1102,1035945575932575886),(1104,24181431311148993462222865),(1105,1094477526137757846),(1106,132503030833198),(1107,11806425149669892284448),(1108,8855419025868775497821),(1109,2482463),(1110,94909679945346522674585626),(1111,100067437764751),(1112,10551947470165694996494),(1113,86441775180659589822799886),(1114,131952738099312),(1115,12765561280206010277917),(1116,11142315338119512449038),(1117,1008911880251637793),(1118,1013423728900579470),(1119,1013406134097330321),(1121,968374535870169230),(1122,1094498968695120022),(1123,11806479192865622130736),(1124,76171292811814381706494108),(1125,309517351981630540618521763869),(1126,1657386792527454249),(1127,309517351501898090115840081937),(1128,113254932684857),(1130,1135030266232520905),(1132,1445688469694529562),(1133,1080990916444282979),(1134,29319845682366284873023505),(1135,14508844000472858901004302),(1136,1044962122311065775),(1137,19647258394216945615552526),(1138,264943047090355745753244368913),(1140,932341340871843994),(1141,8117414163180929892500),(1143,3514721),(1144,2892097),(1145,1445708812874547232),(1146,24181431311148993462222862),(1147,1292586425543950368),(1148,3121473),(1149,3383643),(1150,29319845682389375690997777),(1151,1657452763560935472),(1152,2580767),(1153,86322065391674),(1155,594245071879327059109264850984),(1156,1040449725382910154),(1157,118209245339802),(1158,29319845722916825407553568),(1159,71635164107590728847581198),(1160,1085494516071653521),(1162,1040432131183337622),(1163,1139536064883155144),(1164,3416445),(1165,117659825176744),(1166,14315123807345938333762),(1167,1135006073687965820),(1168,113811198918822),(1169,1080977169931051089),(1170,96218006151322),(1171,133606032556210),(1172,16309330098),(1173,12617998514),(1175,102816283885727),(1176,1589797059895312398),(1180,96217939001494),(1181,102816082550934),(1182,1062978718233223343),(1183,1094504467595583658),(1184,19647258394225192422604814),(1186,3383631),(1187,34155733468823776722681870),(1189,3416411),(1190,1094503917571162290),(1191,1040449725382910094),(1192,2744607),(1193,13960339654),(1194,120960977617103),(1195,1044962120432017583),(1196,1040432130981970062),(1197,1040443126635159694),(1198,1134992872366907451),(1199,1035913680564756539),(1200,1035930179346112573),(1201,1094477526137757862),(1202,19647110820264355939139598),(1204,102816149790879),(1205,113812004274351),(1206,1035930179481075739),(1208,72543814295617704243101838),(1209,3481969),(1210,123617277192009961460531234),(1211,1135030266030686301),(1212,129206173802669),(1214,1080987070167130256),(1215,3383659),(1216,94905289007684416478355482),(1217,11806208971939372072977),(1218,19647110820272602746191886),(1220,792727553399988360),(1221,3121515),(1222,102816753819802),(1223,19647258443769736931311642),(1226,247607957051759260403119570950),(1227,11142315338119445266446),(1228,19647258394225192691040270),(1229,1080959577744744497),(1230,927841589400035343),(1232,12214345785),(1233,1085492868750647503),(1234,15772434587),(1237,15772434575),(1239,9335079442422691348680),(1240,3481963),(1242,103915594293390),(1243,96218677321870),(1244,10551893420373096783894),(1245,3416427),(1246,72846045714492564115300508),(1248,1080943079768596527),(1249,14020088508102268911676),(1251,1035946125889749142),(1252,1013428127551529110),(1253,1094495120404332698),(1254,13577366650333239574576),(1255,1040449725315760270),(1256,8412728729038447386839),(1257,7084252354570109820987),(1259,8412710711340798935190),(1260,8412710711340798976150),(1261,1085485721589465289),(1262,8855301946026721869968),(1264,1026944424662982860),(1265,100615380688935),(1266,12886417581),(1267,73451099037217024275710150),(1268,1026944424931451080),(1270,126456253759655),(1272,1094477526070509718),(1273,1094477526070542490),(1275,123705729695889),(1277,129206173646957),(1278,1094495120471548054),(1279,824254950418817166),(1280,8486475169637500305608),(1281,1058466322915647686),(1282,118211594494102),(1283,8855202846491604951089),(1284,1292586425544015904),(1285,9335061411529963667552),(1286,1103513866007642316),(1288,1094498968359362743),(1290,1292566082363932698),(1292,14765744338),(1293,11806479192865420607517),(1294,13356005721448725102666),(1297,104576031414278396255133725),(1298,1094495120404332701),(1299,134702725243050),(1301,29319698112917294823981070),(1302,10551803340134145040406),(1304,1040449725517127830),(1305,12765709902292852490266),(1306,1013413832088191132),(1307,13960339611),(1308,29319845736440270149648410),(1309,87971601817742),(1311,1657386792527601705),(1312,1099011914909311159),(1313,136128068075627420567365118791552516448262),(1315,29319698112943136233275424),(1316,29319698112917294823981078),(1317,1876178),(1318,1058466323519676623),(1319,1094503914618151066),(1320,1085494518957400233),(1321,1585320400450560032),(1323,126455716888743),(1325,1085463728873414798),(1326,113810125045910),(1328,1589839395724034140),(1330,111611168940186),(1331,309514329630133965006056054801),(1332,34156139369260889183813712),(1333,9298253512116161364118),(1334,76171366576262230496919726),(1335,1135040711928479954),(1336,76171292811814382176207058),(1339,824256049930616982),(1341,23878683284360327426474001),(1342,1058470172011749578),(1343,9298240006267967611082),(1345,7600923328665922953231),(1346,104576695564619044209549341),(1347,1139544311555645621),(1348,1711436585125773369),(1349,532377691032703401500782886926),(1351,15975290227836303171606),(1353,34156139261164601313984526),(1354,1508759207657734176),(1355,29319845686895725909377038),(1356,240188175867049786649616834577),(1357,3579082724901046706193),(1358,29319698112943135964528654),(1359,120410617757883),(1361,69521536631065378811396296),(1362,133606502392039),(1363,15839617250),(1365,129206576603278),(1366,1040450275608510671),(1369,10551893412126692425745),(1370,827009236169709322316370542671),(1371,66498742218954119836770444),(1372,8117522243524672831628),(1373,104576695564622343550132250),(1374,24181431311140196295327761),(1375,1058460275534569670),(1376,34155069322960886986653713),(1377,133603280773303),(1378,8560329705972183711912),(1379,37783101309053012942479389),(1380,1094503917571219669),(1381,1932094823784398874),(1383,309519165923766794971811274812),(1385,1292568831210225696),(1386,19647258430245742634549270),(1387,1089973376687325334),(1388,1085496717980852429),(1389,76171292834334579537576138),(1391,120960977617099),(1392,1878069771875745852),(1393,13577366650333239771216),(1395,9298140877039728304144),(1397,34155991687204313848217632),(1398,12765709898993713274909),(1399,1139544311555875029),(1401,113813011087535),(1403,12323893258702270578760),(1404,11806353092076122865689),(1405,12064490416065755627535),(1406,1139536064882999453),(1407,2744641),(1408,127008761258150),(1411,8377170021389043374715695199281226),(1412,8929264583050610270409),(1413,8966203116541158547657),(1414,1139544311555612853),(1415,138554908508349),(1416,9298140884736309698590),(1417,37783211944482009621430304),(1419,29319845686869884500394006),(1420,8855419025868774957083),(1421,777500098112323837167787278395),(1424,13023910258534722691104),(1426,11806479192865622130720),(1427,11806479192865622065184),(1429,1445708812606111776),(1430,7160225445169943149278860122120266),(1431,1932097572362125344),(1432,8412701699742960402574),(1433,1094478076094898330),(1434,111225787599529900205940815),(1435,73450729886136926427529384),(1438,279803768724178326555694850080),(1439,1044962122311327951),(1440,1085463728604979342),(1442,1040449725382910150),(1443,8892371093253319475216),(1446,10551947470165627813902),(1447,129207784571087),(1448,1044962122311000233),(1449,111232981829703800906448928),(1450,8265136760399987286172),(1451,123616834470152191827386402),(1453,3689605547961170067474),(1454,264946977058585738679398146062),(1455,1026942225639629000),(1456,1711489362825216060),(1457,1585388571379564576),(1459,12214607961),(1460,1094478076094881962),(1463,1040428282691272873),(1464,1094503917571096746),(1465,15100985468),(1467,1585367130902855760),(1468,10551947455322220896270),(1469,711654512695975969),(1471,19647258443765338347929626),(1472,9298023808193931870364),(1473,9298023808193931911324),(1474,1094498968359354550),(1475,96218408771726),(1476,1585388571379499040),(1477,1094498968963571890),(1478,8966135553749580988598),(1479,2028404386888390116774549011972102),(1480,1040432681274695830),(1481,309517351944682983435171766286),(1482,1040455772025569454),(1485,11806208973588706598929),(1486,67707557569739948162424879),(1488,1040450824424702118),(1489,1040455773166624934),(1492,8043708243427744768027),(1493,15369691343),(1494,8412692696942356586638),(1496,1630414672719790122),(1497,1044962121573064870),(1499,76171182131347188388020378),(1501,6491118844266153468700924303376398),(1502,1040450275608436886),(1504,1040450824827379878),(1507,927828394320977935),(1508,13577312602188029493265),(1509,8892398125847945208020),(1510,7600896314770914394139),(1511,8855274911783164182555),(1512,12987070831177165439005),(1513,1085496717980573866),(1514,12322934001327489499150),(1515,7600923336362504347663),(1516,133052987965608),(1519,96768768688283),(1520,846779546095444138),(1521,9298212923638247186507),(1522,810742502202261534),(1523,864790096045736000),(1524,1135040711928258738),(1526,1094503917571063974),(1527,1094503917638443174),(1529,101716571013289),(1530,121510666354899),(1531,11806425149670160719904),(1532,842269349196808334),(1533,1914091971288039472),(1534,1135026963334570077),(1535,85768417255452),(1536,119853277724761),(1539,12322906976431257542726),(1540,12322906976431257542670),(1541,103366643679391),(1543,1135028616763613340),(1546,972895731106365598),(1547,102816149790865),(1549,1026944424327389329),(1550,120960977551517),(1552,12987016787981905813536),(1553,12416573609),(1554,86867928686625),(1555,8043492043707663343646),(1556,12765628834750780792858),(1557,990912328639144093),(1559,131957033476281),(1562,86871888371745),(1563,1094503917571219657),(1564,8523233530552564129959),(1565,6863017556719449718934),(1566,72544072590563283458965672),(1567,73450914556265487358607560),(1568,12322780866295170981919),(1569,1135040711928217778),(1570,968374536943952026),(1571,11812593830),(1573,129208119705630),(1574,15771877406),(1575,968376736504078478),(1576,103366643802266),(1577,9298167934925336166493),(1578,1080977172481187921),(1580,12987016787981637378080),(1582,9298086833846011830353),(1589,7084252339176946802713),(1590,11812593819),(1591,1080990919329906854),(1592,837769592356200475),(1593,96218006151325),(1594,8265069165717538734161),(1597,1058472370632253582),(1598,8634098664021563957402),(1600,12765628834200420999194),(1601,13355924648408021327914),(1602,8265006124671691874448),(1604,1026926830597660840),(1605,9298253512116429856951),(1608,8412728729038313152669),(1610,124806650757288),(1611,8412557571359201657000),(1612,1089984369185923153),(1613,111613048217770),(1614,1099011914909573335),(1615,123615100178952994213257234),(1616,66498483964537087903039633),(1617,129207314825403),(1618,1094478076094898346),(1619,8855491110951476633678),(1621,1135036313881682090),(1623,62266653421680964301078556),(1624,1040432681274720431),(1626,106113476067358),(1627,539769061058762446553242501160),(1629,1040437628540108969),(1630,127004197077022),(1631,8523364137141049614495),(1632,8375664084311025746090),(1633,133605361377451),(1634,19647258430254539801411598),(1635,98967590600728),(1639,927840490828922958),(1640,981870484633411611),(1641,86446239585456102966550542),(1643,8265123242997524987979),(1644,264946977058585753522872246294),(1646,1053944579600277547),(1647,12986944727088527310877),(1648,711654509138894875),(1649,6862891406993494630427),(1650,100953939941889617062133774),(1652,264946673646399610962649014289),(1653,1008905284121591904),(1655,8966144560948835467414),(1656,1008859097451470879),(1659,8265069139324829949967),(1667,1099011913835569335),(1668,27808651491857247890653210),(1669,94907429095759373452927002),(1673,122408351372412926619615298),(1674,1441205211435073561),(1675,126455515504777),(1676,9298240006267967332527),(1677,9298212975316300472413),(1678,122407096840672632358789126),(1680,139104664117426),(1683,134702725243035),(1684,32342344752912628957028366),(1685,123315045737123898500644930),(1686,1026919682966642856),(1688,9298253517067184988343),(1689,10551803340134145040398),(1694,7600896314764337471503),(1696,8855491099955487432747),(1707,1080962878159519856),(1710,981883686357368922),(1712,1094503917571096749),(1713,138546787393625),(1714,102261091672122),(1716,10551749296938616537105),(1717,8523418197380820164758),(1718,5801393130689613225708247631265823),(1719,12987588805058301231136),(1724,940910601039015841510602686524),(1725,601708681643106455508897849408),(1726,10588913034053053702170),(1727,264946977058585738679398121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c3c581890f05 0xffc34348558f1a 0xafc24d43ff82fe 0x198c6b787b50e22) (w 0x2d422388fb0cba 0xfac0aa80591186 0x215405284270982 0x2f415f8d0890ab)) (q (w 0x1c1c0c487bc90e3 0x21542f6487d8f76 0xafc05586ea8bdb 0x17b43d9870f0ffa) (w 0x45426086ae8bdb 0x23422d87330bda 0x1df22f6c76b0d2a 0x2bf41978429014a))) (q (q (w 0x2cb461047338fbe 0x1e343c5878306be 0x2cf414a86f090ab 0x2bf42fe880d0f6e) (w 0xffc21482e5065e 0xe1422d8855014a 0x2dda1ffc48f091a 0xee41af8b070cc6)) (q (w 0x13043c6878b0f06 0x1ccc22d83ff022a 0x10a4052878087ff 0xffc4008afd065e) (w 0x2342f6876b0d2a 0xfac42285ec87ff 0xa7c1ff84bf0c22 0x1c2c15f877087ff)))) (q (q (q (w 0x21822f6c7db0f5e 0x1ed43888731057e 0x1c5c08986f48bfb 0x35bc33188fb1852) (w 0x44e67085fd10fa 0x1ed4388811b0e61 0x44c2f645fd841a 0x126c3c041138bfa)) (q (w 0x308458b88ef013a 0x201c15f8cd10772 0x1ecc38787fd0e5e 0x1dac2fe81130fb2) (w 0x44e1ff869508b6 0x1cc457e83a319b1 0x116c40687db1022 0x199c1d18afc8bdb))) (q (q (w 0x77a1d1c45b0fbe 0xe8c04b81df8dde 0x12341c283eb0bda 0x25e22d808d091e) (w 0xc9c4078847105d 0x27432d84290c96 0x30c1af8cd91852 0x25c3f08737105a)) (q (w 0x33c4398409788b6 0x123601f87b50747 0x44c1ff8695012e 0x8543b440978ed6) (w 0x200c5a981138412 0x19a43c0862f12e6 0x214c1dc8c210cde 0x1f643d987fd100e))))) (q (q (q (q (w 0x1a541ff876b012e 0x1654552409788b6 0x10a404e865887ff 0x13bc1c2832f07d6) (w 0x1d34565866489df 0x1ee4052842707d6 0x23422d83ff0f12 0x13bc19245ed812e)) (q (w 0x12f4269839315de 0x13be046845b154a 0x37c048835d0801 0x23ec2ec84470892) (w 0xa5417b86250c4e 0x206438a89610de6 0xfac5008339053e 0x1cdc3dc87e10ce6))) (q (q (w 0x116c2f68ce109de 0xffc4074091812e 0x244046848b012e 0xe4c57784928123) (w 0x1ff206fcaa5097a 0x24604680910b42 0x1b6c1aec31b16a9 0xffc046440181be)) (q (w 0x111c1b18788888f 0x2460488097011a 0x203a223c1c305c9 0x25c04683ff0b42) (w 0x244200820c8893 0x112424e808d012e 0x83424e8734841b 0xd8c3bc80910892)))) (q (q (q (w 0x23404b844907fe 0x2460488449007e 0x1ed204bcad31459 0x2e52106c3370086) (w 0x100625e8363865e 0x3145ea8afb15ed 0x1ce41be835f180e 0xee40ef83110e3e)) (q (w 0x2342d1809083bf 0x12a41ae84408123 0x23d21bec0910822 0x13f4023805918ea) (w 0x4842fb44498fb6 0x8540d784490e62 0x1e0c407895705ca 0x1bb43ed881119ae))) (q (q (w 0x112461b880e8893 0x204c57e8353068e 0x1dac048880d0f6a 0x1126046837d0916) (w 0x16c425d81590a05 0x2c31e80c50c2a 0x211c57b8c29061a 0x198c4a288fb12fe)) (q (w 0xd7c1dc8657093e 0x2e3c5877d0f1a 0x255c2508b2105c9 0x1b9c3f0813b052a) (w 0x23a062c7af0fca 0xa8449844ef92ae 0xcdc51c849f121a 0x1641f583951246)))))) (q (q (q (q (q (w 0x29427e89d7008e 0x77c2a642a188b6 0x179c4a288fb0c66 0x3094250866f0cc6) (w 0x2f5a0efc45b0542 0xd7c32b804709fa 0xb940ef87bb0f7a 0xd1c00580c509de)) (q (w 0x110418f833906a6 0x244208842d08b6 0xdf4247848b0ed6 0x1e22005c449011a) (w 0x110461b80c5811e 0x244224800b0822 0x2341be848b0ed6 0xb944ab87808017))) (q (q (w 0x1bac14a8b3d1006 0x2bf41a983471116 0x1f643d987fd100e 0xdf4245800b1002) (w 0x244046845b0ed6 0x2464ab82e48017 0x2a0efc9a105f5 0x29b2005c08d0b46)) (q (w 0x2363c48a41049a 0x1792150c5a50929 0x25fc5378339896e 0x2b3c35383eb06fb) (w 0x1e4c3d382cd0bba 0x1e5c3d287ab0e0a 0x1e342df87028893 0x189c48c87910f16)))) (q (q (q (w 0x123e3bc89a105ee 0xa5450d83670c4d 0x1c6437b873b1632 0xd3c02b8256893f) (w 0xd9c6bc858f016a 0x85417c86271232 0x101c6b64367893e 0x1fa438e88390e7e)) (q (w 0x1c9c05c81e8880f 0x1ebc3de87bb0e0e 0x1ad21b3c40706ce 0x101e09681310c0a) (w 0x1b5c17f89f70b65 0x1bf2203c0f9080e 0x1de224fc6d9025a 0x96c24f44ef880e))) (q (q (w 0xae46054117822e 0x1e4212dc4c1091e 0x1de42478703059a 0x99451a448f88b6) (w 0x127e495817f0422 0xae424f836708e5 0x96c247824d1256 0x2c1508449181e)) (q (w 0xd9e24a84ad08b6 0x5145208d271885 0xd9c25f848f049a 0x116c00582a10892) (w 0x1b040c184ee86cf 0x101c37187070256 0x12542568367022e 0x116c00582a10892))))) (q (q (q (q (w 0x1c0c08d872286cf 0x262c2df44078ef2 0x1c143c987a70bca 0x11263cb87a50f56) (w 0x3052247c4ad0929 0x13bc203425b84b6 0x1124683848f04b6 0x105c34d843d096e)) (q (w 0x116c15083670816 0x2a8a12dc4950016 0x2c3d143678816 0x142a203c25b1192) (w 0xe242038449838a 0x23241b384990726 0x96e12d8c0f092a 0x1baa1b3c1a705c1))) (q (q (w 0x8241d24407825a 0x2fdc23982f90f02 0x1ac43178495181e 0x202c38782cd09e6) (w 0x200c403845b0f66 0x1ecc38782a1080e 0x232440142a184b6 0x1cfa12dc25b0542)) (q (w 0x1fa438e88391446 0x12542d4825a8543 0xd7c1de88a084b7 0xe543dd87bd0d82) (w 0x11ce47c8bf6880f 0x1e74247c35f11f9 0x1e5c3d282e50d7e 0x12542998012892b)))) (q (q (q (w 0x104422044999216 0x1e6c2998780893f 0x2c22d813f0932 0x96c2d280e3022a) (w 0x13be1dd8a988933 0x8cc3b683a50eed 0x1694074800b02a6 0x3020a9c49904b6)) (q (w 0x8d4080851b0142 0x19bc31785e705f6 0x359414a82c90942 0x34f43ce86e10452) (w 0x1e7c3ca87930e4a 0x97421944f38e8a 0x17c431786a705f6 0x131c25d865f11f6))) (q (q (w 0xd7c349844502ba 0x1df41f589a10f16 0x69c1268c150ef2 0x116c27982b50566) (w 0x38c07481150016 0x1264172825b0b4a 0x2ccc3c0415382a6 0x3a400581530f36)) (q (w 0x1694266825b01c6 0x1eac599879082a7 0x2c07480e302a6 0x12404540e384b6) (w 0x23ec1ce84451852 0xeec2518663128a 0xcb435f404986be 0x1d1406e80f90092))))))) (q (q (q (q (q (q (w 0x24443bb408b8f2a 0x22c39284ef0d7e 0xd7c2d2879d08b6 0x1e5c3ce80510f4a) (w 0x22e005825b0b4a 0x1ae20a9c0cb1249 0x1ce4394871f0092 0x13bc1af878a8093)) (q (w 0x1e0c3be80490d7a 0x54c06e845b02bb 0x96c2d280e30116 0x6fc660425d8016) (w 0x5fc4b18c8b13ca 0x976045825d0933 0x33aa263c17b188d 0x131c48f8be70452))) (q (q (w 0xb6c16b82b908b6 0x169412e82330eda 0x33aa12ec25b0116 0xb6c263817303fe) (w 0x22ec119876d05ae 0x38c045815304ba 0x1e02045c25b0b4a 0x2c3cd81ff8932)) (q (w 0x169424a408b8116 0x8a43c1425d88b6 0x14cc15c87790f22 0x2d43a944959816) (w 0x574109824d04ae 0x20443da86cb0e62 0xd9a263cbc70fb6 0xae412b8ca5016a)))) (q (q (q (w 0x1cac36285910426 0x1b3a1b3c24d178e 0x133646e81011afa 0x2ccc277c2b90451) (w 0xd9c02484cd016a 0x123c3604049978e 0x1b521b3c7af0f76 0x1243f48839091e)) (q (w 0xb94263815d06ce 0x9742d280dd092a 0x38c12d800b08b6 0x60c3bb40498116) (w 0x124071845b09e6 0x16943d5808b05ca 0x180c194415d8016 0xe8421980a1076a))) (q (q (w 0x25140ef89b9073a 0x19bc331862f0bce 0x15c36f84390942 0x8a416487850e86) (w 0x116c172878b06be 0xcb43c1877d0e46 0x96c04585a50092 0x1ca045c7910ef2)) (q (w 0xac3598239033e 0x3ac16d82b702e6 0xc5456180e505ae 0x38c12d808b049a) (w 0x2b0a024c15d0092 0x1ce3cd878109de 0x202c3d985a50ffa 0x126005845b0092))))) (q (q (q (q (w 0xe8a045c0510f39 0x38e2d287b50e6a 0x169419687350085 0x38c01f825b0092) (w 0x1e24021c25b0092 0x12406781088093 0x10c005825b0f46 0x12404687a28093)) (q (w 0x10c25f869b0016 0x28fc2e440438b4e 0x26c435385e50b12 0xb2c32d88fb12e6) (w 0x144c1af8acf088a 0x122464883848093 0x160459a40e3890a 0x25fc477868d0d4e))) (q (q (w 0x3ae1dc85130d06 0x1e74075881d0bc9 0x1e9c02483eb01c6 0x1e5c3d287ab0f26) (w 0x1792084c45b0f42 0x1e340aec65b1362 0x1e443c5835f088a 0xfac22d84b70efa)) (q (w 0x5ec083876c8473 0x208a083c46f1602 0x12640f87b70092 0x8e43be8791020e) (w 0x1264254838507d6 0x41e244848508b6 0x18946bc82f5080d 0x7cc303886f1232)))) (q (q (q (w 0x67c4c48395178e 0x69c35982890476 0x3a417282b702e6 0x33c15c82d705b6) (w 0x10a411c80a51586 0x11bc071832f0ab2 0x41c22d84cf1922 0x41c1b1846e81c7)) (q (w 0x1df43c8804901c6 0x38c53783eb08b6 0x166c5614049890a 0x16ac07180491482) (w 0x2c12d80430212 0x1f8c65384fe8093 0x11cc4e140e38fd2 0x41e561878081d3))) (q (q (w 0x13c4364801b06b1 0x16bc6ae83b1077a 0x41c15c82d705b6 0xcbc0ff8765042a) (w 0x200422d8c9108de 0x201c40287b31016 0x1cc29988528037 0x116c00d87fd0f02)) (q (w 0x1f643d9879b1016 0x10c12d800b0092 0x19e430081b08037 0x287428084bb039a) (w 0xd7c28981ad01d6 0x1e943d587a70f3a 0x1260f6845b0f2e 0x16a402482d30ed9)))))) (q (q (q (q (q (w 0xb9400887768093 0x127c60a40118f3a 0x1ce16982b30ab2 0x1062075c11510a9) (w 0xacc12582b5004a 0x3aa083c2d3019e 0x1a6c3be81070882 0x34c067845b00e6)) (q (w 0x12400882d31586 0x2c02185a911aa 0x6c18b825b0036 0x443b687a28023) (w 0x1e2200dc00b04b6 0x10e25f859b1482 0x1e8c021801b0119 0x2c00884bf0d36))) (q (q (w 0x2b0c072850c8023 0x52c3d1401b849a 0x1e8a021c00b0022 0xb1400840499616) (w 0x11bc3bb80490f46 0x4412d84891922 0x10e021800b0f42 0xadc00d85591829)) (q (w 0x54c3b680e5176e 0x169443a89e1095a 0x440e0825b0912 0xe4c1c4893c8037) (w 0x1ce0948c208093 0x102c20b8d070f11 0x6c0a580490922 0x152200dc0430022)))) (q (q (q (w 0x1e2425e87510802 0x6e2d2801b0022 0x6c69880cf0289 0x6e021801104b6) (w 0x23620584111401 0x1e343c180730e45 0xe2422440738efa 0x235404684910726)) (q (w 0x341a008c0110296 0x42046c40b082e 0x1684008c0430036 0x10e00587768037) (w 0x1eea069c3ff0021 0x42072c70716ba 0x127c42a40eb8b3e 0x116c3be87810d5e))) (q (q (w 0x3ae075801b06ba 0x2c1a083c0130e45 0xd7c61086630882 0x442d080de8213) (w 0x1ae2075c0eb0f12 0x1c8a098c6fd0262 0x45460587830252 0xb94216823c828b)) (q (w 0xee4331876d160e 0x4c3c6807306be 0x1e043be87830f16 0x10c16f845b154a) (w 0x16542cf80eb0916 0x512039c7890022 0x122c039804305be 0x1db2021c01101d6))))) (q (q (q (q (w 0x10c3bc407385be 0x1ce2021c0110b46 0x104458340eb984e 0x1e9c61081090cc6) (w 0x1e741ae81350b3e 0x4422d87050b42 0x1e6c3cb835f0f26 0x128a084c00b0f4a)) (q (w 0xee4583866300a2 0x2cf404887a280a3 0xd4c1a386e1052a 0x167c04587a700a2) (w 0x4242458afd0f3a 0x1e5c3c987a506be 0x2c22d87a10f36 0xfb2028c0430022))) (q (q (w 0x1ebc3f286e704ee 0x9342cc892a8117 0x146021801100a2 0x2c02880d30f45) (w 0x2464278bf68017 0x238a069c0a51105 0x85402b81098572 0x1ed440987311586)) (q (w 0x22c441809d011e 0x34c2fe80d305ca 0x6c06f84930092 0x442cf808d08b6) (w 0x6e021800b00a2 0x2c00d82df1585 0x10c01b80110086 0x4632981308017)))) (q (q (q (w 0x6e2378c911611 0xa1c1448241131d 0xb92021c17f1722 0x47c36040498406) (w 0x3fc42f8ce280a3 0x23602681028117 0x238a069c863073d 0x6a06fc04d0442)) (q (w 0x4c6413801b88ee 0x51621884370c71 0x52e458884f1649 0x1da20a9c2090ed1) (w 0x54a0d6c209042e 0x7d20d8c2f917ee 0x5d40bf87730a56 0x1fbc1cf41ff8f1e))) (q (q (w 0x7fc3f3852b0473 0x25144b981dd09ca 0x1f9c312862b10de 0x77636982211932) (w 0xcc421484b10875 0x1fe43c780a51062 0x1fe443d878e8477 0x1fe4260878e84b7)) (q (w 0x7fc49d8ad684bb 0x18940ee886f05ca 0x96c12e811505f2 0x1efc41885a51076) (w 0x1fe43c780a5006e 0x169441d41dd8476 0xdc3df822103ff 0x8540ff423b8f1e)))))))) (q (q (q (q (q (q (q (w 0x1b4c45f877303ff 0x29401b87bf0476 0x20fa11dc7f90f1e 0x1c6c166825b8b42) (w 0x8ec0ee825d0286 0x7763c780370f7e 0x279464b818702ed 0x16dc14282870bf2)) (q (w 0x28443781f502ea 0x188c312809d013e 0x494025821305f6 0x18243b184c28477) (w 0xa1c4f28c970332 0x259212ec17f1722 0x8244ac8277808e 0x97404e8c47037e))) (q (q (w 0xa5411d82e502fe 0x1d5c3e988270df2 0xdc3df81251062 0x1b4c0ee873d0f1e) (w 0x1894592825a8477 0x77439e8125109a 0x1efc37c82950f52 0x2b5a159c78f006e)) (q (w 0x5d456b42c582fe 0x189443781f5062f 0x1dcc02582131306 0x1cf40928831058a) (w 0x1efc37c829503ba 0xb16369878f006e 0x11c4048373139d 0x234081885f0fce)))) (q (q (q (w 0x1ea415982c5013a 0x1b4c09288310476 0x1e3c3fc80370f7e 0x261211dc1dd0e7a) (w 0x1f9c02b81ff83fe 0x77439e81210662 0x1fe401b87bf052a 0x20c40bf877302ea)) (q (w 0x22f43f342b38f1e 0x7fc162c04700ae 0x5d40bf87730566 0x1cf4090823b1062) (w 0x1efc37c829503ba 0x26a0ffc78f006e 0x2d407780f304ca 0x33c07942b38202))) (q (q (w 0xbdc59282b90f52 0x20fc159884d0c4a 0x10f44f085a1008a 0x209c0a68131096a) (w 0x1cf4090823b1062 0x1efc37c829503ba 0x7fc3c787f9006e 0x27a421f8bbc8263)) (q (w 0x40c5bc809d1012 0x1cf43fc8831104e 0x286c12d42b383ba 0xa540ee873d0242) (w 0x96e3c780370f7e 0xe741d083b70651 0x115c31f87e706b6 0x28440485b90a7e))))) (q (q (q (q (w 0x2de415980b50106 0x21344a281010206 0x4c438d825b0c4a 0x48441887570fa6) (w 0x1efc0ee873d0df2 0x20ec3c787f9006e 0x34c08141318b4a 0xace426894504b7)) (q (w 0x229c194cc4705c9 0x10f43f382b30c4a 0xec460d83d700de 0x11c2d2883b0262) (w 0x1cf4090823b104e 0x1efc37c829503ba 0x7fc3c787f9006e 0x229c104886480df))) (q (q (w 0x1f9c159862505f6 0xec460d83d7087a 0x209c2d281311076 0x77439e81210476) (w 0xdc3df86f9052a 0x1bc0ff878f0ff2 0xb1419887e68263 0x70c26142b380ae)) (q (w 0x2564102823318de 0x4c415982e513fe 0x20c43c781ff00de 0x8ec0ee873d0ff2) (w 0x15c4a787e680df 0x8543df4131808e 0x1bc40a878f00c2 0x7761fe865080c3)))) (q (q (q (w 0x1bc40a84390df1 0x8ee02b839e83ff 0xace1d9845f0945 0x1e3c162c0370f7d) (w 0xd664a88bd486a7 0x259210fc199043d 0x1cf401f86f9052a 0x20545c88cbf013a)) (q (w 0x1fe41a982ef00de 0x8041048959008e 0xd763c7883102fe 0x29439e803f12c9) (w 0x1bc40a878f013a 0x2cba1b1c35305de 0xbec575862d0af6 0x20ec369813d078e))) (q (q (w 0x98c5ec8227044a 0xa241b182870332 0x804023820906ba 0xd4c037881512b2) (w 0x1e3c418817f0ff2 0x209c12e8ad6827b 0x1e3c418817f05de 0x8cc369425d86a6)) (q (w 0x25943b387e7009a 0x130c10489cf052a 0x1cf437c803f043e 0x6fc0e18c470066) (w 0x97404e80a50056 0x20c43fc817f027a 0xbbc03788150f1e 0x14dc081403f86a6)))))) (q (q (q (q (q (w 0x1be210fc04b027b 0x1bc40a825d8276 0x2943fc435d86a6 0x1be21b3c78f0e7a) (w 0x130c1f042918522 0x1f9c02389cf06ea 0xfc3b9836700ae 0x1f9c3fc83d91062)) (q (w 0xd9c01f877300ae 0xe140988830870b 0x1fe41b3803f0ee6 0xe260ff84a4870b) (w 0x17419883ad0762 0x198c3fc806f102a 0x2741c28103109a 0x12921d1c36706ba))) (q (q (w 0x97c28d43b78872 0xa5468a8363015e 0xfc3b983530eae 0x10e431285e10ba2) (w 0xd9c04e8103109a 0x1fe437c835d070a 0xd8e412806f102a 0x18d42028295015d)) (q (w 0xecc21c84a106c6 0xe8c3f383b7076a 0x1bc40a87d3104a 0x17842e886f906a6) (w 0xe14081884d0cc6 0x20c41b3835d013a 0x1174161880886c7 0x20fc4a98a3707f6)))) (q (q (q (w 0x71c1e28d130c72 0x7fc25284a10762 0x1bc40a87d3104e 0x62c12c81650b76) (w 0x7343ab862311be 0xd4c30b8213043e 0x40c4268663104a 0x1dcc1b186d30096)) (q (w 0xd9c1ae809d007e 0xf041c441cd8ff2 0x40c4268663039a 0xd9c1b186d30096) (w 0x1bc40a809d06ba 0x2e3a0e6c03f0ee6 0x7cc041800d0316 0x183c081810103ea))) (q (q (w 0x20c20c5c2590bce 0x73441387f9111e 0x62c02380570fce 0x1f4c41282fb05f2) (w 0xfc3b983530eae 0x2054252866f0c5e 0x223c3fc425980de 0x734413883100ba)) (q (w 0x1dcc161c2130da6 0x621aec353007e 0xbdc12f80b3067a 0x10cc2e680a30516) (w 0x3c2d680030b8a 0x26e411d81010106 0x83c1ae87e700ae 0x17544a282590426))))) (q (q (q (q (w 0x19bc331862f0bce 0x1d5c3e98825094a 0x1dcc1a9806f102a 0x167c41f4003807e) (w 0x28e1a982c90033 0x179c4dc80830b6d 0x2cc05086f88167 0x209417b80a30a36)) (q (w 0x26e41a987570fa6 0x1f9c01f87730bce 0x6469582288147 0x1bc40a87d3104a) (w 0x1d5c41285bb06a6 0xfc3b9820b041e 0x1be2059c35305e2 0xd4c05180b30516))) (q (q (w 0x205400187e7076a 0xf4c00c40a380de 0x2094051866f0942 0x1dcc1a987570fa6) (w 0xc3f383b5007e 0x52051c06f102a 0x16ec33d828d0ace 0x167c41f8d2b1a26)) (q (w 0x20543ab87d3104a 0x82c107853100de 0x12841a9803f0ee6 0x18b434f88ef002b) (w 0x1f9c1da80a30c52 0x28e03788150006 0x213434f86630029 0x15c05181010bc2)))) (q (q (q (w 0x1f9c1da803f0ee6 0x5603788150006 0x7d4041800d0b71 0x213443789b90202) (w 0xa444ba40a380ae 0xbec17c8757104a 0x167c41f8d2b06a6 0x1bc40a87d3104a)) (q (w 0x28c69580188167 0x1f4c41280b30c4a 0xed401f87730eae 0x1bc40a80030fce) (w 0x62c17d40a3802a 0x1284486866f0c5e 0x1f9c02b80150146 0x20543ab87d3104a))) (q (q (w 0xfc3b9835300de 0xd4c18282fa802b 0x130c0e983248147 0x69c2048ba31782) (w 0x7d40f9842902ea 0x209c0988a310662 0x1fe40e6803f0ee6 0x28c312886f1062)) (q (w 0x1cf400a80030762 0x1dcc1a980150586 0xe0ff873d007e 0x331200acb2b1305) (w 0x1b4c14a8213062e 0x434023813f0df2 0x11b406b871b1186 0xb041b082291012))))))) (q (q (q (q (q (q (w 0x1dcc1a9806f102a 0xc3c781cd007e 0x43200cc0190f52 0x8a2051c0cb027e) (w 0x205416680b388da 0x71a065c35300de 0x18b447784a5032a 0x2054413829505f6)) (q (w 0x84c37c81ff00de 0x32c38d80a30da6 0x64418859f107e 0xfc3b981cd0006) (w 0x8f2001c7f906a6 0x5d44c240198612 0xc9437c8bc1052a 0x130c0238abf0812))) (q (q (w 0x223c518833103d6 0xec41dc87e707c2 0x2054413823d0ff2 0x1840e6835300de) (w 0xfc3b980031076 0xee40f587e680c3 0x1bc40a83090ff2 0x73401f877306a6)) (q (w 0x18421680031076 0xbec0c582f88007 0x20407f403f8c5e 0x20c2030c09f015e) (w 0x183c5dd40038006 0x97400140818c5e 0xe037881506a6 0x13da037c1c1136d)))) (q (q (q (w 0xee454e40a382d2 0xd341a38a028197 0x62e23084448263 0x5ca0aec15d1509) (w 0x71e0df8bf9136e 0x138a07ec3bb01f9 0x2e0c10141cd82fe 0x7ce09086fa83a7)) (q (w 0x1b2c4088ce90e61 0xd2c034803483ff 0x1de211ec373146e 0x1aac45842599342) (w 0x22c3cd425d8186 0xcdc3da408b8392 0x88429e41338266 0xa3602b81048393))) (q (q (w 0x3282148c37108b1 0xf8c55c42c38912 0xc161af8a9a85e3 0x6d4168822317c1) (w 0x118453088368447 0x229c02b80cc8613 0x213408040cd842a 0x6740238238862f)) (q (w 0x8e60bd8b6f040e 0xeb219ec4611841 0x11c080434d915e 0x73c12f899486a7) (w 0x184057818f000a 0x1608180b105f6 0x20ea030c11b0ce1 0x23c409435d994a))))) (q (q (q (q (w 0xa021b1c17f0b42 0x208c64b8d5704d6 0x11c4da436782f2 0x286c312884d0202) (w 0x1cec08d82810512 0x20f405a82ab01aa 0x1c6416887bd06c6 0x20ea155c36705b6)) (q (w 0xd9c0ed82ab13e6 0xaac599883a8557 0xaac017835c86c7 0x27c441d42ab86c6) (w 0x1417b42ab8556 0xd760cc8c46800b 0xd721b1c2b915a5 0xd9e6ab82ab04f6))) (q (q (w 0x311c103805b047d 0xd9c14c8169037e 0x279213dc2ab04f6 0x9ec0da82b105a2) (w 0x6d613f82ab04f2 0x6d60da817f105d 0x6d60da824d1075 0x9e640380c30f4d)) (q (w 0x9ee3c180a50fd9 0x2dba0f8c21503e1 0x2dc1cd4299845a 0xaec5ab42ab8cd6) (w 0xd9e1f5844a85a3 0x237a1b8cd6518b1 0x4946b443858096 0x82410a88648713)))) (q (q (q (w 0x88442b8ab28737 0x37e09280de8747 0x145a1dbc22702e5 0xb921e0c2f911f2) (w 0x8543e043c5840e 0x2c4439843d3907a 0x26e44a88c4087c3 0x1f6410a83c087c7)) (q (w 0x1f943f487db0f5e 0x248c63a88128783 0x364067897687db 0xb7e16f811687f7) (w 0xc1201dc03b06a1 0x232c388430588c2 0x1ff440888170fb6 0x3921fec9770f3a))) (q (q (w 0xffe3d7872717ae 0x10063d783050f69 0x101e06180010201 0x179c45380ff0e75) (w 0x89417244118c5e 0xe7e1de839e8833 0x10c60c9898d02e5 0x2943fa81c312b1)) (q (w 0x1c451b443780d6 0x1b40b9443b98da 0xebc1c383ac80db 0x112604e8b16870f) (w 0x30aa236c4d909e9 0x116c23087d907ea 0x1c2c56182b90156 0x1ebc21c82950dd2)))))) (q (q (q (q (q (w 0x1fa43eb86e7006e 0x11ce2cf85a50fb6 0xada247c9cf002d 0x341a248c34b146e) (w 0x1fb41e883f10826 0xc5424889a3101e 0x341a249c59f049a 0xf444d184130812)) (q (w 0x5c12683150922 0x11cc249812f0b3e 0x348464543158b4a 0xa721e8c24d0aba) (w 0xdc0c98ac304d6 0x104c21287d68813 0x310c2b984db0aa6 0x9340b68ac30b26))) (q (q (w 0x5b41398cce82db 0x38a0b6c17d049a 0x38e3f281f10cfe 0x1cac233811b01d1) (w 0x3a606c80d50fb2 0x1fa407181a7056e 0x1f946678caf05b2 0x1c2a071c2b90fc6)) (q (w 0xb6c15b87e901d2 0xae407181b905ba 0x12dc25e87e31586 0x1ebc3f2824d1482) (w 0xb940be8175006e 0x38e18a816d02fe 0x2fdc17c81a505c9 0x46c07f884d0c4a)))) (q (q (q (w 0x33c06a870b0e56 0x1ebc12682b7016a 0x1a2a074c09d006e 0x4540158989021e) (w 0x5b6273872a8237 0x295c10a811b0601 0xab40df82e51a2e 0x1f9415c80e9034e)) (q (w 0xa040ba80370f5e 0xc54071824d0812 0x1f62071c24d1256 0x2a407f8cc30182) (w 0x2743a387c30e56 0x30405287d68183 0x2442681770bf2 0x85418086251332))) (q (q (w 0xd7408d82e517ee 0x333c0c38199033e 0x3a40d382ad03b6 0x258c49582b904d6) (w 0x1f943d780e313e2 0x2618a824d006e 0x258c1e8848f097d 0x71401580330183)) (q (w 0x1ed42318b1681c7 0x177c34487c10b42 0x1c9c3d9870701fe 0x144428580c081d3) (w 0x1a5c01882150a7a 0x33c06c80e90822 0x27405a8ac30572 0xa410382e501aa))))) (q (q (q (q (w 0x258c144824d056e 0xbdc428873a8183 0x36408b80e90182 0xadc05a80cf01aa) (w 0xae44b1828901c6 0x93424883b11586 0x22a425140c1813a 0xf5c1728b9d17ee)) (q (w 0xbe41048a0718da 0x1894014802f0762 0x337c39840e38cc6 0x1a24477873f0b42) (w 0xb9208dc6270c5a 0x2fdc104818798da 0xbfc397811b05f2 0x38c42680ff0e76))) (q (q (w 0x2b0c15c824d022e 0x35406780b50762 0xf5c36040e381b2 0x1c1c07481190bfa) (w 0x35406c80e30e4e 0x2b0c15c80b5019e 0x27412684910762 0x12fc2118a1081c7)) (q (w 0x5ca074c3af113a 0x136c2ae854309aa 0xcc1d780e902fa 0x27cc52781db0056) (w 0x2b0c12680c101c6 0x10c464a89268183 0x64c12689f303b6 0x164c64540e384d6)))) (q (q (q (w 0x27b2074c24d0aba 0x3a426d8c950422 0x38c0188029075e 0xa1c140819304d6) (w 0x3061268ac30182 0x1cbc37e86890e7d 0x1894313884d0202 0xdc060800881d3)) (q (w 0x38c5994009862a 0x3061268281050e 0x38e60d83ef1431 0x2a200ec4d30039) (w 0x35ac25f411b87ea 0x1b020cfcb8b07ea 0x4438387270232 0x4660a682c28023))) (q (q (w 0xea0d2c4671111 0x3e411a403b82ce 0x49e09388dc8373 0x71a0edc1590bd5) (w 0xa0c51841c781aa 0x71e03281c68423 0x87a108c3310421 0xb6464a421f8426)) (q (w 0x364286423585ba 0xa0e1ac810284e7 0x1c42156c2090701 0x2dc50a42c3817a) (w 0xd2423642ff9a66 0xd2602786d0862b 0x3921acc0290075 0x1ecc3da87af029e))))))))) (q (q (q (q (q (q (q (q (w 0xb0419a88b281cb 0x4540788116829f 0xa86150880a81e3 0x36e06d802301ed) (w 0x20e440585f70f55 0x1b8207bc7e90e7e 0x6745b74335852a 0x30c3cb435d96a2)) (q (w 0x32021c0c72b0fb2 0x118c05543d18186 0x334c253810087df 0x6460c88a768813) (w 0x36e08a80db01e1 0x17f2078cbe31015 0x2af2208c11501e6 0x1f6c40986cb18ea))) (q (q (w 0x1f6c408835f0e62 0xe5417044138ffa 0x2a3c3424431978e 0x404521803e88db) (w 0x179c0dc80570142 0x20dc114866f0592 0x1e7c3708d6508c2 0x1e6c3cb87450f2a)) (q (w 0x1cec11086b888e7 0x251c39d44918e4e 0x258a249c72b0e62 0x12560bc87630332) (w 0x1fa224cccf70e61 0x15c3f2449f88c2 0xbec3bc44a78e76 0x2bb2256c66f0c5e)))) (q (q (q (w 0xb343d544b187d6 0x3d2263c95d0e0a 0x1f62266c0210052 0x8b41db449f893e) (w 0x136660b82e4876f 0x76283801d0a1d 0xd2a0eac37303a9 0x85417243d587aa)) (q (w 0x1ef41dc87ae89c7 0x13be1bb8a2489cf 0x34aa278c3770bf5 0xed625084a5076a) (w 0x294279c2950db1 0x1b6227ac2890502 0xcfc0e844fd814a 0x268c44b89da83a3))) (q (q (w 0x8ac5f2433f8656 0xb5416f44ff844a 0x12341698c3485ab 0x5e439142d38e62) (w 0xb5c27f8c470bae 0xb4e16985a9022e 0xe4157826701d9 0x305c27f80cf037e)) (q (w 0x32d2076c2d3022a 0x3b60768117186a 0x18bc4b9863105e9 0x2d12133c6b10d5a) (w 0xcc4556840b079e 0x1af4330878a855f 0x1c12169c78d0e06 0x120a16fc0b919c2))))) (q (q (q (q (w 0x1e6a241c48b0e26 0x1eba16fccd105be 0x1f8a245c70b057e 0x4941d144ff835e) (w 0x143663887808747 0x5f44b181a109c1 0x145e2de853c82fb 0x27920e4c3bd0391)) (q (w 0xdc383452b806e 0x14fe14a85378e06 0x12820b6c16d0f5d 0xbe417b84a303a2) (w 0x21342ec86250cc6 0x2a0e8c2bf0bbe 0x14fc36b45439396 0x152601b86bc8a7f))) (q (q (w 0x1af448a80a50021 0x1b1c2bc86cd1436 0x163412086c101ba 0x18bc2e086a70c76) (w 0x30a4172865f11f6 0x119c0d280bd035e 0x3762a486c1059a 0x1822a4c4bd1349)) (q (w 0x1472030c2bf11b2 0xa9c64180551a3a 0x21bc43c897f1172 0x4d43714055835e) (w 0x1c4228ec6d70dda 0x4c4192412d825a 0x28dc52e4131949a 0xb3e1678b688a9b)))) (q (q (q (w 0x141e283890f0a1d 0x143e5648c370649 0x2ada2a9c27101e5 0xdc3d845678072) (w 0x1606061844a8ae7 0x1626109804b007d 0x1636592884f10bd 0xd22c7c037022d)) (q (w 0x28dc1b4803d0696 0x4ec28e403d80ba 0x116c22b8bfc8b23 0x2ff41fa8c528b27) (w 0x82410a80488b2b 0x16be64e870c8b33 0x43c35b81150129 0x16bc387842113ee))) (q (q (w 0xc417785310b56 0x1574120861b005a 0xd6c4dd8a1d096e 0x24642c5871b0ac6) (w 0x1c0a210c71d0a26 0x1c6c210870513e6 0x6c2210c0330062 0x1c0c38a85af8b1e)) (q (w 0x1a3c0e486b713ee 0x1c7428984210c4e 0xc417785310b56 0x1c5446185ae8393) (w 0x108631387030e1a 0x43e08a810f022d 0x293c37e86330e09 0x1c34426871b1186)))))) (q (q (q (q (q (w 0x85408782f90c4a 0xc4177895905ca 0xddc387802d0066 0x16be29f82f4821f) (w 0x16ce38189590e29 0x1c5c381810f0e29 0x19f42f2410f8392 0x12f408b87170362)) (q (w 0x3114343870f096e 0x1c3438d87151396 0x1c0c38e82ef0a62 0x230c67041c9821e) (w 0x2dc40d3802b054e 0x1bfc43c80550e2e 0x1564e5870f0e12 0x1c5402a86250b5d))) (q (q (w 0x43c381870d0e36 0x1560e482e5042a 0x144c0b082671511 0x1c6c38a8b710e2e) (w 0xa42cc85b305ca 0x1c2437f8055005e 0x3a202ac10f0e3a 0x95c5fb80b501b2)) (q (w 0x93437e80570b1e 0x1c0c386871b0a66 0x3a610a80550e0a 0x43e0df80290b65) (w 0x1c1407482e50392 0x5a44ee405580aa 0x3542f981c681d3 0x91c38141c9837e)))) (q (q (q (w 0x1ba123c2d91256 0x16be0df850b005a 0x7f409784c30d0d 0x165c17185af0e06) (w 0x91c08782b505ba 0x1c442988713037e 0x272c38d410f8b42 0x1adc1d1870d19a2)) (q (w 0x194016805b0dfa 0x1c0c09789590052 0x43c38285a10e22 0x272c386410f80aa) (w 0x12dc2618c830e1e 0x108409789bb0d0e 0xcc0e187170e06 0x14c40d3802b005e))) (q (q (w 0x43c02a85a10e22 0x2dc42cb8c9a821f 0x2ffc2524247927e 0x16445fb862d11de) (w 0xee4177810f05ca 0x15602a85a10e22 0x43e2638ac30e35 0xc2c38842e38572)) (q (w 0x168438880190617 0xb8e02a870305c6 0xee438885a1021d 0x1c0c02a82b905c6) (w 0x18b42bd815a85c7 0x14fc1dc82fb15d6 0x4bc0bf8c470412 0x1c042d087110616))))) (q (q (q (q (w 0x1c0c087870305c6 0x1c0a02ac0550572 0x15429b410f806e 0x4cc262801880ab) (w 0x14c4034805d05ca 0x168438880550e16 0x4ba099c5a30e0e 0x1c04017870312b2)) (q (w 0x35c1d885fd0032 0x1c1c0998b310756 0x1c4c2d085a30e22 0x19d2099c0550e16) (w 0x166426383d70022 0xec429887070b56 0x35c06c815b821e 0x1c4c59883ab005e))) (q (q (w 0x1c7428980550e16 0xfd438642e38266 0xb8c01484590e36 0x1c6c3b0870c85c7) (w 0x102c1c98131064a 0xac14884570a16 0x15438587130052 0x56a098c2e30e2e)) (q (w 0x35c06c850b0a22 0x4c459883ab005e 0x1c5c02a870b0e26 0x1c5a098c13305c6) (w 0x27cc5b88705080e 0x1bf400887030e36 0x19c172810f0e2a 0xa4015806900ba)))) (q (q (q (w 0x1c3c02a870b008e 0xcc438a40118262 0x1c2c00883af0e1a 0x14fc433401180aa) (w 0x1bf42c785990116 0x230c4f98707013a 0x1c3438d8037111e 0xb41b987150e06)) (q (w 0x1c2c00880310066 0x131a008c71300aa 0x17ea02ac2b91586 0x116c5fe85950062) (w 0x1c6c18580550452 0x169438887030e1a 0x169c383859f0e3a 0x31ba008c0110e32))) (q (q (w 0x316202ac4df0342 0x1b7a045c8a711e2 0x166c15a410f813e 0xfd422a8b85193a) (w 0x2e542118b848263 0x71c0df85ee8267 0x153c1a6415b98a2 0x6861988b3f1746)) (q (w 0x28020e3c3870649 0x2eac0e342e3868a 0x71e55683f10662 0x37636480dd0d6d) (w 0xa3a185c65d0889 0x191c5e4428f8492 0xa5421c8014868b 0x116c54b40158276))))))) (q (q (q (q (q (q (w 0xd3622c845506b6 0xd6c3318b8908a1 0x2d408086a3109a 0x2d04118434d869a) (w 0x24046994231840a 0xe4e1318914870f 0x4ba1d1c033075d 0xf2455f440b82fe)) (q (w 0x11160f08cc08843 0xffe01b858f07fd 0x80465884450561 0x151c11f444582fe) (w 0x80401b850b0aa2 0x16c6588bf302fe 0x11460e18959005a 0x34b45f381e5127d))) (q (q (w 0x2fbc12483a5033a 0x11440bf80370f6e 0x114601b875d0f7e 0x1d721a2c345073d) (w 0x392261c03700d2 0x150c4e584cd0b4a 0x245437180a9023e 0x5cc124826504da)) (q (w 0x311c0168029044e 0x1c9c22887b70796 0x1d740bf82c500ca 0x39601b86c10986) (w 0x32c41d28249076d 0x1d743db80e5098b 0x1d72072c037058a 0x1ec2266c037074a)))) (q (q (q (w 0x251460487b31082 0x2f241a2868d064e 0x1ef41de84e5185e 0x16843da45318d82) (w 0x27343e0857b092e 0xe7c4a286630d1a 0x14c44ab8327068a 0x1c9c22887bb0412)) (q (w 0xef43ae82c500ca 0x130c3d780e50f7a 0xd1626680370d82 0x1f043d9847508ad) (w 0x2344e680c31176 0x25142f3868d020a 0x11443dd82390c9e 0x6b43d783bd0e4e))) (q (q (w 0xa404e80e50f7a 0x1e4c1d281fb1722 0x1941a2802d12c6 0x1b04261817f058a) (w 0x1eca082c0370eba 0x2a4c3838d7b0352 0x16843e085130556 0x6a63c987bd0f76)) (q (w 0x7ee3d989cb0f61 0x1ed445d82831af6 0xb40828be70352 0x904124809d0052) (w 0x32c45c88963035a 0x3943de83bd068a 0x130c3d780650e4e 0xb14228875d02fe))))) (q (q (q (q (w 0x7ea072c0370d82 0xe7c32489bb1906 0xcc43d84105864e 0xbc01981050f5e) (w 0x2b40ce84b712ae 0x11443dd87bd047e 0x7640d386c1058a 0x5fc072820512b2)) (q (w 0x1ec2082c0370eba 0x1c9a0d4c033139e 0x1ec42f388c30206 0x10e409c84a50cde) (w 0x1ed209cc0370776 0x6a43d781390b4a 0x27437186c1005e 0x8b45f38249122a))) (q (q (w 0x8144ac81d9020a 0x1d74162817f01ca 0x1343d740e5806e 0x2944ab87270662) (w 0x81401b8191033a 0x1c9a082c17f008e 0x6a405287af009a 0x4145f38249122a)) (q (w 0x256410281d90ae6 0x5fc36080e5008e 0x39616280370eba 0x1ebc06d846d1905) (w 0x330c4e785430f66 0x25640d3802f0066 0x2b0c393805b0f26 0x99422887bb014a)))) (q (q (q (w 0x12dc1368915013a 0x924658817f00aa 0x8941158be7058a 0x39401b875d0466) (w 0x5fc62380370f62 0x2d3206dc0370eba 0x2f438340018002 0x1bcc1b4890881cb)) (q (w 0x1bc437383cf13c2 0x10745384105887a 0x1bc42c386f913ce 0x1694379843d087e) (w 0x6462d086fa8273 0xfd458d41398272 0x18bc17981b08353 0x15e42c586b104ce))) (q (q (w 0x18ac2ba8bfa835b 0x99c46381d98b16 0x144c36f81ad0226 0x7ee37082c10dea) (w 0x157c64a841d02f9 0x2c3c16d82d71482 0xc36f824d1586 0xfac1be800282fb)) (q (w 0xb342df8acf0d4e 0x5f436b422588ce 0x41421e81fb044a 0x169437b85a90dc6) (w 0x4e437a85a10df6 0xc1b685fa820b 0x1bac25486f113c2 0xcfa082c6f3020a)))))) (q (q (q (q (q (w 0x9046584139863a 0x1b7c052893a82fb 0x43405286de83f7 0x193c55a422581aa) (w 0x1b9c1de86df0102 0x854023810b00ce 0x42e08a80d50dc6 0x8940858c4f0dbd)) (q (w 0x1b7406a89f70d6a 0x169437b810503f6 0x2c23885c68217 0x119c0c841fb855e) (w 0x2e6c31288fb116e 0xfac37586d70442 0x109c06b80c90d6a 0x1b7c05288c310f6))) (q (q (w 0x1bdc08586e10dc6 0x193a085c1050b4a 0x43455a81150102 0x266c1de86df014a) (w 0xa435a86e70dba 0x11c02c806700ca 0x169437b81050216 0xfc445640598dc6)) (q (w 0x12d43758c1b0186 0x162c22d85630352 0x169437b85131386 0xb0437881150df2) (w 0x49435a85a10df6 0x1b8402c81050db2 0x1d6c152410b8dc6 0x1bac28880c30b16)))) (q (q (q (w 0x1bd425e84ef154e 0x168437d82c10216 0x1b8c36c86f30dc2 0x42e37c8059022e) (w 0x144410a81ad05e9 0x12f43438aa70dba 0x1b7c37986e30dee 0x12d41d88ae28353)) (q (w 0x270c2c5845b0aea 0x18940d486f50a26 0x42c30e887912e6 0x1bec16085a50dee) (w 0x45437186e10b42 0x99a085c6f9020a 0x6a437a85130226 0x1b7c08586b10c5e))) (q (q (w 0x1be42d286f70de6 0x1b842d086fb0582 0x12f437a410b8dc6 0x67429d87670a26) (w 0x18ac62389730412 0xb0436f81b102fe 0x44e27286f70dc6 0x1be408585a50322)) (q (w 0x17ec37541918dc2 0x1b9c50e85e506b6 0x2ecc25b897f0dea 0x5fc470862517de) (w 0x1bec16086df0362 0x1b8437181910b42 0x169437b86f90216 0xcbc4f4800a8323))))) (q (q (q (q (w 0x1b7c0bf89571766 0x42c2d286f10226 0x44e0c886e10df2 0x44c37d848703f5) (w 0x41437c86f10322 0x1bac04e89fc8227 0x1baa0c8c6331372 0x2ab404e811b10be)) (q (w 0x21340c886e703d6 0x168437d8b270c4a 0x1b8c08986dd042a 0x42c37080590db2) (w 0x4142d286f70df2 0x328c37a410b8de6 0x3fc2ef89191386 0x27f423b809d022e))) (q (q (w 0x169437b810507ea 0x116c08580590db2 0xe6400486de8227 0x42c089811b8016) (w 0x46a089c6f90df6 0x9ca08dc10b08ee 0xf8c1728c15049a 0xcac04e835b0dce)) (q (w 0x27f44f489cb064e 0x2e4375884107ea 0x1b6437886d7022e 0x41405a810b00b2) (w 0x2e608986f90236 0x2e4166811b0dad 0x1bca089c6fb0dc6 0xb3436b81130036)))) (q (q (q (w 0x1b8c37886fb0172 0x85426c401b8b42 0xce434340b98412 0x1b7c379897f05ca) (w 0x2734549868d00ae 0x38c375835f0172 0x1b8c37883d70dce 0x6c08580590db2)) (q (w 0x1bec2d286f70a26 0x2e433a40e38b42 0x4540a686d7059a 0x1b8c28980e3096a) (w 0x1bec2d286f70216 0x38e082801b0b42 0x82410a814905c9 0x1bcc0e2893e8227))) (q (q (w 0x44c33a85110006 0x4540a686d7059a 0x169437b810b0dc6 0x38c37a85a10df6) (w 0xfc44a682e28237 0x306c36f8003049a 0x1bd408d84b507ae 0x42c08286f101c6)) (q (w 0x12c437540e38036 0x23ec12684f1129a 0xbe431280030de6 0x1bec16686f70226) (w 0xbe413381d88227 0x1bd428980b90237 0x1b5c16686df0226 0xec425a8115029a)))))))) (q (q (q (q (q (q (w 0x16436c86e301c6 0x1bec2d286f70216 0x6e082801b0b42 0xc3798aa50de9) (w 0x2e608d85110a26 0xae436f8ac30df1 0x1bdc11081250172 0x168437d801b0d6a)) (q (w 0x1b8c02c86d90216 0x34c046401b8b4a 0x16a400d4059809a 0x34e5f680028173) (w 0xbbc28e832d1849 0xa071c3370dda 0x210c2f441059716 0x204436588130fb6))) (q (q (w 0x1dfa085c2e507da 0x13541344113806e 0x6462b080028293 0x20c20cecaa50005) (w 0x38c37141a98012 0x7ee12986b883b3 0x7ec09b81250db1 0x30c16082a4826f)) (q (w 0x89616082a683f7 0x2361dd88f70119 0xa116c3490fc9 0xdc2014239927e) (w 0x99e1fa800284a7 0xa124c2490005 0x1574001424b8496 0x9b62ad800284d3)))) (q (q (q (w 0xa141c55f0005 0x155400142ab897a 0xb162ac8002855f 0xa171c56b0005) (w 0x93400142ef87e2 0xbce4628002849b 0xa17ac9cb0005 0x27c4001433794de)) (q (w 0xcfe53880028673 0xa1a2caef0005 0x21b400143499616 0xdb634d800286d3) (w 0xa1bec6a10005 0x210400143a58e82 0xfd659b800287e3 0xa201c9e70005))) (q (q (w 0x2e34001441d8ec2 0x11b656d800288a3 0xa243cbe90005 0x310c00144979916) (w 0x12f661f80028963 0xa261cc9d0005 0x329400144cd9482 0x13964b1800289b3)) (q (w 0xa277c6b30005 0x2e14001451d9a0e 0x14de66180028a63 0xa29fc8a30005) (w 0x135c001454793fa 0x153e677800289af 0xa2aaca870005 0x2dc40014559961a))))) (q (q (q (q (w 0x157653580028ab7 0xa2afcd610005 0xf34001421b8436 0x8461088002879b) (w 0xa28fc51f0005 0x50400141fd83fa 0x14ce29980028283 0xa005c00b0005)) (q (w 0x2b0c00145618bf6 0x15ce2e380028ad7 0xa2c5c9f30005 0x2ccc001458f97de) (w 0x2600480028b23 0xa2cac6890005 0x67c00140c18182 0x165e4948002833f))) (q (q (w 0xa278c4f10005 0x125400145438a86 0x53e0a78002892b 0xa123c2470005) (w 0xa3c00142cf859e 0x143e2878002851f 0xa2a4c5490005 0x71c00141338266)) (q (w 0x4c60988002838f 0x3142001c4c50005 0xc0e06a89250606 0x3541338a4b02b5) (w 0x3254123837a898b 0x194037818517f2 0xde2037c1bf0be6 0x133c191823f0342)))) (q (q (q (w 0x7244b48185136e 0x311403784c50606 0x39c01a82db065a 0x19406a8925056a) (w 0x19418181d3037e 0x3540df82b5056e 0x35741f78cc6806b 0x444db8a0b17ce)) (q (w 0xd403982dd146a 0xad42f984c50572 0x35403281bf0606 0x1be0648938806b) (w 0x3d2073c02f11d5 0x69438340998132 0xf420c2c7bb0f5e 0x4ec07141a187d6))) (q (q (w 0x6961dc8a4681c7 0xba20e4c123020d 0x16a43bc41d383c2 0x1b7c00987230242) (w 0xc0e1208282847f 0x1b7c11f81c90f05 0x1de412c80048393 0x1de412c8b24800b)) (q (w 0xbbc1e7423f8392 0x1a62191c425168a 0x2bfc0ef4379809e 0x100c1de822119ca) (w 0x1df40e487870f1a 0x21344a2805887df 0x30c1b2878080b3 0x11dc0054365816a)))))) (q (q (q (q (w 0xdfc1b28352898b 0xc8c25489e1087a 0x1e243bf8881109a 0x7243c3823f0c4a) (w 0x1ddc2d480130e46 0x6ca1a9c5a10f22 0xa9c2f2824502c6 0x189443c897f03f6)) (q (w 0x17fc30984bb047e 0x1dec3a185b70cee 0x43c06187790582 0x217c02985a50f1a) (w 0x1c8c0e486331162 0xd4c3be87770026 0x99c0688454821f 0x1e0423b801702c7))) (q (q (w 0x189411f410f821e 0x16a43bb810f109a 0x3464562410f96e6 0x30ac133877e8367) (w 0x1e0419383ee86a7 0xd4c3c4839f087e 0x1894262894500b2 0x43c0e481df0efe)) (q (w 0xe642d487790442 0xef40098723009a 0x1dfa02cc5a50f1a 0x34620efc7890d22) (w 0x144c08d43538556 0x1db415c83530f16 0x43c2d087910392 0x1e342d487790442)))) (w 0x3658b4a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,32342123247850964180451342),(1,8892371100398601560239),(2,29233222134329604358179015793232148894773791629334),(4,12550856782),(5,121510666363086),(8,1277980),(9,1491103),(10,3579028674007124877329),(11,214),(12,4169401053807041175584),(13,123709488103448),(14,1058470170803470504),(26,118210050777247),(27,1581239),(29,792728652911616142),(30,114363102503057),(31,71946493676246668789299004826024402958),(33,4685689757393953241241532473016346),(36,96768432914478),(40,7084198277837396107289),(42,1080990919330046118),(44,1013409982253228049),(48,19647221536763092773609498),(54,8412539555311223431340),(55,96217939026070),(57,139100771704989),(61,968374535937318927),(62,111612242813070),(64,1072111387911702669827462397966),(68,777456570030584210928213245992),(69,279803768576604373966018437152),(70,29319845682366284872990737),(71,131956831871073),(72,10588940040805330313248),(73,132506923425967),(74,309519165923708233881460408337),(75,160950341171361675045633237014),(76,66498779238556251163148428),(81,131957033337013),(85,436899745752383513),(86,1040455771018895529),(89,4612122903329397538845),(92,15101255704),(93,129207784546474),(95,117570471193471488694116358),(96,102816619380886),(98,16108011617),(99,702640713217089569),(101,34155733468823776454246414),(102,279798327561762288056119066655),(105,129208120033446),(109,127005874454574),(110,539789010548616072404778049552),(111,34155069282443883503075345),(112,2535548817783202240660741470543901),(113,123151812403233),(114,7084252335878412132379),(115,990895283591422100),(116,1080969475833340048),(117,8634058098081557733406),(118,6899870500373311791134),(120,9298212975317508284491),(123,5111746641952664570115418902356000),(125,76171182131336742020923534),(126,29319845682389374684241934),(130,124259512541362),(131,1490974),(132,57124143269711187126960142),(133,4868357728522676066388554661232682),(135,123707541864605),(137,1753281),(139,105563720744993),(140,8301958157414907936913),(141,37783101313542317979074592),(147,3579082724898160984081),(150,8264843959344669401113),(151,15436537953),(152,8338914727844826661018),(153,69823804979442338237890711),(155,86871082803233),(156,1085492868951957705),(158,14508844018487257410486286),(160,120410953089199),(162,123314123386405014953541657),(164,134702188298408),(165,309512515282083774287235506190),(167,37782510941170765540876302),(169,127005874331694),(173,1026923531123024026),(174,309519165923793816569373777949),(175,32341200937675475013468207),(176,2170381255323172849328379369218082),(177,120960977658013),(178,14905419600110310195234),(182,927847086958428193),(187,161630893957126),(190,1040432681274695731),(192,8855477611151536537768),(193,968374535937319057),(194,4746593936584871744530098501935146),(195,11812429870),(196,279806791223248854758038175773),(197,12765709902292852555850),(200,15168323762),(202,8523422700980246143126),(206,15839617255),(207,8634062633023911026838),(208,104579868404599722252656671),(210,34155733468823776722993184),(212,126456388051022),(213,2170465435547780508135207559380998),(214,571983611118288040851409436729),(216,96722588789153246367678496),(217,5111761502372030161432095437013160),(218,1080966727188471920),(220,708167596529302768272017711126),(221,1139539913509134509),(227,8523368657784718033038),(228,1490977),(230,1040455772025577647),(232,390660774542806199975480254115423709274138),(233,9298023808194401697969),(234,1026941125456887965),(235,100949475383920686996774982),(236,123158187483160),(237,32040223802814887383883816),(238,3689749680743579713554),(239,13960339638),(244,309519165923766794971609792538),(245,1040450275608486038),(247,129207784521915),(248,11142342363015744405542),(249,1134975280180633631),(252,105559626555456),(253,94905288935630121780789279),(254,1139536062601158831),(255,38884462527692584542482336373040078880),(262,123158188392481),(264,594281042329920592507984724118),(269,581901340111485298318801223880),(271,19646778751849431402987537),(273,106115422871725),(274,11585118263981107396634),(276,4612122918173140287520),(278,8855364976076176875535),(280,72846045561347634715918478),(282,1139535512979595432),(283,1035930730914758806),(284,129758144553130),(285,12322785372643577421855),(286,986402681496395916),(287,1441257446089662523),(289,123615100291544634567647238),(290,168228769128466),(291,1139539913844678826),(292,12282405043),(293,12550840499),(294,12550856883),(296,279803768576604364068803043350),(297,1581152),(299,463043377573595008880301309966),(300,12886392889),(301,6775032974612055878588697816588302),(302,27506087995559712257204238),(304,128150416794022560659816468),(306,103916131229862),(307,14698602707),(308,16376414386),(310,16376414418),(313,120409074057391),(315,43221496380180544797007894),(316,8855419042361449373723),(317,123155973857376),(321,16376283314),(326,10551893420373029634070),(327,1017933376915955893),(328,1058466323049865370),(331,127007620407462),(332,1085494515534741673),(333,1139531116342124698),(336,7018337715373481954044637315301468),(341,15772475619),(342,96218407903247),(343,16443531443),(345,12986944727088460570656),(353,8264843959346414444571),(354,15235440819),(359,106115422920874),(360,1012669107979486760398422941730),(361,594281947732747471301391278111),(362,1139514622124212257),(367,8043618172539943247899),(368,14508844018487257410519054),(369,16980549845),(370,1425454),(371,132505849684113),(373,120407261962385),(375,14430150867),(376,4868323061667661323153301014970508),(377,124259244089494),(378,120410953302170),(382,11806479192865420779552),(383,18136064199188913963900942),(384,19647258394225192691089440),(385,16376283187),(386,37782879903088132489469969),(387,14094090329),(388,37783211994024354503131168),(389,1932094823784398922),(394,131957033328807),(395,1860004240370647054),(396,1085496717980950733),(401,69823878811471124239081670),(404,11812519982),(406,10671595665),(410,102258943934521),(411,138553633439954),(412,102816619479190),(414,106390084321065885076414496),(415,9298217486070941647058),(417,1441220604597805088),(418,139103389278421),(420,1085496718316462281),(421,13960339627),(422,542281209391555010140188172302),(423,8855491084563197567006),(424,6494010606653822582924),(425,9298240006268302876847),(426,4612122918173140279328),(427,240188176272882659873069162527),(428,792728652911698065),(430,1040455770481967273),(432,4612122917623384465440),(433,1292637001266692128),(434,8523409172037274673169),(435,1558361475654434842),(436,129208187412678),(437,1139539913509396685),(438,15168413909),(440,106392334823842876836233248),(444,264946674421302480245042307089),(445,138554237534383),(446,15168348338),(448,8043708259925788049435),(449,309514329630138465305336471574),(450,14508844000472858901004305),(451,11621714496409299034126),(452,10551830369978246414353),(456,9298212957725321977899),(457,8523229028602338467990),(458,1080969473349263407),(461,747675611052908593),(465,113812742430862),(466,129758144553162),(474,8276094665860160089353458796740640),(475,1085492866602901679),(480,343044507239979073989135101605219794280480),(482,93469629595694),(485,132503433502889),(486,120410952949910),(487,1026944424327389391),(488,104576031409769848825667615),(489,9298239982621621100591),(490,132506252337323),(496,9298167939323516395550),(497,23879015370789649801011222),(498,1080987069898670224),(499,86867928883230),(500,1080990919330308294),(502,1080987069696835665),(504,120411020517574),(505,1884353),(506,8486344548204064129192),(508,8892357580805170086086),(509,1135030263950303325),(510,5111746643766496111482519551737903),(511,4746593933864862576985617713332271),(512,4543769840547211261093262703976465),(513,8855495628301912309958),(515,32342123247850964247633934),(516,86446239720617418101612558),(517,100617059360865),(518,114363102445713),(520,554663635604325655665584472097),(521,39881586512057762335782982190780121114),(524,97318390079534),(526,986407080080040137),(528,1058469621383405766),(536,39881018525342561399556333858569052186),(537,117269494144196338226946082),(539,8670902060383414247575),(541,932341340938920081),(546,69823841746828046554751146),(547,15771983918),(548,45640528773177699329105946),(552,1017933926738903222),(553,132506923163803),(562,113811266068650),(566,9298240006268303016138),(567,1026944424931295389),(569,36225641522068786905721611115011768351),(577,1139534415615557660),(579,138553633218738),(581,7600923335263932358715),(582,123158188507169),(583,127007486197902),(584,8855301933380122583070),(585,4868332964279510029748641118535694),(586,1058448729051619497),(587,1135031363462176951),(588,8265069173412978876431),(589,1059731987518848873676346228762),(591,9298140911124588765262),(595,8855364983772758269967),(598,13024266107226715193376),(600,138553633177778),(604,11585361481450796834863),(606,8671014676764995207368),(607,15705358563),(608,118209782218911),(609,134155586986199),(610,1013431426623324317),(611,1135009371148263485),(612,29319808829428677921341469),(613,91277847339953085911261201),(614,134155586724023),(619,128107803238554),(620,103366643867818),(625,95665095450673),(626,102816686727334),(627,8855365002463449587776),(628,9298140900131283918875),(629,120410416078998),(631,9298212958279105437865),(632,129207382008023),(633,86865781137438),(634,7932924208287813410846),(635,131957033337000),(637,76171182131347189461901482),(638,968374535332282392),(639,8634004010904221769771),(643,581900130225930512271197724686),(644,72543814313632103021019278),(646,981886985562218523),(647,1058472921327673548),(650,11745411121),(651,34156139261156903793131568),(652,11806208973589042167833),(653,122105197422654854925770786),(654,134154512982199),(655,8412728725739241332886),(660,708167595791243854139286085654),(661,12416639149),(662,34154552733070276633559054),(663,1135039063399170220),(664,124258908324022),(665,118210050842783),(666,113810192195741),(667,14698602667),(668,15033966688),(671,102816686727318),(672,896306371543924372040243961903),(673,995413728974946458),(675,120411020517526),(676,15772475547),(677,8855419053355559501905),(678,114363102126230),(679,1026941125993382038),(680,129206173704365),(681,66497598520821549844570252),(682,139103389049013),(683,16443400371),(684,139103389016245),(685,129208120066218),(686,1135031363193684118),(687,129208120066221),(688,120960977658058),(690,103916131229846),(691,66498742218954119836770449),(692,129204361674911),(693,12617998519),(694,1058466322915647630),(695,132501755133982),(696,13023964301730452537376),(697,69823878784449526474899660),(704,12765556771658043711519),(705,124523528821360612035919904),(706,85771571175457),(708,8782530966338704681682979587874833),(709,102816619511962),(710,309512515282083774287235506198),(711,129208187412646),(712,103366643867802),(713,9298068826046585380957),(714,126037084298715317290639386),(715,1876146),(716,765690009562390577),(726,1751936541212688390),(728,1769950939722170374),(730,14315123789751604543522),(731,1823994135250616326),(732,1842008533760098310),(733,15089887040847405711394),(736,3547451),(737,37782916774058281973399612),(741,1765424249612419078),(745,3514649),(746,3547417),(749,10552217703737335218207),(754,109412398870107956041179215),(755,3547423),(761,102816485294234),(762,3186983),(763,32342123337929554871451679),(766,1008911880251736097),(773,3481903),(775,3547439),(780,94904624852840169098043423),(781,3416379),(784,11843791580102031720474),(785,2398328957001978265617),(791,3547457),(793,86441553765684210439553055),(794,14942313105852063088706),(795,27808651518889292021841934),(796,15052993570294320398402),(800,118211393167510),(801,102266997989527),(802,12282224791),(805,3481935),(806,3514703),(810,1040432130646196270),(814,3514715),(822,63169953139549035506647062),(830,2974017),(832,32342381650910976496189482),(835,1080990919330029743),(840,127008023118031),(844,264946674421302480245042307086),(846,2656650938473884303366),(849,24181431311140196295327758),(850,23879015370781403396653070),(852,1026942225773822109),(853,1292583126337929242),(861,309514329630174494103362068497),(884,4612122915974116999197),(912,1013423729169260689),(932,851283146125410461),(934,1035947771532107803),(947,8855477611151603654824),(948,127005875372078),(950,103366643802269),(951,34156139369260888915304480),(954,8265123235304366096417),(1016,14206428078128464511811598),(1051,12987070831177367224352),(1059,12322934001327489499206),(1060,125359158403281),(1061,113813011112078),(1062,3383583),(1068,19647258394216945615585302),(1069,15436873817),(1070,131956428636249),(1071,10551947470165694996502),(1074,96768164479022),(1075,1292568830941724704),(1076,8264979067335235330075),(1077,15237573604870793191453),(1079,3383599),(1080,27808651491859996669722653),(1081,1035947773545144347),(1083,95664692748331),(1084,3383611),(1085,1013428125940572305),(1087,8855148803293056737310),(1088,13893165238),(1090,15034138713),(1091,1058466873409683663),(1095,8523422700980246069390),(1096,8412692695292820635790),(1097,1026937277166215368),(1098,1058448728581857422),(1100,1026937277300465809),(1101,128649974521913),(1106,132503030833198),(1107,11806425149669892284448),(1109,2482463),(1112,10551947470165694996494),(1114,131952738099312),(1116,11142315338119512449038),(1117,1008911880251637793),(1119,1013406134097330321),(1121,968374535870169230),(1123,11806479192865622130736),(1126,1657386792527454249),(1127,309517351501898090115840081937),(1128,113254932684857),(1133,1080990916444282979),(1135,14508844000472858901004302),(1136,1044962122311065775),(1138,264943047090355745753244368913),(1140,932341340871843994),(1143,3514721),(1145,1445708812874547232),(1149,3383643),(1150,29319845682389375690997777),(1151,1657452763560935472),(1153,86322065391674),(1155,594245071879327059109264850984),(1156,1040449725382910154),(1162,1040432131183337622),(1163,1139536064883155144),(1164,3416445),(1165,117659825176744),(1166,14315123807345938333762),(1167,1135006073687965820),(1168,113811198918822),(1175,102816283885727),(1184,19647258394225192422604814),(1186,3383631),(1189,3416411),(1192,2744607),(1193,13960339654),(1194,120960977617103),(1196,1040432130981970062),(1197,1040443126635159694),(1199,1035913680564756539),(1202,19647110820264355939139598),(1205,113812004274351),(1206,1035930179481075739),(1208,72543814295617704243101838),(1209,3481969),(1210,123617277192009961460531234),(1211,1135030266030686301),(1212,129206173802669),(1214,1080987070167130256),(1216,94905289007684416478355482),(1218,19647110820272602746191886),(1227,11142315338119445266446),(1228,19647258394225192691040270),(1230,927841589400035343),(1233,1085492868750647503),(1234,15772434587),(1237,15772434575),(1239,9335079442422691348680),(1240,3481963),(1242,103915594293390),(1243,96218677321870),(1244,10551893420373096783894),(1245,3416427),(1246,72846045714492564115300508),(1248,1080943079768596527),(1251,1035946125889749142),(1252,1013428127551529110),(1254,13577366650333239574576),(1255,1040449725315760270),(1256,8412728729038447386839),(1257,7084252354570109820987),(1259,8412710711340798935190),(1260,8412710711340798976150),(1264,1026944424662982860),(1265,100615380688935),(1268,1026944424931451080),(1275,123705729695889),(1277,129206173646957),(1280,8486475169637500305608),(1282,118211594494102),(1284,1292586425544015904),(1286,1103513866007642316),(1290,1292566082363932698),(1292,14765744338),(1293,11806479192865420607517),(1294,13356005721448725102666),(1299,134702725243050),(1301,29319698112917294823981070),(1302,10551803340134145040406),(1304,1040449725517127830),(1305,12765709902292852490266),(1307,13960339611),(1309,87971601817742),(1316,29319698112917294823981078),(1317,1876178),(1320,1085494518957400233),(1321,1585320400450560032),(1325,1085463728873414798),(1326,113810125045910),(1330,111611168940186),(1331,309514329630133965006056054801),(1332,34156139369260889183813712),(1341,23878683284360327426474001),(1342,1058470172011749578),(1343,9298240006267967611082),(1345,7600923328665922953231),(1349,532377691032703401500782886926),(1354,1508759207657734176),(1359,120410617757883),(1363,15839617250),(1365,129206576603278),(1366,1040450275608510671),(1372,8117522243524672831628),(1373,104576695564622343550132250),(1375,1058460275534569670),(1376,34155069322960886986653713),(1378,8560329705972183711912),(1379,37783101309053012942479389),(1386,19647258430245742634549270),(1388,1085496717980852429),(1391,120960977617099),(1392,1878069771875745852),(1395,9298140877039728304144),(1397,34155991687204313848217632),(1401,113813011087535),(1404,11806353092076122865689),(1408,127008761258150),(1415,138554908508349),(1416,9298140884736309698590),(1417,37783211944482009621430304),(1419,29319845686869884500394006),(1426,11806479192865622130720),(1427,11806479192865622065184),(1439,1044962122311327951),(1440,1085463728604979342),(1443,8892371093253319475216),(1447,129207784571087),(1449,111232981829703800906448928),(1451,123616834470152191827386402),(1453,3689605547961170067474),(1455,1026942225639629000),(1456,1711489362825216060),(1457,1585388571379564576),(1459,12214607961),(1463,1040428282691272873),(1465,15100985468),(1469,711654512695975969),(1471,19647258443765338347929626),(1472,9298023808193931870364),(1475,96218408771726),(1480,1040432681274695830),(1481,309517351944682983435171766286),(1482,1040455772025569454),(1485,11806208973588706598929),(1486,67707557569739948162424879),(1488,1040450824424702118),(1492,8043708243427744768027),(1493,15369691343),(1494,8412692696942356586638),(1496,1630414672719790122),(1497,1044962121573064870),(1502,1040450275608436886),(1507,927828394320977935),(1509,8892398125847945208020),(1510,7600896314770914394139),(1511,8855274911783164182555),(1512,12987070831177165439005),(1513,1085496717980573866),(1515,7600923336362504347663),(1519,96768768688283),(1523,864790096045736000),(1530,121510666354899),(1531,11806425149670160719904),(1532,842269349196808334),(1536,119853277724761),(1540,12322906976431257542670),(1546,972895731106365598),(1549,1026944424327389329),(1550,120960977551517),(1553,12416573609),(1557,990912328639144093),(1564,8523233530552564129959),(1565,6863017556719449718934),(1566,72544072590563283458965672),(1568,12322780866295170981919),(1570,968374536943952026),(1571,11812593830),(1573,129208119705630),(1574,15771877406),(1575,968376736504078478),(1578,1080977172481187921),(1580,12987016787981637378080),(1582,9298086833846011830353),(1589,7084252339176946802713),(1591,1080990919329906854),(1593,96218006151325),(1597,1058472370632253582),(1598,8634098664021563957402),(1601,13355924648408021327914),(1602,8265006124671691874448),(1604,1026926830597660840),(1608,8412728729038313152669),(1610,124806650757288),(1613,111613048217770),(1615,123615100178952994213257234),(1621,1135036313881682090),(1624,1040432681274720431),(1627,539769061058762446553242501160),(1629,1040437628540108969),(1630,127004197077022),(1632,8375664084311025746090),(1644,264946977058585753522872246294),(1646,1053944579600277547),(1669,94907429095759373452927002),(1674,1441205211435073561),(1677,9298212975316300472413),(1684,32342344752912628957028366),(1685,123315045737123898500644930),(1686,1026919682966642856),(1689,10551803340134145040398),(1694,7600896314764337471503),(1696,8855491099955487432747),(1713,138546787393625),(1714,102261091672122),(1727,264946977058585738679398121486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc1ad8a1d0f15 0x27841f48909157e 0x1dfc4408323095e 0xd943ac85890d0a) (w 0x1e1402c877d0f12 0x7243c3877b0e86 0x1de43c880130e46 0x16842d2878d0b52)) (q (w 0x77e1eb81de80b3 0x26142fa800d02ed 0xb2c2be85b512ca 0x46c29d88cd0592) (w 0x1e143bd803f0d2e 0xb263a181c9042a 0x1444289819d0f15 0x77c4ce419d8f1a))) (q (q (w 0x1de400987230592 0x16435e878d0b52 0x16843c88789033a 0x5ec1cd41df8b4a) (w 0x72415c87490236 0x1e342d487790f22 0x1db408785a10b4a 0x16842d28791033a)) (q (w 0x77c3ac805b021e 0x1663c480590d7a 0x1192087c4830b39 0x3943d9419d836e) (w 0x6de16187fc81cb 0x4b20efc3471741 0x31ac3da412d8276 0xcda096c1d9025a)))) (q (q (q (w 0x364228413b8b42 0x76429b813083b3 0x99c56f85608263 0xa942b1830283b3) (w 0x7243bb82c71626 0x2d406c82c38f22 0x245c5af87030a86 0x170422d82670d52)) (q (w 0x27443c18c590cde 0x10b43be878703b2 0x4c05342c98392 0x764164831b13ae) (w 0xb263c6878704ce 0x11fc23e82c30e05 0x1c8c07f809d13ae 0x179c13380b50026))) (q (q (w 0x1e0c250866f0b82 0x10b40e4878713a2 0x1e42161c1d908b6 0x1c0c24085a7047e) (w 0x27408381c9145a 0x18bc3bb82c30a9e 0x1e0c250866f0bce 0x10b40e4878713a2)) (q (w 0x8fe16481d908b6 0x27436f85a70009 0x1d0c3c2844f0a9e 0x17542f3862f0ef6) (w 0x27443c184a10cde 0x116c21681c90f0e 0xb24009872303b2 0x16133823f153e))))) (q (q (q (q (w 0x28dc17a423f86e6 0x7643c38849047e 0x2c5c3914005800a 0x2d451b80d70762) (w 0x27a425f87830522 0x1e1c0e4841d155a 0x76422d813104ce 0x8fe0028547013a)) (q (w 0xb0e09882ab0f11 0x116c0e48b671625 0x1c0c16389e90f06 0xcbc48b87910d52) (w 0x141f88131097e 0x41a163c1d90f0e 0x158c141824101c2 0x1d0c3c28777058e))) (q (q (w 0x1aa438182670ef6 0x245c3c889e90f06 0xfc409884bf065e 0xb0c0ec8787000a) (w 0xf8c103875881c3 0x2a7c29b835b005a 0x136c07080130e46 0x99c0e482c3097e)) (q (w 0x2741f883270262 0x8fc3be80050a8e 0x131c4e987c0800b 0x133c26a84cc81c3) (w 0xafc087882a8263 0x135418f82b90582 0x6b40b0410f89a6 0x2a9c48f881f0a26)))) (q (q (q (w 0x133c47082e50b42 0x1f2c3a784d309a2 0x5ac5f387a1021e 0x208c098816f02e2) (w 0x206c3b384e30b4a 0x2f9c26785a51046 0x1e1c0b7817102d6 0x6b623b8c2a821f)) (q (w 0x135426784cd0f0d 0xd7c185861e847f 0x20043ef82a308c2 0x130c5d5824107d6) (w 0x6bc48d85971496 0x13541728aa7103e 0xb04087880d09a6 0x247c5f3823f0f42))) (q (q (w 0x133c0b8816f02d6 0x5c41278596847f 0x8fc47087868587 0x167c26884cf1036) (w 0x1f7c0eb8800847f 0x246c3268b3f0986 0x5d419381f10c1a 0x135426784df09ba)) (q (w 0x2f9c087880d09a2 0x208c0b7817102d6 0x207c0d7881b047e 0x1e8426984cf154e) (w 0x238440d410f85ca 0x134426782c3021e 0x1e1a087c7870262 0x52087c10f006e)))))) (q (q (q (q (q (w 0x2a448484fd0762 0x1ae401b8727025e 0x5603482e5005a 0x43c198841f0645) (w 0xf3c34887368263 0x1cb4177810f0e5a 0x5be177872c82d7 0x43c09c889307f1)) (q (w 0x43c44c840c82e3 0x256400c82e483af 0xb40eb887f011e 0x123439887270066) (w 0x5c439d803702d6 0x5c6396842302de 0x5ac3988015075d 0x56396842302e2))) (q (q (w 0x5402e88990751 0x1cb4211816f02e2 0x1741d74015821e 0x14441d8853c82d7) (w 0x22e4416850b074e 0x25cc4e0802b0f46 0x11c08185e30c16 0x5bc04787b482df)) (q (w 0xdc04e83cf091a 0x43c1cc800907f2 0xfe441782e5074e 0x23fc5d9416f821e) (w 0x178c0ba8d4112e6 0xec408188df027a 0x4c4348855b091a 0x11c04e800902de)))) (q (q (q (w 0x1a417283950056 0x540b580370732 0xebc177810f07f2 0x4c606186aa8057) (w 0x5ae36486bf0a52 0xbbc4d18b531a81 0x6a41ba810f0762 0x18944b98399043e)) (q (w 0x84c1c485e3109a 0x5be01b87b90d9a 0x22ec09b80510171 0x974004879280a3) (w 0xe6436087b30096 0x1441b9835b07d6 0x12e0158015006e 0xe120b8c297038d))) (q (q (w 0xadc0b541a98426 0x5c40ba827d0352 0xdcc01980310096 0x1441ad83eb02de) (w 0x107c01583ad006e 0x217a025c09d002a 0x1441f587a30262 0x25644018009006e)) (q (w 0x12c17283730066 0x27400a802b06b6 0x56015802d0732 0x1741d682ef1131) (w 0x56054810f002a 0x5600a84230151 0xae07084c70f25 0x4c00ac015014d))))) (q (q (q (q (w 0x2fd200ac0150c8a 0xe0c3c8404b889a 0x7243c187810eee 0x43c19240518e46) (w 0x4c608789d881c3 0xf3a0b5c10f122d 0x43c4f0416f821e 0x6a6087889082e3)) (q (w 0x5ca0e3c10f067d 0x43c4244173821e 0x7c608786a883af 0x223a10fc10f0805) (w 0x43c4d7423f821e 0xb0e0878bac852f 0x268a163c10f1835 0x43c64442c9821e))) (q (q (w 0xc0e087854e8597 0x86a0cac10f0329 0x43c28f421b821e 0xc7e08785728617) (w 0x3242191c10f13d1 0x43c2374325821e 0xd1e0878d2c867f 0x1b21b2c10f1131)) (q (w 0x43c0ea406d821e 0xdfe08783b683ab 0x56a1c1c10f0a1d 0x43c0fe415b821e) (w 0xe087800283fb 0xbda087c10f0271 0x540f5413992ea 0xc3c2c041eb955a)))) (q (q (q (w 0x105c27843858622 0xd2418c84c301c2 0xc3c0c543198556 0x1124098418b8622) (w 0xee409a8a948263 0x12043e48709108e 0xc3c186845b08ea 0x6ec1ae8172826b)) (q (w 0xaac1a981c10aaa 0x70621081708377 0xfc419783231431 0x12a450c434984ce) (w 0x29f21a4c2670692 0xafc5bf435386ee 0x1e5438481af0713 0x35c06c80d1022e))) (q (q (w 0x1dec01b87ad016a 0xd243e2439f8f9e 0x4d450c43a78f9a 0x1eb43e78a1d0faa) (w 0x211c32489bb006e 0xc3418783a70f92 0x99c3bd83130fa2 0xddc2ad41358f8a)) (q (w 0x1f143e681350a6e 0x116c1d88130826b 0x1ca40948a370263 0x221c14880b501ae) (w 0x1f243bd80370f5a 0x1f0c3e28267074e 0x8541cf4291826a 0x17f4098823d0ebe))))))) (q (q (q (q (q (q (w 0x35c01180d10e52 0xdcc50c82f5016a 0x99c09a87c30522 0xdc3d687d10f8a) (w 0x4d61d387c90ef6 0x35c51b81310e51 0x75417a80c7016a 0x43c173837312aa)) (q (w 0x1f243bd80370f5a 0x31e1338135074e 0x15c087ca5b0ebd 0xa409386c30d4a) (w 0x4d4187830d016a 0xdc3d687290252 0x4c61d387c90ef6 0x23436183e3021d))) (q (q (w 0xc0c17a809d005a 0xc3439481290262 0x1dec01b87ad061e 0x14dc09a83a70f92) (w 0xf32046c0c70f86 0x116c50c40c7814a 0x1dec063808d021f 0x1f22046c7c504ce)) (q (w 0x118411441318b4a 0x1f2415c8129026b 0x14cc2d2856b0e52 0xdc3d6859f0faa) (w 0x1f143bd808d0f8e 0x75623081308253 0xb0455385110b86 0x1eb4188830f0faa)))) (q (q (q (w 0x2343e3877b006e 0x167c15581290f2a 0xc3c0ea86808253 0x1f1c3ea83110626) (w 0x75609487cf011a 0x75211ecc230539 0x330424b4291834e 0x23ec0c5813085cf)) (q (w 0xb9c3ca88c70c4a 0x8041448209044e 0xdc3d6817f0006 0x1f5404687c70ef6) (w 0x11c62787288263 0x1f1400483a11882 0x2d4225865b0c96 0x7540d787950b16))) (q (q (w 0xc3414881310ebe 0x1f1c3bd8311061e 0x167c09487cf011a 0xaac3e741298f9a) (w 0x196c4d88a1d0f9a 0x3042ae80b50896 0x1f441888313061e 0x1f543bd824d0252)) (q (w 0x2562098c08d0f8e 0x1d7c02d87cd037e 0x48406f83e30d86 0x15ac37287290572) (w 0x24098809d014a 0x1eb4187830d0f8a 0x4a43e8877b006e 0x7f41f1875e81bf))))) (q (q (q (q (w 0x2942b5872905aa 0x37c3bd830f061a 0x1dea098c7c5013a 0x15aa098c1310012) (w 0x9341408193046a 0xb742b5418b8672 0x37c0c5855902e6 0xce412682810326)) (q (w 0x1b0a06fc77b0262 0x496394825d024a 0xcc4098c3a312b1 0x1f0c3bd80690f9a) (w 0xe14394418b8f8a 0x1a0c11f865d014a 0xc3c0d785030f9a 0x37c3ca877b0626))) (q (q (w 0x1f143e1808d0f8e 0x273c3e641d58ebe 0x1f0c0ea87cf06ea 0x4920c5c18b0f8a) (w 0x62c023806700ba 0xdc3d68311061e 0x1e5404687c70ef6 0x892092c7c301be)) (q (w 0x16844ac87d5034e 0x170406180370f5a 0x1f4442387c90cbe 0x192c620875f0252) (w 0x2343e383850cb6 0xc3409280df0f2a 0x62e3e6877b061e 0x197c110862f1735)))) (q (q (q (w 0x51c22587090d86 0x230c08880b50286 0x1eb4188830f014a 0x1e5409487d1006e) (w 0x1dec04687c701be 0x1f120eac18b0e52 0x252c22580b51186 0xc343e488470c92)) (q (w 0x2343e38311061e 0x1ca409487d1024a 0x1f120c5c77b0316 0x1f120c5c18b03aa) (w 0x2d40a1810d014a 0xc4422580bd0e12 0x19244a583850e52 0x4940c580470742))) (q (q (w 0x2343e3830f061a 0x2363bd80df0f2a 0x1b9407184390349 0x1f44092808d0f92) (w 0x1eb4187830d0252 0x40a046c77b006e 0x18bc2f382fb055a 0x7ac21e81a881bf)) (q (w 0x16841bd40e38662 0x71a086c2ab172a 0x2f4c293821f063a 0xaac13681910292) (w 0x8e40698369032e 0x5cc5e9821e824b 0xaac18e82ef051e 0x4940698369032e)))))) (q (q (q (q (q (w 0x28341344129821a 0xfdc5e5842904fa 0x2ec1c181250252 0xda406982ab0472) (w 0xc6c2364125821a 0x15641be8bcb09ee 0xcc1d2801d0492 0xda40cb82ab024a)) (q (w 0x71a069c10d01a6 0x38419783f70b42 0x43606982ab0176 0x59c27b83750979) (w 0xbbc2d281258a5e 0xc7405d855b0472 0x14c2094c2ab021a 0x31bc27b827d0366))) (q (q (w 0x14bc0928167084e 0xe0c2ad82390b4a 0x4341be831d0176 0x4362d081290556) (w 0x49608680330749 0xc84094c5a508d9 0x43409285050b42 0x5a41248ac48293)) (q (w 0x30e400e418b8556 0x62e155858f0316 0x13dc02a81691875 0x65e155818b062a) (w 0x12c42ae81691879 0x108c1bd81c5032e 0x38429081c70666 0x14142d080d30556)))) (q (q (q (w 0x34e0a4810d024a 0x14142d0831b0251 0x2d3a086c10d024a 0x34c15580e1071e) (w 0x34e0a48125021a 0x27e046809f193d 0x18dc1ff811500f5 0x1ed423184e70312)) (q (w 0xd7c2cf85a10f7a 0x1f0422180e50e0e 0xe6427c81af030a 0x1a7203dc779002e) (w 0x28ac041800f0676 0xee402b82510196 0x219c080400f811a 0x39614a86fa8197))) (q (q (w 0x10ac18383270349 0x49609f8182821b 0x1c9a094ca1501fd 0x4dc37186c1023e) (w 0x4de2b38118823f 0x48440b85a90f81 0x2ef209fc73f0246 0xe920a4c0e10706)) (q (w 0xd140a4852506de 0x28c0c541858556 0x5a40c040a3849e 0xe2c0e180a30962) (w 0xbbc0a4831b0176 0x109a051c2ab0a62 0x5261c1814905de 0x14841c581ef0145))))) (q (q (q (q (w 0x9e2051c1490556 0xe542188bc70a0e 0x68c208807707da 0x5cc174818b015a) (w 0xaac4d580d30962 0x1de625803705ca 0x15c0fb88ab0811 0x1044073802b0782)) (q (w 0x5d42b18b0f04ea 0x5a41248c6f04d2 0xdc4618c4b00ee 0x150c17285210146) (w 0xe3c5a789ab004a 0x70c0de81c5074a 0x69c190802f0066 0x34c15581490176))) (q (q (w 0x52405d8537030a 0xcc41f440778556 0x156c15584fa8147 0x63404440ad838a) (w 0x18bc2e082f905ee 0x11844798b248113 0x39e2d0883c8177 0x6aa0a4ccb105c9)) (q (w 0x2342db4181811a 0x62e04685b88313 0x24720cbc08d0c69 0x23431c41a3811a) (w 0x6ae04685ac8353 0x90a0d9c08d0b61 0x2340b041bd811a 0x57e046815e82c3)))) (q (q (q (w 0x2fa0eac08d1a55 0x23401f40bf811a 0x5160468144807f 0x7420f7c08d0769) (w 0x2342c441d1811a 0x56e06a815a811b 0x1ef2100c0cf0b15 0x26e210fc037052a)) (q (w 0x89604e856b06c6 0x30431280b5062d 0x1e32113c22505ee 0x159414e4243806e) (w 0xa1c2b58281116a 0x93e121878d049a 0x9461cc80090f19 0xae4090821f044d))) (q (q (w 0xb9437b873b094e 0x1e340da80a50ad6 0x1ef412782510fca 0x3e416f41b58486) (w 0x89e0058bf4843f 0x11620e2c1c5048d 0xdcc06b84eb002a 0x91e13380168487)) (q (w 0x93e1b982f5002d 0x93c01483731095 0x28641c68a3684a3 0xd62136c24f048e) (w 0x151407d85090aa2 0x12fc2b6850b02a2 0xdc13680e106da 0xdcc14b8029005e)))))))) (q (q (q (q (q (q (q (w 0x34450c82510646 0x123c121824f048e 0x3ee1b9824f0052 0xa407d800518f5) (w 0x11443f94243849e 0x36407d8243097e 0x273c3bf4243849e 0x93c1b980fb0052)) (q (w 0x99c22a40fb8486 0x95c05a80ca8487 0xdc11287c0849f 0x34a40cf880a84a3) (w 0x304067871d0ff6 0xaac41c82510672 0x93414484971066 0x67e3d5800900ae))) (q (q (w 0xc41fd855b0541 0x162c100812f01b2 0x1fc42ef81a71296 0x139404e81751372) (w 0x3e424e819f0a7e 0x1eac00480570732 0xf4c072824e833f 0x9340cf88170b4a)) (q (w 0x2402b80370f82 0x7cc3e040e58f56 0xaac419419f806e 0x14cc3fd41f3892e) (w 0x9340df8444849f 0x8940044251897e 0x9ac48f81930672 0x14ac12882e50ad6)))) (q (q (q (w 0xdc3e0824f0e7e 0x7cc3d584970512 0x39417241938f56 0xd9c0c840e5853e) (w 0x82444a84bf01e2 0x202c4a5862505f2 0x9cc01485df109a 0xae42c580b501fe)) (q (w 0x15ac658809d037e 0xdc3e0824d0502 0x2414f819301ca 0x205c2c980aa81cb) (w 0x29ec36a832d13ee 0x69c0df803305ca 0xae406a86fb056e 0x39439f80090ad6))) (q (q (w 0x35601b87c1049a 0x1cfc08a824d125d 0x20ca06ac0d5033e 0x1e44017806512b2) (w 0x6340e58b5a81cb 0x9e415c8590831b 0x18b407f8af9016a 0x48c2e785d3109a)) (q (w 0x64601b87bd0886 0x1cec13c81b50fed 0x117448341938886 0x12840e7818f08be) (w 0x97c312866305f6 0x3fc56a8341109a 0x2c405781931492 0x10e439d81230322))))) (q (q (q (q (w 0x72058c0370f7a 0xe4c5c8401d992a 0x42604e81088247 0x63e104851b0ed1) (w 0x1e4a0c8c08d0cdd 0x172a0c9c7b30186 0x22c442f80530366 0x6ce01b81c8833f)) (q (w 0x72e13782630505 0x2ae20e7c0b90dd9 0x1b2a0f9c43d064a 0x4ac383422595ce) (w 0x1232127c5850d82 0x154c08c42518366 0x6cc08f4119808a 0x81c0cc834684af))) (q (q (w 0x103c50c4199840a 0x47c01c80ef0ace 0x6cc08a847701a2 0x8160d9811704a2) (w 0x81e08a82eb0b09 0x2e409582eb0d81 0x4540d982070e0e 0x11dc53284568257)) (q (w 0x4ae08a80d70256 0x6cc08a82eb0419 0x1eea095c2050256 0x6cc096420580f6) (w 0x66c00f4207865a 0x38200fc07500f2 0x81c1064075940a 0x93c05c40798366)))) (q (q (q (w 0x14d400540e18366 0x5c425a80e1022a 0x1040f9419b822a 0x45424484b50192) (w 0xbc2020c0e10336 0x28ec01084ab0b4a 0x10408a80c90a6a 0x8603c812b01c2)) (q (w 0x8408a81830391 0x145c626834e8043 0x1c9439d82c1042a 0x8ea020c12109e6) (w 0x104393828d12a2 0x2744ac832705ca 0xbbc2138a01084a 0x6cc0b680b5005e))) (q (q (w 0xea017c021027e 0x3bc13882e903a6 0xe408a802f01e6 0xbe01081b3022e) (w 0x1e4c3d980010f75 0x1044bc809d0e4e 0x9c420782e9084e 0x16c07980ef05ca)) (q (w 0xbc0238029005a 0x121401c813f0392 0x45408b80b90b42 0xec4010812b0366) (w 0x5c416383dd07be 0x840d9811f07b6 0x601081b3091a 0x47a017c02104a1)))))) (q (q (q (q (q (w 0x6cc000802f07ae 0x5421240018042 0xb9200ac9c90656 0x5419f402f80c6) (w 0x45c01e8171096a 0x6cc08a8257091a 0x26a01dc0010042 0x7c01480ef0232)) (q (w 0x10f421f8171008a 0x4095800b096a 0x123408f8117022a 0x60d980210076) (w 0xb9200fc56701dd 0xc9400f403b8466 0xb1a00fc039087a 0xf625a80ef081e))) (q (q (w 0xcfc23b8015044d 0x54005403d807a 0x7c01e81ad067e 0x408a80cf0072) (w 0x9440d98117023e 0xb1c20d851c8083 0x305402084b501de 0x33c01c801f007a)) (q (w 0x408a8117023e 0x601081b304a2 0x7e21482c30855 0xb92010c0370f15) (w 0x2fe417240398446 0x179c4dc82e4807b 0x63c20281968083 0xbec05784a10566)))) (q (q (q (w 0x18942e786630a32 0x1e62b88836808b 0x1ff2057c1bb05c9 0x55c0fb40b990d2) (w 0x6645c840e182b2 0x11c077c17f0246 0x121a08cc09d01e7 0x48615580770c86)) (q (w 0xc1435f8233188d 0x5fc00181210f4a 0x30c28684e90f32 0x11c5a0412b8172) (w 0x49c3d286bf1afe 0x5fc00184610242 0x1e743cc87770f56 0x2c040908332824f))) (q (q (w 0xaac0bf8003039a 0xb0409a87828243 0x32a09fc7790f22 0x33620acc2890a2a) (w 0x2d0404e86cf044a 0x564023804d01de 0x5fc06d80030242 0x167c0958127027e)) (q (w 0x13a2026c39903da 0x2e40c980c308e6 0x11cc3d540b98732 0x112090c79d0f26) (w 0x20a46b186fb052a 0x1163318a53029e 0x1b8c3e08439106d 0x5c03b809d008a))))) (q (q (q (q (w 0xa540e740458cc6 0x1fb440b814b024f 0x48409f80450f6a 0x1e92022c0570732) (w 0xd52090c79d1576 0x17dc40887bb1a36 0x38402280f70242 0x178c426894b0c16)) (q (w 0x167c05c81010bbe 0x3e402682e500ae 0x11607c848d0732 0x274091837f188d) (w 0x1360bf80530206 0x6ac152808515a9 0x68c0ea804d037a 0x213443c88ef14a6))) (q (q (w 0xa2417b86250c5a 0xb043ff874b0006 0x202c23584690f36 0x21343128d14809b) (w 0x14e04e81b90dd6 0x265c00680bf054d 0x213443788790372 0x68c65b83430c4a)) (q (w 0x82c044866f14a6 0x20140d78999041e 0xb9402b805300ee 0x8a4234846b009a) (w 0x1e042cf880b0582 0x1ffc3a583990fd6 0x1ff43ba87b30f36 0x10a006c0f9008a)))) (q (q (q (w 0x16940064045813a 0x7ec144817c801b 0x217c2ef861b0b1a 0x13606182c1008a) (w 0x14e3f4849f0451 0xb0402985a50fb5 0x343cb87af0fd2 0x157c00e40898b3e)) (q (w 0x7ac1558375051e 0xaac5288ad90706 0x1a60348130803b 0x1e7205cc3d90819) (w 0x23433788370b4a 0x1a417280b90d7e 0x1e7c0f58331085a 0x2243d587930e8a))) (q (q (w 0x7fa046c7990b3e 0x28c404e8a49173a 0xec41ec82c905de 0x10b406180f90d22) (w 0x1aec3da40b983d6 0x2e41ec87c10d82 0x1a417285a50d22 0x740f58331085a)) (q (w 0x5c046859f0112 0x29242c68816803b 0xbbc12c8a31013a 0x10b434883b10592) (w 0x1de42d280c303d6 0x74044859f0eee 0x22400e877e8113 0x1a61988068803b))))))) (q (q (q (q (q (q (w 0x1b22044c7d90fd6 0xec41ec84a50322 0x169421687fd12a6 0x1ffc3a581eb0662) (w 0x2243f582e50f66 0x1e0400e800d0fb2 0x400b400d803a 0x3ba006c00d003b)) (q (w 0x1894023884d0bb6 0x22606182fb0196 0x2360f583310381 0x2e65c881230479) (w 0x20d42fb80bf85ca 0x1e404e883d030a 0x217437b82950162 0x204c40387a701f2))) (q (q (w 0x1f9400687f70f1a 0x1340734079801a 0x20d43c685f705ca 0x1e9c403807901a6) (w 0x19ba03cc00d0fca 0xcd41b880b181be 0xb141af810c81c3 0x2e4448a87a500aa)) (q (w 0x38207bc17f00ee 0xb940bf80f7013a 0x1e743cc83b90032 0x3cc17240e18f2e) (w 0x30c1af85f70d46 0x3de07782e481e7 0xee400c81530b05 0x2562081c85f109a)))) (q (q (q (w 0x104c64181a700b6 0x1a1c25b82ab1022 0x229a086c0c301f2 0x40c08682e5024e) (w 0x177c42689bb0c4a 0x40e070801710be 0x5cc2ce81e5188d 0xae402a8c23055e)) (q (w 0x2e4409189151072 0xb940bf804d0086 0x30c1dc801901e6 0x3ba079c01700ee) (w 0x104c2fb82e500b6 0x27403b80f31022 0x2c06180f90206 0x222079c0e1002e))) (q (q (w 0x1b9c62382950412 0x11740cb410382fe 0x15fc14984a102ca 0x6445383bf0786) (w 0xaf415d810305ca 0x1f7431286630362 0x62430941038e8e 0x18640af8085048a)) (q (w 0x1f8c07782e5042a 0x11c003809d00ee 0x213443c88b110be 0x3cc3a387db0206) (w 0x6a2070c0e1002e 0x10d42c18ad505a2 0x213422e845f0afe 0x30c42f8b171492))))) (q (q (q (q (w 0x294c04381dc81e7 0x252c33183d118b2 0x982043c5df109a 0x2d5c42382bb0c96) (w 0x6a4193808500fe 0x10d42148aeb033e 0x15ec2bb857f0872 0x1174079809d085a)) (q (w 0x1fe1dc835708be 0xc9c47d81a10855 0x1fc62c81a50cc6 0xd7c1ab845f010e) (w 0x3cc04e80770f16 0x1ddc1dc87850e86 0x3843c1877d0efe 0xa540588c5880ff))) (q (q (w 0x21e0bf86eb1802 0x11c02a82c51515 0x2740778b91122a 0x64172817f010e) (w 0x1ff43f587810a96 0x1e4006807f0fb2 0x10f409b817080ab 0x2d410f814d096a)) (q (w 0x26ec46d8a1c80ff 0x1afc03f80ff0bbe 0x1e941af83b1077a 0x21e2d087ab01a6) (w 0xe744e680470735 0xcd406f864f0d2e 0x5fc2d087ab010e 0xd7c005800d00f2)))) (q (q (q (w 0x21e02a80d30f4a 0x34f410a833512c9 0x1e407c808705ca 0x10ac03f8366810f) (w 0xec41de83270d7e 0x193c32f839d1882 0xb9469e8215007e 0xd7c043809d0172)) (q (w 0x1d143cc87a50016 0x34c03c80f90f3e 0xe6c044407f80aa 0x1b5400d805b052a) (w 0x168407887fb1582 0x34c03c817f009a 0x13603f80c300aa 0xb942fb889b114d))) (q (q (w 0x1e44268625009a 0x13603f805501a6 0x22c442f811905c9 0x13603f804d0c66) (w 0x16e16085a10fd1 0xa9c04e81af017d 0x1894426887910be 0xe043f1805b0362)) (q (w 0x1e407c804d0f2e 0x46a026c05501a6 0xb042898c470412 0x1e6c0bf85a11016) (w 0x202a02dc0d3100a 0x6bc4cc82c10b42 0x16c172821500ae 0x1343ec879b100a)))))) (q (q (q (q (q (w 0x13602a80d300f2 0x1c0c2d08ac70f21 0x1df43bb835f00b2 0x34c026878b0f02) (w 0x7a026c07900aa 0x101c5248047013a 0x1a434882e50762 0x10b41f482ab106a)) (q (w 0x1fdc40981eb0662 0x254a00fc7a704f2 0x16e00c80558762 0xcc4034807985ca) (w 0x7aa03fc79d0f32 0xaac00b80878146 0x3ba044c04d001a 0x1c42051c0630152))) (q (q (w 0xafc018802701ea 0x11c5bf89cf0572 0xd9420381af082a 0x640eb81ff1022) (w 0x1a4417283b1042a 0x22400b81eb00d2 0x3e400f807f0186 0xb9200fc04d001a)) (q (w 0x38c0348047080e 0x34c3d387f7106a 0x5d404e8210804f 0xcd4296821512ca) (w 0x38c034804705ca 0x32a03fc79903d6 0xb9400d8215052a 0x5c0718069008e)))) (q (q (q (w 0x7c013807f0186 0x2ec200dc04d001a 0x5bc01f89090d0a 0x1ff4071843d008e) (w 0xb9410a81af00f2 0x12dc155880500d2 0x1fac0f5833107d2 0x1d2c3ff879b100e)) (q (w 0x6e026800d0036 0x7e03180a7047d 0x11c35e83c71455 0x10b4440878d12e2) (w 0xec400c40278f06 0x9c00f82e50d22 0x7ac3c680f90f06 0x7e3c080c30efe))) (q (q (w 0x11c12c814b16e5 0x1dfc3bb801f01c6 0x6c026800d0f02 0x1ed40fc8c588037) (w 0x1eec42680d30cc6 0x1ecc06d85f70c66 0x1ef43d787790f26 0x19b200fc00d0036)) (q (w 0x8fc1d687b5013a 0x1eec203804701c6 0xcc4043842d0556 0x1ecc00b80db03d6) (w 0x3400d87930326 0x7400d8779003e 0xecc23584a2801b 0x7e0a281ee8037))))) (q (q (q (q (w 0x9e00d828b0b76 0xfe0068319002d 0xe0c00b8345063d 0x16ac00682ab06d6) (w 0x11443bf404d807e 0x1e605a8b7e80c7 0x9f42c789a509ad 0x1fe1558077020a)) (q (w 0x11c453f804b038d 0xfc2d083530556 0xaac006804d00fe 0xfe00682ab00c6) (w 0x294c0d4842f03dd 0xac059404b8036 0x1e742cf87050f56 0x2564020866e809b))) (q (q (w 0x14dc0168d650942 0xc0c121809d08b6 0x1e5c221890305ea 0x1e74006804d0f32) (w 0xb9429b89588083 0x99c1a680471a7a 0xee43cc879701f2 0x1e5c3ce80410f4e)) (q (w 0x25c0084041801a 0x1282026c0030512 0x198c17b857f021e 0xb944dc884d0c4a) (w 0x1042cf802b009a 0x21da031c00d04ce 0x2f342458129009a 0xfc07c80630fc6)))) (q (q (q (w 0x2d8c2b040638082 0x1a94426835b0cc6 0x10c17280570202 0xc1c020859f0056) (w 0x10ac1938303016a 0x341338063013a 0x6bc468806080ff 0x1c2c245804305ca)) (q (w 0xc0c05a807f0fc6 0x10401f8063013a 0x72c14e4043801a 0x18613380031846) (w 0x2742168a091371 0x11ec23f8a05063e 0x99c50c845b03e2 0x116c1aa87e880c7))) (q (q (w 0x18c06882430536 0x104021806105ca 0x132021c00d04ce 0xe1c4c04045808a) (w 0x2dc02282e50932 0x11616080f90e22 0x138404e81750fe1 0x6bc276832f140a)) (q (w 0x286417281f10932 0x167c40b804500c2 0x3e413380431022 0x5c020800d007e) (w 0x11e40ef831e8087 0x99c50c847d02d6 0x1360bf8017008b 0x2864699845b03a1))))))))) (q (q (q (q (q (q (q (q (w 0x1d544108719179e 0x3e402b834d0772 0x6bc10a8b7e80c3 0x1f8c5e6848b0fca) (w 0x2862030c0f900c2 0x99c03082670902 0x3402682e5002e 0x10c02085ab007e)) (q (w 0x5fc02287ec809b 0x27405a830280c3 0x85409e82e10fda 0x1fe07c8499035e) (w 0x1fc17280610b55 0x10c02688111026 0x123401f800d0082 0x143bf804181f2))) (q (q (w 0x1dfa020c041001a 0x3ec0204043800a 0xbfc3834041801a 0x342cf80630056) (w 0x1eec3c981af0f6a 0x3e45eb87af007e 0xfe00b804101b6 0xfc27382470699)) (q (w 0x2f5c3d787b5001a 0x7402080db01f2 0x1043bc800d01f6 0xfc1a48016807f) (w 0x118c438400d801a 0xcfc1928014807f 0x10600687a2802b 0x203a026c0c31005)))) (q (q (q (w 0x1e2400685a1025e 0x1860068833001a 0x95410c821d03b5 0x18940fd8b2717ee) (w 0x4a42ef884d0c36 0x30c160858d10be 0x2c9c042818c80c7 0x18940fd82a7164a)) (q (w 0xb042ef884d0c36 0xc2c555407f8186 0xb0409a880e810f 0x169404bc8030113) (w 0x24408040a98f46 0x46a048c057105e 0x112c2cc835b13f6 0x19741f580470386))) (q (q (w 0x1fc24d89c70202 0x20bc40c8063013a 0xb9440182c109f2 0x1e8c16080a90122) (w 0x3403088730732 0x4040238aaa8123 0x18c04e807f0616 0x13e441787e11032)) (q (w 0x1e8c05480971006 0x18400688730122 0x343f9800d0f12 0x15e457085de80c7) (w 0x1fe160858d10be 0xbcc32e81a1066d 0x144c03f809d0936 0xb042c385a5105e))))) (q (q (q (q (w 0x1f4390407f9006 0x85436682e500ba 0x144c08d82090442 0x1fc3f085a5105e) (w 0x12fc41688030112 0x34020804d0582 0x343f9806300c2 0x1340068788809b)) (q (w 0x203c00a84c4809b 0x2d4121812f12da 0x3e4026800d0fe6 0x158c5b084f0802b) (w 0x9040828283097e 0x99c30d8919054a 0x189c0938b2480bb 0x1fcc160812f00ba))) (q (q (w 0x1840068041002a 0x560068789009a 0xa14124817902e5 0x281410d40418502) (w 0x543dc404d84ce 0x43f94015801a 0x36006801500bb 0x251433785e704b5)) (q (w 0x29fc22b40158cc6 0x18e0a082e480c3 0x1f623085a30f21 0x1e0c02885a718a9) (w 0x14607c85a3006e 0x69c0c580850551 0x170433182030096 0x23ec0238007045e)))) (q (q (q (w 0x28cc6bf86bd0cbe 0x168c3c88461060a 0x1e2c2fb835f05ca 0x14404e877f00ee) (w 0x1df43c085a90f06 0x1d0c3bb87850a1a 0x1e01b8043006e 0xd6c025caf305c9)) (q (w 0x11c1f5825d080e 0x8fc51887810f16 0x44c198800500ee 0xdc3bb8007013a) (w 0xdc03e84a080a3 0x198c12981eb085a 0x143c0885f109a 0x1ddc00380510efe))) (q (q (w 0x1e2401b81c9006e 0xdc0834007806e 0x7ac42d4007800e 0x1ac1184051885a) (w 0x144442407d85ca 0x1fe0bc82e480a3 0xb92042c1bf05c9 0x194172408982fe)) (q (w 0x17e02f82e480cb 0xb92035c06b05c9 0x8ac172409182f6 0x2a64b582e4812f) (w 0xb92058c9b505c9 0x26dc17240b38ad2 0x2e60f683f4816f 0xb9205fcb6f05c9)))))) (q (q (q (q (q (w 0x22fc17240c397be 0x37e66082e481a3 0xb92070c68705c9 0x114c17240ef988a) (w 0x24e04982e481e7 0xb9207cc3cb05c9 0x23a417240ff86f6 0x41614c82e48207)) (q (w 0xb92086c27305c9 0x1b4172410f8876 0x44e21b82e480db 0xb92076c0ed05c9) (w 0xdfc17241199242 0x48e0f682368243 0xb92093c35d05c9 0x7b40994129892a))) (q (q (w 0x4be0ad82e48257 0x42a098cc7305c9 0x1114172410b83da 0x4d60fe82e48267) (w 0xb92001c00305c9 0x102c172407380e6 0x4f60ce82e4826f 0xb9201ac03505c9)) (q (w 0x2e1c172406f80de 0x39607282e4827f 0xb920a0c19905c9 0x256c17241459976) (w 0x10602082e48297 0xb92034c06905c9 0x19c63d40a38146 0x53e01b8012829b)))) (q (q (q (w 0x1da0a9c46703d1 0x182095c2ab0256 0x832030c37701ae 0x85c265405f80be) (w 0x1c006873681af 0x1e24047880e82b3 0x1c0068c4c82b7 0x44e08980f682bf)) (q (w 0x1c8c0b2c0690e59 0x5ae003800d02b6 0x12943ce416d8026 0x18b443c88ef0546) (w 0x90415c82f90c4a 0x50404d814901ea 0x55428480e912fa 0x82444283b100e2))) (q (q (w 0x69c012834b0206 0x4fc0a58865014a 0x22406d80f70caa 0x56c0b5806b02da) (w 0x4f40364071800e 0x405188ba80db 0x40a04dc0070392 0x26c02f80a3827e)) (q (w 0x4540e4815b0112 0x3202fc00700e2 0x26e0838071800e 0x1fcc052830b0a99) (w 0x3d602f809b02b2 0x41e003800d0e59 0x23607a805f011a 0x3d4046806b0225))))) (q (q (q (q (w 0xbc432408d8136 0xb0408d82090922 0x1cec2d0873f069e 0x17c003800d0e4a) (w 0x3d404d80db0112 0x12cc081402f811a 0x1ac1e2813f0696 0x17c04d8089005e)) (q (w 0x4083402f81ea 0x1ac051405f805e 0x724044805f011b 0xbe07a802f022a) (w 0x17e003800d0e45 0x444461810f1909 0x1b2051c06b014a 0xbc07c8173114a))) (q (q (w 0x1b4051828e80db 0x24c25f85a501f6 0x26c0ac802f000e 0x1c006816480db) (w 0x1fb2049c06d0136 0x18b422d88ef0942 0x221403e82fb0132 0x40c10482c904ca)) (q (w 0xeac0a083d5004a 0xf1409f88650296 0x36c034809300d6 0x1b400182890112) (w 0x24a012c09b005e 0x4540368089011a 0x1ee2012c0250392 0x294043402f800e)))) (q (q (q (w 0x564047880f029a 0x1a60ac80670f12 0x2d4064895f16fd 0x8540d780a514ba) (w 0x56441787a30fe6 0x1a43c4802f105a 0x442017c05d004a 0x153406485a5137a)) (q (w 0x1fcc0528a5d00ce 0x5643c4802f000e 0xcc402d873a805f 0x5c41e4895280b7) (w 0xcc40f5805b0e62 0x2c441aa405b8e5a 0x16c07d859f0e7e 0x3401787250e4e))) (q (q (w 0x16c2b78025000e 0x34393802f004a 0x43964025800e 0x1c006802500b7) (w 0x19e0528194804b 0x5a034c0130049 0x94017806900ce 0xbe1dc8018804b)) (q (w 0x19e395873b0e62 0x2d4a007c00f0edd 0x11c31789730736 0x3164249866f0cd2) (w 0x1c9c02280eb07ce 0x5c39b8137000e 0x1cac39d87310772 0x1c4012815f00be))))))) (q (q (q (q (q (q (w 0x1c9a022c0070b56 0x1c022807100ce 0x17e0098045804a 0x19e01284ff0f2d) (w 0x2ea4033848b16fd 0x1a601280070f2e 0x3da035c0a500dd 0x294047806d80ca)) (q (w 0x17e00b804500be 0xcb403d83cd0f65 0x19bc30780d70d82 0x1dc3dd81f918b2) (w 0x1e4c3d78779014a 0x62037c025000e 0x1f6012807198aa 0x1a424580790605))) (q (q (w 0x19c00c83ed024a 0x85401280070f2e 0x1bc03e80a500ee 0xbc062804500be) (w 0x31402f804500de 0xe5454186988033 0x1ebc3c9807b065a 0x5a017c007004a)) (q (w 0x19e41780198032 0xfb41ca822d0d31 0xd7c01f8719024a 0x1dc40388351a82) (w 0x1ef43c680a5018e 0x943f287a7000e 0x11400c80670fee 0x17e407801980be)))) (q (q (q (w 0x1e0c022827b00d9 0xe22033c05f0032 0x42c0928711036e 0x31c03b8811035e) (w 0x1fb44098215014a 0x1c3da805f00ce 0x11400c87830f3a 0x19f42a04019804a)) (q (w 0x9fa022c215164e 0xa240ba88790972 0x2fdc0b083010c4a 0x271a02fc1af042a) (w 0x940028267014a 0x4c2033c1590fe6 0x3a414e406f8286 0xb1403f80490502))) (q (q (w 0x194059844701fe 0x9400385a1138e 0x372024c0a501a2 0x16840724065812a) (w 0x12441680ef00ca 0x1e8c05280d100de 0x1f843f987b9105e 0x6401280070f12)) (q (w 0xbaa024c06702b2 0x12fc09d4065828e 0x2942a3804d087a 0x50c260404d84ce) (w 0x1e243f9801900df 0x278c4a0407982b2 0x1b343a6804f054a 0x257c5fb862510f2))))) (q (q (q (q (w 0x13410a887b00f2 0x1ee441787a3014a 0x6400387f30fc2 0x1e240ac8049004a) (w 0x1ecc06982048093 0x182026c32d00ca 0x6415580d30b42 0x193c1ce40618092)) (q (w 0x1afc1de804f0102 0x19610a80250f2e 0x824160834f0235 0x2242d083290e7e) (w 0x1cec3928727189a 0x1c00680190e46 0x191403640798092 0x1e603c80490026))) (q (q (w 0x1cbc02285a10e7d 0x1c9c3958349197a 0x94396873b0e4a 0x1c00680490032) (w 0x2f45bf404580f2 0x4ac15f878119ba 0x1dfc10a8703000a 0x1c3bc877700b2)) (q (w 0x34c01787ba80fb 0x5c1de80c70f66 0x1e4c3d7804d0d82 0x11403e8025000e) (w 0xbe00c804900f2 0x1e941af887b00c9 0x31c052879b01a6 0x1f401287970f32)))) (q (q (q (w 0x1860308044809b 0x11403e887b002d 0x19600c804900f2 0x250443c81751a15) (w 0x2e6c05e804f0c4a 0x1c5c3678805057e 0x17c0ab8300809f 0xde202fc1af042a)) (q (w 0xafc35b870f077a 0x854034804f00be 0x6406380a500de 0x1340308065002e) (w 0x12400c807d005e 0x39a017c04500f2 0x8b46a089990582 0x31c43d80d3072a))) (q (q (w 0x1e343de87a70fee 0x1c03c8045005e 0x740248019004a 0x116c0ec83e08033) (w 0x1cfc160872d0452 0x3439887270e4a 0x642d2859f000e 0x36003800d00b6)) (q (w 0x7a017c5a50031 0x167c00c401b8036 0x1c017820c803f 0x32017c00d065a) (w 0x1ac0064045865a 0x20cc1b088028093 0x1ee43d1880f003e 0x642d2800700ce)))))) (q (q (q (q (q (w 0x1361098378803f 0x230c291828f02e5 0x152452889ab154e 0x13e00680190556) (w 0x3404d80c7002d 0x1b1c1dd80ba80b7 0x1f5c3fd87eb0f32 0x12406d82890fda)) (q (w 0x7c2cf80250006 0x26c02d80450032 0x29403b87ba8093 0x118407e801706be) (w 0x1ecc3e086c11506 0x9400387af0f6a 0x3400c801f0b3e 0x12404d805b008a))) (q (q (w 0x186052807680bf 0x1b1c3f68a670f31 0x943eb87fb0fd6 0x1fa4160805280cb) (w 0x23f2029c0250f2e 0x1eac35f835f08c2 0x132033c79b0f4a 0x202c41c86d518ba)) (q (w 0x346c4728ae6809b 0x19c02682c10452 0x2042026c02500a6 0x1f6c40b86cb119e) (w 0x194030804d0f3a 0x94022804900be 0x26c00c801f0b3e 0x1c32022c05b001a)))) (q (q (q (w 0x1fac3cc88850992 0xca413d80a50412 0x3406d808900da 0x1eec03080168093) (w 0x1e4c3d787b300f6 0x360068025000e 0xfa026c2290f55 0x1c7440580f10722)) (q (w 0xff4029804d0452 0x25dc024800d009e 0x167c02d80450056 0x7c01280070136) (w 0x3600c85a50032 0x34003812d005e 0x3b2003c0190b4a 0x360038b7b023a))) (q (q (w 0x1a00cc24b000d 0xb5c003401f85b2 0xae06c8006804b 0x1a017c0cf000d) (w 0xad4003403f8562 0x12615b8006808b 0x1a026c24d000d 0xb74003404f810a)) (q (w 0x16e16d800680a7 0x1a02fc0a9000d 0x2e40034061944e 0xf601e800680cb) (w 0x1a033c497000d 0x326c0034069899a 0x1b626c800680d7 0x1a037c4e5000d))))) (q (q (q (q (w 0xb2c003407989de 0x1f606f800680f7 0x1a03fc56b000d 0xe400340818b16) (w 0x2600480068073 0x1a042c10d000d 0x3040034087846a 0x2361fd80068113)) (q (w 0x1a047c123000d 0x71400340938252 0x2661678006812b 0x1a04dc12f000d) (w 0x4cc00340a38a66 0x2a62f98006814b 0x1a059c135000d 0xd4003407380e6))) (q (q (w 0x2be0578006806b 0x1a05cc201000d 0x35400340ad815a 0x1e0da80068177) (w 0xf601e80b702e5 0x269404380f30b55 0x111c040809300da 0x2c3a043c789006e)) (q (w 0x1a41be807f0166 0x1e2404384bf009a 0xd601a87f2810f 0x9a201ec0a90079) (w 0x47a049c03f161e 0x2043c440b3812e 0x21643dc40b7888e 0x1f4020809d0e6e)))) (q (q (q (w 0xae40c3820903c2 0x2694017806d022e 0x2d42238789006e 0x16840434041816e) (w 0x1f61be809280db 0x12fc3c4806d009a 0xd601a804f0082 0x9602d802502e5)) (q (w 0x2fa020c04f0091 0x2e4c3c040498166 0x1e2c3be80438086 0x4402f87230f22) (w 0x2bc02981e100b6 0x13c01e8047008a 0xb4c3c04053806a 0x25c03987230efa))) (q (q (w 0xb463e80910232 0x49c057803d017e 0x10400c805302e6 0x2e02016c04f006a) (w 0x51401685ab00b2 0x10400c805302e6 0xb601a804f008a 0x5ca029c14500f5)) (q (w 0x14c08b805b0092 0x13c00c8045005a 0x1eca016c0350082 0x1eec3e086c10802) (w 0x12603180168083 0x1df43c08d290f05 0x17c02487230f16 0x79c02d82390022)))))))) (q (q (q (q (q (q (w 0xf40b98121008e 0x13c08280450152 0xb601a802d0b4a 0x1e2c3be815d0f01) (w 0x3429c403d8f22 0x3608b80110b52 0x51404c803902e5 0x22040254039806a)) (q (w 0xb2018c02d0062 0x1e32022c04f0186 0x9a400f84b7007a 0x5cc00c8061007e) (w 0xbc00880970832 0xc402780450e46 0xd4057802d0056 0xb8c0538074803f))) (q (q (w 0x2c1cb859d0aae 0x78c2d0877f07ca 0x2c4035803f03ca 0x3a41e2809102e6) (w 0x7c0148039008a 0xb401a802b0062 0xb340a9400b809e 0x1e2c3be87810ef2)) (q (w 0x44005878d0f22 0xb405a802f0056 0xd4057804f0072 0x32ac061400b8062) (w 0xbe200fc0350556 0x21404680410c42 0xfc14182b907d6 0x5cc00c80610e46)))) (q (q (q (w 0x114104803b114a 0x16940828039016a 0xd4005859f003e 0x2e018802d009e) (w 0xb4005802f0019 0x3602780a48017 0xd400580e1009a 0xc00680668033)) (q (w 0x2c00c859f009a 0x7da001c09b006a 0x5419e400b8302 0x83c0138138801b) (w 0x1894331801b0416 0x17d40bb800a802b 0xbf2005c20f0866 0x19bc317800b0516))) (q (q (w 0x20c050809f0036 0x5442681011372 0x2e00a886f00ae 0x1e2400ac0a700ed) (w 0xf9c04540198efe 0x2d4040401b8e62 0x15c06680cb034e 0xc10a80090036)) (q (w 0x1fc02b8108803f 0x85400f84f3011e 0x1ee441780090006 0x2d4044401f891a) (w 0xc4dc8101013a 0x2400180570012 0x2542d0801e804f 0x1dfa00fc0190b3e))))) (q (q (q (q (w 0x286c3814015802a 0x1892016c79100b2 0x1fa017c70310d6 0xaac034837d161e) (w 0x643dc8031809a 0x69c05c4035803e 0x59c0ba82ed03ee 0x194037807f02d2)) (q (w 0xae403f40398006 0xe414482f70077 0x178c426860b0c4a 0xc0048057004e) (w 0xc439b403d8062 0x123401a803d007f 0x1fca01ec01f0032 0xe414488a7000e))) (q (q (w 0x178c426860b0c4a 0x240018057004e 0x7c0188035007e 0x17400c803d0b4a) (w 0x6600f80190062 0xc9c21683f10f65 0xc11d84a51812 0xc0388782803f)) (q (w 0x12343bf859f000e 0x12b441b40318ef2 0x1400587810872 0x1e443a187850dbe) (w 0xc12c87830f16 0x1de424680190efa 0x2e39180170062 0x2e4c38140318b42)))) (q (q (q (w 0x1e4400280590f02 0x1df400180570f16 0x1dfc00580190062 0x139a005c7230392) (w 0xc02b801f0b3e 0x198c2f1864b0012 0x1eec00b8027109a 0x123400580190f6a)) (q (w 0xa240ba806e803f 0xc10a88a703ea 0xd62cf80068063 0xc401a859f0fed) (w 0x21343058625003e 0xc01380570bc6 0x7e246800b0012 0x13d400d859f0e75))) (q (q (w 0x2c004804d0006 0x1cb400f8727091a 0x116c0b1401b803e 0x20dc25087070f66) (w 0x1ed4371843917a2 0x2134331801b0176 0x7e005848d004e 0xa42ca83510d91)) (q (w 0x20405a802b0046 0x7dc0a88011034e 0x1bc03c8175004a 0xbe414482090426) (w 0x13403f82b905ee 0x213431285df0176 0x15c01385e30c16 0x7c24680090006)))))) (w 0x7e005801b0032 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,46),(2,14698602678),(3,16107888752),(4,1499214),(5,113262584053918),(6,294039690557658556271586042978902053478414),(7,2292179709580822508467359341346847),(8,1277980),(9,1491103),(10,129208119902366),(11,214),(12,15772156062),(13,1139533864853045406),(14,33),(15,8265109732204347637791),(16,15705055338),(19,157242443956255),(22,96723363741593459669532704),(23,97023012341547089001070623),(24,96725208226811713123778574),(27,1581239),(29,1499197),(33,450647957179700410963663757326),(38,1499315),(40,15034081369),(42,13893156945),(44,15100985501),(62,138553633161386),(63,1540279),(81,14429905055),(85,436899745752383513),(86,138554573152487),(92,12282314909),(93,16912932988),(113,1040455223410811022),(125,1794255),(141,37783101313542317979074592),(167,1581215),(228,1490977),(245,127008090284239),(300,12886392889),(315,43221496380180544797007894),(375,14430150867),(388,37783211994024354503131168),(420,127008694296791),(496,9298167939323516395550),(499,86867928883230),(505,1884353),(582,123158188507169),(634,7932924208287813410846),(667,14698602667),(754,109412398870107956041179215),(773,3481903),(785,2398328957001978265617),(800,118211393167510),(840,127008023118031),(884,4612122915974116999197),(1051,12987070831177367224352),(1062,3383583),(1090,15034138713),(1107,11806425149669892284448),(1143,3514721),(1230,927841589400035343),(1245,3416427),(1304,1040449725517127830),(1332,34156139369260889183813712),(1443,8892371093253319475216),(1512,12987070831177165439005),(1550,120960977551517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x116c05c80331839 0x20dc25080110fd6 0x7c44287ed17a2 0x1234013884d0cc6) (w 0x46005801b0176 0x14dc15c83e10155 0x1ba437e80b900fe 0x2ec02684f507ce)) (q (w 0x1c9c39687310db2 0x46005801b0022 0x140425b81a700f9 0x6e1af85130bca) (w 0x1ecc00d85a50f79 0x168405d87b90692 0x44004804d0f76 0x401385df1376))) (q (q (w 0x6e39380190016 0x213430586250061 0xc01380570bc6 0xec08d401f8012) (w 0x1ce42d080bb0a26 0x1c00d8215003e 0x2c00180010b4a 0x1ec4000c0110032)) (q (w 0x7c2d287f68033 0x2c0008011003a 0x6000872d0032 0x28c00b400b8026) (w 0x1de2000c00b0002 0x1292005c3990012 0x1e0c31688ef00aa 0xc003800b114e)))) (q (q (q (w 0x9640f5842d0662 0x4600083990012 0xe6400487890b42 0x243bf859f0002) (w 0x123200cc0010732 0x200cc0190b42 0x9dc071400b8016 0x9640038011042a)) (q (w 0xc1cc80090016 0x9643118b470002 0x243bf80030016 0xba003c0010732) (w 0xbbc220802d00b2 0x274518864107d6 0x7ac07d8781000e 0x96400c877f0f22))) (q (q (w 0x400583990012 0x41cc80090e46 0x41cc80090f12 0x41cc80090392) (w 0xe640048012800f 0x168c000c0070002 0x401b8014800f 0x241f980008013)) (q (w 0x10b400687808013 0xee400b800f000a 0x1c0a002c7430006 0x143c180590086) (w 0x1e443c5878d0a26 0x1c01b899d0efa 0x42d380030012 0xe00080370e46))))) (q (q (w 0x162d385a30159 0x1a442ba83b114d1 0x3ec3c084610612 0x1e343c185130efe) (w 0x14400280210f22 0xdc2d185a70b52 0xdc3c480030002 0x724000814f0002)) (w 0x1006e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h59 h60 h69 h76 h95 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u51 := (R u63 (R u60 (R u59 Z3023 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2126 34),Z3525⟩,⟨(R u1 Z411 1),(R (R Z1390 u95 95) u123 123),Z2365,Z3806⟩,⟨(R (R Z748 u31 31) u47 47),(R u128 Z1647 128),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1917 34),(R u60 Z3085 60),(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4145,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1202,Z2205,Z3596⟩,⟨Z517,Z1455,(R (R Z2458 u47 47) u64 64),Z3861⟩,⟨Z783,(R u98 Z1739 98),Z2782,Z3963⟩,⟨(R u82 Z1011 82),(R (R Z1984 u47 47) u55 55),(R u128 (R u127 Z3293 127) 128),Z4058⟩⟩,⟨⟨(R u69 Z282 69),Z1235,(R (R Z2275 u76 76) u124 124),Z3654⟩,⟨Z631,Z1504,(R (R Z2538 u81 81) u97 97),Z3903⟩,⟨Z806,(R u34 Z1812 34),(R u128 Z2896 128),Z3981⟩,⟨Z1064,Z2026,Z3339,Z4078⟩⟩,⟨⟨Z335,Z1311,Z2332,Z3756⟩,⟨Z695,Z1538,(R (R Z2645 u119 119) u123 123),(R Z3924 u76 76)⟩,⟨(R u18 Z891 18),(R Z1874 u5 5),(R (R Z2964 u123 123) u125 125),Z4022⟩,⟨(R u82 Z1113 82),Z2058,Z3463,(R Z4108 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4130 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R u98 Z2145 98),Z3539⟩,⟨(R u1 Z423 1),Z1394,Z2370,Z3816⟩,⟨Z752,(R u128 Z1652 128),(R (R Z2748 u119 119) u125 125),Z3947⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),(R (R Z4044 u27 27) u51 51)⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4151,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1213,(R (R Z2221 u111 111) u123 123),Z3616⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R (R Z1473 u31 31) u61 61),(R u128 Z2473 128),Z3874⟩,⟨Z787,(R (R Z1770 u43 43) u51 51),Z2789,Z3967⟩,⟨Z1025,(R Z2006 u111 111),(R u128 (R u127 Z3300 127) 128),(R Z4062 u57 57)⟩⟩,⟨⟨Z307,Z1265,(R (R Z2300 u47 47) u61 61),Z3682⟩,⟨(R u69 Z646 69),Z1513,(R u34 (R u18 Z2557 18) 34),Z3908⟩,⟨Z813,(R u98 Z1828 98),Z2901,(R Z3995 u43 43)⟩,⟨Z1076,Z2039,Z3417,Z4085⟩⟩,⟨⟨(R u69 Z342 69),(R u82 Z1323 82),Z2341,Z3761⟩,⟨Z713,Z1548,(R u60 Z2665 60),(R (R Z3929 u43 43) u76 76)⟩,⟨(R u82 Z907 82),(R u69 Z1882 69),(R Z2990 u57 57),Z4026⟩,⟨(R u82 Z1121 82),Z2063,Z3488,Z4113⟩⟩⟩,⟨⟨⟨⟨Z141,Z4136,Z141,Z141⟩,Z1189,(R u98 Z2154 98),Z3553⟩,⟨Z460,Z1411,Z2376,Z3829⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2753,Z3952⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),(R u128 Z3214 128),(R Z4049 u27 27)⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z4155 u51 51) u57 57),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1217,Z2236,Z3620⟩,⟨Z590,(R (R Z1495 u95 95) u125 125),(R u128 Z2480 128),Z3879⟩,⟨Z791,Z1789,Z2859,Z3972⟩,⟨(R Z1044 u5 5),Z2011,Z3319,(R Z4068 u43 43)⟩⟩,⟨⟨Z317,(R (R Z1286 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨(R u69 Z653 69),Z1528,(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨(R Z826 u76 76),(R u98 Z1838 98),(R u128 Z2905 128),(R Z4005 u51 51)⟩,⟨(R u18 Z1088 18),Z2043,Z3434,Z4095⟩⟩,⟨⟨Z399,(R u82 Z1331 82),Z2356,Z3765⟩,⟨Z720,Z1617,Z2683,(R Z3933 u76 76)⟩,⟨(R u82 Z914 82),Z1892,(R Z3015 u124 124),Z4030⟩,⟨(R (R Z1151 u31 31) u55 55),Z2093,Z3495,(R Z4117 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z4141 u51 51),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1197,(R u98 Z2161 98),Z3589⟩,⟨Z504,Z1421,Z2380,Z3842⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),Z2767,Z3957⟩,⟨(R u82 Z1007 82),Z1958,(R u128 Z3219 128),(R Z4054 u43 43)⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4161,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1227,(R u60 Z2242 60),Z3641⟩,⟨Z622,Z1500,(R Z2511 u51 51),Z3897⟩,⟨Z795,Z1799,(R (R Z2880 u55 55) u64 64),Z3976⟩,⟨(R u69 Z1057 69),Z2019,Z3327,(R Z4073 u51 51)⟩⟩,⟨⟨(R u69 Z328 69),(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨(R u69 Z664 69),Z1533,Z2630,(R Z3919 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z2958,(R Z4017 u27 27)⟩,⟨(R u82 Z1103 82),Z2047,Z3452,Z4104⟩⟩,⟨⟨Z403,Z1370,Z2361,Z3774⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),Z2700,(R (R Z3937 u57 57) u76 76)⟩,⟨Z948,(R Z1899 u97 97),(R u60 (R u59 Z3075 59) 60),(R Z4035 u27 27)⟩,⟨Z1156,(R (R Z2115 u73 73) u97 97),Z3505,(R (R Z4121 u43 43) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4127 u51 51),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),Z3528⟩,⟨(R u1 Z417 1),(R Z1391 u123 123),Z2367,Z3808⟩,⟨(R (R Z749 u31 31) u47 47),(R u128 Z1648 128),(R (R Z2726 u55 55) u61 61),(R Z3944 u27 27)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1918 34),(R u60 Z3091 60),(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4146,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1210,Z2211,Z3613⟩,⟨(R (R Z536 u27 27) u43 43),(R (R Z1469 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨Z784,(R u98 Z1740 98),Z2783,(R Z3964 u27 27)⟩,⟨(R u82 Z1012 82),Z1985,(R u128 (R u127 Z3294 127) 128),(R Z4059 u51 51)⟩⟩,⟨⟨Z287,Z1241,Z2276,Z3668⟩,⟨Z634,Z1507,(R (R Z2539 u81 81) u97 97),Z3904⟩,⟨Z807,Z1824,Z2897,(R Z3983 u27 27)⟩,⟨(R u69 Z1065 69),Z2028,Z3341,Z4079⟩⟩,⟨⟨Z336,(R u82 Z1316 82),Z2333,Z3758⟩,⟨Z701,Z1540,(R (R Z2646 u119 119) u123 123),(R Z3925 u76 76)⟩,⟨(R u18 Z894 18),(R Z1877 u5 5),Z2965,(R Z4023 u43 43)⟩,⟨(R u82 Z1114 82),Z2060,Z3464,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4132,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1184,(R u98 Z2148 98),Z3540⟩,⟨(R u1 Z424 1),Z1406,Z2371,Z3823⟩,⟨Z755,(R Z1653 u95 95),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4152,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1214,(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨Z586,Z1479,(R u128 Z2475 128),Z3875⟩,⟨Z788,Z1777,Z2800,Z3969⟩,⟨Z1027,(R (R Z2008 u111 111) u119 119),(R u128 (R Z3316 u124 124) 128),Z4064⟩⟩,⟨⟨Z308,Z1268,(R (R Z2302 u47 47) u61 61),Z3684⟩,⟨Z647,Z1515,(R u34 (R u18 Z2560 18) 34),Z3909⟩,⟨Z817,(R u98 Z1829 98),(R u128 Z2902 128),Z3997⟩,⟨(R u18 Z1077 18),Z2040,Z3424,Z4088⟩⟩,⟨⟨Z346,(R u82 Z1325 82),Z2343,Z3762⟩,⟨Z717,Z1551,(R Z2670 u51 51),(R Z3930 u76 76)⟩,⟨(R u82 Z909 82),Z1886,Z2997,Z4027⟩,⟨Z1126,Z2064,Z3489,(R Z4114 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z146,Z4137,Z146,Z146⟩,Z1190,(R u98 Z2157 98),Z3560⟩,⟨Z471,(R u60 Z1412 60),Z2377,Z3830⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2755,Z3954⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R u128 Z3216 128),Z4050⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4157 u51 51),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1218,(R u60 Z2239 60),Z3632⟩,⟨Z591,(R (R Z1496 u95 95) u125 125),(R u128 Z2481 128),Z3881⟩,⟨Z792,(R (R Z1794 u67 67) u97 97),Z2871,Z3973⟩,⟨(R Z1046 u5 5),Z2013,Z3321,Z4069⟩⟩,⟨⟨Z318,Z1288,(R Z2324 u111 111),Z3703⟩,⟨Z654,Z1529,(R u98 (R u82 Z2586 82) 98),(R Z3915 u57 57)⟩,⟨(R Z828 u76 76),(R u98 Z1839 98),Z2946,Z4007⟩,⟨(R u18 Z1089 18),Z2044,Z3437,(R Z4097 u57 57)⟩⟩,⟨⟨Z400,(R u82 Z1332 82),Z2357,Z3767⟩,⟨Z721,Z1623,(R Z2694 u124 124),(R (R Z3934 u51 51) u76 76)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1893 69),(R Z3017 u124 124),(R Z4031 u57 57)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2096,Z3496,(R (R Z4118 u43 43) u51 51)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z4142 u51 51),Z186,Z186⟩,Z1198,(R u98 Z2163 98),Z3591⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1425,Z2381,Z3854⟩,⟨Z780,(R u98 Z1735 98),Z2768,(R Z3958 u57 57)⟩,⟨(R u82 Z1008 82),(R (R Z1979 u47 47) u55 55),Z3222,Z4055⟩⟩,⟨⟨⟨(R u69 Z276 69),(R Z4162 u57 57),(R u69 Z276 69),(R u69 Z276 69)⟩,Z1230,(R u60 Z2243 60),Z3642⟩,⟨Z625,Z1501,(R (R Z2512 u51 51) u57 57),Z3900⟩,⟨Z796,(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),Z3977⟩,⟨Z1058,Z2020,Z3328,Z4074⟩⟩,⟨⟨(R u69 Z329 69),(R u18 Z1302 18),Z2329,Z3738⟩,⟨(R Z667 u73 73),Z1534,Z2636,(R Z3920 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z2959 u123 123) u125 125),Z4018⟩,⟨(R u82 Z1107 82),Z2052,Z3456,Z4105⟩⟩,⟨⟨Z404,Z1375,Z2362,Z3799⟩,⟨Z726,(R (R Z1631 u31 31) u64 64),Z2719,(R Z3939 u76 76)⟩,⟨Z950,(R u34 Z1910 34),(R u60 (R u59 Z3079 59) 60),(R Z4036 u27 27)⟩,⟨Z1158,Z2117,Z3506,(R Z4123 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4128,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2135 34),Z3536⟩,⟨(R u1 Z420 1),(R (R Z1392 u95 95) u123 123),Z2368,Z3809⟩,⟨(R (R Z750 u31 31) u47 47),(R u128 Z1650 128),Z2736,Z3945⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1922 34),(R (R u60 Z3097 60) u64 64),(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4147 u57 57),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1211,(R (R Z2217 u111 111) u123 123),Z3614⟩,⟨Z557,(R (R Z1470 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3868⟩,⟨Z785,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2787,Z3965⟩,⟨Z1021,Z1997,(R u128 (R u127 Z3298 127) 128),Z4060⟩⟩,⟨⟨Z288,(R (R Z1259 u27 27) u57 57),(R (R Z2297 u47 47) u61 61),Z3670⟩,⟨Z637,Z1509,Z2541,Z3906⟩,⟨Z811,(R u98 Z1826 98),(R u128 Z2899 128),Z3985⟩,⟨(R u69 Z1069 69),Z2029,Z3351,(R Z4081 u43 43)⟩⟩,⟨⟨(R u69 Z340 69),(R u82 Z1319 82),Z2335,Z3759⟩,⟨Z707,Z1545,Z2647,(R Z3926 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R u60 Z2977 60),Z4024⟩,⟨(R u82 Z1115 82),Z2061,Z3465,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1186,(R u98 Z2151 98),Z3542⟩,⟨(R u1 Z426 1),(R u60 Z1407 60),Z2374,Z3826⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),(R Z3950 u43 43)⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64),(R Z4046 u27 27)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4153 u51 51),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1215,Z2223,Z3618⟩,⟨Z587,Z1481,(R u128 Z2477 128),Z3877⟩,⟨Z789,Z1778,Z2801,(R Z3970 u43 43)⟩,⟨Z1032,(R (R Z2009 u111 111) u119 119),Z3317,Z4065⟩⟩,⟨⟨Z309,Z1274,Z2307,Z3686⟩,⟨Z648,Z1516,(R u34 (R u18 Z2561 18) 34),(R Z3912 u51 51)⟩,⟨Z818,(R u98 Z1836 98),(R u128 Z2903 128),Z3999⟩,⟨(R u18 Z1081 18),Z2041,Z3427,(R Z4091 u51 51)⟩⟩,⟨⟨Z353,(R u82 Z1328 82),Z2345,Z3763⟩,⟨Z718,Z1552,Z2679,(R Z3931 u76 76)⟩,⟨(R u82 Z910 82),(R u69 Z1887 69),Z2998,(R Z4028 u51 51)⟩,⟨Z1129,(R (R Z2088 u43 43) u57 57),Z3491,(R Z4115 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4138 u57 57),Z158,Z158⟩,Z1191,(R u98 Z2158 98),Z3564⟩,⟨Z472,(R u60 Z1413 60),Z2378,Z3831⟩,⟨Z777,(R u34 Z1719 34),Z2757,(R Z3955 u51 51)⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R u128 Z3217 128),Z4051⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4158,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1222,(R u60 Z2240 60),Z3633⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),(R Z2483 u111 111),(R Z3895 u76 76)⟩,⟨Z793,(R (R Z1795 u67 67) u97 97),Z2872,Z3974⟩,⟨Z1051,Z2016,Z3323,Z4070⟩⟩,⟨⟨Z319,(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨(R u69 Z658 69),Z1530,(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨(R Z829 u76 76),(R u98 Z1840 98),Z2947,Z4009⟩,⟨(R u18 Z1094 18),Z2045,Z3439,Z4101⟩⟩,⟨⟨Z401,(R u82 Z1334 82),Z2358,Z3769⟩,⟨Z722,(R (R Z1628 u31 31) u64 64),Z2696,(R Z3935 u76 76)⟩,⟨Z917,(R u69 Z1894 69),(R u60 (R u59 Z3073 59) 60),Z4033⟩,⟨(R (R Z1154 u31 31) u55 55),Z2102,Z3498,(R Z4119 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z4143,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,Z1200,Z2198,Z3594⟩,⟨Z512,(R (R Z1446 u76 76) u124 124),Z2435,Z3858⟩,⟨Z781,(R u98 Z1736 98),Z2776,Z3960⟩,⟨(R u82 Z1009 82),(R (R Z1982 u47 47) u55 55),(R Z3228 u125 125),Z4056⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4164,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1231,Z2250,Z3644⟩,⟨Z628,Z1502,Z2525,(R Z3901 u27 27)⟩,⟨Z797,(R u34 Z1803 34),(R (R Z2883 u55 55) u64 64),(R Z3978 u57 57)⟩,⟨(R u69 Z1059 69),Z2021,Z3335,Z4075⟩⟩,⟨⟨(R u69 Z330 69),(R u18 Z1303 18),Z2330,Z3739⟩,⟨Z671,Z1535,(R (R Z2641 u119 119) u123 123),(R Z3922 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,(R (R Z2960 u123 123) u125 125),Z4019⟩,⟨(R u82 Z1108 82),Z2055,Z3460,Z4106⟩⟩,⟨⟨Z405,Z1381,Z2363,Z3801⟩,⟨Z735,(R Z1632 u64 64),(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨Z952,(R u34 Z1912 34),(R u60 (R u59 Z3080 59) 60),(R Z4038 u27 27)⟩,⟨Z1161,(R u34 Z2119 34),Z3521,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4129,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3538⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),Z2369,Z3813⟩,⟨Z751,(R u128 Z1651 128),(R (R Z2747 u119 119) u125 125),Z3946⟩,⟨Z970,(R u98 Z1932 98),Z3177,(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4148 u57 57),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1212,(R (R Z2219 u111 111) u123 123),Z3615⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R (R Z1471 u31 31) u61 61),(R Z2461 u64 64),Z3873⟩,⟨Z786,Z1746,Z2788,Z3966⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3299 127) 128),Z4061⟩⟩,⟨⟨Z300,Z1262,(R (R Z2299 u47 47) u61 61),Z3680⟩,⟨(R Z639 u5 5),Z1510,(R u34 (R u18 Z2551 18) 34),(R Z3907 u43 43)⟩,⟨Z812,(R u98 Z1827 98),(R u128 Z2900 128),Z3993⟩,⟨(R Z1071 u81 81),Z2031,Z3378,Z4083⟩⟩,⟨⟨(R u69 Z341 69),(R u82 Z1322 82),Z2339,Z3760⟩,⟨Z711,Z1546,(R u60 Z2664 60),(R Z3928 u76 76)⟩,⟨(R u82 Z906 82),Z1881,(R u60 Z2978 60),Z4025⟩,⟨(R u82 Z1120 82),Z2062,Z3467,(R Z4111 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4135 u51 51),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,(R u98 Z2152 98),Z3543⟩,⟨Z459,(R u60 Z1410 60),Z2375,Z3827⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3951⟩,⟨(R u18 Z982 18),(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64),(R (R Z4047 u27 27) u57 57)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4154 u51 51),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1216,(R u60 Z2235 60),Z3619⟩,⟨Z588,(R Z1494 u95 95),(R u128 Z2478 128),Z3878⟩,⟨Z790,Z1780,Z2805,Z3971⟩,⟨Z1038,(R (R Z2010 u111 111) u119 119),Z3318,Z4067⟩⟩,⟨⟨Z310,(R (R Z1282 u73 73) u81 81),Z2311,Z3688⟩,⟨(R u69 Z652 69),Z1527,(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨Z819,(R u98 Z1837 98),Z2904,Z4002⟩,⟨(R u18 Z1087 18),Z2042,Z3432,Z4093⟩⟩,⟨⟨Z389,(R u82 Z1329 82),Z2349,Z3764⟩,⟨Z719,Z1606,Z2680,(R Z3932 u76 76)⟩,⟨(R u82 Z912 82),(R u69 Z1888 69),Z3001,Z4029⟩,⟨Z1132,Z2091,Z3493,(R Z4116 u43 43)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4140,Z159,Z159⟩,Z1192,(R u98 Z2160 98),Z3568⟩,⟨(R Z484 u2 2),(R u60 Z1414 60),Z2379,Z3832⟩,⟨Z778,(R u34 Z1720 34),Z2762,Z3956⟩,⟨(R u82 Z1000 82),Z1955,(R u128 Z3218 128),Z4053⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z4159 u57 57),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1225,Z2241,Z3639⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2488,Z3896⟩,⟨Z794,(R (R Z1796 u67 67) u97 97),Z2878,(R Z3975 u51 51)⟩,⟨(R u69 Z1052 69),Z2017,Z3325,Z4072⟩⟩,⟨⟨Z320,(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨(R u69 Z659 69),Z1532,Z2623,(R Z3918 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),Z2948,(R Z4011 u57 57)⟩,⟨Z1100,Z2046,Z3445,(R Z4103 u43 43)⟩⟩,⟨⟨Z402,Z1369,Z2359,Z3773⟩,⟨Z723,(R (R Z1629 u31 31) u64 64),(R Z2699 u124 124),(R Z3936 u76 76)⟩,⟨(R (R Z941 u27 27) u51 51),(R u69 Z1898 69),(R u60 (R u59 Z3074 59) 60),(R Z4034 u27 27)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3500,(R Z4120 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4144,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1201,Z2200,Z3595⟩,⟨Z513,Z1447,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z782,(R u98 Z1737 98),Z2781,Z3961⟩,⟨(R u82 Z1010 82),(R (R Z1983 u47 47) u55 55),(R u128 (R u127 Z3292 127) 128),Z4057⟩⟩,⟨⟨⟨(R u69 Z281 69),(R Z4166 u57 57),(R u69 Z281 69),(R u69 Z281 69)⟩,Z1234,Z2254,Z3651⟩,⟨Z630,Z1503,(R (R Z2537 u81 81) u97 97),Z3902⟩,⟨Z805,(R u34 Z1810 34),(R (R Z2884 u55 55) u64 64),Z3980⟩,⟨(R u69 Z1063 69),Z2025,Z3337,(R Z4076 u57 57)⟩⟩,⟨⟨Z334,(R u18 Z1305 18),Z2331,Z3741⟩,⟨Z694,Z1536,(R (R Z2642 u119 119) u123 123),(R (R Z3923 u27 27) u76 76)⟩,⟨(R u18 Z887 18),Z1866,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨(R u82 Z1109 82),Z2057,Z3462,Z4107⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1389 u95 95) u123 123),Z2364,Z3803⟩,⟨(R (R Z747 u31 31) u47 47),(R u128 Z1645 128),(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨Z961,(R u34 Z1916 34),(R u60 (R u59 Z3081 59) 60),(R (R Z4039 u27 27) u43 43)⟩,⟨(R Z1176 u95 95),(R u34 Z2125 34),Z3524,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
