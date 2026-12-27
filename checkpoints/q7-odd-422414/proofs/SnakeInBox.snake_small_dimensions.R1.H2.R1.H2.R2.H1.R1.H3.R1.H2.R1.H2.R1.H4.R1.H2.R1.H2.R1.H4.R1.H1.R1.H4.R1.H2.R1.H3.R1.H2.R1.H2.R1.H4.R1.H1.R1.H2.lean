import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15704342574) (lf 155655) (lf 155655)) (lf 7315365933) (lf 5973385237) (lf 3260675)) (node (node (lf 43431850270727) (lf 16241279077) (lf 43431850270727) (lf 43431850270727)) (lf 1466519) (lf 9298167940976811344076) (lf 3522875)) (node (lf 84628054252200188107194376) (lf 15503794375) (lf 1117020816129196200) (lf 3285391)) (node (lf 1466531) (lf 1695823) (lf 134156727894194) (lf 10469359644))) (node (node (node (lf 2617368583) (lf 16912449594) (lf 2617368583) (lf 2617368583)) (lf 1360112928808026126) (lf 66526963769417) (lf 3457297)) (node (node (lf 82209907429036952849072136) (lf 138554706460786) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1414163272303001626) (lf 123709823778976) (lf 3342661)) (node (lf 85772310036618) (lf 7047159881) (lf 68727060930667) (lf 3449251)) (node (lf 56628003266567) (lf 62128917192783) (lf 139104933028053) (lf 376862))) (node (node (node (lf 92368641532038) (lf 15704342595) (lf 92368641532038) (lf 92368641532038)) (lf 131953275011216) (lf 120960977617050) (lf 3408159)) (node (lf 1812127763) (lf 68723839311901) (lf 7047274595) (lf 3277139)) (node (lf 1288047087694594062) (lf 99740291233316286277107722) (lf 130307900154029) (lf 9664200720)) (node (lf 7046766601) (lf 123709085573265) (lf 8121032793) (lf 475171))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 3825639445) (lf 123709890978005) (lf 3195179)) (node (lf 10182981059645284720658) (lf 630851) (lf 62129454243913) (lf 3539297)) (node (lf 35736342732817) (lf 5436448843) (lf 132506990739632) (lf 475160)) (node (lf 58827026554891) (lf 14698586323) (lf 1711436585662906428) (lf 16107044899)))) (node (node (node (node (lf 9518817198302440800262) (lf 16912449582) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 16443416787) (lf 3482023)) (node (node (lf 25840603750411) (lf 131956831289446) (lf 25840603750411) (lf 25840603750411)) (lf 1515577) (lf 9298154428528259072156) (lf 3375425)) (node (lf 32437673631771) (lf 13893165191) (lf 1630362445917470794) (lf 3482023)) (node (lf 434217) (lf 1504245711217672206) (lf 2007157) (lf 113260167282716))) (node (node (node (lf 9597689991) (lf 15033172032) (lf 9597689991) (lf 9597689991)) (lf 35737416622121) (lf 1794139) (lf 3211543)) (node (lf 97317584773257) (lf 35738222026805) (lf 123709823778976) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 68726792478765) (lf 3391869)) (node (lf 15503515783) (lf 53331750395921) (lf 1135043461982863540) (lf 13825064990))) (node (node (node (lf 1812045835) (lf 16912449603) (lf 1812045835) (lf 1812045835)) (lf 63225878437907) (lf 53332555817045) (lf 3522847)) (node (lf 5570256915) (lf 103915929829532) (lf 6913024039) (lf 3391835)) (node (lf 18144022470681) (lf 129207314784459) (lf 139104127393965) (lf 123154966773776)) (node (lf 12416589993) (lf 132505178579089) (lf 66527500640313) (lf 1335363))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622771) (lf 139103053766869) (lf 3457327)) (node (lf 17044108140563) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 3178857)) (node (lf 53330676293657) (lf 5436448781) (lf 1990771) (lf 14630469656)) (node (lf 90068884532266470469812234) (lf 133604958691475) (lf 139104664527037) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 14630469690) (lf 1204363) (lf 1204363)) (lf 12684992653) (lf 16443416725) (lf 3178761)) (node (node (lf 43433863667727) (lf 131957099724906) (lf 43433863667727) (lf 43433863667727)) (lf 66524816023593) (lf 53332555735073) (lf 3506497)) (node (lf 32437673615379) (lf 1646665) (lf 130307900334283) (lf 3342709)) (node (lf 1417379) (lf 936862535504150670) (lf 68727597867061) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 16107044928) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 1558296054712647706) (lf 3522841)) (node (lf 7674638247921714299016) (lf 33539064504349) (lf 128658297348258) (lf 3342667)) (node (lf 103914386186389) (lf 1044949476249747592) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 3825541159) (lf 101553901283135817486237712) (lf 991347) (lf 15435874334))) (node (node (node (lf 2885902347) (lf 126457662455886) (lf 2885902347) (lf 2885902347)) (lf 16308920467) (lf 51133398229021) (lf 3260709)) (node (lf 12013723795) (lf 1441187618913452064) (lf 127008828350631) (lf 3244381)) (node (lf 18144022437905) (lf 120410416439435) (lf 1974385) (lf 133050571571216)) (node (lf 15637881001) (lf 132506252353681) (lf 136905574121656) (lf 14631067738))) (node (node (node (lf 112709673787531) (lf 128657893703776) (lf 112709673787531) (lf 112709673787531)) (lf 16443220149) (lf 139103053766813) (lf 3277107)) (node (lf 1237127) (lf 14228750536) (lf 132506789404841) (lf 3359083)) (node (lf 15033704604) (lf 14832738507) (lf 64329148424243) (lf 15704342552)) (node (lf 3288703019) (lf 133605361344659) (lf 139104597409980) (lf 475182)))) (node (node (node (node (lf 1543577607) (lf 15704342586) (lf 1543577607) (lf 1543577607)) (lf 26941189349391) (lf 1720470) (lf 3178765)) (node (node (lf 113259362508938) (lf 133057014022256) (lf 113259362508938) (lf 113259362508938)) (lf 16711622825) (lf 1585320401054597152) (lf 3195205)) (node (lf 50031738740763) (lf 4899528713) (lf 129758144315562) (lf 3277175)) (node (lf 1482925) (lf 1712209) (lf 136905641320629) (lf 136349911810076))) (node (node (node (lf 22541666230281) (lf 13825065027) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833297) (lf 121510733439131) (lf 3391773)) (node (lf 1204243) (lf 35738221977629) (lf 860261) (lf 3490127)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 132507057873101) (lf 9663922192)) (node (lf 3288670217) (lf 123709085573321) (lf 2039929) (lf 16643981342))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (lf 4094074931) (lf 68725987057741) (lf 3211559)) (node (lf 14161436819) (lf 614467) (lf 127558852591782) (lf 3440993)) (node (lf 53328528793617) (lf 981897982156300426) (lf 1657386792527724592) (lf 245784)) (node (lf 58827026571307) (lf 1728595) (lf 2072701) (lf 15435874339))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 12416606359) (lf 123709890863261) (lf 3359035)) (node (lf 48932092846089) (lf 56630151012359) (lf 136905372803273) (lf 3539307)) (node (lf 417827) (lf 15906611405) (lf 63228563054643) (lf 16912449560)) (node (lf 4094042157) (lf 7852433491) (lf 3162371) (lf 14630469678))))) (node (node (node (node (node (lf 286727) (lf 16107044910) (lf 286727) (lf 286727)) (lf 7315234829) (lf 6241820693) (lf 3293443)) (node (node (lf 25840603766799) (lf 16643981413) (lf 25840603766799) (lf 25840603766799)) (lf 12013854871) (lf 8265136760400524181660) (lf 3277117)) (node (lf 1269787) (lf 13490512007) (lf 1117024664621220008) (lf 3375473)) (node (lf 1859747) (lf 1504246261309063238) (lf 134156727763122) (lf 10469457948))) (node (node (node (lf 4764852231) (lf 548928) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 53332287234073) (lf 3490065)) (node (node (lf 88520417992841) (lf 138555109113976) (lf 88520417992841) (lf 88520417992841)) (lf 1414163272302936090) (lf 15101296800) (lf 3162439)) (node (lf 119857237680274) (lf 5973286921) (lf 62129722712141) (lf 3187075)) (node (lf 10847144904496058220550) (lf 53331750412305) (lf 139104933028021) (lf 475166))) (node (node (node (lf 109962438189190) (lf 16107044931) (lf 109962438189190) (lf 109962438189190)) (lf 131953274978448) (lf 120960977551514) (lf 3440927)) (node (lf 3422740499) (lf 95509714816837451367415836) (lf 7047274567) (lf 3342675)) (node (lf 1288047087694561294) (lf 120410416455883) (lf 139104396091597) (lf 9664225296)) (node (lf 11879653543) (lf 132505178595473) (lf 8121032761) (lf 1335354))) (node (node (node (lf 11476885643) (lf 128657491050586) (lf 11476885643) (lf 11476885643)) (lf 7852204085) (lf 123709890977997) (lf 3244331)) (node (lf 116560313360530) (lf 630857) (lf 62129454243881) (lf 3195235)) (node (lf 53328528777233) (lf 6241755211) (lf 132506990543024) (lf 524312)) (node (lf 58827831861259) (lf 16309199059) (lf 1711436585126035516) (lf 16107462768)))) (node (node (node (node (lf 1138823) (lf 524346) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 14295916693) (lf 3514795)) (node (node (lf 43432789794827) (lf 133056342933606) (lf 43432789794827) (lf 43432789794827)) (lf 35737953542169) (lf 9298167940976408625308) (lf 3408193)) (node (lf 50029859676187) (lf 127007486173319) (lf 1630362445917470762) (lf 3506545)) (node (lf 434221) (lf 114912858300615) (lf 68727597867123) (lf 119857237147676))) (node (node (node (lf 13355786375) (lf 827456) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 51133398278171) (lf 3277079)) (node (lf 114910844690577) (lf 35738222026797) (lf 1859683) (lf 3195211)) (node (lf 85837127663781805736280076) (lf 15638077641) (lf 68727060930637) (lf 3416479)) (node (lf 1035920284480454790) (lf 62128917192777) (lf 1117027414004367540) (lf 14630469662))) (node (node (node (lf 1812062219) (lf 119860592590926) (lf 1812062219) (lf 1812062219)) (lf 11289920812058490978322) (lf 53332555817037) (lf 3178789)) (node (lf 5570453523) (lf 138551150149804) (lf 6912794663) (lf 3473755)) (node (lf 18144022470673) (lf 120410282221707) (lf 1080994218401956012) (lf 126453501706256)) (node (lf 11879653513) (lf 132506252353737) (lf 13872496542763149099064) (lf 13825064995))) (node (node (node (lf 9887797121271134789642) (lf 138553095848026) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 16443154611) (lf 121510733455517) (lf 3506479)) (node (lf 17044108140551) (lf 1679561) (lf 108807751456828358694338600) (lf 3211625)) (node (lf 53330676293649) (lf 7315628109) (lf 7852679267) (lf 15033171992)) (node (lf 129204227498123) (lf 16309248211) (lf 139104664395965) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 15033172026) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 1098999269653364884) (lf 3211529)) (node (node (lf 113809185431691) (lf 133056611369066) (lf 113809185431691) (lf 113809185431691)) (lf 66524816023577) (lf 1585320401323098192) (lf 3522881)) (node (lf 50029859659795) (lf 5436416071) (lf 130307900334251) (lf 3162487)) (node (lf 1482915) (lf 114363102478478) (lf 112434528969722038816768052) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 16241279040) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 1558296054712582170) (lf 3244315)) (node (lf 7674638256168252850316) (lf 68723570860085) (lf 133056343859362) (lf 3359055)) (node (lf 121506840682637) (lf 1663051) (lf 110016824868412175078228012) (lf 3383707)) (node (lf 2751782921) (lf 123709085573325) (lf 991335) (lf 15704342558))) (node (node (node (lf 5033385995) (lf 128656685744206) (lf 5033385995) (lf 5033385995)) (lf 1089970077883973778) (lf 68725718605853) (lf 3309861)) (node (lf 14161207443) (lf 1441187618913386528) (lf 127558852821190) (lf 3318163)) (node (lf 35736342749209) (lf 129206509461643) (lf 62129722499121) (lf 136349106503696)) (node (lf 15637749897) (lf 8265082710607389065360) (lf 16712106168) (lf 15033172003))) (node (node (node (lf 95118293049483) (lf 131956428636256) (lf 95118293049483) (lf 95118293049483)) (lf 16443154581) (lf 139103322218709) (lf 3309875)) (node (lf 48929945346057) (lf 1630279) (lf 136904835915977) (lf 3391851)) (node (lf 15033704592) (lf 15906480331) (lf 7718330451) (lf 16107044888)) (node (lf 4094009387) (lf 1089990970819895442) (lf 139104597278908) (lf 524334)))) (node (node (node (node (lf 2617319431) (lf 16107044922) (lf 2617319431) (lf 2617319431)) (lf 1360113478899417126) (lf 1622166) (lf 3244301)) (node (node (lf 113259362508934) (lf 136355548954736) (lf 113259362508934) (lf 113259362508934)) (lf 136351858458792) (lf 12986944727638820388896) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 5973352521) (lf 1062978719843958954) (lf 3309943)) (node (lf 98967590600866) (lf 53331750412365) (lf 139104664576213) (lf 138548935098396))) (node (node (node (lf 40133852274697) (lf 14630469699) (lf 40133852274697) (lf 40133852274697)) (lf 132503030800529) (lf 120410684874907) (lf 3490077)) (node (lf 1543675923) (lf 68723839311925) (lf 893029) (lf 3539279)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 132507057873069) (lf 10939924496)) (node (lf 7046832169) (lf 132505178595529) (lf 8121131113) (lf 16912449566))) (node (node (node (lf 11476770955) (lf 138552290541646) (lf 11476770955) (lf 11476770955)) (lf 3557187605) (lf 53332555702301) (lf 3309863)) (node (lf 7748434236364146507923) (lf 680003) (lf 127008761233574) (lf 3473761)) (node (lf 53330676293663) (lf 1053955576194228362) (lf 1657386792259289136) (lf 286744)) (node (lf 58827831877675) (lf 50033483997203) (lf 68726792364093) (lf 15436374118))) (node (node (node (lf 112711552868493) (lf 15435874405) (lf 112711552868493) (lf 112711552868493)) (lf 1515687) (lf 139103322218653) (lf 3391803)) (node (lf 84628054144109948558278664) (lf 12027736542807803314182) (lf 136905372803241) (lf 3244397)) (node (lf 811043) (lf 14832738445) (lf 134706483716307) (lf 10469228572)) (node (lf 3288702989) (lf 5704933397) (lf 3187075) (lf 15033172014))))) (node (node (node (node (node (lf 548871) (lf 16241279022) (lf 548871) (lf 548871)) (lf 11879686315) (lf 7852433429) (lf 3326211)) (node (node (lf 43432789811215) (lf 16912449637) (lf 43432789811215) (lf 43432789811215)) (lf 1368215) (lf 9298167940976811344028) (lf 3326269)) (node (lf 17044376608787) (lf 127007083520135) (lf 1925227) (lf 3408241)) (node (lf 434211) (lf 1504246261309063182) (lf 1099011914909499570) (lf 10469507100))) (node (node (node (lf 2617434119) (lf 13825065024) (lf 2617434119) (lf 2617434119)) (lf 35737416622125) (lf 66526963769369) (lf 3522833)) (node (lf 97317584773263) (lf 1414162721943142426) (lf 123709823778976) (lf 3211591)) (node (lf 119857237680266) (lf 14027399367) (lf 62129722712109) (lf 3219847)) (node (lf 11342766215) (lf 62127843434513) (lf 136905641074869) (lf 524318))) (node (node (node (lf 1138699) (lf 16241279043) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 120410617757850) (lf 3473695)) (node (lf 5570224147) (lf 139100905971869) (lf 7047274535) (lf 3211609)) (node (lf 1288046537603203086) (lf 129206509478091) (lf 139104396091565) (lf 113259361976336)) (node (lf 12416524455) (lf 132506252353741) (lf 8120901689) (lf 524323))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (lf 4094074901) (lf 139103322218715) (lf 3359023)) (node (lf 116560313417877) (lf 696393) (lf 66528037642313) (lf 3309923)) (node (lf 53330676293661) (lf 6241787981) (lf 132506722107568) (lf 548888)) (node (lf 90067113590792198824411146) (lf 14295916691) (lf 14020088509751603462204) (lf 16241279011)))) (node (node (node (node (lf 1204359) (lf 548922) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 16443482325) (lf 3547567)) (node (node (lf 25840603750407) (lf 136354877866086) (lf 25840603750407) (lf 25840603750407)) (lf 66524816023605) (lf 1843297) (lf 3440961)) (node (lf 50029725442067) (lf 15503777927) (lf 1630362445917274154) (lf 3539313)) (node (lf 10773348927599370633250) (lf 114912858267791) (lf 68727329415221) (lf 123155772080156))) (node (node (node (lf 10134610055) (lf 15435874368) (lf 10134610055) (lf 10134610055)) (lf 35737416622097) (lf 51133398212635) (lf 3375385)) (node (lf 6493974569610265067656) (lf 35738222026781) (lf 106994141352965631956762658) (lf 3244363)) (node (lf 103914654638235) (lf 14027399305) (lf 68727060930605) (lf 3473789)) (node (lf 1384489) (lf 53331750363153) (lf 1135041812513849524) (lf 15033171998))) (node (node (node (lf 2885804043) (lf 123159127523406) (lf 2885804043) (lf 2885804043)) (lf 12148170899) (lf 68725987057755) (lf 3195173)) (node (lf 14161191059) (lf 35738222010417) (lf 128108608643271) (lf 3490139)) (node (lf 35736342749213) (lf 129206375243915) (lf 1135037413930401964) (lf 128652524994576)) (node (lf 15637815465) (lf 123709085524113) (lf 136905641238713) (lf 13825761358))) (node (node (node (lf 86321394720907) (lf 15033213024) (lf 86321394720907) (lf 86321394720907)) (lf 12685090997) (lf 139103053766861) (lf 3522863)) (node (lf 1252013892092182534) (lf 1745097) (lf 136905372803303) (lf 3309929)) (node (lf 123705863938193) (lf 7315496973) (lf 7852679251) (lf 827416)) (node (lf 94569476931722) (lf 14698569875) (lf 139104127525053) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 827450) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 14161600663) (lf 3227913)) (node (node (lf 113809185431687) (lf 136355146301546) (lf 113809185431687) (lf 113809185431687)) (lf 11511308765289616048152) (lf 1585320401323098144) (lf 3547567)) (node (lf 32437673615371) (lf 5973286983) (lf 129758144512202) (lf 3211639)) (node (lf 1417385) (lf 114363102445710) (lf 139104933028083) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 16643981376) (lf 13356032135) (lf 13356032135)) (lf 62126769446953) (lf 1558295504352788506) (lf 3277083)) (node (lf 7674638256168252850312) (lf 68723570860077) (lf 133056612294818) (lf 3408207)) (node (lf 6936696433977169445004) (lf 50033081294923) (lf 110016824881924623227781164) (lf 9663873040)) (node (lf 7046766631) (lf 132505178595533) (lf 942183) (lf 16107044894))) (node (node (node (lf 5033517067) (lf 131955220676686) (lf 5033517067) (lf 5033517067)) (lf 1482805) (lf 68725987057749) (lf 3326245)) (node (lf 12013756563) (lf 1441187618644951072) (lf 127558852821158) (lf 3375457)) (node (lf 53328528793625) (lf 129207314768011) (lf 1657386792527921232) (lf 138548129792016)) (node (lf 1400875) (lf 8855378520966094717072) (lf 136905574121656) (lf 15033720928))) (node (node (node (lf 112710479093899) (lf 133055940280416) (lf 112710479093899) (lf 112710479093899)) (lf 1515699) (lf 123709890928797) (lf 3326259)) (node (lf 48932092846103) (lf 56630151028807) (lf 136904835915945) (lf 3457387)) (node (lf 319523) (lf 14832771277) (lf 7718330419) (lf 16241279000)) (node (lf 3020251149) (lf 1744981) (lf 139104060407996) (lf 548910)))) (node (node (node (node (lf 4764803079) (lf 16241279034) (lf 4764803079) (lf 4764803079)) (lf 1360113478899417102) (lf 14094483606) (lf 3326221)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 33539064422427) (lf 123709890896033) (lf 3260741)) (node (lf 120407060603027) (lf 7047094345) (lf 129207784521898) (lf 3342711)) (node (lf 1368103) (lf 62127843434573) (lf 139104664576181) (lf 286750))) (node (node (node (lf 9740205152083120300038) (lf 15033172035) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 97318323159184) (lf 120960977617098) (lf 3522845)) (node (lf 1812111379) (lf 35738221912093) (lf 958565) (lf 3211601)) (node (lf 8117414157133615890572) (lf 99739700883462732043010058) (lf 139104127639757) (lf 9664053264)) (node (lf 3825541129) (lf 114912858284177) (lf 8121131097) (lf 376867))) (node (node (node (lf 10403045515) (lf 123159932829786) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 68725987057693) (lf 3326247)) (node (lf 15944596496403) (lf 811075) (lf 1908841) (lf 3490145)) (node (lf 18143888220177) (lf 1053962173263995018) (lf 132507057856721) (lf 1335320)) (node (lf 32438747488267) (lf 63228026183699) (lf 1711436585663037532) (lf 15704342563))) (node (node (node (lf 112711552966797) (lf 15704342629) (lf 112711552966797) (lf 112711552966797)) (lf 1515671) (lf 139103053717661) (lf 3473723)) (node (lf 84628054252200188107210772) (lf 13893181639) (lf 136904835670185) (lf 3309933)) (node (lf 1368227) (lf 15906480269) (lf 134706483585203) (lf 10469269532)) (node (lf 7315267629) (lf 6241853525) (lf 3195139) (lf 827438))))) (node (node (node (node (node (lf 155659) (lf 16643981358) (lf 155659) (lf 155659)) (lf 12684992683) (lf 14832804051) (lf 3350935)) (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 101167016493206) (lf 9298167940976811278492) (lf 3350935)) (node (lf 17044376608779) (lf 15503843527) (lf 59930564976683) (lf 3457393)) (node (lf 368681) (lf 1504246261309030414) (lf 133605831098546) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 14630469696) (lf 4764917767) (lf 4764917767)) (lf 62125695688749) (lf 12691900403601361141784) (lf 3277077)) (node (lf 114910844559501) (lf 1548349) (lf 15101198496) (lf 3342663)) (node (lf 51129237069837) (lf 15638012103) (lf 68726792478797) (lf 3375485)) (node (lf 15503532199) (lf 62128917192781) (lf 139104664330421) (lf 548894))) (node (node (node (lf 1006739467) (lf 16643981379) (lf 1006739467) (lf 1006739467)) (lf 63225878454323) (lf 1810525) (lf 3490079)) (node (lf 3422773267) (lf 139100905906333) (lf 6913024071) (lf 3359067)) (node (lf 1318945) (lf 113813212455051) (lf 132507057627309) (lf 119856431841296)) (node (lf 15637749927) (lf 123709085556881) (lf 66528306077785) (lf 1335360))) (node (node (node (lf 13624500363) (lf 133055537627226) (lf 13624500363) (lf 13624500363)) (lf 7852236853) (lf 123709890977949) (lf 3408175)) (node (lf 1237015) (lf 696397) (lf 66528037642281) (lf 3342691)) (node (lf 35736342700049) (lf 7315529805) (lf 1085497268139327664) (lf 13825064984)) (node (lf 90068884478223274941366282) (lf 133605361361107) (lf 139104664527069) (lf 16241680498)))) (node (node (node (node (lf 1335431) (lf 13825065018) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 14832803989) (lf 3383707)) (node (node (lf 43432789794823) (lf 138553901154406) (lf 43432789794823) (lf 43432789794823)) (lf 35737953443865) (lf 53332555800657) (lf 3473729)) (node (lf 50031738724379) (lf 1035941177416278150) (lf 1630361895557480490) (lf 3309941)) (node (lf 1384611) (lf 114363102478534) (lf 68727597867093) (lf 10469810204))) (node (node (node (lf 13355835527) (lf 15704342592) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 1558296054712647754) (lf 3424537)) (node (lf 7674566190327676371080) (lf 68723839311931) (lf 133606435250403) (lf 3293515)) (node (lf 121506840682651) (lf 15638012041) (lf 68726792233005) (lf 3506557)) (node (lf 3288670247) (lf 62128917192721) (lf 1135043461982617780) (lf 827422))) (node (node (node (lf 5033287691) (lf 13825253454) (lf 5033287691) (lf 5033287691)) (lf 16308936883) (lf 53332555816989) (lf 3227941)) (node (lf 10403111059) (lf 1441187618913452080) (lf 128108608413863) (lf 3539291)) (node (lf 53328528793629) (lf 129207314800843) (lf 1135039063399170220) (lf 131951059927056)) (node (lf 12416524425) (lf 132505178546321) (lf 16712106216) (lf 14630469667))) (node (node (node (lf 95117487743115) (lf 126458870415456) (lf 95117487743115) (lf 95117487743115)) (lf 16443187381) (lf 121510733389981) (lf 3162419)) (node (lf 1237139) (lf 1745101) (lf 132506789404873) (lf 3342697)) (node (lf 10805805200) (lf 14027432139) (lf 7852679219) (lf 15435874328)) (node (lf 1417261) (lf 16309182611) (lf 139104597410012) (lf 16912769148)))) (node (node (node (node (lf 89070240874630) (lf 15435874362) (lf 89070240874630) (lf 89070240874630)) (lf 8707709976289488486540) (lf 1720518) (lf 3293449)) (node (node (lf 79174434898054) (lf 138554169589866) (lf 79174434898054) (lf 79174434898054)) (lf 16711622837) (lf 1585320401323032608) (lf 3178821)) (node (lf 50029859659787) (lf 7047028807) (lf 129758144512170) (lf 3252619)) (node (lf 1482921) (lf 113813011087502) (lf 136905641320661) (lf 133051376877596))) (node (node (node (lf 13745036271623) (lf 16912449600) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446929) (lf 121510733439179) (lf 3375389)) (node (lf 7674638256168252833928) (lf 68723570860061) (lf 827491) (lf 3457359)) (node (lf 8117288054694580748428) (lf 58829979623499) (lf 139104396091627) (lf 85771570872336)) (node (lf 3825606697) (lf 114912858316945) (lf 205616728391782) (lf 16241279006))) (node (node (node (lf 9597722763) (lf 133054732320846) (lf 9597722763) (lf 9597722763)) (lf 3825639475) (lf 53332555767837) (lf 3162407)) (node (lf 14161240211) (lf 581699) (lf 1044962122311188646) (lf 3408225)) (node (lf 35736342749201) (lf 1053962173398221003) (lf 1657386792527921200) (lf 10469212184)) (node (lf 32438747504683) (lf 8855446076609772716176) (lf 16712007864) (lf 1335397))) (node (node (node (lf 112711552835723) (lf 136354475212896) (lf 112711552835723) (lf 112711552835723)) (lf 12416606375) (lf 139103322218701) (lf 3211577)) (node (lf 48932092846101) (lf 43435608825863) (lf 128108608430249) (lf 3506539)) (node (lf 352291) (lf 15906513101) (lf 7718199347) (lf 16643981336)) (node (lf 7315234859) (lf 5973385299) (lf 1139544861982818492) (lf 13825065006)))) (node (node (node (node (lf 1543626759) (lf 16643981370) (lf 1543626759) (lf 1543626759)) (lf 1360113478899384334) (lf 53332287332377) (lf 3375377)) (node (node (lf 82209907429036952849072140) (lf 136355683172466) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1414163272303001642) (lf 15101296848) (lf 3293509)) (node (lf 120407060603019) (lf 5436416009) (lf 1941613) (lf 3424633)) (node (lf 56628003282983) (lf 53331750412361) (lf 134706483601589) (lf 1335326))) (node (node (node (lf 9740205152083657170950) (lf 15435874371) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 131953275011240) (lf 990912328639266970) (lf 3359007)) (node (lf 5570207763) (lf 68723839311917) (lf 1892455) (lf 3162451)) (node (lf 1288047087694594070) (lf 99740291179273090748661770) (lf 139104127639725) (lf 9664151568)) (node (lf 7046897705) (lf 132506252353743) (lf 8121131065) (lf 1335342))) (node (node (node (lf 11476787339) (lf 14630559834) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 46730922074131) (lf 598083) (lf 66528037642343) (lf 3514795)) (node (lf 35736342732825) (lf 1679437) (lf 132506990739664) (lf 376856)) (node (lf 58827831894059) (lf 12470512450370236071954) (lf 1711436585663037500) (lf 15704809578))) (node (node (node (lf 1171471) (lf 16107044965) (lf 1171471) (lf 1171471)) (lf 12416508055) (lf 139103053652125) (lf 3506491)) (node (lf 84628054252200188107210760) (lf 127007486189767) (lf 1080992019110232232) (lf 3342701)) (node (lf 1400995) (lf 8707854109071898132620) (lf 134156727894226) (lf 10940022812)) (node (lf 4094009357) (lf 7852466261) (lf 3227907) (lf 15435874350))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ca452c3eb082d 0x8dc3f948a78976 0x8bc3a048a98462 0xe0a455c8a90e7a) (w 0x21dc42c88ad8742 0xc941c948af9136 0x22ac2ad48b1872e 0x22d6041821c9167)) (q (w 0x1a2445bc7330c7d 0x1dba45dc13f1173 0x1ccc34448bd884a 0x230645c82d2917f) (w 0x226c43984250ee5 0x231608c813e9187 0x21a43dc881f02b6 0x232602f8096918f))) (q (q (w 0x1a4a465c3b70725 0x22f443746938c1a 0x182c34848bd911a 0x1c7a466c64705aa) (w 0x464409471f8e42 0x234625784d2919f 0x1262469c7330cc9 0x46440b48d582b6)) (q (w 0x22dc36a48d790c2 0x19e246dc14311b3 0x237636a86798e66 0x237e3da83af0e71) (w 0x1992470c16b0931 0xd3c21e4665917e 0x23960e3850291c7 0x1c0a473c02d0729)))) (q (q (q (w 0xef417848e98e66 0xa4c3b848eb876e 0x1926306864891db 0x193c477c7170df5) (w 0x1a6a478c18d0a66 0x14ce174853311de 0x1c2c311c6df0c45 0x23ce2bd851491df)) (q (w 0xb5247ac8d30e05 0x1c2432248f7845e 0xab43ca48f98cd2 0xb44156878a91f7) (w 0x23fe08c814091fb 0x137c459490182b6 0x24160ef821c9207 0x1d22483c7a10f46))) (q (q (w 0x156a484c15b02ae 0x1c0c16a84990b92 0xe522e4c6890daa 0x12bc430490b8782) (w 0x24362d885b310ce 0x92c32587230cdd 0xabc167466f831a 0x244613785ae921f)) (q (w 0xbc2489c3250835 0x2456192830f076a 0x17c248bc8f90281 0x1a2248cc2070412) (w 0xb4414f891b8cf2 0x20da48ec15b055e 0x247e413882908ca 0x1462490c5370abd))))) (q (q (q (q (w 0x22e40a149238a6e 0x1cac36b492585a6 0xefc25349278e52 0x24ae30787269253) (w 0x1a44496c6df0db9 0xb4c498c497125f 0x1ade38486b69267 0x1ae249ac3cb094d)) (q (w 0x24de33586b98dbe 0x125a495c92b0c7d 0x1cac345493991b2 0x47c00b493b8e52) (w 0x1ccc363493d823a 0x19fa4a0c6d5127f 0x1cac33d49438c16 0x1b324a3c641128b))) (q (q (w 0x24f440849439286 0x1f4400b493d8f86 0x252649f87268fa3 0x5a4a5c7ef002d) (w 0x1f5400b47c78f8e 0x1f0e3e180168fab 0x63431387010ca1 0x181c35040e181c2)) (q (w 0xbc2313c65505d2 0x129c23b84730772 0xc1c1c7494d8946 0x11dc23982f0929f) (w 0x11b41a1844292a3 0x255649782d292a7 0x87c334c6090cd1 0x4409149578d1e)))) (q (q (q (w 0xecc1784123824a 0x256612282a0824b 0x1c324adc8e90c7d 0x19b24aec55b0c1a) (w 0x11b4178495f8c1a 0x258e395872892c3 0x1eb2305c60b0c8d 0x1932323c7a51266)) (q (w 0x25960c686770e4a 0x66a4b3c69705d1 0x181c32a47ef8fde 0x9843508607831a) (w 0x34c220465585d2 0x25ae2ca85d292d3 0x10624b6c8d30da9 0x150c2af496f87da))) (q (q (w 0x20d42d8883292e3 0x25d62ca858092e7 0xb4a4bbc4af0a2d 0x1ccc359497992ae) (w 0x1b224bec6d512f7 0xf1424f497f8e56 0x168427c895105e2 0xe524c0c5d30bae)) (q (w 0xbf41ca4983860e 0x261e2ca85ce930b 0xe1c4c4c6b70c89 0x26362a185629317) (w 0xe3c4c7c061012d 0xd4421e4991872a 0xabc156879a9327 0x205c1568790932b)))))) (q (q (q (q (q (w 0x1e5c156881c932f 0x1e0416088089333 0x267646681429337 0x259644189650529) (w 0x5a4cfc7bf002d 0x23e40a147cd8f9a 0x24542b249a1843e 0x11fc163813a9347)) (q (w 0x24542a3855e934b 0xf9420c49a785e2 0x6ae0be81aa9353 0x26ae0e181c70ac9) (w 0x205c3d881090f21 0x26be3048706935b 0x146425a49b18ab6 0x114c42e49b380ca))) (q (q (w 0x14624dac78d10f2 0xf5a4dbc2070426 0x1bc24dcc2ed05de 0x77c15149bb8e66) (w 0x8b416a49bd856e 0x27064ab82d4937f 0x2b24e1c8f50aad 0x1bc24e2c05b00be)) (q (w 0x1bc6285855711d2 0x8f24e3c51f0ac1 0x24ec16849c98392 0x273639185f89397) (w 0x273e0c680090c96 0x8824e8c2230ac5 0x199416949d383be 0x17e400449d5843a)))) (q (q (q (w 0x258c38245f98bf6 0x275e39586668bf7 0x246c168467b8cf6 0x276e48d82a293b3) (w 0x277640f81df100d 0x1a024efc3bb05e1 0x147c2f1460d8c1a 0x12ce0c184b28d03)) (q (w 0x14724f0c6790e4d 0x177a4f1c06300ca 0x18428e49e58a3e 0x14dc28b49e780be) (w 0x1ace47486b293d3 0x182638386090d1d 0x17ca383c55905aa 0x14dc2f748e9854e))) (q (q (w 0x2586234896093d7 0x270c10e49ed887a 0x27c638486f493df 0x27ce2fa82710bdd) (w 0x1bca4fac1df0a19 0x147c2fa49f78e56 0x27ee277855e93f3 0x1bca47ac8f50439)) (q (w 0x10342fa46f393ae 0x1a5c39186be93af 0x1aa639186a88d7f 0x27f6174833d0d2e) (w 0x11124ffc3bf093d 0x16842f94a01869e 0x200c116874e9407 0x2812503c22f140b))))) (q (q (q (q (w 0x14842f14a059156 0x282e26e85ce9413 0x1112506c2fd0835 0x14842ac4a0f87d6) (w 0x270e4e1821e9423 0xe4a509c307072d 0xbf41784a1580ba 0x286623182f0942f)) (q (w 0x10f250dc4610879 0xadc3c24a1d88c6 0x288617e838e943f 0x127a511c3710881) (w 0x7342804a258656 0xb22513c55f0ac6 0xc2420e4a298416 0xdbc19282f09457))) (q (q (w 0xa6a516c49f0836 0x77c405429b832a 0x28c620382f0945f 0x173c2eb826f0b59) (w 0x28662308a189467 0x90612181950481 0x173a121c09302dd 0x175a51ac4dd0b12)) (q (w 0x28e61448a3789ba 0x173c2e981d109fd 0x4961dc81249477 0xe3a51ec8f50ab1) (w 0x25743364a3f877e 0x1d763ae80168cdb 0x183e30787270bc5 0xba400489cd0d2d)))) (q (q (q (w 0x106420384a28d2f 0x63e0c7801692bb 0x128a4e6c3cb05e1 0x632520c4a706ea) (w 0x255424a46278c4e 0x1214177848692ab 0x121e1d78498890b 0x1062521c6df0e15)) (q (w 0xd242214a4587d6 0x10342bf4a4788da 0x292e1f384411493 0x173a526c34f071d) (w 0x7442e944fd89fa 0x3c400b41d18b9e 0x236424a4a4f81de 0x40c223813f14a3))) (q (q (w 0x294e1f58a0f087a 0x482511ca230889 0x1cac3204a5581aa 0xa844a3814094af) (w 0x136252cc2af02ae 0x15fa52dc32b064a 0x251c1514a5d895e 0x10f4032835a94bf)) (q (w 0xb04168435b8882 0x128c0b683d494c3 0x298e17782ed093e 0x1b1a532c3790a99) (w 0x299e217860f8c1e 0xe841c2897d0925 0x29ae290850894d3 0xae01583290085))))))) (q (q (q (q (q (q (w 0x13b42b241cf839e 0x1b2652b86c88653 0x295e08c8433118a 0x10ca4e6c3c51399) (w 0x2992536c3390216 0x29962b2855f041e 0x1bd637a87090d95 0x504537c8d90931)) (q (w 0x29ce084813e94e3 0x16162e784cd0b09 0x29d62e6827b09a9 0x29de17883e106b1) (w 0x29e639a814b0ead 0x2dc05980290085 0x29f6183841c94f7 0x285253fc44d0865))) (q (q (w 0x250424a4a1580ca 0x1a1c3584a818862 0x2a0e004833f0c0a 0xd14542c53d0a29) (w 0x290e52186dc950f 0x1552544c2350aad 0x2a22545c4e10756 0xfac3fc44e789ce)) (q (w 0x2a360aa875e9513 0x2a3e24c897d0705 0x2a461c289890285 0x1552549ca6f027d) (w 0x13c426a4a958742 0xe7c24c4a97834e 0x2a6e0e181aa9533 0x1d7a54eca8d0f41)))) (q (q (q (w 0x1a841744a9f884a 0x2a860b4875e8d43 0x160c551c2810831 0x201a553c597154b) (w 0x2aae3ff8aa98b66 0x2aaa556c5b30ffd 0xe6424f4aaf954e 0x2ace49d85e29563)) (q (w 0x2ad6157816905a2 0xe4c36a8399092d 0x2ae62ae85ce956f 0x1fcc55dc2af0fe1) (w 0x2afe2cb8aa8957b 0x1062560c2b70f01 0xe3a019c4170066 0xe5a561c393005e))) (q (q (w 0x2b165158309005a 0x124a563c2b70541 0x2b0a564c5551486 0x1acc2aa4acb877e) (w 0x161a566c3a1115a 0x2abe55784af1546 0x2b3e019830f082d 0x56424b88d90281)) (q (w 0x1e8439e8119075e 0x2b0c03f80170126 0x23663f887bf0726 0x11344018251159e) (w 0x2b4e54e849495a3 0x2b5620c80ef11b1 0x66c56bc2990bad 0x137426f88070b32))))) (q (q (q (q (w 0x2b543fb83a10aaa 0x1774394872b0e0a 0x1efc56885830b12 0x15041bb83730a3e) (w 0x113429c87ff1006 0x2abc178853d1012 0x2b461d085588e53 0x2b561bb8379093d)) (q (w 0x1fec5578ad985e2 0x10f43fc47298e52 0xbc41bc83730e52 0x69c26a4729955e) (w 0x66c2d78adb89ea 0x12bc2bf858704d6 0xbc429e85410e52 0x2362394c7bf155e))) (q (q (w 0x250424b48d987de 0x4640ad843115bb 0x1fc43d087f315bf 0x2b8e3fb83a115c3) (w 0xddc404844d11b2 0x200c39483d90a7a 0xbc42048a3a91b3 0x1ffc554872911b2)) (q (w 0xf8c17848d98ff6 0x2364573c53915cb 0xdcc57248d98e52 0x1ca4544872911b2) (w 0x2ba61f18ad891b3 0x1d7a46cc72911b2 0xccc5334aeb8526 0x4640ad8a8095db)))) (q (q (q (w 0x2bbe3f887a10fe6 0x1474221806303d9 0xbc41b983790a82 0x174a578c4af07ce) (w 0x2b8a579c58104ea 0xbc41b98377129e 0x236439483d907c6 0x15040cd4ae3889a)) (q (w 0x174c204859905e2 0x2bc257ac4af15b6 0x2bc646c87290f7e 0x2bd42c082690335) (w 0x202429f859515b6 0x12bc39487bf15c6 0x2bc43fc880311b2 0x2bc613a858095c7))) (q (q (w 0x1ca45718ae90ff5 0x1664127858095c7 0x1a6e34d82e895eb 0x1b7c39785bb0bb9) (w 0xe8456484930dba 0x1134403894f0fee 0x17ec2ee46dd9012 0x2a7c36e4af78aaa)) (q (w 0xbc41b9853d06ee 0x201c40188d90a3e 0x1b7639483e315c6 0x236626988e509b5) (w 0x2a22472c4dd0aa9 0x1ca236ec7290dba 0x1b7636e87fb15d2 0x1b72571c4ed0b9d)))))) (q (q (q (q (q (w 0x1e8236ec72915ce 0x2b9e15287298232 0x1062574c5950bdd 0x2bee00b8af981de) (w 0x1ccc22686d5092d 0x2314574863f1012 0xe4c0aa839906ea 0x17c3d0875f0fe2)) (q (w 0xd1428c87bf149e 0x18fe36e841901ce 0x2bf60ea83330a31 0x2b3a57fc9b70591) (w 0x2bea31fc2f10c7e 0x2bee3df8ac5142a 0x2b3a580ca610fe5 0xd2421e837515f6))) (q (q (w 0xbc431f87f91446 0x146402f8a4e8c7f 0x2b3c09283450726 0x1efc31f87fb0832) (w 0xa9231fc2f10dba 0x5ac39e4a4f8232 0x28761a48a1c95f7 0x1e82581c16d0e79)) (q (w 0x93c2c14b05810a 0x16242ee4b078b32 0x2c2e08c84329613 0xe641d28b030951) (w 0x2c3617984168953 0x2aaa34fc69f05d1 0x9ac2d7463f8c7e 0xb42587c57f0b0e)))) (q (q (q (w 0xb4a588c29302be 0x5a43f94b138c12 0x2c5e4be8496962b 0x4643f84b19870a) (w 0x2c7610285629637 0x1fc235fc6bf05d1 0x2b9e12281d515ce 0x18fa58fc6df0d99)) (q (w 0x22fc363463f954e 0x2aa2590c2d1117f 0x1fc231fc7ff0c7e 0x23741504b23821e) (w 0x23760ad8119092a 0x145c28a806706b1 0x2c9e57587f2964b 0x2022594c4730bdd))) (q (q (w 0x2cae223844d0bde 0x5a596c9510bdd 0x1104597c0d50066 0x5a598c06706b2) (w 0x2364598830b04a2 0x15fc177840d0b2e 0x7b2598c0670b0e 0x29643f94b33840e)) (q (w 0x1fc439e87a1010a 0x110424f810307a2 0x91403387f706b2 0x1034598880913fe) (w 0x161c3df82ef0b36 0xdbc24f4a598afe 0xbc459ac3711663 0x25dc257851514b2))))) (q (q (q (q (w 0x292a52cc6dd0c7e 0xd642c387bf165e 0x29fa597c2ef00ce 0x19fc36f86cd0e52) (w 0x105a366cae70fe2 0x1b343fc4729860e 0x166c4048b2f069e 0xccc2bf858712ee)) (q (w 0x18fc36e84af0a2a 0x2022573ca590ff6 0x27842f046cd8d9a 0x1fe42fa86cc965f) (w 0x2b9c178834906e2 0x2ccc1998a590ff6 0x12bc2c3851500ce 0x1efc36e863f12ee))) (q (q (w 0x1b36276855e8c7f 0x1c9c2f0899b0fe5 0x42c21886c70e66 0x502363c8090f02) (w 0x262c0a04733810a 0x21439e47bf810a 0x12c60c184b09317 0x12d2129c18104a5)) (q (w 0x5fc0f644b58306 0x79e0bb81e683db 0xbea274c4b909d1 0xb641a042fb85ae) (w 0xcfe16c833e8683 0x7a219ec2d90679 0x12e427541e982ee 0x164e25e859289d7)))) (q (q (q (w 0x14d2125c1790495 0x12ec29845358976 0xf7e16d83de8a63 0x68a0f2c17703c9) (w 0x5ec25641a382ea 0x1f603e89a4895b 0x2592337c1790cdd 0x11d453149658fd2)) (q (w 0x296616c8a82934b 0x23124d9c1831365 0x180c0044a6382a2 0x181630280088c07) (w 0x222fec5fd0011 0x180400445ff8bfe 0x1806325818c8013 0x632325c64d0319))) (q (q (w 0x19440c6464d8c9e 0x636329818c8c9f 0xba2328c69905d1 0x1c642db42e98d3a) (w 0x1a6638a85b68ca7 0x16da34ec71b0b6d 0x1c4c2db47158e3a 0x18e639586388b6f)) (q (w 0x1882317c7210c5d 0x1b7c31d46218e12 0x189634a86248c77 0x18f2318c6950c61) (w 0x1c8c351463d8d2a 0x195e39186568d2b 0x16da32fc7230cbd 0x1c9437145b78e46)))))))) (q (q (q (q (q (q (q (w 0x198639286608d47 0x17f2355c7250d55 0x1c9432545fd8e4a 0x194639286508c97) (w 0x17fa30ac7170c29 0x1c5c32645ff8e2e 0x1a6e38b869a8c9b 0x193a004c7010011)) (q (w 0x1c04174464f8e02 0x185e369861685d3 0x180a357c6d30d5d 0x1b4c34f46038da6) (w 0x1876343861c8d3f 0x19d232ec6870cb9 0x1a1c34246758d0e 0x181634386048d0b))) (q (q (w 0x5a0bec17d002d 0x60c00b41938326 0x5fe0bf80168307 0x5a0c0c181002d) (w 0x1f2400b41918322 0x1b4e3eb80168d0f 0x5a36fc79f002d 0x1f9c00b46e38fb6)) (q (w 0x1c263f180168e03 0x5a389c77f002d 0x1f7c00b47178fd6 0x5e39d80168e33) (w 0x66a007c00f0335 0x540cd40138026 0x12dc16e84ac802b 0x12b61f08a1a8337)))) (q (q (q (w 0x18fa38dc0631365 0xa24580471d95ca 0x1a4c2d988070ba6 0x2c8c0a384310d9e) (w 0x11e41ba8781094e 0x28ec5544721888e 0x1ffc390849f078a 0xf6436e8b2d1012)) (q (w 0x1452391c63f0e3a 0x1c7436e857b166a 0x17c4cf471d8c7e 0x1c7439147258726) (w 0x1c7631f83eb0ff2 0xc2c391c1a909b5 0xfa41ac817f0617 0x1cae03382f107ce))) (q (q (w 0x1caa391c30d0e45 0x145431f8977166a 0x1c7638e86dd095e 0x83c0ca85010ac9) (w 0x43c56345018a9a 0x1c74258857e8e57 0xbc43ff8abf0e77 0x3c0c0477f95ca)) (q (w 0xab4168479f8026 0x10c408787808f93 0x127a3ebc44708f2 0x20241ec83c50e42) (w 0x28ec1e2849f12a2 0x2aac39d877f0ffe 0xde42b147218ff2 0x1f6e2a18a268e77))))) (q (q (q (q (w 0x1cc4306872b0fe1 0x9142ca88090ff2 0x1c8455584b10b0e 0xb043f947df8e3a) (w 0x1e043ef85e10fc7 0x20242c4844708f2 0x1dfc3908aab0b2a 0x127c1d98ace8fbf)) (q (w 0x17823efc77f0fbe 0x1f9e22384791582 0x1f5a3f5c69305a5 0x1fc43f38727127e) (w 0x1f5e40483d90ff2 0x15623f3c29d0a19 0xabc4d9c2d30c12 0x14843f887f31156))) (q (q (w 0xe641e383c51006 0x165440487d7093e 0x1dfc52081471556 0x1f7c2c4871d1002) (w 0x1b240a047218e42 0x92c30186728faf 0x286e15782a08fbf 0xfac2318b310879)) (q (w 0x1c86390877f1507 0x161a3bfc4071491 0x502524c5810812 0x2aae1c48aa99312) (w 0xd7255fc1410f41 0xd761ca838f00c2 0x2a96203840d1549 0x157c2b2820f0a99)))) (q (q (q (w 0x1fc446287a08a9b 0x39c1c186bb0c92 0xce420b841905e6 0xe643fb835b0ff2) (w 0x2a942518147093e 0x1ca438e880105e2 0x1b2421a4aa58e42 0x2b1e109854a9583)) (q (w 0x2c065948ae78be6 0x2a9617883e31549 0xe641e088ab0ab1 0x2cc615f86069653) (w 0x43c2f189490865 0x2b8a599c2b708a6 0xabc5894b378b2e 0x1fcc4558b291627))) (q (q (w 0xa4c1684b298782 0x262c1c24b39855e 0x29b24c5c39907a2 0x26bc2ac4b3b88a6) (w 0x1c9c3f185e2967b 0x14843d08a6d127e 0x1f8e23c8781088e 0x10cc4cd87eb0d9d)) (q (w 0x158c1118b230fe6 0xdd43c087e31006 0x1764223837908f2 0x1fae52081470672) (w 0x25ec38188a90ab1 0x14843d08085070a 0xf1c1e2873d1006 0xce43f5849f0732)))))) (q (q (q (q (q (w 0x114c3078a6c8fd7 0x183e2ec87811336 0x22ac14983a50e0d 0x1fcc0b6875f0e7a) (w 0x1fac5524707828e 0x16123f5c71d1002 0x253a13ac5d304ea 0x16161d9849f06e2)) (q (w 0x1fda59fcab305a5 0x2a9439087eb0b0a 0x12a625487808b0b 0x161a390c5af0b05) (w 0x181437347eb8956 0x183c3f94b418336 0x2c141c2460f8f42 0x178c4958140960b))) (q (q (w 0x2d0e30286c29257 0x3c4cf4b4587be 0x160a5a3c013002a 0x2d2e1228b4987b2) (w 0xbcc26e819d09b1 0x2aa65548384969b 0x1e8458d8b4f810a 0xce43af87f302ce)) (q (w 0xf1c1d9873d0fee 0x2a9438e88010732 0x9141ec87ea8e3b 0x11dc38e849e8fd7) (w 0x161655285851012 0x2cfa38ec4ed14c9 0x157c2b2851f0446 0x27dc2844b3f89da)))) (q (q (q (w 0x2d4e1f5843c96a3 0x16143fc846306de 0x3c44cf4b55954a 0xc344cf4b5781de) (w 0x1fe4231849e96b3 0x16165aa8aa50b0a 0x1782552c30d0839 0xbcc1c14b5592c6)) (q (w 0x1c9c28f85dc96b7 0x2d7e34982d096bb 0x17825b0c9490861 0x16c44034b639276) (w 0x16145b3c80516cb 0x2d465a886b496d3 0x2dae290833914cd 0x174c5b6c27d0831))) (q (q (w 0x2da4178840d080e 0x2dc6364843096df 0x43c5b0cb610bc1 0x1adc1c44b73856e) (w 0x1cac2b8843096eb 0x22e41684b778bc2 0x1554359838296f3 0x2bae57582d48d67)) (q (w 0x1e825bdc1670ebd 0x2d6c20b4b7d827e 0x2e06104854e96ff 0x2e1628a8b838a3a) (w 0x105c394838b0966 0x2e260b688aa970f 0x106a5c5cb6f0945 0x14dc5924b8d81ce))))) (q (q (q (q (w 0x14c434f86fc971f 0x267a5c9c2011723 0x33c4cf4b9580c2 0x1945cbc4190066) (w 0xf845ccc43d0882 0x2854561899e9737 0x2624399443b8876 0x262e1e8873d1316)) (q (w 0x189a5b9c45316e5 0x177a5cec52d0a56 0x14842aa4b9f92c6 0x15b4597872a9743) (w 0x1caa2b6c4530aee 0x10c42b786cf0c1a 0x42c3f8856d0d8e 0x1e843f982c108a6))) (q (q (w 0x161440289a50f02 0x175a363c5d905e2 0x2b8c276840916da 0x201436385b50ffe) (w 0x1fe41788b690b0a 0x14fc1368b468d8f 0x7442e985ef0be6 0x1b1c4044ba38b42)) (q (w 0xbc45b48b6f1746 0x2694290860e8d8f 0x183e17887f71006 0x183c3d08b1b1315) (w 0x1fdc19c8b8b028e 0x2b1a307cb6f093e 0x16842f785f31572 0x2dbc24f860f1012)))) (q (q (q (w 0x1b1c40082f116d2 0x9f42e9460f8ff2 0xc1c204841b0d8f 0x2e8c2da87ff170e) (w 0x262e24f89ff100a 0x51c2908b290fe1 0x262c400849f1006 0x183c4ff85851716)) (q (w 0x2ca61788b6916de 0x2b9e2d08ae70bdd 0x16144c58b291012 0x2da45b7860f13fe) (w 0x40c220460f85e2 0xccc08184429317 0x2da62d085ee9653 0xbc45b78b9b0c1d))) (q (q (w 0x2dbe1a78b848c1f 0x174a5c2c3d90831 0x10625c3c2890b12 0x162457b4b8b84fe) (w 0x114c0878b76974b 0xb54304855a96ef 0x42c2298430974f 0x1fcc4558aea9753)) (q (w 0x9c42fa4bab828e 0x2ebe13885aa975b 0x17d25d5c16d1755 0x2b1a5d7c5ef175e) (w 0x111c59585f30dba 0x2d0a563c2f10b36 0x78c06483df0046 0x1fc42178433070a))))))) (q (q (q (q (q (q (w 0x12ac19c850f0706 0xf8c31f857f1002 0x1b544bd893f1376 0xfd42cd8ac70926) (w 0x20143de87f505e2 0x2a3a0f1c8030742 0xe8420b82f3153a 0x23544a08434958f)) (q (w 0x1fc43f987a10232 0xe8456383d91687 0x2b1e3fc83391006 0x1b0c17d82e507bd) (w 0x12c06486050d4e 0x22b421784330046 0x23641a68b588d87 0x18fc25783ef0a2a))) (q (q (w 0x2ab456388010dba 0x1fe40f18805100e 0xf6420b41e38fee 0x22b4563c42f05e6) (w 0x25ec5d8c93f16b3 0x2ed61b885149767 0x88c1e48afb05a5 0x145a57dc5610abe)) (q (w 0x1e042bd82c703da 0x111c2278b2b0bea 0x14240fb8534976f 0x1cf449688e08a6b) (w 0x157c57d83c90d22 0x2d1c278855f0732 0x167415382c70fe6 0x111c2a18b2b0bea)))) (q (q (q (w 0x2d7a470c44f0f02 0x1d7c37c81690526 0xa9c25585090fe6 0x2cac2f9857f0a3e) (w 0x2384178859b07c6 0x5944aa4afb888e 0x1e0411187f31773 0xdd423f82a70ac6)) (q (w 0x2eee2a185ef0be2 0x25ec49f8ac70705 0x2d1a563c4930daa 0x157c2b184f10416) (w 0x1fc2563cac70732 0x1fcc0b28955055a 0x11fc2b187810446 0x167456385f506ea))) (q (q (w 0x2ef619c85431776 0xf7a5dfcac70be1 0xe7c1cd86bf8d7e 0x10bc21984930192) (w 0x142437b8b1f125a 0x12ac1278bbf0a3e 0x166c1f1857f0b06 0x2bec5de82f107ea)) (q (w 0x1ff419c85b30ffe 0x14525dec8050fea 0x2cac5db857b069a 0x289c1ba89ea976f) (w 0x2b1a5dfc4af0af6 0x289c4f585f50b3a 0x1454199836f06e2 0xf8c1788bb7177e))))) (q (q (q (q (w 0x2ef440086dd0c7e 0x10ba563c805100e 0x2b1c0f14bb78672 0x78e40487f90fee) (w 0x22b4563c02305f5 0x124a5dec3a1070a 0x2d940f14bbf925a 0x181435341e38ff6)) (q (w 0x2ef41ee804b0046 0x10bc21988ad070a 0x11fc17843dd8742 0x2f0e2fa8bc188fa) (w 0x10ba5e2c3d9085d 0x12bc1ec85150666 0x2a7c0f14bc78c7e 0x18120f1c8070ff6))) (q (q (w 0x14401186a70192 0x22b421784331793 0xce42868a69177a 0x1b74564880109ca) (w 0xe843de87f50a3e 0x2ef40cd8b5089cb 0x194434f86a50dca 0x24b458a849496a3)) (q (w 0x12ac3af85090dee 0x2f2e1ec8aee977b 0xb425e6c239168d 0x34c1f94bcf82d2) (w 0x14c25e8c41b082e 0x13bc2694bd38df6 0x2a7c4034bd58602 0x2f661ec843097af)))) (q (q (q (w 0x2f6e176830117a1 0x2c925eec30109a5 0x12bc5ea4bdf85d6 0xc9c192855e97c3) (w 0x158c195856097c7 0x2f9e5f086dc97cb 0xd341f78723133d 0x2f8428a8b250c7e)) (q (w 0xb543f9434d895e 0x2b1c1c14be98446 0x22b45e48ac7870a 0x1434534842f0866) (w 0x137446888010672 0x139456483110602 0xe843de87f50a3e 0x2f7c5e344e58ffe))) (q (q (w 0x29a25e4c429095e 0x2f2440083390d86 0x25ec49f89bb09ca 0x124c2d986d50ffe) (w 0xe043de87f50742 0x2f5c5b28805100e 0x17742a1880889cb 0x147c1fa83f905e2)) (q (w 0x29a62578b0e8d87 0x2d021a6cbe70699 0x142402580230192 0xe0c1c28433085e) (w 0x1b544bd893f1376 0x2c3a5a0c3390926 0x150c4dd85090956 0xfd436182f10e4e)))))) (q (q (q (q (q (w 0x10bc06483d90d7e 0x20143fa87fd0866 0x163c2ee46c38a3e 0x66c37281e30d3e) (w 0x24fc4f887270a12 0x1fd43fe86c30d96 0xd34400848d100e 0x147c21488050ffe)) (q (w 0x1b0c5de8bd48d87 0x147c5a0839f0736 0xce45eb87bd0fea 0x16cc3ff834d1002) (w 0x20142728803100e 0x1b0e1c0842916ca 0x1a941ef82e5158d 0x32400485fd0d82))) (q (q (w 0x10cc217804b0046 0x25ec49f8383070a 0x172a011c4930daa 0x201c2af84dd164e) (w 0x2b4c36c871f1683 0x10bc06486bf07f2 0xce43fa87fd0866 0x10a4402834d1002)) (q (w 0x2bac3f940c98702 0x1b5449f80c895d7 0xe7c1cd8a9d092a 0xce436180230732) (w 0x16cc3ff834d1002 0x1fd45eb84e51006 0x10a440383810f7a 0x1452011cb65100a)))) (q (q (q (w 0xf8c2bf40c9895e 0x12ac5ea8afa89cb 0x2f9c40083390a12 0x1b0e22688090a3e) (w 0xc045dec1a709b1 0x13962cd84e49793 0x13bc2b2822315d5 0x20241cc849115f6)) (q (w 0xd344008339089a 0x1be434983810852 0x2f5c2d987ff0d86 0x201c5b288050046) (w 0xd3454e8498869b 0x2f5c36186f7125a 0x201c2d987ff0046 0x13621a6cb65100a))) (q (q (w 0x13c45e444918602 0xb142cd8b4705e2 0xd342fa8b2b058e 0x113c3c0844711c2) (w 0x2014011844d1012 0x16cc3ff8bd716ca 0x1c0c472434d900e 0x2b1c400897b11a2)) (q (w 0xe843ff880516a2 0x1fd43fe86510d4a 0x93c2ce85808d87 0x14fc27b8b4711c3) (w 0xce440084af11a2 0x201418883010d86 0xe040f1851f0ffe 0x112c5b28429091a))))) (q (q (q (q (w 0x8c22688090892 0xd3440188070b66 0x12644be8ac68d87 0x23444008aa10672) (w 0xb143f98b4709ee 0x1ffc1808311058e 0xc4432886a50bea 0x200c1d087f50ffa)) (q (w 0x10a424681e289ef 0xd3436184f7089a 0x20243c08bd70b66 0x112c2268449089e) (w 0x2d944028023088e 0x1812011c8070702 0xe1c1c1804f003e 0xd3617984d283c7))) (q (q (w 0x13de08f83550885 0x267a361c2c5168d 0x1b4422f48e5823a 0x2f8431f445f8d36) (w 0xd2428a46d187d6 0x47c4cf4aa18a72 0x2bae21e844307da 0xe1c1c1804f0681)) (q (w 0x2a960788aa4809f 0x201457dc3eb1731 0x111c595c8070b62 0x267a5a8c0230ff2) (w 0x181c3774b9987da 0x283c08f848a9793 0x2f9e180841697bf 0x56c2f089270929)))) (q (q (q (w 0x1fcc3f887a1055e 0xb44497849497d7 0x1e84157815b17db 0x2fac2df87f10fe6) (w 0x2abe5578a6897d7 0x2fae4038b5117d5 0x13625a0c5431681 0xc042778419050a)) (q (w 0xdbc2c48b4097df 0x25841ad843d1776 0x125436c871f17de 0x1b443f987a102b6) (w 0x2f9c31f46d187d6 0x10f41998b7e8db3 0x55453987f09683 0x1074073875f0f42))) (q (q (w 0x258423883010f02 0x1b54324897b1682 0x200c1d084930dc2 0xfac5f588090da2) (w 0x16cc2d887ff100a 0x8c3fc88070702 0xbb45ef402396a2 0xfac31f835505d6)) (q (w 0x2d0610381ec8da3 0x155417884dd17b9 0x2d4628a851f0a7a 0x8a5bfc11f141d) (w 0x153a011c807153e 0x147436e820905d6 0x13525ddc4af0192 0x2ee25efc4db064e))))))))) (q (q (q (q (q (q (q (q (w 0x9c42d74bb9855a 0x3241b88b2497d7 0xc3420d4bf1895e 0x2fd65f1841697e7) (w 0x2fd25fbc939027d 0x15ec2f84bf58a6e 0xa444874bf9964a 0xccc5e2490f846a)) (q (w 0x2c42557cbbb155e 0x1fcc3af87811336 0x234429088009623 0x240c45587ff0ab2) (w 0xe641e6832b064a 0x8d416749038b0a 0x16442c78b9d0522 0x2c422c7c5e30bc2))) (q (q (w 0x14ac2aa4b119756 0xf2c1e2860e9757 0xc945e84bbb893e 0x2dec16a4bc585da) (w 0x1cf44558b270d26 0x1fcc48183cd0e1a 0x21458149038b0a 0x1e845d481430f02)) (q (w 0x105c20d83d901ce 0x24fc2d987ff0602 0x51c5888689116e 0x1fe440189030942) (w 0x20244038afb1776 0x8c3fd8b670b0a 0x200c48184a68943 0x16144048807126a)))) (q (q (q (w 0x240e01187fb16ce 0xfac20b83011559 0x2f845564b03900e 0xbac277854c964f) (w 0x2fee0738b8496f7 0x201c5938b7b1559 0x240c24e8b670b0a 0x2c9e01187fb0942)) (q (w 0x16cc4008aaf0ffd 0x1fe424487070a42 0x2c44344893f1606 0x111c4818b271006) (w 0x161417582ed0942 0x1fec404880716ce 0x1adc58244a18046 0x200419c842f0d96))) (q (q (w 0x1fe42d987ff11a2 0x1cf420b83d907d6 0xe6419583cd064a 0x201c25184a7088e) (w 0x8c3fd8b670b0a 0x240e2a18bae8e0f 0x248459284ef0965 0xce45484aaf8a6e)) (q (w 0x1cf43d08801010a 0xcac1e680e711a2 0xc0424f841b0732 0x161440385b30ffe) (w 0x51c01187fb16ce 0x2a4659587f90e0e 0x4fa581cbfb0861 0x39c3d0810b16e2))))) (q (q (q (q (w 0xc0420b841b07b2 0x161440385b30ffe 0x1c1c223814716ce 0x11943fc847b0f02) (w 0x128401187fb1522 0x128630387108047 0x3a4075808b139d 0x5040fc82b9046a)) (q (w 0x192416882d5027e 0x88c4e342b98d26 0x11bc23582f08e0f 0x14741bc8b80938f) (w 0x16242e84a918a2a 0x258c16885e10512 0x125c37086d70d26 0x79a582cb3f0732))) (q (q (w 0x2c120f3c64d0cc6 0xc0c20d4b0589da 0x2c462da87fe8607 0xadc24b89270bc5) (w 0x1c744014b2788ba 0x1e02595c3990742 0x7941888b27138e 0x1bbc331833b09d6)) (q (w 0x181c3268a6b0a16 0x6ec0fc858d0ad6 0x15542ac85dd0bc6 0x26ec3de87fd0a42) (w 0x258c36d89af0daa 0x79622384970dae 0x28ca19dc3010835 0x15ae2768ae30812)))) (q (q (q (w 0x198e26a827b0bad 0x157c0e48bcd07a5 0x14e428a4b278ac2 0x2d9e27c82f0967f) (w 0x14742a0806303d9 0x258c4f24b718a2a 0x267c32085890e36 0x9f4078813f0ba6)) (q (w 0x2dc4266841b01ce 0x10f422183ed0206 0x28cc27982f10692 0x20243f882af1736) (w 0x1fcc0ad89e58fe6 0x201401185b50ffe 0x2e063fc87a10ff6 0x2f725e6c4f309a5))) (q (q (w 0x3c45f94bdd89e6 0xfb4031899e97f7 0xd2421e84430a3a 0x105a5fecbdd05e2) (w 0xbc44cf830107da 0x28ca5ffc34906aa 0x13b45718c01881a 0xbb427c8a329807)) (q (w 0x301e29c855e980b 0x8c2da8c030ffd 0x13cc5194c09900a 0x1e0423589c71817) (w 0x2e1c1684c0d829e 0x1fc45c3c2af0bc2 0x1b5c34989630fe6 0x3034607c4970dc2)))))) (q (q (q (q (q (w 0x200c1d084471012 0x2c443fd80231812 0x1fe43d08b81100a 0x30260e48b469703) (w 0x15842d185d70416 0x14dc4f584ed0bea 0x13cc01884d89823 0x2ffc1788bf3061a)) (q (w 0x26dc2fa4bff8692 0x106a609c53f136f 0xc042eb8c1584fa 0x14f41788c1789e6) (w 0x2bac1f681210e36 0x2fec21e844317fa 0x2e8e0118ba317fe 0x2c425fec53d05e1))) (q (q (w 0x2e043fc88051746 0xa245f48be49747 0x8c60b896097d3 0x20145c08ba31622) (w 0xf845c54b818ff2 0x13b451985d709aa 0xd2c5cc84169747 0x13cc56682f105e6)) (q (w 0x2bac519833309ba 0x3cc0a14b999736 0xabc1684bff8142 0x11745cc8780982f) (w 0x20241d08bfb092e 0x2e6c5194b998046 0x1b6c4d7855509ba 0x200c1d08a8d1732)))) (q (q (q (w 0x11025ccc0231746 0x267c1f68c19823a 0x2e6260dcaeb0696 0x20245d188030a42) (w 0xabc1694b998046 0x200425a8b98983b 0x1fec3fc88051622 0x198a5cccb810f42)) (q (w 0x9fc26b4c1f89da 0xd2c5cb4c218836 0x2b25cbc43d0882 0x84445581710086) (w 0x17bc2fa85a3168e 0x15542ad851f0446 0x8463fd83a10046 0xa841448245050d))) (q (q (w 0x133c3f982ad05a2 0x183453980e70836 0x1c343f886930c92 0x110c02e82110206) (w 0x2e5c1f6899f0696 0x13d41788c1b0f02 0x2fec5cd84dd09e6 0x198c01187fb151a)) (q (w 0x16d43ff8c1f1006 0x2e0425a87a1100a 0x8463fc8b990046 0x133e2d182970ba1) (w 0x200a5cbc6030cb5 0x2cac5d18c0d03ca 0x201401185b9097e 0x2c444048801096a))))) (q (q (q (q (w 0x30842eb41e5900a 0x16d45ee87fe9733 0x12d410881e512c2 0x1fe440280231702) (w 0x2a120f2c7a10ff6 0xcac51942118692 0x51c4f24a8585da 0x7943fc84a30f42)) (q (w 0x27964028b110046 0x1c3432487330f41 0x110c26e81030aaa 0xf1c1b78a330e7a) (w 0x51c542860f05de 0x8c24f83990946 0x20244f288010a42 0x7943fc8bbb1006))) (q (q (w 0x1ffc2da880493cb 0x1184231860f1816 0x8c0f287f913ca 0x2fec38d899e93cb) (w 0x16d44d787ff16a2 0x40c3d087330c8a 0xf1c52380d70e7a 0xbbc1a48a1d0a7a)) (q (w 0xe642518147100a 0x11945dd8803093e 0x28760f287f913ca 0x16d43ff827f14b5) (w 0x183c19589130bae 0x8c24f8805143a 0x7943fc89e508ca 0x110c096816e943b)))) (q (q (q (w 0xf1c1bb836f0bea 0x2794232849f0946 0x2c42096c1e50ff2 0xcac19285d71842) (w 0x287425a812d0c1e 0x20144f28465093e 0x4b63fc81e50046 0x79645580851339)) (q (w 0x2c1440183a1181d 0x2a343f887f3055e 0x8c3d085b50ffe 0x4b4404844d100a) (w 0x2c0c09f49e58ff6 0x177451a8554943b 0x1b5c4b186db135e 0x2c0e14b85d2946b))) (q (q (w 0x9c42d64b518b4a 0x192449f8a1c9703 0x2a3424b86e10daa 0xb1c2fa4a1d8232) (w 0x2fa25d1c53f151b 0x1fcc0b58497125e 0xdd459383cf0e7a 0x111c2eb85a30732)) (q (w 0x30442768ae30abe 0x8c3fd83810a6e 0x17cc0e886c2964f 0x2fa627a8ad68d87) (w 0x2e8c36185a3168e 0x1b0e223844f0f02 0x1fc2606ca9d092d 0xe8436187a1143a))))))) (q (q (q (q (q (q (w 0x1fec0968b271006 0x175a361c9e50046 0x14dc27d85610392 0x20143618b10943b) (w 0xbb4177860e8d87 0xdc42598514964f 0x183c5dd84ed0a72 0x2c4c2ad4c0f864e)) (q (w 0x304626685149627 0xc9c3078ad5166a 0x28cc096842917a2 0x30863618023164e) (w 0x28ec27f81970b59 0xc9c6078c211847 0x4b42148a3317a2 0x303e3618b270046))) (q (q (w 0x2cd42da8c110ffd 0x2014193860f0a7a 0x4b42148bd1181e 0x2482608c6c3164e) (w 0x14f44db4c21939a 0x183c4a88b47145a 0x1ffc5ed8be904fa 0x173c2eb85a30b6a)) (q (w 0x1b0c5938c0f1822 0x4b421488050046 0xb141638b468d87 0x4ec039854a936f) (w 0x102c1f282ef133e 0x40c20b8bd117f6 0x26ec2848573086a 0x15541798703127e)))) (q (q (q (w 0xce4214851f159a 0x20142da87ff1002 0x26dc2fa88030742 0x1374223844f0f02) (w 0x16d43ff84f509da 0x24fc1ee4c0f900a 0x2b24381831512f6 0xe8419c8acd0aaa)) (q (w 0x2b2658d87a087bb 0x2b3635b86db1819 0x1a9432883f517a1 0x1b5c2498315158e) (w 0x22b41798b5912fe 0x303c1ee8523159a 0x1ffc27688030742 0x1fd43fe84dd0b6a))) (q (q (w 0xce440284290f7a 0x1fec09686c31002 0x2d6a1eec02313ca 0x1a962af84d30732) (w 0x2f6c17885490be9 0x168c5f489b7168e 0x16d42e787ff0b42 0x2014223844f0f02)) (q (w 0x27943fd812d0852 0x2b32563c3dd0046 0x15242af86a50732 0xbc42d18be9168e) (w 0x1b52352c5cf0b42 0xe8424b8acd1762 0x1fcc0b486a51006 0x12d42148bdb0ebe))))) (q (q (q (q (w 0x4b436188010672 0xf7401189e50ff6 0xf764028b11158e 0x12a622384530951) (w 0x127c17983990d65 0x200c29087e317a2 0x28cc30784dd09da 0x200419c84291816)) (q (w 0x2c9c011812d0d86 0x2014588880907ba 0x25ec38188b28d4b 0xe641e382f30706) (w 0x183c4a8849f17a2 0x137427684f31006 0x1b0c40083390852 0x1a941ee8b27025a))) (q (q (w 0x1b0c25a86630046 0x4b64028b110046 0x10c21eec0e716f9 0xabc4aa46a59592) (w 0x1e044db85f28d67 0x10d2361c447089e 0x2e8c3c047e387b2 0x301a459c447089e)) (q (w 0xc9c20b49b7939a 0xf64563c63f13cb 0x2c6e1d08acd95c2 0x1cf25acc5991605) (w 0xe641d185630472 0x13ec5a38acd16b7 0x2df65ac8b1b1006 0x1b7427c8b1b1005)))) (q (q (q (w 0x4b4404844d16fa 0x272c2f04b1b8046 0x1d7c0b48abb1397 0x175c2c482890fe6) (w 0x113458d8abb8b9e 0x2b1a58dc8090046 0x2d5c20c4bb187d6 0x301e57d83eb0da2)) (q (w 0x198a605c3f10b0d 0x301c3fc4c0f895e 0x2c6e09687fb1636 0x2d1c29f88b316f9) (w 0x1fec0e885cf16b2 0x2ec42e748b38b2a 0x165445987f916fb 0x22ce011812d1636))) (q (q (w 0x1fc40b482af1641 0x159a58dc7f3085e 0xabc5824b218472 0x304649784989763) (w 0x1d7a612c2130be5 0x15fc14483d91636 0x1134011812d0ba6 0x15545d987029637)) (q (w 0x113419c83a10a42 0x30a61c08ace984f 0x2d6c61483d915c1 0x165c1788547089a) (w 0x12c45ac8b471636 0x200c27684fb09f2 0xce4011812d184e 0x125a570c4dd1002)))))) (q (q (q (q (q (w 0x1c1c2844b1b9486 0x113455d80228e0f 0x17c2570c80915c2 0xb442aa82a70a3e) (w 0x1b8436d8693135e 0x1d7c3f98169092e 0x13742e983a10512 0x8c09685950b9e)) (q (w 0x2c541538b5e968f 0x1d7c3f985f10d9e 0xbc41ec8543085e 0x13e425884e50afe) (w 0xce45a3880309da 0x174c14485cf1002 0x8c0968ae10b2a 0x2b842ca81d10d86))) (q (q (w 0x22cc3fd8023025a 0x164c17284ea95c3 0xde41b9843c85cb 0x15fc2908ba4968f) (w 0x2cac27684cd1006 0xe0426e8327159e 0x105c22388091002 0x111c51a8c0c9657)) (q (w 0x202429083a115f6 0x2e961ba82f096b7 0x161a613c3010e3a 0x309c2588c2984f2) (w 0x200c2e785d70b2e 0x106420b8b2b16b6 0x2cae4008afb07d6 0x4b25adc0e30275)))) (q (q (q (w 0x2582595c0231656 0x173c57d83eb13ca 0x2b843fc8b2b0b2a 0x1fec011812d1166) (w 0x27961d08ba09167 0x3022570c3d9159d 0x2cae2af85650a76 0x1cf2604c5450be1)) (q (w 0x51c0b687a103ca 0x129c24480e70fe6 0xa24593849f0836 0x129c5c4848883cb) (w 0x10a40f24b89893e 0x174c195832705d6 0x8c09688b30b0a 0x309e45287f883cb))) (q (q (w 0x22cc2c2832703ca 0x5b424441e5825a 0x2c92615c49f094e 0xe0420b8c2d8af6) (w 0x10a40f2832705d6 0x200409688b30b0a 0x202457b851f0a42 0x7960f2858909ba)) (q (w 0x7941d28c2b0e79 0xcac1758b270852 0x309c09688b30b0a 0x4b44598585064e) (w 0x309e2578bdc83cb 0x1a4c04286bb070d 0x1cf40a382d50f42 0xc945c48c2b094e))))) (q (q (q (q (w 0x2c9c3f98c1505e6 0x22cc096858505d6 0x2e2601185d70512 0x266c4e54c2b83ca) (w 0x129c0a3899b8fe6 0x2bec4528467064a 0xa242e785891012 0x272a617c5850bae)) (q (w 0x7946174c31828e 0x22cc6158023025a 0x51c0b6899a9857 0xe641d2873d094e) (w 0x173c2c488091856 0x22cc0f285d70512 0x2cac2a641e58046 0x13e42e785d70b32))) (q (q (w 0x2c9c0f28803139a 0x22cc096858505d6 0x28942c241e58046 0x2e224cdc8b3025a) (w 0x20243fc899b0952 0x2bec45981e5088e 0x7942238bbb1006 0x1b3a0f2c8b3025a)) (q (w 0x1e8408584310572 0x1ef43fa87fd0fe6 0x51c27c88030512 0x11943fc847b0f02) (w 0xcac253875f093e 0x7942ca85d30b9e 0x8c09688b30b0a 0x16542e78ac707b2)))) (q (q (q (w 0xae60f28023025a 0xae4254c4b115e1 0x16542e784f30ba6 0x4b4459858503ca) (w 0xcac24f84470046 0x16140f285950b9e 0x8e011812d1166 0x2c42096c2b716ed)) (q (w 0xc1c26941e5929e 0x22ce03f8abe8573 0x26e24cdc34505e1 0xd4c1c783970126) (w 0x2b8c13f84db096a 0x106c2048b570ba6 0x1ffc394830717a2 0x7b24dcc8050b6a))) (q (q (w 0x239c20d4a258412 0x168451d48e78612 0x10241784abf85da 0x254049899e958f) (w 0x259c354833e96ef 0x13ec27681aa867f 0x1fdc21489b89713 0x236c24b4bbb8046)) (q (w 0xe5c58a839900fe 0xd443af87a1071e 0xfb420d899f01ce 0x1ffc394830717f6) (w 0x201401187f70b6a 0x103420488e291b7 0x1fe446d87fa9857 0x2b9c17848db9776)))))))) (q (q (q (q (q (q (q (w 0x25845b482f095cf 0x239c5ca839496d3 0x15625cac307129e 0x271c2214bbb9486) (w 0x2e54069841a985f 0x2f425cac729060e 0xe4a619c2ed05fa 0xd4c28e8c3580be)) (q (w 0x201446d8b64986f 0x2cfe1a28b3e91b7 0x238c22180d70875 0x162c2f0443b869e) (w 0x30e6176848296cb 0x30ee11982350c0d 0x2f1e61386dd178d 0x31461ec2570cdd))) (q (q (w 0x231446e82d1046a 0x1e8415789550466 0x1ff457787f10fe6 0x1b8432486930ad2) (w 0x20243fd8c070ff2 0x2f1c54448dd91b6 0x2a7446e46d98db2 0xe4a46ec8030ff6)) (q (w 0xbf431f4bc78666 0x1fec46e8ad2987f 0x1bbc38882e491bb 0x15640dd81f90c0e) (w 0x2e52172c2670aaa 0x12fc17286ef8732 0x26bc2b487bd0ffa 0x258c2ee85e30db6)))) (q (q (q (w 0x178a172c5210dae 0x148436b8963157a 0x164a620c8091002 0x2b4a387c69f0e1e) (w 0x200c3fd88dd1882 0xbc41a280c891bb 0x12bc61384e50dba 0xf641ee84189883)) (q (w 0x1fc454e8aef0232 0x16545be4c438f42 0x2df462187f896fb 0x2df656986e10c92) (w 0x2a2436a893f0d49 0x1fe2352c72907b2 0x15fc1ec83eb15de 0x8c3fb86a50962))) (q (q (w 0x201c46e8b7d0b2a 0x1fec56987fb11b6 0x1e8458a8a5291bb 0x1fdc5ab875f06a2) (w 0xfac53e80e70046 0x23942454a538ff2 0x111417582ed0da2 0xd3c31f88e3158a)) (q (w 0x23143f8463f87d6 0x39c3af87a1162a 0x19245e587fb14fa 0x8c3fb87fb0dc2) (w 0x1fec52987fb15a6 0x2ab401187f711b6 0xe6460646d191ba 0x1b6440048dd972a))))) (q (q (q (q (w 0x1b5449f880705ca 0x8c3fb88091006 0xb9601187f711ba 0x164a36ccacd1575) (w 0x1b6440444a18942 0x7e425046d9900e 0x156413383ff09c6 0x14842f185dd0aaa)) (q (w 0x1ef43fe86d91002 0x26bc3ff88090ad2 0x1b6636b89630db6 0x178c3f985531839) (w 0x1b843498abd0fe2 0x2a7436c86d712c6 0xffc38745539012 0x1484584426784ce))) (q (q (w 0xfac40084b10afe 0x200c2a987f9180e 0x236c36882e51012 0x154e36b89630ff6) (w 0x267c36cc3530725 0xfbc57c47bd96ee 0x239c3de873c91cb 0x2a7424b8399075e)) (q (w 0xf8c2cb857e8f7b 0xe541a38a1694a7 0x1cf44cf8b770726 0x125c1cc83af11ce) (w 0x99c2ee4a89953a 0x294c54442678bc6 0x200c47287bd0962 0x30fc20b47bd900e)))) (q (q (q (w 0x2aee1db82f09513 0x1fdc17285530f79 0xb9646d87fb0046 0x28ec2a9c3271829) (w 0x1ef662085cf0ba6 0xb942ca80230fee 0x237255ec80711b6 0x1fec01187f70d4a)) (q (w 0x9e420d46a591b6 0x237625883270b02 0x173c2e986a51476 0x201c46d82e50b2a) (w 0xd1446542e5957a 0x1b4454f82e48d4b 0xdcc2af42e58ff6 0x232e1da89de8da3))) (q (q (w 0x2b8c394857b0571 0x2f2c3fc49df89da 0x18fe3fd863f1512 0xbc41dd84f90a99) (w 0x56452888fe953f 0x1fc049873d0f42 0xd1c50783930ff2 0xed4473899f142a)) (q (w 0x18fc2588a53153e 0x277c3fd88e50fe2 0x8c3fb88db05ca 0xed447387248c7f) (w 0xf8c36e82f10a32 0x288236eca8907de 0x13b460747258776 0x175c2cc8b2a9443)))))) (q (q (q (q (q (w 0xd4c36e4abd8b9e 0x239c55e899f09f2 0xf8c4658a8907de 0x141c15246dd9512) (w 0xc6c35f82670196 0x10c4219849707ee 0x25144bf89630daa 0x46447f8641116e)) (q (w 0x24c39e87a102b2 0x283c1c987f900fe 0x2a7c50a834706be 0x2394529899f0fe2) (w 0x12c42b487f50ffa 0x201c36e880113be 0x8c3fb88e71012 0xed45298a9e8fe3))) (q (q (w 0x277c36e84b10fe2 0x18fc40380230fee 0xb9440388db0ff6 0x7260e485648c7f) (w 0x8c3fb86dd0951 0x18fc2ca8ae30ba6 0x12a617288db100e 0x1ca45ca83e31195)) (q (w 0x1b7617e835c8c7f 0x18fc55647f185d6 0x1402400c0230fee 0x1b442a6450186e6) (w 0x14062808a268da3 0x12a4172880111b5 0x12a656488b285cb 0x1602400c3711461)))) (q (q (q (w 0x290c24c48b3848a 0xae24efc55511b7 0x201c3ff8a3189da 0x1422529c5b10b6a) (w 0x2dc45b7433d867a 0xe5c0168bf30966 0xd3c2218aeb0612 0xc460d82f09513)) (q (w 0x2e5420d84db0656 0x1ffc18382b91736 0x111c54484b50b6a 0x11343fc845d0f02) (w 0x1fdc3fd82e51012 0xbc2544c8050046 0xed41dd8aad87c2 0x1fe4223843b11c6))) (q (q (w 0x1fdc3fd82e5089a 0x294c3fb443b8046 0x2a2421d84b50046 0x2bea21dc809100a) (w 0x1fe421d8a53888e 0x1fec1728809089a 0x20260d484d88877 0x201a544c3f11831)) (q (w 0x26e640285b11372 0xc1c20d80d30e51 0x2b2613f85d2957b 0x26e601189b90fed) (w 0x2fca481c2ef1205 0xe5c02e899f005a 0x238c1a783ed0886 0x1fdc18382e5088e))))) (q (q (q (q (w 0x1741cb4acd8046 0xc41a18953133e 0x2e6c55e841b05e2 0xae426d8b950656) (w 0x111c1838acd096a 0x1fdc21d89b905ca 0xbfc5e6499f8046 0x2b361bb82f09373)) (q (w 0x267e402899f1621 0x2dda1eec3dd14f9 0x1cf41ca86bf0172 0x126424383990756) (w 0x10ac1ee88b70daa 0x15a43fa87fd07b2 0xb94224844b133e 0x8c3fb83070ff6))) (q (q (w 0x1fe425483948173 0xccc5a143dd860e 0xe5a215c3990ff2 0x1fe41ee842b0952) (w 0x1bbc24c43dd860e 0x2e41ee88b70daa 0x1fe43fd80230fee 0xa642e840b99006)) (q (w 0x18fc05c43dd89ea 0x2e64cf80230fee 0x1b0a215c9590b05 0x201c254c59503a2) (w 0x267c05c87ff0b66 0x1fe43fd82e50876 0x10ec2548bd68173 0x1fec17287f9133e)))) (q (q (q (w 0x294c17240b98172 0x156a05cc0b9133e 0x2a7405c42e59486 0x49425340b98ff6) (w 0x8c3fb8b270877 0x105a254c0b902da 0x18fe17e85d187de 0x2c9c361c125093d)) (q (w 0x1bbe01187f70172 0x264239ec5691865 0x11e430782fd11ce 0x2e459381250dde) (w 0x12a625480230fee 0x12a4244837103c9 0x1fdc5938125093e 0xa8a0f2c0b90046))) (q (q (w 0x10dc20b46ef9286 0x2c9c09282fd071e 0x118c30780230fee 0x49424f860f8172) (w 0x79401187f7164e 0x122424f41e58172 0x8c3fb8b27024a 0x20142c282eb0952)) (q (w 0x127c30780b903ca 0x8c3fb8b27024a 0xbf420b41e58172 0x2542307c3eb0953) (w 0x494402849f0e7a 0x79401187f7164e 0x16543de47fb8172 0x79401187f70ff6))))))) (q (q (q (q (q (q (w 0x16cc5ca87fe8f7b 0x2c9c09287bd100e 0x1b7401187f70172 0x4943fd858505d6) (w 0x2e401187f7164e 0x10cc3eb87a08f7b 0xccc03f81471646 0x30841938a3f072a)) (q (w 0x1e0422384a70ff2 0x16143de849f08f6 0x1fdc59381250ff6 0x1b740f280b90046) (w 0x4943fd858505d6 0x2e401187f7164e 0x1614232849e8b0b 0x8c3fb8b27024a))) (q (q (w 0xbc2011c0b903ca 0x2eec24340b9881a 0x43c21841e5875e 0xc4069817c8b0b) (w 0x1e06184841a8063 0x382359c44d0d65 0x3dc2008261017e 0x4a421881b703f6)) (q (w 0x24fc16882d30256 0x1b8436a86930c7a 0x100432a40e1855a 0x4a40db81fb06d2) (w 0x11744aa41fb8256 0x25ec1c344018582 0x11344988c1c8cab 0x1fe6257851c8f7b)))) (q (q (q (w 0x30723fdc2b70bc5 0x182450847fd9566 0x13a627485ca8fff 0x200e212829317d9) (w 0x18124cfc6650439 0xb42529c111022a 0x178254ec28d0576 0x2ace15d82d104c6)) (q (w 0x2b4e11282290c01 0x2bae15789db1839 0x44e08981170c05 0x2bbe23c847505e1) (w 0x113c5dc4af9893e 0xaa414582d095f7 0x280e23e8a029613 0x6324c6c3c91319))) (q (q (w 0x175a588c2250452 0xae01581cf03a6 0x73e0b5822d0f79 0x19ba58ac3770a31) (w 0x35c21e4b238196 0xb142f94b278886 0x2d0e4be83849657 0x29ea5abc3c10949)) (q (w 0x2de05b81d3065e 0x2dbe105820f0be9 0x2dc606484af1705 0x158a2e3c5c70bb9) (w 0x42c0a04b7d8416 0x58e0b1877a9707 0xe525cac0970725 0x1102184c309012a))))) (q (q (q (q (w 0x30042e74b9b92c2 0x2eee6118a329773 0x2f2e20b80310835 0x23d2336c66d043d) (w 0xf4a47aca1103be 0x276c1694bcd86de 0x3006068818097af 0x111422184071749)) (q (w 0x301e1f58586974b 0x3072606c1f3139d 0xb4a3ffc2370ffe 0x1d22607c2ad02c2) (w 0x8bc11688730786 0x14745128514982b 0x1bce379850c944b 0x2e9260cc30709b5))) (q (q (w 0x306e1cb8393064a 0x273a611c30105e1 0x126a4e7c1a1033e 0x120a24dca111486) (w 0x30fe2f985f106f2 0x156a620c2310e7d 0xdd41eb45fb8bf6 0x31164af821a9887)) (q (w 0x86a623c3070835 0xc1c26c46658cca 0x312e193841a9893 0x1b725c0c5eb1701) (w 0x307236ec2eb1226 0xe645e34c4d845a 0x15341938394989f 0x13b426a4c518776)))) (q (q (q (w 0x129c23a812498a7 0x43406e812898ab 0x43627c855e81bb 0x315e28b83730a39) (w 0x1ce24f7c22f13dd 0x1d1262cc0870122 0x316e62c87a90106 0x277a62ec3a50ab5)) (q (w 0x2d0c24c49df8742 0x8bc4ce4b438742 0x1e940ac874098bf 0x4243c44c619052) (w 0x1e52631c80f0f52 0x319640d87b50212 0x145a633c45d0929 0x4bc2444c698a76))) (q (q (w 0xe12097c49f094e 0x2443d24c6b8742 0x3c3804c6d904a 0x3c3e14c6f8026) (w 0xfca638c0150026 0x1b7a21cc439080e 0x31ce00a800f0026 0x3c00980150f8d)) (q (w 0xe8c19c8b1898eb 0x31e625784da98ef 0x16aa63dc4af09a9 0x30942f745ab93ae) (w 0x16a62d585a893af 0x16ae1d183af10a9 0x3096226844f0f35 0x31f63cc84250ead)))))) (q (q (q (q (w 0x1e0a63fc9cd0ac9 0xe12640c813089e 0x14dc2b04c8392f6 0x181c373819a990b) (w 0xe0e19c83828dcf 0x1062643c3390709 0x2dd43654c8987de 0xbc25bac42f05e6)) (q (w 0x117443543e587ca 0x1222612cc250f16 0x17c2645c4a31482 0x195c3744c8d8b2a) (w 0x32464b18680991f 0x13522a5c3790a95 0x16245a44c9389ba 0xbac17684889693))) (q (q (w 0x26d661289b4992b 0x1eca612cc950945 0x152c2f94c978a42 0x59c3ac454b8be2) (w 0xf1c1e682f09933 0x25444b084829937 0x32762068bc106ea 0xfa64fc53b0a31)) (q (w 0x1d62650c3230036 0xbbc1e94ca3884a 0x24c04a86de994b 0x32a61d08496994f) (w 0x16cc3db8c8d0f71 0x137c2ab4cab8b6a 0x8e411d8c72995b 0xbb44e68b7a995f)))) (w 0x15140e18c7296f7 0xe1c55f0aca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(17,46),(21,16711737481),(24,116009685147786),(25,1720455),(39,827043686533867342118183862342),(62,9334975834338937225364),(91,8597119583838905966732),(92,134705007132872),(100,1094504467595583690),(110,703177750965524787600633831443),(112,480495319308519437382797690381242216980506),(134,1121528814205796553),(137,122407096840658888262115334),(145,14631010459),(146,123709286916303),(150,940939013525403965817992208413),(151,76170628652456088264343707),(177,702614870398582801),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(205,194621209362531),(209,1324114368224616454),(213,126455112851590),(225,76473450466218298144251934),(228,1085495067505270953),(231,309514329630138468605683425297),(232,16712106153),(241,8296332496021207130562548075782162),(242,34156139337730741036646417),(243,2150183021712667094620374800023562),(244,10994736881380184383498),(246,11544125578),(253,212523165492200682788326650029407069528578917757329434),(264,1139539913509396685),(288,16107577488),(289,932333644021883019),(293,1378164161628233746),(297,133052988022930),(307,517249969341432039186687935647780430217282),(314,9187577560622601748679),(333,136351858458797),(348,127558852821199),(370,1589832797848731696),(372,14794739153262386675778),(381,1468229558448218118),(385,13490110599),(388,114363102011527),(389,127008761307271),(404,1121528813870252208),(413,15503794326),(414,7343049349592778218679346689310730),(415,2150183031385254387290908018622474),(416,12175328519691929477130),(422,127558852821063),(429,8634067138824709456076),(430,8634058125577939419334),(449,12322906976431257542726),(494,136905574113449),(495,1522279351851835410),(498,116012168577171),(512,37782510927659965920575517),(533,94909679945346522674585626),(540,1089992620019769490),(541,123709286899872),(559,2515266406971510306941989988876316),(578,1135030266232520860),(579,12987016787981636993041),(584,127558852616358),(589,2535581007247682056356713288040480),(592,2434178864865468816020628893401122),(596,14094557385),(598,123709756711114),(600,15705358563),(601,16242229475),(602,16242262243),(615,139104932921525),(626,139104530219221),(627,13577348635934797078569),(628,62481017768964913116192491671568973864),(629,13282196222757367775272),(635,1058466873409249419),(638,136905573867689),(640,623996742093032377856596467912),(664,13429734148749316948012),(665,2515288693821595292415957181939756),(666,7383693401798483610300883088785451),(677,9335151511563211866284),(678,9298244509318241714380),(681,15638012089),(693,9298280542513911357651),(694,37783175023967314756722717),(706,12765561280206010277917),(711,4237577169922119083631047376055497164277121058),(713,13724918087124272185396),(724,9150688575525389566132),(725,1080977166776803345),(731,213863065600102),(739,114852565094403134571905113),(740,1020099166546597742856454406176),(744,16309076115),(764,14351864145614343323654),(765,1715933587415105584),(766,14499438098204019736582),(767,14647012050793696149510),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,3023169),(773,3514655),(774,3547451),(775,133605361311945),(778,3252489),(779,3318025),(782,3350797),(784,3481873),(785,3514641),(786,3547409),(787,2028448957264014187371642338213922),(791,3449113),(792,3547417),(796,3416349),(797,3514653),(798,3547421),(799,133604555956371),(803,67703240459649755101003806),(804,3547423),(805,14499591230488700059682),(806,14647165183078376472610),(807,14794739135668052885538),(808,14499591248083033849922),(809,219910379552870),(810,1860030631871299598),(811,3186983),(814,3350823),(815,3186987),(816,3219755),(817,136904768807138),(818,1445681871819456550),(820,3481903),(822,34155991687194967395319822),(823,34458075442046894512341010),(826,3350835),(828,3383611),(829,2580783),(832,1711498158918041660),(834,3350845),(835,80273610948675),(841,3547457),(842,3187015),(843,2028448957264014187361744988487686),(844,215512333041766),(845,14647165200672710262850),(846,222109402808422),(847,14942313105852063088706),(848,15052993570294320398402),(849,3219811),(850,1058459725644046478),(852,3187019),(853,3219787),(855,3318091),(857,309514329630174497402702397472),(859,3481935),(860,3514703),(863,282280555201983913344918634514),(865,123709823811791),(867,16712106135),(868,2842911),(870,1121528814205984976),(872,9298244509318241714379),(873,80273610948709),(876,1058460275534053515),(878,1053962173465305238),(879,80273610948638),(881,1035908187906162790),(883,282281160255261575416230772770),(887,1562782060006162458),(888,34156139382775536758947882),(889,1364650067902414890),(890,2974043),(896,1089951383434608754),(899,109416679050661412314103857),(900,1080944184179867760),(903,2434178864865468816033824912195636),(905,702641815480746012),(906,224308426063974),(907,1116972981198831736),(908,1053922586415644778),(909,1090000867430719627),(910,76171514199766513923891408),(911,3449209),(912,76171477315273469722001586),(913,15503999111),(914,132505044336841),(916,15503868111),(917,11585118278274758623261),(921,10551893412126692425745),(925,1085489020191482032),(926,119860660609139),(942,80273610948632),(959,133605831188693),(960,13892763783),(975,810746350761476242),(990,309514329630138468605683433504),(991,24181431293125797785845777),(993,80273610948666),(995,80273610948672),(996,11806208973589243494429),(998,927821796849270862),(1000,981864992377716826),(1002,1008886590141939808),(1003,1562766664964194318),(1005,76473708761179823231574216),(1007,282270278151781429998077952006),(1009,1558361475654434842),(1011,109411771653769707727052827),(1013,133597307232307),(1015,1135006073687965820),(1016,1053962173532463305),(1020,1094503917571096746),(1021,14020088505352482938909),(1022,309517654212968340240143351840),(1023,309519165923712737481087778833),(1024,121510196502728),(1025,36573585126059736060657689),(1028,127558852591751),(1106,16309248198),(1107,13429788191944845393964),(1108,7583703057),(1109,9664602161),(1110,12322934001327489499206),(1111,827018908498896205596313862214),(1112,113813011112078),(1113,134156727894067),(1114,11142049619144025038865),(1115,3383583),(1116,2629919),(1117,1445673074652561430),(1118,1117019166458298457),(1119,2842945),(1120,1292568831210160160),(1121,1117024664016519257),(1122,10551947470165694996502),(1123,86447346669357241903620118),(1124,94017909022854),(1125,132505379938511),(1126,1292568830941724704),(1127,1008859099196284955),(1128,1094503917638443206),(1129,3383599),(1130,12986944725439260139551),(1131,1035947767907999771),(1132,9150666051479267770566),(1133,1661881594719895584),(1134,73753441168082623845179577),(1135,1080943081916342302),(1136,139104530219189),(1137,1058466873409683663),(1138,1990803),(1139,13960339591),(1140,139104597278781),(1141,116562259992721),(1142,1053908840372248633),(1143,3023121),(1144,2515288693821595256373964144181282),(1145,9039999100585275711690),(1146,309519165923712734181814820878),(1147,11806425149669892284448),(1148,2482463),(1149,8855139778499468304443),(1150,792347517355601883927392223264),(1151,10551947470165694996494),(1152,86441775180659589822799886),(1153,9335169527061703000269),(1154,11142315338119512449038),(1155,1360145914559447054),(1156,1008885485730537503),(1157,1013423728900579470),(1158,1058470721632542810),(1159,96718677800186443045756969),(1160,1135043461982617785),(1161,14027399318),(1162,8892366588004559020166),(1163,1364608281359892494),(1164,139104596893867),(1165,2629947),(1166,309514328670813196232205615135),(1167,995363693812990016),(1168,1139543212648366288),(1169,1139543212648120490),(1170,19647258394216945615552526),(1171,3121505),(1172,132506252337312),(1173,309517654212945806846964482062),(1174,3514721),(1175,2892097),(1176,1445708812874547232),(1177,29319845686888028388589600),(1178,132506252288160),(1179,2744623),(1180,1292586425543950368),(1181,3121473),(1182,707150362641645626),(1183,3383643),(1184,2892123),(1185,2842939),(1186,3416379),(1187,2580767),(1188,3121499),(1189,1134987379708313724),(1190,139103322103968),(1191,127007553347786),(1192,139103322218696),(1193,1139531116141191322),(1194,29319845722916825407553568),(1195,1445681871819423758),(1196,1414228693312036890),(1197,3023135),(1198,123709353623702),(1199,3547439),(1200,139103053766856),(1201,3416445),(1202,74957828291418468139728920),(1203,14315123807345938333762),(1204,990912324880752787),(1205,139104933011640),(1206,2892079),(1207,14698070163),(1208,1139543212446843085),(1209,16644980800),(1210,1139547611231699122),(1211,1094504467595583658),(1212,19647258394225192422604814),(1213,3383631),(1214,2892111),(1215,3416411),(1216,1139547611097473208),(1217,127007553347726),(1218,114363102470286),(1219,139104933011688),(1220,2744607),(1221,120960977616923),(1222,1139543210634641553),(1223,111610095067270),(1224,936862535235272838),(1225,990912328639307915),(1226,1134992872366907451),(1227,1035913683047817277),(1228,1089956879381569597),(1229,1058462474557808840),(1230,19647110820264355939139598),(1231,1445681871819456526),(1232,14508844000472858901004302),(1233,72846340956976084891861126),(1234,1080987619922919581),(1235,596757225119548087985425981574),(1236,14295416979),(1237,132505111175335),(1238,126454307012635),(1239,3481969),(1240,1914091971019407408),(1241,34156139261156903793066016),(1242,1135030266030686301),(1243,8892389116998885998797),(1244,1121523315976560841),(1245,3383659),(1246,94905289007684416478355482),(1247,11806208971939372072977),(1248,19647110820272602746191886),(1249,34156139369233948128624654),(1250,6494024117452704669832),(1251,121510733349021),(1252,101716705247376),(1253,37783211921949166198521888),(1254,132506252378321),(1255,17115838850114959986196219847254360074),(1256,132506990542897),(1257,11142315338119445266446),(1258,19647258394225192691040270),(1259,139104597278893),(1260,1418669620776599584),(1261,1445688469694529562),(1262,136347495784491),(1263,34156139369260888915304480),(1264,3121467),(1265,129207784136843),(1266,111225787599529900205940815),(1267,129207784038539),(1268,1139543212648317098),(1269,1139544862318485724),(1270,1139531116342493384),(1271,34156139369243293977493518),(1272,3481963),(1273,139104060407989),(1274,13355929156954310008879),(1275,3416427),(1276,139102986403949),(1277,1085497268072218825),(1278,2028463814962558657141726528421898),(1279,132506252443855),(1280,1058466323049865370),(1281,1139547609218121885),(1282,131951059542065),(1283,1080943079768596527),(1284,14020088508102268911676),(1285,16712106089),(1286,13893181590),(1287,133605361270938),(1288,13577366650333239574576),(1289,127007486197902),(1290,114363102093451),(1291,116562125750471),(1292,123709890977992),(1293,11585118263981107462170),(1294,1139547611097555113),(1295,702630265642000443),(1296,1121529914053189863),(1297,120410617782426),(1298,129207784521866),(1299,9150670557827942711496),(1300,103915929870492),(1301,115462613680263),(1302,1013430876666159254),(1303,58828167438379),(1304,1121528813870399695),(1305,1135044011537268948),(1306,106696890622551815101317200),(1307,16711614569),(1308,16710967353),(1309,1121530463741853896),(1310,34156139261147557071765518),(1311,1085491219147604166),(1312,15101173920),(1313,3023201),(1314,16309248150),(1315,1139539913039519898),(1316,133605831123122),(1317,1094498968963555482),(1318,1058466322915647686),(1319,11584965138294637936671),(1320,1292586425544015904),(1321,123615100291544634567647238),(1322,98416760938634),(1323,27808651491856696322809878),(1324,262466865186225991416331452422),(1325,127007620407462),(1326,1099011915513651410),(1327,1292566082363932698),(1328,11806479192865420607517),(1329,86441553675596823252877329),(1330,9298244509318241820880),(1331,37782916774058281973399612),(1332,76171477315286115515269330),(1333,13356005721448725102666),(1334,104576031414278396255133725),(1335,1292586425275514912),(1336,29319698112917294823981070),(1337,10551803340134145040406),(1338,1121531012893655225),(1339,7785453852792479875210),(1340,702640708921843736),(1341,62871522110316105037914252),(1342,127007687565462),(1343,12765709902292852490266),(1344,29319845736440270149648410),(1345,133605764063437),(1346,1135044011537080521),(1347,1139539913509298381),(1348,1094495670428213395),(1349,13577312604388663763017),(1350,1139540462862180509),(1351,29319698112943136233275424),(1352,9298240006267967611082),(1353,29319698112917294823981078),(1354,13577312604388730871887),(1355,132506655146153),(1356,12986944725439193096224),(1357,126455716831366),(1358,11806479223652350337056),(1359,76171514199766512648708300),(1360,1085496717980950733),(1361,1720499),(1362,15503868039),(1363,136905506857170),(1364,24181431311140196295327758),(1365,23879015370781403396653070),(1366,120410684883144),(1367,5132048865549338324706838818947273),(1368,15101296721),(1369,114859759342597481028821024),(1370,309517654397557380915957006361),(1371,124526997282158517313830944),(1372,1121530463809020113),(1373,954878033860821137),(1374,15503843475),(1375,1139547611030405333),(1376,1292583126337929242),(1377,114363102478471),(1378,115462614106247),(1379,134704336044232),(1380,136905573589143),(1381,1085491219147604103),(1382,130306356682952),(1383,126457931743432),(1384,13577312604388260962352),(1385,117269494144196338226946082),(1386,15906644173),(1387,16712007849),(1388,130307229122760),(1389,136904701657257),(1390,1562802403186180128),(1391,240188176272891670370858786847),(1392,126457663258707),(1393,136905574195431),(1394,133604824416456),(1395,76473745650166570851860680),(1396,1139547611231781084),(1397,37781330205425513064038426),(1398,61357597517900201402712124),(1399,123709890822301),(1400,134156727894201),(1401,136905574211810),(1402,136905506963637),(1403,37783212016548400826384464),(1404,123709018407069),(1405,29319808829428677921341469),(1406,129758143275051),(1407,1058456975791521948),(1408,626471413208890032881827225804),(1409,16712106165),(1410,5050916748228279694518374927663136),(1411,136905506832565),(1412,11806208973589042167833),(1413,12765561280205473407007),(1414,1720391),(1415,9298276039463033012434),(1416,122105197422654854925770786),(1417,309519165813032273038830600224),(1418,1058460825156141226),(1419,1508759207657734176),(1420,29319845686895725909377038),(1421,1661881594988331040),(1422,1085497266528428203),(1423,3514715),(1424,8892393620597372199057),(1425,34458075581659033186435112),(1426,8707921672962785788108),(1427,120960977551507),(1428,120960976511003),(1429,1139544860908757149),(1430,1139544861982859464),(1431,1418702609883824188),(1432,1012672734756945604285477224482),(1433,4612172457219889520669),(1434,15101173963),(1435,1121529914053157077),(1436,96718677800160054363815961),(1437,104576695564619044209549341),(1438,1914091971287842864),(1439,1085496717980852429),(1440,12684976266),(1441,34155733468823776722681870),(1442,282275719461735382393766887430),(1443,130306826453197),(1444,133602609111123),(1445,134156726722611),(1446,127000640020519),(1447,24181431311140196295327761),(1448,16711852213),(1449,133605428519114),(1450,1878069771875614780),(1451,1013430876330262673),(1452,16712097973),(1453,544757697290793402271590924428),(1454,1855613346994094172),(1455,1950094376806318112),(1456,37783211921963461326110746),(1457,1445724207648047164),(1458,14020088512500852293692),(1459,1121528814004502732),(1460,9335174027361318961352),(1461,309519165923766794971811274812),(1462,1720505),(1463,139102986313901),(1464,76171292834334579537576138),(1465,4612208486017445355549),(1466,60147454136610015368790030),(1467,932325396946477102),(1468,1292568831210225696),(1469,9298244509318174744777),(1470,1085497266528559277),(1471,1094495119531548811),(1472,1103514964445528253),(1473,10551947455322220896270),(1474,1228883),(1475,940931153109499728499986358304),(1476,1121528814004134022),(1477,14094377127),(1478,1622039),(1479,76473450479738995181469900),(1480,2271899778577775247328590166507564),(1481,2271899778577775247328590166507581),(1482,7674777890846378377350),(1483,10883876259756947619846),(1484,1121523866068074694),(1485,1139531116342476954),(1486,20771479616325677961960456857401491490),(1487,1878069771875745852),(1488,13577366650333239771216),(1489,1139539913106366621),(1490,986403230916870298),(1491,34155991687204313848217632),(1492,12765709898993713274909),(1493,13577366650333038248013),(1494,1139545411738632373),(1495,9335169527061367455956),(1496,5050916748228279694518374927654944),(1497,124825760276270868144447562),(1498,1062978719844114637),(1499,12765628834750780817487),(1500,1135044011537268957),(1501,76171514204273412018962632),(1502,127558852591785),(1503,1932097572630626384),(1504,139103053611165),(1505,1139540461520126109),(1506,133055538405577),(1507,114363101986891),(1508,13318999609771288756258),(1509,13288923274),(1510,8265082710607321956496),(1511,11806353092076122865689),(1512,133055538430150),(1513,14610325769466728251436),(1514,132506655146185),(1515,19647258443765338347929626),(1516,1558361475721682970),(1517,133056410894537),(1518,136904701657289),(1519,127008761258150),(1520,1094507216374653129),(1521,132506990485703),(1522,132506990485680),(1523,15503868105),(1524,16711999657),(1525,1135043461982617789),(1526,29319845722916825407619104),(1527,132506655015113),(1528,73450951463264434129682638),(1529,15503376519),(1530,1139543212648186057),(1531,29319845686869884500394006),(1532,5132051339918259620950751416254652),(1533,1892487),(1534,1139541013624946888),(1535,47525417885100442990887960881211252750),(1536,98416425255046),(1537,9298280542513911357661),(1538,1135044011537342665),(1539,133605831172274),(1540,1139544862318100653),(1541,1094498968963268755),(1542,16616688737389691836617105506075492358),(1543,11806208973588706598929),(1544,1445708812606111776),(1545,1139539913106604205),(1546,67707557569739948162424879),(1547,11806479192865622130720),(1548,127008761307302),(1549,986402131404865678),(1550,11806479192865622065184),(1551,136905372786914),(1552,9335137998015416770772),(1553,127007821758663),(1554,9298172442926029996188),(1555,1121529913650503881),(1556,1094498968359346327),(1557,1103511116020621519),(1558,606664070201299591987203784908),(1559,986399382491603098),(1560,48663876447975390342250552),(1561,133055538389193),(1562,936862535503929483),(1563,1058470171206344843),(1564,8265136760399987286172),(1565,123616834470152191827386402),(1566,34458075464564892649193490),(1567,76473561110659443088392348),(1568,648580472641036335),(1569,8855446083207178027152),(1570,1950085030084952102),(1571,15503843478),(1572,127558852665510),(1573,15638012054),(1574,96718677547955175890878481),(1575,113808983597131),(1576,76171219020321291960393870),(1577,1121528813870399654),(1578,1013431426086076573),(1579,129207784546474),(1580,79170139185167),(1581,113259361722383),(1582,13577312602188029493265),(1583,279794095989311702883513843726),(1584,123154966511649),(1585,113260167282715),(1586,131951865233435),(1587,12987070831177165439005),(1588,1085496717980573866),(1589,12322934001327489499150),(1590,113253993013263),(1591,8929034874177625145458),(1592,98967590600762),(1593,98967590600734),(1594,98967590600768),(1595,264948488252807814147404341262),(1596,1094503917571063974),(1597,1094503917638443174),(1598,1116978476005138460),(1599,1085495068646342832),(1600,1008892084679827514),(1601,1860030631871332366),(1602,1139543212648366256),(1603,12322906976431257542670),(1604,16308682899),(1605,9298172442926768193692),(1606,1139547611231781052),(1607,2957607),(1608,1878131345130750012),(1609,127008760971369),(1610,1135028616763613340),(1611,1053911039865626654),(1612,35736342741009),(1613,123709286916241),(1614,1139545410731909320),(1615,1085496716369961130),(1616,9740281713278329225225),(1617,66526963769374),(1618,8265100726655300206736),(1619,932325396946477086),(1620,12987016787981905813536),(1621,1139540460714123294),(1622,13577348635934797389872),(1623,1085466478122246174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1802658c16b0f49 0x7417d825f0d2a 0xe1c16a82d3037a 0x188c35c86890142) (w 0x316c10f866b11a6 0x70c1cc88cb0f52 0x1e74176831109de 0x12fc39c819d0f5e)) (q (w 0x14dc5d689ea803b 0x82c27c85668387 0x1ec42d98cab0f72 0x1eda2b3c54513f6) (w 0x16cc2da87b9130e 0x1e8400e87a48d73 0x13645f28cb10446 0xf3c39c86b90f62))) (q (q (w 0x6642b3832b064a 0x17d200ec54503de 0x19ba35cc5f1193a 0x6dc13080bf0aee) (w 0x2a0416881290542 0x384349863d0c1a 0x43c24b86470dc2 0x5943d7879d089e)) (q (w 0xbc205fc7a50f5a 0xfac2cd843d06de 0x986276856081c3 0x16c42da87b90f62) (w 0x2fe05f87aa975b 0x17ac2cd80e1139a 0x38635c82a70732 0x17bc5968961017d)))) (q (q (q (w 0x1dec5d687b701c2 0xa9c163820b0f46 0x15140f783990d72 0x3862a28b7c817f) (w 0x316c63b45eb817e 0x253c0b087b30f52 0x1ce43d087a50a32 0xdc42b18caf040a)) (q (w 0xbc43d687ab0ef6 0x25444b08bc10f62 0x17d46558447081a 0x66405f85eb0be2) (w 0x27343d640bf8a8a 0x2fc1768567003a 0x2fe0328120803b 0x1d620b0c4fb0391))) (q (q (w 0x273424f41c982d2 0x17ae27d8ad68acf 0x17c2596c5a103a1 0x168c5814b7d8a6e) (w 0x17ac5d6cc731607 0x327619c87aa98ef 0xbc2655c3390865 0x341874cb1879e)) (q (w 0x2bca006c3f317a2 0x12bc57845118a22 0x68c0c4824a95e3 0x31c301865b0ce6) (w 0x87414f82a30042 0x1a2446986790436 0xa8a659c1df059e 0x234c33c821d0096))))) (q (q (q (q (w 0xb3c6598689196b 0x77c65a4cb383be 0x32de0ef850a996b 0x271465ccc990e71) (w 0xdfc1cc8b13028e 0x74c0e681ed00b6 0x32428c84ff032a 0x1e943d0822f0f46)) (q (w 0x17824e2c4dd0f6a 0x1eb422683a10bf6 0xdbc3d487ab093e 0x8bc4e283450692) (w 0xabc26e87b50f42 0x1eaa2fdc7a30f4a 0x69c63949c5889a 0x32ee257857f0b32))) (q (q (w 0x135265ecadb18e5 0x32ee65d8c7309ea 0x2dc41048a9718e5 0x32fe25780c90a3a) (w 0x854109813b0ef5 0x1eec28f854f1666 0x330e18686de9983 0x1b7a662c06704a2)) (q (w 0x161c663c30d07de 0x33162578067198a 0xf9c66180d10831 0xc041788a4906aa) (w 0x330e2578cc518ae 0x31cc6348cc10f45 0x315c178877f0a2e 0x2a5c2a74cc9895e)))) (q (q (q (w 0x167c2088cc9032a 0x1941f184e50afe 0xbc466187ab06b2 0x331428b8c570602) (w 0x330e18384af0666 0x13942bf859f197d 0x32fe25782ef07c6 0xe8411781650c8d)) (q (w 0x1eb44da87a5056e 0x9cc09d8ad50ef6 0x1e84127858104e2 0x9c63da87bb06f2) (w 0x2c462c89ef0f49 0x135426e81cd03a6 0x1ed41388c73034e 0xbc429c83770a7a))) (q (q (w 0x16c3d087a3197e 0xc1c3d489e700c6 0x75406482090a3e 0x9c62578cc30a3a) (w 0x331c65f8bfd161d 0x191e66180c9095e 0x18c323427184e2 0x330c28e8271141e)) (q (w 0x32ea138c301095e 0x9c425780c90412 0x27be12886de8c8f 0x1b342fd84d5006a) (w 0x191c1b7837106e6 0x165c2c482f118ae 0x12bc2c382710b32 0x17ec18289ee8bf7)))))) (q (q (q (q (q (w 0x1eec2578cc70b0e 0xc142578af2860b 0x24644bb430584e2 0x93c56d8c730a7e) (w 0x17ee25785950b02 0x7ac28b85110a39 0x12bc13885fb060a 0x2f7c13b85d68a23)) (q (w 0x14442cb82f109e6 0x2b6c63981eb18ae 0x9c42fd8305049e 0x315c6114277895e) (w 0x144625782771492 0x166428881eb1979 0x17ec18282770b02 0xbc2138c4af04e2))) (q (q (w 0x2dc213bc53909de 0x167413b850305d6 0x93c2c08a490b32 0x19c0f580c918e6) (w 0x234425784db038e 0x6a436f430584e2 0x17ee26d82510a23 0x161a323c4470be9)) (q (w 0xc142fd897787de 0xc142888271095e 0xc1613884af09b6 0x71c29f88e118e5) (w 0x145c13888d109b6 0x270a288c4af060a 0x2c439c8c5b0462 0x13742fd89e706a6)))) (q (q (q (w 0x9c426d819d11a2 0xc1428b851f0a3a 0x16bc2c087a1095e 0x140c176832b065e) (w 0x9c446884db038e 0x85410781990f6a 0x145c2888c570a9e 0x33023d0c4af060a)) (q (w 0x1eac3d185fb00ca 0x29242bf83e70816 0x13cc17885970efe 0x145c13888d10f42) (w 0xc1428e833318ae 0x2922288c511095e 0x31a413b8c73049e 0x234426d81c70a22))) (q (q (w 0x12bc182851704e2 0x9de27982f084e3 0xe4a182c2850835 0xb1c2fb4511869e) (w 0xcac28145fb9782 0x36606c82528f43 0xf52135c26b0afa 0x28cc24f82ed05de)) (q (w 0xf642c3457d9772 0x105c1938ace9387 0xefc1e88c5a93df 0x2ff61f18aa295e7) (w 0x9c43db4cbb9492 0x16cc2d887b1197b 0x31461758c50997f 0x330620b83270bad))))) (q (q (q (q (w 0x195c32880050345 0x6d427586e90dd6 0x5ac3d64cc38972 0x1562484c9090e72) (w 0x75428c4cc593f2 0x2c6e58d855a998f 0x16941784cc9888e 0x33361d084989997)) (q (w 0xbc25a1c0911685 0x59449945a78b4e 0x10345c04933855a 0x10e606b84389703) (w 0x3282484c90918c1 0x543cf4c618366 0x32861dd810c8f3f 0x1c3a35fc2db0d7d))) (q (q (w 0xb6419f470f897a 0x10060b28400867f 0x273a5cec4bb1739 0x2c04d49cf82ea) (w 0xadc2b640998132 0x15b61758aae8137 0x1602401c1691005 0x272a557ca490b5e)) (q (w 0x16244108ccf8582 0x173c22384650512 0x16cc40f849f0bae 0xc041938325102e) (w 0x5b40918783028e 0x24b424a4cd19016 0x216c1d1875499a7 0x2cce19c8b3299ab)))) (q (q (q (w 0x140e26a8bdf0a05 0x145c28a806703d9 0x20604080a099af 0x21325e4cbc909d5) (w 0x153a66cc749074a 0x17ca66dc51718ae 0x5438b4cdd8592 0x10d266fc00f0026)) (q (w 0xce42874ce18672 0x33964a485e099c7 0xcbc0214ce79752 0x1bd637a850e99d3) (w 0x33ae2a285a91811 0x60a477c8ef0141 0x33b60078013002a 0x16b2677c01502f9))) (q (q (w 0x193c3414cf18812 0x33ce2068bba8d07 0xca67ac3eb0afd 0x4143024cf787d6) (w 0x3ac3024cf9820e 0x28d651a8ca899f7 0x155a67ec32b0bad 0x8c439c4cff8a3e)) (q (w 0x10c45a485e09a03 0x340e13887b29693 0xa646764d058f6e 0x10240194d07852e) (w 0x19c5074d098b5a 0x255c1674d0b80c6 0x4c00a875c92af 0x3c38c4d0d801e))))))) (q (q (q (q (q (q (w 0x3172687c0150026 0x19143df89af0986 0x2141d288ff0232 0x54007817e9a23) (w 0x4c00787cc9a27 0x4243c54d15802a 0x34660a088ff1a2f 0x1bce0ef86f31209)) (q (w 0xa840ef81090f25 0x34643208945053e 0x213419c885c9a37 0x345e08c8d169a3b) (w 0x295a68fc9510945 0x17346044d218672 0x348e04388569813 0x1f52692c0e70831))) (q (q (w 0x349e0098015001e 0x34a608781190ef5 0x34ae10e88f911fd 0x4c00a800f0dc5) (w 0x31be00a8c6e9a5b 0x34be10e89370709 0x564698c0831a55 0xf0c2b24d3383be)) (q (w 0x34de19388a49a6b 0x27ba69cc3251149 0x1334068818106a2 0x1dfc67b88a50b06) (w 0x283c69b82f1081a 0xfac2208a23148a 0x86c0268c0c81a3 0x300420c4a23843e)))) (q (q (q (w 0x34f611782d29a77 0x153a69fc1530ed5 0x6d4275437d86fa 0x2444264d41898a) (w 0x8b4041899c9a87 0x26e64dc82f09a8b 0x92c2c986750e21 0x22ac418467584ba)) (q (w 0x54c3d84d47940e 0x114c6734d498ede 0x66414d4ce78582 0x1bbe37784328537) (w 0x16cc154828d1965 0x20c0a04d4b8b62 0x77c6984d4d8232 0x354622a869e9a9f))) (q (q (w 0x2cc25e7c293179d 0xe9c5d54b318576 0x1c4661d87109757 0x354e22c84550d41) (w 0x164e13187110b25 0x2a62388c5891165 0x11646a844218842 0x162c2c886e69167)) (q (w 0x87401081a28b17 0xc8424c46e78436 0x124a2aac3ab0aaa 0xe844fe45c78b8e) (w 0x1554226845908aa 0x26bc4968a091422 0x1a2c347869112c6 0x1b9a4fec52105a6))))) (q (q (q (q (w 0x14ca54cc6010cae 0x113424b453386d6 0x35561a78b269aa3 0x1814353c6a705f5) (w 0x35665cf868a9aaf 0x334a018c3510061 0x17844e5872f0b8a 0x16fc2de8bec99a7)) (q (w 0x2ca42874bed99a6 0x334e33c89bb0546 0x356e04983510725 0x2f4a6aec1150bf1) (w 0xd1428c4bd38c9a 0x14626b0c5391abf 0x326a6b1c5390692 0x359625384a308ea))) (q (q (w 0x1afa6b3c23718b9 0x16245b04d698636 0xfdc6b44b6187b2 0x35ae59b89cc9ad3) (w 0x2d264b1897f1691 0x35b615189470289 0x129a6b7c3af1aa1 0xc6c34b4d719936)) (q (w 0x11c20280bb003e 0x125424b85e106d2 0x4ac0948141027e 0x18ec305892d0e4e) (w 0x1174150867f0cf2 0x2fda023c2b70212 0x321205dc119089a 0xfec35f436989e2)))) (q (q (q (w 0x18ee3648a6c87f7 0x31fa6b9cbe512c1 0xebc2ac4c7f89f2 0x35de2ca85f29aeb) (w 0x310e4588c430725 0x27526bcc3990d99 0xde41784d7b8122 0x35760888d5c9afb)) (q (w 0x232a6bfc54305e1 0x296c4fd4d818b42 0x3616111821e9b07 0x180a6c3c9610be5) (w 0x17ca6c4c08d0112 0x36361788d8b8b36 0x8726c7c5370ac5 0x4645a44d9191f2))) (q (q (w 0x18c60d4d93889a 0xd3c512851d13ce 0x365e4598b109b2b 0x364e08c89591b25) (w 0x194a6ccc3391615 0x1b142134d9b85d2 0x83c28c44278ca2 0x27f428646c5840a)) (q (w 0x26ec0ef8521196a 0xabc11782d30d12 0x15942a38b6693fb 0xf246584b678ac6) (w 0xa7a65acb671963 0x9745c88d9d83be 0xd9c1ff870f0316 0x19e44b185e30bc2)))))) (q (q (q (q (q (w 0x1acc344868b0636 0x113415782d30f7a 0xa7c0638c3c9b3f 0x39c4624da18546) (w 0x36960ce82869b47 0x10ca6d3c4af11c1 0x2bf649f82a315fa 0x17ca4fdc3cf13f5)) (q (w 0xf3c2b24da9888e 0x170c2ab4dab89de 0x36be51b85569b5b 0x175a2a5c5a30a95) (w 0x27ec5e14db18512 0x36ce0128d5c93f7 0x23fa2ddc5bb0aad 0x3145a24db58122))) (q (q (w 0x302e1288c0a968b 0x155a4fac33913e9 0x131410f44c18982 0x11d44e684a69b6f) (w 0x241433d82a29b73 0x29446a6467b83be 0x11344344a51889a 0xbcc26c4dbb9146)) (q (w 0x17fc319811a9b7b 0x50c47c82208bff 0x36fe5a486408c67 0xb0a6e0c3a90d41) (w 0x16c09d46838d06 0x371622685e09b87 0x9826e3c0831249 0x371a6e4c2130416)))) (q (q (q (w 0xe843a74dc7845a 0x44a2d5c5ab0e8a 0x2e042e94dcb811a 0x13ec11d85649703) (w 0x24462f4dcd8786 0x36f60ce8dbc98bf 0x50a6e7c28f0319 0x4c6894dd18122)) (q (w 0x357e29e8d5e9a27 0x18a26e9c6090aad 0x22526eac0ed0bfa 0x2c426ebc89b0a6e) (w 0x21c4ea4dd98226 0x2cf43224ddb845a 0x2b461178ad0967b 0x37765688a431951))) (q (q (w 0x290e6548a431529 0x32a26efc22f18d9 0x29fa172c3a105ca 0x11343a34de18672) (w 0xdd41e94de38eaa 0x27164e287ba9bcb 0x379e3ca82c11139 0x37a6654892f11ed)) (q (w 0x2cf26f5c9c90bad 0x18ec5c14ded8a3e 0x116c22b86a08c77 0x37c63248b829bdf) (w 0x1e226f9c8b914c1 0x8f26fac84b021e 0x185430d4df7839a 0x186e14e821c8c2b))))) (q (q (q (q (w 0xb4c10cc2190545 0x175a6fcc6910cfe 0x6f43004dfb89da 0xd9c5c941bd8bf2) (w 0x1a25c9c5dd0bc2 0x332c2e94dfd86a6 0x37fe2d085d29997 0x1f32700c22d1a9d)) (q (w 0x2252701c11f023a 0x13c42b24e0593ba 0x38262d888569c0f 0x3232314c62901d9) (w 0x2c42705c53f058e 0x98c2ef4e0d84aa 0x383e073892484c7 0x1cda45fc8bf085d))) (q (q (w 0x223a708c16502d6 0x148442a4e13889a 0x32a444d4e1590a6 0x3c00a87129c2f) (w 0x16cc3d847138026 0x543844e198f72 0x189a70dc013001e 0x387642f87cf1076)) (q (w 0x1f8443f88430c4d 0x388622486a09c3f 0x388e44b844d10c5 0x293a712c14f0f09) (w 0x113c3c24a4f83be 0x38a62278a6c9c4f 0x38ae0ef86f51615 0x344a716c9490bb9)))) (q (q (q (w 0x1b3a717c1cd040a 0x38a40a78e319be2 0x1ea46a687449c67 0x113c49c8b829c6b) (w 0x53c0ac87369c6f 0x340668087b49c73 0x1e643dc81091379 0x214a71dc81f1146)) (q (w 0x224271ec80f120a 0x2cea71fc81b03be 0x58c39c4e319c62 0x2443d141639c72) (w 0x310440d4e39901e 0x39062da88869883 0x158a721c14f14e5 0x147c51e4c919922))) (q (q (w 0x52c3c64a3d83aa 0x29460ac8a509c8b 0x391e0ad81550ec5 0x1d620e4c15b0391) (w 0x1d9c3b487611b6a 0x4c00787d09c93 0x109442c4015802a 0x109440f4e4b8ece)) (q (w 0x19243128bfe9c9b 0x1de421288a297ff 0x393672687609c9f 0x216a728c45d0f31) (w 0x1e52729c78908ba 0x228a72ac89d08ba 0xf407d4e519ca2 0x392c1d088c29caf)))))))) (q (q (q (q (q (q (q (w 0x392e2468495092e 0x396642580870e8d 0x1d1c72c8231043d 0x38542f14e5990ca) (w 0x103c0714e5b90b6 0x289209ac1350272 0x285438b440f869e 0x39763cf8974944b)) (q (w 0x318a72fc53719ad 0x39860a1813f0122 0x136a268c4d10839 0x46443544db882a) (w 0xdcc2b14e639042 0x399e081813a9ccb 0x207a734c3750901 0x1cfa735c8170b66))) (q (q (w 0x4fc04187470232 0x3c40c14e6d8286 0x16cc4454e6f81de 0x38ec44a4e718b62) (w 0x39ce2da889e9c77 0x1d4a73ac11f087d 0x39e63a88e778b62 0x39ee42b83a30ea1)) (q (w 0x39f64078e351095 0x220c45180470f31 0x11e40f88470fd2 0x39fe40d88ff10c9) (w 0x3a0641081df112d 0x113472884f710d1 0x253a741c8a3088e 0x1e843948bdb0062)))) (q (q (q (w 0x140c18382b911b2 0x39c4739888c8063 0x23662d8889a8f43 0x2222704ce0910b1) (w 0x16d442b4e738b6a 0xe8c6414e8590a2 0x10245e84c838daa 0x33ba743c3070e52)) (q (w 0x212a007c013001e 0x4fc0488e390232 0xc045c64cef8286 0x320664088109d13) (w 0xe1a745cbfb0e2d 0xd72746c55b0986 0xc1c4a7856306e6 0x1e0c08588109d1f))) (q (q (w 0x3a4e08e87169d23 0x87c74ac4cb070d 0x1c34381895f12f6 0x3a661188c5d1d2f) (w 0x1e2a01ac0350355 0x1ca274dca73118a 0x73426a4e9d8812 0x5fc28e41cd834e)) (q (w 0x245e48b821c9d3f 0x35d63a98d751135 0x3a8639b83af0f29 0x21a2751ca0910c9) (w 0x2252752c8610b66 0xcb40214ea78b66 0x1d42056c0ad0166 0x74c674432d9a46))))) (q (q (q (q (w 0xdf610a837c99d3 0x2f22580c4731601 0x6646754bc98972 0x2e4625d8b9099d7) (w 0x2f4a0bdc17b0b15 0xbb463f458b8976 0x14ce25d853297a7 0x351263fc1571b8d)) (q (w 0x6146a54d2382ae 0x2ffe0a88bfe9a8b 0x5ea580c59b1601 0x8e465a417b897a) (w 0x53e0a78e36996b 0x32926a5c3a30709 0x113c39b4ca585da 0x8246894dc78e8e))) (q (q (w 0x38de4a08e4a8413 0x2732754c10f0f35 0x54439b4eab88c2 0x20c0a58b828e6f) (w 0x1edc3a888670f2e 0x29e653c87589d5b 0x1cda757c14914e5 0x23d239bca790292)) (q (w 0x39143d64eb1874a 0x2e320b1c1630e92 0x13843134b8d85e6 0x754151462789c6) (w 0x11e02388769c8b 0x1612572cae5159d 0x19e449f82a11696 0x3ace1f18ace9697)))) (q (q (q (w 0x87a75ac33300d1 0xc275bc7bf0996 0xae460c8c47038e 0x3ac61188eb08063) (w 0xadc75cc1090541 0x25764ae8c9a9d77 0x308a5f3cbe705e1 0x129275ec41b1482)) (q (w 0x368a252c0e712ba 0x1dfc5874da38c92 0x196400081a29d7f 0x60bc864b0cde) (w 0x425b84bb196d 0x8840fc8259035e 0x77c4828a4f0546 0x25144fb86690003))) (q (q (w 0x5e608c86410c8a 0xdfa0d7c9070f65 0x57439c407780ee 0x57639b8a790ef6) (w 0x113c65489411955 0x345c3d544b7821e 0x443047379a52 0x5e46da4907910e)) (q (w 0x5fc66d4a798122 0x25be077896e99b7 0x1e92760c5b30dc5 0x5c20e4ce470392) (w 0x3b0e05a80b100da 0x377e10d8ddf0441 0x3b1640581690ec1 0x1e441f5811f0881)))))) (q (q (q (q (q (w 0x1acc200844710c2 0x1dbc157822f1006 0x16cc447882d1112 0x10342c14ec79cd6) (w 0x106424582811d93 0x7247638ec09d97 0x3b063d0802311ca 0x3b04763c5b31179)) (q (w 0x47c6174ec1891a 0x3b3e2d9888e9d9b 0xe42768c4250ec5 0x110c20a8961077a) (w 0x3b4e0498351088a 0x1d2c3d882931a45 0x50a76ac5b30ede 0xe8404885c9116e))) (q (q (w 0x254c17845c9845e 0x1994169495385fa 0x3b5e14987748ccb 0x23da76cc5b31059) (w 0x218414988c51172 0x39ac2d98e190ede 0x3b4c2e488509db7 0x3b6c76a85b30f62)) (q (w 0x39c0118ec11db2 0x3b5634988f68b93 0x125430283ab1c41 0xe9c21280e90932) (w 0x23dc348892d11aa 0x1ec4430829301d6 0x20fc43d88bd0ede 0x123476d85b30fb2)))) (q (q (q (w 0x156a710c0450046 0x24c36c48db91b6 0x1b842e18ed48db3 0x3b56117849911b6) (w 0x17142ad860911ed 0x3b6276dc22f0b82 0x265c4aa4e219c42 0x214276ec44708e2)) (q (w 0x110c19983511686 0x3b6a76fc22f1dba 0xf844a988510742 0x1ec476f84190836) (w 0x17247108ed90b66 0x17260e480231d82 0x16cc37188e51ce1 0x1e922e4c5c91dbf))) (q (q (w 0xfac7384e259c4a 0x8bc7108edd087a 0x172476c85b300ca 0x16cc45e8ec10046) (w 0x1d722e4cedf091a 0xfe419f4e21819e 0x386219fc4330862 0x172676c85c902b6)) (q (w 0x1724760c5b31111 0x4645c28a808b93 0x1dbc4cb88029dbb 0xfac220844708e2) (w 0xb542e1855a9dbf 0x3b8e1f185829dc3 0x1dea713ce27104d 0x3896712816502b6))))) (q (q (q (q (w 0x3b96412815b0f51 0x1ec2773c4710881 0x2092774c82d02b6 0x3bae417882719c2) (w 0x1d4a776c2ad1005 0x21641cc83af0db2 0x24b47418ca9092e 0x30744fe8691112a)) (q (w 0x8bc44188471146 0x3bbe70282a29d07 0x1d4c42c86790db2 0xe641d783a10d12) (w 0x113c087893305a6 0x207c403822f055a 0x132462286ce9de3 0xe441998e2b0866))) (q (q (w 0x111c5e082fd077a 0x1fc03680e30276 0x23846a78d2b0ea6 0x12c444a8e0509ca) (w 0x226c403822f111a 0x4643d08011106a 0x147c6ba4c45903e 0x19140ea89af0a32)) (q (w 0x35d63a98d4d1a62 0x19144d786b71d19 0x38ae1d08db50122 0x22c43528bc11b19) (w 0x31141a98d750126 0x216477887990f42 0x8bc40f8e831c56 0x226c4468807106a)))) (q (q (q (w 0x38140368dfc988b 0xa8c03f875303aa 0x22dc33c88ff1a9a 0x311415382d30d12) (w 0x1ee408c8e2b10b2 0x8bc4348ef10f32 0x20d444d8807103e 0x34ba622c5c9111a)) (q (w 0x38143dc83a10122 0xccc1a8835510b2 0x8bc3d08c45141e 0x172441a889b100e) (w 0x35d647287a0988b 0x17246228d8d8e2e 0x98e13182d0988b 0xbc449f8347156d))) (q (q (w 0xf641f182fd0862 0x2fda55bc4190836 0x2adc0738a57189e 0x21a440f87b90232) (w 0xaac1548626956f 0x189e4d782d30ab6 0x24fc5eccbd90831 0x32a45fb86d501ce)) (q (w 0x189c3224dfd8742 0x2162313c8b70d12 0x1743dc8ab71bfa 0x311408188690f42) (w 0x2aea6fec5c91136 0x1d4c42c8a151162 0x38141178d311c56 0x174032888d100e))))))) (q (q (q (q (q (q (w 0x12c427287b9103e 0x37f422688a30f42 0x226c41a8c4510d2 0x34944634abb8b92) (w 0xe64178862707c6 0x146450a88b10a7a 0x19444188470fd2 0x231e40f806300ba)) (q (w 0x21641d086271b69 0x211c3f4822f118e 0x1ee4434881f1106 0x228c3d08abb100e) (w 0x37f4224844b089a 0x20d4622888d10d2 0x390a313c5c91136 0x1a241f588b71a4a))) (q (q (w 0x226c11782d30f42 0x1ee44038799055a 0x20d440f8627023e 0x17246c68c450b92) (w 0x231e0ad87b88c4f 0x17262e488350c4e 0x2412313c0671869 0x1f6c1784abb845a)) (q (w 0x30d61578bec8fb7 0x1fc43ed4c45889a 0x29e442887f19196 0x223c27288871c32) (w 0x39ac2d9882d188a 0x15a42e480231b1b 0x1b826fec4b10f42 0x368e24a8edd1b46)))) (q (q (q (w 0x2fd420b89150fb5 0x166c5d18e5f0af6 0x111c22789eb0f22 0x38ac45e8da29c57) (w 0x20b4622888f1c32 0x1e842468e6b0b66 0x1cd245ec5c91bfa 0x2aba55dc7711576)) (q (w 0x5fc0c9818113d2 0xdcc5134da38306 0x37f61ae838f05d6 0x22f4715c5b310c1) (w 0x27a41038e5e917b 0x35ce2f68d729d07 0x1cfa6cbca9d1b2d 0xfac2204e8d8746))) (q (q (w 0x223a76ec8bd0f42 0x39ac2d9882d186a 0x3b7676e84471de3 0x20b2779c2231839) (w 0x1e8476e85b31dbe 0x232c1c74edd917a 0x20dc22e87849dbf 0x3bde13682c89deb)) (q (w 0x3be606a80d70b0d 0x12c42b48d8d0b91 0x36363d08e2b0046 0x16cc7788e1310c1) (w 0x192409f8e189c27 0x39c76384950dc2 0x19421e84470832 0x12341f58c070302))))) (q (q (q (q (w 0x12c46c68ef90206 0x10f26c6cedd0f42 0x14dc29c83eb1d96 0x194031811f0a32) (w 0x172476e848d1b46 0x19645e87a11b1a 0x19406780d70831 0x1b62032c1c91dba)) (q (w 0x12c458740d78786 0x1104222847106aa 0x36363bf8480917b 0x270a6adc3c31ab5) (w 0xd4c49149c3848a 0x367c44a81d51146 0x20c1168d4f122e 0x56c44188470aa2))) (q (q (w 0x228a491c7b90232 0xbf422682f109ca 0xe5455b84b1068e 0xf0c04980d70726) (w 0x1ee40ad89230ea6 0x248e40f88690ad2 0x56c11683a31d6d 0x9645914ab78122)) (q (w 0x293c21a81f90452 0x381419c89050546 0x207c08c8883112a 0x364a12cc8070122) (w 0x2aaa591c945055e 0x75426585190666 0x353e048821d043e 0x88c4c68be515c9)))) (q (q (q (w 0x2c8c4518dd71a9e 0x2adc3a982590a0a 0x19144a2897f0cd2 0x248c42c8db50c82) (w 0x1544434881f0232 0x1ee40ad888d0b92 0x1944038717106a 0x2aaa12cc7a10ad2)) (q (w 0x18cc3cc84cb0212 0x21645258091117a 0xd4407384b11c0a 0x283c522833306aa) (w 0x207c446880707d6 0x1ee40ad87a104b2 0x35d40328717106a 0x201e0778a4484b3))) (q (q (w 0x293245ec9d719b9 0x7b2491c34f174a 0x292e2b185190d8a 0xe52526c59b1dc5) (w 0x165c51d4ab780c2 0x4941f1841895cb 0x25de128897699bb 0xf9650683e50831)) (q (w 0xf526a7c34b0879 0x28542214a85950a 0x60c60c4d7586a2 0x2af61838abd1796) (w 0x203a5e5cd4f06b5 0x353e3d487891d76 0xc046ebc30509b1 0x10f2763c4ef1d6f)))))) (q (q (q (q (q (w 0x375a765c35b06aa 0xf8c3944edd8656 0xecc58081249dc7 0x183c17843b3877e) (w 0x10de21b83909de3 0x1dfc58788011521 0x33ce6798a3a9df3 0xd6a758c0871d61)) (q (w 0x1dca77dc2ef07ce 0x336a77ec74f02ce 0x282266dc1830322 0x308c4524eff8582) (w 0x10de21b84169e03 0x206440d8eff1041 0x2cdc7594eff8f06 0x10343948a3a9e07))) (q (q (w 0xc9420b4f05880e 0x3c2650c8efa9e0f 0x1e0a066c0cd01c5 0x21aa071c76102be) (w 0x3c2e44b885b1956 0xd5a754cea910d5 0x2764151435786e2 0x3a8e751886293b3)) (q (w 0x258c4bf8f0b0862 0x1b040db864e9e1b 0x307455981f1097a 0xb442f083f907be) (w 0xbc016841a87bf 0x218c6da8852805f 0x2bac34481df116e 0x1484599464f85a6)))) (q (q (q (w 0x20bc41288370d83 0x2cce4188785104e 0x1ecc3bd86c10f69 0xf7a360c7ab0f52) (w 0x4642184f0f8196 0x21642d988509e23 0x23143648f109e27 0xf6470c8ea51e2b)) (q (w 0x13e4277841701ce 0x299457783271896 0x129c2238147093a 0x200a78bc475139a) (w 0x32947344f19855e 0x3c7640187669e37 0x1e943dc8f190eb1 0x34cc3a24f198f5a))) (q (q (w 0x21343d488531096 0x3b96772884c9a67 0x3c7e438815b105d 0x1d12790c15b104d) (w 0x3c8e426882502d6 0x95c792c0c30cdd 0x231415081b70466 0x19243068c1d05a2)) (q (w 0xabc72d87310d26 0x215442588250232 0x2822793c7a9109e 0x1eb41578b0b1292) (w 0x21cc42e88711a3a 0x3c843d54f299052 0x3cae78f87b29e43 0x1bba599caef1665))))) (q (q (q (q (w 0x1e2a796c3391a52 0x1e92797c7ab029a 0x5263c287630292 0x1bbc798c1df0045) (w 0x3cd60a987569e67 0x3cde08782b70ddd 0x5a43bc4f398672 0x20c41d0849a9e77)) (q (w 0x14a4250449b8d66 0x6dc3f0887f07f2 0x305c5048dc50bc6 0x1f9a1fcc2af1566) (w 0xfe44188a090a42 0x32ac19c842f0936 0x26ec49f86e10d26 0x125436b89630daa))) (q (q (w 0x209c1578ea287f3 0x2efe5df872e8937 0x3a8e432849b0742 0x3c9e42d8ee51e4d) (w 0xfe45858c450f49 0x125436a893f0672 0xa8c06283de9e7b 0x4644628f11055e)) (q (w 0x3cf43d987dd105e 0x1924306893f12c6 0x1b8436a86d70d26 0x2efc50443df892a) (w 0xabc0ad87b50742 0x2c2c4a08492977f 0x2efc41887a50742 0x3a8c1ef8f2b0672)))) (q (q (q (w 0x36643da43df891a 0x1f9c655494190ca 0x1f9e4dd893f0672 0x1e0c77f89491675) (w 0x12224a4c8211032 0x2fc425783790efe 0x77c1578dda9677 0x2efe43188270e8e)) (q (w 0x272c34485891695 0x1d9a6ccc2b7182e 0x339a77fc8590526 0x175c2c484ed15c2) (w 0x36641448eff0ba6 0x1e246fa8825029a 0x2b8642d884b0f52 0x36fa6ccc1df1e59))) (q (q (w 0x53468d8db5048a 0x36643d987930122 0x36fe01182af1a52 0x3bfe2238c9515c2) (w 0xadc795cd990045 0x2b8477f882f0f0a 0x346277fc447192a 0x345c04889bd128e)) (q (w 0x209c3c5814d0046 0x2b8477f87ab10c6 0x3caa77fc447192a 0x20dc2238897132a) (w 0x111c5708eff10d6 0xa5c6764ae1992a 0x13ec2bd82050ba6 0x289c28a85190ac6))))))))) (q (q (q (q (q (q (q (q (w 0x127456a8371136e 0x2b3c2038c8b0912 0x2b8664a8ae11676 0x1bbc6ed81190e71) (w 0x3bfe0ef8339055e 0x1e9447f86c91615 0x193a77fc3391dfe 0x1d3408c82af045a)) (q (w 0x316c77f87b3105e 0x22e4626464f977e 0x5b43a280231c6a 0x20945778935028e) (w 0x4325dfc85b1096 0x1a2c70c89630d02 0x38d61578739189a 0x25144acc9591691))) (q (q (w 0x38d408c8db50c82 0x144c0344e35855e 0xa045f187c70b0e 0xf6420c84170066) (w 0x25fc5858f110666 0x38d43d28db50c82 0x2f8a289c8e517c2 0x1a2c20d89630d02)) (q (w 0xabc63f8c4d01ce 0x144c3d588270e8e 0x273422380230132 0x4cc0b6814708ea) (w 0x1c82289caef126a 0x8f4140819715ae 0x27bc5f189a30a76 0xf6420c84170066)))) (q (q (q (w 0x1ccc320897f1e22 0x21ac3dd87550232 0x2f842238bbf0a26 0x51c23a89cd025e) (w 0x3c5c577893502da 0x367a289cae108f2 0xbb42404681988a 0x1fac217472185d6)) (q (w 0xce40ef8d9d0a1e 0x1fae4dd893f0cf2 0x1fac43888410d01 0x1a2c4b185e1097a) (w 0xabc2b48c1d0d12 0x21c64184968d03 0x166457147eb8746 0x157c1028df68b33))) (q (q (w 0x12041bc85190ac6 0x268e39084071002 0x20943a2822d1a65 0x144c01189090c9e) (w 0x2fb442c464f888e 0x1b246554ae1909a 0x1eb462287b89617 0x21c45918640977f)) (q (w 0x2efc5708a791b6a 0x2b8601182af0ad2 0x2efe25f84470e3a 0xdd42408b3715c1) (w 0x144c22384bf177e 0x8c3408d1495c3 0x88c11d823916b2 0xdd41bc8563144e))))) (q (q (q (q (w 0x2b84258877f0902 0x144c3908551088e 0x37e447f464f8c9e 0x3c443678b1f0c92) (w 0x77c6bd46818232 0x158c570c2230046 0x1dfc240837506f2 0x2fb44348bb10962)) (q (w 0x21743d588631096 0x144c22382af0c9e 0x2efe6da80228c9f 0x32ac622c6cf0c92) (w 0x20bc699c1191907 0x193c41388250f4a 0x7243d6464f888e 0x46419c8f329af7))) (q (q (w 0x3b946bd84471e3e 0x37de15785130c9e 0x37dc28981c91051 0x3c8442e4df78c9e) (w 0x144c3278df71c6b 0x12bc1bc8d8c8c9f 0x324436b4d8d97e2 0xe8c3de84970446)) (q (w 0xabc3d687a90e72 0x1034306842a9923 0x178c2408731080e 0x10ae223851f06f2) (w 0x1a24345867912b1 0x158c1118c1d12b3 0x3c6c64881190856 0x31ca648c2af088e)))) (q (q (q (w 0x15942b184fb0a76 0x174c1448c169bef 0x1204370840d0d26 0x37dc1cc8375092e) (w 0x1eb478c8b59195e 0x36d2648cc91088e 0x37de0118689116e 0x2b3a77fc223183a)) (q (w 0x3c662408f17880e 0x3c4c77f856306ea 0x367a78fc5130e42 0x8c426884f1072) (w 0x367e2a882231dfe 0xa24150891b182d 0x10342c185d3048a 0x158c1ba8481080e))) (q (q (w 0x10ac78f85b91b3e 0x36342b48c910232 0x10ae15785130c9e 0x34fa48dc5131af6) (w 0x144c215891b02b6 0xe8c49c87328857 0xf644bf8f109237 0x8c6da8acf0c82)) (q (w 0x209439084471923 0x1e94289864f1b1a 0x10ac41481c90856 0x268c567442b8a26) (w 0x193c6c687211e36 0x8e400a49a38a26 0xdd439d4d7b8476 0x2d646bd8f190e77)))))) (q (q (q (q (q (w 0xabc5f688691346 0x10ac42e88271e42 0x193c6c68721088e 0x12ac75f442b8a26) (w 0x1c7459b8e688c9f 0x32ac3648db49347 0xdd41bc8a268d93 0x56c6228f0a9b3f)) (q (w 0x1eec4358119106e 0x3116223887910b6 0x56c6228d8d1921 0x21e43908447106e) (w 0x21ac3dd885b0a26 0xabc72d442b8856 0xf645f34513904a 0x11d423c82af16d6))) (q (q (w 0x1b043da87a50f66 0x311621584470f52 0x19bc20682550b5d 0x91406583d90b06) (w 0xa8c1508f1103b6 0x1a4c306893f121e 0x144c15787310e4e 0x2154429882510b2)) (q (w 0x4642b48447109e 0x16be0a9873483b7 0x111c6df490f82ae 0x39a604880229923) (w 0xc0420d80e7028a 0xf64786864115de 0x324423a847917ce 0x4642158447055e)))) (q (q (q (w 0x27c44fa8022828b 0x20bc2908cab0d96 0x4640ed81451062 0x5162158447188a) (w 0x76e15087110bc1 0xabc388ced91069 0x24fc306872703b6 0x386408c8f110d9e)) (q (w 0x12c43bf8b0f07b2 0x2ce20a2c447028a 0x1a4c3d5876902a6 0x209c24d88690e62) (w 0x5162158447028a 0xe0a59cc5691e4d 0x1c9c20b897b05e6 0xe845b58a0907b2))) (q (q (w 0x16f42e08af6988b 0x1ee429083a10b7b 0x385a648c7b30f6a 0x2c8c0ad8bed0dae) (w 0x2ce479483df1922 0x2ce62238569055e 0xe8429085bd07bd 0x20a44188835105e)) (q (w 0x15a42238b39104a 0x26bc2e089e487bf 0x21a44318ea30e5a 0x217442588650936) (w 0x10ac223814507be 0xf7e1ec8aec828b 0x305a2dec3cd094d 0x1a4c0a68ce70b7e))))) (q (q (q (q (w 0xf642c286cf197e 0x2cec5678791105a 0x5142d98447192a 0x2dc428f83de8b7f) (w 0xabc5f88a6907bf 0x2bb622388311112 0x111c5f883df17cd 0x39c6a488c487bf)) (q (w 0x24fc21883d90832 0x163c39887270c92 0x4643ec883f10f6 0x32fc08c8959105a) (w 0x111c1ef8aef0622 0x16fc23a847915da 0xf7e21581450b66 0x106c0cc8283155d))) (q (q (w 0x12bc180854f17be 0x20b45778aed97e2 0x16fc23c83df055e 0xf7e21581450b66) (w 0x54c33f860b1189 0x39c12287770542 0x16fe08c84190b06 0x307446281b71e49)) (q (w 0x54c3bb4b39982e 0xa8412e8b3916e3 0x3c4436786490c1a 0x15a42c485bf07b2) (w 0xabc08c89591106 0x183457e45bf888e 0x16fc2f087310e4e 0xabc223851f0a5a)))) (q (q (q (w 0x2dc446245bf8232 0x10c41ec841901ce 0x1cc43938649127e 0x1ee408c85bf0bc6) (w 0xf7c44d8835055e 0xf7e0a2842b088e 0x16cc4378ee91c25 0x56c36b8ca88b7f)) (q (w 0x226c41a87b91646 0x36342df887710b2 0x514215844707be 0x83c0588e5887bf) (w 0x257c1ac80610046 0x2344398832f0656 0xc040ce85e30a9e 0x2f7c28f837906fa))) (q (q (w 0x21845f88ef91522 0x111c157890d0b66 0x5141ef882710d2 0x9dc2e741458856) (w 0x129a197c47508f2 0xcac60b8359828e 0x7d459c437d8512 0x4ac6a782a304b6)) (q (w 0x192431e860d0252 0x144c3c48731029a 0xabc69486c1109e 0x2ccc15789591b7e) (w 0x111c64a8b3b1a52 0x134a0fac42b0ad2 0x2f9c27983010af6 0x96e23c832f15de))))))) (q (q (q (q (q (q (w 0x5140fa832f88ea 0xf7e1908bc883eb 0x3c341518f0f0541 0x32a437086d70c1a) (w 0x1afa269cca9124e 0x10bc24b85bf873e 0x1a24348893f125a 0x2acc0db84a0921b)) (q (w 0xffc4868c17183a 0x149c294833907f2 0x16fa250c5e30bc2 0x10bc24b83f70736) (w 0x1c9c397893f125a 0xfe619c83f90942 0x124c4f281bb07bd 0xe8436a87031422))) (q (q (w 0x20bc41485210fce 0xad43e288251062 0xa820ddc2af0566 0x23141fc860d0186) (w 0x2c8c0ad86cf0c82 0x21fc3da89410232 0x311441885690fc2 0x56c4ac84d287bf)) (q (w 0x224441787b30232 0xf7e1ef85690fba 0x36340dd8f291e4e 0x15a422384bf03ea) (w 0x6ee0a285b90856 0x3c420fac57b1521 0x28ec1ec858919ca 0x111c64a86c1159e)))) (q (q (q (w 0xa844e18f1087f3 0x1c9c08c860d127e 0x124e28987a90e62 0x24fc306872703b5) (w 0x250408c81db8d9e 0x30a466044a18f6a 0x2dac25044d38832 0x4640ed8f108943)) (q (w 0x134c1ec84a10f66 0x12c41fc8aef0926 0x5140dd842b088e 0xf642c48ce683b7) (w 0x32543c48acf1476 0x174c1be85ce87f3 0xc941ac88c486fb 0xf6420c841701ce))) (q (q (w 0x1c9c324893f1e22 0xd662c485e10e62 0x25641fc8aef06fa 0x111c41287a90232) (w 0xfe60a281bb0856 0x34a45678b611475 0x1ce2249c447192a 0x4640b687b51ace)) (q (w 0x1a3c4ac84a7135e 0x173c1be84dd0656 0xa2461884a686fb 0x128620b8cc1064a) (w 0x15ec21783331521 0x1c9c49f84a107b2 0x111c1be85890bc2 0x51c78a437d95de))))) (q (q (q (q (w 0x39c1ec84a1894e 0x144e62589ef0656 0x1e9428983590b9d 0xfe42498aef06fa) (w 0x6ec215844703b6 0x38b465541db828a 0xc9425043598a42 0x30b420c841701ce)) (q (w 0x264034437d8f4a 0xdf449f8b5c87f3 0x20bc5b683d90862 0x173c2eb858906b2) (w 0x46423c8aef0a26 0x209441887a50f0a 0x111c0ed82af056e 0x76e0dd81450856))) (q (q (w 0x231424a80f50ecd 0x256432086d7182e 0x3b9415781191646 0x111c42688250f52) (w 0x16e41ef8f2886b3 0xdc40fa8ace86fb 0xdf4390840d0902 0x5140dd81db06b2)) (q (w 0x51451d84470856 0x10ac0ed87210376 0x1b547238ca883eb 0x111c1ec8f11127e) (w 0x10ac4188721159e 0x7d415787a51052 0x6ee0dd81db06b2 0x19040edc9451b25)))) (q (q (q (w 0xdd41bd80b683eb 0xdf664b87b486b3 0x30741efc22f0045 0x9d420b4493828e) (w 0x144e203840d0943 0x124e39886930925 0x111c59d8c8b0936 0x144c12d882710ca)) (q (w 0x96e0dd81450856 0x1cbc4968f211951 0x96c42e8d8d0936 0x10ac432884b088e) (w 0x124c2f0425b8376 0x28ec57285891916 0x10ac4328447192a 0x6ec12d8827055e))) (q (q (w 0x130c32a4493828a 0x307458985138d12 0x1d1c0428237074a 0x149e0a3816d0f56) (w 0x8dc2c48b63059d 0x33f43a385cf0512 0x149c2538c9b0656 0x111c249847515de)) (q (w 0x10ac432884b028a 0x96c4308827055e 0x331c6d041458376 0x305c24d82350466) (w 0x1a4c3068963183a 0x217c24b86e10dae 0x3c8441382af10ca 0x101c400848106f2)))))) (q (q (q (q (q (w 0x96c2b48447159e 0x51442e83a10e42 0x10ac0dd88651096 0x1bbc7408022828b) (w 0x3aa44ca88970672 0x216c43584471676 0x54c78a41bb828a 0x106c07387790f76)) (q (w 0x2bbc5f3830107b2 0x111c0dd847508f2 0x32a20ddc14510d6 0xce45d986d51e76) (w 0x6ec43c8d8d112e 0x20dc435885b088e 0x6ee2158145113a 0x51c12dc6810045))) (q (q (w 0xf642038c8b0f76 0x111c64a8995159e 0x5140dd883710d6 0x223c2d988a28927) (w 0x1d5411b8d108937 0x3442293c14702da 0x326c3aa823702ae 0x11d43dd8527094e)) (q (w 0x20dc435885b0926 0x6ec447842b113a 0x2b7c3dd4493828a 0x21e456783a107b2) (w 0x21ac22384930e42 0x51444e883710b6 0x3cd20a2c1bb0856 0x2edc3d941bb829a)))) (q (q (q (w 0x212c1d088648857 0x149e0ea8d308927 0x1eb2294c33914d5 0x27622dfc85d1b6a) (w 0xab40af829303be 0x37d43c4876710a6 0x1e62340c82510b2 0x1b064cb82ad0b66)) (q (w 0xcc2340c6810045 0x36ac27783010152 0x21a465588948153 0x27dc33489070b66) (w 0x1904322894512fe 0x345c01180911a32 0x5bc34080a91c32 0x111c49a8147139a))) (q (q (w 0x11ec4a884730ad2 0x3c543d440a9828a 0xab469e472f9096 0x1dec3d287b50d26) (w 0x34a42188f150d9e 0x21941498c5e8fbb 0x21a43b488270f56 0x39c39780230fba)) (q (w 0x2f9c18083d90836 0x1f9e75388868fbb 0x345c3f38c831d49 0x1f763ee8f131c32) (w 0x1f740a385bd02b9 0x11cc23b84470152 0x2a60a2847b12a2 0x77c08782ad0ddd))))) (q (q (q (q (w 0x16f6438878d1a3a 0x20bc3c284b71061 0xab44018768896f 0x20a42de80228fbb) (w 0x392407b81288b7b 0x192431e82ad05a2 0x2a043678c7d0d26 0x157a07bcd290862)) (q (w 0x120c26685e706ea 0xa0452685870b06 0x20ba140c419082e 0xf6407b87a514f2) (w 0x12fc2b480230502 0x389422386810b7a 0xa0207bc4470b7a 0x2b844c68483080e))) (q (q (w 0xab468b891b0e8e 0x217443187ab02ca 0x3dc42588270f16 0xdd43ed40f7888e) (w 0x12c4272848305d6 0x3de054814501ee 0x21643c482ad1e39 0x1dc2140c84d104a)) (q (w 0x32ac3c988951dda 0x12dc72586d5127e 0x1eb225bcd290b7a 0x3894414878d029a) (w 0x16f425b82808b7b 0xe841ef89328503 0x209c3c5885d10ca 0x111c07b82811096)))) (q (q (q (w 0x3b1c78940f78152 0x3b1c5e042819782 0x18f653c8022896f 0x38643f381190d91) (w 0xa042238023096e 0x21ba140c14501ee 0x72443b85b3096e 0x3dc05481450502)) (q (w 0x16cc25b88608503 0x3dc0a2828110d2 0x2f047448d208503 0x111c42688710f5a) (w 0x1cbc7448bc0896f 0x3c442154681888e 0xf6425b86811c6e 0x51423f847d17ce))) (q (q (w 0x22b4444442b888e 0xbcc45785b310de 0x39c365841b0d6e 0x46419c8d211956) (w 0x10ac7898e190fce 0x34fc3d6442b888e 0x10ac23fc1c91052 0x3de14080f70152)) (q (w 0x1a4c4d783df1dc1 0xe8465486e10db6 0x209c42e88651e42 0xa0407b884b10d2) (w 0x226a054c4470152 0x1f743c540f79d82 0x106c0738f148503 0x2f9c180842b87b2)))))))) (q (q (q (q (q (q (q (w 0xde427282f104e2 0x5142238bf1095e 0x37419a83fa896f 0x18e421884330252) (w 0xb44344868b127e 0x1e444cb876f0526 0xfea340c5b310f6 0xcd431c812901ba)) (q (w 0x39c74d8a570c82 0xab412d83d90832 0x1a0444187770f32 0xf6456783110ad2) (w 0x1c4478986c104b6 0x111c69484b71c32 0x14dc5f240dd8152 0x1a062d9886e87f7))) (q (q (w 0x37423d8877096e 0x120a06ec0a9028a 0x2fc4257837909ca 0x71c4708d26896f) (w 0xc0429f8bdf11a2 0x1b260a28bf1095e 0x1cbe180830517bd 0x21744a88e2b095e)) (q (w 0x2a40a280dd10d2 0x1f6e1758c3881bb 0xa064348281104d 0x1c4470c86c104b5) (w 0x1f6c56783d90502 0x2a40a28447096e 0x2f0212dc0dd091a 0xa060a284af0e5e)))) (q (q (q (w 0x14dc5fa8be30855 0xc0e07883028857 0x1724032842b10d1 0xa0470c8bc10606) (w 0x2a40a2844704b6 0xc9446840dd81ba 0x12dc25389510656 0x2544340887684b7)) (q (w 0x129c64d815c8503 0x96c14082ed0fb6 0x3740a380a9028a 0x2f04364868084b7) (w 0x51412d847b10ee 0x2a606e81c90152 0x254406ec4f311b9 0x96e2ca85cf12d6))) (q (q (w 0x2fec1ac83f90321 0x82c48c837b02e2 0x120c61f826d0592 0xd5c25083ef080e) (w 0x48c2ca85cf12d6 0xa060a280a904b6 0x1eac3d48d990f65 0x82c53d8c5b1a36)) (q (w 0xa9c16481710046 0x914134837506f6 0x13942c08483187e 0x25ac22382810962) (w 0x96c3ed859503a2 0x96c2de81450152 0x2f02134c1450152 0x173c4b5826901ba))))) (q (q (q (q (w 0x3760a280a90b2a 0x2d7a134c59515e1 0x1dec3d286cf055a 0xa066948f150862) (w 0x1eac1568b7914e5 0x51c14088270f16 0xcac62584a701ce 0x16542e7844712a2)) (q (w 0x2bfa140c96b0512 0x1f6c61f880104da 0xf644b585950502 0x37a40114281880e) (w 0xa042a98bc086af 0x25ac06e826913de 0x51405485950b9e 0x2fe45fa82f08153))) (q (q (w 0x12dc6cf40dd8a6e 0x23ec41841458fb6 0xa06149835684d3 0x1e8a1abc10f1695) (w 0x2984344893f14da 0x1d840718293088e 0x20843c1881f1016 0xd66054880f1032)) (q (w 0x6ec3ac815f0ef5 0x2a473541498292 0x20420ddc3591676 0x6ee0dd83598152) (w 0x16242e9828914c1 0x24fc34987270bc2 0xce4160842f0d9e 0x206441087831016)))) (q (q (q (w 0x2b3c1ec8811101e 0x322c0a389cd0e3a 0x6ec22380a91e06 0x1e8a1bdcc95090a) (w 0xfe6407880b1292 0xfe2215c8bf11ed 0xdee1bd80a9088e 0x20421fcc93b1a79)) (q (w 0x174a1bdc0a906f6 0x1cec2bd86c51a0e 0xde456788010a2a 0xdec59d8f170912) (w 0x28ea250c1bb192a 0x12241bc84a111e6 0x2cec5678f171002 0x6ee64a81bb06f6))) (q (q (w 0x1cfc40983390fd5 0xdee40788190046 0x50458880eb0225 0x1a4c32482d519de) (w 0xa4c15d84950dc2 0x1d8440f8bed1c9a 0x202c3d18e391026 0x12863e08815101a)) (q (w 0x2bba364c4071d91 0x2c2c0a0471d96f6 0x8e411d8c708e5f 0x8c22384a08fbb) (w 0x2a40dd871d1042 0x12860dd871d1346 0x106420d83d916e9 0x2a425088108fd7)))))) (q (q (q (q (q (w 0x200e76288128943 0x6ec25080a90e3a 0x1c760548e6b0943 0x1fac14480e71a45) (w 0x1e8c71c85d70e7e 0x273425384f902da 0x22be407844715de 0xdec57a87dd0e75)) (q (w 0x120440987a302b6 0x202c0118339115e 0x2a4223880f1032 0x1284258877f0376) (w 0x5cc09a437b8e3a 0x2a41bd8810826b 0x1774273817a86f7 0x26bc4f887270a52))) (q (q (w 0x10bc15f86cb127e 0x5ee290833916d6 0x128623a847917cd 0x1c0c39385c713c9) (w 0x148437b89bb125a 0x193c29444e78742 0xf64250881309ce 0x202c40d881f02f6)) (q (w 0x111c40788191042 0x2a40dd837b097e 0x214c70a850a82f7 0x3b146ee44a190b6) (w 0x206c40980230a42 0x203c40c88211016 0xfe61fc8a0889cf 0x139a172c22f05c9)))) (q (q (q (w 0x2a4223817b065e 0x2a4408837b0376 0x139e0548e6b02f7 0x174c2e782791895) (w 0x1c9c2ee85890b02 0x134c1ec842f127e 0x14a2269c44715de 0x25ec4dd88ad098e)) (q (w 0x1e8c0ad8ca90daa 0x206419c84471016 0x204c410881b101e 0x205c19c852109a6) (w 0x203c40c88211036 0xdec0dd80a90962 0x5ee1ac84e702f6 0x2a40bd8d8d1cd5))) (q (q (w 0x134e5f08e6a86f7 0x134c7358aed02f5 0x5ec0dd847915de 0x8721bdc37b0152) (w 0x55c4ce44d398b6 0x5b429d89c889cf 0x24d40868bd30bae 0x139a2e3c9cd09f2)) (q (w 0x244c39f828901ce 0x3ad2273cc9b19fa 0x9f463887eb03d6 0x3a6426e85d715ae) (w 0x5b439f8099074a 0x139c253812f0266 0x202c2e3881b045e 0x2d6423c8475088e))))) (q (q (q (q (w 0xc0c3e18817101e 0x8c71c87a315de 0x23940dd832f02f6 0x28ea04cc0a906f6) (w 0x28ea097cacf0af6 0x1c842408133881a 0xcbe5ac8c708377 0x1cec2af86c509f6)) (q (w 0x12041ba837906e2 0x1c841bd80a91e2e 0x11d60bd80991b1a 0x56c10e896d1951) (w 0x146c3d18e3903aa 0x8bc4078447025e 0x4be405881b0046 0x11e61178e390439))) (q (q (w 0x6ec1bc8371025d 0xdec054881308ea 0x2640bd8d8d0e42 0x38e4719409986b2) (w 0x290a097c80f0f46 0x724468881b09ba 0x2fc41808be10a3e 0x2a45e0880f088e)) (q (w 0x18ec417417b8132 0x8dc4ce41bb8f0a 0x18bc3464359810a 0xb9626f82e486f7) (w 0x1eca23ac8c710ed 0x33b472e4481993a 0x146e7638e6a89cf 0x2f9c01183d90855)))) (q (q (q (w 0x38c3b082931cd6 0x206440f880b0672 0x254428d881b101e 0x10ae223847708e6) (w 0x204c097c12f0045 0x204404c87830856 0x192215c0a91032 0x204c40f83031d8e)) (q (w 0x1d8476282808a37 0x202c40f851b1036 0x10ac23d8bc11026 0x2640548447101e) (w 0x51c1538e0e8503 0x88c3d18c4b1c72 0xfec610893501ba 0xa4c3b040dd8046))) (q (q (w 0x50445b868905aa 0x1e8c71c814d0216 0x254406e881b045e 0x204404c847708e6) (w 0x8c3c1881f1016 0x206a06ec0a90502 0x3c5c241814505ca 0x1f6c25b8165102e)) (q (w 0x111c01180dd1026 0x207c40782810132 0x37605487831016 0x11ec409817b1cd5) (w 0x2a4140809901ba 0x1e0c097881081bb 0x96c40c80a91026 0x4be054809901ba))))))) (q (q (q (w 0x312c258827912e9 0x2f044b585cf09e6 0x26406e8595025e 0x1e8c71c899c825f) (w 0x38c40d80e7045e 0x173c14484f91896 0x202c2ca895112d6 0x38e40ea89d481c7)) (q (w 0xdc439d85190446 0x120c15385ed1476 0x12dc0b28f17187e 0x1e0c07188130fb6) (w 0x8c054880b0b2a 0x38e04c80dd025e 0x382c5e084fd065d 0x2a409780e30b2a))) (q (q (w 0x3204cc09901ba 0x2a604c8acf1e2e 0x1ee206ecbdb15dd 0x2f145674047808e) (w 0x111c43a83d9093e 0x42c5368e29086a 0x38e43388570672 0x1b3c3248e691705)) (q (w 0x215c433814d01c6 0x17cc1368c6e81c7 0xbc42d081d10ba6 0x2a2097c5430a8a) (w 0x301460181459432 0x17b893e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(4,14794586003383372562438),(6,73148498570860252624437448),(7,98967590600871),(9,98967590600843),(10,981883686357368922),(11,657604719695413264),(14,139104395567134),(17,46),(21,16711737481),(23,1171591),(24,9150675063626660593871),(25,1720455),(26,126457193234599),(35,76171477229674284435521568),(39,827043686533867342118183862342),(50,1117019160418656353),(59,71334740861516989502693515),(62,9334975834338937225364),(64,673463562802440916150167601159),(76,133605495619790),(77,4612203982417885093917),(84,1035949424961503432),(86,53198934889708114599313542),(91,8597119583838905966732),(92,134705007132872),(93,309514329630138465305336471574),(95,111610900471954),(100,1094504467595583690),(102,116562393989269),(104,133606300934298),(107,1085496716705276043),(108,133055068405939),(110,8929264586899236536477),(112,1139543210836074669),(113,4908912642395833258546532519763997),(123,136355549855856),(134,1121528814205796553),(137,122407096840658888262115334),(145,14631010459),(146,123709286916303),(150,940939013525403965817992208413),(151,626472924439983059257595068530),(153,9187559539076595622088),(154,554653963754907267075149004940),(162,1035951624186085576),(164,1277985),(167,3579078221848289452046),(174,10470162465),(176,1121528812326559913),(177,123155772473377),(188,5821333838919515698717910129434638),(189,76171514204273961439199438),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(205,194621209362531),(209,1324114368224616454),(213,126455112851590),(215,1360215733547810830),(221,4746470112355399432226868566417422),(222,16616688727486171559200521059907477510),(225,1139543212648267957),(228,794657),(230,127008761061545),(231,309514329630138468605683425297),(232,16712106153),(237,1032515439619671655611281924127),(241,8296332496021207130562548075782162),(242,34156139337730741036646417),(243,2150183021712667094620374800023562),(244,10994736881380184383498),(246,11544125578),(250,710651029405472784137509625887),(253,212523165492200682788326650029407069528578917757329434),(260,130304208887976),(264,1139539913509396685),(268,94902890714776554564698127),(288,16107577488),(289,932333644021883019),(293,1378164161628233746),(297,133052988022930),(300,1117019161760940129),(304,1121528814205984944),(305,940931148534630622182609690656),(307,517249969341432039186687935647780430217282),(308,1080949679992578107),(309,16443400371),(312,133606435250206),(314,9187577560622601748679),(315,1121524415823773900),(333,16644513965),(348,127558852821199),(372,14794739153262386675778),(381,1468229558448218118),(385,1646727),(386,1622183),(388,114363102011527),(389,127008761307271),(404,1121528813870252208),(406,8929151952371149299727),(413,15503794326),(414,7343049349592778218679346689310730),(415,470970237928200221631537325737655631298570),(416,12175328519691929477130),(422,127558852821063),(427,1022612225890252600466699935773),(428,279798327561762279809043578897),(429,8634067138824709456076),(430,8634058125577939419334),(436,9335137998015349260457),(445,2629913),(446,1080992561818869790),(449,12322906976431257542726),(473,9335147004664445804751),(494,136905574113449),(495,7583834161),(498,113813144912019),(508,309519165923766780676683456544),(509,1139543212648112304),(512,4612122915974116933661),(519,1058470171944542346),(528,12987052816778052313120),(531,297135835857880420980431011864),(539,8154447283261118398606),(540,133055739748507),(541,123709286899872),(559,2515266406971510306941989988876316),(570,1117015860943790113),(572,91281499948405366939050026),(575,1835041),(576,1053962164874338334),(578,1135030266232520860),(579,12987016787981636993041),(584,127558852616358),(585,8855419053355559501905),(589,138555109982332),(592,896344759624742151614636867626),(594,1013430873176023063),(596,14094557385),(598,123709756711114),(600,15705358563),(601,16242229475),(602,16242262243),(608,13577312604388663779376),(615,139104932921525),(616,1040456322586566806),(617,11142761241211866308650),(621,1040455772897853591),(626,139104530219221),(627,9335174031206992150696),(628,62481017768964913116192491671568973864),(629,13282196222757367775272),(635,1058466873409249419),(640,623996742093032377856596467912),(641,9150666051479267508390),(648,1058466322915647630),(649,11843282629912624226318),(659,423402998674928286149736914961),(660,109412398870107956041179215),(664,13429734148749316948012),(665,307042076882487431396084695084),(666,7383693401798483610300883088785451),(677,76473745650166568704188588),(678,9298244509318241714380),(681,15638012089),(682,111234162421339913628229664),(691,132506252443860),(693,9298280542513911357651),(694,626470808782878213465190285513),(702,623997044361407792359725973648),(706,12765561280206010277917),(709,277331515939561726010775109666),(711,4237577169922119083631047376055497164277121058),(713,19940793260981850140194676532354359330),(716,1121529914053157045),(723,1139545409590984885),(724,9150688575525389566132),(725,1080977169931051089),(727,648554082684100624),(731,213863065600102),(733,13577348638134156230704),(734,15033663521),(735,708169410360348741612343779360),(740,1117024664419352673),(744,16309076115),(757,16712081577),(764,14351864145614343323654),(765,9335151509361906786461),(766,14499438098204019736582),(767,1825580289944514897476308764278790),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,3023169),(773,3514655),(774,3547451),(775,133605361311945),(778,2203913),(779,3318025),(781,91276150149420264703877134),(782,3350797),(784,3481873),(785,3514641),(786,3547409),(787,114363102224523),(788,1765424249612419078),(791,3449113),(792,3547417),(793,14206428078128464511811598),(796,3416349),(797,264946977058585738679398146062),(798,282282671486287056044931940383),(799,133604555956371),(803,139104060145757),(804,3547423),(805,14499591230488700059682),(806,14647165183078376472610),(808,14499591248083033849922),(809,219910379552870),(810,1860030631871299598),(811,3186983),(814,3350823),(815,3186987),(816,3219755),(817,136904768807138),(818,19647258394225192691089440),(820,3481903),(822,34155991687194967395319822),(823,34458075442046894512341010),(826,4427745561524495081490),(828,3383611),(829,32340979549718945017839630),(832,126458870571104),(833,2515266397298923014271456770277404),(834,3350845),(835,80273610948675),(841,3547457),(842,3187015),(843,2028448957264014187361744988487686),(844,215512333041766),(845,14647165200672710262850),(846,222109402808422),(847,14942313105852063088706),(848,15052993570294320398402),(849,3219811),(850,1058459725644046478),(851,1837524727892598790),(852,3187019),(853,3219787),(855,3318091),(857,309514329630174497402702397472),(859,3481935),(860,1139540462124204220),(863,34458075586179676921987090),(864,9150620974240502358075),(865,123709823811791),(866,129206173704365),(867,16712106135),(868,133605495578802),(870,1121528814205984976),(872,9298244509318241714379),(873,80273610948709),(876,1058460275534078091),(878,1053962173465305238),(879,80273610948638),(881,1035908187906162790),(883,91284746525813397331984424),(887,27808651491857247890653210),(888,34156139382775536758947882),(889,32644945066125572801159182),(890,1562807901146923050),(896,1089951383434608754),(899,109416679050661412314103857),(900,1080944184179867760),(903,297140974714950986839901093940),(904,16644882496),(905,810742502202245148),(906,224308426063974),(907,1116972981198831736),(908,1053922586415644778),(909,1090000867430719627),(911,3449209),(913,15503999111),(914,132505044336841),(916,15503868111),(917,11585118278274758623261),(919,264946977058585738679398121486),(921,10551893412126692425745),(923,119857236893723),(925,132505983885488),(926,119860660609139),(942,80273610948632),(959,133605831188693),(960,13892763783),(975,98968060395688),(976,16644980966),(990,309514329630138468605683433504),(991,24181431293125797785845777),(993,80273610948666),(995,80273610948672),(996,11806208973589243494429),(998,927821796849270862),(1000,981864992377716826),(1002,1008886590141939808),(1003,1562766664964194318),(1006,1085466478122246202),(1007,282270278151781429998077952006),(1009,1558361475654434842),(1011,136355147202666),(1015,1135006073687965820),(1016,626472622171603138407065878735),(1020,1094503917571096746),(1021,14020088505352482938909),(1022,309517654212968340240143351840),(1023,309519165923712737481087778833),(1024,121510196502728),(1025,15032860705),(1027,16309248147),(1028,127558852591751),(1106,16309248198),(1107,13429788191944845393964),(1108,7583703057),(1109,9664602161),(1110,12322934001327489499206),(1112,113813011112078),(1113,122408351372412926619615298),(1114,11142049619144025038865),(1115,3383583),(1116,2629919),(1117,1445673074652561430),(1118,1139544860908748956),(1120,1292568831210160160),(1121,1117024664016519257),(1122,10551947470165694996502),(1124,94017909022854),(1125,132505379938511),(1126,1292568830941724704),(1127,1008859099196284955),(1129,3383599),(1130,12986944725439260139551),(1131,1035947767907999771),(1132,136355548913776),(1133,34155991763778153507848224),(1135,1080943081916342302),(1136,139104530219189),(1137,1058466873409683663),(1138,1990803),(1139,13960339591),(1140,139104597278781),(1141,116562259992721),(1142,1053908840372248633),(1143,111526358554691710335696904),(1144,2515288693821595256373964144181282),(1146,309519165923712734181814820878),(1147,11806425149669892284448),(1148,2482463),(1150,792347517355601883927392223264),(1151,10551947470165694996494),(1152,86441775180659589822799886),(1153,9335169527061703000269),(1154,11142315338119512449038),(1156,15033565217),(1157,1013423728900579470),(1159,79169199546399),(1160,1135043461982617785),(1161,14027399318),(1162,8892366588004559020166),(1163,14508844018487257410519054),(1166,309514328670813196232205615135),(1167,995363693812990016),(1168,1139543212648366288),(1169,8670956116774760267930),(1170,19647258394216945615552526),(1172,132506252337312),(1173,309517654212945806846964482062),(1174,3514721),(1175,2892097),(1176,1445708812874547232),(1177,29319845686888028321480733),(1178,132506252288160),(1179,2744623),(1180,1292586425543950368),(1181,3121473),(1182,707150362641645626),(1183,3383643),(1185,2842939),(1186,3416379),(1187,2580767),(1189,1134987379708313724),(1190,139103322103968),(1191,127007553347786),(1192,139103322218696),(1193,9335038906177552965786),(1194,29319845722916825407553568),(1195,19647258430254539801411598),(1197,3023135),(1198,1013424825862111377),(1199,3547439),(1200,139103053766856),(1201,3416445),(1202,74957828291418468139728920),(1203,14315123807345938333762),(1204,990912324880752787),(1205,139104933011640),(1207,1794195),(1208,1139543212446843085),(1209,16644980800),(1210,1139547611231699122),(1211,16309305491),(1212,19647258394225192422604814),(1213,3383631),(1214,2892111),(1215,3416411),(1216,1139547611097473208),(1217,127007553347726),(1218,114363102470286),(1219,139104933011688),(1220,2744607),(1221,120960977616923),(1222,1139543210634641553),(1223,111610095067270),(1224,936862535235272838),(1225,990912328639307915),(1226,1134992872366907451),(1227,1035913683047817277),(1228,1089956879381569597),(1229,1058462474557808840),(1230,19647110820264355939139598),(1231,1445681871819456526),(1232,14508844000472858901004302),(1234,1080987619922919581),(1235,596757225119548087985425981574),(1236,14295416979),(1237,132505111175335),(1238,126454307012635),(1239,3481969),(1240,1914091971019407408),(1241,34156139261156903793066016),(1242,1135030266030686301),(1243,8892389116998885998797),(1244,9187519004480322003148),(1245,3383659),(1246,94905289007684416478355482),(1247,11806208971939372072977),(1248,19647110820272602746191886),(1250,1135026959375114270),(1251,121510733349021),(1252,101716705247376),(1253,37783211921949166198521888),(1254,132506252378321),(1255,2089335797133173826439968242941962),(1256,132506990542897),(1257,11142315338119445266446),(1258,19647258394225192691040270),(1259,139104597278893),(1261,1445688469694529562),(1262,136347495784491),(1263,34156139369260888915304480),(1264,3121467),(1265,129207784136843),(1267,129207784038539),(1268,1139543212648317098),(1269,1139544862318485724),(1270,1139531116342493384),(1271,128108541395150),(1272,3481963),(1273,139104060407989),(1274,109411771653779054783848495),(1275,3416427),(1276,139102986403949),(1277,76473450484245341574242449),(1278,20771479611373918284407259527203119136),(1279,132506252443855),(1280,1058466323049865370),(1281,1139547609218121885),(1282,131951059542065),(1283,1080943079768596527),(1284,14020088508102268911676),(1285,16712106089),(1286,13893181590),(1287,133605361270938),(1288,13577366650333239574576),(1289,127007486197902),(1290,114363102093451),(1291,116562125750471),(1292,123709890977992),(1293,11585118263981107462170),(1294,1139547611097555113),(1295,702630265642000443),(1296,1121529914053189863),(1297,3367548648892260790728930442054176270729756678),(1298,74961075593972016821092472),(1299,9150670557827942711496),(1300,103915929870492),(1301,115462613680263),(1302,1013430876666159254),(1303,58828167438379),(1304,1121528813870399695),(1305,1135044011537268948),(1306,5050629510475226618364532559044640),(1307,16711614569),(1308,16710967353),(1309,1121530463741853896),(1310,71635164107590728847581198),(1311,1085491219147604166),(1312,15101173920),(1314,16309248150),(1315,1139539913039519898),(1316,133605831123122),(1317,8892393622246639878282),(1318,139104530112690),(1319,94904624852840169098043423),(1320,309514329630174494103362068497),(1321,123615100291544634567647238),(1322,98416760938634),(1323,27808651491856696322809878),(1324,262466865186225991416331452422),(1325,127007620407462),(1326,1099011915513651410),(1327,1292566082363932698),(1328,11806479192865420607517),(1329,86441553675596823252877329),(1330,9298244509318241820880),(1331,37782916774058281973399612),(1332,76171477315286115515269330),(1333,13356005721448725102666),(1335,1292586425275514912),(1336,29319698112917294823981070),(1337,10551803340134145040406),(1338,1121531012893655225),(1339,7785453852792479875210),(1340,2312459644815663563120083462258719),(1342,127007687565462),(1343,12765709902292852490266),(1344,29319845736440270149648410),(1345,133605764063437),(1346,623997044361407779714067169424),(1347,1139539913509298381),(1348,1094495670428213395),(1349,13577312604388663763017),(1350,1139540462862180509),(1351,29319698112943136233275424),(1353,29319698112917294823981078),(1354,13577312604388730871887),(1355,132506655146153),(1356,50180425894263872336332128754988285986),(1357,126455716831366),(1358,11806479223652350337056),(1359,76171514199766512648708300),(1360,1085496717980950733),(1361,1720499),(1362,15503868039),(1363,136905506857170),(1364,24181431311140196295327758),(1365,23879015370781403396653070),(1366,120410684883144),(1367,9298276039463032750258),(1368,15101296721),(1369,114859759342597481028821024),(1370,309517654397557380915957006361),(1371,936862535571259531),(1372,1121530463809020113),(1373,747786511201772201488668622862),(1374,127007485673606),(1375,1139547611030405333),(1376,1292583126337929242),(1377,114363102478471),(1378,115462614106247),(1379,134704336044232),(1380,136905573589143),(1381,1085491219147604103),(1382,130306356682952),(1383,126457931743432),(1384,111225344855148633803726895),(1385,117269494144196338226946082),(1386,15906644173),(1387,16712007849),(1388,130307229122760),(1389,136904701657257),(1390,1562802403186180128),(1393,136905574195431),(1394,9187573055373639852232),(1395,76473745650166570851860680),(1396,1139547611231781084),(1397,37781330205425513064038426),(1399,123709890822301),(1401,1085491219280551951),(1402,136905506963637),(1403,37783212016548400826384464),(1404,123709018407069),(1405,29319808829428677921341469),(1408,76473524289237686672859340),(1409,16980582581),(1410,5050916748228279694518374927663136),(1411,136905506832565),(1412,11806208973589042167833),(1414,1720391),(1415,9298276039463033012434),(1416,122105197422654854925770786),(1417,309519165813032273038830600224),(1418,1058460825156141226),(1419,1508759207657734176),(1420,29319845686895725909377038),(1421,34155991763780352531103776),(1422,1085497266528428203),(1423,3514715),(1424,8892393620597372199057),(1426,8707921672962785788108),(1427,120960977551507),(1428,120960976511003),(1429,1139544860908757149),(1430,139104932765865),(1431,1418702609883824188),(1432,123617277192009961460531234),(1434,15101173963),(1435,1121529914053157077),(1438,1292595222710714416),(1439,1085496717980852429),(1440,12684976266),(1441,279803768576604378913216659487),(1442,282275719461735382394102431750),(1443,130306826453197),(1444,1032515441575152628765896966170),(1445,8377239354492949303023205873852442),(1446,127000640020519),(1447,24181431311140196295327761),(1448,16711852213),(1449,133605428519114),(1450,1878069771875614780),(1451,1013430876330262673),(1452,16712097973),(1453,544757697290793402271590924428),(1458,14020088512500852293692),(1459,9187564032779745624237),(1460,9335174027361318961352),(1463,139102986313901),(1465,4612208486017445355549),(1467,932325396946477102),(1468,1292568831210225696),(1470,1139544862318485692),(1471,1094495119531548811),(1472,1121529362954821816),(1473,10551947455322220896270),(1474,1228883),(1475,940931153109499728499986358304),(1476,1121528814004134022),(1477,14094377127),(1478,581655),(1479,76473450479738995181469900),(1480,277331515939597768003812868140),(1481,517249969260297448407461202620828797698114),(1482,7674777890846378377350),(1483,10883876259756947619846),(1484,1121523866068074694),(1485,1139531116342476954),(1486,2535581007851665260734022372622370),(1487,1878069771875745852),(1488,13577366650333239771216),(1489,1139539913106366621),(1490,986403230916870298),(1491,34155991687204313848217632),(1492,12765709898993713274909),(1493,13577366650333038387277),(1494,1139547606466494494),(1495,9335169527061367455956),(1496,5050916748228279694518374927654944),(1498,1062978719844114637),(1500,1135044011537268957),(1501,76171514204273412018962632),(1502,127558852591785),(1503,10551947481162623221791),(1504,139103053611165),(1505,1139540461520126109),(1506,133055538405577),(1507,114363101986891),(1508,297137347494716228791800496162),(1509,8634067138824709456011),(1510,8265082710607321956496),(1511,11806461196059701379097),(1512,133055538430150),(1514,132506655146185),(1515,19647258443765338347929626),(1516,1558327940617035802),(1517,133056410894537),(1518,136904701657289),(1519,127008761258150),(1524,16711999657),(1525,1135043461982617789),(1526,37783396411922745173442592),(1527,132506655015113),(1528,73450951463264434129682638),(1529,15503376519),(1530,1139543212648186057),(1531,29319845686869884500394006),(1533,1892487),(1534,16309199027),(1535,1072082975572320985181528924174),(1536,98416425255046),(1537,9298280542513911357661),(1538,1135044011537342665),(1539,133605831172274),(1540,76473745654669618575777965),(1541,133605831172243),(1542,16616688737389691836617105506075492358),(1543,11806208973588706598929),(1544,1445708812606111776),(1545,1139539913106604205),(1546,67707557569739948162424879),(1547,11806479192865622130720),(1548,127008761307302),(1549,986402131404865678),(1550,11806479192865622065184),(1551,136905372786914),(1553,127007821758663),(1554,9298172442926029996188),(1555,1121529913650503881),(1557,1103511116020621519),(1559,986399382491603098),(1561,133055538389193),(1562,37783396411922745173434400),(1563,1058470171206344843),(1565,123616834470152191827386402),(1566,34458075464564892649193490),(1568,1080943079298834479),(1569,72543814313632103021019278),(1571,15503843478),(1572,127558852665510),(1573,15638012054),(1574,96718677547955175890878481),(1575,113808983597131),(1576,9298244509316563935374),(1577,1121528813870399654),(1578,1013431426086076573),(1579,129207784546474),(1580,79170139185167),(1581,113259361722383),(1582,13577312602188029493265),(1584,1188999232510689289),(1585,113260167282715),(1586,131951865233435),(1587,12987070831177165439005),(1588,1085496717980573866),(1589,12322934001327489499150),(1590,113253993013263),(1591,1089970077414260850),(1592,98967590600762),(1593,98967590600734),(1594,98967590600768),(1595,1139547611097038878),(1596,1094503917571063974),(1597,1094503917638443174),(1599,2398346971400487747601),(1600,1008926173768163386),(1602,1139543212648366256),(1603,12322906976431257542670),(1604,16308682899),(1606,1139547611231781052),(1607,2957607),(1609,127008760971369),(1612,35736342741009),(1613,123709286916241),(1615,1085496716369961130),(1616,1121528814205788361),(1617,66526963769374),(1618,1008923428546789520),(1619,932325396946477086),(1620,12987016787981905813536),(1622,13577348635934797389872),(1623,1085466478122246174),(1624,132505379938449),(1625,155186539809360769894013406616960666820642),(1626,1121528812594897041),(1627,13355929156955920621615),(1628,79169199546398),(1629,16309305557),(1630,129208119345182),(1631,15771574302),(1632,136903292166328),(1633,36271648864107700828045351),(1634,111230510447942460804562992),(1635,129758144315435),(1636,66797320966296613190762528),(1637,1121508470824566965),(1638,12987016787981637378080),(1639,37783211921949165929889821),(1640,68009493840745369252798522),(1641,1022604971449958754996294475818),(1642,9298086833846011830353),(1643,129758144512172),(1644,8265069165717538734161),(1645,9298240006262598221958),(1646,1094498418536603798),(1647,1116991675178483832),(1648,12765628834200420999194),(1649,13355924648408021327914),(1652,15637487750),(1653,9335169527061702738093),(1654,124806650757288),(1655,86446239810629487265308694),(1656,1135041812513841332),(1657,76171514204273412019036360),(1658,134156727894235),(1659,16309248135),(1660,123615100178952994481725446),(1661,1012654900665982928595003260938),(1662,136903225057464),(1663,1657454962584387632),(1664,1080943078694838302),(1665,133606165790750),(1666,127001244287006),(1667,136904432885932),(1668,1135041812513587335),(1669,133605361016971),(1670,98967590600728),(1671,1053941280395296874),(1672,2292167328366708793777896890294289),(1673,98967590625448),(1674,927840490828922958),(1675,981870484633411611),(1676,86446239585456102966550542),(1678,8265123242997524987979),(1679,139103322046624),(1681,2398328957001978265617),(1682,1720343),(1683,1008905284121591904),(1685,225322920576877649162462814222),(1686,1035926881885814886),(1687,24181431311148993462222862),(1689,32342160285471893740584991),(1690,1085495067438088337),(1691,133606300934345),(1692,133605361328329),(1693,115460734533766),(1694,11806425149670160719904),(1696,1621361843598065703),(1697,8265069139324829949967),(1698,299613830707999702000601530415),(1699,131951059410991),(1701,12322861933837510909966),(1702,86441553675605619815735313),(1703,11585483105583132950578),(1704,12987070831177367158816),(1705,123315045737123898500644930),(1706,1058466873409659027),(1707,252561531298705554139634548742),(1708,1445724207648178236),(1709,1085487920612253835),(1710,117570471193471488694116358),(1711,1139539912234213546),(1712,1085496716705767594),(1713,1085496717511073962),(1714,123705796829329),(1715,13577312602188029632529),(1716,34458075608697675394416658),(1717,9187573055923462873297),(1718,18136064199188363872485390),(1719,106390084321065885076029457),(1720,123709286514833),(1721,9335137990317962666160),(1722,990912328505090187),(1723,1139547611231649980),(1724,1121528814205984849),(1725,8892312527214696603738),(1726,130306960687304),(1727,1139543212782420168),(1728,9335174032310597722319),(1729,1085497268072161446),(1730,1360184397399375886),(1731,1139544860841803964),(1732,122406174417886809864421391),(1733,1139544311153205436),(1735,1139543212648169648),(1736,1292559484488859662),(1738,129207784661199),(1739,29231426707906249435325580566021436396928479019040),(1741,297140067577936480091343749186),(1742,11585037196439035723823),(1744,6368958896100940945220405467365416),(1745,74962367019223544285446278),(1746,101167016362023),(1747,1139544312159985845),(1748,139104597016669),(1749,1085494517279621265),(1750,13577348635934797013040),(1751,13577925135720099184688),(1752,16712007737),(1753,963137300016940955029874106391),(1754,86441553765684210439553055),(1755,11142306355109513519118),(1756,1085491220086784157),(1757,9298276025712023183453),(1758,127558851551271),(1760,1010189298781407367250458460177),(1761,66497856824778177679360139),(1762,14020088509750865256508),(1763,8043483056850581823504),(1764,1121528813870096557),(1765,1002758937318736161087940681743),(1766,1121528812259319953),(1767,1000285777286411091199117246489),(1768,10551893420373096783894),(1769,1445717610041507888),(1770,19948530510337430280814598),(1771,15571148998),(1772,136128068075627420567365118791552516448262),(1773,23878683284360327426474001),(1774,279807093454708262015361998880),(1775,11142761224169368928294),(1776,104576695564622343550132250),(1777,9298140877039728304144),(1778,8265136755452319170704),(1779,9298239962829606625341),(1781,1121523862443753616),(1782,1292663392767180848),(1783,123314123386407213708361757),(1784,15975290212992829071374),(1785,10588994084000590200861),(1786,8043708243427744768027),(1787,11843219566322291834911),(1788,1059696320886729280101571313679),(1789,136905372786872),(1790,614091105900292572028834799814),(1791,139104932765880),(1792,264946673867810079443064709137),(1793,8080601732130087682126),(1794,136355146301483),(1795,1085494517749383337),(1796,136355683876942),(1797,9335174031210683146397),(1798,122108185952827929656680482),(1800,702640713217089569),(1802,8855491110951476633678),(1804,16644882462),(1805,1080962878159519856),(1806,539769061058762446553242501160),(1807,594245071879327059109264850984),(1808,698140964632444952),(1809,9298212975316300472413),(1811,981870487184056384),(1813,126458467917914),(1815,128105185681579),(1816,309517351944682983435171766286),(1818,123159932780577),(1820,113253590360079),(1821,94909975115782900746747951),(1822,91282533384915406173888526),(1823,1080992560945946667),(1824,128658296430698),(1825,10551974491763392094230),(1826,1414224295265525786),(1829,106394622792125094088638496),(1830,136345952133178),(1831,1135043453861503065),(1832,9298275991627162722397),(1833,9298086840441269624910),(1834,9298239962829606887517),(1835,381160117260342301880228378392609048100870),(1837,940910601039015841510602686524),(1839,1139543212648317100),(1840,86445796863591736867545110),(1841,1135026961186545691),(1842,1085481873164558512),(1843,8117414155483744403483),(1844,5301854223),(1845,16644882490),(1846,86446239531406310368337942),(1847,15234949258),(1848,16242229369),(1849,131956831314032),(1850,8117553796212875042955),(1851,136349106462736),(1852,136355683368976),(1853,8929151952371149709393),(1854,86446239810682816666394656),(1855,86447051521447660141928462),(1856,1135035757279698987),(1857,1139543212648317117),(1858,133056343687246),(1859,1103514965116666063),(1861,1117019710979915896),(1862,648571678091763770),(1863,72846414748459278496555184),(1864,981870484566302747),(1865,74961481197161656525832312),(1866,12322888955985366671374),(1867,111527207249060129654824974),(1868,279805884750195533073965260814),(1870,134705678295247),(1871,8670987639219748421766),(1872,8855139796093801996316),(1874,136354878668890),(1877,1085491220087267537),(1878,86447125308448151752818735),(1879,10551803339584254976022),(1880,37783101309046414865981457),(1881,1094501167584100552),(1883,15571149001),(1884,11584825526706189361181),(1885,11585118260681968443421),(1886,1040455223209099414),(1889,67707520536667155497836680),(1891,16175128777),(1893,8117553796213143863435),(1894,986399382491603083),(1895,138553901154425),(1896,66526963769408),(1897,76472638696859375479431307),(1898,299615645240530850851462701088),(1899,1089937637928083513),(1901,36574175408367542557073440),(1902,127007620407494),(1903,1085484072322023622),(1904,911220587444230069240163860512),(1905,133606166667471),(1907,1139531116342124698),(1909,104580717454789893650120730),(1911,94909827478717237681414170),(1912,1094495120203047116),(1913,11806713413031996907552),(1914,1134992874514653248),(1915,103916265373852),(1917,8966171583096624423118),(1918,1080943082922844193),(1920,1094501717742616780),(1922,9187559534128256377032),(1923,14094573769),(1924,73450877631245545411035336),(1928,12765561280206010277919),(1929,136354878570574),(1930,27808651527885493341773846),(1931,1035949424625959112),(1937,1008919575892967457),(1943,981870486714064929),(1944,7181131819),(1947,37782326473734976247775261),(1948,309517351981630540618521722909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4be2d0812f0bdd 0x4ba12dcab90bdd 0x114c79b412f85da 0x14ec36285628503) (w 0x43e08786ee85cb 0x203c40c863b0f05 0x286424f432f9022 0x12de4a185848857)) (q (w 0x122227ecb81093d 0x50a244c5670e76 0x8045e4451b810a 0x50a2c2c55b0ab2) (w 0xbc55e45c78106 0x18ee16085e08bdb 0x2f12327cb8d070d 0x129c4a886c588ca))) (q (q (w 0x119c06e46f78946 0x107c21186a081bb 0xce40ef8d2e8e3b 0x88c02c80ac8e43) (w 0x13565c584d48fb7 0x1fae10f8dbd070d 0xb5434488d312f6 0x20143a8832d02ce)) (q (w 0x1b3411182390732 0x135425a853b04c2 0x31bc4ff877510ae 0x300c419828904de) (w 0x175c57185eb0ad6 0x29411e432d89da 0x27342a286cc89ab 0x2b8c2f585a118de)))) (q (q (q (w 0xcb6276832d099e 0x151424f810d12a1 0x17ac4c0829718de 0x273424e812e915f) (w 0x305a097c6f7115e 0x2074457c8ff1172 0x20cc14487b7010a 0x128c43385d3028e)) (q (w 0x1d4478b83e10812 0xf444e68acf10ae 0x4bc60288a1077e 0x1fc6f8432d865a) (w 0x20045d483930d9e 0x90c1c948bf87b2 0x19044bf84330666 0x39c077813f0e02))) (q (q (w 0x1edc08588bf0832 0x28640a3879710ce 0x129c57c88e7088e 0x3014196817b093e) (w 0x2eea097c12f1142 0xf944d48c3308ee 0x1c0424f896f01de 0xbc09780930782)) (q (w 0x90c2f6417b82de 0xf040b7417b82f6 0x5ec18383950487 0x17b64a88cf2865b) (w 0x17b417e84371865 0x5ec1968243093e 0xa2c5ce417b825e 0x156416a84e309c2))))) (q (q (q (q (w 0x22dc4d786890ab6 0x298c40e42438c8a 0x1c0473a88670486 0x105c07380ef0716) (w 0x10244508d090832 0x28ec1fa8abf0b4a 0xe641dc8125093a 0x1dd40a387e5108a)) (q (w 0x5b43a88833046e 0x90e445812f1132 0x127c57c84671865 0xa2426e8ba6865b) (w 0x1ca420485d30b9e 0xcb41cc81250486 0x5b44198751046e 0x4bc44c814702f6))) (q (q (w 0x3c14092417b8f6e 0x5ec25184a70772 0x34f4011417b825e 0x128c06e87968487) (w 0x2492196c147029a 0x37407387970582 0x29044508a8512ba 0x24437b84a70946)) (q (w 0x2264117817b10ae 0x10de3db832d025e 0x97c15e828f0c0d 0x245a37bc925133a) (w 0x18141798aab00aa 0x3ac074841b19f2 0x15604886f701ce 0x37437bc7970eea)))) (q (q (q (w 0x215c3f288451102 0x4bc44c822f02f6 0xcb425f85b90e2a 0x220437b48bf8f6e) (w 0x5ec42b87e5108a 0x1c540978899045e 0x1edc19684bf0b72 0x1b9c0f982d28def)) (q (w 0xa3c349895f0c0e 0x359c5d3870d0516 0x78a463c65d045e 0x3a44bd841b05e6) (w 0xb54691868901ce 0x231c26e85d70512 0x1bdc0b687750ea2 0x10dc45f849f0732))) (q (q (w 0x22041178715065a 0x22642dc87e5108a 0x5ec42b87b7025e 0x78e4198023097e) (w 0x102474c8c9b0ea1 0x13f426e89ef0732 0x4bc44c85d30bae 0x215c04881e31116)) (q (w 0x224a196c7b702f6 0x155c28383330a32 0x25ec4d789d50712 0x1a3c103821302a6) (w 0x1dd426284cb0d12 0xa644ab82cf18de 0x8bc1968289052e 0x1edc09788990122)))))) (q (q (q (q (q (w 0x78c445817b10ae 0xcb601182a71066 0x2eec17883770d71 0x1a4c121443799fa) (w 0x1e5c16085e10e62 0x2f4423284671142 0x111c2f68147064e 0x102421b849f094e)) (q (w 0x174c2eb858913de 0x78c0bd812f1132 0x154c196c32d1066 0x10de09781e30bda) (w 0x1e5c0718b251125 0x2ee42f3846508f6 0x17b417584370b9e 0x78c259817b025e))) (q (q (w 0xd62071c8330f6e 0xf34489875101ce 0xb542898ba686b3 0x326c3a88085046e) (w 0xd645678a3b0812 0x54c071849f0732 0x20cc19682890eea 0x5ec42b81e31116)) (q (w 0x38e09788990f6e 0x28b2097c6550d11 0x5ee20c844307c2 0x35340a088670206) (w 0x348c34480e7116e 0x5bc14980dd137e 0x55c44f87a10eea 0x20143db8083103a)))) (q (q (q (w 0x78e07188331cf2 0x303c196c8b90281 0xf8475e43598212 0x22dc6a688670832) (w 0x26fc691868901ce 0x207440287750526 0x39e40ab889f0f42 0x78c3db80e31066)) (q (w 0xf3649b838683c7 0x1fc048890b10ad 0x13f60498394886f 0x25ec289c64f0285) (w 0xc1c42b4553916e 0x129221bc091086e 0x4243cb816d01ba 0x267434488b70282))) (q (q (w 0x201421b881d05aa 0x1dd414987b702a6 0x227c41987a103c6 0xcb416844a581c6) (w 0x5b43cb89990212 0x8bc44c83d1094e 0x1dd40a98293094a 0x78c40e8805086e)) (q (w 0x1e8444f88330f6e 0x8640a040e381c6 0xb4434488b70cf2 0x20cc3cb89990212) (w 0x78e3db8805103a 0x1fc048898310ad 0xa9c6d488a0886f 0xb4460b84950b12))))) (q (q (q (q (w 0x1c7c34486d50b96 0x38c43a8643116e 0xf841b982f0894b 0x39c4338419185e) (w 0x5040a188ff0206 0x1dd421284a50b97 0x51c071887503c6 0x3b5c3db881d1066)) (q (w 0x1e8444f8dab086e 0x159426e85630f6e 0x20cc402822f1132 0x14e46658c6e894b) (w 0x7540ef889318d2 0x106412a80d88bcf 0x45407389cf050e 0x5040a1819d0182))) (q (q (w 0x19fc334860b0442 0xb342f38da10cfa 0x207442288810512 0x226411282290f6e) (w 0x179e4198805045e 0xa9c4508a031afd 0x22dc34482d1182e 0x20742f381e30b96)) (q (w 0x201411788990f6e 0x93414341e39066 0x1c0463780ef052e 0xac0588ec300f2) (w 0xc245c4817101c6 0x1fc0488857072a 0x13ec259888b03c6 0x159425284ed09f2)))) (q (q (q (w 0x1edc11788990ac6 0x51c0718833100a 0x129607789a8849b 0x5c22e5c22f1065) (w 0x1afa03cc0b100f2 0x28dc2ad43f787ee 0x179e09f8645135e 0x1c0c24b836b0ab1)) (q (w 0x1e022f6c3a70daa 0x3a409f465581e2 0xd7c4b385f91aba 0x207451d840905e2) (w 0x1064623841b05fa 0x56c3f288451102 0x1dd407188751066 0x24442b8089011a))) (q (q (w 0x228233ec8b70f6e 0x131458986bf9da6 0xe9c03481d50436 0x259c38a806d06a2) (w 0x3574529879710ce 0x21144408eaf118a 0x1d44046807f0fca 0x40c04888570106)) (q (w 0x20cc0ad80e7027e 0x1c0440e80e310ea 0x22dc469867d01de 0x19543ba85b90aa2) (w 0x1b63db809110ae 0xa3c0c682011b5d 0x34f434f82890516 0x1a2438185ed11ee))))))) (q (q (q (q (q (q (w 0x20cc3f288451102 0x26c233ec0e310ea 0x259c3478d41074e 0x1442fc82d50dd2) (w 0x87407480eb01ea 0x1b40a1821f0282 0x1dd433e88b711a6 0x1f9442288810b72)) (q (w 0x21d43db883302b6 0x10943ba467d81c6 0x21d433e86f7913e 0x1bdc43a467d81c6) (w 0x13e4563478181c6 0x125a45fc5d70ba6 0xd86225842f06c2 0x215c048839b0aa5))) (q (q (w 0x219c1f082f105fa 0x1a4449f892d06c2 0x22fc14482d50d12 0x21d4419815b06be) (w 0x10641ec841b01c6 0x231e048838686c3 0x35d203bc54700ed 0x10641f088cb088e)) (q (w 0x219c4b786550e02 0x20c5ff86e08a8f 0x356c2a38751092e 0x56c433896f0e02) (w 0x38c3ba88751066 0x19543db867d1132 0x2346788881c8a8f 0x174c14385a301b1)))) (q (q (q (w 0x10242e689a681b3 0x31bc2a282c70bee 0x1e5c45080d9052e 0x2344223844f089a) (w 0x19540d582fd0a8e 0x25ec49f88c710ae 0xf642f580e310ea 0x12fc20d82f30832)) (q (w 0x22641b0869f0d3a 0x211444087b70cfa 0x31ba06cc7810b72 0x181c45085a303de) (w 0xa2c1478b310ba6 0x220416a82d30512 0x9ac14345478fca 0x15142af426b8ba6))) (q (q (w 0x17de1cc85cd19e2 0x274756896113ad 0x17ec3cb80550762 0x1f9442288810a8a) (w 0x17ac2a38689116e 0x21d441987b702b6 0x22642e784f901c6 0x3ac0f085f880ab)) (q (w 0x20c691821d01d2 0xe24283821c83c3 0x14c40f083b10122 0x17dc02a88a104ce) (w 0xa2414b8c6f03de 0x258c247803504d6 0x1a2c469897b01b2 0x1af425f85470d12))))) (q (q (q (q (w 0x194435086fd0d3a 0xbcc1b0869f12ce 0x56c3f284190836 0x16e443a87b71066) (w 0x22643c087750bd6 0x220442280e30cfa 0xbc42d28c6e80ab 0xe4c76183470472)) (q (w 0x1fc04888570786 0x8e476140d98f6e 0x16941e1809318de 0xd7c45f82f113de) (w 0x22dc34485470d42 0x211444080d90286 0x21d43db883302b6 0x37ec3ba85eb01c6))) (q (q (w 0x7862eb84f90ba6 0x1a2405085471b81 0x3e432288b70c42 0x1d440418d230286) (w 0x9f42eb8ce903c2 0x39c07880ef0e02 0x1edc419815b00aa 0x1e043ba85eb10ea)) (q (w 0x2114071867d1132 0x112c24b40559102 0xebc05040f98736 0xd86077870083c3) (w 0xd821d8c44f1265 0x2f472b436181e2 0x13fe62584fe891f 0x1812283c1090281)))) (q (q (q (w 0x7244ce453181d2 0x38c43a80e70f6e 0x36440a141c99066 0x3fa2d2c0830a8f) (w 0x6e00d84250526 0x1c2c03684e10ab5 0x20142e5892d0daa 0x1264211805480db)) (q (w 0x172c1fa806d80da 0xf0c1db889905e2 0x1dd431388b10732 0x222c3d0836100ce) (w 0x20c3a880e310ea 0x1edc402809110ae 0xd840338a128bef 0x16841538b5a8cfb))) (q (q (w 0x1e5c6b68bc10b46 0x53c08c85d31142 0x1e842fb88670176 0x19f460d88b10732) (w 0x39c07188750c4e 0x1edc40e827d03aa 0x18c02d805f01de 0x9322fbc36100ce)) (q (w 0x17ac46380ad0732 0x1edc44587a10996 0x20cc11687510446 0x19f640285cb1132) (w 0x12fc2db801b0345 0x8a456986570cfa 0x1adc344821d1612 0x191445b862f0cd2)))))) (q (q (q (q (q (w 0x2446e886330c86 0x16c3ba85f710ae 0x1edc1b080f100be 0x21d43f28881103a) (w 0x39c402883301c6 0x5a43ba401b83aa 0x20cc07188750bef 0x37ea00dc01b0cfb)) (q (w 0xe8453746bd852e 0xa3c3ba46fd9ba2 0x23460d8821a8f03 0x9fc34e81130bcd) (w 0x12d40188c190b72 0x284c1a8835310ce 0x39c3f28845097e 0x23403f83610cfa))) (q (q (w 0x172c3db809110ae 0x1e82018c8051132 0xfd4018888b00da 0xedc44c82f10b96) (w 0x21d41cc83c3077a 0x215c3ba867d01c6 0xc63db88050122 0x21d4211841f00a9)) (q (w 0x1a0a036c80501c6 0x288c0f9829d020a 0xb4c10d8a1104be 0x1a4c4af89af05aa) (w 0x1b8436d84c509c6 0x41624c8a9311b6 0x23430b848f1b11 0xef6155881c853b)))) (q (q (q (w 0x97c147829d031a 0x18c416a82d3027e 0x211444086930c92 0x39c40288330fca) (w 0x1dd4036809d0cfa 0x1304285429d8f6e 0x219a0ecc1d90a4a 0x220408988b30d7e)) (q (w 0x123e08187e5108a 0x2f620180bd0d2d 0xdee47b837b01f9 0x2f41bd828b1b9d) (w 0x1f944228881091e 0xd8402280e71066 0x12540488857011a 0x172c036829d0dc2))) (q (q (w 0x21d43db8775100a 0x3ea05ec67d01c6 0x362434f803d01be 0xa2c147818d0c2e) (w 0x22dc317868905aa 0x76405e813f0c86 0xe9c14e86f90e1a 0x172c03681050756)) (q (w 0x21d43f288451102 0x19f4073883301c6 0x224c0468775013a 0x215c1b080310db2) (w 0x2f63db88050122 0x30cc02180d90d8d 0x2f444c8d5b1b9a 0xd84071888b0f42))))) (q (q (q (q (w 0x2014048885701e2 0x201401884370f6e 0x172c03640318f6e 0xe641e184991132) (w 0x21d40498307072a 0x1dd41b0880501c6 0xc40a188b70daa 0x2f63db867d01ce)) (q (w 0x108c06cc41f1b35 0x126424b8363084a 0x109406c40df870a 0x3f41328b1081b3) (w 0xa4c5e781c901f7 0x201441987e50d3a 0x36434486430c5e 0x1b5406f839f0736))) (q (q (w 0x50c32286b7116e 0x19f401887b701ce 0x1dd425f80bd10ae 0x220442280e310ea) (w 0xa4c6fd889e820b 0x1a7c20180fd0512 0x226406c8495020a 0x37c1d0839f0736)) (q (w 0x220425f80bd10ae 0x20cc0718875108a 0x1adc321862f0eea 0x50c45b86d50c8a) (w 0x1edc33e80e70062 0x1bf445f8898817b 0x3b4c22188570696 0x228408f8ee70512)))) (q (q (q (w 0x1154433879701fa 0x201422484570806 0x190c317877506c2 0x125422380bd0f42) (w 0xc40a188b70daa 0x38c43a87b701ce 0x7cc2a340d98cfa 0xa3c588818d124a)) (q (w 0x3ec16840df8516 0x1f9444080df0392 0x18bc3ba88051066 0x50c45b86890c86) (w 0x1edc33e80e70062 0x174c2d088a081f7 0x219c1a3844d05e2 0x24c1448d5b0726))) (q (q (w 0xeac42b80ff1132 0x1a7c188839f063e 0xe641b280d901f6 0x21144408499092a) (w 0x1dd41b080e310ea 0x22dc36a86430c5e 0x19f407380310286 0x36605e87a10f6e)) (q (w 0x16844508d530bc1 0x13e42c4835f05e2 0x175c2e986070d3e 0xa2414580df059a) (w 0x258c3f288451102 0x39c01881430c82 0x21d420f84230cfa 0x20cc112822901c6)))))))) (q (q (q (q (q (q (q (w 0x36403685cb1132 0x1e8440287b70eea 0x33a476140df817a 0xe6c42b80930aca) (w 0x3ee07188750732 0x219c1c28d5b10ad 0x3ec24b844b06c6 0x3c41b080e310ea)) (q (w 0x22dc36a86450d6e 0x19f407380310286 0x1b42e588990446 0x20143db877501b2) (w 0x1514037821681f7 0x2cc412a88a118de 0xa9c07d871d0c0e 0x22642f580df05a2))) (q (q (w 0x88c2e58229044a 0x2f43d080d900da 0xc40a188b70d12 0x211444083610eea) (w 0x20cc07188750fca 0x6c33e80e7100a 0x254c433401b8f6e 0x264450a83f50892)) (q (w 0xeb445986a11142 0x126424a83991cf6 0xd84078877500da 0x181c0718875108a) (w 0x26840d8825f031a 0x16940f987e51a46 0x22044198c7f045a 0x20c0a188b70daa)))) (q (q (q (w 0x39c402801b0ea2 0x1262018c7b70cfa 0xb8c17383a900aa 0x50c45b86d50062) (w 0x6c3a8822d0106 0x21d4073867d0f6e 0x6e402883301c6 0x303200cc0190379)) (q (w 0x30402880250362 0x50c0a0821f043a 0xc612f864912be 0x3a414a8c471ce1) (w 0x180432585f90cee 0x6c3f288451102 0x2f61de883280ab 0x20cc349878105a9))) (q (q (w 0x37e6ae881c81b3 0x36402a86011526 0x2440448857017a 0xb4c12f8031011a) (w 0x1f94422888105aa 0x1b8434988051066 0x3ee07188750932 0x93469a8ce90169)) (q (w 0x1d441e182230612 0x4164198805045a 0x219a0dec3ed14f9 0x24c480870112de) (w 0x2074082807f012a 0x8b43a880e310ea 0xf20e4c833100a 0xb4413281010632))))) (q (q (q (q (w 0x2b4c31580ed0516 0x14c2fc80090c22 0xe140a080c1004e 0x215c0488dd1118e) (w 0x3ec11682290392 0x1a4c324863112f6 0x220424c86e10daa 0x38c43a87e5108a)) (q (w 0x207201ec8051066 0xe22076c8330552 0x354c265849512fa 0x14c11086830346) (w 0x35743018051020e 0x3744060895f0122 0x3ee32b86070c92 0x2b4c07d80eb0ee9))) (q (q (w 0x220416880ed1622 0xf41cf87e5108a 0x89411480e310ea 0x20143248dd11066) (w 0x354c5f640ed90ae 0x158c6d58d7e81f7 0x220473880fb1142 0x20cc0718875108a)) (q (w 0xa5407580de81f7 0x1a7c33b83f501f6 0x2c4456986070c96 0x88c3f288451102) (w 0xb3440282250452 0xa2c3ba40fb9066 0x19246e880ed01f6 0x201473d83991066)))) (q (q (q (w 0xf442b839b073e 0x158a076c0e310ea 0x222c25980fb83c6 0x13ec27c82230652) (w 0x201442b80910203 0x3832083c2230aca 0x13c41fa8c6f0d3e 0x15942a2854305e2)) (q (w 0x22840ecc5631b56 0x41c3d0889f1b2e 0x220407686e1092a 0x201441987e5108a) (w 0xe6c1cf8e7b0732 0x38c43a803d10ae 0x22040ec40ed8446 0x201441987e5108a))) (q (q (w 0x164427441078446 0x22cc30386ed051a 0x12fc08388a11aa6 0x211444087a1113e) (w 0x154407188750fca 0x20cc40282250452 0x8541098138820f 0x88c27d8c6f049a)) (q (w 0x1e5c12a89d10aca 0x22046a98c670c0e 0x89411487e5108a 0x12542238833100a) (w 0x76611180e310ea 0x150c6378b5105e1 0x13ec2b181e38a8a 0x764450856509f2)))))) (q (q (q (q (q (w 0x1c7c4968495020e 0x40c076868d0d22 0xe6c1cf8e7b0732 0x38c43a803d10ae) (w 0x13e40f140ed8446 0x2cc413141d989f6 0x7644508d530c0e 0x1f9442288810a3e)) (q (w 0x158c41980e310ea 0x20cc40282250452 0x88c0718875092a 0x1b5424a81070aca) (w 0x22dc4b1871f0d12 0x3b40a086410c86 0x24473d83990446 0x215c1cd839f100a))) (q (q (w 0x3b60718875007a 0x77c3798b29122d 0x37bc224868310ce 0x38c43a86070d42) (w 0xb4c12f85d9088e 0x1f94402883305aa 0x20ca083c881108a 0x110c43341e38f02)) (q (w 0x143408183330672 0x78c08381f3122e 0xb5416980310df2 0x20cc3f288451102) (w 0x41e22388050122 0x1a846f784490235 0x14400486050c6a 0x87448280c1004a)))) (q (q (q (w 0x234c6e88141043e 0x224c0838689116e 0x1f9442288810a6e 0x201404880e310ea) (w 0x14430241078a3e 0x87c10e80c1004a 0x22dc4698dd10282 0x1e04598411b8122)) (q (w 0x1a2416a82d303c7 0x41c4508d530236 0x20cc3f288451102 0x215c1cd839f100a) (w 0x3b40718875007a 0x1f9444081e2820f 0x354c41982d505a6 0xb4c15385f51142))) (q (q (w 0x38c43a88451102 0x12ca0f1c4471066 0x224c5d789e90d9a 0x112445085ff120a) (w 0x940ea805107ea 0x1a846f78d530182 0x37440a0821f043a 0x1a2445b88d30236)) (q (w 0x2204223810703c6 0x2441cc87e5108a 0x215c1cd839f100a 0x3b40718875007a) (w 0x1a4c01882d4820f 0x41c24a89550dc2 0x220442b809101da 0x38c43a87e5108a))))) (q (q (q (q (w 0x4fa076c8051066 0x36402a860101be 0xc405e808d0112 0x7244aa82d504be) (w 0x125437086930c92 0x21d43f288451102 0x3b4402883301c6 0xb541448dfa80ab)) (q (w 0x3b5c44f40bd9066 0x2f641982d5017a 0x1e842fa81d90bad 0x228460e881c81b3) (w 0xa2415380bd01b2 0x111c41982d505a6 0x86a05ec7b700aa 0x224c0ef8cd30992))) (q (q (w 0x234c4028d75081e 0xabc40e888b0966 0x21d42268867103a 0x37e223883301c6) (w 0xe4c1998b450869 0x46403f808d0112 0x22dc2248901118a 0x15146374107927e)) (q (w 0x3642fa82970532 0x27cc63740d98f42 0x726070855f09f6 0x7640f1c5e90b9d) (w 0x37c45080d90392 0x311a06cc4470f42 0x2f434480d90036 0x154076803d0732)))) (q (q (q (w 0x363c74740bd8f6e 0x6f4433844d1142 0x1c0400d80e310ea 0x1e84080856481b3) (w 0x1fc049809501b2 0x88c11681050ea2 0xe640768055017a 0x1edc4028833007a)) (q (w 0x1fc1c680fa807b 0x1dd40368223020a 0x12cc44587a10bd6 0x6c20d82fd060e) (w 0x1e405a4055807a 0xc3c27c856480f3 0x31bc0158079005e 0x106401a826b052e))) (q (q (w 0x17ac00d80e30836 0x8b43a882230f42 0xae02a8833100a 0xac01ac06d0ee9) (w 0xca437b402b807a 0x38c43a80350446 0x219a015c03d0056 0x154c1f086d51aa2)) (q (w 0x6c07188750832 0x1edc04ac8050122 0xd411687511962 0xf402a88570732) (w 0x2d60158833100a 0x1bdc05ec5a115c5 0x38c43a80b51142 0xd411687511962))))))) (q (q (q (q (q (q (w 0xac4198805007a 0x17ec0a78796816b 0xa5c5b48c6f10ce 0x21d42d085d31572) (w 0x3662f5839901c6 0x1e8406c80951141 0xf3c1e48cb1016a 0xe6401a822d0ea2)) (q (w 0x15442b80910056 0x201441987b7007a 0x1b3410783288057 0x15660889be807b) (w 0x229a04ac53b04c1 0x3b5205ac1df183a 0x172c01a40d99db6 0x20140158899006b))) (q (q (w 0x1bfc05a881c81bf 0x2a642c2860705c6 0x156412f81bf0402 0x257c4d782d505a6) (w 0x126437086db0d26 0x21d43f2888111b6 0x22642e5883301c6 0x2f22076c8050056)) (q (w 0x27e42ab40fb837e 0x1a2416a80fb0203 0x172c41987e511a6 0x12fc402802b1132) (w 0x155c0d68bc8820b 0x17d42d1851f18de 0x20142e587e50be6 0x4020e4c89f097e)))) (q (q (q (w 0x77c54c821b036a 0x22040e48ba31126 0x12fc40285cb0fca 0x3b41d58105103a) (w 0x22640718875097e 0xaac4cc82a70056 0x207415788a10552 0x2a62080c4471066)) (q (w 0x2fa4637410591a2 0x224c5d185f30b46 0x257c16a810503be 0x111c080870d0d26) (w 0x20142e587e51102 0xa9c0158899097e 0x228415482ab1332 0x227c419881d055e))) (q (q (w 0x1dd4147864c8203 0x4142ab80b50df6 0x257c4d782d501f6 0x125437086db0d26) (w 0x207415582a90202 0x172c41987e51102 0x3b41d383ab100a 0x22640718875097e)) (q (w 0xd3c43341018056 0x176429985190892 0x72628f8893108a 0x1acc433834f0a31) (w 0x21d428f81c91142 0x22642e5883301c6 0x77c44981d50056 0x2e8c63741c9900a))))) (q (q (q (q (w 0x2bec4508797099e 0x1fc28888670d66 0x2f240da81ad043e 0x224c0e4855709ba) (w 0x172c41987e503be 0xeac1cc889f100a 0x21d407683a110ae 0x111c015889901c6)) (q (w 0x31c01087de83b3 0xa7c33289d50096 0x1f9442281d90546 0x172c071887512aa) (w 0x26bc344867911a6 0x22644198d3d0d1e 0x2e5a0ecc8050056 0x1b9c02580c70042))) (q (q (w 0xa8c14f866513aa 0x13ac2db86e88097 0x62402581c90aae 0xeac3f2884503b2) (w 0x255407683a110ae 0x234c2e580e310ea 0x1a3c4d786890cf2 0xac44c88331a7a)) (q (w 0x75c02540ed900a 0x1f9442280ed030e 0x1a2433c88d30b96 0xac44c88331a7a) (w 0x12fc080881d100a 0xe8462388568097 0x38c43a804b1daa 0xac44c801b1066)))) (q (q (q (w 0xd4402404b900a 0xd601588990096 0x175c13581c709fd 0xd0c1bf404b8832) (w 0xbc4433854900f6 0x1edc20485ad020e 0x111c3a88a3b103a 0x126424a84870732)) (q (w 0x31bc3448691125a 0xa2414b829911ee 0x106c20c82fd0096 0x38c43a87e5108a) (w 0x226400d88051066 0x37c01a87a10056 0xb5401882d2806b 0x1b8424c40318d26))) (q (q (w 0x1edc03680910062 0x20cc3f288451102 0x215c1d088050b96 0x1dd444c8875006a) (w 0x20cc2fb80e30056 0x4f2015c0e310ea 0x25f41c34035814e 0x34f2025c3a10932)) (q (w 0x109424a406d8582 0x29e11888b480f7 0x1d8a06fc44d085d 0xefc01e40e382a2) (w 0x40608c880a81db 0x175a083c07f0cf5 0x914152413d82c2 0x7dc151418783be)))))) (q (q (q (q (q (w 0x5b425141c78402 0x173a0ecc47b0393 0x856571820f93de 0x1b3210bc9351a3d) (w 0x12742b6424d939a 0x2aa212ac46512a2 0x10f45cd83330206 0xa562d08ab884c7)) (q (w 0x2e6c19981031555 0x1514546429d887a 0x2b6c50e84b485c7 0x23fa173c4fb130e) (w 0x932187c1191582 0xe641c2424d817a 0x191422386b7093e 0xc6619c81410e5e))) (q (q (w 0x1a444968647092d 0x213479187f7137e 0x372412683990e8a 0x34542a2803d196a) (w 0x168c17380bd104a 0xd866fd828915c6 0x1b3467685431371 0x168c1b088cb007a)) (q (w 0xb9e57180bd05ce 0x168c63785b51a59 0x175c2e7854502c2 0x31ba0b0c9870abe) (w 0x1e7c69689750b6a 0x13ec2a2836199da 0x13ec1b0436582c2 0x265c492436182c2)))) (q (q (q (w 0x39c00d85b50f62 0x1a403f8253050e 0x2f044a88909142a 0x1734178834706fe) (w 0x174a00dcc8d0b42 0x8e4111801b1812 0x158c1028a9b041a 0xd941b080e10322)) (q (w 0x20ca00dc16109f2 0x6c416837b8b6a 0xd941b080e1191a 0xbc41b88b948037) (w 0x13e42f885f50b42 0x58411c801b0022 0xd942b1836101c2 0xbc41b88ac28037))) (q (q (w 0x13e42f885f50b42 0xd84070801b02c2 0x6e1738b0306ca 0x202c36a8b4b06f5) (w 0x1e144148101092e 0x24243d2882d104e 0x16d443a40e1854e 0x21bc3c6881306ae)) (q (w 0x1a44496849710ba 0x242407082d10d12 0x232c5b485a1054e 0xefc1da83bb0732) (w 0x386173801b0786 0xb420b0c55d03c5 0xb1c63a8d271262 0x584153839901c2))))) (q (q (q (q (w 0x6c1df83c31212 0xa246ff88ca81c3 0x232a070c01b01c2 0x3841dd86b9052a) (w 0x2cb446540e18036 0x386581801b01c2 0x3842238d8104b5 0x14dc35c401b8036)) (q (w 0x14541b78b2481c3 0x17bc27c896082c3 0x13e42f780a90b9e 0x2c0c68a85450b9e) (w 0x165474240a98bd6 0x2a6173801b0152 0x2e9a0f1c447092d 0x8dc2ac425b845e))) (q (q (w 0xb9e2268494852b 0x173a197cc81065d 0x2444cf4357899a 0x125a1b0c22f11ee) (w 0x6642a54365875e 0xdfe47e882686f7 0x27c24c86210db5 0x10f405f8440875b)) (q (w 0xef60a2849e817f 0x71405180290081 0x175c19884d9072a 0xa627982ff094e) (w 0x21542d58339169d 0x1f22020c74f1122 0x3c438440a3829a 0x3cbc41341c581de)))) (q (q (q (w 0x206a198c81106fe 0xf26432837f8232 0x21021fac22f0435 0x103e16c82dd0a12) (w 0x2b4221bc5b50055 0x81c28b448f8c12 0xf841ad42078bea 0x258461589ea8983)) (q (w 0xb4a1ddc3bb1196 0x2cf40a0432d865a 0x25a2274c083075e 0x123c69e450b819e) (w 0x14360418916891f 0xfee6c783fb01c1 0xd21b4c22306d1 0x2441c440358156))) (q (q (w 0x152e04189a08157 0x1cca2a9c1570b8d 0x134a2aec2371182 0x24ec6e244d39a8e) (w 0x8bc508456d85a6 0x72657781c88b0b 0x2c522c8cabf0249 0x10241f945ad86de)) (q (w 0x20c46f382d28b8f 0x171e2e385d28b97 0x2aa2e6c9c50f59 0x15b22f3cdd11312) (w 0x2134412884b045e 0x21ca2f4c85510b6 0x12d22f8c5ab19b2 0x17de60c8a1306a6))))))))) (q (q (q (q (q (q (q (q (w 0x1be005806f0159 0x21c42fdc3391551 0x18260b68d708bff 0x72630482ed0391) (w 0x5e608c81790281 0xe1a304cd6b0079 0xc7407d4617874a 0xdbc1ca462b8aae)) (q (w 0x16943dd462f872e 0x1432318ce810eaa 0x15c46e2450d8212 0x258c15085719e22) (w 0x464320894512fe 0x3b7a31ac44d11fe 0xf8c321c8cb156e 0x1742323c3070e52))) (q (q (w 0x16846c345d1860e 0x23b444a464b85da 0xbb41f08b9a8caf 0x13061e384c08cef) (w 0x12c2181c30305e1 0x134660383eb09a2 0x38fa33dc4fd1321 0xbbc4db467d845e)) (q (w 0x15fe2ca857e8d1b 0x2c02014c3b90051 0x11b4481469785de 0x1ace4c98bca88db) (w 0x3ce235fc9931d95 0xbb478246f388a6 0x1be0ca806e8def 0x3c5a37fc2ed15c9)))) (q (q (q (w 0x5dc0f3470185da 0xd660a6835883cf 0x17d233dc00b0cf5 0xe9474c471f8a86) (w 0x2d60fb80b48e5f 0x13a219fc4bd067d 0x258413144e98462 0x1962dc806484c7)) (q (w 0x2397c0870e5d 0x8b419640018232 0x8b42d2432d8106 0x17cc1bc8c8c8b4b) (w 0x22c456683928e67 0x1dd62bd84168ea3 0x1e0627889ab09b1 0x1e5e283810914bd))) (q (q (w 0x15e621a857919c5 0x217468e8119169d 0x24f43c147df8702 0x10a4223845d0886) (w 0x1f7e3ef87488fcb 0x6423fbc2790b05 0x9d20c8c0f101de 0x389c0dd42758b2e)) (q (w 0x6ee4138829104a 0x1ee3d6807b0f71 0x24023ebc7d70861 0x157a0fac2af03ea) (w 0x14e40b085631c5e 0x29e4410455f98ae 0x216c3dd889710d6 0x1d84149881e900b))))) (q (q (q (q (w 0x1d543de8746903b 0x1e92419c73f0e82 0x1eac3d187bb0f7a 0x212c08c880e908b) (w 0x46467048578f52 0x345c52f8d1890cf 0x3464748814090eb 0x21c43ef88129103)) (q (w 0x16f23efc7ad109a 0x20d209cc1470272 0x157c5c7447588ea 0x36d44ad8ad09117) (w 0x21742ff884c9127 0xd8443945ff8f5a 0x245a44cc7ad109a 0x2ba244fcc5b1a8e))) (q (q (w 0x20ca109cd770426 0x338a2d5c7490b56 0x1eac3d18d0303be 0x376401848338f52) (w 0x33bc04880eb0282 0x2fb437082bb0c92 0x1d84726844d05ce 0x203c3e0880d102a)) (q (w 0x1ce2450c5b91022 0x229e3d287b5046e 0x75448b4845908a 0x23066a187ac916b) (w 0x2152468c44d10b5 0x208246ec7b50122 0x23b64ca87830582 0x212a479c59d1655)))) (q (q (q (w 0xabc3fe48d191a2 0x50c6f685188ffb 0x1d04484805f1152 0x49447587c70f4a) (w 0xe3c03f802f0732 0xfbc1f18831072e 0x209420d80e7082e 0x1454104851c9153)) (q (w 0x23ee1a88ecc8413 0x127a47ec3bf0c4d 0x1a3457180290172 0x1462014c4ed077e) (w 0xe8441240b99682 0xd545bf468d9062 0x23e04781429203 0x161a481c3a11035))) (q (q (w 0x110460080cf0306 0xfac01983550832 0xe7c6a9490796a6 0x79a485c4950932) (w 0x1ee2003c66f000e 0x7ea0f3c7590526 0x2adc39241fb8636 0xbc2486c2fd1196)) (q (w 0xb3a38fcbc10e3e 0x1cb434989af1b5a 0x278415142cf8e62 0x12c42c3472d8bc6) (w 0x174612883ef0ba2 0x77c1168c9913a9 0x1fc65380230e72 0x1eec25889749233)))))) (q (q (q (q (q (w 0x68c3dc85e1097e 0x92c0c48d4504ba 0x242fe86710cb2 0xa7c1518245018e) (w 0x1a2c010867912c6 0xb4c4ea86650d12 0x1e743d381df045a 0x32e401187b30ad2)) (q (w 0x2622380450e72 0x1eec3bd8bc70501 0x28644a88aef0f56 0x6263d187b303be) (w 0xccc0b6810f0ef5 0x3bc41c887ab094e 0x62417582ed05fa 0x1ecc2e881df194e))) (q (q (w 0x8c1e084470f46 0xc2447286de821f 0x43e1e0810f0db2 0x101c0928ab7129d) (w 0x220c4c3070e52 0xbc447683790a32 0x19ec17e895115de 0x232409287a30f4a)) (q (w 0x195436f8061194e 0xdc450b400991ca 0xa060928393072a 0x9c470c86f70011) (w 0x1e8c47689188013 0x243d985d10f4a 0x286404c8aef12a2 0xa0637b828084e3)))) (q (q (q (w 0xe541dc88010e51 0xa0470c83071426 0xbf4307835c8503 0x2413882eb0772) (w 0x333c3d240098502 0x129c1448589028e 0x1dec70c85d70b9e 0x1eec69c8d371e02)) (q (w 0x2864231846108ce 0x111c004809908ca 0x1dec0a48a608013 0x2b5c63942718f4a) (w 0x242cc84ed0c12 0x258c09687a28503 0x1a243458679127e 0x300c3da81490486))) (q (q (w 0x28643d582810f6e 0x2bbc3bd87a50582 0x9c2140c9510f76 0x1a4c3d287590526) (w 0x1e941608b650e62 0x9c63dc87bb0ef6 0x2645fd81891579 0x111c14082710f6e)) (q (w 0x9c657789511432 0xa0613884370f61 0x5ba1aec9290289 0x1e941608099021e) (w 0x1dec4a887bb1432 0x9c41ae828115de 0x3a42087c2810012 0x13cc4a842719a2e))))) (q (q (q (q (w 0x7462ca81d08503 0xd763c482ad1049 0x15721dcc1df10a5 0x744273455d82ae) (w 0x1d3c0ab80308ce3 0x1f8443f88431a8e 0x5343ca467b9062 0x8bc2ac414d8f6a)) (q (w 0x83405782408def 0xe540308abc841b 0x1252120c8e7129e 0xb4c168849703f6) (w 0x22dc31c86890daa 0x2620fdc2ad0c82 0x15a460247b7941e 0x81e29f82069233))) (q (q (w 0x246e13083770651 0x8c404183591051 0x249e439878d0f5a 0xebc36a8c671139) (w 0x4242838a71116e 0x10043d249378106 0x27449b8d010f76 0x50c6d986188803)) (q (w 0x1924024806b043e 0x14ac1d68a7112be 0x79404186e10a5a 0x1e1c3be84870462) (w 0x1e54750877b0f36 0x2740b189270802 0xea418d8b908093 0x125c0eb884307fe)))) (q (q (q (w 0xa8c1b287fb0bc2 0x42415b845d137a 0x1b543208963128a 0x75e0418507116e) (w 0x71c22b83210a65 0x13a41b2855b120a 0x212444e83af0462 0x26bc33486d503ae)) (q (w 0x190432288b7128a 0x75e04181090a0e 0x11741d789330f49 0x75c68087bb0f6a) (w 0x357430841d7813a 0x5040f08c61004a 0x18945ff821f0286 0x20c118895f0c92))) (q (q (w 0x35044bc878483c3 0xc842ed88b30dda 0xd942ad85590b82 0x20c0f086e10e1a) (w 0x1e1c3c7877d0462 0x1e54750877b0f36 0x58c493804903ae 0x17046a04049813a)) (q (w 0xc8c477855a813b 0xd6440941638642 0x75e3c687ad1052 0x139a0f0c4c501f5) (w 0x35dc4b581d104da 0xab44ed80a283cb 0x9b60ab832c8147 0xade1f18d3b1491))))))) (q (q (q (q (q (q (w 0x157a18dc47d1b15 0x1fec40543239542 0x1e945c1864112c6 0x51c2238785104e) (w 0x20dc4ff8af9095a 0x14e429b82f1094e 0xe4c03f85190a3e 0x14e458e4365877e)) (q (w 0x5fc07783e503da 0xefc565836511fa 0xea659782a286cb 0x1841d6c96f0f8d) (w 0x2912200c02f141e 0x100402e87c7019e 0x3bc3e340cf805e 0xfbc20c802f0803))) (q (q (w 0x35f223ec02f0f8e 0x16cc41a849f0266 0x20b41b288a9071a 0xbf445441338702) (w 0x4ce1c081330e4a 0x209c418810109d1 0xd963a08023019e 0xbc41c6c3e3154d)) (q (w 0x35843928711095b 0x4cc414890906ca 0x232403085190a3e 0xbe3d2802f012e) (w 0xbe017809308f9 0x2e3a099c21303c9 0x1dba0f2c537176a 0x2443d8415f82be)))) (q (q (q (w 0x22dc4d6814086cb 0x1e44447806d0d12 0x11f63d884a7028e 0x159429d80a51bd5) (w 0x2a7c27c8ca10a22 0x494253847d1112 0x31441fc88888a57 0x14464478511110e)) (q (w 0x51c288807f0a55 0x11842238125094e 0x223c16084631432 0x1446233879108ca) (w 0x2d521b2c36508f9 0x1b42e7868b0b12 0x111c1b2815f0656 0x1e44232888f0582))) (q (q (w 0x2864288885108ce 0x179428f810c80db 0x1624168868b12c6 0x51c2eb85cf0512) (w 0x2224755893509f2 0x223c3c882c100da 0x111c23284671432 0x145451e851c80db)) (q (w 0x243c071874082bf 0xb0608c843481c7 0xd9611680830061 0x11f63a780830f69) (w 0x223a288c5950e65 0x21ec437881713fa 0xe0400d451d907e 0x305c45c88c48037))))) (q (q (q (q (w 0x14b611788da8a57 0xa1a2afc0f11455 0x189c28c429b8536 0x3b7449145c186a6) (w 0x284c183894f00ba 0x189c03445db869e 0x24c50a834700e2 0x1ed43ff87a480d3)) (q (w 0x18464978c168bcb 0x18661cc849f0be1 0xbc4192877517a9 0x261c1788c270a9a) (w 0x13b448d8b3715c6 0x3c6768c52864b 0x1bb631782f08a9b 0x264399c3070481))) (q (q (w 0x1dd477188ca8eeb 0xb940f6477d8132 0x7b61da8d61068a 0x3aca09ec4fb0279) (w 0x3aca172c9cd0796 0x3c1c56744fb85da 0x1e6e03f86a48f1f 0x1f1a3fdc7ff0e69)) (q (w 0x1b4c343871913fa 0x1bb2369c94b0e12 0x1bb639483e3060e 0x17521abc357082d) (w 0x9d420b47f78fee 0xdc04047ff85e2 0x2062fe8612806f 0x184e25189351431)))) (q (q (q (w 0x5a4149842500a9 0xccc2238b1880ab 0x10f20b4c4450882 0x22dc19986d503c6) (w 0x5a408181411552 0x30408b801882d3 0x5040508ab3057e 0x258c4df82d30286)) (q (w 0x1b5c34986490c4a 0x8b422684970dc2 0xd9c47840198106 0xd9e4a3850683c7) (w 0x14c438e48519d76 0x22a604288ae8a63 0xb2a200c0f10801 0x16cc3bb48ef9b92))) (q (q (w 0xaa47ec76f11e3 0x1cd2487c7770b62 0xf8c3c7491b8392 0x248e4ff849f0ace) (w 0x18fe31f890d0eb9 0x10da486c2ed1219 0x3742493c76f1246 0x1d9c3af87631be6)) (q (w 0x1d5c52280e7028e 0xa243ac809908ce 0x13e460289350bae 0x23f43bc8927028a) (w 0xbb431f8c04924f 0x298408588ba925f 0x39c0a387630eb2 0x103420c85d30512)))))) (q (q (q (q (q (w 0x42e49489ff080e 0x2cd41c980a502dd 0x1d5c08582f10912 0x24bc2158aef0ed2) (w 0x27fc49483bf11ce 0x2963bc88fd124e 0x1df2085c3bf0e65 0x13bc6eb4489914a)) (q (w 0x101c2448bd11432 0x1dda244c49f082e 0xac60188bb8b62 0x12241808a190eea) (w 0x1d82244c0a5093e 0x1d9c3b187591152 0xf4439a80a50216 0x128c0a387790912))) (q (q (w 0x243c6fd8c030512 0x142c3ae4775814a 0xf8420c80330d7e 0x27343ba87691432) (w 0x1dd624483c50796 0x51c324851b0eb1 0x2641c184a30d76 0x1d9c3b88f090ed2)) (q (w 0x12bc65d48a981ce 0x106420b82f31152 0xf2c39a877507c6 0x12241cc83d1139a) (w 0x1df2052c0a50216 0x2ff4526410b88ca 0x18fa085c10b0ace 0x11cc24e809911ce)))) (q (q (q (w 0x42c491895108ca 0x1dba1e5c0a5042e 0x388221bc3cb086e 0x19dc35f84190066) (w 0x127c2b383c507c2 0x22ea1e2c0a508ca 0x2f6c4a88567017a 0xf140158437014a)) (q (w 0xa044c340a58796 0x118478042818266 0x2ac20c4c1890132 0xb343ab855b08f6) (w 0x1d8c0528773055a 0xf2e1b28022878b 0x51c0a480dd0945 0x1341248dd4886f))) (q (q (w 0x3aec239c2a3003e 0x12260848a730a0e 0x28cc2e78e9d0af9 0x8dc1cc8b1309ba) (w 0x72406e8735093e 0x22dc33c84890eae 0x1de415782430d12 0x2943b987650eb6)) (q (w 0x16c43bb87590ec6 0xac2da876f086e 0x1dcc11b8cc48913 0x1c3224ec763014a) (w 0x127c1cc849d0796 0x72423d82c70e6a 0x1d8c3b687650eb6 0x2c0c68684370eb2))))) (q (q (q (q (w 0x11cc15043cb97d2 0x22dc33c8a730a0e 0xab408482430d12 0x10dc24483cb0eae) (w 0x16d42d8876f0eee 0x2943b987650eb6 0x1d8401587590ec6 0x5240ab891a8797)) (q (w 0x139221bc7590ec6 0x262239c697095e 0x11dc2328189157a 0x3244698aba8313) (w 0x1bdc19986890a3e 0x1aec38683851dc2 0x1d9c39a8c5906ca 0x127c36183991936))) (q (q (w 0xa0423987770312 0x2fec3b687650eb6 0x1d643b083cb086e 0x1dcc3b1875f045e) (w 0x39c5224189814a 0x11ce6da8dd10ed2 0x39c1f588c50ed1 0x11cc3b38c470e52)) (q (w 0x1de460e8689116e 0x1d8c3af822f0312 0xf2c21b87610eb2 0x3c420c4c0a50ee6) (w 0x10641ec849f088e 0x231439a80e70782 0x1d843ac87691a9a 0x11de49f88b7086e)))) (q (q (q (w 0x39c50c898b027d 0x11dc1f58a450c1e 0x10dc1e58759116e 0xf1426f877688ef) (w 0xb543bc828912d6 0x1a243818c1d1a7a 0x1d843b1822f08ee 0x2943b983cb086e)) (q (w 0x23f21e2c1890ede 0xf1401144778312 0x122613c85d6878b 0x1de41cc8c9b0ff5) (w 0x1d9c2398022893b 0x1d843ac88b7078a 0x127a239c3cb086e 0x1dcc37f8133093a))) (q (q (w 0xf2c3b08763014a 0x1dbc4788189086e 0x157439a449d8312 0x127c3bc8c9b055e) (w 0x46423b86ff0266 0x12743b889070ed2 0x1d643b180a50ee6 0x1d9c0c483cb0ec2)) (q (w 0x10142c94477878a 0x178408481290b1e 0x1d5c4768c1d182e 0xc4423284670ef2) (w 0x11dc22381450132 0x1a2431b8727078a 0x15a421b818908e6 0x1d943ad87610796)))))))) (q (q (q (q (q (q (w 0x1d8c05287730eda 0x26bc2dd40a58eb2 0xb4c167868f0bbe 0x214327851a8253) (w 0x2a1436283d4828b 0x31e4015418986ea 0x11242258966859f 0xf2e288802a878b)) (q (w 0xf56237846b1e01 0xaa202cc070055 0x21442c41db83b6 0x52c28640858ea6) (w 0x10de23284408297 0xe4a239ca5f0a0d 0x161c0154477877e 0xac412382a0893b))) (q (q (w 0x26469b8a188563 0x14465f8802a8a1b 0x153228dcc890055 0x17922bec03d0b32) (w 0x1eec39c87a302ce 0x1ce22c3c7590f4a 0x55c3ac458f8b5e 0x286a2c7c58f02ce)) (q (w 0x167c52e45938232 0xabc31a459f94d2 0xd444e38e748b5f 0x17962578af48b77) (w 0xaa31bcca30f71 0x15a412943eb87d6 0x93e127802a84a7 0xaa2cec59d0055)))) (q (q (q (w 0x160c01545818b02 0x12be257802a8b07 0xaa25ac5690969 0x15a41f9457b8af6) (w 0x16562ca802a87e7 0xaa2cdc59b0055 0xf9c01543e387c6 0xfa61f4802a87cf)) (q (w 0xaa1f8c3f10055 0x165c01543ef87de 0x946128802a8b2f 0x1c6a31fc56912e5) (w 0x283c015464f8ad2 0x12ce2b484b28d2f 0xaa362c5691465 0x2ba4015471b961e))) (q (q (w 0x1d5e583802a8e6b 0xaa3afca830055 0x15a45d7477194d2 0x1df62b48bd08eeb) (w 0xaa3fdcb370055 0x1dfc01544e589ca 0x22a6524802a8eff 0xaa45dc5691805)) (q (w 0x288401548e7984e 0x326064802a91e3 0xaa47ec56917b5 0x15a45e248a5914a) (w 0x2396472802a921f 0xaa48dcb590055 0x2a24015460f8c1e 0x24be2b48bba924f))))) (q (q (q (q (w 0x16a249ac5691771 0x15a421c45a98ad2 0x24de4ba802a8873 0xaa49dcaaf0055) (w 0x33d4015494199ee 0x25262b48cea928f 0xaa4abcc8d0055 0x342c01549599976)) (q (w 0x346068802a92b7 0xaa4aeca450055 0x25ac01549699aee 0x25b66d3802a92d7) (w 0xaa470c8e10055 0x2d24015497395ea 0x1fe63fc802a92eb 0x3a123d0c5690f41))) (q (q (w 0x15a4704497d8ad2 0x260e52e802a9303 0xaa4c5c5691d0d 0x25dc01546ff8dfe) (w 0x2646605802a92ef 0x11b24caca4d0055 0x368c015446d8ad2 0x267e66e802a9333)) (q (w 0xaa403c8070055 0x3bec01540998132 0x269e5a9802a9347 0xaa4d4ce0b0055) (w 0x15a467949ab9e02 0x15ae2b4856a9363 0xaa006c5690019 0x261c015457f8afe)))) (q (q (q (w 0x9562b48254930f 0xaa4dbc56919e1 0x166401549b998f6 0x171e2b485c68b33) (w 0xaa304c6090055 0x134401546478c8e 0x17de2b485f689a3 0xaa13ac2750055)) (q (w 0x84c01540098012 0x20ce419802a8427 0xaa273c4e70055 0x241c01546718ce2) (w 0x1ede3db802a920f 0xaa479c8f30055 0x240401541d183a2 0x17462e8802a9203))) (q (q (w 0xaa0fac1f50055 0x33c015431b8636 0x1ffe3ff802a819f 0xaa172c2e50055) (w 0x1bb401547f78fee 0x4ce099802a8ddb 0xaa1c6c38d0055 0xc9401542b7856e)) (q (w 0xece1d9802a864b 0xaa27dc4fb0055 0x15a406e402f805e 0x248e491802a81bb) (w 0xaa364c6c90055 0xa04015410b8216 0x6262b481888503 0xaa256c4ad0055)))))) (q (q (q (q (w 0x143401543d587aa 0x15a62be802a8a1b 0xaa2bec59f0055 0x9a440d402b8bca) (w 0x202c527882e84d3 0x15e22cfc8270f4a 0x12dc39545798672 0x17960318dc2896f)) (q (w 0x17d42f985430b4d 0x17ce2b785de8b4f 0x20bc41286f30f09 0x166425889728de7) (w 0x18ae31585588e57 0xb2a06ac0d50b05 0xf8c09249c38416 0x1ff2120c4170482))) (q (q (w 0x5124e8c2230a3e 0x2624ebc8b712f6 0x1fec49149d988ce 0x35ca4edc9d90ace) (w 0x151410989570416 0x84e1e78b208417 0x2f0417143cf89f2 0x374a4f0c545079e)) (q (w 0x2e4a4f2cd3d045e 0x125c24a8ca9083e 0x1a0a4fcc6d50e4e 0x14b410081bf04be) (w 0xe8456888f71a7a 0x1b6c4d786e10d26 0x36ec43b41bf999a 0x23b450f88368d07)))) (q (q (w 0x283e3938b869407 0x36f44634a118d26 0x28762238ca89437 0xfaa14ac3af0529) (w 0x137466443af8b6a 0x237c42289870266 0x16d41f18edf0f6a 0x1b7c0308415075e)) (w 0x1ce40b58023045a 0x1943dc87b10f4a 0x50fc02d01a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,492781045625923436017268661065435272437774),(3,2312457168329683110406533138440232),(4,1080987620459036702),(6,69521278363136448215449715),(7,98967590600871),(9,98967590600843),(10,981883686357368922),(11,657604719695413264),(12,1393932703973667667987760962823637930990624785),(13,139104932995279),(14,139104395567134),(17,46),(20,9187564045425673248975),(21,1121525515335147634),(23,8671005656366835449920),(24,71946493676246668789299004826024402958),(25,1720455),(26,66498631664601462463430801),(27,673463562802440916150704545799),(30,1121528813870252205),(32,39881586467469552325583787078661169178),(35,76171477229674284435521568),(36,76171182081769100989030417),(37,34155733468823776454246414),(39,827043686533867342118183862342),(42,36573585072016539659739153),(50,126452830773345),(52,936862535705043083),(54,616563661100777467167625453615),(55,6494033124651959435403),(59,72845898136035275971076235),(60,67707520536682548861976712),(61,106394622720004823525343257),(62,9334975834338937225364),(64,9777071615334374522886),(66,9150512881256066441231),(71,10551893412126692392967),(74,9187564045425672847533),(76,121510666289266),(77,4612203982417885093917),(78,1621353596187115559),(81,19647221536763092773609498),(82,1843224),(83,11142342353119804121105),(84,139104932995150),(85,12322780866295170981919),(86,53198934889708114599313542),(90,60486364449180741304786930597185806368),(91,8597119583838905966732),(92,1062978718233239690),(93,309514329630138465305336471574),(94,1139547611097522389),(95,990912328638890130),(100,1062978720179503218),(102,116562393989269),(103,120406120742976),(104,128107802738802),(106,1098993768202395762),(107,1085496716705276043),(108,36574175444396339576037408),(110,1040455223813054579),(111,12765709902292852555850),(112,9335137998013873062076),(113,9663946783),(118,9187564043226247192749),(123,136355549855856),(124,12986944727088460570656),(125,297137347494716231541116469282),(128,50032074285083),(130,50180425894265383641185104880162127906),(131,43223045924703183296651290),(133,1139543212379873394),(134,1121528814205796553),(135,123709890822174),(137,122407096840658888262115334),(141,8377647825138995449960361045000223),(145,14631010459),(146,123709286916303),(148,309521583996838996413585424416),(150,940939013525403965817992208413),(151,1445699466153213966),(153,139104932823154),(154,554653963754907267075149004940),(156,8265132240304329556001),(158,136905372598441),(162,100955857835763100998164497),(164,1277985),(165,17833426938439130755080209),(166,1080949679992610849),(167,3579078221848289452046),(174,10470162465),(175,581900130225930512271197724686),(176,8707921672962785812686),(177,279801350429790208583092281358),(180,542281209391555010140188172302),(188,2312459644815663473041492838440974),(189,1013430877135519894),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(195,11585361481450729627674),(196,616566683415326498249984049267),(198,14905419600110310195234),(199,92918531571846),(200,11611070602),(201,99515601338502),(205,194621209362531),(209,1324114368224616454),(213,126455112851590),(215,1360215733547810830),(221,4746638510286148659719198354956302),(222,1040451924338589843),(223,1382800026556064457905028199057750219362140188),(225,1139543212648267957),(226,131951529902192),(227,1414190210337841178),(228,15100780689),(230,127008761061545),(231,309514329630138468605683425297),(232,139104932405362),(235,8264843959343528419342),(236,139103321694353),(237,1032479775902164654429017956383),(240,297137346387844030374816833570),(241,2515288693821595278891962281033762),(242,76473450479738995382894798),(243,136343804387358),(244,10994736881380184383498),(246,1085496716705767562),(250,309519467786282299260091490318),(253,390660774542806199975480254115423709274138),(259,1139539913509404845),(260,1058470170803470504),(261,9335174030110097776754),(262,72543223819644666194804872),(263,1121530463070601422),(264,1139539913509396685),(265,8892393620596902437009),(266,1121530463808798926),(267,139104395993248),(268,94902890714776554564698127),(288,1040455222873866354),(289,1441214007528095776),(293,1378164161628233746),(294,9335174030111239102689),(295,12148170866),(296,12013690994),(297,98968060182643),(298,626470506330017346576241139827),(300,1117019161760940129),(301,34155991687204313848209440),(304,1121528814205984944),(305,5131991910937064201547978931167246),(307,517249969341432039186687935647780430217282),(308,131951865233469),(309,1121512318041374870),(310,2398346971400487780369),(312,119857236664347),(314,9187518997333362139250),(315,1121524415823773900),(320,1139547610426384498),(330,13577312604388260847633),(333,1116990575733948566),(334,42041298039091981039655947453574930446),(344,11585073224685896048666),(347,1017930623036211314),(348,127558852821199),(352,12765556771658043711519),(359,1058472919313989746),(369,1139543211641249949),(370,8892366595151384658034),(371,12987070831177367224352),(372,14794739153262386675778),(381,1468229558448218118),(385,14228750471),(386,1622183),(388,114363102011527),(389,127008761307271),(391,27506087995559712257204238),(396,557105359801759038414996586510),(397,1139527816330846322),(401,8892389113699075989684),(402,1121528813869990002),(404,1121528813870252208),(406,19647258389713345988214801),(407,4746638510286148659715899820072974),(408,1441271737995706424),(413,15503794326),(414,7343049349592778218679346689310730),(415,57491484122092335728539755907505143818),(416,12175328519691929477130),(422,127558852821063),(427,1121530463137849554),(428,19647221500728248306376718),(429,8634067138824709456076),(430,927827290380279867),(432,279798327561762288056119066655),(434,8782530966338704681682979587874833),(435,11621714496409299034126),(436,9335137998015349202993),(445,9335174029561348718773),(446,1080992561818869790),(447,1080925489327235099),(449,12322906976431257542726),(454,16711852146),(468,37783211921946417352228890),(470,120405785362496),(471,14698569831),(472,29319808793399880902377501),(473,9335106467318923386994),(476,8634004010904221769771),(477,9335137998014544224463),(478,1035951623313670344),(482,117269494288334069109948482),(484,1080983764852793371),(485,1139547608681250930),(486,1364634672860545038),(487,9187564045973415370897),(490,1040453024655581298),(494,136905574113449),(495,7583834161),(497,14295916658),(498,113813144912019),(499,120410819158130),(500,117112149532786),(501,14698569842),(503,14161174642),(504,120410684416114),(505,981901281160478835),(506,11142342363015744405542),(507,34458075608697675058839570),(508,309519165923766780676683456544),(509,1139543212648005808),(512,10134569024),(514,124259512238194),(519,199027308986435),(528,12987052816778052313120),(531,297135835857880420980431011864),(533,123709756670152),(539,1139534415481421978),(540,121510196109427),(541,123709286899872),(559,2515266406971510306941989988876316),(566,9335169526510470668403),(569,148570637919755583192276615182),(570,136354475212833),(571,1085491219147604110),(572,91281499948405366939050026),(574,1080943082922696719),(575,1835041),(576,1053962164874338334),(578,1135030266232520860),(579,12987016787981636993041),(580,136904768381079),(583,279807093454649707523289243680),(584,127558852616358),(585,8855419053355559501905),(589,138555109982332),(590,124258908258418),(592,896344759624742151614636867626),(594,1745043),(596,14094557385),(598,136902889504882),(599,129208120270962),(600,15705358563),(601,15436898419),(602,15705333875),(603,37782326473739374294351901),(608,579423948580465089406480007313),(615,139104932921525),(616,8634062612682207576178),(617,11142914397690499817514),(618,797231703320174735),(621,1040455772897853591),(626,139103389261938),(627,9335173996571838972018),(628,279807093454505574191325200401),(629,13282196222757367775272),(635,1058466873409249419),(637,126458133069938),(638,936862535235281035),(639,1080992019109970070),(640,623996742093032377856596467912),(641,9150666051479267508390),(643,10551803340134145040398),(645,120960977133715),(646,1049462423068196978),(648,71335294367430789385797746),(649,100955857835763100998164494),(653,10067533938),(654,5111736740242307566282292647551008),(659,423402998674928286149736914961),(660,109412398870107956041179215),(661,309512515282083774287235506198),(662,279805884528870633537433624608),(664,136129065463146919049809389030130734678022),(665,307042076882487431396084695084),(666,7383693401798483610300883088785451),(675,14508844018487257410486286),(677,14508844000472858901004305),(678,9187564043223227007144),(681,10551830369978246414353),(682,111234162421339913628229664),(686,34155069282443883503108113),(687,14094557319),(691,132506252443860),(692,9187564043225106022514),(693,9298280541963484291187),(694,309520072249192106574746091552),(696,517286689366230118061172669833153459150879),(700,7343088965789655503642497999257626),(701,134705409843314),(702,76171477279255118063509618),(703,1139547610090717298),(704,134155586650226),(705,134154512908402),(706,111225787599529898595065903),(707,9298239956232201437214),(709,277331515939561726010775109666),(711,9664208929),(712,76473745650164372164190415),(713,94905288935630121780789279),(714,139104933027954),(715,136905641074802),(716,1121528813870030962),(717,139104664330354),(718,139104664068210),(719,11585609240453465915439),(722,19646778751849431402987537),(723,9335137989766931775669),(724,9150688572223633391731),(725,5111761499046967536022721348763664),(726,129206643695786),(727,2535585955985303166299219354181646),(731,213863065600102),(733,8080619774019407945867),(734,15033663521),(735,708169410360348741612343779360),(736,1062978718636040331),(739,9187460449436949430387),(740,1117024664419352673),(741,96723363809133163582980128),(742,1135030266030170142),(744,128656753188978),(749,1058472920723611787),(754,8117414163180929843339),(755,23879015370789649801011222),(756,41875550200192758054972048994059280416),(757,16712081577),(758,15200626076826045120544),(760,1080987069696835665),(761,14020088509201847386163),(763,8523328098445674242163),(764,14351864145614343323654),(765,264946674421302465400494309390),(766,14499438098204019736582),(767,4746638510286148389512016805707790),(768,14315123789751604543522),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,9187564043226246914162),(773,3514655),(774,3547451),(775,120410416423026),(776,13023964301730452537376),(777,132506252435616),(778,2203913),(779,12322933991431280402446),(780,1080984870673580113),(781,91276150149420264703877134),(782,3350797),(784,3481873),(785,3514641),(786,3547409),(787,114363102224523),(788,1765424249612419078),(789,61146921975065661993044060364001869858),(791,113813212414094),(792,623992507273499880329457172502),(793,14206428078128464511811598),(794,2535585955985303143781221217329166),(795,136345952133150),(796,3416349),(797,14020088509750529499165),(798,282282671486287056044931940383),(799,16643940416),(801,1085484072321990795),(803,1085494517681971314),(804,3547423),(805,1139547609620979900),(806,14647165183078376472610),(807,1062974317032202355),(808,14499591248083033849922),(809,219910379552870),(810,1695879),(811,1117021357562404921),(814,3350823),(815,3186987),(816,3219755),(817,136904768807138),(818,19647258394225192691089440),(820,3481903),(822,34155991687194967395319822),(823,34458075442046894512341010),(824,1139547607003398258),(826,4427745561524495081490),(827,139102919499930),(828,3383611),(829,130875075059018910893596686),(830,8855491033430806093867),(832,126458870571104),(833,9298276029017134923869),(834,3350845),(835,80273610948675),(838,1080977166776803392),(841,3547457),(842,3187015),(843,120410080493682),(844,215512333041766),(845,14647165200672710262850),(846,222109402808422),(847,14942313105852063088706),(848,15052993570294320398402),(849,3219811),(850,1058459725644046478),(851,1837524727892598790),(852,3187019),(853,3219787),(855,3318091),(857,1053963273782313099),(859,3481935),(860,1139540462124204220),(862,136905372786869),(863,990912328639283339),(864,9150620974240502358075),(865,123709823811791),(866,1135044010866016371),(867,16712106135),(868,121510330515570),(870,1121528814205984976),(872,9298244509318241714379),(873,41875550224929795667250472380984057888),(876,1058460275534078091),(878,1053962173465305238),(879,80273610948638),(881,1035908187906162790),(883,91284746525813397331984424),(886,1040445326798995570),(887,27808651491857247890653210),(888,34156139382775536758947882),(889,579418203821215273038163435562),(890,1562807901146923050),(891,13577312604387119996975),(894,279803768576604364068803043350),(895,1121528264047370354),(896,126458669998286),(899,109416679050661412314103857),(900,1080944184179867760),(903,297140974714950986839901093940),(904,16644882496),(905,810742502202245148),(906,224308426063974),(907,1116972981198831736),(908,1053922586415644778),(909,9298276030116244635762),(910,123314123386405014953541657),(911,9335137985368885264541),(912,264946674421302480245042307086),(913,15503999111),(914,132505044336841),(916,15503868111),(917,1121528814071357554),(918,37782916774041237999403034),(919,4169432591649756012561),(921,15503851727),(922,1139547610761887858),(923,119857236893723),(925,132505983885488),(926,119860660609139),(936,1067469673812541582),(939,136903292002418),(942,80273610948632),(943,123709756645490),(952,76171477279255118197964914),(954,9335169523761758765171),(958,119860996128883),(959,124259646742642),(960,1085494517749563561),(967,126457931768014),(971,18136064199188913963900942),(973,1058459725644046351),(975,98968060395688),(976,16644882547),(987,995408780903792754),(990,309514329630138468605683433504),(991,24181431293125797785845777),(993,80273610948666),(995,80273610948672),(996,11806208973589243494429),(998,927821796849270862),(1000,981864992377716826),(1002,1008886590141939808),(1003,27808651527870649867649038),(1005,415996215951816120403678511153),(1006,1085466478122246202),(1007,579423646275164624718456815648),(1009,1558361475654434842),(1010,66196141712057802028720186),(1011,136355147202666),(1013,6775072593529606585026371066912782),(1015,1135006073687965820),(1016,626472622171603138407065878735),(1019,9187577554573878026354),(1020,1058472919582457970),(1021,1121528813870293106),(1022,37782916774043986778521632),(1023,9187518995683692052594),(1024,121510196502728),(1025,15032860705),(1026,5111746641952664290868051273179168),(1027,14698045554),(1028,127558852591751),(1038,136343804395577),(1049,896338411952406284201147883550),(1058,623994323392437524115029753886),(1064,37781108803955435071840270),(1067,119860592492571),(1075,104576031409769848825667615),(1082,539789007449265794708884676622),(1088,10552519480644684996622),(1093,76473450479738995181469876),(1097,18777536180887004683810397234389057567),(1100,4868332964277222529890815106695200),(1103,594273483849566670856806195226),(1104,36225641371038893187085602948143906847),(1106,14698463346),(1107,131951059410974),(1108,124259109585010),(1109,9664602161),(1110,12322934001327489499206),(1111,309512515282083774287235506190),(1112,113813011112078),(1113,122408351372412926619615298),(1114,51683349887643250088689678),(1115,3383583),(1116,2629919),(1117,9298280541963484373107),(1118,1139544860908748956),(1119,1121528812528042168),(1120,1008919572671488015),(1121,1117024664016519257),(1122,10551947470165694996502),(1123,12322785372643577421855),(1124,94017909022854),(1125,132505379938511),(1126,1292568830941724704),(1127,1008859099196284955),(1128,9298140911124588765262),(1129,3383599),(1130,12986944725439260139551),(1131,1035947767907999771),(1132,136355548913776),(1133,34155991763778153507848224),(1134,1080977167783157775),(1135,1080943081916342302),(1136,139103388999794),(1137,1058466873409683663),(1138,1204338),(1139,1121525515335311474),(1140,139104597278781),(1141,116562259992721),(1142,138548934615101),(1143,9298280541963484111028),(1144,1121528814138876018),(1145,1139531664151781490),(1146,309519165923712734181814820878),(1147,11806425149669892284448),(1148,2482463),(1149,986402131270672523),(1150,127008224387187),(1151,10551947470165694996494),(1152,1058466319492538482),(1153,1080917242319331386),(1154,11142315338119512449038),(1155,129207382007922),(1156,15033565217),(1157,8276094665860160089353458796740640),(1158,132505044328587),(1159,119860794826867),(1160,1135043461982617785),(1161,14027399318),(1162,8892366588004559020166),(1163,14508844018487257410519054),(1164,1135044011469906035),(1165,16711590002),(1166,309514328670813196232205615135),(1167,995363693812990016),(1168,1139543212648366288),(1169,1085493969134780530),(1170,19647258394216945615552526),(1171,990912325082046578),(1172,132506252337312),(1173,309517654212945806846964482062),(1174,3514721),(1175,76171514195260713998024819),(1176,1445708812874547232),(1177,29319845686888028321480733),(1178,1135044010866090099),(1179,1139547610090455154),(1180,1292586425543950368),(1181,9298276030114096889970),(1182,707150362641645626),(1183,3383643),(1184,14697947250),(1185,2842939),(1186,3416379),(1187,134155586986098),(1188,9335169526508390031475),(1189,1134987379708313724),(1190,139103322103968),(1191,127007553347786),(1192,139103322218696),(1193,9335038906177552965786),(1194,29319845722916825407553568),(1195,1139547610761625714),(1196,15168348274),(1197,120407999996018),(1198,14698070130),(1199,3547439),(1200,139103053766856),(1201,3416445),(1202,74957828291418468139728920),(1203,14315123807345938333762),(1204,1139547609687883890),(1205,139104932528242),(1206,1139539913844629618),(1207,1794195),(1208,1139543212446843085),(1209,136904365744242),(1210,1032495794575179479632694444058),(1211,15167807602),(1212,19647258394225192422604814),(1213,3383631),(1214,126457662562382),(1215,3416411),(1216,136353267212366),(1217,1099007517198532722),(1218,114363102470286),(1219,139104932921458),(1220,2744607),(1221,1103508916930207859),(1222,1139543210634641553),(1223,111610095067270),(1224,124259511984242),(1225,990912328639307915),(1226,139102516559986),(1227,1035913683047817277),(1228,74962293205176722878677106),(1229,1058462474557808840),(1230,19647110820264355939139598),(1231,1013424829016227954),(1232,14508844000472858901004302),(1233,8634067138824910782578),(1234,1080987619922919581),(1235,120960977551474),(1236,9335174026808475754610),(1237,1040451924674576498),(1238,126454307012635),(1239,3481969),(1240,76171514195260714602004595),(1241,34156139261156903793066016),(1242,1135030266030686301),(1243,1135041810433212531),(1244,1058473471284396146),(1245,3383659),(1246,94905289007684416478355482),(1247,11806208971939372072977),(1248,19647110820272602746191886),(1249,138551150149809),(1250,1135026959375114270),(1251,121510733349021),(1252,101716705247376),(1253,37783211921949166198521888),(1254,132506252378321),(1255,2089335797133173826439968242941962),(1256,71635385522569407101362208),(1257,11142315338119445266446),(1258,19647258394225192691040270),(1259,15237370936287136309265),(1260,1013431426018943090),(1261,9187564039926436831346),(1262,136347495784491),(1263,34156139369260888915304480),(1264,9335174030107010637969),(1265,129207784136843),(1266,34156139369243294849949728),(1267,129207784038539),(1268,1139543212648317098),(1269,1139544862318485724),(1270,1139531116342493384),(1271,128108541395150),(1272,3481963),(1273,139104060407989),(1274,109411771653779054783848495),(1275,3416427),(1276,4594123671356724958304684588397862394318290969),(1277,76473450484245341574242449),(1278,20771479611373918284407259527203119136),(1279,132506252443855),(1280,1058466323049865370),(1281,138548934582331),(1282,131951059542065),(1283,1080943079768596527),(1284,14020088508102268911676),(1285,16712106089),(1286,13893181590),(1287,1020159315623764066093530308640),(1288,1072180602567601174110311768096),(1289,127007486197902),(1290,114363102093451),(1291,116562125750471),(1292,123709890977992),(1293,827014072462927765582614159391),(1294,12987503185538090393632),(1295,569516196545891767376484769822),(1298,74961075593972016821092472),(1299,9150670557827942711496),(1300,103915929870492),(1303,58828167438379),(1304,1121528813870399695),(1306,5050629510475226618364532559044640),(1307,16711614569),(1308,16710967353),(1309,1121530463741853896),(1311,1085491219147604166),(1315,1139539913039519898),(1317,8892393622246639878282),(1319,94904624852840169098043423),(1320,309514329630174494103362068497),(1321,123615100291544634567647238),(1322,98416760938634),(1323,27808651491856696322809878),(1324,262466865186225991416331452422),(1325,127007620407462),(1327,1292566082363932698),(1328,11806479192865420607517),(1330,9298244509318241820880),(1331,37782916774058281973399612),(1333,13356005721448725102666),(1336,29319698112917294823981070),(1338,1121531012893655225),(1339,7785453852792479875210),(1340,2312459644815663563120083462258719),(1342,127007687565462),(1343,12765709902292852490266),(1344,29319845736440270149648410),(1347,1139539913509298381),(1349,13577312604388663763017),(1351,29319698112943136233275424),(1353,29319698112917294823981078),(1354,13577312604388730871887),(1355,132506655146153),(1358,11806479223652350337056),(1359,76171514199766512648708300),(1360,1085496717980950733),(1361,1720499),(1362,15503868039),(1364,24181431311140196295327758),(1365,23879015370781403396653070),(1366,120410684883144),(1369,114859759342597481028821024),(1370,309517654397557380915957006361),(1374,127007485673606),(1375,1139547611030405333),(1376,1292583126337929242),(1378,115462614106247),(1380,136905573589143),(1383,126457931743432),(1384,111225344855148633803726895),(1386,15906644173),(1388,130307229122760),(1389,136904701657257),(1390,1562802403186180128),(1393,136905574195431),(1395,76473745650166570851860680),(1397,37781330205425513064038426),(1399,123709890822301),(1401,1085491219280551951),(1403,37783212016548400826384464),(1404,123709018407069),(1409,16980582581),(1410,5050916748228279694518374927663136),(1412,11806208973589042167833),(1414,1720391),(1416,122105197422654854925770786),(1417,309519165813032273038830600224),(1419,1508759207657734176),(1421,34155991763780352531103776),(1423,3514715),(1426,8707921672962785788108),(1427,120960977551507),(1434,15101173963),(1439,1085496717980852429),(1441,279803768576604378913216659487),(1443,130306826453197),(1446,127000640020519),(1450,1878069771875614780),(1451,1013430876330262673),(1459,9187564032779745624237),(1460,9335174027361318961352),(1463,139102986313901),(1465,4612208486017445355549),(1467,932325396946477102),(1468,1292568831210225696),(1470,1139544862318485692),(1474,1228883),(1475,940931153109499728499986358304),(1480,277331515939597768003812868140),(1484,1121523866068074694),(1487,1878069771875745852),(1488,13577366650333239771216),(1489,1139539913106366621),(1490,986403230916870298),(1491,34155991687204313848217632),(1492,12765709898993713274909),(1493,13577366650333038387277),(1494,1139547606466494494),(1496,5050916748228279694518374927654944),(1502,127558852591785),(1503,10551947481162623221791),(1504,139103053611165),(1505,1139540461520126109),(1510,8265082710607321956496),(1511,11806461196059701379097),(1514,132506655146185),(1515,19647258443765338347929626),(1516,1558327940617035802),(1518,136904701657289),(1519,127008761258150),(1524,16711999657),(1525,1135043461982617789),(1526,37783396411922745173442592),(1527,132506655015113),(1529,15503376519),(1530,1139543212648186057),(1531,29319845686869884500394006),(1533,1892487),(1535,1072082975572320985181528924174),(1536,98416425255046),(1545,1139539913106604205),(1546,67707557569739948162424879),(1547,11806479192865622130720),(1548,127008761307302),(1549,986402131404865678),(1550,11806479192865622065184),(1551,136905372786914),(1553,127007821758663),(1554,9298172442926029996188),(1559,986399382491603098),(1562,37783396411922745173434400),(1563,1058470171206344843),(1565,123616834470152191827386402),(1566,34458075464564892649193490),(1568,1080943079298834479),(1569,72543814313632103021019278),(1571,15503843478),(1572,127558852665510),(1573,15638012054),(1574,96718677547955175890878481),(1575,113808983597131),(1577,1121528813870399654),(1578,1013431426086076573),(1579,129207784546474),(1581,113259361722383),(1582,13577312602188029493265),(1584,1188999232510689289),(1585,113260167282715),(1586,131951865233435),(1588,1085496717980573866),(1589,12322934001327489499150),(1590,113253993013263),(1592,98967590600762),(1593,98967590600734),(1594,98967590600768),(1595,1139547611097038878),(1599,2398346971400487747601),(1602,1139543212648366256),(1603,12322906976431257542670),(1607,2957607),(1609,127008760971369),(1613,123709286916241),(1615,1085496716369961130),(1618,1008923428546789520),(1619,932325396946477086),(1620,12987016787981905813536),(1622,13577348635934797389872),(1623,1085466478122246174),(1624,132505379938449),(1625,155186539809360769894013406616960666820642),(1626,1121528812594897041),(1627,13355929156955920621615),(1630,129208119345182),(1631,15771574302),(1632,136903292166328),(1633,36271648864107700828045351),(1635,129758144315435),(1638,12987016787981637378080),(1640,68009493840745369252798522),(1641,1022604971449958754996294475818),(1642,9298086833846011830353),(1643,129758144512172),(1645,9298240006262598221958),(1647,1116991675178483832),(1649,13355924648408021327914),(1652,15637487750),(1654,124806650757288),(1655,86446239810629487265308694),(1661,1012654900665982928595003260938),(1663,1657454962584387632),(1666,127001244287006),(1667,136904432885932),(1671,1053941280395296874),(1672,2292167328366708793777896890294289),(1673,98967590625448),(1674,927840490828922958),(1681,2398328957001978265617),(1682,1720343),(1683,1008905284121591904),(1685,225322920576877649162462814222),(1686,1035926881885814886),(1689,32342160285471893740584991),(1694,11806425149670160719904),(1696,1621361843598065703),(1698,299613830707999702000601530415),(1699,131951059410991),(1701,12322861933837510909966),(1702,86441553675605619815735313),(1703,11585483105583132950578),(1705,123315045737123898500644930),(1706,1058466873409659027),(1707,252561531298705554139634548742),(1708,1445724207648178236),(1709,1085487920612253835),(1710,117570471193471488694116358),(1711,1139539912234213546),(1713,1085496717511073962),(1714,123705796829329),(1715,13577312602188029632529),(1716,34458075608697675394416658),(1718,18136064199188363872485390),(1719,106390084321065885076029457),(1724,1121528814205984849),(1725,8892312527214696603738),(1729,1085497268072161446),(1730,1360184397399375886),(1732,122406174417886809864421391),(1738,129207784661199),(1742,11585037196439035723823),(1744,6368958896100940945220405467365416),(1746,101167016362023),(1749,1085494517279621265),(1752,16712007737),(1754,86441553765684210439553055),(1755,11142306355109513519118),(1756,1085491220086784157),(1763,8043483056850581823504),(1765,1002758937318736161087940681743),(1768,10551893420373096783894),(1771,15571148998),(1773,23878683284360327426474001),(1774,279807093454708262015361998880),(1775,11142761224169368928294),(1776,104576695564622343550132250),(1777,9298140877039728304144),(1778,8265136755452319170704),(1779,9298239962829606625341),(1786,8043708243427744768027),(1787,11843219566322291834911),(1788,1059696320886729280101571313679),(1789,136905372786872),(1790,614091105900292572028834799814),(1791,139104932765880),(1792,264946673867810079443064709137),(1793,8080601732130087682126),(1794,136355146301483),(1795,1085494517749383337),(1800,702640713217089569),(1802,8855491110951476633678),(1804,16644882462),(1805,1080962878159519856),(1806,539769061058762446553242501160),(1807,594245071879327059109264850984),(1809,9298212975316300472413),(1813,126458467917914),(1816,309517351944682983435171766286),(1818,123159932780577),(1820,113253590360079),(1821,94909975115782900746747951),(1822,91282533384915406173888526),(1823,1080992560945946667),(1824,128658296430698),(1825,10551974491763392094230),(1826,1414224295265525786),(1829,106394622792125094088638496),(1830,136345952133178),(1831,1135043453861503065),(1832,9298275991627162722397),(1833,9298086840441269624910),(1834,9298239962829606887517),(1837,940910601039015841510602686524),(1839,1139543212648317100),(1840,86445796863591736867545110),(1841,1135026961186545691),(1842,1085481873164558512),(1843,8117414155483744403483),(1844,5301854223),(1845,16644882490),(1846,86446239531406310368337942),(1847,15234949258),(1849,131956831314032),(1851,136349106462736),(1854,86446239810682816666394656),(1855,86447051521447660141928462),(1856,1135035757279698987),(1857,1139543212648317117),(1861,1117019710979915896),(1862,648571678091763770),(1865,74961481197161656525832312),(1866,12322888955985366671374),(1867,111527207249060129654824974),(1871,8670987639219748421766),(1874,136354878668890),(1880,37783101309046414865981457),(1883,15571149001),(1884,11584825526706189361181),(1891,16175128777),(1894,986399382491603083),(1895,138553901154425),(1896,66526963769408),(1903,1085484072322023622),(1904,911220587444230069240163860512),(1907,1139531116342124698),(1909,104580717454789893650120730),(1911,94909827478717237681414170),(1913,11806713413031996907552),(1914,1134992874514653248),(1915,103916265373852),(1918,1080943082922844193),(1928,12765561280206010277919),(1929,136354878570574),(1930,27808651527885493341773846),(1944,7181131819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c13e898b0ba5 0x1ce43ac80550f72 0x1b7c030894f0732 0x287c01680230f4a) (w 0x137433645db81a6 0x28c415c819d0f6a 0x176c25a42b99832 0x1d6402a87b90572)) (q (w 0x1b7c030894f0732 0x1e941168a1f005a 0x1fc06980230e72 0x211413e896a8573) (w 0x1ee415c83eb0c8e 0x253c3ac839900aa 0x1ce43d2816b143e 0xb401186df00c2))) (q (q (w 0xc1c120402d81a6 0x43c486800880ab 0x195436f8125093e 0xd441c7406181a6) (w 0x105409280610efa 0x18606986550dbe 0x5ae14485d303cd 0x16c45d38a0b0f71)) (q (w 0xf042c788a702d6 0x27fc3da849f0732 0x1841f18409080e 0x2b242fb40618f4a) (w 0x1ccc57183d70126 0x16d42d887b10f72 0xbb417783e30812 0x34c32a86df00c2)))) (q (q (q (w 0x90647584fc82d7 0x12c44b58279126d 0x3643dc42798b92 0x1ccc1958023130e) (w 0x90446f858704f2 0xd4c17883f30f66 0x1eb43d2834706a2 0x190c3da806108fe)) (q (w 0x34c32a86df02d6 0xb41cb4241882a 0x105412080610f5a 0x24c4758390805b) (w 0x1b7c0b58241005a 0xb60698655082a 0x7144a5822f1839 0x1c5c3e18edf09ce))) (q (q (w 0x16d42d9868907c6 0x1b8c0a98143116e 0x64455e81930eba 0x24c5bb818f0f8e) (w 0x34c073839700fe 0x14840f440618caa 0x1804262865f0aae 0x5d460e8815102e)) (q (w 0x14642628cfe82d7 0x15620c8c631111e 0x14641c7851f0732 0x25ac73589050fce) (w 0x6c40f9816b0322 0x151c144825f008a 0x34f446480971342 0x19a44d78a0711ee))))) (q (q (q (q (w 0x50c45b86890c8a 0x9e4740416b80fe 0x209c405802f0176 0x11fc0b585471052) (w 0x19540738399024a 0x22ac1c78edf00fe 0x25ac44e416b8046 0x267407b82af0512)) (q (w 0x20c477e881b124a 0x351c03f80e702d6 0x156a0b5cedf0046 0x26bc0c8cc4909ba) (w 0x151c322819d1c7e 0x11fc1cc81431342 0x5ac02a87330ff2 0x232403f80e707d6))) (q (q (w 0x1840118d470caa 0x2e9202acedf005a 0x39020b5c73314b6 0x16d440b8d9503be) (w 0x6740b581938966 0x24220b5c9a10a8e 0x1df40b581470876 0x25c6a3805500ba)) (q (w 0x19540738edf0046 0x15603f802d00c2 0x228a0b5c9eb11d9 0x1e64434894d1752) (w 0xa2409d85d302de 0xf64492899d054e 0xb40a1864112fe 0x644416413b81ce)))) (q (q (q (w 0x26bc51f813b1062 0x26840ce81430c8a 0x15c2d885b50046 0x102c204840700ba) (w 0x1fc016806107c2 0x4ee02a83e301ce 0x209c414814f0f09 0x22fc60c87a08323)) (q (w 0x26740b58289096a 0xf5c09b8191124a 0xf8c1cc813b02e6 0x17402b89a1033a) (w 0xf842058409080e 0x18402a82ed05de 0x1fc016802301ce 0x4dc0ae413b871e))) (q (q (w 0x371c24b415d828e 0x4dc0c88c15045a 0x28fc1c781730732 0x4ec45b8d470daa) (w 0x15c011815d0286 0xb403080e700ba 0x101c20583e100fe 0x18432a809700aa)) (q (w 0x2b0202ac397005a 0x1cfc73680618232 0xccc00b83510e8e 0x16d44828816802f) (w 0x3b840f040979c82 0x232c1888e3f0ab6 0xe6404b83e305e2 0xc3c3e8409782ee)))))) (q (q (q (q (q (w 0x25c1a9834f0f86 0xccc1ec85a50a96 0x19a44d78d2304be 0x27c0ff88b70d12) (w 0x20c2a986450c42 0x5c63f822d0732 0xc3c405401787b2 0x1d041a88083104e)) (q (w 0xccc1ec80170f8e 0x17dc52d86ec802f 0x5c55e8305012f 0x154317839501c6) (w 0x39c069802d0caa 0x18603088c4802f 0x19544c780170045 0x16d440b401780aa))) (q (q (w 0x171c04b87a0826f 0xe5447583e3050a 0x5c049827d01a6 0x1f4200bc05506a2) (w 0x54c3e18061075e 0x1f1c55e875d0dc6 0x195402a8333002e 0xb406983d901ce)) (q (w 0xb650282d2802f 0x202a00bc415002d 0x125a02aca0311da 0x10c204bc7491bc6) (w 0x28ea069c9b504e2 0x2cfc191413b8b2a 0x504093806a82bb 0x1ae311860b013e)))) (q (q (q (w 0x1ac335809d043d 0x1a84328861d0dd6 0x156c25d85250a46 0x8c40b183fd0ab2) (w 0x3040408c60813b 0x5040508175004a 0x18945ff821f0286 0x274386895f0c92)) (q (w 0x2061188487092e 0x180c32d84c50345 0x5d401280c10366 0x50c0a080a10ab6) (w 0x192431289af043e 0x20437086db12be 0x185401f40818462 0x80c0e080f300d6))) (q (q (w 0x121c24b85590ab6 0x1c0c04f80a10286 0x234c311860b125a 0x203201fc2310cd6) (w 0xb7c01f806b920a 0x8c404082e1000a 0x143c0ef880c800b 0xb7416c866713ee)) (q (w 0x5c623403f80d6 0xb64160406b8e52 0xb6406f408185b6 0x39c5fb409d85b6) (w 0x54c3b2409f8832 0x1d0c6b2883c81bf 0x1e9c0a4815702b6 0x27b2079c1471046))))) (q (q (q (q (w 0x49e1f5834f0c1e 0x22b41d08165162d 0x1194238883d0f0e 0x55e16c82d7088e) (w 0x1a1c50c89070d65 0x2a94452896f0602 0xab45eb416387d6 0x524406878703be)) (q (w 0x21044118103023e 0x5ae39a884882cb 0x33020b9c5b3107d 0x1d7c20c84ad04fa) (w 0x16cc42341b187d6 0x58c41f81b10367 0x6c62348ae682c7 0x212428f81570e69))) (q (q (w 0x8220e0ca6b0a12 0x264456d868706aa 0xfac3ab8aa5095e 0x2034721878683c3) (w 0x1a1c07389010f4e 0xfac0b1883d0832 0x15fc42441f392de 0x7cc42084b114d6)) (q (w 0x1aec32483eb05ba 0x20f445686b513ee 0xb5c42182d902c6 0x70442041f39282) (w 0x208c16e81f303c2 0x20f445686b513ee 0xb5c42182d902c6 0x78647286868383)))) (q (q (q (w 0x29ac42481570d66 0x1ad44fb88231082 0x211c2d9883f154a 0x58c41e88ad0382) (w 0xb7442182d705b2 0xd543fc415787d6 0x12bc4c8868712b6 0x16cc41f8aa502ae)) (q (w 0x55e1f581c1108e 0x27e2238399013d 0x56c04f8a1503c1 0x280456281030f4e) (w 0x20f4411834f11c6 0x55c41c83eb02c6 0x1fd411781648383 0x157c34383510d2e))) (q (q (w 0x55c41c81c10ba2 0x55e411884307d6 0x40c50a809f0f4d 0x264c47d86971c22) (w 0x208c4868d5b06a2 0xfac0ab8163107a 0x39c2f387f4813f 0xb5c3d3815b12ba)) (q (w 0x58c41e882305b2 0x1a1a04fc09f1072 0x27e04f894112de 0x242404e844d15b9) (w 0x182465a8399107a 0x17ac424854d0ad2 0x13b42cc87fb130e 0x2fb20abc09f1076))))))) (q (q (q (q (q (q (w 0x2fec3434163889a 0x9443cf8c6903d6 0x5962578a97049e 0x111c22685671079) (w 0x66466b851f14ce 0xabc0b288a91276 0x208c16d82d91092 0x55c406809f1076)) (q (w 0x25b44454157895e 0x55e04f84af02ae 0x1fd43d380df14f1 0x12fc04f883b1046) (w 0x20e440681571082 0x6a416740df80d6 0x77c37a808082af 0x6c04c41658f4e))) (q (q (w 0x27c2d988470266 0x20320e0c0df107e 0x1134411815b170e 0x24fc39386cf0d26) (w 0x1e9c04f883b013a 0x7044248173108e 0x284204ec83d01be 0x24a4367893f028e)) (q (w 0x248c2238099085e 0x20ec41182db05b2 0x212404e80df013e 0x37c41f81b30382) (w 0x3cc187409d901a 0x73c0b540df8f4e 0x23ac41e87431886 0xe4c3a88399024a)))) (q (q (q (w 0x27404f883b1046 0x37a04ec839101a 0x20ec16d82d900fe 0x18206fc80d013e) (w 0x10643d380f301ce 0x203416d82d907c6 0x782030c09f1076 0x195406f809d06a6)) (q (w 0x2102030c0611072 0xb7416c806102ca 0x1fd404f883b101a 0x16cc035883e80c3) (w 0x18641c8061108e 0x1b2c35b80ab0fe9 0x203404f883b0102 0x1e9c16c82d700c2))) (q (q (w 0x2061568eb880c3 0x27603085b5107d 0x29dc220409f80d6 0x271c1aa80df8692) (w 0x1e1c0b2c33b185e 0xc3c08181091076 0x179c04880e71556 0xb5c406809f1072)) (q (w 0x1e9c0ad82db05b2 0x56e04e883d1046 0xfe411822f007d 0x147c0ce8d8504c1) (w 0x27dc421840f18a6 0x1ad401f884712be 0x2ac04885b10d76 0x210425a809f1072))))) (q (q (q (q (w 0x18416c82d702b6 0xfe3fa809d0f4e 0x20ec3c3846702f5 0x40c4068db50a0e) (w 0xfc2f38aab01ce 0xb5c1c486bb0c92 0x1e9a01fc7a705b2 0x20e201fc03f0122)) (q (w 0x1fd4079803f00d6 0xc14167403f813a 0x276092816080c3 0x266a04fc511093d) (w 0x12bc04e809f05fe 0x127a04ec0c900c2 0xbbc3bf8b250716 0x18425780c9013a))) (q (q (w 0x27e2578958813b 0x26e412781a70411 0x2b6404e40f3895e 0xc04030409d813e) (w 0x45c0a04061813a 0x3a467d408b8116 0x131c671409d807e 0x1b2c35b89f10156)) (q (w 0x276c388409f8672 0x4643798a7f1052 0x15fc38841178f4a 0x12c40ef8117106e) (w 0x10a42828eeb07b2 0x20b208bc7a50232 0x326c24f415b8b6a 0x3ac4414874102c3)))) (q (q (q (w 0x15fc27d883714fe 0x45c1ec88310e22 0x46404f8eeb0132 0x20b421483810f4a) (w 0x77c0ad85050962 0x264099409f8672 0x5ae6588562822f 0x14fc5818be918e9)) (q (w 0x5ee47384ac82e7 0x524229809b0fad 0x202c3d281190f0a 0x11343468a34834f) (w 0x69c4d2882908fe 0x147c21488fd05e2 0x14ec4188173106e 0x1fcc636817b104a))) (q (q (w 0x24d20d3c54100d6 0x6ce27b89c709e6 0x50432089630be5 0x52402a810910a2) (w 0x25bc3e381b30f0a 0x1e9463681a7104e 0x202c0b988370a3e 0x15040bd806b17f6)) (q (w 0x5ee5f48c750fe6 0x3bd441384f70759 0x20a43468af7089a 0x13742c4837915aa) (w 0x175c2e988310a9e 0x147c0358bfb1bf6 0xa5c0cc8173106e 0x14c6ab417382f6)))))) (q (q (q (q (q (w 0x29c40608027062e 0x2445a186fd0096 0x4fa013c03f0742 0x23340a0404b96f2) (w 0x360c4b085f480a7 0x87c169819d054e 0x2fc1f08c9a8183 0x44232817b893e)) (q (w 0x69e1f7817e8333 0x1d620d9c3c30611 0x297c09f407b80f6 0x1d040a887a48383) (w 0x21120a8c58f0ec6 0x4640e041cf91be 0x6f607781bc83c3 0xbc20b3c167137d))) (q (q (w 0x2fcc0d341f38676 0x32462b80670832 0x12bc27281f30a7a 0x55e1868156834f) (w 0x441f782b70ee1 0xf8c20c41ff895e 0xf220f9c1f30407 0x351c44f8c5b02be)) (q (w 0x74c09c80b10be2 0x4c16580f3039a 0x12bc4f380611276 0x2202058ccbd0046) (w 0x17a4048822111f2 0x9cc09c85e500aa 0x16040ce858917d6 0x2c40cb824f0a06)))) (q (q (q (w 0x1edc0118539197a 0x3241bb8c3700b6 0x5fc031806703d6 0x754177815703fe) (w 0x18425781f318ae 0x2b6c4b9801280cf 0x7cc62b81eb095e 0x19e0d38067095e)) (q (w 0x55c033897702fd 0x257425781f318ae 0x50c6e5813e80cf 0x7940e140b1807e) (w 0x3ce1798a8e8193 0x4e62be859d1305 0x602064c0c91115 0x5fe2da840512ee))) (q (q (w 0x24aa0e1cc4b0921 0x22743da814d1bce 0x2acc1b6858a829b 0x379c3f0814d0256) (w 0x6dc32089630c72 0x172c3ca889d14c2 0x1ed40a088b70d12 0x1a242e5814d03fa)) (q (w 0x4ae3da8141116e 0x441f681c50831 0xb440db8da0829b 0x74e349860d05a6) (w 0x4aa0f2c22313a9 0x24c460b41f398ca 0x14d467141fd889a 0x22c04e41ff8672))))) (q (q (q (q (w 0xfc3014241827e 0x9ce01f860484c3 0x1a6a13cc03f08bd 0xfc17442b7807e) (w 0xb0601f869e8573 0x1a8216bc03f12cd 0xfc32842d9807e 0xb7601f85f885b7)) (q (w 0x99a16fc03f0bf9 0xfc3874267807e 0x44e01f811285c3 0x273a174c03f14a5) (w 0xfc65942ff807e 0xc1e01f8b90860b 0x3512191c03f1165 0xfc6a9432b807e))) (q (q (w 0xe2601f89fc86db 0x35721c5c03f1b11 0xfc2994391807e 0xc601f8030872b) (w 0x46a1cbc03f0e39 0xfc213411b807e 0xebe01f890a875b 0x620fdc03f03f5)) (q (w 0xfc1b24019807e 0xf1601f83c486cb 0x27e21f9c03f0a61 0x22dc0a0403f807e) (w 0x128a203c6890206 0x564274440b9b72 0x103e1df859082b3 0x12172c3bf05c9)))) (q (q (q (w 0x20bc3d288290106 0x186c16940058e82 0x109e1a88c1a882b 0x22c2217c3510d2d) (w 0x10ee217805d06a2 0x206c41083f91031 0xdd450a43f99016 0x47c1f58011017e)) (q (w 0x2a8c364445f885e 0x2fc21d845f05e2 0x10bc1f58011023e 0x1d34196882e885f) (w 0x8b40d7443b8f66 0x6be01187a50e72 0x117e1a8872511f5 0x1ec44d6826d0045))) (q (q (w 0x1d2c44782af08be 0x10bc2da8817105a 0x1eb222fc06b1ab6 0x11a64148749065a) (w 0x121e5eb8a130325 0x10bc1a887a50f46 0x1cfa248c05d0206 0x10bc1a8832d090e)) (q (w 0x351c248805d0206 0x223c1178aea890f 0x284c7398193102e 0x17408183510b6a) (w 0x1246011845f085e 0x12442da8a131059 0x52402e842f06a2 0x16d403587b08923)))))))) (q (q (q (q (q (q (q (w 0x275403581928977 0x5cc0c944c7885e 0x52c0ef882f0a32 0x131c40587410f0a) (w 0x1e620a5c42f06a2 0x16c473b881f06b2 0x52e217814b0c7e 0x206c3ca83590e9d)) (q (w 0x52c25d41939062 0x24c02f80231a8e 0x52422f842f00fe 0x52e248842700aa) (w 0xe3a1acc4a90b75 0x23ec17e838f9226 0x52c1a88359002e 0x25844a9838e8297))) (q (q (w 0x11142218677002e 0x25821acc14b06a2 0x20c21c7c4390952 0x1ae41538487000a) (w 0xe6446588eb024a 0x52450a88b10ea2 0x36541c7843d07c2 0xd440228a130966)) (q (w 0x47c011814b085e 0x3a7a002c35900ba 0x140c180051aaa 0xfac220414b964e) (w 0xc36186880886a3 0xed429c85c103d9 0x130c1e6821e83db 0xd6674b855b098a)))) (q (q (q (w 0x7c60db81f11879 0x14614f80510541 0xe3e15a81c70bc5 0x18b445b83c9027d) (w 0x1ed21e6c42902aa 0x112470f437f86fe 0x12540fc81b90896 0x99434486d505aa)) (q (w 0x4fc025831f116e 0x3fc07e837f1526 0x10943da8155079a 0x74427f40ff9062) (w 0x28bc4174155930e 0x74616e86008373 0x5a20fccced0411 0x24e447f42658742))) (q (q (w 0xc8407d431f889a 0xb4c16a8ccd04be 0x4fa12fc6890daa 0x2f042d3437f916e) (w 0xeac1e243cd858a 0x10be14488f6884f 0xb0a21cc23b1c0d 0xe5c1f98685030a)) (q (w 0x616075844d0896 0xbec19a869505ad 0x1b544bd8387070a 0xb441198185092e) (w 0x50c07580f505aa 0x1a4c324808b11fe 0xe840a78423083e 0x13ac1ca8a94830b))))) (q (q (q (q (w 0x97a161c2350466 0xb4c2ad85590402 0x22dc00186890586 0x1a54375814105f6) (w 0xb5c16d844d085a 0xe1464380f9092e 0x1aec370870d070e 0xe84211841f030a)) (q (w 0x61658880228007 0x2b4420f84230729 0x1b843868ccd092e 0xe84048822f0062) (w 0xa5c14c80148587 0x4060808826866b 0x1daa216c2df0c51 0xd2c617445f814a))) (q (q (w 0x3561f780d4890f 0x1c6a248c3a50e41 0x47421f44a98962 0x72c021443f87da) (w 0x231a021c0af0166 0x7240a440af9312 0x160a059c47f02a2 0x130e1f181cb8b2e)) (q (w 0x283417e8017082d 0x139e46085fe898f 0x13a63ff82ed1355 0x258227ec1131621) (w 0x13fe099898709e6 0x140e3248dd10045 0xb02284c2ab05a5 0x125407c81850806)))) (q (q (q (w 0x1b5458482d501fa 0xb9a07ec6890c5a 0x11c43c644038c22 0x149625780c88a1f) (w 0x2172298c4dd0a59 0x2bac43c4533919e 0x53438445358a66 0x5dc0ba82208a83)) (q (w 0x1a24073837e8a97 0x209c6da882486ff 0x88433e821e8a9f 0x156622389748aa7) (w 0x1e6422781fb177d 0x1fa44348877103e 0x16f42d8863f1106 0x113c0fd457d84e2))) (q (q (w 0x443e879310e2 0x2514138832f0376 0x19a42a5864113ee 0x62de88810c8a) (w 0x2a5c19981390411 0x26d4069843307b2 0x12fc00084af0a4a 0x19044bf802304e2)) (q (w 0xb4a000c5bd1102 0x95c22d82c1030a 0x108422b82ad0102 0x21a43c5833103f6) (w 0x217c42e8811104e 0x1a2436a854b0002 0x191445b89450cd2 0x8c04888810c82)))))) (q (q (q (q (q (w 0x15f413885bd0702 0x34e1798aaa8003 0x8f209cc5af1145 0x2df44fd85a9032e) (w 0x61629b894907f6 0xb1c169836919bd 0x6160c282a7058a 0x22547028579149d)) (q (w 0x65e011881f0232 0x1a240cb81850271 0x22dc4a2897f13ee 0x8c0488db50c82) (w 0x21a443b8475103e 0x4e600085b10c7e 0x6ee17189f319d9 0x1ad401889f70e0d))) (q (q (w 0x2ef417980ab0d76 0x31c454b84f10956 0x26419c88f305c6 0x46440a87c11032) (w 0x8c04880010202 0x8f609c83810a4a 0xe6463882f30f01 0x321c47982e31556)) (q (w 0x149440c80990672 0x50432286b70702 0x381c11d874c858b 0xbcc46383990746) (w 0xb8c68784f1177a 0x29e4438809911e6 0x50432286b7058a 0xe0425f8525047a)))) (q (q (q (w 0x8c04881390002 0x398c450881e8477 0xe0429981010232 0x207c4508820847b) (w 0x228a162c8131016 0x3f2163c83503ea 0x221472787790526 0x3f636a842103ea)) (q (w 0x1d8c41b842505cd 0xb1c03380e701fa 0xa4c22f40fd8daa 0x21dc43c88af05cf) (w 0xe0416280fd1052 0x378440c40fd8122 0x388c61a42c59026 0x29e4438882f112a))) (q (q (w 0x152c07e8805058a 0x191445b897f0cd2 0x8ec11e81410c82 0xe0425f80230122) (w 0x79207ec0b30272 0x7962fa8561054e 0x1a4c1538bcf0ed1 0x32dc17886f90636)) (q (w 0xc040f2851f0a86 0x2a5c0488bbd0956 0x5401181df09e2 0x149447982e310c6) (w 0x2f3a0f2c3810132 0x33bc3b488b70d12 0xe44151423b81ce 0x19e467789d3004a))))) (q (q (q (q (w 0x2a7434488b711a6 0x1b8421082d71c3a 0x2754114822503a6 0x8ec033886303be) (w 0x115422c80230122 0x79443582af17da 0x204442f87cf0702 0x217471a882710d2)) (q (w 0x6000813901fa 0x3212012c5b1103d 0x28a42048417099a 0x17d44f987750bde) (w 0x61429b80c904aa 0x25fc4fb8689032e 0x36d432088b7128a 0x16c431f82170046))) (q (q (w 0x3f601280010702 0x258c0e4812d0f31 0x190473b894512fe 0xabc0118db504da) (w 0x4642d8863f1146 0x2cc000802501fa 0x46c18986a681fb 0x1a2407580ab190e)) (q (w 0x59c1168d230d76 0x1d8440e873f06ca 0x24471887830392 0xce408588210046) (w 0x20543e0880b1032 0x407e8061097e 0x22bc14980a48273 0x20bc44a810b100a)))) (q (q (q (w 0x4e4011809114f2 0x3f40308381097e 0xf4425340fd8002 0x407e814701c6) (w 0x209c0a9876881c7 0x376c0e4874681fb 0x8c04881df10ea 0x2044085886b055e)) (q (w 0x18443180fd104e 0x38c00088690b62 0x38e4a8849e8003 0x3f603580011301) (w 0x42e1f18aa31329 0x39c2bd88e903c1 0xbc209cc41b082e 0x4e418084cd12e2))) (q (q (w 0xbc411c898c8273 0x238454b8bd51a2a 0x2640858cb10272 0x8c700874503be) (w 0x1494429880f104a 0x2ef209cc00101fa 0x1ac09c415389e2 0x216c4688bec8273)) (q (w 0x77c14980a282cf 0x7244298789014a 0x1d140b3884d00c2 0xabc42c8023065a) (w 0x203c42b882510b6 0x1ac09c80fd0002 0x9c402a804a8147 0x4e62d8886881fb))))))) (q (q (q (q (q (q (w 0x4051806b1095 0x36401140018166 0x206c0b3c3a10147 0x65e407881f1026) (w 0x156c10e81f704bd 0x8bc44989af0cd2 0x191445b87e90742 0x2446da85b111b2)) (q (w 0x7964c084bf0046 0x7940fbc5b110ed 0x65e00081970272 0x26bc6b3831701f5) (w 0x191402982ab0552 0x8dc1d287bf0aba 0x464042875311fe 0x37dc12140858fd2))) (q (q (w 0x7963cc82ad01f7 0x79210bc8b90485 0x12fc44d80850392 0x401289810b62) (w 0xe52042c139032e 0x1c3424a862b0892 0x29c401883ab0dc2 0x1ac0424139845e)) (q (w 0x65e2288a58810b 0x2120f2c0e71b49 0x2242042c63f0166 0x39c44e81a70c7a) (w 0x1dcc14980ff0806 0x206c04284bf1186 0x444d887310ca 0x18f207fc00110aa)))) (q (q (q (w 0x18444881a7897e 0x215440d886501fe 0x204a07fc0850002 0x8de407881f02ce) (w 0x8e61d0825f0ab5 0xaa411c8c3b0e29 0x26bc34482430556 0x12fc4628645116e)) (q (w 0x69c03388948477 0x216443b823b01ce 0x23da11dc8830fd2 0x1a240b3802305ce) (w 0x8dc11d88c5116e 0x59c31e8870847b 0x12fc11e80e700ce 0xb020b3c2370476))) (q (q (w 0xa4424a818d0892 0x23dc1d383ab0b8a 0xaac154802301b2 0x213c34486d50486) (w 0x984339423d8f96 0x293c19580c30496 0x214c011822f0112 0x231400f80e700ce)) (q (w 0x8f445b867911fe 0x8ec0b387cb109a 0x124c0514167846e 0x40b3886910ba) (w 0x9c2051c0ff010a 0x20744ce41678392 0x3fc0118e39045e 0x10740b387e2846f))))) (q (q (q (q (w 0x2ac1d282f30e7e 0xc435d86cf070a 0x39c0118e39045e 0x1f0440c8339046e) (w 0x28c03080ff102a 0x195c47b4167810a 0x22dc344802314f2 0x28c03080ff097e)) (q (w 0x59c5df8167010a 0x1d14700802282cf 0xabc1ae885b03b2 0x19e479882a2846f) (w 0x214c11b82430d12 0x3fc0b3880f10ae 0x59e04280a300c2 0x21ac62e81d90e8d))) (q (q (w 0x1c3415782710b86 0xc44ea891706c2 0x8c117809103be 0x212c408886910c6) (w 0x3fc0b387cf10be 0x1ac04280a300c2 0x1fc0bc80228147 0x1a2433c8eee81ff)) (q (w 0x3b4466641678486 0x22dc03086d51052 0x1fcc53c8db5105e 0x20944058827097e) (w 0x28c4188835010a 0x6059806b0002 0x2161cd8459092d 0x181c051c397075d)))) (q (q (q (w 0x1ddc0ecc0850516 0x8a411288a3182e 0x1a2436a8415030a 0x220c32288b70cd2) (w 0x1dd211bc0230fd2 0x8ee23885370cee 0xa2c0d18b1112f1 0xfcc1d7423d851e)) (q (w 0x1a4449680850497 0x98432c823d182e 0xabc075809d05be 0x8ec4518777047b) (w 0x4443cc82370286 0x12fc0818109022a 0x8c3f488831302 0xbdc55542378b62))) (q (q (w 0x1abc13082c10682 0x92422b845b03ba 0x7ec15182d31622 0x251415682b10102) (w 0x50445b86890c82 0x91c0ec89648477 0x305c1508229044a 0x61445182af183a)) (q (w 0x1a2436a823b0f32 0x50432088b7128a 0x26042828429046e 0x16c401187e91106) (w 0x207c43b80230122 0x61600085b11302 0x37e27b80df185d 0x1c5a11bc7030471)))))) (q (q (q (q (q (w 0x11045fd823987da 0x39a40a0423b89ee 0x8dc45b823b0206 0xaac156879908e2) (w 0x8ee44d87e9097e 0xe5413c8109038d 0x333419083fd06d6 0x26bc496855b1952)) (q (w 0x1a2434786910cf2 0x10a411d82431366 0xe8444185d90a0a 0x16c444d83df1136) (w 0x260401281850002 0x137435d8a1a838f 0xabc589803112f2 0x226c45183a1045e))) (q (q (w 0x16c404888830fd2 0x71c01281850046 0x31aa0c2c1f71302 0x57c01883330d76) (w 0x1f0440a8e39045e 0x71e011815f8742 0x12bc10884e51355 0x25643b841f78002)) (q (w 0x40fb84af07d6 0x8da0c2c18503ef 0x34211bc6890a12 0xa0c60089b913c6) (w 0x12bc0338157080a 0x14dc1dd8a4a82af 0x61211dc005069e 0x6160fb863f00d6)))) (q (q (q (w 0x28642b383e10879 0x25bc74542479d8e 0xdfc121425586aa 0x1e6402a841b0212) (w 0x286423384650602 0x141a12fc81f0002 0x90c0488689116e 0x13dc3cc82ad0046)) (q (w 0x25bc5fd871704be 0x226c0008185103e 0x61442c8255048e 0xcb20c2c5b10002) (w 0x1d1442d8247855e 0x1ac0c281f684ab 0x61605981f70c7e 0x4242b78e050751))) (q (q (w 0x16c44518799008e 0x7ec7348506808f 0x1fa443b87990212 0x942d889811106) (w 0x2444e941f7888e 0x2f5212fc859112a 0x8a130c185096a 0x225445182798712)) (q (w 0x16c446c888310ee 0x11c44e38261004a 0x7de0c2800103ee 0x7de0fb85b108e9) (w 0xbc2130c3e10001 0x11b41ad826117aa 0x9860c284b50002 0x16c40238e5110ed))))) (q (q (q (q (w 0x614012826100aa 0x121c556402583ee 0x1102023c11f0882 0x11c11c8aa51d26) (w 0x9860ec8c168473 0x8e2141c6890daa 0x9425a85b10e46 0x2f54000818503ee)) (q (w 0xd6a012c185096a 0x59a0fbc46d155a 0x59e40f8109055a 0x8bc11b88d30439) (w 0x21dc44d8e050122 0x8c3f48859103e 0x61425f85b1043b 0x9631f847f004a))) (q (q (w 0x12d418581bd0e2d 0x8e60c28001000a 0x1460c81bd02f9 0x16c411c41bd8616) (w 0xa72012c0250473 0x8c4b08091161a 0x125214ec3eb17de 0xc8c2f082b907fe)) (q (w 0x1b8439886530d3a 0xe7c1cd822503a6 0x3814048816913aa 0xa7445182af0046) (w 0x207c44184bf07d6 0x4012885910ee 0x12fc10e818508ea 0x29f210ec18508ea)))) (q (q (q (w 0x141f581bd1cde 0x94000821d037b 0x15422e8bec843b 0x94000829d1042) (w 0x1e0c409880f043a 0x125428186e08563 0xd4407384471c9a 0xfac552893d12ba)) (q (w 0x94158880f0852 0x8a158c8130002 0xfac0b482b99c72 0x8bc01842c5901e) (w 0xb7e37080230122 0xac440d83a10589 0x4012880f1026 0x269c732835a8563))) (q (q (w 0xb442e28495088e 0xe6411186890daa 0x37440b48925116e 0xa7402a80230122) (w 0x941f5821d030a 0x3cc40e042e78002 0xb9c4298c6306ba 0x2572173c2b1030a)) (q (w 0x417382f781ce 0x60c38d42e7804a 0xc2e4d189270d66 0xfac552829d07aa) (w 0x111c61a885a8627 0xc4c70183511dce 0xac410e818505ce 0x9400083eb154a))))))))) (q (q (q (q (q (q (q (q (w 0x23041b389bc843b 0xb9e3c681090046 0x1364073819d0c65 0x77c27783010832) (w 0xc2c01189c71182 0x213414e887905ce 0xfac552821d10e2 0xac40128001030a)) (q (w 0x141c22381fa843b 0x5343ca8c65017e 0x5a41d087e110fe 0x8bc5eb432b8122) (w 0xd7442a81df065f 0xcc6195885318c6 0x1acc0c081830809 0xd961f58471124e))) (q (q (w 0x8c1f58aa50662 0x216a1b4c1850002 0x258c6e88e5b055e 0x392c37086d70c92) (w 0xc2c223841901ce 0x8c1f58aa50662 0x94000818506d2 0x151a1b4c21d0562)) (q (w 0x23040ef822f05ee 0xda443888730046 0x61400082b1043a 0x1f8210ec47f004a) (w 0x8720bac17507ea 0x8760008025037a 0xc4c02a87970f09 0x77c0008025053a)))) (q (q (q (w 0x20940c2882f1016 0xa7610e87f318da 0xa7434683eb02d1 0x20944148001004a) (w 0x2cc10e87f318da 0x960008025037a 0x5b43cc83671c75 0x38140488ddb1cee)) (q (w 0x128c45182af0046 0x12d45ea8a1903ee 0x7de2d8881f1302 0x228c33b851f0ee9) (w 0xabc15481030c56 0x275448b870d0556 0x8bc1b080dd0062 0x8c70287990122))) (q (q (w 0x207c0fb889b02ce 0x16c44c088830fd2 0x6140128001097e 0x134414d41678c7e) (w 0x2fc52a82c901de 0x2d1c1b289f30bea 0xd441ad8aa50d66 0x6140fbc46507d6)) (q (w 0x8760008167004a 0xa6e23084631355 0x3542688911050d 0x1c6c05f8e6f04a2) (w 0x268c1a886b30616 0x3561f58aa50536 0x59c0128185043a 0x7dc06a41678002))))) (q (q (q (q (w 0x61623384a281ab 0x5220fbc25f103d 0x51c0128001030a 0x6f411c802582ce) (w 0x542000c001004a 0x192012c14716ae 0x112c16c41518caa 0x258c2b8859282cf)) (q (w 0x1a243458679127e 0x8040f14185855e 0xa441668cad0ab6 0x1d6c3b784df051a) (w 0x6f614987730eda 0x78e28f8d5905a1 0x402100c0010f41 0x17d210ec1030886))) (q (q (w 0x2bba11cc837123e 0x4735425f898e 0xa4608c8ea4851b 0xd4214dc001051a) (w 0x40c451879908e2 0x3b9c4d6429d8212 0x40c2d983eb111e 0x10dc773878c8563)) (q (w 0xc4e232850e859b 0xa6c14682b10539 0x19214dc2010002 0x3a0a032c95d01e2) (w 0x14dc4f585f50af6 0x23ac4c282f0853b 0xcb465887528563 0x2fd42cd82a7144e)))) (q (q (q (w 0x14dc14e89eb0bea 0x1324671435b8046 0xd6c3f38e0503ee 0x190432289f70cd2) (w 0x223442c80991b6a 0x28520fbc02310d2 0x42c12c89991196 0x1fc21b0c8e50caa)) (q (w 0x25421b3c4b109ca 0xd6c1b08877098e 0xd620fbc1f706ce 0x226c1adc22f0122) (w 0x22341d0802310b2 0x34f21b0c8591136 0x1d4c34481c90d82 0x8bc6da8d11116e))) (q (q (w 0x8c42c889b111a 0x17221b4c36110ee 0x11ec361437f8caa 0x9b415386c10636) (w 0x1674072431b8046 0x3bc4ca80db0b06 0x48c38b825107de 0xf040e483090db2)) (q (w 0xdfc43b831b0ea6 0x36e0fb886906d2 0x1d4c156816d0f31 0xecc7008bd7094e) (w 0x8bc06d88951c0a 0xda41bf88770046 0x228c0fb889b10d2 0xa3414d82010002)))))) (q (q (q (q (q (w 0x2e4005891481b7 0x289c178836f082e 0x27ac2fa8bf50b36 0x2e04c8537053a) (w 0x3c4c3f38a7910c1 0x8c00580e58b66 0x266448682f08017 0x7b447286550216)) (q (w 0x804000800b06ce 0x34f40de88f68017 0x26bc344802301ee 0x3be2828645116e) (w 0x3bc0a08e691e25 0x3bc072802281df 0xa3406d800b0002 0xf92072c2010536))) (q (q (w 0x12c37186a501ce 0x1b0418486d900fe 0xa4c0e483c100a6 0x21bc18d876f0e96) (w 0x3dc011822f0b66 0x2f5c0b686c08097 0x38040ef84a70e96 0x8bc02587e70766)) (q (w 0x21840a8886f0046 0x80400085b301ee 0xa6c14680db0016 0x406d8ecf01ca) (w 0x14dc5fa8a268017 0x12c1cc82628097 0x61c202404b97ea 0x251402584b10fce)))) (q (q (q (w 0xfac04881410c82 0x1012025c0231e26 0x141f5855f0302 0x39625880db9322) (w 0x241a025c04b0476 0xd8443b410b88ca 0x245a077c10b01de 0x8c702822f0122)) (q (w 0xccc069841c8217 0x11c41b289a701e2 0x19044a280810f22 0x101412283eb0282) (w 0x42c2d98e690962 0x12c07b8f1301de 0x60c737851a8097 0x12c002855f01b6))) (q (q (w 0x1acc0c0404b87d6 0x12c24d4081893a 0xa6c1008001051a 0x111c483400b8016) (w 0x39a4163404b9952 0x21a42ec892310ee 0x1a069c3810132 0x34f412b8233046a)) (q (w 0x25143448593183a 0x23140e08641116e 0x1e08c82af0a56 0x406980fb1135) (w 0x207c434800b055e 0x15644ff40d38402 0x76c2c98877048a 0xabc4628641128a))))) (q (q (q (q (w 0x30c0f840db8232 0x164c1518c17183a 0x190445b89450d12 0x2892077c119055e) (w 0x1b5c24b839911ca 0x21dc34181db04b2 0x1062085c8690bb2 0x42c4ff84771002)) (q (w 0x1fc32a841b05fa 0x36c07380ef0282 0x21a408c82af1106 0xf9466d40db903e) (w 0x48e1c98353068a 0x1fc32a810b133e 0x1c07380ef0282 0x34c42c80db1136))) (q (q (w 0x46444182010a0a 0x176440f82af10d2 0x38aa069c0010016 0x1a0206dce6b0232) (w 0x38ac085c2af02c6 0xe0404c892302a3 0x22e469e41639cd6 0x8c04880f70282)) (q (w 0x36c73582af02c6 0x4100800b01a6 0x35c472899882c7 0x16cc789874b0366) (w 0xabc06d8023065a 0x195409140d79cd6 0x3bc4cf814100fe 0x3c4c43d800701ce)))) (q (q (q (w 0x176428280f70b66 0x39ac06b81511c56 0x2c00080db02c6 0x11da069c20101a6) (w 0x96443b40d78a02 0x1c5c36e8a1501ae 0x21642e883c30366 0x3dc0a08db500fe)) (q (w 0x8bc07380ef0ea6 0x8c57581c1065a 0x1764441886913ba 0x190206dc7e7055e) (w 0x18f44304123973e 0x3fc06b41518b66 0x21841df8dfd05fa 0x14841ef812881af))) (q (q (w 0x54478980d701ee 0x36c2d988610216 0xa4415785d90fce 0x34c0058001051a) (w 0xd5425440d38402 0x35e3cc871708d6 0x26b4437825f13b1 0x3c406b80650b66)) (q (w 0x201c4ae869706a2 0x4084810307d6 0xa3406982010bb2 0x111c2f040658016) (w 0x160c2588589120e 0x258c1508245080a 0x4fa06bc3eb128a 0xabc06b864105ee))))))) (q (q (q (q (q (q (w 0x804000828d00ca 0x2f62005c0d30016 0x196226864112fe 0x1a2a069c1fb0281) (w 0x1c0424540db83b6 0x256c48080bf1ac6 0x295a008c3eb0022 0x2fe22680bb189e)) (q (w 0x42422084670f09 0x2c38840f78206 0x37ea000c0b30002 0x2e01e83291392) (w 0x7540118c5b13a9 0x88c07085ad054e 0x2484642890f07a6 0x2c65286c481c3))) (q (q (w 0x38600084ed01c2 0x24842e785a11961 0x10e435e854c81ff 0x2542a6410b807a) (w 0x3f447785eb006a 0x39c144826f0822 0x15ac20c8dfb15c6 0x3fc0858cb11176)) (q (w 0xd6070800109da 0x307a04ac0bd05e1 0x401a80e1896a 0x10e4267854c806b) (w 0x32c207ec4ed007a 0x106205ec0fd017a 0x3a07ec56b050a 0x5745928adb0a76)))) (q (q (q (w 0x13b401584af1372 0xae2768986801f 0x4094c13d0ad1 0x39f40a28096827b) (w 0x1a4445b897b125a 0x88c16a80230d12 0xac6fd8289064a 0x401a813d0732)) (q (w 0x10e42cc854c812f 0x25c0008035007a 0x4f63fd8cb0807b 0x401a8097007a) (w 0x96c1e48052806b 0xa240118a0518b6 0x137401a85f10ba6 0x81c689403d8002))) (q (q (w 0x133428a851706e2 0x1684178877d0a7a 0x13d4279803d0b46 0x33403e403d8002) (w 0x14c20c810304e2 0x198c62d8d0704fa 0x23f41788023140a 0x168c2eb8289006a)) (q (w 0x401e85cf0b42 0xf240208864807b 0x25ec4638e3c8083 0x156c386870312be) (w 0xbcc0118a0518b6 0x174c2d084dd0efa 0x28145d3407d8002 0x10426e807d0512))))) (q (q (q (q (w 0x12d453a80008083 0x1f7c02085d70b9e 0x401a85f1007a 0x257c2a58030807b) (w 0x1f8443f80188083 0x234203ec865113a 0x156c58d870313ae 0x8c50285ab00fa)) (q (w 0x157204bc0350be2 0x1d2443c8873055e 0x336409884d0a66 0xeb44e080f51341) (w 0xdac19083fd1986 0x1c3437b88d5092e 0x12e4020807d0dc2 0x281404b8c5b0b56))) (q (q (w 0x33425f85b90046 0xf400080350be2 0xa9c5e18268807b 0x387c22487d680fb) (w 0xb4c15081b70aee 0x1a24584807d05a2 0x14fc32088b7128a 0xe6c1cf8db503de)) (q (w 0x206c70d877311ba 0x25e24983c910aa 0xa2c30383970271 0x3361178053051e) (w 0x2dbc1068bc102e1 0x7bc066807f00f2 0x1f2c42b8d150ece 0x16e41d083a7109e)))) (q (q (q (w 0x13cc1cc85d9097e 0x8c01a849309ea 0xd404b80010a0a 0x427a84f3007a) (w 0x15dc52740cd8046 0xce4320830f128a 0x206c44888dd1b6a 0x2f045b7413990aa)) (q (w 0x2f5c03f835d00f2 0x345442981df122e 0xe84117880f10ae 0x33401184f30732) (w 0x2c0c27a8bfb19d2 0x33409c8001007a 0x2c0c5fd8ce90046 0xf600080350926))) (q (q (w 0x155c32686fb0169 0x1c34147828b0d12 0x245c0188053116e 0x8c46085bf045e) (w 0x2c0c693845f03de 0x1f4c40984f509ba 0x21cc299884d10da 0xf44268873073a)) (q (w 0x4e201ec0350002 0x125203cc493012e 0x3a41f982dd078a 0x23445b892d118a) (w 0x14c34486910112 0x203c3e588570ece 0xeac11788f7109e 0x124c01180790742)))))) (q (q (q (q (q (w 0x1e60008be911fa 0x8c460822f00a5 0xd403c853310e6 0xd7c2d185d70512) (w 0x173c2d088fd05e2 0x6fa01ec001007a 0x1f0440d87610006 0x1b1a001c091102a)) (q (w 0xbcc3be841b0b42 0x36d432286b7070e 0x12fc2dc814f0006 0x151a001c0910bb2) (w 0x8bc16180f503be 0x21940f7852d04b6 0x1f3c42f80150ed2 0x176404880031022))) (q (q (w 0x59a001cb0317d2 0xa3c1458b1b0c0e 0x8bc0f78423083e 0x1d9c68a852d04b6) (w 0x212c42788550f96 0xe5818be90006 0x1a4c32488f71cfd 0x1e604888c70d76)) (q (w 0x24b467783f311a9 0x1a44044808d116e 0x8bc47b80530d12 0x21543e588570ece) (w 0xbc4179835f00f2 0x173c14485a10efa 0xc25c84dd0bae 0x331c695400391fa)))) (q (q (q (w 0x2aa4117853f0666 0x14cc4398d2709ce 0x2304409884d10ba 0x2fa458180230006) (w 0xe0008035007a 0x206c1578e690c69 0x90a01ec3a1113a 0x216c46882af030a)) (q (w 0xf403cc855101e 0xabc07d403d8926 0x213442e887910e6 0xb7c24b40979026) (w 0x2044410881b089a 0xc7a05ac8150f82 0x219444e80cd9cd2 0x22dc3f6823681eb))) (q (q (w 0x8c1178db50f7a 0x23a07dc4bf0b72 0x23e08a82e9013a 0x231c589831706d9) (w 0x125c011822f0236 0x1a24348897b125a 0x217c43582af0486 0x2d407a80fb0f9e)) (q (w 0x2d403c884a816b 0x40018097007a 0x240c4074003806a 0x8c46e81f4807b) (w 0x36c1214079913a 0x1e41d0885b055e 0x8a05ac493007a 0x14a415f81e908f2))))) (q (q (q (q (w 0x19244dd82430116 0x1b540cd869312be 0x125c35186610dc2 0x203c40d844d0d32) (w 0x12fc00085b91042 0x221421183c48117 0x2ec5498bf70ef2 0x225a05dc11901ce)) (q (w 0x2ec03381a7019a 0x1ef2033c4bf0b6e 0x19c42d40bb87be 0x16e404580790176) (w 0x2e8402740678002 0x1aac16d83150642 0x125c04284550d32 0x25ec4d7892d11aa))) (q (q (w 0x90c344868f0d22 0x212c4358865055e 0x2d4033881110be 0x45c25f85b9012e) (w 0xe00080350006 0x27dc433857303fd 0x9043b7403592fe 0xb6437d80350c82)) (q (w 0x1f646998449056e 0x15442da8e4110f6 0xd61cd839f0232 0x390419c8e691551) (w 0x4dc4be80350232 0xd625985d90192 0x25f2027c5b5111d 0x13c15786351cd2)))) (q (q (q (w 0x31c201ac035026e 0x32d4033c5eb1236 0x13ec40783a30e7e 0x50417c84fc80f3) (w 0x205471c88c70062 0x8c324880f0f82 0x1a4c4bd89631566 0x125c37086d50dae)) (q (w 0x2084226881700f2 0x246c3f74079822e 0x13ec66a8cb50bd6 0x87c5848b108117) (w 0x132c17a83ad0582 0x125c4638a710892 0x1a2436a80f90116 0x191445b86690d6e))) (q (q (w 0x16e401180911b6a 0x2214447885b0232 0x3c4204bc1170fda 0x231458f80e7170a) (w 0x76c01186411bf2 0x1134157811903ea 0xc01a8079012e 0x7643b440358002)) (q (w 0x25e2da886080f3 0x12b205ac0350006 0x158c2b2853909f2 0x25e412781e48177) (w 0x2ec1118d7b124a 0xe8c3a38cb5066a 0x33601180910732 0x1044bc86bb1d29)))))))) (q (q (q (q (q (w 0x32c43a340f58122 0x3d4111822d0176 0x217c43084fb019a 0x45c43582af1096) (w 0x1e2066c0231022 0x92a03cc85f0f9e 0x4540d0842d05d2 0x33bc0a089d30186)) (q (w 0x247434488b711a6 0x1b840428079182e 0x2754114822503a6 0x2184011809103be) (w 0xabc425885f0f9e 0x218c408811710d6 0x400180b5019a 0x8bc11b4035806a))) (q (q (w 0x22dc2da8e730fb2 0x4dc2dc80231b6a 0xd4000800312fa 0x144a03cc003012e) (w 0x1b544bd86e10c92 0x38e41178358812f 0x8c05ac81b101e 0x2272066c817007a)) (q (w 0xd6411b40f98266 0x152c07c83a1045e 0x191445b81f50cd2 0x3e62dc8db50122) (w 0x36e15780db1839 0x2154117813310b6 0x33404c802301f2 0x1e401a80030002)))) (q (q (q (w 0x21941ad802280f3 0x1e443084931096 0x21ba01ac003006a 0x32c405d40798b6a) (w 0xabc60e84690446 0x1a2427d811710f2 0x1e401185bf116e 0x213400188130002)) (q (w 0x8a07cc0350a66 0x21e400380ef0b7e 0x21cc2da80990266 0x204c000850501f2) (w 0x2134436800310de 0x782003c03510ba 0x8c2df81df01de 0x204c08b8879055e))) (q (q (w 0x21c442e884d10da 0xd400380790002 0x54c0fc40038006 0xccc17984471826) (w 0x1b846a588c7092e 0x1cfc1cc80310d76 0x3fc49084cf0446 0x13b43e08815190a)) (q (w 0x15ac22040078046 0x2fec49e40359176 0x3be4108b0500aa 0x11743c1830d1279) (w 0x13b4214803501de 0x400388210002 0x203c0118e3911e2 0x26dc20c40078002))))) (q (q (q (w 0x38400040ef95c6 0x1f747464007800e 0x16644078325058a 0x82c1ee854c81f3) (w 0x3e207dc5990b2a 0x28da003c001000e 0x1c340f7855b1a0e 0x8bc3b080310586)) (q (w 0x17640118e3902be 0x206c40787c1102a 0x1f9207cc505007a 0xe1424b833317f6) (w 0x8bc01886bb0dc2 0x206c3e088150046 0x407c88210572 0xc003803d101e))) (w 0x1f3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031647),(1,8265123242994705891359),(2,14698537099),(3,4888632708974491537202508481167391),(4,1080987620459036702),(5,1121528813870252176),(6,69521278363136448215449715),(7,75264524660127114785833074),(8,5111763978252034913687305989480562),(9,98967590600843),(10,981883686357368922),(11,14161666199),(12,170157800778035604002375252347094693044241),(13,139104932995279),(14,139104395567134),(17,46),(18,123709823770657),(19,18777475346039407842486787209001435167),(20,9187564045425673248975),(21,1139547611097522290),(22,11806997150253881720864),(23,8671005656366835449920),(24,8782530966035846037480816169443342),(25,1720455),(26,76171514199764863850594419),(27,673463562802440916150704545799),(30,1080977166776803386),(31,560806112226162714636802317919660936527897),(32,1072086299564922611997035716622),(33,62871522038245865408266374),(35,990912327967809675),(36,76171182081769100989030417),(37,871580820128997449764218462240),(39,138553901154419),(40,1414163272303001611),(41,19647110820264355939172366),(42,16912711741),(48,1058472921126355058),(50,10589106706979375243290),(51,1121528809910059066),(52,936862535705043083),(53,1892559),(54,616563661100777467167625453615),(55,6494033124651959435403),(59,72845898136035275971076235),(60,126458870521952),(61,12987624843750588809246),(62,9335133494963396804669),(64,579424250811919991410277793906),(66,12987070831176561827872),(69,5111783787106052128076621868179537),(71,8296213653474466247241273599811609),(74,9335174030110903337160),(75,13023761647441990115342),(76,121510666289266),(77,4612203982417885093917),(78,15089589791725851959306),(79,69517182640943952485113903),(81,8276094665860160089348510792810521),(82,1843224),(83,11142342353119804121105),(84,139104932995150),(85,12322780866295170981919),(86,53198934889708114599313542),(87,10588791429714879569951),(88,1002817873374779577945752330262),(89,33),(90,72543149699350865264459823),(91,8597119583838905966732),(92,1062978718233239690),(93,9187564045424129343602),(94,1139547611097522321),(95,4198810400709563766922617561538582),(96,3568530334905864208099545302053484225104183310),(100,9335137998015014060238),(102,8855473096551087743034),(103,120406120742976),(104,128107802738802),(105,136129065523966911064279942117222217105422),(106,74962034932788728581177458),(107,1032511514078871907357809926170),(108,36574175444396339576037408),(109,2535583480105224595538670629683231),(110,1040455223813054579),(111,71032509456153477731557530),(112,1121528814071767155),(113,139103322112200),(114,1053968771340427378),(118,9187564043226247192749),(119,76171514199764861233315955),(121,60147638590538854070566944),(122,17115838884785441999624115487615746079),(123,68010157973018285940400155),(124,4766938252863738789177111441834015),(125,9335174030110903459954),(126,9298280541963483930739),(127,9335174030111172001937),(128,119851062648859),(130,50180425894265383641185104880162127906),(131,43223045924703183296651290),(133,1121528813870252177),(134,1121528814205796553),(135,123709890822174),(137,14942272545964605792262),(139,1139547609553813618),(141,1022662088029581465168818470943),(145,1292601820317581372),(146,123709286916303),(147,1139539913039536242),(148,1121528813870252146),(149,41875550031800872488483635652976656398),(150,940939013525403965817992208413),(151,1445699466153213966),(153,139104932823154),(154,554653963754907267075149004940),(155,15435980858),(157,9335174029561080381554),(158,9187564043225172942962),(162,100955857835763100998164497),(164,1277985),(165,8670960626971927199878),(166,131956093378672),(169,132506654916777),(170,9335174029561079971954),(171,129208120205426),(172,34156139337708199907377169),(173,15435980864),(176,123709823811729),(178,71032915284523096455987350),(180,542281209391555010140188172302),(181,1085497266796888209),(185,1121526615115620416),(186,11142914320168420458531),(188,2312459644815663473041492838440974),(189,8302025745494313156753),(190,91819019944070),(191,1017933921571094631),(193,124804368777350),(194,6510963002542203947807878729392159),(196,616566683415326498249984049267),(198,14905419600110310195234),(199,92918531571846),(200,67707889381440897778180110),(201,72541305209608670076461070),(203,17614157433571938891911315331521527814),(204,9335065931620184891531),(205,194621209362531),(209,1324114368224616454),(213,126455112851590),(215,1360215739990261774),(216,626472924366164547869290889416),(220,128647155802155),(221,76473450484243144698560669),(225,127007083249814),(226,131951529902192),(227,39050656710817780963070101415386152991),(228,15100780689),(229,1121513419297931378),(230,127008761061545),(231,76171182054740908705054750),(232,247603725516224686323537100806),(235,8264843959343528419342),(236,3925101312742167678799194081404364583195639833),(237,1032479775902164654429017956383),(241,71633467020638500919115808),(243,136343804387358),(246,132506923425997),(249,5111761478491317442441850055294990),(250,309519467786282299260091490318),(252,1058456975187476648),(254,309514329630138468605683499040),(257,14295416946),(259,1139539913509404845),(260,1058470170803470504),(263,1121530463070601422),(264,1139539913509396685),(265,8892393620596902437009),(266,1121530463808798926),(267,1292595219824869408),(268,94902890714776554564698127),(270,990902972991135771),(283,560805281397808215825753889620395223695392),(284,8707709947697018126400),(286,6277727068405099112476466201133901462504067078772358119538698),(289,1441214007528095776),(291,309504657042841293923350167569),(294,9335174030111239102689),(296,12013690994),(297,98968060182643),(298,41874860400153510006591727773377880090),(301,34155991687204313848209440),(303,123709890879645),(304,32156604310669429878189600942421055399524454105113),(306,542281209981927381692559122446),(307,63140865398124028221031242144504447048),(308,131951865233469),(309,1121512318041374870),(310,2398346971400487780369),(312,119857236664347),(313,1841990940500246534),(314,9187518997333362139250),(315,1121524415823773900),(316,309519165923802827066224107552),(320,1139547610426384498),(321,4594123668698086373045265703370791723213258777),(330,13577312604388260847633),(344,954876934147416206),(347,1787984033285242952),(358,9335038905074483724316),(359,1058472919313989746),(363,1747451636638908488),(364,1837523629186318408),(366,1751918947952836614),(368,36272091640008665385730100),(369,1139543211641249949),(370,1085493969134690418),(371,4543769829666878884564348575154207),(381,1468229558448218118),(383,255045873156951779398740230154),(385,14228750471),(386,18943669410322057190275958781101072418),(387,33853944816845430664527916),(389,41875712484228992996991608041315025010),(390,15571148935),(393,1139532216457232412),(396,557105359801759038414996586510),(399,309514329630138465305336471566),(401,14942425704640249831496),(404,1121528813870252208),(405,326707464120177820375334196512282076512287),(406,19647258389713345988214801),(407,279794096136939706915794190362),(408,2676407964510988976093374654383867224140283935),(413,15503794326),(414,7343049349592778218679346689310730),(415,57491484122092335728539755907505143818),(416,12175328519691929477130),(422,127558852821063),(424,120960977158258),(427,1121530463137849554),(428,34155954793723862473629710),(429,34155954793723863614480415),(430,927827290380279867),(434,9335106464016898244722),(438,15053106169082507141192),(445,9335174029561348718773),(446,1080992561818869790),(449,12322906976431257542726),(452,2535581007247792759326507889188896),(453,14942074387581001416719),(454,16711852146),(455,114859537981668596111482906),(456,14351832620417824284678),(459,15052993577442018426905),(472,29319808793399880902377501),(476,8634004010904221769771),(478,1035951623313670344),(484,1080983764852793371),(485,1139547608681250930),(486,1139543210299138205),(487,9187564045973415370897),(490,1040453024655581298),(497,14295916658),(499,120410819158130),(500,117112149532786),(501,14698569842),(504,120410684416114),(505,16617317561419300461217300369379508230),(506,11142342363015744405542),(507,34458075608697675058839570),(508,623994323982499126950670753824),(509,1139543212648005808),(512,10134569024),(513,309514329630174497402702463008),(514,124259512238194),(515,1445740694684819470),(517,132506251952285),(519,9335174024063186772175),(531,117269973917192983598030929),(533,123709756670152),(534,1254486696048898162694),(535,11806749435231946006560),(540,1085494517749325969),(541,70727473587163584075661338),(543,990912328102027411),(564,67705158993091014865190938),(569,148570637919755583192276615182),(571,1085491219147604110),(574,1080943082922696719),(575,1835041),(576,1053962164874338334),(578,1135030266232520860),(580,136904768381079),(583,279807093454649707523289243680),(584,2292177231887023076820097089806350),(590,124258908258418),(592,896344759624742151614636867626),(594,1745043),(598,136902889504882),(599,129208120270962),(600,15705358563),(601,15436898419),(602,15705333875),(603,37782326473739374294351901),(605,13892476958),(608,579423948580465089406480007313),(609,136903493304434),(611,1695945),(615,139104932921525),(617,11142914397690499817514),(618,797231703320174735),(621,1040455772897853591),(628,9187519000631897063538),(629,13282196222757367775272),(635,1058466873409249419),(637,126458133069938),(639,1139547610426335346),(643,10551803340134145040398),(645,120960977133715),(646,1049462423068196978),(648,71335294367430789385797746),(654,5111736740242307566282292647551008),(659,423402998674928286149736914961),(662,279805884528870633537433624608),(664,576914214040456032428866527264),(665,1008926169741123611),(666,41875225666746941717083905890684502047),(672,1080984316354281584),(675,14508844018487257410486286),(678,9187564043223227007144),(679,708167596528753335715554918431),(681,91282754871937933362118670),(682,111234162421339913628229664),(686,34155069282443883503108113),(691,132506252443860),(693,9298280541963484291187),(694,309520072249192106574746091552),(703,1139547610090717298),(706,111225787599529898595065903),(714,139104933027954),(715,136905641074802),(716,1121528813870030962),(719,11585609240453465915439),(726,129206643695786),(736,1062978718636040331),(742,1135030266030170142),(744,128656753188978),(755,23879015370789649801011222),(757,16712081577),(758,15200626076826045120544),(760,1080987069696835665),(765,264946674421302465400494309390),(771,15089887040847405711394),(773,3514655),(777,132506252435616),(779,12322933991431280402446),(780,1080984870673580113),(787,114363102224523),(789,61146921975065661993044060364001869858),(793,14206428078128464511811598),(794,2535585955985303143781221217329166),(795,136345952133150),(797,14020088509750529499165),(804,3547423),(805,1139547609620979900),(807,1062974317032202355),(810,1695879),(814,3350823),(817,136904768807138),(818,19647258394225192691089440),(820,3481903),(822,34155991687194967395319822),(823,34458075442046894512341010),(824,1139547607003398258),(826,4427745561524495081490),(827,139102919499930),(828,3383611),(829,130875075059018910893596686),(838,1080977166776803392),(841,3547457),(842,3187015),(844,215512333041766),(849,3219811),(850,1058459725644046478),(852,3187019),(857,1053963273782313099),(859,3481935),(862,136905372786869),(863,990912328639283339),(865,123709823811791),(866,1135044010866016371),(870,1121528814205984976),(872,9298244509318241714379),(873,41875550224929795667250472380984057888),(879,80273610948638),(881,1035908187906162790),(883,91284746525813397331984424),(887,27808651491857247890653210),(888,34156139382775536758947882),(895,1121528264047370354),(900,1080944184179867760),(905,810742502202245148),(906,224308426063974),(908,1053922586415644778),(911,9335137985368885264541),(913,15503999111),(917,1121528814071357554),(918,37782916774041237999403034),(919,4169432591649756012561),(922,1139547610761887858),(923,119857236893723),(925,132505983885488),(926,119860660609139),(936,1067469673812541582),(939,136903292002418),(943,123709756645490),(958,119860996128883),(967,126457931768014),(973,1058459725644046351),(976,16644882547),(990,309514329630138468605683433504),(991,24181431293125797785845777),(993,80273610948666),(995,80273610948672),(996,11806208973589243494429),(998,927821796849270862),(1000,981864992377716826),(1002,1008886590141939808),(1003,27808651527870649867649038),(1005,415996215951816120403678511153),(1006,1085466478122246202),(1013,6775072593529606585026371066912782),(1019,9187577554573878026354),(1021,1121528813870293106),(1022,37782916774043986778521632),(1025,15032860705),(1049,896338411952406284201147883550),(1067,119860592492571),(1088,10552519480644684996622),(1100,4868332964277222529890815106695200),(1103,594273483849566670856806195226),(1106,14698463346),(1112,113813011112078),(1114,51683349887643250088689678),(1115,3383583),(1116,2629919),(1117,9298280541963484373107),(1118,1139544860908748956),(1120,1008919572671488015),(1122,10551947470165694996502),(1123,12322785372643577421855),(1125,132505379938511),(1129,3383599),(1130,12986944725439260139551),(1131,1035947767907999771),(1133,34155991763778153507848224),(1134,1080977167783157775),(1138,1204338),(1143,9298280541963484111028),(1144,1121528814138876018),(1145,1139531664151781490),(1146,309519165923712734181814820878),(1147,11806425149669892284448),(1148,2482463),(1150,127008224387187),(1151,10551947470165694996494),(1152,1058466319492538482),(1154,11142315338119512449038),(1158,132505044328587),(1163,14508844018487257410519054),(1164,1135044011469906035),(1165,16711590002),(1168,1139543212648366288),(1169,1085493969134780530),(1174,3514721),(1175,76171514195260713998024819),(1177,29319845686888028321480733),(1178,1135044010866090099),(1183,3383643),(1184,14697947250),(1185,2842939),(1186,3416379),(1187,134155586986098),(1189,1134987379708313724),(1192,139103322218696),(1194,29319845722916825407553568),(1195,1139547610761625714),(1198,14698070130),(1199,3547439),(1200,139103053766856),(1201,3416445),(1204,1139547609687883890),(1205,139104932528242),(1207,1794195),(1209,136904365744242),(1212,19647258394225192422604814),(1213,3383631),(1214,126457662562382),(1215,3416411),(1224,124259511984242),(1227,1035913683047817277),(1233,8634067138824910782578),(1234,1080987619922919581),(1235,120960977551474),(1236,9335174026808475754610),(1238,126454307012635),(1239,3481969),(1240,76171514195260714602004595),(1241,34156139261156903793066016),(1245,3383659),(1246,94905289007684416478355482),(1247,11806208971939372072977),(1249,138551150149809),(1250,1135026959375114270),(1251,121510733349021),(1253,37783211921949166198521888),(1254,132506252378321),(1256,71635385522569407101362208),(1257,11142315338119445266446),(1258,19647258394225192691040270),(1259,15237370936287136309265),(1260,1013431426018943090),(1263,34156139369260888915304480),(1264,9335174030107010637969),(1265,129207784136843),(1266,34156139369243294849949728),(1268,1139543212648317098),(1270,1139531116342493384),(1271,128108541395150),(1274,109411771653779054783848495),(1275,3416427),(1280,1058466323049865370),(1284,14020088508102268911676),(1286,13893181590),(1287,1020159315623764066093530308640),(1290,114363102093451),(1291,116562125750471),(1292,123709890977992),(1294,12987503185538090393632),(1300,103915929870492),(1308,16710967353),(1309,1121530463741853896),(1315,1139539913039519898),(1319,94904624852840169098043423),(1320,309514329630174494103362068497),(1327,1292566082363932698),(1330,9298244509318241820880),(1333,13356005721448725102666),(1339,7785453852792479875210),(1343,12765709902292852490266),(1344,29319845736440270149648410),(1347,1139539913509298381),(1349,13577312604388663763017),(1359,76171514199766512648708300),(1360,1085496717980950733),(1362,15503868039),(1364,24181431311140196295327758),(1370,309517654397557380915957006361),(1375,1139547611030405333),(1383,126457931743432),(1389,136904701657257),(1393,136905574195431),(1395,76473745650166570851860680),(1397,37781330205425513064038426),(1401,1085491219280551951),(1404,123709018407069),(1409,16980582581),(1417,309519165813032273038830600224),(1421,34155991763780352531103776),(1434,15101173963),(1443,130306826453197),(1446,127000640020519),(1450,1878069771875614780),(1459,9187564032779745624237),(1460,9335174027361318961352),(1463,139102986313901),(1465,4612208486017445355549),(1468,1292568831210225696),(1484,1121523866068074694),(1489,1139539913106366621),(1490,986403230916870298),(1493,13577366650333038387277),(1494,1139547606466494494),(1496,5050916748228279694518374927654944),(1504,139103053611165),(1510,8265082710607321956496),(1515,19647258443765338347929626),(1518,136904701657289),(1519,127008761258150),(1524,16711999657),(1526,37783396411922745173442592),(1527,132506655015113),(1533,1892487),(1536,98416425255046),(1545,1139539913106604205),(1547,11806479192865622130720),(1550,11806479192865622065184),(1553,127007821758663),(1554,9298172442926029996188),(1559,986399382491603098),(1568,1080943079298834479),(1574,96718677547955175890878481),(1577,1121528813870399654),(1578,1013431426086076573),(1581,113259361722383),(1582,13577312602188029493265),(1585,113260167282715),(1586,131951865233435),(1589,12322934001327489499150),(1590,113253993013263),(1593,98967590600734),(1595,1139547611097038878),(1602,1139543212648366256),(1607,2957607),(1609,127008760971369),(1613,123709286916241),(1615,1085496716369961130),(1619,932325396946477086),(1620,12987016787981905813536),(1623,1085466478122246174),(1624,132505379938449),(1627,13355929156955920621615),(1630,129208119345182),(1631,15771574302),(1633,36271648864107700828045351),(1640,68009493840745369252798522),(1641,1022604971449958754996294475818),(1645,9298240006262598221958),(1654,124806650757288),(1666,127001244287006),(1667,136904432885932),(1673,98967590625448),(1674,927840490828922958),(1681,2398328957001978265617),(1682,1720343),(1685,225322920576877649162462814222),(1686,1035926881885814886),(1694,11806425149670160719904),(1696,1621361843598065703),(1699,131951059410991),(1702,86441553675605619815735313),(1703,11585483105583132950578),(1711,1139539912234213546),(1716,34458075608697675394416658),(1718,18136064199188363872485390),(1719,106390084321065885076029457),(1724,1121528814205984849),(1738,129207784661199),(1742,11585037196439035723823),(1744,6368958896100940945220405467365416),(1749,1085494517279621265),(1752,16712007737),(1754,86441553765684210439553055),(1755,11142306355109513519118),(1768,10551893420373096783894),(1771,15571148998),(1773,23878683284360327426474001),(1774,279807093454708262015361998880),(1775,11142761224169368928294),(1778,8265136755452319170704),(1786,8043708243427744768027),(1788,1059696320886729280101571313679),(1789,136905372786872),(1791,139104932765880),(1792,264946673867810079443064709137),(1793,8080601732130087682126),(1802,8855491110951476633678),(1804,16644882462),(1805,1080962878159519856),(1809,9298212975316300472413),(1820,113253590360079),(1823,1080992560945946667),(1824,128658296430698),(1826,1414224295265525786),(1833,9298086840441269624910),(1834,9298239962829606887517),(1837,940910601039015841510602686524),(1839,1139543212648317100),(1840,86445796863591736867545110),(1841,1135026961186545691),(1842,1085481873164558512),(1843,8117414155483744403483),(1844,5301854223),(1846,86446239531406310368337942),(1849,131956831314032),(1854,86446239810682816666394656),(1856,1135035757279698987),(1857,1139543212648317117),(1883,15571149001),(1891,16175128777),(1894,986399382491603083),(1913,11806713413031996907552),(1915,103916265373852),(1928,12765561280206010277919),(1930,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c17984dd1731 0xc435d870d118e 0x20540118e39045e 0x1c3209cc80f0f82) (w 0x53e11785850062 0x407c84b50271 0xc003803d1036 0x203c25781c681f3)) (q (w 0x8c71c814e8273 0x4e440c84ff1042 0x1c40d803d01f2 0xc00088150f82) (w 0x231c1798dd6800f 0x257c060403d8d76 0x88c1cc803d0d26 0x24429b8c851242))) (q (q (w 0x30627680e10046 0xf41cc810b0015 0x8c04881410c92 0x30427680350206) (w 0x380a005c0010006 0x3062768035061a 0x3e625a80fd18a5 0x216c5d880c11ca5)) (q (w 0x4001800b0152 0x2dbc11f400b800e 0x3f61aa8c128183 0x2fec58187091c36) (w 0x3f4676410b829a 0x2fec4b78b030306 0x3f627984f512c2 0x9ec13e81c312c1)))) (q (q (q (w 0xe845f485d70216 0xcec52382f08273 0x37440a080e70206 0x5a401e83e10c92) (w 0xc01180910272 0x29dc132403d8002 0x81c08582090026 0x3f44b08b030422)) (q (w 0x24401e84f309ea 0x4e00080030046 0x11c0388171016d 0x258439180c10e12) (w 0xe642f883a1029a 0x258457384b515b6 0x227a01ec00109e6 0x5c402e8059015a))) (q (q (w 0xd2c023844318ca 0x9aa02cce3f0e12 0x19b4144819d09b6 0x30402c822f04b6) (w 0x2b9c56d80230e46 0xc1f6800112c2 0x1374279803d02d2 0x12d400180230122)) (q (w 0xf6000800b0026 0x319402cc0d30f29 0x12d401e866280e3 0x4e00580010026) (w 0xf622389c703e5 0x2b66328e550255 0x2b40238bfb0a81 0x39a42798505007a))))) (q (q (q (q (w 0x2214020870c807b 0x2441178b130ab6 0xf41d08023016f 0xfa01ec00109ba) (w 0x37442ea88b70b12 0xcec26c80e704fe 0x141422389c70602 0x1dcc05684f7007f)) (q (w 0x227438480230122 0xe841cf814d10fe 0xfa060c30d0a0a 0x2b427b8ecd0622) (w 0xd5401180910ee6 0x53443f889d0e12 0xfe000830d0a0a 0xd041fe86a905ad))) (q (q (w 0x235424b831506c6 0x1b8402288c7070a 0xfb40208cdb0d76 0x8bc05b82650972) (w 0x30401f80230122 0x4214803d061a 0x1414009800b000e 0x271c038403d8006)) (q (w 0xfe43f87e1088e 0x1f846328e5500b1 0x1c8c2a0405990fe 0x2b6074823c80e3) (w 0xfc02c804700e1 0x24400084f3096a 0x2c009803d0046 0x2da01fc003000e)))) (q (q (q (w 0x1374011803f0742 0xa0a01fc013000e 0x8a41128dd1116e 0xabc02289d5015a) (w 0x38fc44e80710ee6 0x12d425f87e110fe 0xd3446340598122 0x2dc25c80410d76)) (q (w 0x24402c83a1045e 0xf401f84b50046 0x2c00380030026 0x81c5818d148027) (w 0x13cc27a80fd12c2 0xfe68385d6807b 0x82202cc3551826 0x1f341aa805915b6))) (q (q (w 0xf418684cf12de 0x16475b896080b3 0x15bc6a7403d807a 0x111c4e380598bc2) (w 0x40c06f8c6280e3 0xdb41d5852c815b 0x10b41f985e10046 0x7c2b7824904e6)) (q (w 0xa8c09f82a1009a 0x2eac03880ad0282 0x1f2c42784dd09e6 0x258c3448679116e) (w 0x90c34789af0d16 0x7e01e885b055e 0x162426c827f0ba9 0x1c42f083010676)))))) (q (q (q (q (q (w 0x13601e885b088e 0x336c27b8e5300b1 0x7c186804d12de 0x1a24345867912c6) (w 0xf442d82af0486 0x152468a401f90aa 0x367201ec37b0bea 0x1a2433c8cd30aea)) (q (w 0x2b9c01e82a70486 0x12d456d885512c2 0x8c5ee885303be 0x9e442d403d896a) (w 0x213c00f8853007a 0x4005801310aa 0x5a2005c0070006 0x12b40488b471af2))) (q (q (w 0x4e1f58bef0046 0xfac1ea83310045 0x39a4132401f82ae 0x4c00f86b30a82) (w 0x40ab83eb154a 0xbc41f38274803f 0x336c0d482cf17be 0xd241aa84ff11e2)) (q (w 0x2b6c4c889730412 0x2c00f403d895e 0x380a00fc003000e 0x394c1f58351154a) (w 0x3ec42d8bb1088e 0x66c028833c809b 0xb8437286ad04ba 0x116422a8323056e)))) (q (q (q (w 0x24b472d85df0aaa 0x19e44dd8963135e 0x1a24345868f0d22 0x216c1578e150486) (w 0x213c026885509fe 0x2c01e801f10a6 0x42dc84bf000e 0xfea003c0030852)) (q (w 0x3a0c4f48e5f040a 0x1e444d680d28017 0x16d400fc87b0fb2 0x1c7a026c44708e2) (w 0x14615389970c96 0xa6407881a5050d 0x11c1298d2d0dc6 0x11ca02cc3cd13c2))) (q (q (w 0x1d2c02c8791135a 0x16d404880511bb6 0x12cc0058e4103be 0x376c3a540518046) (w 0x15141718213132e 0x13e42f58b031a5a 0x16d472081df00a2 0x134259800b0046)) (q (w 0x8c048813712de 0xf84567404d8002 0x7c22e879080a3 0x16652f8140803f) (w 0x271c221837302d5 0x88c02c810305e2 0x7c6ed89d50e96 0x390444781df055e))))) (q (q (q (q (w 0x1441788aa10b6a 0x8c04884b31232 0x1c02681370002 0xd8c1a0404d8006) (w 0x31ac3588ca9022a 0x46c3708141120a 0x10445b88d312f6 0x8c048822f046e)) (q (w 0x16d4739887b0fb2 0x33421480010b72 0x25f40018007009a 0x344244404d800e) (w 0xf3c567405192ba 0x1c62ee851f00ce 0x1c422389410101 0x40c0a0864112c6))) (q (q (w 0x12742c4882100a2 0x2ec25889470afe 0xe641d1873f0fba 0x1d5c13281691036) (w 0x1c604883eb11ca 0x2061f585950429 0x39c2f382f31149 0xfac222895d0666)) (q (w 0x2ec779808a815b 0xabc740408b8732 0x127412282a1054a 0xfac040808b0962) (w 0x269c19980aa8117 0xc0c20e846f05e6 0x47c2a081c50157 0x1adc344808b0656)))) (q (q (q (w 0x190432288b7128a 0x5a405681030282 0x2441f584fb04ca 0x27442b2407180e2) (w 0x111c4e384f9021a 0x403880228117 0x1c6001804d000e 0x10143e680110961)) (q (w 0x23944ae805101e2 0x2ec42940b78102 0xa8c16981df0446 0x190445b89450d12) (w 0x349409f40c1901e 0x1d1465880c1019b 0xabc05b8103065a 0x203c040802310b6))) (q (q (w 0x83a05bc3eb09f6 0x396a060c3eb0b2a 0x1f34320890112c6 0x39c07884470286) (w 0x40c631895d06a2 0x34410b814081a3 0x203c42d82af10aa 0xe24480885281a3)) (q (w 0x257407880230f9a 0x2394407884f18c6 0x332069c0c110b6 0x34c0118df90c16) (w 0x30442d82af01a2 0xfac47280b710aa 0x134038880f0002 0x63a003c003000e))))))) (q (q (q (q (q (q (w 0x11c40dd896f09ee 0xc34111874903ae 0x2c64280ff0a6e 0x8c46080e109da) (w 0x327c01f400b8002 0x1f54031835513c6 0x13b401a830d12de 0x1af407380ee807f)) (q (w 0x77c629819d0c66 0x230401f8871096a 0x4001800b0046 0x1f52005c0071026) (w 0x1e3418983ed09ee 0xfe0818109059a 0xc3401f8db100a5 0x2da201fc023045e))) (q (q (w 0x3f42ab82110a3e 0x1c3401f84dd09e6 0x8c436822f0082 0x44407581d0807f) (w 0xa2c14782ab022a 0x22644ea89170a8e 0x1dac01f887103be 0x1f4c01188c1045e)) (q (w 0x21c201fc87310da 0x39c081878d02ca 0x37440a08507120a 0x234c01188c1045e) (w 0xabc1218689116e 0x2c439803f10f2 0x213440980030002 0x2e0038079000e)))) (q (q (q (w 0x36ac65889c71345 0x376c11187490652 0xb9c46081df13aa 0x3ec43c8023055e) (w 0xfe01e8871109a 0x28241998447134d 0x26ec4b1819b14d6 0x1a64344868b0d46)) (q (w 0x13fc43c82af0486 0x21c425f88130b72 0x204c01f8873007a 0x88c05d8870807f) (w 0x1a241518c1d03be 0x190445b8cb1128a 0x2b4081814108d2 0xabc460884d09f6))) (q (q (w 0xfc011808110f2 0x204c00080030016 0x101c69e404d800e 0xabc01188c1015a) (w 0x213440980c110f2 0x2c0268873007e 0xe0018001000e 0x14fc2e981311ded)) (q (w 0x192c33b83e10826 0x25841788b690b42 0x60a003c21117ba 0xcc206850b0d7e) (w 0x2e1f083570832 0x2e00582770d89 0x2dcc229856f096d 0xfac3af84e88067))))) (q (q (q (q (w 0x106c1f08c22807f 0x300424e404d8832 0x2d3430b4063802e 0x310439f821f18ba) (w 0x62c18340719036 0x35bc40d40b785c2 0x2ee408873f1042 0x1cbc11880871b6d)) (q (w 0x184c612810e810f 0x2992066c40b0946 0xefc215849f09f2 0xce04d803281a3) (w 0x1d2a04dc51f0529 0x30404c40d387a2 0x2afc17840df8266 0x315401240eb8e7a))) (q (q (w 0x283a012c149028e 0x99a077c6790d12 0x1fc05f40f1860e 0xc3d140fb83ea) (w 0x42e40180ff9016 0x6c2086c51f0c55 0x285c20b411185da 0xd0c4f641158222)) (q (w 0x5d208ac11505d6 0x287439a412b82ee 0x123c348851f125a 0x147c6ee41319a7a) (w 0xa9c4b48957088e 0x1eb43da87a90262 0x31b418c41318f4a 0x1e944138101104a)))) (q (q (q (w 0x20408b4139905e 0x60c0be8c528103 0x5360c28c1c822f 0x38a088c2ef0221) (w 0xbc2071c73d081e 0x72a0a7c919094a 0x470c415187d2 0x3aa0aec06b02af)) (q (w 0x12cc6ca815d150e 0x223c226814c82bf 0x39cc2da822f10c2 0x53601184b31b2a) (w 0x1e20b1c5b50f61 0x56c0af8163029a 0x26a43384079826e 0x2e20a6c1330906))) (q (q (w 0xdd429e83cb0c4e 0xe340a68d5f068a 0x57458181270266 0x144b787c28173) (w 0x13743fb41278caa 0xf8c58d8419029b 0xe4c17883990b2e 0x2ea0afc15d1162)) (q (w 0x1fc04980410dc2 0x202c40d822f102a 0x6439f40bb8046 0xe4c0af8399076e) (w 0x20543e083530176 0x8c405881b045e 0x664108811089a 0x49c00c88e50f85)))))) (q (q (q (q (q (w 0x19543d188130172 0x1e405c401980f2 0x75419780ce8173 0x2d1c1ba85190726) (w 0x40c08e80550916 0x9441f881511402 0xd3c0a5854119b6 0x57432a8023000a)) (q (w 0x33e10182b08177 0x1946a687410d4a 0x209c01780bf01ce 0x1e9441488370202) (w 0x534067402f8046 0xf5c2cb83e31626 0x22c41c982f10732 0x196011822f02ba))) (q (q (w 0x24c28c809b0e8d 0x1a3c4d7806500be 0x8bc1a9886b183a 0x22c4256409b8046) (w 0x147c0ac40bf82ba 0x17c04985190eaa 0x4641a98023017e 0x19544728cdb0136)) (q (w 0x2ec04d80db0176 0x8bc32a88e519b6 0x24c234409b8046 0x14cc43c82af00ca) (w 0x239466d83530136 0x6405d8023005e 0x24e03c80b90caa 0x39c03f80cf08f9)))) (q (q (q (w 0x227443280fb03ea 0x8c017809310e6 0x2e400c80790176 0x1eec65380648127) (w 0x24c3da87ad039e 0x19544728cdb06a6 0x6403c80bb005e 0x149c28c40658172)) (q (w 0xbbc35287510eaa 0x13142ab4093868a 0x1464334851f043e 0x23fc0ea870d0c8a) (w 0x24c03f8d2b0082 0x1eec447888510d6 0x29a049c22f068a 0x1d443a3851903aa))) (q (q (w 0x26e1a282ef0d4a 0x131428c851f13c9 0x1fc4ea897903aa 0xd140ed88610136) (w 0x1a24469868b055e 0x329a04dc22f183a 0x26c0e786a511ca 0x11a204dc0230126)) (q (w 0x217429988ff0f36 0x1a2445b809b0f5a 0x8bc04982af183a 0x2e405d8023005e) (w 0x24e03280790032 0x7d403f86a508f9 0x1ed4439889d10ca 0x2ec01780650126))))) (q (q (q (q (w 0x8c03c80190172 0x574071801980d6 0x1d2a017c4b31b2a 0xabc24f832d0782) (w 0x1cf444788d71362 0x56c09b815d0b6a 0x8c2598d95005e 0x2832017c1630032)) (q (w 0x5744b5813b04fa 0xde42e04065805e 0x1b0c0928cdb095a 0x19437f88e5098e) (w 0x57400c8655005e 0x9423f801980d6 0xfb437140198032 0x1432a85b5022a))) (q (q (w 0x223a017c15d0032 0x16d428e40658712 0x56c01780799c82 0x19542a080190046) (w 0x109c24c4093800a 0xfcc2bb82dd1502 0x24b44628a4f01d2 0x1a2434888b70cf2)) (q (w 0x25141248a4e8137 0x4140c686670716 0xaac04d88f7051e 0x2f5c04680890552) (w 0x235c695876f06be 0x1f6443d886f10c2 0x16d411781df01d6 0x640ae8e731c82)))) (q (q (q (w 0x24c0ad81370046 0x1e4739408982c6 0x22400c802302b6 0x26440bf86e280f3) (w 0x392044c655000a 0x552049c0790032 0x12c400bc57f002e 0x57400c80790137)) (q (w 0xe2c115818c814f 0x2e617f89d30436 0x30c78889430b3d 0x2ee413880b018a) (w 0x190406589450b3d 0x202c05d813f1e2a 0xfda05dc8270202 0x29fc24a8a8b066e))) (q (q (w 0x25fc49687030862 0x2e4333866b11a6 0x1cb415a82b30176 0x29c41b8521089a) (w 0x209c2e887c7008a 0x20bc0dc88290202 0x1f144158831105a 0x24c01186551016)) (q (w 0x57205fc01900f2 0x132437840cb8136 0x33e11783f5098a 0x258c06dc2670929) (w 0x1c141d583a7125a 0x3ae2ab8b1b0e16 0x24fc05880c50861 0x234089838b116e)))))))) (q (q (q (q (q (q (q (w 0x1c9c2f680da8163 0x2c42a940c58daa 0x13840c680c511a6 0xaec07584c509c6) (w 0x148422683f9057e 0x204411780cb1042 0x206440d88171026 0x5742dc87c1102a)) (q (w 0x24fc19f40b18046 0x1a242b683ab074e 0xabc3de80450232 0x1c647118863183a) (w 0x3c42062c871112e 0xb644bf844907b6 0x236c09f83ab0c82 0x181c3bc839701d2))) (q (q (w 0x2e429184c5033e 0x1fb402280cf07ea 0x2e611781df110a 0xa1c33781ad0355) (w 0x91407380c30512 0x1a2415288c511ee 0x19ac46989450c16 0xaa415580b90cce)) (q (w 0x398c442886b17ae 0x8c0ef822f0caa 0x12f42b6885e8173 0x1b4c05c8389055e) (w 0x1744011822f0caa 0x2e443d80648173 0x174406281df0a6a 0x8c1c0822f014e)))) (q (q (q (w 0x24c05f80b10caa 0xa8a032c01900f2 0x29e157844d01de 0x21941e48017113a) (w 0x2c403288731c7e 0x5740118093017e 0x19603c80190962 0x1ecc1c480170f75)) (q (w 0x1ebc3d287b50f5a 0x12c403c80650f46 0x1ac011801902ba 0x19636987d4802f) (w 0x5c0ae802f01c5 0x1ac739402f80d6 0x25bc2da86e280f3 0x223a049c655000a))) (q (q (w 0x22dc34485b5183a 0x10640738e6c8163 0x28ec24f84090782 0x8c39e89b1125e) (w 0x56c11780b102ba 0x5c01181370126 0xbe0358079005e 0x22203cc06b0135)) (q (w 0x22600c84b1005e 0x111c12f80550e59 0x40429086ff0d86 0x20c441781b9106e) (w 0xbc03c80231016 0x2240ae8019002e 0x1a2c5aa8e808127 0x9c41fc8d3d17ae))))) (q (q (q (q (w 0x111c12f858900aa 0x1bfc26386c31476 0x1e4011822f02ba 0x57400c8017005e) (w 0x18ea04dc0930112 0x111c3ca87270b12 0x1b0c0e486791476 0x1bfc3a782a3098e)) (q (w 0x219444e8e01055e 0x206c71f88910792 0x8c04480930136 0x6400b802f00f2) (w 0x12ec00bc06b02ba 0x68c6478d40805f 0x6d418e8021098a 0x27944d989d50cca))) (q (q (w 0x1e43dd837d055e 0x1ecc11781df005e 0x5c3d187a50f6a 0x8c00c815d0b72) (w 0x5c012847f002f 0x5c00d804e802f 0x86460e401982ba 0x113431a818501de)) (q (w 0x16d446b886f10c2 0x4dc00c815b055e 0x12cc0ae80231b2a 0x57400d80168033) (w 0x7c045843e8043 0xed41a1839300fe 0x21bc41686e3029e 0x142da8817111e)))) (q (q (q (w 0x8400b815d0caa 0x21840ef80a6800b 0x205c44788d710de 0x140ad85b51c82) (w 0x57401180190042 0x18c20d400580d6 0x239448682fd0306 0x57400b8655095a)) (q (w 0x7e00b801983da 0xe3454f402f800a 0x270c09a8484809f 0x15c0338b6700ee) (w 0x1a41a38a150726 0x1f0c02782ef076a 0x39439586550ba2 0x57401780050042))) (q (q (w 0x1a43aa4057802e 0x21ac4a588971c02 0x35a43eb4063906e 0x1d040418a51063e) (w 0x1f1c22680690176 0x20ac4148101104e 0x13c1da806306be 0xbc07280570ba2)) (q (w 0x195400b80050042 0x2752033c02302ba 0x2d9c3a382230106 0x1f4400a81df00d2) (w 0x561da82ef10c6 0x1de38c80690875 0x1fc1118e650725 0x1dc0ef805915d6)))))) (q (q (q (q (q (w 0x4d203cc2af076a 0x1d403481950596 0x46413887d1002a 0x19c15780790206) (w 0x174402783b500c6 0xbc072872b00ae 0x8c0ae86550042 0x160358005002e)) (q (w 0x5c00c801582c6 0x8b403f89d48033 0x1a41a387390726 0x174402788cb0dbe) (w 0x3bc6ce82450986 0x1eec07285cd055e 0x1ecc0ef80150042 0x5c01186550032))) (q (q (w 0x143d287a302ba 0x2a448c400580d6 0x561df83810856 0x24640198af90f21) (w 0x4dc2da8861111e 0x1400a83bf0036 0x128a00ac15d002e 0x12d40e6847709aa)) (q (w 0xca400d86d114ca 0x5427680ed0052 0x5c00283bf02ba 0x1a4136873e802b) (w 0x2be43e1805504e2 0x202c2e8804f098e 0x7c06883bf0caa 0x54010800502ba)))) (q (q (q (w 0x1da00cc0170046 0x9c423b8223020e 0x2be459a873b00aa 0x174424f804f098e) (w 0x8400f80d10032 0xefc0ae80230caa 0x5600a8017000a 0x5424f84c7021d)) (q (w 0x160028017077e 0x16002802508fe 0x14640f58be91a25 0xc3426787c706aa) (w 0x5cc1f6800701fa 0x20940b485b5105a 0x2e8a00ac001000a 0x23f40fc80179782))) (q (q (w 0xccc4168be91606 0x4040c88aa90b6a 0x20a40028825002a 0x10c3a040158002) (w 0x30bc5d2804902e2 0x193c02f805b05d6 0x5cc28a85190016 0xfb45fd8cdb06aa)) (q (w 0x209c0b485b5105a 0x400a8837063e 0x2094414868d18da 0x14011810b0f4a) (w 0x5627b86de8017 0xb2200cc47112de 0x17d436f8a2900de 0x123c223851f12de))))) (q (q (q (q (w 0x1dec0b882ad1266 0x1fac03f8c5b0032 0x1c07e830d099e 0x1ea41d085b50f62) (w 0xc085822f0f5a 0x2e8c5d64019800a 0x6e27984f51782 0x2fa447e801718e5)) (q (w 0x1dea00bc01b099e 0x643d580170762 0x1ec411b88d312f6 0x1ee4117879d0b6a) (w 0x1eb43d483a101b2 0x2c001810b0f6a 0x1dea00bc0050046 0x111c22e896f002a))) (q (q (w 0x1374496830d1952 0x2c4c3d886910f56 0x1eec2da8c1d0f7a 0x1eb41d0822f002e) (w 0x2c00187a90f6a 0x2e00280230216 0x4cc0b9803d0a21 0x99200ac00501be)) (q (w 0xc7c413801787d6 0x31b40008015106e 0x1e9441288290d1a 0x14011880b1062) (w 0x24b402540158016 0x30743de86910f56 0x8bc0ab81310f76 0x1ed43d68cbd0742)))) (q (q (q (w 0x5400187a30f52 0x2e00280230016 0x245c44f805d0fb5 0xd2c0b8821d0886) (w 0xfb40dc87c7008e 0x20a4636883104ca 0xbc44b08005104a 0x1e94000800b0222)) (q (w 0x20b45ee8adb0e46 0x1e9400087f30b6a 0x209a00ac00b096a 0x1441281010bf6) (w 0x163415981228033 0x6e04e86070286 0x7e1cb80970109 0x7a010c02713bd))) (q (q (w 0x1943b180450036 0x89c010896f17f6 0x20dc29088f50456 0x16d44168019002a) (w 0x20bc34687f318da 0x20c43d288251052 0x2c07f87c51056 0xa3c3734015800a)) (q (w 0xe5c661865d04b6 0x6e117841f0846 0xd7c00d8c930a59 0x36425a896115ce) (w 0x14c200fc19d0742 0xbcc29184d70036 0x7c3d5838313ea 0x26ec3ac8ddf033a))))))) (q (q (q (q (q (q (w 0x8dc5ee88d312f6 0x1ee43dd85b50f62 0x77c06c822f0712 0x1eb43d983a10046) (w 0x1e743d787a90f6a 0x12d407f80150006 0x6200ac0050016 0x20bc3468c6d002e)) (q (w 0xc41888251052 0x8c00a80050016 0x1eec09887b8802f 0x1ecc1d0838901b2) (w 0x1e943d487b50f5a 0x8c00b87a30f5e 0x2e002800b002a 0x5600283b9101d))) (q (q (w 0x37d400a835d17ad 0x1d2a00bc005101e 0xabc3c8855d0392 0x2640b040198066) (w 0x141c3c2401b8dfe 0x1440587a518da 0x1a2421785d6803f 0x1d2c2ad89d709ba)) (q (w 0xf840208c9b0e1a 0x1e3c048822f0732 0x20b443d806d093e 0x16d4739897d0f62) (w 0x8c002800b0f42 0x190402a8b548043 0x127c0a0811f088e 0x3dc41b84010b12)))) (q (q (q (w 0x2574056820f0f1e 0x209463683eb0182 0x55c002880b0f4a 0x1cfc1d280b4804b) (w 0x1440d880f102e 0x1e3c24f40278046 0x119c017c3eb0053 0x10600580050042)) (q (w 0x129c4528cd10159 0x9c1ad8399077a 0x206c3d1880f102e 0x140118021004a) (w 0x22e473040438016 0x257402a80e71a7a 0x1160ab80050182 0x30432080d71139))) (q (q (w 0x9a43ca8c650a0e 0x84011800511ba 0x114021804102ae 0x2c0118021004a) (w 0x2401740418082 0x2c00280210082 0x202c2a787a48013 0x21c3a04021800a)) (q (w 0x16d432286690036 0x20c4412882d0042 0x2401180050016 0xc9c006402f82ae) (w 0x2afc2eb877d13de 0x244029888f0512 0x218446b822f0032 0x16d4739897d102e))))) (q (q (q (q (w 0x360058023000a 0x2c002801b004d 0x6601781570012 0x3400580050035) (w 0x9e0048157005e 0x106002885704a9 0x235c3a58247111d 0x1864099804106b2)) (q (w 0xbc00680190132 0x316c6a3800902ae 0x1060028023004e 0x222444e82af01e9) (w 0x104099887f10aa 0x6400280990c32 0x240ab802f001a 0x3601180271a8e))) (q (q (w 0x6c30c8c5b06b1 0x1ed42da822f0132 0xbc00687b10f52 0x14005800902ae) (w 0xab418240098046 0x1e740e481e70ef6 0x316c2488738801b 0x8bc68287ab001a)) (q (w 0x1ea42d88cbf01aa 0x1ee43da87a30f4a 0x2425f800b000a 0x127a006c0230002) (w 0xcec0268a19078e 0x326c2d088bc8033 0x15472285188037 0x25bc3e3819906aa)))) (q (q (q (w 0x202c3d287850212 0x254400d849e804f 0x23f401988371606 0x2fec0b98027104e) (w 0x6e0e487851016 0xa9c65b851f0471 0xa8c18c89bd0aea 0x6c0dc882f054a)) (q (w 0x1904084894513ee 0x2094636801f0f0a 0x1234002880b0f4a 0x28640bd401b8392) (w 0x6413e85d709e6 0x17d200fc1c912de 0x15415e8951021a 0x1a241458243054e))) (q (q (w 0x9c438688b700a6 0x38e43c180311102 0x143e088150f46 0x10d2013c22f097e) (w 0x212c3c48f11032e 0x144408091011a 0x2c0c60981f8805f 0xcc21a87bb0666)) (q (w 0xbc3d5877b021e 0x24fc15082490aee 0x5dc0ee88b70cf2 0x8bc69e8bd70d12) (w 0x17d2017c7370a0a 0x2c0c4a887130a7e 0xbc15382ad00aa 0x16e400f88fd004e)))))) (q (q (q (q (q (w 0x6c0e480a517d2 0x127c2608c9a804f 0xbe00580051432 0x204440c82710631) (w 0xce00287a31c72 0x22dc3d98db510c5 0x34f45eb868903be 0x24418c4041845e)) (q (w 0xab43bd87930f16 0x5c01987370082 0x9c25a8bdd005e 0x240e4801b045e) (w 0x5e005800d0046 0x1a541c882fb0f7d 0xec01c84eb0dd2 0x1c0c050803718ba))) (q (q (w 0x1d041d289d70c3e 0x202c3e287a5104a 0x23e4038401b800a 0xe9435d870d028a) (w 0x1e8c407873f0062 0x351c00487c1102a 0x1a013c00518b6 0x240068cdb0306)) (q (w 0xbe06e84f6800f 0xc625381890945 0x2fec4b7802f000d 0x156a003c0090016) (w 0x1a2438188f71472 0xbcc1c38e7c805f 0xce0028c5b0efa 0x1ecc3a689d710a5)))) (q (q (q (w 0x25ec0198905000e 0x186401788b711a6 0xc40b780dd134a 0x351c62d801b004e) (w 0x12fc00280a5002e 0x8c00685b90012 0x5425040178016 0x26ec09588330236)) (q (w 0x8bc1cc802f11a6 0x1a8c09c849f0336 0x1c5414080610132 0x12fc002803f0d32) (w 0x8c00685b90012 0x18200ac0170016 0x5e44174017807a 0x202c3d28c6d104e))) (q (q (w 0x351c0c9401b800a 0x24005801f000e 0x8c46e87b5001a 0x35b2003c005002a) (w 0x64632826901ce 0x206c004800b0392 0x38fc00288dd0f6a 0x660118015000e)) (q (w 0x1aec335860b0289 0x643a7867b09a6 0x2f7450c849f0732 0x240038e3f096a) (w 0x1ed442a800b001a 0x1400a802311ba 0x1d3c0e48c64800f 0x22741578ddb00b2))))) (q (q (q (q (w 0x1c00b82811c7e 0x20c400680090016 0x23743da88551036 0x1e00280150046) (w 0x22746ff895102c1 0x1e54168812d0512 0x251441881c904d2 0x1a24320896312fe)) (q (w 0x23f440d8db5116e 0xf2418c889100c2 0x1401188dd10aa 0x5400687b510ca) (w 0x3600380090016 0x2274178837700f9 0xb460e89a515f2 0x23f40068d470326))) (q (q (w 0x22dc448868900c2 0x21941e48db50632 0x1ed401188dd000e 0x54418881b10aa) (w 0x2cc0058009000a 0x17341f5830a800f 0x1eec1578bed088e 0x1eb43d287a30f72)) (q (w 0x3ca004c0050002 0x31cc21c81530732 0x26424088f305c6 0x16c465f800906ca) (w 0x1eb431b87b90013 0x55c00287a90816 0x55c5fd8001000e 0x1400487a88017)))) (q (q (q (w 0x18dc0ab87b9000e 0x4005816d0f5a 0x6ba004c15717f6 0x26fc65f868911a6) (w 0x1ce40118c5b03ce 0x43d287b90012 0x111c03d4009800a 0x40c39b835101aa)) (q (w 0x24b468281df0546 0x1a442d88cbf0cf2 0x55c0f387c90d12 0x243bd82ad0046) (w 0x43d287a30f72 0xa000c0b3000a 0x13e449a4003800a 0xef44ec847b0013))) (q (q (w 0x2e0038005093e 0x47c3e384010155 0x44417400d87d6 0x343c28121137a) (w 0x190432289450d6e 0x202c05681030282 0x239427d8c6d104a 0x20b42da8081106e)) (q (w 0x140118003000e 0x107c078400d8002 0x12541c7839b073e 0xc7c4a289630daa) (w 0x190445b809f089a 0x340108101104e 0x15442da8081106e 0x20ac40585b9000e))))))))) (q (q (q (q (q (w 0x1d8c6368829104a 0x140118003105a 0x1194004400d8002 0xf844e68567077a) (w 0xa2004c007000a 0x20b4002800900da 0xef462680d28013 0x1a240648919111e)) (q (w 0x36d418c88b7110e 0x205c004886111ae 0x25f42da8091105a 0x2600380050966) (w 0x941448b791cc1 0x1544ae85d701ce 0x248c00580990a1a 0x4004808105ca))) (q (q (w 0x340028023000e 0x444a086de8013 0x239400080070102 0x8a4130400d800a) (w 0x2bac4968689044a 0xa7c081867f0cf2 0x10140ef824500a2 0x1e7400684b10f66)) (q (w 0x8c3ac87a90f5e 0x16d404087bb055e 0x1c00287b10f5a 0x243d287a30002) (w 0x107c1cd80b6801b 0x7f455a89cb0846 0xb82008c2af0806 0x15b4211841f0a5e)))) (q (q (q (w 0xabc11289550ffa 0x88c28f816a802b 0x313460e85e30e72 0x1b8436b869312c6) (w 0xa3c145801503b2 0x1e742a885050022 0x19d2008c2af0f5e 0xabc20189cb083e)) (q (w 0xa2c00a8da0802f 0x1bbc0638017051e 0x1ecc24081df1b3a 0x1eac4e280ef0022) (w 0x13ec3dd82af001a 0x16e43d685b50102 0x1ea43d287af0f46 0x8c3ac87b1000a))) (q (q (w 0x3600380010012 0xf3c144858903c5 0xabc0b785d70b9e 0xef4005850d18e6) (w 0x248c48d80cd0f76 0x17ac0b1808105ca 0x1e8c0038005001a 0x2600080090f4a)) (q (w 0x37942d6821d1169 0x88c7638095179a 0x2f42768921190a 0x1c0708007000a) (w 0x24011800518da 0x193c331400b8002 0x209c4b78035022e 0xc343668399063e))))) (q (q (q (q (w 0x1c41b84ed02e6 0x23c04280a2801b 0x19ac305892d0282 0x6e4629819d0442) (w 0x20dc3b1800d096a 0x20944148c6d0016 0x42c00387c51056 0x1400080090046)) (q (w 0x3c00d400b8006 0x4c25f8007000a 0x8c00188251052 0x400380050016) (w 0x15142a640038012 0x13b426785eb049a 0x1cc73387be8017 0x5bc08b88ef05e6))) (q (q (w 0xa5c2a684170e82 0xe641e884a50822 0x37ec57185eb0ad6 0x2fec251849f0ace) (w 0x1c001800b1176 0x40048005104a 0x50c0578744801b 0x105c07382f31a46)) (q (w 0xf4457982890832 0x127c6fd856b0732 0x2c01180051176 0x1c00080090006) (w 0x2734094400b801a 0x4001800b0ff6 0x31da001c0070012 0x45a005c007003a)))) (q (q (q (w 0x13b4186896f09ee 0x2ec422e85cd0ef6 0x4ba006c7bb0f5a 0xa2420b8c1705e6) (w 0x37ec2b5839915e6 0x3e445d800d093e 0x1c011800b0f76 0x1e943d180010012)) (q (w 0x2e00280030f52 0x1ce4657813d0651 0xac3dd82af1bb6 0x34142cc802303be) (w 0x1e8c3d287a90016 0x1c00280090006 0x102c23f40018002 0x1c00081470292))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h59 h76 h91 h95 h97 h107 h108 h114
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4029 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1094 18),(R u34 Z2132 34),Z3323⟩,⟨⟨Z307,Z4147,Z307,Z307⟩,(R u95 (R u91 Z1379 91) 95),Z2376,Z3596⟩,⟨Z591,(R u107 Z1780 107),(R Z2697 u114 114),Z3823⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,(R (R Z2960 u123 123) u125 125),(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4064 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1155 u31 31) u55 55),Z2240,Z3395⟩,⟨⟨Z378,Z4166,Z378,Z378⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2483 u108 108) u111 111),Z3641⟩,⟨(R (R Z665 u79 79) u93 93),(R u34 Z1813 34),Z2755,Z3861⟩,⟨Z936,Z2019,Z3003,(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4093,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R (R Z1232 u87 87) u96 96),(R (R Z2325 u111 111) u125 125),Z3462⟩,⟨(R u1 Z417 1),Z1516,(R u59 Z2596 59),Z3703⟩,⟨(R (R Z748 u31 31) u47 47),Z1877,Z2789,(R Z3903 u96 96)⟩,⟨(R u18 Z986 18),Z2046,(R u59 Z3079 59),(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1302 18),Z2356,Z3519⟩,⟨(R Z483 u2 2),(R u34 Z1715 34),Z2653,Z3764⟩,⟨Z791,(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128),(R (R Z3924 u76 76) u93 93)⟩,⟨Z1039,(R u107 Z2091 107),(R (R Z3200 u61 61) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4033 u87 87),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3335⟩,⟨⟨Z314,Z4154,Z314,Z314⟩,Z1394,Z2380,Z3614⟩,⟨Z621,(R u107 Z1790 107),(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨(R u18 Z891 18),(R (R Z1984 u47 47) u55 55),Z2965,Z3949⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1187,Z2276,Z3424⟩,⟨Z396,Z1501,(R (R Z2487 u108 108) u128 128),Z3661⟩,⟨Z694,(R u98 Z1829 98),Z2762,Z3874⟩,⟨(R u91 Z963 91),Z2026,(R Z3013 u114 114),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4101,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1254,Z2330,Z3467⟩,⟨(R u1 Z424 1),(R (R Z1547 u93 93) u96 96),(R u59 Z2609 59),Z3735⟩,⟨Z778,Z1886,Z2799,Z3909⟩,⟨(R u82 Z1007 82),Z2053,Z3091,Z3991⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,(R u82 Z1316 82),Z2361,Z3540⟩,⟨Z513,(R u34 (R Z1729 u2 2) 34),Z2670,Z3793⟩,⟨Z796,(R u34 Z1918 34),Z2912,(R Z3930 u76 76)⟩,⟨Z1048,Z2100,Z3221,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4055 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1119 82),(R u98 Z2163 98),Z3351⟩,⟨⟨Z320,Z4158,Z320,Z320⟩,Z1412,Z2450,Z3618⟩,⟨Z630,Z1799,Z2732,Z3849⟩,⟨(R u82 Z902 82),(R Z2006 u111 111),Z2978,Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4075 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,(R (R Z2299 u47 47) u61 61),Z3439⟩,⟨Z402,Z1506,(R (R Z2537 u97 97) u114 114),Z3670⟩,⟨Z703,(R Z1850 u108 108),Z2776,Z3879⟩,⟨(R u18 Z972 18),Z2034,(R u63 (R u59 Z3019 59) 63),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4108,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u91 Z1277 91),Z2338,Z3493⟩,⟨(R u65 Z446 65),(R (R Z1629 u31 31) u64 64),Z2636,Z3745⟩,⟨Z782,Z1893,Z2859,Z3915⟩,⟨(R u82 Z1011 82),Z2057,(R (R Z3119 u123 123) u128 128),Z3998⟩⟩,⟨⟨⟨Z277,Z4136,Z277,Z277⟩,(R u82 Z1332 82),Z2365,Z3559⟩,⟨(R u107 (R u91 Z558 91) 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680,Z3801⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),(R u98 Z1936 98),Z2922,(R Z3935 u76 76)⟩,⟨(R u18 Z1077 18),Z2109,(R (R Z3225 u125 125) u128 128),(R (R Z4018 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4060 u93 93),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1132,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3372⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4162,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,(R u91 Z1429 91),(R (R Z2460 u47 47) u64 64),Z3633⟩,⟨Z634,(R u34 Z1803 34),(R (R Z2750 u119 119) u125 125),Z3855⟩,⟨(R u82 Z910 82),Z2011,Z2995,Z3959⟩⟩,⟨⟨⟨Z158,Z4079,Z158,Z158⟩,Z1224,Z2309,Z3452⟩,⟨Z406,Z1512,(R u34 (R u18 Z2557 18) 34),Z3686⟩,⟨Z721,Z1866,Z2782,(R Z3897 u79 79)⟩,⟨(R u18 Z982 18),Z2042,Z3071,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1293 18),Z2343,Z3500⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2645 u119 119) u123 123),Z3760⟩,⟨Z786,(R Z1900 u97 97),(R (R Z2883 u55 55) u64 64),(R (R Z3919 u76 76) u79 79)⟩,⟨Z1027,Z2064,Z3177,Z4005⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,(R u91 Z1370 91),Z2370,Z3589⟩,⟨Z585,Z1765,Z2690,Z3809⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z2932,(R Z3939 u76 76)⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3317,(R Z4024 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4030 u87 87),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1095 18),(R u34 Z2135 34),Z3325⟩,⟨⟨Z308,Z4149,Z308,Z308⟩,(R u91 Z1381 91),Z2377,Z3602⟩,⟨Z618,(R u107 Z1781 107),(R Z2699 u114 114),Z3826⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),(R (R Z2961 u123 123) u125 125),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4065 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,Z2241,Z3397⟩,⟨⟨Z384,Z4167,Z384,Z384⟩,(R (R Z1471 u31 31) u61 61),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3642⟩,⟨(R (R Z667 u79 79) u93 93),(R u34 Z1814 34),Z2756,Z3866⟩,⟨(R Z941 u27 27),Z2020,Z3004,(R (R Z3965 u79 79) u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4095,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R (R Z1233 u87 87) u96 96),(R (R Z2326 u111 111) u125 125),Z3463⟩,⟨(R u1 Z420 1),Z1525,(R u59 Z2602 59),Z3706⟩,⟨(R (R Z749 u31 31) u47 47),Z1880,Z2793,Z3904⟩,⟨(R u82 Z997 82),Z2047,(R u59 Z3080 59),(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4128,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1303 18),Z2357,Z3521⟩,⟨(R (R Z509 u66 66) u76 76),(R u34 Z1719 34),Z2654,Z3767⟩,⟨Z792,(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),(R (R Z3925 u76 76) u96 96)⟩,⟨Z1043,(R u107 Z2093 107),(R (R Z3201 u61 61) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4050 u93 93) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),(R u98 Z2152 98),Z3337⟩,⟨⟨Z315,Z4155,Z315,Z315⟩,Z1406,Z2381,Z3615⟩,⟨Z622,Z1791,(R (R Z2722 u55 55) u61 61),Z3831⟩,⟨(R u18 Z894 18),Z1985,Z2966,Z3951⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4071 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,Z2283,Z3427⟩,⟨Z399,Z1502,Z2488,Z3663⟩,⟨Z695,(R u98 Z1837 98),Z2767,Z3875⟩,⟨(R Z966 u87 87),Z2028,(R Z3015 u114 114),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4104,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1259 u27 27),Z2331,Z3488⟩,⟨(R u1 Z426 1),(R (R Z1548 u93 93) u96 96),(R u59 Z2614 59),Z3738⟩,⟨Z779,Z1887,(R Z2802 u114 114),Z3912⟩,⟨(R u82 Z1008 82),Z2054,(R Z3097 u64 64),Z3993⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4132,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1323 82),Z2362,Z3542⟩,⟨Z517,(R u98 Z1735 98),Z2671,Z3794⟩,⟨Z797,(R u34 Z1922 34),(R u59 Z2914 59),(R Z3931 u76 76)⟩,⟨Z1059,(R u107 Z2102 107),Z3222,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4056 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),(R Z2166 u108 108),Z3352⟩,⟨⟨Z330,Z4159,Z330,Z330⟩,Z1413,(R (R Z2456 u47 47) u64 64),Z3619⟩,⟨Z631,(R u34 Z1800 34),Z2733,Z3850⟩,⟨(R u82 Z903 82),(R (R Z2008 u111 111) u119 119),Z2989,Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4076 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,(R (R Z2300 u47 47) u61 61),Z3445⟩,⟨Z403,Z1507,(R (R Z2538 u97 97) u114 114),Z3680⟩,⟨Z712,Z1852,Z2778,Z3881⟩,⟨(R u18 Z973 18),Z2039,(R u63 (R u59 Z3023 59) 63),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4109,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1286 u93 93),Z2339,Z3495⟩,⟨(R u65 Z447 65),(R (R Z1630 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3756⟩,⟨Z783,Z1894,Z2875,Z3916⟩,⟨(R u82 Z1012 82),Z2059,(R (R (R Z3120 u108 108) u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨Z281,Z4137,Z281,Z281⟩,(R u82 Z1334 82),Z2367,Z3560⟩,⟨Z574,Z1746,Z2681,Z3803⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R u98 Z1937 98),(R u59 Z2926 59),(R Z3936 u76 76)⟩,⟨(R u18 Z1081 18),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128),(R (R Z4019 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4061 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3375⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4163,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,(R (R Z1446 u76 76) u96 96),(R Z2461 u64 64),Z3635⟩,⟨Z643,(R u34 Z1810 34),(R Z2751 u125 125),Z3856⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2013,Z2997,Z3960⟩⟩,⟨⟨⟨Z159,Z4083,Z159,Z159⟩,Z1227,Z2320,Z3456⟩,⟨(R u1 Z408 1),Z1513,(R u34 (R u18 Z2560 18) 34),Z3688⟩,⟨Z722,Z1868,Z2783,Z3899⟩,⟨(R u18 Z983 18),Z2043,(R u59 Z3073 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4113,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1296 18),Z2344,Z3505⟩,⟨Z455,(R u34 (R u1 Z1668 1) 34),(R (R Z2646 u119 119) u123 123),Z3761⟩,⟨Z787,(R Z1901 u97 97),(R (R Z2884 u55 55) u64 64),(R Z3920 u76 76)⟩,⟨Z1032,Z2071,Z3197,Z4006⟩⟩,⟨⟨⟨Z289,Z4141,Z289,Z289⟩,(R u95 (R u91 Z1372 91) 95),Z2371,Z3591⟩,⟨Z587,(R Z1770 u43 43),Z2691,Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),Z2946,(R Z3940 u79 79)⟩,⟨(R u18 Z1088 18),(R u34 Z2126 34),Z3318,(R Z4025 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4031 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1103 82),(R u34 Z2137 34),Z3327⟩,⟨⟨Z309,Z4151,Z309,Z309⟩,(R u95 (R u91 Z1384 91) 95),Z2378,Z3604⟩,⟨Z619,Z1782,Z2700,Z3827⟩,⟨(R u18 Z887 18),(R (R Z1982 u47 47) u55 55),(R Z2962 u123 123),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4067 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1184,Z2242,Z3399⟩,⟨Z387,(R (R Z1473 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3644⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1826 98),Z2757,Z3868⟩,⟨(R u91 Z951 91),Z2021,Z3007,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨Z194,Z4097,Z194,Z194⟩,Z1235,(R (R Z2328 u111 111) u125 125),Z3464⟩,⟨(R u1 Z421 1),Z1545,(R u59 Z2603 59),Z3726⟩,⟨(R (R Z750 u31 31) u47 47),Z1881,Z2794,Z3906⟩,⟨(R u82 Z998 82),Z2051,(R u59 Z3081 59),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4129,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1305 18),Z2358,Z3536⟩,⟨(R (R Z511 u66 66) u76 76),(R u34 Z1720 34),Z2664,Z3773⟩,⟨Z793,(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128),(R Z3926 u76 76)⟩,⟨Z1044,(R u107 Z2094 107),(R Z3203 u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4051 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),(R u98 Z2160 98),Z3339⟩,⟨⟨Z317,Z4156,Z317,Z317⟩,Z1407,Z2435,Z3616⟩,⟨Z625,(R u107 Z1792 107),(R (R Z2724 u55 55) u61 61),Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),Z1991,Z2972,Z3952⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4073 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,Z2285,Z3432⟩,⟨Z400,Z1503,Z2512,Z3665⟩,⟨Z700,(R u98 Z1838 98),Z2768,Z3877⟩,⟨Z970,Z2029,(R Z3016 u114 114),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4105,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u91 Z1264 91),Z2332,Z3489⟩,⟨(R u65 Z441 65),Z1617,Z2623,Z3739⟩,⟨Z780,Z1888,(R Z2804 u114 114),Z3913⟩,⟨(R u82 Z1009 82),Z2055,Z3112,Z3994⟩⟩,⟨⟨⟨Z275,Z4133,Z275,Z275⟩,(R u82 Z1325 82),Z2363,Z3543⟩,⟨(R (R Z536 u27 27) u43 43),(R u98 Z1736 98),Z2678,Z3799⟩,⟨Z818,(R u34 Z1924 34),(R u59 Z2915 59),(R Z3932 u76 76)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u107 Z2103 107),Z3223,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4057 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1121 82),(R u107 Z2211 107),Z3353⟩,⟨⟨Z333,Z4160,Z333,Z333⟩,(R Z1418 u27 27),(R (R Z2458 u47 47) u64 64),Z3620⟩,⟨Z632,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3852⟩,⟨(R u82 Z906 82),(R (R Z2009 u111 111) u119 119),Z2992,Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4077 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1200,(R (R Z2302 u47 47) u61 61),Z3446⟩,⟨Z404,Z1509,(R (R Z2539 u97 97) u114 114),Z3682⟩,⟨Z718,Z1854,Z2779,(R Z3895 u76 76)⟩,⟨(R u18 Z974 18),Z2040,(R u63 (R u59 Z3029 59) 63),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4110,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1288,Z2341,Z3496⟩,⟨(R u65 Z449 65),(R (R Z1631 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3758⟩,⟨Z784,Z1898,(R (R Z2880 u55 55) u64 64),Z3917⟩,⟨Z1023,Z2060,(R (R Z3121 u108 108) u123 123),Z4000⟩⟩,⟨⟨⟨Z282,Z4138,Z282,Z282⟩,(R u95 (R u91 Z1368 91) 95),Z2368,Z3561⟩,⟨Z575,Z1752,Z2682,Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R u59 Z2927 59),(R Z3937 u76 76)⟩,⟨(R u18 Z1082 18),Z2117,(R (R Z3227 u125 125) u128 128),(R Z4020 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4062 u93 93),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1153 u31 31) u55 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3380⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,Z1455,Z2476,Z3637⟩,⟨Z651,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3857⟩,⟨Z917,Z2014,Z2998,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4085,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2323 u111 111) u125 125),Z3458⟩,⟨(R u1 Z411 1),Z1514,(R u34 (R u18 Z2561 18) 34),Z3690⟩,⟨Z723,Z1874,Z2787,(R Z3900 u87 87)⟩,⟨(R u18 Z984 18),Z2044,(R u59 Z3074 59),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4124,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2345,Z3506⟩,⟨Z460,(R u34 (R u1 Z1669 1) 34),Z2647,Z3762⟩,⟨Z788,(R Z1903 u97 97),Z2897,(R Z3921 u76 76)⟩,⟨Z1037,Z2083,(R (R Z3198 u61 61) u64 64),Z4007⟩⟩,⟨⟨⟨Z293,Z4143,Z293,Z293⟩,(R u95 (R u91 Z1373 91) 95),Z2374,Z3594⟩,⟨Z588,(R u107 Z1777 107),Z2693,Z3816⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),Z2948,Z3941⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3319,(R Z4026 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4032 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1107 82),(R u98 Z2148 98),Z3328⟩,⟨⟨Z310,Z4153,Z310,Z310⟩,(R (R u91 Z1391 91) u123 123),Z2379,Z3613⟩,⟨Z620,(R u107 Z1789 107),Z2710,Z3829⟩,⟨(R u18 Z890 18),(R (R Z1983 u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4069 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1186,(R Z2247 u43 43),Z3417⟩,⟨Z395,Z1500,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3651⟩,⟨Z680,(R u98 Z1828 98),Z2761,Z3873⟩,⟨(R u91 Z952 91),Z2025,Z3010,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4099,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1242,Z2329,Z3465⟩,⟨(R u1 Z423 1),Z1546,(R u59 Z2608 59),Z3733⟩,⟨Z777,Z1882,Z2795,Z3908⟩,⟨(R u82 Z1000 82),Z2052,Z3085,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1306 18),Z2359,Z3538⟩,⟨Z512,(R u34 Z1723 34),Z2665,Z3774⟩,⟨Z794,(R u34 Z1917 34),(R Z2911 u128 128),(R Z3928 u76 76)⟩,⟨Z1046,Z2096,Z3220,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4053 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),(R u98 Z2161 98),Z3341⟩,⟨⟨Z318,Z4157,Z318,Z318⟩,Z1411,Z2446,Z3617⟩,⟨Z628,(R Z1795 u97 97),(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨(R u82 Z901 82),(R (R Z2005 u111 111) u119 119),Z2977,Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4074 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,(R (R Z2297 u47 47) u61 61),Z3434⟩,⟨Z401,Z1504,Z2525,Z3668⟩,⟨Z701,(R u98 Z1841 98),Z2773,Z3878⟩,⟨(R u18 Z971 18),Z2031,(R Z3017 u114 114),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4106,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u91 Z1265 91),Z2333,Z3491⟩,⟨(R u65 Z443 65),(R (R Z1628 u31 31) u64 64),Z2630,Z3741⟩,⟨Z781,Z1892,(R Z2805 u114 114),Z3914⟩,⟨(R u82 Z1010 82),Z2056,(R (R (R Z3118 u108 108) u123 123) u128 128),Z3997⟩⟩,⟨⟨⟨Z276,Z4135,Z276,Z276⟩,(R u82 Z1329 82),Z2364,Z3553⟩,⟨(R u107 (R u91 Z554 91) 107),(R u98 Z1739 98),Z2679,Z3800⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R u98 Z1932 98),(R u59 Z2916 59),(R Z3934 u76 76)⟩,⟨Z1076,(R u107 Z2106 107),(R (R Z3224 u125 125) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4059 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1126,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3357⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4161,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,(R u91 Z1424 91),(R (R Z2459 u47 47) u64 64),Z3632⟩,⟨Z633,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3854⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z2994,Z3958⟩⟩,⟨⟨⟨Z146,(R Z4078 u96 96),Z146,Z146⟩,Z1202,Z2307,Z3451⟩,⟨Z405,Z1510,(R u34 (R u18 Z2551 18) 34),Z3684⟩,⟨Z719,Z1860,Z2781,Z3896⟩,⟨(R u18 Z981 18),Z2041,(R u59 (R (R Z3042 u27 27) u43 43) 59),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4111,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1290 18),Z2342,Z3498⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),(R Z2644 u123 123),Z3759⟩,⟨Z785,(R Z1899 u97 97),(R (R Z2881 u55 55) u64 64),(R Z3918 u76 76)⟩,⟨Z1025,Z2063,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4003⟩⟩,⟨⟨⟨Z283,Z4139,Z283,Z283⟩,(R u91 Z1369 91),Z2369,Z3582⟩,⟨Z581,Z1753,Z2683,Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R u59 Z2928 59),(R Z3938 u76 76)⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),(R Z3229 u128 128),(R Z4022 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4063 u93 93),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u55 55),Z2236,Z3392⟩,⟨⟨Z377,Z4165,Z377,Z377⟩,(R (R Z1469 u31 31) u61 61),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3639⟩,⟨Z653,(R u34 Z1812 34),Z2753,Z3860⟩,⟨Z924,Z2016,Z3001,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4091,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1230 u87 87) u96 96),(R Z2324 u111 111),Z3460⟩,⟨(R u1 Z415 1),Z1515,Z2594,Z3697⟩,⟨(R (R Z747 u31 31) u47 47),Z1875,Z2788,(R Z3902 u93 93)⟩,⟨(R u18 Z985 18),Z2045,(R u59 Z3075 59),(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4125,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),Z2354,Z3517⟩,⟨Z463,(R u34 Z1714 34),Z2652,Z3763⟩,⟨Z789,Z1905,(R (R Z2906 u119 119) u128 128),(R (R Z3922 u76 76) u87 87)⟩,⟨Z1038,(R Z2088 u43 43),(R (R Z3199 u61 61) u64 64),Z4008⟩⟩,⟨⟨⟨Z300,Z4145,Z300,Z300⟩,(R u91 Z1375 91),Z2375,Z3595⟩,⟨Z590,Z1778,(R Z2696 u114 114),Z3817⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,(R (R Z2959 u123 123) u125 125),Z3942⟩,⟨(R u18 Z1093 18),(R u34 Z2131 34),Z3321,(R Z4028 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
