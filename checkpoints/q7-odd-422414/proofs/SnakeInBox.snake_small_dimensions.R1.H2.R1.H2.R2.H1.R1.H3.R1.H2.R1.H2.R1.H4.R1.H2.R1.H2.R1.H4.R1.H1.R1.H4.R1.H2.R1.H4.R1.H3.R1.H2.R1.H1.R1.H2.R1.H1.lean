import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2573208 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (lf 121508719730843) (lf 103366643761306) (lf 66526426767385)) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (lf 1482921) (lf 47834058006599) (lf 1612345848116297766)) (node (node (lf 114910844690577) (lf 85771570872336) (lf 114910844690577) (lf 114910844690577)) (lf 12684992683) (lf 1679437) (lf 62129722695729)) (node (node (lf 84628054252200188107210760) (lf 1982578) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 63225878437907) (lf 50033618214931) (lf 68727329366077))) (node (node (node (lf 4764917767) (lf 3211577) (lf 4764917767) (lf 4764917767)) (lf 86441664369572614550798358) (lf 68723570810909) (lf 121510733439179)) (node (node (lf 43431850270727) (lf 3424615) (lf 43431850270727) (lf 43431850270727)) (lf 3825541159) (lf 127007486173319) (lf 66528037642281)) (node (node (lf 5570256915) (lf 105563317338136) (lf 5570256915) (lf 5570256915)) (lf 11142049619144025096206) (lf 14832738445) (lf 64329148555347)) (node (node (lf 7969822186296669536392) (lf 128655746220096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7852204085) (lf 1089990970819895442) (lf 2072769))) (node (node (node (lf 40133315338247) (lf 3547567) (lf 40133315338247) (lf 40133315338247)) (lf 2214846493) (lf 9298023808194401697964) (lf 1135028616763703500)) (node (node (lf 96217938927759) (lf 3408241) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 15638012103) (lf 1630362445917274154)) (node (node (lf 10182981046451145187346) (lf 131951865233436) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 35737416622097) (lf 114363102478478) (lf 68727597867123)) (node (node (lf 85232590831888008332066826) (lf 126458467762266) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 66524816023605) (lf 16443482325) (lf 3449251))) (node (node (node (lf 2885804043) (lf 3359055) (lf 2885804043) (lf 2885804043)) (lf 88521357631633) (lf 11806208975238511067168) (lf 193520355442720)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 129205167022219) (lf 12175328513094859710474) (lf 13429734148749316948012)) (node (node (lf 87421443301523) (lf 1425454) (lf 87421443301523) (lf 87421443301523)) (lf 97318524493969) (lf 114912858316945) (lf 1135043461982617780)) (node (lf 120409073868947) (lf 1116994424494424216) (lf 118761685926038) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (lf 121508719730837) (lf 35738222026805) (lf 119311441666201)) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (lf 25841275035655) (lf 47834057990151) (lf 128108608413863)) (node (node (lf 7674638256168252850316) (lf 102264245534736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 7315529805) (lf 1657386792527921200)) (node (node (lf 101715631349911) (lf 113262180548666) (lf 101715631349911) (lf 101715631349911)) (lf 133603213615283) (lf 120410953392339) (lf 208915598770236))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (lf 88521357615255) (lf 106115557187765) (lf 120960977617098)) (node (node (lf 25840603750411) (lf 3342697) (lf 25840603750411) (lf 25840603750411)) (lf 7046897705) (lf 1035945575462789254) (lf 132506789404873)) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (lf 97318524510375) (lf 44535523139599) (lf 1666395641519816754)) (node (node (lf 17044376608787) (lf 117661569302606) (lf 17044376608787) (lf 17044376608787)) (lf 12416622771) (lf 5704933397) (lf 138555110064320))) (node (node (node (lf 92918464454791) (lf 3260741) (lf 92918464454791) (lf 92918464454791)) (lf 35736342749201) (lf 4362592287) (lf 1135028616360984732)) (node (node (lf 113810124955787) (lf 3359091) (lf 113810124955787) (lf 113810124955787)) (lf 58827026554891) (lf 14027399305) (lf 129758144512202)) (node (node (lf 117108257235091) (lf 1294366) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 5436465229) (lf 68727597867061)) (node (node (lf 102815008792731) (lf 138553095848026) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023577) (lf 48934106488855) (lf 3383707))) (node (node (node (lf 5033517067) (lf 3490127) (lf 5033517067) (lf 5033517067)) (lf 106113677910161) (lf 12953559217) (lf 1859683)) (node (node (lf 44531361882121) (lf 3441021) (lf 44531361882121) (lf 44531361882121)) (lf 1417261) (lf 113813212455051) (lf 132507057873101)) (node (node (lf 118207768879239) (lf 117659421818926) (lf 118207768879239) (lf 118207768879239)) (lf 132503030849681) (lf 132505178579089) (lf 66528305946681)) (node (lf 1286173) (lf 32439015923739) (lf 1777753) (lf 3359007)))) (node (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (lf 8117414157133615939732) (lf 68723570860085) (lf 1117012018962530504)) (node (node (lf 95118293082253) (lf 3473761) (lf 95118293082253) (lf 95118293082253)) (lf 96218610196615) (lf 118211393167559) (lf 1044962122311188646)) (node (node (lf 1543675923) (lf 128652524994576) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 14027432139) (lf 16175177937)) (node (node (lf 101715094446217) (lf 128655343566906) (lf 101715094446217) (lf 101715094446217)) (lf 133052988022930) (lf 120410819158163) (lf 16980484285))) (node (node (node (lf 13355835527) (lf 3309887) (lf 13355835527) (lf 13355835527)) (lf 87971601793174) (lf 103916399665309) (lf 120410617757850)) (node (node (lf 43433863667727) (lf 3506539) (lf 43433863667727) (lf 43433863667727)) (lf 11342766217) (lf 4899528713) (lf 132506789159081)) (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (lf 792729753094504590) (lf 12322848423588720590862) (lf 134706483716275)) (node (node (lf 32437673615379) (lf 131955220676686) (lf 32437673615379) (lf 32437673615379)) (lf 12685090997) (lf 12544308436063486623764) (lf 3219847))) (node (node (node (lf 900803498022609030) (lf 3342663) (lf 900803498022609030) (lf 900803498022609030)) (lf 2214830105) (lf 11732417495893935505438) (lf 778271)) (node (node (lf 113811198697607) (lf 3309941) (lf 113811198697607) (lf 113811198697607)) (lf 102816082665643) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 954862087519248530) (lf 117658348077086) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695639569) (lf 62127843434513) (lf 139104933028083)) (node (node (lf 102814874558603) (lf 136355146301546) (lf 102814874558603) (lf 102814874558603)) (lf 106115288703129) (lf 12617996333166656798742) (lf 3522833))) (node (node (node (lf 13624254603) (lf 3277139) (lf 13624254603) (lf 13624254603)) (lf 106113677861009) (lf 869298094524989600) (lf 133606435250403)) (node (node (lf 79724190736521) (lf 3359103) (lf 79724190736521) (lf 79724190736521)) (lf 7315234859) (lf 120410416439435) (lf 130307900154029)) (node (node (lf 963857191877664914) (lf 1523770) (lf 963857191877664914) (lf 963857191877664914)) (lf 132503030800529) (lf 1080978823360118928) (lf 1693419988130136120)) (node (lf 10478020867438799962132) (lf 11584825526706189451290) (lf 5973401625) (lf 3490079)))) (node (node (node (node (lf 1543626759) (lf 3162419) (lf 1543626759) (lf 1543626759)) (lf 1302559) (lf 68723839311925) (lf 12765570287405265141786)) (node (node (lf 918828891648401546) (lf 3162467) (lf 918828891648401546) (lf 918828891648401546)) (lf 95668787273862) (lf 118210990497927) (lf 1908841)) (node (node (lf 1812127763) (lf 85772107743256) (lf 1812127763) (lf 1812127763)) (lf 26941189349391) (lf 14832771277) (lf 132506789224625)) (node (node (lf 119309428007049) (lf 113262583201856) (lf 119309428007049) (lf 119309428007049)) (lf 3557187605) (lf 133605092909203) (lf 778303))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1318945) (lf 139100906021021) (lf 121510733389981)) (node (node (lf 113809185431691) (lf 3309933) (lf 113809185431691) (lf 113809185431691)) (lf 15637815465) (lf 7047028745) (lf 1117024664621220008)) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96218677297294) (lf 114912858267791) (lf 134156727894194)) (node (node (lf 50031738740763) (lf 128657222615126) (lf 50031738740763) (lf 50031738740763)) (lf 16443220149) (lf 14295916693) (lf 3293443))) (node (node (node (lf 1006739467) (lf 3244363) (lf 1006739467) (lf 1006739467)) (lf 2214797329) (lf 35738221944865) (lf 6376054863)) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129205167038635) (lf 50032947060747) (lf 68726792478765)) (node (node (lf 47830836387863) (lf 131951999451166) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 5436416017) (lf 139104664576181)) (node (node (lf 120407194820755) (lf 138555109113976) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184537) (lf 119311441649815) (lf 3211543))) (node (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (lf 864779649611399312) (lf 1745097) (lf 1892455)) (node (node (lf 114910844559503) (lf 3473791) (lf 114910844559503) (lf 114910844559503)) (lf 4094009357) (lf 981897982156300426) (lf 1135037413930401964)) (node (node (lf 48932092846103) (lf 1785946) (lf 48932092846103) (lf 48932092846103)) (lf 8855301943827497287824) (lf 50033618231379) (lf 16712016089)) (node (lf 103914386186389) (lf 103916399583387) (lf 66526426865689) (lf 3227941))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (lf 121508719763613) (lf 846779546229620890) (lf 136903762043093)) (node (node (lf 15944059559947) (lf 3473755) (lf 15944059559947) (lf 15944059559947)) (lf 1482925) (lf 56630151028807) (lf 1612345298024710182)) (node (node (lf 6493974569610265067656) (lf 86871082516496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611234445) (lf 5436448843) (lf 62129722499121)) (node (node (lf 84122774184073) (lf 2031736) (lf 84122774184073) (lf 84122774184073)) (lf 1378133375302656018) (lf 63228026183699) (lf 208915598835820))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (lf 86441664369572614550798350) (lf 68723570745373) (lf 121510733439131)) (node (node (lf 25840603766799) (lf 3457383) (lf 25840603766799) (lf 25840603766799)) (lf 3825606697) (lf 127008023044231) (lf 62129453998121)) (node (node (lf 5570453523) (lf 113259898847256) (lf 5570453523) (lf 5570453523)) (lf 11142112670088899674126) (lf 15906480269) (lf 64329148555315)) (node (node (lf 7969822190145161576584) (lf 131954281152576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094074901) (lf 1744981) (lf 2040049))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 22541666230281) (lf 22541666230281)) (lf 18144022437905) (lf 9298023808193998979228) (lf 995415378645057692)) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (lf 32438747504683) (lf 13490512009) (lf 1630361895557480490)) (node (node (lf 10182981059645284720658) (lf 136349911810076) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62126769446959) (lf 114363102445710) (lf 66528306159669)) (node (node (lf 85232590957988797898440714) (lf 128657491050586) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279119897) (lf 14832803989) (lf 3482023))) (node (node (node (lf 5033287691) (lf 3408207) (lf 5033287691) (lf 5033287691)) (lf 106113677910173) (lf 11806208974138999439392) (lf 193520355377184)) (node (node (lf 26939175854093) (lf 3375485) (lf 26939175854093) (lf 26939175854093)) (lf 837765199746654346) (lf 12175328519691929477130) (lf 13429788191944845393964)) (node (node (lf 118207768879251) (lf 102266258800686) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849705) (lf 132505178595529) (lf 2039929)) (node (lf 120409073868939) (lf 1116998273120665752) (lf 972895731106496662) (lf 3375389)))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 1204363) (lf 1204363)) (lf 121508719730829) (lf 35738222026797) (lf 136903762043033)) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (lf 56628003282983) (lf 56630151012359) (lf 127008828350631)) (node (node (lf 7674638256168252850312) (lf 105562780467216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 5436448781) (lf 1657386792527724592)) (node (node (lf 101715094462601) (lf 117660227125306) (lf 101715094462601) (lf 101715094462601)) (lf 133602810945683) (lf 133605092925651) (lf 16980549853))) (node (node (node (lf 13355786375) (lf 3244349) (lf 13355786375) (lf 13355786375)) (lf 88521357615247) (lf 106115557187757) (lf 990912328639266970)) (node (node (lf 43432789794827) (lf 3359083) (lf 43432789794827) (lf 43432789794827)) (lf 7046766601) (lf 1646665) (lf 132506789404841)) (node (node (lf 14161191059) (lf 128653061865496) (lf 14161191059) (lf 14161191059)) (lf 97318524510351) (lf 44535523106831) (lf 1666395641519685682)) (node (node (lf 32437673631771) (lf 119860592590926) (lf 32437673631771) (lf 32437673631771)) (lf 12685058227) (lf 7852466261) (lf 3162371))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (lf 2214846481) (lf 4228341807) (lf 778331)) (node (node (lf 113811198697611) (lf 3391859) (lf 113811198697611) (lf 113811198697611)) (lf 10994520702001000833034) (lf 15638143177) (lf 129758144512170)) (node (node (lf 99516339658901) (lf 102265185058846) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672337) (lf 5436465225) (lf 66528305913909)) (node (node (lf 120407194837147) (lf 136354877866086) (lf 120407194837147) (lf 120407194837147)) (lf 66524279021593) (lf 12617996333166656897094) (lf 3178765))) (node (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (lf 88521223381137) (lf 12953559201) (lf 63229100089443)) (node (node (lf 82209907429036952849072140) (lf 3473789) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288703019) (lf 129207314784459) (lf 132507057873069)) (node (node (lf 118208171532435) (lf 119858445107246) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766673) (lf 132505178546321) (lf 66527500640313)) (node (lf 33537319477275) (lf 11584834534455804051498) (lf 5973401685) (lf 3408159)))) (node (node (node (node (lf 1543577607) (lf 3506479) (lf 1543577607) (lf 1543577607)) (lf 8117414157133615939724) (lf 68723570860077) (lf 1117012018828214424)) (node (node (lf 112710479126669) (lf 3490145) (lf 112710479126669) (lf 112710479126669)) (lf 127005338443943) (lf 127007486189767) (lf 1044962122311188646)) (node (node (lf 1812111379) (lf 131951059927056) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 14832738507) (lf 16175177905)) (node (node (lf 119309428007061) (lf 131953878499386) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 133604958691475) (lf 16980353213))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (lf 87971601793166) (lf 139100906021045) (lf 139103053766869)) (node (node (lf 81605370723237347941498886) (lf 3539307) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15637749927) (lf 5973352521) (lf 1117024664621465800)) (node (node (lf 12013756563) (lf 86871887822876) (lf 12013756563) (lf 12013756563)) (lf 96768768688294) (lf 12322848423038629232654) (lf 134706483585203)) (node (node (lf 50029859659795) (lf 136353267253326) (lf 50029859659795) (lf 50029859659795)) (lf 12416622741) (lf 14564368595) (lf 3227907))) (node (node (node (lf 900812294115631238) (lf 3424585) (lf 900812294115631238) (lf 900812294115631238)) (lf 2214830097) (lf 1581121) (lf 6376087639)) (node (node (lf 113811198828687) (lf 3342709) (lf 113811198828687) (lf 113811198828687)) (lf 96218878664843) (lf 1663051) (lf 68727060930667)) (node (node (lf 1237015) (lf 119857371365406) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 7583965261) (lf 136905641320661)) (node (node (lf 120407060603019) (lf 138554169589866) (lf 120407060603019) (lf 120407060603019)) (lf 136902151184565) (lf 12617996332616565440534) (lf 3178773))) (node (node (node (lf 10403045515) (lf 3342675) (lf 10403045515) (lf 10403045515)) (lf 864779649745649816) (lf 696397) (lf 15705358563)) (node (node (lf 97316511015053) (lf 3383707) (lf 97316511015053) (lf 97316511015053)) (lf 4094042157) (lf 129206509461643) (lf 1135039063399416012)) (node (node (lf 963857191877664902) (lf 1572928) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607889) (lf 1080978823360086160) (lf 1693419987324829752)) (node (lf 10478020867438799962124) (lf 11584834533905444192282) (lf 66526426882073) (lf 3522847)))) (node (node (node (node (lf 2617368583) (lf 3277107) (lf 2617368583) (lf 2617368583)) (lf 18144022454295) (lf 35738221912093) (lf 1558297154224275482)) (node (node (lf 918828892453707914) (lf 3309923) (lf 918828892453707914) (lf 918828892453707914)) (lf 126455112851590) (lf 127007083520135) (lf 66528037642343)) (node (node (lf 3422740499) (lf 86871619387416) (lf 3422740499) (lf 3422740499)) (lf 26941189316623) (lf 15906513101) (lf 16174948529)) (node (node (lf 6789122479188201341064) (lf 117660629778496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7852171315) (lf 133605361344659) (lf 25636356158))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (lf 18144022470681) (lf 106115557138589) (lf 139103053766813)) (node (node (lf 87420906365063) (lf 3342701) (lf 87420906365063) (lf 87420906365063)) (lf 12416524425) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 1220629) (lf 113260167282716) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 113813078204559) (lf 134156727763122)) (node (node (lf 50031738707987) (lf 131955757547606) (lf 50031738707987) (lf 50031738707987)) (lf 9002857885867424759956) (lf 14832836821) (lf 3326211))) (node (node (node (lf 2885787659) (lf 3293515) (lf 2885787659) (lf 2885787659)) (lf 4362346521) (lf 11806208975238779568176) (lf 6376054815)) (node (node (lf 7600842271574581174410) (lf 3449251) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 102816082649227) (lf 58829979639883) (lf 68727060930637)) (node (node (lf 47830836371475) (lf 133051511095326) (lf 47830836371475) (lf 47830836371475)) (lf 97318524526737) (lf 7583965201) (lf 134706483601589)) (node (lf 102815008776331) (lf 136901614182553) (lf 118211661586583) (lf 3375385))) (node (node (node (lf 13624369291) (lf 3490135) (lf 13624369291) (lf 13624369291)) (lf 434221) (lf 1745101) (lf 57731273482279)) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (lf 7315365933) (lf 1053955576194228362) (lf 1135039063399170220)) (node (node (lf 48932092846101) (lf 1884262) (lf 48932092846101) (lf 48932092846101)) (lf 8855301943827363070096) (lf 63228026200147) (lf 16712016057)) (node (lf 121506572230805) (lf 102816351084699) (lf 8120901705) (lf 3260709))))) (node (node (node (node (node (lf 141838208024582) (lf 3162411) (lf 141838208024582) (lf 141838208024582)) (lf 103914386137229) (lf 102816283967642) (lf 119311441764505)) (node (node (lf 24740152582155) (lf 3490139) (lf 24740152582155) (lf 24740152582155)) (lf 12081004712) (lf 56629748359175) (lf 128108608643271)) (node (node (lf 7674566190327676371080) (lf 95667175669776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218155) (lf 7315497035) (lf 62129454063665)) (node (node (lf 101715094462613) (lf 2064508) (lf 101715094462613) (lf 101715094462613)) (lf 1378164161628233746) (lf 12470512451469814947858) (lf 1711436585663037500))) (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (lf 86441664369572614550765582) (lf 95507501207548606221221916) (lf 121510733373595)) (node (node (lf 43432789811215) (lf 3178857) (lf 43432789811215) (lf 43432789811215)) (lf 3288670217) (lf 963883583378350214) (lf 13282160193960348811304)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 11142112670088899641358) (lf 8707854109071898132620) (lf 64329148424243)) (node (node (lf 7969822190145161560200) (lf 136352327729216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7852236853) (lf 5973385299) (lf 2040001))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 40133852274697) (lf 40133852274697)) (lf 35736342749209) (lf 4362592315) (lf 1135028616763703452)) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (lf 58827026571307) (lf 14564335817) (lf 130307900137643)) (node (node (lf 10182981059645553156114) (lf 138548935098396) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62125695688721) (lf 113813011087502) (lf 68727329415253)) (node (node (lf 87421711769747) (lf 131956025983066) (lf 87421711769747) (lf 87421711769747)) (lf 35737953443865) (lf 1761367) (lf 3514795))) (node (node (node (lf 2885902347) (lf 3440975) (lf 2885902347) (lf 2885902347)) (lf 88521357598865) (lf 12953559225) (lf 1585318751787155488)) (node (node (lf 18143082815497) (lf 3391869) (lf 18143082815497) (lf 18143082815497)) (lf 1053937981860438154) (lf 120410416455883) (lf 13429788193594314162220)) (node (node (lf 87421443301511) (lf 105564793733166) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783057) (lf 114912858284177) (lf 66528306077785)) (node (lf 8043492070650799079562) (lf 1531963) (lf 118761685827734) (lf 3490077)))) (node (node (node (node (lf 9799024774) (lf 3359023) (lf 9799024774) (lf 9799024774)) (lf 6936696433977169445004) (lf 35738222026781) (lf 136903762026649)) (node (node (lf 9887797121271134789642) (lf 3408225) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 56628003266567) (lf 12027736546106405347334) (lf 127558852821190)) (node (node (lf 7674638256168252833928) (lf 113259361976336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 7315496973) (lf 1657386792259289136)) (node (node (lf 119309428007063) (lf 119859250413626) (lf 119309428007063) (lf 119309428007063)) (lf 133603213598867) (lf 118211795902611) (lf 16980549821))) (node (node (node (lf 10134610055) (lf 3277117) (lf 10134610055) (lf 10134610055)) (lf 720663361889681550) (lf 106115557187741) (lf 120960977617050)) (node (node (lf 25840603750407) (lf 3391851) (lf 25840603750407) (lf 25840603750407)) (lf 11879653543) (lf 5973286983) (lf 136904835915977)) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 97318524477583) (lf 12322848423588720623686) (lf 1666395090623021106)) (node (node (lf 50029859676187) (lf 126457662455886) (lf 50029859676187) (lf 50029859676187)) (lf 12148170901) (lf 5973385237) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 3342661) (lf 92919001391241) (lf 92919001391241)) (lf 4362346527) (lf 4228341791) (lf 778327)) (node (node (lf 96217938911367) (lf 3424627) (lf 96217938911367) (lf 96217938911367)) (lf 10994736874783114616842) (lf 14564270217) (lf 129758144315562)) (node (node (lf 117108525703317) (lf 105563719991326) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 7583965263) (lf 13724918087124272185396)) (node (node (lf 102814874558611) (lf 138553901154406) (lf 102814874558611) (lf 102814874558611)) (lf 11511056563710483300376) (lf 103366625961301253300994070) (lf 3211535))) (node (node (node (lf 10403029131) (lf 3260753) (lf 10403029131) (lf 10403029131)) (lf 106113677893785) (lf 12953526449) (lf 194620672491619)) (node (node (lf 82209907429036952849072136) (lf 3506557) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094009387) (lf 120410282221707) (lf 139104127639757)) (node (node (lf 118208171532423) (lf 131953073193006) (lf 118208171532423) (lf 118208171532423)) (lf 132503030833297) (lf 1080978823360118984) (lf 1693419988130267224)) (node (lf 15944730714125) (lf 11584834534455804051482) (lf 5973401673) (lf 3440927)))) (node (node (node (node (lf 2617319431) (lf 3522863) (lf 2617319431) (lf 2617319431)) (lf 8117414155484147122316) (lf 68723570860061) (lf 1794139)) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (lf 127004935774343) (lf 113812943986823) (lf 127558852591782)) (node (node (lf 3422724115) (lf 136349106503696) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 15906480331) (lf 16175145169)) (node (node (lf 119307817394313) (lf 136351925076026) (lf 119307817394313) (lf 119307817394313)) (lf 3825639475) (lf 133605361377491) (lf 139104664395965))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (lf 87971601760398) (lf 103916399599773) (lf 121510733455517)) (node (node (lf 87420906365067) (lf 3178861) (lf 87420906365067) (lf 87420906365067)) (lf 12416589993) (lf 7047094345) (lf 1080992019110232232)) (node (node (lf 14161240211) (lf 1277980) (lf 14161240211) (lf 14161240211)) (lf 96768768688270) (lf 114912858300615) (lf 133605898215603)) (node (node (lf 32437673615371) (lf 138552290541646) (lf 32437673615371) (lf 32437673615371)) (lf 16443187381) (lf 14832804051) (lf 3260675))) (node (node (node (lf 900812294652502150) (lf 3162443) (lf 900812294652502150) (lf 900812294652502150)) (lf 4362346525) (lf 35738356228145) (lf 6376087631)) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129204361732267) (lf 50033081294923) (lf 62129722712109)) (node (node (lf 17044108140563) (lf 126454441230366) (lf 17044108140563) (lf 17044108140563)) (lf 91880723694654925561987088) (lf 5436448785) (lf 136905641320629)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 119311441748167) (lf 3195157))) (node (node (node (lf 11476787339) (lf 3424597) (lf 11476787339) (lf 11476787339)) (lf 864779649745649808) (lf 178126521466952) (lf 16242229475)) (node (node (lf 97316511015049) (lf 3408255) (lf 97316511015049) (lf 97316511015049)) (lf 3288702989) (lf 129207314768011) (lf 1135039063399415980)) (node (node (lf 963857191810515078) (lf 1687630) (lf 963857191810515078) (lf 963857191810515078)) (lf 8855301943827497320616) (lf 1080978823225868432) (lf 16712114393)) (node (lf 121506840682651) (lf 103916399648939) (lf 8120901717) (lf 3178789)))) (node (node (node (node (lf 4764852231) (lf 3309875) (lf 4764852231) (lf 4764852231)) (lf 86440483642843358226989070) (lf 68723839311917) (lf 1558297154224209946)) (node (node (lf 1171471) (lf 3342691) (lf 1171471) (lf 1171471)) (lf 126455515504774) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 5570224147) (lf 1245208) (lf 5570224147) (lf 5570224147)) (lf 25841409253391) (lf 14027432077) (lf 1085497268139327664)) (node (node (lf 7969714099905612644488) (lf 119859653066816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094107701) (lf 981902380739747986) (lf 2072825))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 13745036271623) (lf 13745036271623)) (lf 18144022470673) (lf 106115557073053) (lf 139103053717661)) (node (node (lf 96216999387271) (lf 3285391) (lf 96216999387271) (lf 96216999387271)) (lf 15637881001) (lf 14027399367) (lf 1630362445917470794)) (node (node (lf 15944596496403) (lf 119857237147676) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 114363102478534) (lf 133605831098546)) (node (node (lf 50031738707979) (lf 136353804124246) (lf 50031738707979) (lf 50031738707979)) (lf 1515577) (lf 16443449557) (lf 3350935))) (node (node (node (lf 5033271307) (lf 3342667) (lf 5033271307) (lf 5033271307)) (lf 4362346513) (lf 11806208975238779568160) (lf 6375989279)) (node (node (lf 7600842271574581174406) (lf 3506553) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 129205167055019) (lf 50033081278475) (lf 68727060930605)) (node (node (lf 47830836371463) (lf 136350046027806) (lf 47830836371463) (lf 47830836371463)) (lf 132503030849709) (lf 101553901283135817486237712) (lf 1117027414004367540)) (node (lf 120407194820747) (lf 1116998273120764072) (lf 118761685926086) (lf 3522841))) (node (node (node (lf 13624500363) (lf 3539287) (lf 13624500363) (lf 13624500363)) (lf 160532187676712) (lf 14228750536) (lf 56631493189671)) (node (node (lf 114910844559501) (lf 3539327) (lf 114910844559501) (lf 114910844559501)) (lf 7315234829) (lf 1053962173263995018) (lf 1974385)) (node (node (lf 84628054144109948558278664) (lf 1917034) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1466419) (lf 63227623530515) (lf 1121530463204868280)) (node (lf 103914386186381) (lf 103366643826858) (lf 5973286937) (lf 3309861))))) (node (node (node (node (node (lf 1138823) (lf 3244331) (lf 1138823) (lf 1138823)) (lf 121506572181645) (lf 1548349) (lf 136903762043081)) (node (node (lf 42332338626571) (lf 3539291) (lf 42332338626571) (lf 42332338626571)) (lf 1368103) (lf 56630687948871) (lf 128108608643239)) (node (node (lf 7674638247921714299016) (lf 1179664) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 5167996941) (lf 1657386792527921232)) (node (node (lf 119307280507029) (lf 105565599039546) (lf 119307280507029) (lf 119307280507029)) (lf 102816485367955) (lf 12470512453668838203410) (lf 208915598835772))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (lf 86441664369572064459407374) (lf 95509714816837451367415836) (lf 120410684874907)) (node (node (lf 43433863553039) (lf 3211625) (lf 43433863553039) (lf 43433863553039)) (lf 7046832169) (lf 1035941177416278150) (lf 13282196222757367775272)) (node (node (lf 10403094675) (lf 119856968712216) (lf 10403094675) (lf 10403094675)) (lf 11142112669538808283150) (lf 1695823) (lf 1666395641519816786)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 7852171285) (lf 7852433491) (lf 1974465))) (node (node (node (lf 84122371432583) (lf 3227973) (lf 84122371432583) (lf 84122371432583)) (lf 2214846489) (lf 4362592303) (lf 1135028616763637916)) (node (node (lf 96217938911371) (lf 3506545) (lf 96217938911371) (lf 96217938911371)) (lf 58827831894059) (lf 15638077641) (lf 129207851638955)) (node (node (lf 86321931657363) (lf 95668115193886) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 1712209) (lf 68727597867093)) (node (node (lf 87421711769739) (lf 136354072559706) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023593) (lf 48934106587159) (lf 3547567))) (node (node (node (lf 5033385995) (lf 3457359) (lf 5033385995) (lf 5033385995)) (lf 106113677910169) (lf 106115557105825) (lf 193519952724000)) (node (node (lf 26939175837705) (lf 3416479) (lf 26939175837705) (lf 26939175837705)) (lf 1053944578930204810) (lf 129206509478091) (lf 139104396091627)) (node (node (lf 118208171548823) (lf 113261375242286) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607919) (lf 132505178595473) (lf 66528306077753)) (node (lf 8043618171440365453450) (lf 33539064422427) (lf 118211594469526) (lf 3522845)))) (node (node (node (node (lf 1105927) (lf 3408175) (lf 1105927) (lf 1105927)) (lf 8117288054694580748428) (lf 68723839311931) (lf 136903761928345)) (node (node (lf 86321394720907) (lf 3440993) (lf 86321394720907) (lf 86321394720907)) (lf 1324114368224616454) (lf 12027736550504451858438) (lf 127558852821158)) (node (node (lf 1204243) (lf 119856431841296) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 12249124497688531386380) (lf 16175177961)) (node (node (lf 119307817394325) (lf 126456320278586) (lf 119307817394325) (lf 119307817394325)) (lf 102266662445202) (lf 133605361361107) (lf 16980484317))) (node (node (node (lf 11208351879) (lf 3211583) (lf 11208351879) (lf 11208351879)) (lf 720663361889681550) (lf 139101174472891) (lf 120960977551514)) (node (node (lf 43432789794823) (lf 3457387) (lf 43432789794823) (lf 43432789794823)) (lf 12416524455) (lf 7047028807) (lf 136904835915945)) (node (node (lf 12013723795) (lf 136349643374616) (lf 12013723795) (lf 12013723795)) (lf 96218744414351) (lf 12322848423588720623630) (lf 134706483716307)) (node (node (lf 50031738724379) (lf 128656685744206) (lf 50031738724379) (lf 50031738724379)) (lf 16443154611) (lf 7852433429) (lf 3195139))) (node (node (node (lf 110511187435657) (lf 3162439) (lf 110511187435657) (lf 110511187435657)) (lf 35736342732825) (lf 4228243487) (lf 778319)) (node (node (lf 113810124955783) (lf 3539315) (lf 113810124955783) (lf 113810124955783)) (lf 10994736881380184383498) (lf 15638012041) (lf 129207784521898)) (node (node (lf 954862087250813074) (lf 113260301500446) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446953) (lf 5436465169) (lf 13724936103172250435636)) (node (node (lf 120407060603027) (lf 131957099724906) (lf 120407060603027) (lf 120407060603027)) (lf 11511308765289616048152) (lf 12617996333166656897046) (lf 3244303))) (node (node (node (lf 11476770955) (lf 3162451) (lf 11476770955) (lf 11476770955)) (lf 106113677893777) (lf 12953460897) (lf 194621209362531)) (node (node (lf 82209907429036952849055752) (lf 3539325) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3020251149) (lf 129207314800843) (lf 139104127639725)) (node (node (lf 711652314142883974) (lf 138550143057966) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751733905) (lf 941365585509941392) (lf 1693419988130267192)) (node (lf 33537050976269) (lf 11584834534455803985946) (lf 8120901719) (lf 3473695)))) (node (node (node (node (lf 4764803079) (lf 3211569) (lf 4764803079) (lf 4764803079)) (lf 8117414157133615890572) (lf 35738221977629) (lf 1558297154224275530)) (node (node (lf 774704907479523466) (lf 3539297) (lf 774704907479523466) (lf 774704907479523466)) (lf 127005338427527) (lf 127008023060679) (lf 127008761233574)) (node (node (lf 5570207763) (lf 138548129792016) (lf 5570207763) (lf 5570207763)) (lf 26941189349415) (lf 13758980237) (lf 16175145137)) (node (node (lf 119309428072601) (lf 138550948364346) (lf 119309428072601) (lf 119309428072601)) (lf 4094074931) (lf 120410953375891) (lf 1139544861982818492))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (lf 87421510402190) (lf 139100906021037) (lf 139103053766861)) (node (node (lf 96216999387275) (lf 3244397) (lf 96216999387275) (lf 96216999387275)) (lf 11879653513) (lf 7047159881) (lf 1117020816129196200)) (node (node (lf 14161436819) (lf 102265050841116) (lf 14161436819) (lf 14161436819)) (lf 96768768655502) (lf 114912858300559) (lf 134156727894226)) (node (node (lf 50029859659787) (lf 119861129461846) (lf 50029859659787) (lf 50029859659787)) (lf 12685058197) (lf 16443416787) (lf 3285391))) (node (node (node (lf 1138699) (lf 3195211) (lf 1138699) (lf 1138699)) (lf 35736342700049) (lf 35738222010417) (lf 6376087583)) (node (node (lf 7600770206283894702214) (lf 3375481) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 102815948431499) (lf 58829174317131) (lf 68726792478797)) (node (node (lf 17044108140551) (lf 128653464518686) (lf 17044108140551) (lf 17044108140551)) (lf 91882494582086001678942224) (lf 7583965257) (lf 139104664576213)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 106115288604825) (lf 119311441748119) (lf 3277077))) (node (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (lf 864779649745617040) (lf 1679561) (lf 16242262243)) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (lf 7315267629) (lf 1053962173398221003) (lf 1080994218401956012)) (node (node (lf 1253401) (lf 1753174) (lf 1253401) (lf 1253401)) (lf 8855301943827497320592) (lf 1728595) (lf 16712114361)) (node (lf 86322065875085) (lf 103916399648923) (lf 5973385241) (lf 3195173)))) (node (node (node (node (lf 2617434119) (lf 3326259) (lf 2617434119) (lf 2617434119)) (lf 86441664234464075638292494) (lf 68723839311901) (lf 12765570287405265141786)) (node (node (lf 43431850270731) (lf 3359079) (lf 43431850270731) (lf 43431850270731)) (lf 1384489) (lf 118211393151111) (lf 66528037642313)) (node (node (lf 3422773267) (lf 102264782405656) (lf 3422773267) (lf 3422773267)) (lf 11142112670088899674150) (lf 15906611405) (lf 1990771)) (node (node (lf 7969822190145161576596) (lf 126456722931776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639445) (lf 1089988771796639890) (lf 2072817))) (node (node (node (lf 22541129293831) (lf 3522881) (lf 22541129293831) (lf 22541129293831)) (lf 35736342749213) (lf 139101174472861) (lf 139103053652125)) (node (node (lf 113809185431687) (lf 3375473) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034123400) (lf 14564270279) (lf 1630362445917470762)) (node (node (lf 10182836931263069331474) (lf 126454307012636) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416622121) (lf 936862535504150670) (lf 2007157)) (node (node (lf 85231410240267290920763402) (lf 138552827412566) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 35737953542169) (lf 14564368533) (lf 3416479))) (node (node (node (lf 1812062219) (lf 3391821) (lf 1812062219) (lf 1812062219)) (lf 88521357631641) (lf 11806208975238779502624) (lf 193520355442768)) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 129204361715851) (lf 12175256455500821782538) (lf 68726792233005)) (node (node (lf 10256777027746147745798) (lf 138549069316126) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 106114751783081) (lf 132505178595533) (lf 1135041812513849524)) (node (lf 120409073901723) (lf 1116998273120764056) (lf 972895731106496662) (lf 3162395))) (node (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417385) (lf 1630279) (lf 1612345848116297798)) (node (node (lf 114910844559497) (lf 83572547584016) (lf 114910844559497) (lf 114910844559497)) (lf 11879686315) (lf 1053962173398212746) (lf 62129722695761)) (node (node (lf 84628054252200188107210772) (lf 1966192) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 63225475784723) (lf 63228026216531) (lf 2072701)) (node (lf 121506572230797) (lf 103366643826842) (lf 8120901657) (lf 3326245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276e1a2835312c9 0x276c48283431215 0x276e327852c920b 0x1e7c4bf49dd8a9a) (w 0x2786262847c93bf 0x15024f1c5470a81 0x324f2c545097a 0x241438649e782d2)) (q (w 0x27ae051832293d3 0x1fa244fc8f3113d 0x27be41a89ed91e6 0x20d2494c5ff1251) (w 0x17fc49649f191e6 0x1d406a49f393aa 0x27de2b0854093eb 0x11844fcc7c7107d))) (q (q (w 0x260c2ff891c93f7 0x24a649489ca93fb 0x20e44ffc8db11b1 0x28061a984609073) (w 0x32501c6710d19 0x182423e4a058b32 0x2826479880c940f 0x223a505c44712c1)) (q (w 0x1994506c8d911b6 0x284634d876c941f 0x222a509c02d0019 0x23c43cd4a1593da) (w 0x23643b84a178f92 0x23cc4454a198f82 0x287647988f09437 0x28863cd8a1f9116)))) (q (q (q (w 0x23cc4114a238cca 0x240a513c88b144b 0x228a514c9590ab6 0x28ae34188a38f86) (w 0x235a516c02f0531 0x28443cd8a1d943a 0x28c64f8880c945f 0x18a2509c0751425)) (q (w 0xacc35c4a3389de 0x28de0168542946b 0x150c51cc51113c1 0x28f647988be9477) (w 0x159423e4a3f91e2 0x149423e4a418ac2 0x2916274847c9487 0x2372523ca0d0ee1))) (q (q (w 0x279425448dd8f8a 0x1f1c3f94a498a8a 0x29363ce89829497 0x1fe4527c8d5116d) (w 0x211a528c27d0dc6 0x1b8e23a86e3149e 0x1182527c2dd0671 0x23ec3cd4a538686)) (q (w 0x1e6c3e388fc91f7 0x23143f747f38fe6 0x11fc2a14a559022 0x8d4096823294af) (w 0xe340eb83fe94b3 0x251c16e894a94b7 0x296e52d897094bb 0x199252fc1650469))))) (q (q (q (q (w 0x2592530c55b04b2 0x5a42f24a638896 0x299e222897094cb 0x26de325864d136d) (w 0x934534c1b90445 0x28ee51d854494d7 0x258a4f4c69b13d1 0x1c324b1c447088a)) (q (w 0x1184332876b8ed6 0x29b641a888b117e 0x32537c2970d29 0x237c40c4a71871a) (w 0x9f41c287f51033 0x29d6207845a94e7 0x15253bc3b50ec1 0x13142f240558052))) (q (q (w 0x1dc3664a79897a 0x29541114a7b866a 0x29f61d4838e94ab 0x1fee3db87fb04f9) (w 0xc09f8a7f8fae 0x1f0c40883249503 0x2a1611287ef1507 0x1f4c04684730281)) (q (w 0x23600180010f96 0x2a02239c5b31471 0x1e0c3c483a505f2 0xe8c1d387868f97) (w 0x1f2e3e582fd1502 0xbe617c83a31501 0x112422f89ef0449 0x23413d813e93df)))) (q (q (q (w 0x11d2046c0030fa6 0x1f5c13dc7b71092 0x3a433141418282 0x8943f487c91116) (w 0x39400880130ca2 0x400181c3089a 0x7b404687ad0fbe 0x10b44cb41c3807a)) (q (w 0xf4414247b7934e 0x1f5c45e88488fd3 0x10fc21c89869093 0xb6c00647b78f6e) (w 0x25cc136891c950f 0x2232544c7b7041a 0x198c545c8e511ce 0x24d2547c7cb151b))) (q (q (w 0x4c4f78a8f1512 0x39407380810022 0xbe40d3813b01d2 0x195c01e803f03da) (w 0xffa0e1c1c30372 0x59c1184a898872 0x2a4e21f820c9523 0x34c54ac1670469)) (q (w 0x25944cc894d1336 0x8c40b38976952f 0x59c06989a89533 0x70254dc2310466) (w 0x2343d687df0c96 0x7b40008003007a 0x31c00641c18386 0x2a7e0b3819c953b)))))) (q (q (q (q (q (w 0x2a864b080d312e9 0x25ba551ca9d12c1 0x18240ce4a9d953a 0x111422f4aa582ce) (w 0x25cc21f8984954f 0x224c3e2883d154e 0x224a554c20d0cc6 0x2ab641e8aab912a)) (q (w 0x25345538aaf8cc6 0x4ec554825f04da 0x24841318a929563 0x224c3e2883d154e) (w 0x2ac448d89310cc6 0x3940738081151e 0xbe40d3813b01d2 0x1eb43ef81bf007e))) (q (q (w 0x4001803d011a 0x60e081c303da 0x24d2046c8c510cd 0x21a2000c1ed0002) (w 0x70e40981c1912a 0x20fc3e587c711dd 0x198a0f6c2f9154e 0x194410f87df942a)) (q (w 0x20da41fc949043f 0x117c433c8e511ce 0x21a617c87990f96 0xbbc5404a93951e) (w 0xbbe1f683ef0732 0x2a9c41a87c91046 0x20fa540c2f9088a 0x3a407280110026)))) (q (q (q (w 0x74c0064ab38002 0x16a40a04ab5839e 0xc30e861b0a0e 0x7340e8800c8283) (w 0x2ae6479887e956f 0xbe41774abb9116 0x1fac3df882505df 0x44009844d043a)) (q (w 0x4072803f007a 0x1f14413421d83d2 0x2afe4738824957b 0x26da55ecabd1109) (w 0xc9454e4ac19522 0x1efc471880f0f96 0xbbc41188250f92 0x54008800f0f32))) (q (q (w 0xf401f800101ce 0x2b0e4468662904b 0x209454687cb1551 0x39c119823102c2) (w 0xfc17c80e901ca 0x83421f803d03d2 0x204559825f0276 0x2a3655c88e2904b)) (q (w 0x3a43258a8f1561 0x204559821905f2 0xf401f80e503d2 0x19345614a8f81ce) (w 0x2a94472899b0f7e 0x18d44d3847d0f96 0x2a3c4ce863b0c72 0x394073803b1502))))) (q (q (q (q (w 0x7a401f800101d2 0x2acc12f820f007a 0x2096412813b0102 0x1efc2f4888d0ccd) (w 0x1f2c1eb88e5034a 0x10ec21e87b7050a 0x2a3e0f4813b08a6 0x198a554c6151581)) (q (w 0x21fc3e48ab19116 0x2aa40a0c1411583 0x2a5a554c25f03d2 0x1934327880d064a) (w 0x1f2c43488e30f92 0x39407380150022 0x21a63cc803d007e 0x2a5e21c863b1319))) (q (q (w 0x21a43268a91137d 0x2a3c5548a970432 0x3a4000803b03d2 0xf4020803f01ca) (w 0x4ec106820f104a 0x21a60408ab304be 0x20f454e844708bd 0x8cc11887c502c2)) (q (w 0x1f2c3db86631126 0x21a456187bf11ca 0x39c0078aa9152e 0xbe400080e901ca) (w 0xf402081e9007e 0x2acc12f820f041a 0x1ede412813b0102 0x32412caaf08bd)))) (q (q (q (w 0x2a3e0e28869838e 0x1ede559800f0f6e 0xbbc548c7990cc5 0x1f243df8823111a) (w 0x24c43e588e311ca 0x2484131820d087e 0x7a409d80811502 0x3c10e891b151e)) (q (w 0x3a4072803f01ce 0x87601e87b70002 0x10e44908a931261 0x502177c1e9085a) (w 0x24c431d89270c96 0x85413189211526 0x87c48d82ef041a 0x3c10e891f156e))) (q (q (w 0x39c04080110026 0x409d80e901ca 0x1edc02081e9007e 0x29fc0a14141807a) (w 0x11d44248142842b 0x87600185af074e 0x1ffc23a87bd1099 0xbbe24e853c843f)) (q (w 0x1e6a21fc5970019 0xf5c3f447b791ee 0x18dc272862e8fd3 0x23de3028a069093) (w 0x26aa503c5950bb9 0x1e1a4b5c96b01a6 0x22c3df821d11ca 0x7b655381ed106e))))))) (q (q (q (q (q (q (w 0x20ea408c7c31021 0xbe24b7c96f1506 0x32400641ef83de 0x193c32689a905f3) (w 0x8cc118816102ce 0x7b44df4a7f84ce 0x238a541c1ef1336 0x25943c383251412)) (q (w 0x266404580d3043a 0x5400881ed1272 0x1040a080e501ce 0x1e6401e803f03de) (w 0x2a9c069896e83db 0x440f689a7136a 0x7bc07280e7002a 0x8dc3cc803d007e))) (q (q (w 0x193454181670c9e 0x29fc072804101ce 0x3c559803d007e 0x18c429d85de83db) (w 0x34424859711ee 0x266432580c9133a 0x8522efc16714fe 0xfb41cc86670b5a)) (q (w 0x1f243e288231126 0x25be41a883d0112 0xc2ef8aa71502 0x3a407280e7001e) (w 0xfc0f787990002 0x193c55981ed007a 0x177e553897283db 0x2acc0b381ed046d)))) (q (q (q (w 0x266e326899a83db 0x19344d480d312d1 0x34278807e81a7 0x8dc0b0864d1352) (w 0x193c4d4c9b701a6 0x208c19283ef0582 0x2a9c41a87c9101a 0x2acc53f81ed1336)) (q (w 0x20400a8011001e 0x7bc00080e501ce 0x7b63cc803d007e 0x208e0ec81dd0019) (w 0x271a46ec8dd0ee1 0x8743258667148e 0x182c1de88f70a02 0x59c0ce819b0bd2))) (q (q (w 0x99c09d803b136e 0x1dc2540c00f1046 0x25bc55348399072 0xc325899d127a) (w 0xfb24b7c79903de 0x44b74a8386fa 0xfc0f68ab31502 0x10407280e90282)) (q (w 0x2acc41180e7007a 0x5d20f6c00f03da 0x22c10e4823825a 0x21e646d887892df) (w 0x21da549c5d10fda 0x2a5e46b887791e6 0x1fdc09f808904f9 0xf3441087b10faa))))) (q (q (q (q (w 0x25d2001c003073e 0x1f1c40a413f8a8a 0x87446e887a8f63 0x25dc4c1808b0ba2) (w 0xf400b8013126a 0x1dc23eac1410082 0x11f240ac08b043a 0x99c54f48dd8c6e)) (q (w 0x4c01d883f153b 0x4ec07480e50022 0x17bc4c14a9f8002 0x1f54561c9771553) (w 0x6941de83d90fab 0xec54f8ab304ce 0x286254fc1ed0276 0x198c045888f043a))) (q (q (w 0xef410ec9351306 0x2acc13381670336 0x3a4072803b0c16 0xf402081410276) (w 0x286654f85e903da 0x1744562c8771115 0x25dc564c663158f 0x2b3647388e49597)) (q (w 0x2a7c2f48a191595 0x3a407280170026 0x1f143f84a1983da 0x2a7e15982848fe3) (w 0x205649c88151349 0x224c3e2883d0bbd 0x7bc0f68a190cc6 0x394074803d007e)))) (q (q (q (w 0x23843fb41ed81ce 0x198a2efc27d1042 0x1e1a50cc7c51126 0xd64142496f92de) (w 0x7bc4b787ca959f 0x25be0f689708f97 0x1ffa568c84308e9 0x21343dec27d0f7a)) (q (w 0x8ca3ffc475073e 0x5841184ad3818e 0x3456bc1d715ab 0x2b3e1af8ace95b3) (w 0x15123fbc7f704f9 0xff256dc6310bb6 0x29fa56ec3ff00f2 0x2b2c53fc00f1502))) (q (q (w 0x6940cd85e902ce 0x39400b80130076 0xf4020813b01d2 0x32540cab304ce) (w 0x87256fc1db03ae 0x4ec01d8a9d0bd2 0x3a40a08ab314fe 0xef401e804101ca)) (q (w 0x29fc3ea8a8107b2 0x10407280e91566 0x2a041ec83bd007a 0x1f56504888a843b) (w 0x117a53fcad912e1 0x2ab43334a81955a 0x212254ec98708be 0x26744cc88f703be)))))) (q (q (q (q (q (w 0x20f43e5845f134e 0x224c3df87c511ca 0x192c3278667111a 0x59c0d085e9153a) (w 0x7bc10e883f03da 0x401e8041007e 0x39c07280e90276 0x1e6401d80130022)) (q (w 0x2a740ef82368f7f 0x1f2e3cc81a10bd2 0x25a24c5c64d1315 0x77c4d4864d150e) (w 0x34c3e581611316 0x20d43e4880d064a 0x266c4db864f08be 0x7b4040800f0f7e))) (q (q (w 0xfc0f7821d107e 0x3a409d8001007a 0x4400a80e701ca 0x2063cc803b0026) (w 0x236441e845f1029 0x223c44987c10f8a 0x165c17c47bf8cce 0x259a3e5c99d1332)) (q (w 0x25ac21f80c9018e 0x20d43e4880d064a 0x17843cc87cb08be 0x8c40cb8adf046e) (w 0x25bc325864f15be 0x87441f800f02ce 0x401e803f03de 0x5407380e501d2)))) (q (q (q (w 0x10fe04080130022 0x34c11b81890465 0x20d43e4880d064a 0x193c4c5845f03be) (w 0x20421f899b136e 0x87441f81ed0f32 0x401e803f03de 0x5407380e501d2)) (q (w 0x2a72040c0130022 0x17a40f6898714ce 0x87441f81670342 0x401e803f03de) (w 0x4407380e501d2 0x34e01d813b0026 0x182c22f80030f7d 0x199c44987c5107a))) (q (q (w 0x20fc0b381a10bd2 0x10401f81ef043a 0x3a40008141007a 0x4c00880e701ca) (w 0x2a82001c03b0276 0x8da020c973088e 0xc298804115be 0x199c44587c910c2)) (q (w 0x3c0d085e901a6 0x87441f81670102 0x394074813b0002 0xec0098011002e) (w 0xe16e86cc8003 0x1f1441e846312e5 0x41de86631126 0xf401f81ef043a))))) (q (q (q (q (w 0x20407380e501d2 0x2242ef83ce8003 0x2b2c49a89770bde 0x20f44b98463073e) (w 0x4c33188930f8a 0x3a407280e7002e 0xf401f81ef0282 0x24740008081043a)) (q (w 0x1e40064001807a 0xee33886ca8027 0x218201ec64d0cc5 0x206445803f91e6) (w 0x39633180d38a62 0x150a073c8e71101 0x2343f740e98922 0xa4c35586948277))) (q (q (w 0x170c10481508283 0x1dc06a41ed876e 0x5420f7c5430a7a 0x13c4314421d83f2) (w 0x103c2068944879f 0x117c4f888f0887f 0x111c4a345df8f36 0x113c4b247bf929a)) (q (w 0x255a3dfc7bf0892 0x5423e2c95b0cd6 0xb6c19a47cb875a 0x2a1240ac0cb101b) (w 0x16342f0483f889e 0x1fcc11248618c0a 0x251e3e188c28fe7 0x1aa426849658e1a)))) (q (q (q (w 0xc0418786cc89a3 0x25ae28d86fa92d3 0x25be23c847b0ae9 0x150a4c5c8f31155) (w 0xb1c1f7499b8942 0xa041ef49a9882a 0xa0c1f043df87c6 0x4cc1c843e384fe)) (q (w 0x23324f8c3fd0802 0x144427e48cd91b6 0x1c2451e88aa950b 0x23cc4644a3d8d7e) (w 0x59c12f82309193 0x9fc14183dc91e7 0x18c428984fa953b 0x219c22e4ab38c5a))) (q (q (w 0x2b664c588e29597 0xbe2570c6511291 0x71411842f9819e 0x2b9646b877295c7) (w 0x23643c387c111d1 0x236632789748f83 0xffa573c16b0019 0xa12574c3a90762)) (q (w 0xc041724aeb85fe 0x1eaa576c3ff080a 0x143fa8aef91be 0xb141648af184fa) (w 0x2bd63a0895c95e7 0xc9a465c8e71195 0x16fc0a84af7858e 0x2bee266805295f3)))))))) (q (q (q (q (q (q (q (w 0x117a57acaf512bd 0x12518c3231462 0x1afa3d5c7ad0f56 0x23023d6c7c91156) (w 0xd42a148ab959a 0xcdc17f82e69183 0x16d432442e78672 0x2bfe0ef862c95fb)) (q (w 0x32580c56308f9 0x1f1c4144b03825a 0x20a636887888f8f 0x238a582c40f1331) (w 0x1ec3674b07944a 0x13bc2a24b0980f2 0x1d403b86ce9617 0x2c3e34d8772961b))) (q (q (w 0x20ea373c6e70d95 0xb7419a47c38f86 0x1f0e3e188c29623 0x1c32461c4ef12f1) (w 0x3340064b138ab6 0x1e403a8232962b 0x237631988dc962f 0x165c3184b198c52)) (q (w 0x7843164b1b83c2 0x2c7e46288ae963b 0x2c8618083070669 0x22b2591c2ad0669) (w 0xeac1c748ad91ce 0x2c9e2db859e964b 0x32594c5630a85 0x2cb60b28b2b82c2)))) (q (q (q (w 0x2362597c3bb0509 0x237c43742f985f2 0x2152598c84310df 0xd04489485591be) (w 0x25b618a834312da 0x32599c6d30f11 0x16543184b35826a 0x2ce6369870a966f)) (q (w 0x1512450c8db1141 0x124423e4b3b893a 0x2cfe20a8938967b 0x2d0601980370bcd) (w 0x14f25a1c5bb08f9 0xa0c1bd4b458922 0x2d2624f85e6968f 0x101420083ab0721))) (q (q (w 0x2d362da847c9697 0xdde1bc827f06ed 0x1f241bcc8e30f11 0x1457788428f93) (w 0xee43b0484388ea 0x8ca5a7c79515df 0x87c13e4b51816a 0x2d4e5408660843f)) (q (w 0x1916322847b0c8d 0x1512323c55b0cc9 0x22544634b5580f6 0x2d662ca85e096af) (w 0x1cda532c8f714c9 0x163c3168b5b8b82 0x2d7e017800c96bb 0x13bc29e4b6180e6))))) (q (q (q (q (w 0x179c25f85e096c7 0x2d9e051890696cb 0x14840834b6992c2 0xd9419a4b6b8a32) (w 0x2dbe2de876096db 0x16bc28682fd043d 0x1e1c3c483c1078e 0x238c22e81f103e6)) (q (w 0x18b25b8c8350fc6 0x8825b9c6310a26 0x19d232dc65b02b2 0x239c3f54b758d16) (w 0x1e6c50e877096ef 0x19825bcc741143b 0x39c47a4b7b9442 0x2dfe3cd861716fb))) (q (q (w 0xf2c0c04b818c96 0x137442140438086 0x6b45b84b8389aa 0x1a525c2c23f083e) (w 0x13ea5c3c4c7097a 0x2e26316862900f6 0x1d725c5c41f08b9 0x11723aec3af0e66)) (q (w 0x147c37c48399072 0x1b0c1f4872c971b 0x185c3e4887e971f 0x21fe2bf89768f93) (w 0x77c31886c70809 0x2e4e36986bc9723 0x2e560dc844d0441 0x25cc5cbc40f1309)))) (q (q (q (w 0x22025ccc7a50f3a 0x15e4421488196ee 0x6b430e4b778b02 0x23144414b9b89b6) (w 0x136c3618617115e 0x341698284915f 0xff2462c2970526 0x19925cec3af0772)) (q (w 0x153c1118b9f942a 0x6ac1104ba1814a 0x283c3b94ba3889a 0x2962507c69b0bfe) (w 0x12742f34ba584c2 0x2c8e5918338974f 0x2ea603d80730a81 0x2eae30d8abb0cc1))) (q (q (w 0x13843dd883310b9 0x1bb43644bad800a 0x99411a4baf89ce 0x2d5c4494bb18186) (w 0x2d5e0e582329127 0x1a3434b82b30531 0x2d4132822c9767 0x1994040852c976b)) (q (w 0x2e7e5cf8220976f 0x8825dcc54d0e0d 0x152c3324a939526 0x2ef62ff86609777) (w 0x1e6a5dfc88d0cc1 0xc141714bc191ea 0x239447388f49787 0x1e0c47ac79b11cb)))))) (q (q (q (q (q (w 0x21364268474978b 0x197a5e3c8e30f09 0x21ea478c8f11436 0x23943c4487b912a) (w 0x1f1c47e48e58f36 0x2f263cd83f31437 0x2e2a5e5c4f30019 0x17825e6c89713f2)) (q (w 0x2dea5e7c5dd006a 0xc429e4bd184b6 0xb42a24bd38a82 0x2f5e5a4849f17ab) (w 0x2f665e784a70bb9 0x2f6e29e8bd30951 0x1e6a5eec54d0e15 0x1a6c33f4a3f947e))) (q (q (w 0x211e423847497bf 0x12925f0c8ab0f05 0x1a5a5f1c68f006e 0x28d434b4be58942) (w 0x6e41f94a358d1a 0x178e23f85e287e7 0x197a5f3c1b90c39 0x11d25f4c5d1158a)) (q (w 0x13ac314484b9096 0x2fb632b879a97d7 0x1cdc39e83af0ec1 0x1b8e17b86e297df) (w 0x1e6a5f8c8d10e99 0x20433148f191e2 0x2fd60528bf38a5e 0x2212598cb3108e9)))) (q (q (q (w 0x78c3184885912a 0x286e50d879a97ef 0x13e25e6cbcd0cc1 0x2fe636586c900fa) (w 0xa1250dca1b07d9 0x198a1b6c37106da 0x186a1b8cbed143e 0xffa50fc79b16fa)) (q (w 0x2fb60e48b7d885a 0x325fdc4870a59 0x12742ee4bfd825e 0x2c1e583878697ff) (w 0x14c2600c0a50445 0xac402a4c0388fe 0x1f2e09487ca80ab 0x21825a7c5c1169d))) (q (q (w 0xbe4570486182c6 0x2e5632b8b9485f3 0x29d2602c64b0c39 0x19445354a75888a) (w 0x2b263268ac894d7 0x2e825dbc64f176d 0x192c5bd4ba18cba 0x2fa63268be8980f)) (q (w 0x2eaa5cfc651173d 0x19441b84bab8c96 0x2e162248b8486e3 0x123dcc7b90009) (w 0x1ebc00247bb8f76 0x1ece3d980048f5f 0x9f2002c7b50009 0x1fe413e47b58fea))))) (q (q (q (q (w 0x9f63fe827c8feb 0x11423fcc82f08a1 0x211423a44519062 0x12ee42984ba88eb) (w 0x16c2287c85f0a1d 0x23f43cd45b190ea 0x1e6e47c879a8ffb 0x12ea287c8e70a1d)) (q (w 0x236c2d844bb91b6 0x1f9644a87e48b63 0x1f723e8c8410fa1 0x21043f347dd9082) (w 0x20be46f88988fcf 0x2002418c8df109d 0x237c402480191be 0x21064708856900b))) (q (q (w 0x1fda3d7c8e10f5d 0x238423a47f791c2 0x1ece46a87b288eb 0x211a3fac8d50fe9) (w 0x22f4436484591aa 0x1645e8004908f 0x1ee2427c88910b5 0x222442547b99112)) (q (w 0x202e419880a9097 0x1eea40fc833103d 0x16dc3ae47bb9066 0x20ce2268a6a8ebb) (w 0x2e82429c44b1351 0x136c5fd48578496 0x217e073886290b7 0x117a436ca171069)))) (q (q (q (w 0x28fc385487593f2 0x22561f386c09113 0x2f6a44cc7c30e15 0x16d45ad48bd89ca) (w 0x1ce42db873c91ab 0x237e09d822291b7 0x1dc27e48e18a66 0x23e62a1853d11cf)) (q (w 0x23f60ae815b0f75 0x1c2a4d4c41d0f79 0x2942974a6b928e 0x2e86098859c96b7) (w 0xb925edc1370b39 0x226422f4bfb80ea 0x302e2bb873a9813 0x2942a888df0a5d))) (q (q (w 0x2226369888891bf 0x303647d87f10441 0x1e1a607c9f908b9 0x136c3e44c1191c6) (w 0x21b422e47c98da6 0x305639287869827 0x1b3c60bc3050df5 0x54c2f24c198d92)) (q (w 0x307605a800c9837 0x1f043b84c1f8176 0x30863a0841f0f83 0x22e2611c4811705) (w 0xbec612c6e11096 0x1fdc45386a4984f 0x30ae05d82349853 0xa12616c40d1825))))))) (q (q (q (q (q (q (w 0xdbc1838c2f8876 0x1b7436d821e9863 0x30d636987069867 0x12363dd88510919) (w 0x1782428c4ef1831 0x4b40b74c378aee 0x30ee0d6861a9873 0x2d4a61ec0310bcd)) (q (w 0xc1c1424c3f84aa 0x2cc659885849883 0x2dfa621c54b0a92 0x2aac32f4b7f89b6) (w 0x311e2a688f0988b 0x1782624c2a90d49 0x18fc23e4c4b82ce 0x15dc30b4c4d8c7a))) (q (q (w 0x31461e0827c989f 0x117245dc7bd1175 0x2b343c14c5384b6 0x1c34151876e98ab) (w 0x1b4c3c14c578d42 0x316e0e2800c98b3 0x185c23f85770bb9 0x4c42d04c5d93ba)) (q (w 0x1b8262fc5e50bba 0x2bc3dd4c61916e 0x31960b385e498c7 0x1b22633c67117dd) (w 0x162c39b4c698ce2 0x1d6439c4c6b8eae 0x18c00c87ba98db 0x21cc637c5310a5a)))) (q (q (q (w 0x172c2e8811d0b0e 0x31c628a84fa90e7 0x1dc2639c2ad0509 0x32624c76d1892) (w 0x13ac3644c758262 0x1ef44544c778dd2 0x31ee24b85dc98f3 0x1e1c63eca8b0cc1)) (q (w 0x3206556866098ff 0xab414c4c8388ba 0x31663a08c58990b 0xafa643c1d3166d) (w 0xebc1c74c89809a 0x1a5c260868e9917 0x323e2178400991b 0x21cc2e585a71421))) (q (q (w 0x223c01f887713fe 0x121c2a6865f1116 0x32460ea83fe90e7 0x2fe261fc40d187d) (w 0x2fe63388c690a26 0x882649c4a30bc9 0x20d42304c958fbe 0x32660e88400992f)) (q (w 0x58c0064c9b85c2 0x4d42cf4c9d82d2 0x69c5414c9f8c5e 0x29d2650c62d0e76) (w 0x2a9a651c34f078e 0x329e2078ca590da 0x1e1a654c0370531 0x101c3c34cab8ed2))))) (q (q (q (q (w 0x32be36d8706995b 0x32c623c849718bd 0x30da659c4990019 0x13ec3174cb582a6) (w 0x694092815089f7 0x10dc14241258346 0x32e60b6800c996f 0x234a65bc433196d)) (q (w 0xb463a4cbb8f7a 0x18e431a847c997b 0x2cae05a8b2a997f 0x1b24367851f182d) (w 0x1fd440382cc982f 0x33060b68c92900f 0x1e2250cca1911f5 0x10543318cc39516))) (q (q (w 0x1a3c654868c998b 0x331e09b83909953 0x33262f2809d1805 0x1ba43644ccb846e) (w 0x181c301847c999b 0x1ab6356868c8c07 0x333e307860d08f9 0x27862dd851913c1)) (q (w 0x117264fcc9f0c51 0x103c5534cd1881e 0x3356381878899a7 0x335e3db88cd0e4d) (w 0x312a66cc6990d19 0xee43af4cdb8aee 0x33762078b528ebf 0x1cf2565cacb0f0d)))) (q (q (q (w 0x96c66e4cdf8b36 0xfc55c8c5c99c3 0x147c28a862898bb 0x33960a985e699c7) (w 0x22c221ec43d185d 0x146423e4c2f9556 0x30d62a68c3499cf 0x33a63aa83890e75)) (q (w 0x1ce2675c0910205 0x327a5edc73717b6 0x33b64288c1708f6 0x28ca677c49d0d19) (w 0x139464f4cf18b66 0x33ce273847c993f 0xd5c67ac7f7102d 0x127c51b85e499ef))) (q (q (w 0x33e605c8544946f 0x33ee05f80b90019 0x2156568885509c1 0x16de2e085b71465) (w 0x8ca519c47b193d 0x32434cba510d2 0x13bc6764ba582ca 0xd401581a0993f)) (q (w 0x224c3854ced8952 0x18ba67fc66319fb 0x1d42a04d01997e 0x33c62dd8cf09a07) (w 0x3332682c75d0f2d 0x1d043c34ccd89ce 0x283650686609a0f 0x1ef2684c4790c85)))))) (q (q (q (q (q (w 0x29ca1a7c349069e 0x212c5f84d0b872a 0x34362898b4297e3 0x2fc265dccbb0e99) (w 0x1502687c3a50b56 0x1d4c39b4d1189e6 0x1e0a689c58b0ea7 0x18c2687c7891a1e)) (q (w 0x27da68ac59b03c2 0x1cfc65644e789ce 0x2c062af8b0093ef 0x17825a2c5631689) (w 0x27ec44b4cad8b32 0xbbc473854293f7 0x11ec30848e7893a 0x132c3084d1788ee))) (q (q (w 0x346e24888f89a33 0x101268ec40f0f0d 0x144c5a64d1f871a 0x348e0db88549a43) (w 0x1b0a692c81b0705 0x27dc39d4d278582 0xdf439c49f787fe 0x34ae44986649a53)) (q (w 0x18ae2f3853b0c55 0x18b2696c4a10a89 0x128434a4d2f8b22 0x34ce2d985a09a63) (w 0x12742f2813117fd 0x4d40968ba69a6b 0x1a342658a349a6f 0x1ab624986ac9a73)))) (q (q (q (w 0x19943b9870508c1 0x285c55589ff106a 0x1c3269dc8fb0f6e 0x15fc2e74d3d9126) (w 0x319647b8c649a7f 0x1c326a0c57f0b95 0x1d0441c4d438d36 0x351653883fe9073)) (q (w 0x351e2ca84910bb9 0xfba6a4c1c11161 0x10a41424d4b8f8e 0x156c67e86469a9b) (w 0xdbc1b5828499fb 0x35461298c7e9a9f 0xe0a581cba91605 0x19b439387290afa))) (q (q (w 0x1ef43da889d1032 0x19a43404d539866 0x1f063a087c09aab 0x355e26582b90d71) (w 0x35663a487471865 0x354a6adc5170131 0x108420a86a10d3e 0x1e0c3b68a110846)) (q (w 0x23243a0878718b2 0x27fc4468acd1116 0x2b346834d53911e 0x1dca6afc88d1abb) (w 0x1c326b0c6a10796 0x186a6b1c5570d3e 0x16e40a84d65835e 0x35a63388a349acf))))) (q (q (q (q (w 0x19ca63ac03318e9 0x35ae16e8337052e 0x193411b816d12ed 0x8cc4a44d6d95c2) (w 0x8da6b7c239047e 0x35b450b4d7182da 0x111c6b9c45f106a 0x35c44a44d75883e)) (q (w 0x117c33084491586 0x23bc47689f91556 0x35b44c187410f0e 0x35b66b7841f0f46) (w 0x19ac35f898b06f1 0x19dc369869712f6 0xce416082dd12fa 0x252411b80350066))) (q (q (w 0x1c7c20f844914ce 0x25fc6b78d7512c2 0x107c6b78d731ada 0x247452f894886f3) (w 0x297e11c824f047e 0x198a6b6cd4312f5 0x2aac4ba88d90a9e 0x127c2f24d6f907a)) (q (w 0xf433389770bd2 0x20f4555855b1ae7 0x2d4a6bac9071ade 0x127c4bb8ac30c9a) (w 0x1e8c6b985470a86 0x241c6b78d7512fe 0x117c41e8aab04ca 0x2b0c32686609adf)))) (q (q (q (w 0x150c24f8d7592ee 0x35ce3d18d730a8e 0x2ec44a48449142d 0x20d433085f1123a) (w 0x25dc326883d1556 0x285a5d8c543093e 0x25ec2508a6f1416 0x35de38686990d36)) (q (w 0x1a6c3b98455142d 0x258419b829712f6 0x27fc6bb833b0686 0x222c448888f128e) (w 0x258252fca5f0cca 0xcec1a18d77866e 0x1a6c34a897a9af3 0x251c38686991af7))) (q (q (w 0x260c56186651122 0x21a26bec9770c9a 0x24d44a4891d1656 0x954126825b120e) (w 0x173a595c23904ba 0x25e426a84dd16ee 0x120424484d30c62 0xfc43b85310a5e)) (q (w 0x2dea6bfc6651116 0x25dc48e8d818be2 0x34505816b02c2 0x30c05a80c111b2) (w 0x299c5bd4d839656 0xeac6394d8583b6 0x101419c83351642 0x282c53382db0802))))))))) (q (q (q (q (q (q (q (q (w 0x361e2ca898098e7 0x36166c28c7316f5 0x101c6c4c40112e1 0x2a8c2238b7a9b17) (w 0xcd26c2c00d1b0a 0xcec1a189611546 0x111c5518c729b1b 0x2b6c11b4d8f801a)) (q (w 0x25e44bb81dd09e2 0xbe446c864b0c9a 0x1b34389833495b7 0x364e63489809b23) (w 0x36160068adb1b09 0x19925cccb9916a5 0x8524fdc3c913f6 0x5ec2d6839f022e))) (q (q (w 0x7c430d82a305ea 0x2ae422e8aa703e6 0x225c44589f90fce 0x336c30d417b881a) (w 0x17fc55c891d042b 0x26144c18ac316e2 0x15344bf879f0f46 0x151c2598ba912ea)) (q (w 0x36142f4817b0cc6 0x25c45338979081a 0x71c0ed81dd126a 0xe7e0068adb034e) (w 0x26141ca839b1595 0x206c2bf879d070a 0x312c13d89771586 0x48c28185770b4a)))) (q (q (q (w 0x2ae41f6861d0c36 0xe1625985e9144a 0xbd428585ad0ffd 0xbd60f981f10546) (w 0x20d43f1845d154e 0xe1625981af070a 0x21a22d6c79f1309 0x2b8a3f1c23502ca)) (q (w 0x2d405d800d1656 0x24d44a4891d0fc6 0x954126825b120e 0x316a3f1c23904ba) (w 0x1b344be47ff80e6 0x362a571c6d10da6 0x3612595c45f19a6 0x336e3f185c51586))) (q (q (w 0x261457188991655 0x336c3d1879d12fe 0x22663f18d8f0682 0x2b8c3858c45118d) (w 0x2614561897f068a 0x25cc3d087a50f4e 0x19642e2854f1132 0x1dc03a89751b17)) (q (w 0x584551800d0192 0x97c3ff8a990462 0x14bc2698ae28fff 0x36564a3808d0e16) (w 0x36546cbc2c10645 0x2caa6ccc79b1022 0x365e4fc87b11b2e 0x25fc6cdc7a712e5))))) (q (q (q (q (w 0x25fa6cec3450682 0x1e943d38d9f9afa 0x365c44b86629b43 0x8e46d089731b47) (w 0x19643fe4da58462 0x36a60e489349b4f 0x334c22f8971083e 0x36ae3f18da713f2)) (q (w 0x25cc3d38d9912fd 0x19642e28da51b56 0x94c6d482309b4b 0x25cc4b88da10472) (w 0x36a66ce84470896 0x25fc4b987e31af9 0x26143ce879f0f42 0x153c6ce8da91b4a))) (q (q (w 0xc44ba8961120e 0x33c06680bb005e 0x36962e2809d005a 0x1d4039854f1131) (w 0x149c06c800b00ee 0x226607083151b4a 0x95c11881611239 0x365c3fe4da98472)) (q (w 0x3674223809d1b57 0x29b26d6c7e30c9a 0x260c4bf855b142e 0x36b44c2879d0f3e) (w 0x1f8c3268d9d088e 0x32962068ca49b5b 0x7140eb893512e2 0x3432687e31b5a)))) (q (q (q (w 0x367444c89750192 0x117a44cc4471b4a 0x111c3fe89f904aa 0x301a6d6c40d0cb2) (w 0x1e8c5618daf8fc6 0x25c46d6834312fe 0x7640eb893512f2 0x36b622385c5038a)) (q (w 0x247449a83c91799 0x360c118826504c2 0x2b0c4c289830fc6 0x36942e2879f0f46) (w 0x2f3606189750cb2 0x101c20682c11b11 0x27e43d8845f0646 0x24d42f88665112e))) (q (q (w 0x8c41328261123a 0x19643f18d830a9a 0x36b45e6897f0686 0x25d46d280b5001a) (w 0x2264483809d0186 0x1cec4c04899888e 0x2d4a6c1c73f179b 0x1f8c5114d89883e)) (q (w 0x36c632c854f1b5b 0x24d26d9c79d1585 0x27e43ff845f083e 0x1f8c2f88da7123a) (w 0x2aa43d1897f06a6 0x17146d88db3130a 0x3044838aa11b4a 0x25f23ffc89912c2)))))) (q (q (q (q (q (w 0x365438582dd0da6 0xd4c3318891128e 0x2743d1897f0ab6 0x75c6d48aa10cb2) (w 0x369455187ff14ce 0x22644b080c1120e 0x3562554c5c51586 0x34544bc4da78902)) (q (w 0x1d1c3a08b831302 0x3aa6d8c4d3021e 0x11543d587f7010a 0x229445382a90782) (w 0x36c4624876d0ee2 0x14bc24084870912 0x1f4401f89ff0a62 0x199444b888b111e))) (q (q (w 0x260c3d4854f0dfa 0x36a432c810f08a6 0x2163bf8a6703ae 0x365422ac2dd12f9) (w 0x191c67e88910da6 0x1e8c4bf855b06a6 0x196404e8aa9010a 0x299c0eb8da91542)) (q (w 0x241c6d28aa30ffe 0x21644c89610182 0x2b443a583c10ee1 0xaac3dc87ab04fa) (w 0x17417e850d002e 0x14c42978d630e1a 0x251c4ff80eb01da 0x224444787d1007e)))) (q (q (q (w 0x191c67e88971116 0x260c4bf855b06a6 0x26143ce879f1b66 0x299c0eb8da9010a) (w 0x43c32c89070ffe 0x25845518aa10182 0x36942e2809d1132 0x3ac3808782802f)) (q (w 0x36c43d7876d00ba 0x14c429784810912 0x1f4401f8acd13fe 0x225c445888d111e) (w 0x43c2a6864d0c8e 0x96453f891c810b 0xc543fc80850472 0x27410c80e101b2))) (q (q (w 0x260c3d089851b4a 0x25fc2e287a51586 0x149c00b89730f4e 0x24d2042c00b07ca) (w 0x24745f68d7f04a2 0x29fc0a98131025e 0x21448382690462 0x369404e800b03ae)) (q (w 0x19342e287a51586 0x25cc3d3897f0a9a 0x241a042c3e5002e 0x1dc03a80731b16) (w 0x214551800d016a 0x9646bf40859b4a 0x54c0b08131123a 0x360a155c64d0462))))) (q (q (q (q (w 0x94c5d58d510afe 0x4d449a8979082a 0x69c0e281d90266 0x35846d344898c9a) (w 0xfc4ff8d510a62 0x222c4478415198a 0x99c3238935123a 0x1224155823904c6)) (q (w 0x258455180c1120e 0x27404289710896 0x260c3d089851b4a 0x19342e287a51586) (w 0x25cc3d3897f0a9a 0x2b0c6234085802e 0x1e9c4bf85c50f4a 0x21400b89730c9a))) (q (q (w 0x112c52d8980810b 0x24d44458a171aa6 0x8e4131846b0c8e 0x2b0c4c187a1130a) (w 0x1e9c4bf85c50f4a 0x2a8400b89730c9a 0x241c6d280c9001a 0xaae04289750186)) (q (w 0xb046d082870641 0x225c571847f0f62 0x9645308cfd1592 0x26140a98161123a) (w 0x17143d28ac30f42 0x1e9c4bf855b0c9a 0x12244b8450d9b3a 0x10144b8448983ae)))) (q (q (q (w 0x285c190844b0582 0x225c44582870f62 0x14ec12c8a611b42 0x584097850d123a) (w 0x367415584890462 0x30c00689070ab6 0x2144ba8aa10192 0x1e844c28da5013a)) (q (w 0x25fc2e287a51586 0x5c4b9864d0f4e 0x103c1ff8970802f 0x1d142d84085880e) (w 0x12e45d688550002 0x25fc67e870d0da6 0x3b423e85070abe 0xbbc2a38a7901d6))) (q (q (w 0x251c30b84d300ce 0x224444787d11572 0x2eac33088971116 0x16642cb898112f2) (w 0x34d45d385b30aee 0x25c2000c527021e 0x1046698d9703ae 0x1a6c4c187a512e6)) (q (w 0x22444fc89470e1a 0x149c2ad8647112e 0x38406c800112f6 0x367400583150012) (w 0x27400b897702d6 0x25e40ec8daa8003 0x1e9c4b98041180e 0x367404e800112fe))))))) (q (q (q (q (q (q (w 0x2407080d90a4e 0x24d2000c00b062a 0x8e41298231038a 0x179c29d86308557) (w 0x192c4bc81d90b2e 0x38406c82ab0002 0x5ac0058009062a 0x260a000c01712ee)) (q (w 0x2e2c3d183218792 0x225c1a189f912fe 0x107c223866116a6 0x9a448e893512e6) (w 0x2dea25cc26504c2 0x8c40eb89710896 0x34c32f45078972 0x179c4bf847f0a9a))) (q (q (w 0x8c44b981350f4e 0x236428382390fc6 0x448380c312ea 0x5c4bb816b013a) (w 0xf1c1ce827c8003 0x118438587b905f6 0x251c034802308be 0xc94298852f13f2)) (q (w 0xfc44b88910646 0x153453686651412 0x111c1a1897511b2 0x16c00a8af080d3) (w 0x3ac07683c7073a 0x1f44178845f08c2 0x225c191832513f2 0x29b467e86471412)))) (q (q (q (w 0x562ad84470686 0x17842f384bf11b9 0x25e40ec85970c56 0x30c48380150c96) (w 0x25fc4b987e300d2 0x1e743cf87a11306 0x43c04e8001130a 0x600b897702d6)) (q (w 0x563d2826713f9 0xa345d78af312f9 0xc944c2839d0542 0x365c22f84610646) (w 0x285c3fe88350f62 0x25ec33a847d0082 0x36742938d350922 0xc5404e890701b2))) (q (q (w 0x1794087800b0012 0x25e432582390b1a 0x544b985990b2e 0x17a42f081350462) (w 0x400b897702d6 0xd0c2a68da28083 0x1e8c3ce897f130a 0x25d448e85ff1306)) (q (w 0x10422380c304ca 0x8e4325801512e6 0x4d42cb823112f2 0x27400085e90bc2) (w 0x600b897702d6 0x368a020ca991239 0x247202dc7e3088e 0x17fc665806982ce))))) (q (q (q (q (w 0x29b46c2803f0bd2 0x1e743cf898312fe 0x111c3f1805b130a 0xbe400b8977013a) (w 0x25d42a78d9d00e6 0x3405a89070192 0x5402040d38002 0x563d289830bfe)) (q (w 0x33f453082390081 0x2b8c6ca8891002a 0x1e843d3898512fe 0x36742a780d312e6) (w 0x1d4039890712ea 0x3405a80c900ee 0x417c8017013a 0x1c342658d7a802b))) (q (q (w 0x99c4c1897f0c26 0x123a020c7a50f4e 0x260c4bf883113d2 0xa843ce879f0f6a) (w 0xc944c282ed073a 0x16c22f84610646 0x12c40208973088e 0xfc4a380ed0a62)) (q (w 0x22444fc87b10fa2 0x8e433288971116 0xbe418a809d0462 0x17a4017800f0002) (w 0xb42f385e50b66 0x153c018801712ee 0x241c6ce80cf12ea 0x36b2020c0150176)))) (q (q (q (w 0x24d2069c54f088e 0x19940e480eb84a6 0x231c2258aab12e2 0x153c34d870d1b32) (w 0x25fc3d289831b3a 0x25cc3d089850f4e 0xb42f285e901a6 0x2ec483803112ee)) (q (w 0xbe400a80cf12ea 0x10404e80170002 0x11c410e819a81db 0x184c35c828107ae) (w 0x25ec34a8d570996 0x25cc3d287a701da 0x16cc020822b01a6 0x17944ba89070bd2))) (q (q (w 0xbc01280310bce 0x5401680cf0176 0x5c4bb800105f2 0x179c23f80e48003) (w 0x193c04e8135002b 0x5ac1558aa10a9e 0x304483801712ee 0x44b080cd1546)) (q (w 0x5632780148083 0x25c4067c2dd0809 0x186c26d81af12fa 0x222c01f8ab90a5e) (w 0x23ea072c64f0cc6 0x136c4be80cf14ce 0x222c555803f0a5e 0x24d413189730c9e)))))) (q (q (q (q (q (w 0x4dc2cb897901ca 0x153c15580150aee 0x27455080c1120e 0x2a8c0b580410462) (w 0x25dc0008961019a 0x1e744c24041802e 0xaac020866281cb 0x241c550864f0a9e)) (q (w 0x334551816b0182 0x5c4bb800112c2 0x2134351870c8003 0x169c07186e10f6a) (w 0x7cc0f882fd074e 0x1f9c20a8cc51aa2 0x19944488947112e 0xd4c2068aa6802f))) (q (q (w 0x1e7c3d0897f12e6 0x27e445c8017130a 0x13543dc87ab0f76 0x27c5d5889709b6) (w 0x543328bb70142 0x17842f385e908fe 0x4d449a897912e2 0x43c0e281d903ae)) (q (w 0x411a8239034e 0x224434d8964802f 0x17a4251866512f6 0x35b2020cbcf0bce) (w 0xe44488297128e 0x17a42ea81950cca 0x359c0d0409f8472 0xbfc1bd8281056a)))) (q (q (q (w 0xdc0158339066e 0x25fc020809f0bca 0x27e00082350472 0x17a401f8c030bc9) (w 0x282c05380d314da 0xd4c1cf809f12c2 0x260c4bf897304f2 0x8e43ce879f0f42)) (q (w 0x5c0708001046a 0x34e3d28982813f 0x334c3c389730e82 0x16544b88981082a) (w 0x15dc30d897903be 0x10400940e3834e 0x11bc4c1897f066a 0x4e11c87a50f4e))) (q (q (w 0xfe439f8363165d 0xce419b83fb05a2 0x2d044b88d510f52 0x107c3058197031e) (w 0x25cc13c839f19a6 0x17a405389610026 0x2b3407185e1002a 0x222c44689f91572)) (q (w 0x8d411c8663112e 0x24d400b80e10002 0x2b42009c09f130a 0x20c3d586830906) (w 0x7c408a87230116 0xfc43c3874503e6 0x16544b88981082a 0x1f1c44f8acd03be))))) (q (q (q (q (w 0x222c44689790fce 0x17a43328bab112e 0xa5c2bb85e512f6 0x340078b41006e) (w 0xcdc1608079050e 0xcec6ce8961066a 0x24d404f89850026 0x411a8239034e)) (q (w 0x17fc6034013802e 0xd4c4bf87a31306 0x1065578cd2802f 0x1e744c185ff13f5) (w 0x299c00b8041130a 0x25cc4bc8971123a 0x98c0e581c904be 0x411a82390026))) (q (q (w 0x5e5338a168027 0x2ddc0eb800f19b5 0x18745d584dd0a0a 0x1a7c00b81df12f2) (w 0x224455c89470e1a 0x25cc3328cfd1116 0x1e846d9898312fe 0x25dc0d3879d0f3e)) (q (w 0x107c41486cc802f 0x29c4b0845105ba 0x2ddc3dc84810a62 0x136c26a858112fa) (w 0x187430d84d309ba 0x223401f8ab9159a 0x86401e83e51116 0x288401e408b8472)))) (q (q (q (w 0x25e4007808b013f 0x77c0ed800d126a 0x25dc0d381d70392 0x22e11c8017130a) (w 0x25cc3d28ac316f5 0x79a071c239194e 0xcd456180790912 0x25843d2846f04c6)) (q (w 0x38c222844b12e6 0x25c44bb80010c2a 0x354c439897a81c7 0x2b0c4bf8297007a) (w 0x1e9c23783371306 0x112c4b989610f4a 0x27c4bb8239088a 0x7740e5800d126a))) (q (q (w 0x25c4071897903b2 0x8e400b89850116 0x4c4bb8001046a 0x1e4019800c802f) (w 0x36744b08335066e 0x2db44b0403d8676 0x25c4533844b12e6 0x105457187888117)) (q (w 0x23d43d08985013f 0x30fc4b987a712fe 0x2b0c2ff806881c7 0x1f8c1cf40699306) (w 0x1a43d280ed92e6 0x1c0968adb01c6 0x25c40e3893500f6 0x40ed80790116)))))))) (q (q (q (q (q (q (q (w 0x38e33886ce8117 0x118208acaab0cc1 0x19344c183c91902 0x63e4bb85f104b6) (w 0x193412d85f11732 0x59448e816d12ee 0x4b4483808b001a 0x65e20f8984832b)) (q (w 0x17c40c7879d16a6 0x24d44db824f12ee 0x6544b881c903be 0x340b2891d02da) (w 0x63e09689070116 0xcda0caca6f12f5 0x311c09f421d86ca 0x72c4bc8c0509a6))) (q (q (w 0x2f0412880e7126a 0x1a44bf864d16f6 0x63c4b987a50f4e 0x25dc01a81a70002) (w 0x340b2891d02da 0x63e09689070116 0x1534115c54312e9 0x24d41288da10a8e)) (q (w 0x258422589710392 0x43d3821d12fe 0x134c26d813e843b 0x15142b084fc827f) (w 0x652155c543049f 0x234386885b0d32 0x1874441854d128e 0x25f409f82ab12ea)))) (q (q (q (w 0xda416e897912fe 0x299c19b833903be 0x1e6410e89731416 0xd44bb891d031e) (w 0x340b681650066 0x241c0d380010116 0x1e944b9408b825a 0x197c3f18069031f)) (q (w 0x1b400641958cc6 0x4b40858109004e 0x87650588fa80db 0xbc6000833b066e) (w 0x15e42a28c2312e9 0x2fa42e784d30b02 0x25dc48e85f1180a 0x3c0b68165006a))) (q (q (w 0x2ae443b8153034e 0x1b42a381951116 0xbe600082290676 0x25fa225c4150f11) (w 0x1e843d38985013e 0x1e403d897101da 0x21a4006893503b6 0x6544468acd05f2)) (q (w 0xcec0368547025a 0x27e32582290002 0x25cc3d283e308e1 0x26c555830d05e2) (w 0x17c4128851d0cca 0x25dc48e81030c9a 0x5b40b28033004e 0x2d5c0ee8935001a))))) (q (q (q (q (w 0x1b42a3809f12f2 0x8a4096808b0676 0xcd2036c9070002 0x22e4b083ef0582) (w 0x260c3d1897f0686 0x27e43e3845d0792 0x99448e8239034e 0x25c42068a670676)) (q (w 0x9a44b98261126a 0x241c000806d046a 0x25fc66a8984813f 0x25c420687a30f3a) (w 0x9a44b98261126a 0x241c000806d046a 0x260a076c09f11de 0x3b633180ed177a))) (q (q (w 0x8d411c8265123a 0x225c483800100da 0x15120cac1df013e 0x25dc5a4849f0c4e) (w 0xe7c0ca88d90c9a 0x9a44b9823903b2 0x241c000806d046a 0x17942d98a3a832b)) (q (w 0x2582178cb49093e 0x25fc1a182f99622 0xcec2a182ab0ace 0x25fc25c85ac8557) (w 0xdc19b8d7912c2 0xbc44bb85f10556 0x247413489730472 0x192c19d823504ca)))) (q (q (q (w 0xaae003800112f2 0x26144c185ff0971 0x25844bf879f0f46 0x8e400083371af2) (w 0x99448e826912e6 0xfec39e44518676 0x25844c083351ad6 0x2eac25c8c210aee)) (q (w 0x26144c185ff0792 0x8e40d3879f0f46 0x99448e826912e6 0x24d44bc864b0676) (w 0x8d4130800703ce 0x654483800100da 0x4fc30e44818012 0x222c16e8ab912fa))) (q (q (w 0x15344b08663066a 0xdc240897f0686 0x240f382ab12ea 0x25cc11c81a7000e) (w 0x1144130833b04d2 0x8d40ca89790c96 0xaae483800100da 0x75c04f889701d9)) (q (w 0x25e432582ab073e 0x9a44b98239032a 0x1b411a8265123a 0x25da04fc9070002) (w 0x30fc2f485f10bc2 0x25e44b88a670c96 0x25cc0ec81d7026a 0x24d4132891d04d2)))))) (q (q (q (q (q (w 0x4036823504c2 0x186a076c09f120e 0x25d42bb854d1582 0x1e8c17885e112fe) (w 0x17fc2f8898312ee 0x99448e81a70bd2 0x9a44b980ed073e 0x403682350472)) (q (w 0x14143854195920e 0x358413e884b0a06 0x169c3cf897f1ac6 0x105c20d8771130a) (w 0xaae1e48463083e 0x106e369845515c5 0x107c25c878912c2 0x1e8c3ce897f130a))) (q (q (w 0x187426982ab1306 0x251c56689ff1756 0x223444789f91572 0x198444b888b1122) (w 0x69c30a81e7032a 0x98449a8265123a 0x3b41cf8007013e 0x8e4483826912e6)) (q (w 0x656000806d046a 0x17fc0f3c7a31305 0x25d42a68c3f12fe 0x2aac33185471762) (w 0x299c2068aa7107a 0x6544bc81df12e2 0x98449a8265123a 0x25cc076839f013e)))) (q (q (q (w 0x8d411c890704d2 0x25da04fc00100da 0x27c46c864d05e2 0x9a44b980ed073e) (w 0x241c03682350472 0xbc41cf406d8002 0x19344bc897703b2 0x27e00088d90c96)) (q (w 0xcec6ce87c70115 0x10343308c3f112e 0xe140bd86628117 0x25c4533840d0116) (w 0x75c49a827912f2 0x69c00081c503b2 0x27c229806d01c2 0x35cc4ba408b8452))) (q (q (w 0x198c2ad854f12fe 0x1e8c1788ac281db 0x156c2a7897f12ea 0xbc4009897482f7) (w 0x2dda0cac06d0002 0x186c0f9805d0db6 0x2b3420f8c050f12 0x222c44687e71572)) (q (w 0x17600780ed112e 0x10449a81c912e1 0x26144bf835300ba 0x2b0c6d985ed0f46) (w 0x40bd819512ee 0x8a404f806d034e 0x29ca020c08b073e 0xfb41a3834d0736))))) (q (q (q (q (w 0x1762078ce10f0e 0x260c4bf83c91401 0x1744c2879d0f3e 0x24745d585810afe) (w 0x72412f897114ce 0x1f1c4fc806d034e 0x19844468acd112e 0x176114809f0082)) (q (w 0x156c52f801712e9 0x1e7c4c1897f06a6 0x5e03680010f3a 0xe9c3d587d30285) (w 0x2eac2c085791aa2 0x1f9c0f9808303e2 0x261420f8661112e 0x24d413c8177002e))) (q (q (w 0x3840d3897700ba 0x8a404f845300da 0x104045839f001e 0x25d42a78012802f) (w 0x1b4000801705e2 0x22c1cf8229013e 0xfbc51380ec8027 0x36744b083350582)) (q (w 0x9e42068d6f0676 0x72c4b88a67126a 0xe7c009897903be 0x4114809f0116) (w 0x114c03680e1034e 0x25c45338c3e8027 0xf45ab81df126a 0x40368a59046a)))) (q (q (q (w 0x514044827c802f 0x6040be83bf078a 0x1eac02287d301de 0x153c26e8b830f72) (w 0x15e4269854512ea 0x25e45d5861d0b02 0x1f443ee8ab9002e 0x69c33088971116)) (q (w 0x3c036803d02a6 0x25dc2f8864d006a 0xe7c0b2891d02da 0x4009823514b2) (w 0x1a7c3508c328027 0x1ee409e891c802f 0xd4411a827d04ce 0xe9c00b870d007a))) (q (q (w 0x1e1c17e80830b5e 0x105466281f303e2 0x344b88935001e 0x7640ee81df0396) (w 0x1e944c181a70002 0x22444a388970fce 0x2614331888d159a 0x1e9c4bf855b0f42)) (q (w 0x106036801312e6 0x48c1cc872514e5 0x10541f881f10f0e 0x25f401b813e80bb) (w 0x25c40eb82dd001a 0xcd4160807900ba 0xd2c1a88961066e 0x1f9c000833b1b3a))))))) (q (q (q (w 0x223456688970f8e 0x1044bc861b0c3a 0x198c4458ab9034e 0x1b43d3897f0ab6) (w 0x4c4b987a1130a 0x26042bd801680bb 0x25ec3c38c690842 0x1b4434f869b1ab2)) (q (w 0x2ce44be870b0e1a 0x260c02e870d0d42 0x2b3444889470f4a 0x186c30e84d3111a) (w 0x2ae40d3804112f2 0x25fc2ad86631116 0x1e844c2806d0f4e 0x35f2020c01312e6))) (q (q (w 0xf40b68033006a 0x71c0e28235001a 0x4020893504c6 0x1e9c4bf855b0f4a) (w 0x4e009897300da 0x774006816d05e1 0x19344bc897703b2 0x400988d90c96)) (w 0x27 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1302671),(1,1062978718233223343),(2,220453289410566),(9,10671579168),(10,64987511112381206024683534),(11,37783396483989687744757812),(29,1094504467595583658),(31,3383631),(33,693282995252667918627511648273),(42,109962371203209),(45,381323314500108291395574685710),(52,136350113390681),(54,10671579152),(64,2892111),(66,801725404456427581),(70,3481935),(103,1058448728716075162),(105,1581176),(113,1094503917571096746),(114,2039932),(115,3416411),(116,968388282987126926),(117,10469253137),(138,235851553112096),(146,534854176828936409132123234440),(157,2744607),(160,1085494517078286505),(199,2039872),(203,138542827675677),(224,3514703),(225,2744623),(243,1974392),(246,121508719665298),(247,62871780463815627174445190),(266,856719797112558448360435703834),(270,235307166056513),(271,3099395317540793450536),(277,114362498007118),(295,579421832554398342737652990090),(317,220457719136328),(318,222104838832168),(371,8633913992245169733770),(375,1040449725382910154),(376,968387729405624455),(378,47189399185387287729603570768208437274),(380,1058448728581586990),(400,136343804387353),(423,1842034374364004401),(438,132503232192657),(440,409871550716837919),(443,1080969475564880016),(444,381328453947677357085913645085),(487,990912328639307915),(495,136352328261784),(497,136351858401432),(505,94904034426425421198606367),(525,7453326875124634099821),(542,106115557032093),(543,1134992872366907451),(549,1711436585125765149),(552,6125044199432483749937),(554,102816082649194),(569,119311173296331),(570,216059672625224),(582,30830486416546749686562822),(604,398664752801340913039356321824),(605,127243279833567804797796360),(616,72846304000435343800713352),(627,1058459725644046478),(637,70730278001249820706291850),(647,15385070990219155161100),(726,1974396),(731,1103511116020621519),(751,3468280653922062172192),(753,972895731106103367),(769,136903762043084),(802,138553297944732),(803,12987016786332369551377),(813,86441406115155582617075737),(854,1121523315976560841),(881,37480722275689318188646449),(883,1139543212648317098),(937,1121529913046376658),(942,136355885244595),(943,1135041812513849533),(949,111225640025567413313937456),(973,28454928446),(981,213856219643910),(982,1860046026913366058),(983,216055242899462),(984,3547439),(985,218254266155014),(986,213308745809960),(987,28186492990),(988,222652312666118),(989,224851335921670),(990,224853617901608),(991,105564794503231),(992,4612231017210124402744),(993,3023169),(994,8929278060856559296542),(995,3547451),(996,309519165923775802171066015804),(997,116560246309013),(1002,2892079),(1006,3547417),(1007,157786227474464),(1009,532513),(1010,3514653),(1011,3547421),(1012,106115288629401),(1016,3514655),(1017,3468267126628559273998),(1018,218256548134952),(1019,216057524879400),(1021,220455571390504),(1022,28991799358),(1024,3186983),(1026,3186987),(1027,32038452888361113923944458),(1029,3350827),(1030,842269899086741643),(1032,3481903),(1034,932347939015483531),(1036,3186995),(1039,3350835),(1041,963857192078991494),(1042,28412708532763643800322080),(1047,3187043),(1049,10551947473466041819150),(1052,2535600816705830098665558319235104),(1055,232747236229651964539936358414),(1056,3219787),(1057,3099395317538511470598),(1058,218258695880776),(1059,3285329),(1060,1139531116141191322),(1061,222656742391880),(1062,224306009833544),(1063,3318091),(1064,76171182131347190535807180),(1065,94905289007684416478355482),(1066,32039633624114613744893962),(1067,3246982775430384402449),(1071,2842959),(1072,118211795427475),(1075,3121473),(1078,21542715454),(1079,3187027),(1082,15975173135897138167840),(1083,3383639),(1084,3449175),(1085,3514711),(1087,117655462436947),(1088,2842911),(1090,3514715),(1092,37783101309054662612598832),(1097,3023201),(1098,109411771653769707727052827),(1103,3383655),(1104,3449191),(1105,3481959),(1109,3121521),(1110,3416427),(1111,32342381659918175750971434),(1117,200664362090536),(1118,69521315265630145689002184),(1120,936862532081139847),(1121,129206509461594),(1122,8523206506205483950226),(1124,3383667),(1125,3416435),(1126,3449203),(1130,133605831188693),(1133,133605831123122),(1134,139103053766856),(1135,2292145041819039744150326808363025),(1136,1906742119637174596216205915406350),(1138,563009333357953084),(1139,70730683825120790760251596),(1144,51682952740926),(1145,968361341596418201),(1146,25569247294),(1147,119311441690777),(1148,8634058125577939419334),(1149,28723363902),(1150,1842020078430904330),(1154,864786795631353905),(1172,1117019161626460249),(1187,3481969),(1201,102266258858047),(1204,129206173802669),(1205,1135039063399211180),(1206,1080943079768596527),(1207,131955691233424),(1221,3383659),(1229,1040445877024571527),(1236,15089999637986056503336),(1261,1504246261309063238),(1262,1504264403250921542),(1263,2072688),(1264,14832836817),(1265,113813010628689),(1266,113813011112078),(1267,968358042658816138),(1269,91276186993368266130579473),(1270,3383583),(1271,232752374644045708626650906638),(1272,1089974476467503274),(1273,1117024659184681049),(1274,6420237140058287759494),(1275,114856918926868332470812797),(1276,3547457),(1279,3449209),(1281,1094503917638443206),(1282,1094492921112117382),(1283,1094495120471548102),(1284,3383599),(1285,11677474879),(1286,207264250789920),(1287,299615645461918801333137440793),(1288,13872496542763753201752),(1289,94018378809487),(1290,2892063),(1291,27716730942),(1292,51682415722528),(1293,3468267142023601340442),(1294,4464634535077439062072),(1295,423388398255325210),(1297,423386748853665824),(1298,3383611),(1300,1080950781651853342),(1301,1914086473058533414),(1302,95668787273871),(1303,36574286196931022201487422),(1304,160950945671128949957696159758),(1305,8929215044004330725581),(1306,9150666051479267770566),(1307,972895730972352647),(1308,119311240405195),(1309,977397681265098894),(1310,34156139382775536758947882),(1311,24763940926),(1312,116562259992721),(1313,71334740879533037279838348),(1314,954876934080757899),(1315,1589837196700614712),(1316,8486466158039661658246),(1317,3547423),(1318,2072696),(1319,1058448728514674830),(1320,37480722275684918531293224),(1321,96718234826099056733184032),(1322,91579599102934788543299598),(1323,114363101986887),(1324,87971601735822),(1326,8670739917045080899614),(1328,12987016786332369494033),(1329,864786790262235195),(1330,968386083359498375),(1331,12482781247),(1332,708130115585585138057680773134),(1333,1914091971287842864),(1334,8356652372349618029015633177739296),(1335,1044962120431952007),(1336,1094477525801844870),(1337,4206091864026900660242),(1338,11806479192865622130736),(1339,1135043461982617785),(1340,118211527385238),(1341,8707921645472109117579),(1342,102266997989522),(1343,5903674260049710071866),(1344,13023694084103609909280),(1345,11585361456711785209882),(1346,1053962173599539338),(1347,842269349062525062),(1348,1139513522008596634),(1349,3121505),(1350,3121499),(1351,87421711769734),(1352,193519415713824),(1353,1906764406486890646808698917437462),(1354,968361891486441614),(1355,3088727),(1357,52896408282400626865520718),(1358,136352328261805),(1359,128105185640615),(1362,64987179116067311202762888),(1365,3514721),(1366,2892097),(1368,226505704210464),(1369,8634062630277010899082),(1370,120407060603014),(1371,102814874558598),(1372,3383643),(1373,2892123),(1374,2842939),(1375,3416379),(1376,190771576307744),(1377,16644751449),(1378,2892119),(1379,13023824702788266934294),(1380,3247018814125625311254),(1381,37783211800350326992076832),(1382,3416445),(1383,106114953126063),(1384,213310893555784),(1385,788217906391629963),(1386,720663361889706131),(1387,842261101920067731),(1388,3121515),(1389,87420973441119),(1390,103366643826827),(1391,102815008776326),(1392,1294431),(1393,909820591606734957),(1394,1855549573910167608),(1395,968361341193633926),(1396,102816753819802),(1397,98967926169768),(1398,8633918497494601515146),(1399,1135043461982617789),(1400,1918659564040838266886),(1402,9298275992726473170974),(1403,91277847263391892178780174),(1404,977380085656101010),(1405,977373487780929670),(1406,1135028616293875868),(1407,990912328639144095),(1408,132505379938511),(1409,936862532349649030),(1410,7600923318221502128187),(1411,173181470933052),(1412,129207784136843),(1413,1058466322848465038),(1414,129207784038539),(1415,13872496541113814548536),(1417,1657386792259026961),(1418,788217355763310730),(1419,94018982895755),(1420,1139531116342493384),(1421,986406529451647123),(1422,990912328639144083),(1423,3481963),(1424,103915594293390),(1425,96218677321870),(1426,103916332540050),(1427,1103514963975757970),(1428,1085481323140268174),(1429,792333010172137158069616771104),(1430,87421443301514),(1431,73751411801024293963628692),(1432,34457559077345613054541842),(1433,1711436585461702716),(1434,116008879734918),(1435,1094495120404332698),(1436,13577366650333239574576),(1437,1040449725315760270),(1438,968390482010407111),(1439,7084252354570109820987),(1440,118211594215559),(1441,121510599164104),(1442,1085485721589465289),(1443,8855301946026721869968),(1444,968389382498336903),(1445,1089973925570625682),(1446,121510196510920),(1447,136355885326525),(1448,720663361889640587),(1449,28413003680668823153147936),(1450,932353984919879819),(1452,1094495120471548054),(1453,100948774286038799348916241),(1454,1094498968963555482),(1455,91819019985034),(1456,91819623989391),(1457,1058466322915647686),(1458,118211594494102),(1459,79167991570447),(1460,95667175546895),(1461,8154384215269987958920),(1462,869290946759630990),(1463,1135043461982658740),(1464,68457777383726876483520132608216506394),(1465,120410617782426),(1466,133056142303399),(1467,27506272503542194532073478),(1468,37783396492988639521259576),(1469,51682952593440),(1470,869297544366366874),(1471,3948026620172099510334),(1472,50033282596926),(1473,27506161805062804009533446),(1474,1020100375767538236669171064861),(1475,127007620407462),(1476,8634067138824709456076),(1478,1135037413930541228),(1479,7505387856700126030729720984199195),(1480,71032767710572707816292511),(1481,13356005721448725102666),(1482,10551947470165694996502),(1483,138542827675707),(1485,104576031423285595509874717),(1486,134702725243050),(1487,26599319789814406535397398),(1488,981902380739747991),(1489,86441664356061815668711446),(1490,716156463526068362),(1491,1040449725517127830),(1492,114363102093451),(1493,409875950105526298),(1495,1139539913509298381),(1497,1040455772025503878),(1498,5866758253904959512715),(1499,3246987288378746650656),(1500,1657386792527921231),(1501,12986931214640310984736),(1502,1585333595596390425),(1503,228704727531552),(1504,27918057534),(1505,1067455377946534026),(1506,563013732344250430),(1507,1855551773738893372),(1508,3468267141473241481242),(1509,1058459725509836934),(1510,134154512908402),(1511,118761685926023),(1512,423386747847032857),(1513,114363102478471),(1514,932356186828890247),(1515,968389382498762887),(1516,8486475169637500305608),(1517,9003105606939157643476),(1518,1657386792527716400),(1519,13208413754460270772294),(1520,202868284883052),(1521,70126220951341723301773511),(1522,1040455772629418119),(1523,12765570287404728147999),(1525,1058466873409683661),(1527,9298276039463033012434),(1528,36272091640008665385730100),(1529,3468348217263260958734),(1530,28412708595820633774088209),(1531,986403780672577675),(1532,73450951463264434129682638),(1533,1053937981860438159),(1534,98416425255046),(1535,1040450275608510671),(1536,708130115142863265445177409553),(1538,190221619118106),(1539,50033685151776),(1540,279807092827397356973113868320),(1541,134156727500883),(1542,3468267126628559306774),(1543,15975173135897138233376),(1544,226507784880188),(1545,3468280653922062237728),(1546,14020088509200169664563),(1547,9298240006267967611082),(1548,9298240006267967471818),(1549,118761685827607),(1550,716152614832693382),(1551,87420973490319),(1554,33853944816845430664527916),(1555,33853944816845430664527933),(1556,33853797224871843798024232),(1557,720663361621205127),(1558,28412155116928984095653917),(1559,2974049),(1560,869298643810885777),(1561,37783101318056363772248104),(1562,13577366650333239771215),(1563,118761685434451),(1564,711653963477475462),(1565,12765570287405264789533),(1566,968389378673074311),(1568,103915929870504),(1569,34457559077345613390143506),(1570,235851553112144),(1573,972895731106177177),(1574,139103053611165),(1575,1558361475855900746),(1576,14905514182850183004200),(1577,11806208975238779568153),(1578,229256563949676),(1579,113652604392412726822567977),(1580,14020088512500852465771),(1581,716158662817693830),(1582,1022603762376592207178264862794),(1583,8929206035155875692742),(1584,14610325769466728251436),(1585,15089792453708613804042),(1586,968386083359547545),(1587,76171477315286115515269330),(1589,1139544311555875029),(1590,1139544311555596466),(1591,1012735900909727103666564030482),(1592,1067481768373346442),(1593,693632417269293119),(1594,116009685147786),(1595,1085496717980950733),(1596,198465338834984),(1597,1040450275608510665),(1598,209463274045472),(1599,4612208487667115458592),(1601,28413003680668823153213472),(1602,97318457368710),(1603,8966104026352293486731),(1604,70124486732194071539032209),(1605,134702658117778),(1606,127008761258150),(1607,1139516821147566234),(1608,986391685037965469),(1609,1040450275608019079),(1610,28412708519236350297456662),(1611,15200409884801068564512),(1612,846779545692643467),(1613,1058449279075721355),(1614,118207768879242),(1615,623994928667413969166757707983),(1616,6369280803736156874078513518837819),(1617,96718677800186443045756969),(1618,28412155116928983558783005),(1619,37782400143611083704631328),(1620,1044962122310992040),(1621,14020088512499107201081),(1622,1094493471136465043),(1623,13577366650333038248013),(1624,8929264583050610270409),(1625,968384434159108234),(1626,118761684885527),(1627,139100906021032),(1628,968361341193699466),(1629,36272091640008663774887976),(1630,116008611340426),(1631,121510733349021),(1632,1040450275608092807),(1633,194072191795260),(1634,37782916783059432370339869),(1635,133055068405939),(1636,827009236169668783868652159055),(1637,6774859662702258768415708425093199),(1638,1085496717980852429),(1639,136903761952921),(1640,96718677547956825963823136),(1641,11806479192865622065184),(1642,14020088508100523819057),(1643,4280162592940142247998),(1644,127008761233513),(1646,309513422825025737547867095072),(1647,1094498968963268755),(1649,130306826453197),(1650,118211594469399),(1651,121510263660744),(1652,1121529911972421813),(1653,53199119357155448965939336),(1654,569517707961641409315949715604),(1655,1044962122311327951),(1656,1058466323519676623),(1657,1058462474557808840),(1658,167679013257256),(1659,33851841631294956146851856),(1660,932356186828841099),(1661,113809252556943),(1662,34156139324219942154534929),(1663,4169450601100530286624),(1664,986399382491603098),(1665,936862535503929483),(1666,76473708738656327737770163),(1667,1711436585998639164),(1668,995415378108162204),(1669,4206114382025037512722),(1670,121510599155912),(1671,940872213216484013512457814088),(1672,1058460275534053515),(1673,1121529913046393045),(1674,1094495119531794579),(1675,136354006221005),(1676,1117020815256895700),(1677,70730204196260227071967433),(1678,1711436585662685243),(1679,1094477525197996179),(1680,121510196502728),(1681,2150160748464547250445959834099739),(1682,1801471740275482642),(1683,1630397080533745738),(1684,134156727894067),(1685,1661879945452453920),(1686,1040445326933213319),(1687,990912328840200339),(1688,1044962121035858055),(1689,1089990971155439762),(1690,1040450275608486035),(1691,1040449725315375251),(1692,9150666051479267909830),(1693,299615645129850378162666930208),(1694,1589832797848731696),(1695,103367400751576146292432918),(1696,103367400751576146292432966),(1697,13577348635934461657136),(1698,8965964399367460831366),(1699,8966104026902922125513),(1700,2974031),(1701,15975159623998677270554),(1702,869298644482097320),(1703,106114953126033),(1704,37783211930969009836761105),(1705,106692315812008236470173725),(1706,1612413468148555814),(1707,1117024664621359281),(1708,37783396502006285545832488),(1709,914325292021031050),(1710,1878069772211347516),(1711,1589839396059635772),(1714,12765570287405265018909),(1716,74962367014719950362837190),(1717,68613440138143526198296711),(1720,968361341394993287),(1722,193530691239968),(1723,96768164479022),(1724,747675611052908593),(1726,614082944322556311865714409504),(1728,423386197889646617),(1730,5866722214658418679840),(1731,120410953375858),(1732,309513422825025737547128766493),(1734,51385214055836400021413937),(1735,5866758250055594418239),(1736,8892389100502855794830),(1737,1062978720179503218),(1739,8782664681694603409630141018800142),(1741,1974336),(1742,3288719377),(1743,614090802930823761639189643296),(1744,64684837129321842745933856),(1749,3123800592384333707279537656823822),(1751,50033685176382),(1753,16980295769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573208,get4 s2573208 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573208 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aa01ecb0f12f5 0x96448e8165151e 0x1b40098239046a 0x1d045e640138002) (w 0x10546a880418e7e 0x4c409783ff12e2 0x260c3d0898508d6 0x98c49a8269120e)) (q (w 0x4c11b80690466 0x25ea02ec7a50002 0x4f46b487b9090a 0x11425d817d08fe) (w 0x5c4be827d0956 0x1b4c36e8d591302 0x1e243a387410e92 0x2234566888f1aa2))) (q (q (w 0x199c44b87dd0086 0x24d43d3897f0ab6 0x24743d0898504c6 0x9a4483815304ce) (w 0x1e9411b80691306 0x400982330472 0x25846ce8b38808b 0x100417082db12fa)) (q (w 0x25c420a804480db 0x174006805700da 0x199c448894708d6 0x241c3d3897f0ab6) (w 0x2614131893504d2 0x1e9411b80690f42 0x400982330472 0x5ac56d800c808b)))) (q (q (q (w 0x11402ec64d12ee 0x1160008013046e 0xcdc4b08d9d1b41 0x1140b68033006a) (w 0x11bc4bf89070ab6 0x8e411b87a704d2 0x11600080130466 0x2aac022821d12e5)) (q (w 0x8cc11c864d0c8e 0x25dc0b2891d0be2 0x4009823702da 0x2ce422a89708107) (w 0x35f43ce898519a6 0x27e44a380830672 0x156c32388971122 0x25cc119823906a6))) (q (q (w 0x193401a8033008a 0x25dc0b2891d0be2 0x4009823702da 0x21c36f850e8107) (w 0x9ec3fd858709b2 0x1f4c3eb886f0f56 0x16a408b8741028a 0x173c3b884b1074e)) (q (w 0x27fc021818102fe 0x223444787dd10ee 0x199456488971116 0x8aa021c5f10c9a) (w 0xf2402185470a9e 0x1e7c3d189851306 0x9e40f4808312fe 0x8cc11c815301c2))))) (q (q (q (q (w 0xd4007804512e6 0x59448e816d12ee 0x10e0008013046e 0x27e420f83c908c5) (w 0x1e8c44b89851306 0x15344bf86610f3e 0x8e42a3854312ea 0x17c401a804512e6)) (q (w 0x19342288165123a 0x8dc019816d12ee 0x10c4838261126a 0x20e00080130466) (w 0x15dc4fb83890509 0xcdc2e782d106c2 0x25844c089710672 0x54c25c837919a6))) (q (q (w 0xcc228804512e6 0x10c4838261126a 0x222c43b889713f2 0x20c332888d159a) (w 0x8e40b2891d0be2 0x5b44bb864d0466 0x21e0008013046e 0x26143ce879f1b3d)) (q (w 0x241c2288083010e 0x8cc11c864d0086 0x5b44bb80350066 0x10e0008013046e) (w 0x26146c6886d1655 0x1a43d1879d12fe 0x31cc56d807d1b0a 0x8cc11c82370016)))) (q (q (q (w 0x1144b980010026 0x2b1c33040838086 0x24744bb864d0be2 0x20c006816102d6) (w 0x8cc11c823702a6 0x150c23f80430026 0x25c2041c0010a82 0x1cec4fb873f1a3a)) (q (w 0x21e02289730026 0x1144b980130109 0x1d040f3897e810b 0x2143c487870da6) (w 0x15144bc84ef12fa 0x2b242e7847f0afe 0x21dc56680871302 0x5ac445888d12ee))) (q (q (w 0x36143328131025e 0x8cc11c823702a6 0x1144b980010026 0x22604185470086) (w 0x5ac48e85f112ed 0xd4c412408b82c2 0x27e11c8265120e 0xa8c1df8c330f11)) (q (w 0x27e4566845d08be 0x8e43318897111a 0x10c6c7809f123a 0x4c119804512e6) (w 0x24742fe85f70002 0x1e8c4bf8233013e 0x8dc0458d8f00d2 0x1144b980130002)))))) (q (q (q (q (q (w 0x1b4483409f8086 0x103c49a897104c2 0x251c04f8407083e 0x22c00686631122) (w 0x22403487a312fe 0x4c1198239046e 0x10c02289730002 0x8da036c0830a8e)) (q (w 0x10c000801300ba 0x19dc2bf88c280bb 0x151439d868d1302 0x11fc34c873f12f6) (w 0x173c3b98771141e 0x21dc4ff83c91592 0x222c447891d12ee 0x584098812f02d6))) (q (q (w 0x1a44bf8d850cca 0x26143ce879f1306 0x54c041854700da 0x4c1198239046e) (w 0x10c02289730002 0x2e44533406d80ba 0x26042bf88fb12f2 0x1cfc346873b0cee)) (q (w 0x173c3b987710d32 0x2aac23f887713fe 0x2b244bd888b111e 0xf242a68a0f0cca) (w 0x1e743cf898312fe 0x25cc119823902a6 0x1b44ba805d008a 0x2474045812f0262)))) (q (q (q (w 0x8dc0b5897702c2 0x299a041c0010026 0x25cc50b8a0b019e 0x1984445812f008a) (w 0x8cc11c82370116 0x22602e80010026 0x224075cb3312f9 0x2234566812f010a)) (q (w 0x22c04189850cc2 0x4c1198239046e 0x2602044c05d0002 0x260c1e487c1010e) (w 0x2b34044897f0f46 0x26140428661111a 0x4bc045891d0106 0x8e411b81610262))) (q (q (w 0x25cc00080130466 0x3612041c05d008a 0x8e411b808580d2 0x4c04180010466) (w 0x21e021804512e6 0x27a044c7c31671 0x8e40418d8500ba 0x25cc00080130466)) (q (w 0x25fc2a68043008a 0x1b44ba80870f46 0x212043c08701ca 0x8cc11c82370f3a) (w 0x1144b980010026 0x16a042c0830086 0x153c4b08d9d014e 0x984200890705b6))))) (q (q (q (q (w 0x107c207893512e2 0x21c2038085130a 0x1b44ba8083001a 0x1144b9804300ba) (w 0x600080130466 0x19443f184491431 0x36aa009c0011292 0x151c2a089750162)) (q (w 0x19443f184490026 0x258403a80011292 0x101c200807d05b6 0x25c420f893503a2) (w 0x17fc5bd4043881e 0x151c084826b123a 0x260c00089490ca2 0x241c50c897f0f46))) (q (q (w 0x10c19d83410686 0x1d403782db12c2 0x24d44b881d10802 0x1124203841f081e) (w 0x44a486510fc6 0x260c3dc8c508087 0x8943d181190042 0x2c44bf85310446)) (q (w 0x1f8c224833d0686 0xa8c00089490ca2 0x46401087b8808b 0x2946008531044a) (w 0x9f43fb881706ae 0x17617b878880b7 0x16c3d183c11305 0x19443f1844912fe)))) (q (q (q (w 0x11415180011292 0xcd416f80ea80b7 0x16c1a98907016e 0x15c022896100ba) (w 0x2b34445803f1496 0x117c19d845d111a 0x1944331889713f2 0x252422487e30086)) (q (w 0x159c2a040458002 0xd0c483897f0172 0x32c2a0405b8682 0xfbc5128b7080bb) (w 0x1c72036c4490356 0x15423b84cf0df2 0x25c4036893504d6 0xb4c16f8109020e))) (q (q (w 0x260c160806f05b6 0x1e8c1b48335066e 0x152c483897f016e 0x1744ba854f0a9a) (w 0x1f8c3bf80011292 0x15600985470086 0x1762ff83c91905 0x212c2fa874718fd)) (q (w 0xb5c142839304fa 0x13449a806d12e2 0xcfc084810704d6 0x1bc518833b067a) (w 0x17448e82c100ea 0x11243f186510086 0x2bc2036c0011292 0x8941e08119003e))))))) (q (q (q (q (q (q (w 0x292c22e83270446 0xcfc19e89f90f62 0x1e1a041c4491462 0x17d4425827d0e92) (w 0x20c44b88ef0cc2 0x1124518833d067e 0x1d2456540838ca2 0xa243dd40858782)) (q (w 0x282411183250232 0x117c4f7883513da 0x21e0588449067e 0x17841d587350721) (w 0x1b3c0a984050802 0xb0c4be89ef12e2 0x21c13e82c505d6 0x17d4425884d010a))) (q (q (w 0x194422485e91586 0x151c2a7890700da 0x25fc3d189830106 0x15342a585490162) (w 0x10c02a89610026 0x44a487e300ae 0x212c3a3878680db 0x2b3422e83c104fa)) (q (w 0xcfc44b888d13f2 0x1b45a98661067a 0x15244bf87a31306 0x1f8c224854d0a96) (w 0x10c00089490ca2 0x1b602a89610026 0x25ec3dd828d0649 0x2b0c2fa82ef109a)))) (q (q (q (w 0x25fc08c87a31306 0x28242ad85550446 0x12cc4f7890713da 0x2d4c04e80b9106a) (w 0x25d402d854108be 0x151c02a896100da 0x19443f184490026 0x10c02b80011292)) (q (w 0x194422485de80b7 0x9ac5c2893480db 0x42402e891d142e 0x25fc3d185671306) (w 0xcec1a08343120e 0x1124278897900da 0x44a486510fc6 0x1b603880770086))) (q (q (w 0x19841e085f5043d 0x20e41a888b08ba 0x843dc808504f9 0x88c11285330352) (w 0x24d404189ed007e 0x151c48e810904d6 0x1f8c224804500ba 0x134c02180570ca2)) (q (w 0x25d4058807100ee 0xcec000894900da 0xd04483833f067a 0xd0c4bf87a31306) (w 0x260c2fa8b5280bb 0x25fc3dd87a3109a 0x88c010854d0232 0x21ac4f685330a5e))))) (q (q (q (q (w 0x117c6cb89ef106a 0x1b44ba80b100ba 0x252432887e30892 0x134c02180570002) (w 0x25f436b88e480bb 0x1524022406d89e6 0x1944224806d12ea 0x1b602180011292)) (q (w 0xdc2022c54b0089 0x44a487e30892 0x2142598b7a810b 0x1144ba84f112f2) (w 0x252432887e30892 0x176036805d0002 0x25fc0528369120d 0x44a48b390a5e))) (q (q (w 0xda44bf406d8676 0x1b42a7854d120e 0x13c427a897512fa 0x134c00089490ca2) (w 0x1b603e8077066a 0x10d4042c4310509 0x24d44b88401010f 0x25e460281ad0372)) (q (w 0xfc55c894700da 0xab422f88351076 0x258419a83390676 0x134c03b807d00ba) (w 0x44a4844900b6 0x20a02dc0430fc6 0x260c22f833d067e 0x25fc4f687a3106a)))) (q (q (q (w 0x2c4022854d0446 0x25842a089750a92 0x1ec00980550a8e 0x10c02d81a700e6) (w 0x252432887e30892 0x6d43dd40138002 0x106422e40438362 0xe843c340458782)) (q (w 0x1ed202ac41908ba 0x179202dc33d067e 0xb744b0405d967a 0x20e24f8a6480db) (w 0x1ee2045c2dd16d9 0x186204fc1b3036e 0x9f2072c6631576 0x1012075c33d067e))) (q (q (w 0x24d2076c4010756 0x75420040ef832e 0xbc1968c84822f 0x4fe3348cd8827b) (w 0x50e2de85b30e6d 0xcda009c00b0025 0xb742004145817a 0x5f6062896082f7)) (q (w 0x320cac6710285 0x15120cbc0cb01a2 0x146c36641a98196 0x1c6c19a41cb88fa) (w 0x2c8c14d833883cf 0x8a60a18980843b 0x92c115c0011291 0x9e6149828484d3)))))) (q (q (q (q (q (w 0x2dd213dc0370671 0xd4c48342898e3e 0x18bc09a86288557 0xb4e1c589808587) (w 0x2e8217ec2930d1d 0x2aec30b434b8b66 0xe241fe43578cc2 0x1b2c28a84f886e3)) (q (w 0x4bc50943798d9e 0x8c411983ff0802 0xe2e1c683fe870b 0xa6a1ccc44911f5) (w 0x29c466f439f8566 0x1d5439c43a1801a 0x1d943c143f18712 0x1156149833288a3))) (q (q (w 0xff2231c42b1a99 0x22a240c4010266 0x101c6af408b818a 0x1d04394837d07fa) (w 0x232433486711302 0x2d6c4a444839116 0x25e427781df12ea 0x134c3cc81a7180a)) (q (w 0x1e645588ab9007e 0xcd40178332890b 0x122619d834512c2 0x123e0d686570445) (w 0x32258c49308f9 0x94c49944b980e6 0x2ccc56c86be8977 0x127c05f8542899f)))) (q (q (q (w 0x13e646e862c89b3 0x1c2a283c7f510b1 0x31d42f2450d8da2 0x1ec4191450f8bba) (w 0x158601684b88abf 0x15e623e85bb0c59 0xc1c1d5c3ab0885 0x161e69985e48b03)) (q (w 0x18c431785b519cd 0x1cf464587368b1b 0x16c654285428b53 0x11ce2a184730bc9) (w 0x129a30cc6d90f09 0x179c2f0862b897e 0x1a8e2ca873c8cb3 0x165439b83af0e79))) (q (q (w 0x1b7e1768af0875f 0x16541d7838f0e79 0x1c8e16d8b4a8dc3 0x334a2bccb730af1) (w 0x1632044c3530112 0x5b411a4725897a 0x2f0c3644745801a 0x5ac118474b8d9e)) (q (w 0x1f0e57389248f83 0x2b823e8c49d0d2d 0x1c942a047d38002 0x125c23e47258a8a) (w 0x1fe624e8bb28faf 0x2bc23ffc5770e59 0x199a40bc28d0516 0x25f2333cb391126))))) (q (q (q (q (w 0xd144844825858e 0x1cae465872a9053 0x2e9a418c7b1063d 0x11ce24e8b3b08e6) (w 0x17562d985d51475 0x1d7a41dc49d0d29 0xc431547958f2a 0x1bea315c5e70bc2)) (q (w 0xc434b4859861e 0x125c2bc485b805e 0x11f22bcc5e70bc2 0x29e468d48699092) (w 0x16d42cf486d88ee 0x21ce098873a90df 0x150244cc4951651 0x1d044e448a58a26))) (q (q (w 0x1b2c28a86ce914f 0x29c05889029173 0x253c051890c9187 0x153448648c39186) (w 0x23665058972918f 0x1fca472c44f1291 0x9344a449658162 0x1b2a4f4c973136f)) (q (w 0x23944b046eb8dd6 0x27ee2a6852e93ef 0x22e436588590801 0x2664058894c90b3) (w 0x1e64560861c93fb 0xb2c3dc88089403 0x217e42f852e9013 0x282e19a8b610665)))) (q (q (q (w 0x284e4a4844d12e1 0x1004510c4811415 0xa1452dc2d1144f 0x119400089f71426) (w 0x11961e883d708da 0x25cc52fc4491291 0x17bc2f08950950b 0x16d42d04a998bd2)) (q (w 0xb441424aa18c46 0x11962328a849547 0x1dc2553c0c71629 0x136c5f94a0d941a) (w 0x261a554c7990a9e 0x32342524a6394c6 0x2ac63388696955f 0xcca560c3b107f9))) (q (q (w 0x30aa563c2b5055e 0x10dc4f8426584ca 0x1bbe37786ca9593 0x2b661688b210801) (w 0x1a4256dc00108c9 0x19dc142897b057a 0xb74168832f090e 0x4dc2cb840512ee)) (q (w 0x11fc26986311a2a 0x2743cc85310a5e 0xea4560469195d2 0x153c2ad89b09583) (w 0x191c463866495c3 0x17fc49348c78f32 0x258c5314ae7938e 0x298e2ad8a0e92c7)))))))) (q (q (q (q (q (q (q (w 0x14b2579c03f0a5d 0x136c297452d89b6 0x2c462cc8658961f 0x28023e0c1d70f81) (w 0x33411b4a018a9a 0x1e645064b1582da 0x17fc595c7411653 0x2d5e2438974967b)) (q (w 0x40c085851d0135 0x2d8600089f696b7 0x241a5b6c077166d 0x2be40cd4b71814e) (w 0xeb41fe4af98346 0x2dd601483290336 0xa4419b802d15f1 0x11c421484630096))) (q (q (w 0x25ea5c5cb610012 0x1b4416e86cb0906 0x1c34385897d0d36 0x198c44889471672) (w 0xcec1b289070ab6 0x26141208b8b0907 0x1e943d0897f1306 0x24744a484650f4e)) (q (w 0x2a145b08799126a 0x1a643474b8b8002 0x2bd44aa876d1723 0x2fbc54c895b0f8a) (w 0x19a44ae81490256 0x240c12986609533 0x66c0cf804d0bd2 0x2a6623287991532)))) (q (q (q (w 0x254c4ad85ef1a7d 0x58c318873d12a2 0x19a454c81530262 0x27fc36086bf09a6) (w 0x23a443b898b1556 0x1b4c59988e311da 0x341fc83f512ae 0xccc1608a5d05b6)) (q (w 0x101c18a879907ca 0x1eb2474c95f12ba 0x2ccc39e88e30f8a 0xb044ab86730da6) (w 0x4c40978405019e 0x2c323d6c955025a 0x222c4ab889f1aaa 0x94c4a986631552))) (q (q (w 0x1c8c2a68903166e 0x253c04e80b700ee 0xb6c40a83351416 0x1e643d6800d02ea) (w 0x255434d87a112be 0x1e944ae87a712b2 0x1b4c26747ad950a 0x1cec16089570f8a)) (q (w 0x49c0958405019e 0x16fc0a887cb0ec2 0x25543d681a30336 0x23a414382930562) (w 0x10a44ac895f050a 0x1e943d084070856 0x2a145b084710f4e 0x256a095c4651266))))) (q (q (q (q (w 0x297436586711aa6 0x255c36889550bea 0x2ce4385869b002e 0x198c44889470e1a) (w 0x25744af82530ab6 0xa141c987a50f42 0xd941ac89591206 0x4ac19d836706be)) (q (w 0x1e641f289331236 0x2a145c58b61062a 0x4ae3cc8482802f 0x347c09681270335) (w 0x1b2c03b8675001a 0x241a0a8c6d115c6 0x2ee42ad89750116 0x1e2447589470e0e))) (q (q (w 0xac44bd869b02a2 0xb7419a833308aa 0x1e944c187a712fe 0x101c5b087a1130a) (w 0x42a045c47108c6 0x25d448380c5009a 0x198c2a3854d0ab6 0x25f459988ed1556)) (q (w 0x11c420384630116 0x260c4c282410256 0x1e9c3d287a112fe 0x5c49a891d08ca) (w 0x2e2c5b08799150a 0x22e56f8232802f 0x2d8404580c714fd 0x5c5c5891d07ca)))) (q (q (q (w 0x22e0ed8232802f 0x5460eb81610459 0x2d845538ad71239 0x66c1d6828483af) (w 0x744006802d004a 0xd7c200848107fa 0x10b4238832b06b2 0x5c5b081d7150a)) (q (w 0x2dd20ebc91d15b6 0x1cfc5f041db8066 0x255c1dd86d31672 0x76c19c8a5d07f6) (w 0x240c142855b0296 0xc541f2895912be 0x2ce44be44658676 0xce444882dd128e))) (q (q (w 0x92c2ad81db0cc6 0x241c4bf8985050a 0x1e640e8800d08ca 0xcec3d087a703ae) (w 0x11c41af835906ca 0x247456d8017085a 0x2620edca8516c2 0x1c8c10682110a42)) (q (w 0xd941c3838903b6 0xd641af82850296 0x2d8456d842d08e2 0x26600b891d150a) (w 0x2641ff81cd03b5 0x26600b8a85085a 0x544116808b1749 0x24740eb80990392)))))) (q (q (q (q (q (w 0x2a9c1194017802e 0x26616e83788117 0x1b3a0a8c73d1301 0x1cfc60541d785ba) (w 0x8b6563828483b7 0x1e644fd8d490d81 0x18c409b83fe86f3 0x136c4a9846583c2)) (q (w 0x255c369837909a6 0x120416087a112be 0xfc0f086908907 0x199426d888b12f2) (w 0x260c36985ff06f2 0x120c123897d130a 0x11c400b87990a9a 0xb7416087a10f4a))) (q (q (w 0x45428b610902 0x19a45c84379813a 0x262c4a386bf0e0e 0x222c448897b0907) (w 0x241c530855b14c6 0x260c36980c50bfe 0x91c4be8975130a 0x120c44844cf8f32)) (q (w 0x298c53089551116 0x31448182590ab6 0x255c4a785ff0da6 0xde4267895d12be) (w 0x1e9400b8799065e 0xb0423883bd0f42 0x25fc5b0848105ba 0xde60008a850f4e)))) (q (q (q (w 0x17fc1288af51651 0x120e4ae893312b6 0x26144c18b3d1301 0x4d439d8483048e) (w 0x2ba41d483b5039a 0xde419b82af050a 0x1e943d083bd07c6 0x5c0bb8b6108e2)) (q (w 0x25e21bcc001150a 0x1e642bb859b1876 0x260439f8a710e76 0x2ae45668d070f0e) (w 0x17fc330888b111a 0x101c00580090f32 0x10bc4c280170476 0x2a141bc842d126a))) (q (q (w 0xe344c0423b8002 0x1e9411d898286f3 0x44a48001150a 0xe2c09a873a8477) (w 0x10be369895687c7 0x90c3d2812b1305 0x1e841158985120e 0x8ec1b2836712fe)) (q (w 0x4542801716c2 0xc24284008257 0x1b44369897d05ba 0x91c2ff855b19fa) (w 0x25fc4c18985120e 0x1e943d0833b06ca 0x2d843cc84710f4e 0x8ee0008a85002e))))) (q (q (q (q (w 0x4542842908da 0x22c455588c688db 0x35ac35f80d1017a 0x2602241c2c10cd2) (w 0x1b4c24187391656 0xb7412385ff12fa 0x28844bf8985001a 0xffc3d387a115ba)) (q (w 0xea41da898308da 0x10a411d83bd07a6 0x4542801716c2 0x283c4bd423b8256) (w 0x133c018854d0d2a 0xb0416e82db001a 0xaf45638247066e 0x25fc1f08983055e))) (q (q (w 0x5dc3cc87a70f4a 0x5c5b083bd150a 0x1dfc11d812b0002 0xccc03b8b5e82ef) (w 0x25f416e8003066a 0x2b343c48b330da2 0x91c2ff8661111a 0x1e94203897f1306)) (q (w 0x1e640bb84710f4e 0x4542801716c2 0x1e844c240178256 0x454280170257) (w 0x2a145b0823b159e 0x96467e40178002 0x2f3c0b741778bfe 0x5c4a4423b8bc2)))) (q (q (q (w 0xa5c19b40178002 0x5121dac85b0753 0xcc19b43d38522 0xd7414243e1805a) (w 0xc2c52d446d86c6 0xb543754483861e 0x13d40e9862e899f 0x15c423b85728b7f)) (q (w 0x15be23d856e8ae3 0x30bc2b9c54d0cc5 0x1a6c38446919726 0x45a3e2c3430f5b) (w 0x46c1c148c78872 0x136c30e48e9872a 0x15ae2b5847c92a3 0x3372507c1d50c59))) (q (q (w 0x132c35c4a218fa6 0x297616386be94b7 0x298626584bf1405 0x1c72531c6af0d1d) (w 0xab46544a7f8d56 0x2aa627785409533 0x1e6a56bc0c50a81 0x1002515c66b1456)) (q (w 0x17cc48e4adb8856 0x131c35c4ae39306 0x26f42ff89249653 0x136c4e9492595c6) (w 0x17742608bd8937b 0x2cf603a83329657 0x68a5afc50709c1 0x29ea025c04b02d2))))))) (q (q (q (q (q (q (w 0x2cf419b42df85be 0xae4159833694f7 0x2ea403c81e6967b 0x11dc27e89e483cf) (w 0x9e613c867296c3 0x23c62a6864f11e1 0x25d25bac4c300a5 0x26a5c5c97f0a9a)) (q (w 0xb043664b9180e2 0x2e860d589349733 0x69201dc03b1301 0x2c44ba4ba58296) (w 0x213405487ba975b 0x2f0e50189809763 0xd2a5b8cb7112e9 0x17043ca434b8bae))) (q (q (w 0x2a8609a8aa08f2b 0x2f9a5f0c0711ab5 0x194c69f4be78cae 0x9960b2826497d3) (w 0x30ea5cdc6551735 0x19746004bed8cae 0x195e32b8a6897e7 0x36221ccc6510731)) (q (w 0x19544574a6984aa 0x22f623b88bc915f 0x39246fc65d11bd 0x111c51840e58c96) (w 0x11162228ca69463 0x36e06d800701b9 0x3760b8800902e5 0x35020b8c44d0cad)))) (q (q (q (w 0x193c4fd41738ca6 0x15ce3278572889b 0x1c8a1f1c38d07c5 0x19545bf46578016) (w 0x1a4632786908e47 0x2ca182c3050ded 0x1ce24fdc7b30f9e 0x30f25bfc8db0ec2)) (q (w 0x19c45f14c01805a 0xbec10f4be39406 0x302e33586809807 0xe7a610c4ef0e49) (w 0x284a611c0370d12 0x30ee1f28c2f8002 0x30f64da854f122d 0x30fe4468acd1665))) (q (q (w 0x269c623c6d30d7d 0x314603c8a0a9893 0x31a63478c8d0d71 0xf363fb88210799) (w 0x1a9a3fbc7350ce9 0x32c00646a798f2 0x1a6c3d2895c9043 0x1b2c45c86fa98e7)) (q (w 0x2abe55786969173 0x31e600384f31491 0x682640c4db0d85 0x320e0a481390b66) (w 0xcca642c2dd144d 0x145437c4c8b85aa 0x32a60628106994f 0xffa66cc07301ad))))) (q (q (q (q (w 0xf2c10f4cdb825a 0x1fd441584248797 0x24740bb80d2884b 0x24d4137826d120e) (w 0x1e6417986dd0846 0x1e9c4bf8a13002e 0x8e45484177950a 0x20b2211c55b002e)) (q (w 0xe94212482b8ff6 0x1b4c59c878306a2 0x143400143519876 0x100400684850912) (w 0x25f416e8c9b0902 0x101c11c89f706a2 0x2b3444889470ab6 0x9bc4838423111a))) (q (q (w 0x25fc0bb8935002e 0x284c54284530f4e 0x108e3a0898286a3 0x1ec0f244259302) (w 0x1dba242c4810802 0x34469644898d36 0x212c26b897c8a1b 0x1d1c4bd827d1406)) (q (w 0x260c34d86a1084a 0x11fc1a8842102ee 0x1a644468acd0f06 0x134c20d8bb9095e) (w 0x22444a389f7089a 0x222c01f87990a62 0x284c00b82390ae6 0x2a143d3897f0a9a)))) (q (q (q (w 0x2a1448380a50f4a 0xa9c67a83548837 0x15345dc870b06ab 0x1b4c642897c8d43) (w 0x106c07083650d42 0x101c22988e513ee 0x251c1a8842102ee 0x5c11c85731122)) (q (w 0x2a143d3897f1426 0x1ca41c4895a8837 0x32141be8669159e 0x255c16e83fd0d96) (w 0x27dc36886d30f02 0x15cc44588c9080e 0x25fc50980170472 0x1a8620d8a850f4e))) (q (q (w 0x1a7c34884d71095 0x2bd433789570e8e 0x22746398c8512ba 0xa9c13e87bd0f4a) (w 0x2ee438587830676 0x251c566841b0d42 0x15342b98891111a 0x5c11c89f70efe)) (q (w 0x2a143d3897f1426 0xd442108177080e 0x241c2ad8cfe8837 0x135e3cc833b06ca) (w 0x25ec00684a114dd 0x260c212869b07c6 0x156c38387a50d32 0x135c40a8407120e)))))) (q (q (q (q (q (w 0x5c11c87a712fe 0x25d450989f7150a 0x1cfc44889470836 0x10964468acd0f06) (w 0x278c38583550e0d 0xb744be86c109a6 0x38406283350582 0x22444c58947084a)) (q (w 0x5dc22988e51116 0x25fc26b83510842 0x2a1400b82390f4e 0x106c4ba8a1313ee) (w 0x24742ff80d282ef 0x198c2ad890704e2 0x8e43cc81770cc2 0x1e9c4bf8a13002e))) (q (q (w 0x13bc2424177950a 0x1b4c4be82dd0006 0x106c4ba81770da2 0x284c203835103d2) (w 0x2a143d3897f13ee 0xce414b867482ef 0x3456780d10712 0x284c1fe8481144e)) (q (w 0x2fc21a8c9f7150a 0xe9c2d784af0d36 0x7c434186810f0e 0x2ae43f388a311c6) (w 0x69c30e88871106 0x19d4006871f1a3e 0x1154148828712f6 0x119c14289350666)))) (q (q (q (w 0xd442158429085a 0x1e6427984ef12f2 0x1b6c0bb80170472 0x1b2c334800309a6) (w 0x25f450986d105ba 0x2a143d3897f0da6 0x28044bc435193ee 0x3468f81a703c2)) (q (w 0xb7c22a82910cea 0x10a423382850666 0x25fc00b82390856 0xb743658a850f4e) (w 0x27dc509800309a6 0x11bc51342df92ea 0xb741a882df06ab 0x27dc36886d312fa))) (q (q (w 0x1e9c4bf8a13002e 0x11bc00b42df950a 0x5a1a8ca13150a 0x284c4fb8a2708d6) (w 0x1cda1a8c351150a 0x16545e743a78b2a 0x108661f85728837 0x151c2ad8ad7120d)) (q (w 0x15cc33184d312ea 0x23b44c58aab0d82 0x8e43cc8b3311c6 0x2a143d3897f002e) (w 0x25f416082df02ee 0x27dc509835105ba 0xb7e0ab87ba82ef 0x2fda1a8c1d50c5d))))) (q (q (q (q (w 0x22ac59c442589ea 0xda419a44679666 0x1a4605e833889af 0x17842f384bf1685) (w 0x19cc25186948d3f 0x1e6624a853e8d43 0xff420280731641 0x22e418586ca8fcf)) (q (w 0x22ae1a28902905b 0x341a464c4d30c61 0x76c3c3495b91ea 0x221447181db8c36) (w 0x11524f1c8fb142e 0x7845054a0186be 0x2a4650b8c109407 0xffa116cac10459))) (q (q (w 0x1f459b4ad78866 0x34d40064c1180f2 0x17140b687c2987f 0x31ce16884808f87) (w 0x33760dc81ab1279 0x25c25a6cb4d179d 0x6e44994825904a 0x6b449b4ce1835e)) (q (w 0x24740ac897699cf 0x25d267ac94902b3 0x197a587c97d161e 0x1f541914cfd8bfe) (w 0xc8c0e1852e8fab 0x20c641887fc99ff 0x16545b9869f0c59 0x13042658a069a37)))) (q (q (q (w 0x12f42628a068983 0x342788b2a897b 0x281c39d8685025e 0x34342e088d50836) (w 0x346c59b84c108fa 0x2cae2ca862d16e6 0x1e6a470c65d11c1 0x18436f4d1d9876)) (q (w 0x286a696c325063e 0x1fdc2024a1b9876 0x2fdc0f182e10d9e 0x34d61c48c6c8fef) (w 0x293a377c2d90ddd 0x34fe2ca8c011682 0x3506119802d0461 0x20b26a4c34308bd))) (q (q (w 0x21ca416c6cb0e26 0x148c37d487397fa 0x20fe058883e8a47 0x84410680930c81) (w 0x25b448289a29a9b 0x25b615a8374920b 0xdd252ec6d314b9 0xdd60848105056e)) (q (w 0x4dc6a8c12f0bc1 0x355614883369aa7 0x26a2629c3c918a5 0x154c65749a98832) (w 0x337e1c68cde995f 0xa1266accd51431 0x34a26adc35b06c2 0x17ec5dd4d298e7e))))))))) (q (q (q (q (q (q (q (q (w 0x2f9614b8be49777 0xa3a6afc2a90d4d 0x358618f83230036 0xffa6b1c6ab05f9) (w 0x31a26b3c1cd070e 0x197a6b6c68f167a 0xb6c3f3445188a2 0x35be0e6800c8fcf)) (q (w 0x8326b9c1211661 0x7341ff4d7b811e 0x7160e28ad49afb 0x20063da88011ac1) (w 0x2c7256ac0570019 0x2fc4cd4d618b36 0x203605b880c9aff 0xcd26c1cb1f0d7d))) (q (q (w 0x13d43fb4d858196 0x1c5c54c868e8fef 0x362606882e69533 0x31d25a8c1c716a1) (w 0x13bc5e94d8b89e2 0xd5623583549b1b 0x298a235c1b50f55 0x1fd46304a638526)) (q (w 0x1b4c6c18d1c8feb 0x352e6a587fc98c3 0x304e328824d1825 0x363e37484eb0d99) (w 0x167254dc25f1535 0x76a6cac73d11b6 0x198a0edcacd01ce 0x12cc4214d978ab6)))) (q (q (q (w 0x1642d781110032 0x198433187870a16 0x7cc0f882230442 0x1f943f88aab11c6) (w 0x6ac1f68827144a 0x1663288c3b082a 0x1d3a088c02f073d 0x6c423541f18b4e)) (q (w 0xe7e2fd865e83e7 0x7c639481f10e59 0x9f433687430e51 0x2a43dc446b9136) (w 0x6e40ed450b815a 0x2c3403c87248b5f 0x2a0c2d7466d8d9e 0x2f9a2d7cc3b0372))) (q (q (w 0xc2c366474389b6 0x15a42b542ff85fe 0xfac08f8d0a8ad3 0x29421f5cc3b07de) (w 0x22ec372456b878e 0x209e269853e8e9f 0x19ac5e088ad0d85 0x226e61d8a169087)) (q (w 0x100444b840710e9 0xb6c64c48758cca 0x17bc2a789b29177 0x2602541c6610cc6) (w 0xc042214c9994e2 0xcda180c3ff080a 0xd044834d0b81a2 0xea606883a89b33))))) (q (q (q (q (w 0x25826cec47f0a7d 0xd342304d9f9416 0x109e41584269b43 0x1b32415c0cb1645) (w 0x2b644b046f18de2 0x1a4616e86909b47 0x25f2378c2d90de1 0x34419c4da589b6)) (q (w 0x19842f789149b4f 0x153448949159506 0x2612541cae1121a 0x1abc34a417782ee) (w 0x36a61c4898095c3 0x36ae168835b0669 0x24725d6cbad1291 0x2c411243218642))) (q (q (w 0x36c61a185de9b5b 0x171e44285c70c35 0x1c32679ccf30d91 0x2b45d84a3f947e) (w 0x123c2c185a50a06 0x12cc525861b0c3a 0x28643fe8b7b01ce 0x1f622c1c1ad1782)) (q (w 0x30325d8c15f0f5e 0x171e5bd88fb0b8e 0x36d61a080a71461 0x1b1603e86c518e1) (w 0x15ca5eec34317b9 0x27f25eecbdd1126 0x34f42b94c718686 0x107c4eb4d3d8a9a)))) (q (q (q (w 0x1cc0f24db79282 0x15cc5568a529b73 0x36f6525848e9b77 0x171a6dfc3c71351) (w 0x6e460645c78372 0x370e1be8a1a9b83 0x37164d581af1275 0x352c3f8831902e1)) (q (w 0x6e420788fb088a 0x37263f8848e9b8f 0x1e0c3c38509184d 0x39c281861c984f) (w 0x79230ecbc11432 0x204a6e5c0070012 0x6e44b84115822a 0x57e3ec815e9b9b))) (q (q (w 0x1a3a3ecc4491b8d 0x1f840df42af855e 0x25fa0dfc1210f66 0x152c1cf47e18ae6) (w 0x371e1c483fe873f 0x26c26e7c0610f71 0x24d26e8c9af0da6 0x71c5da4dd384aa)) (q (w 0x375612a893a976b 0x422652c2551949 0xc341074dd7813a 0x1bb4679430d8882) (w 0x90449c444188fa 0xfce16383f28ddb 0x15fc5f4821b0c35 0x24e66de88868437)))))) (q (q (q (q (q (w 0x237a679cb9b0482 0x1a3a46fc4db035a 0x24026dec2b9055a 0x25626ecc2410496) (w 0x6ac42948ab9156 0x26544ec894312ba 0x24e649c8b9a9bb7 0x12ee6ec84bb1205)) (q (w 0x37664c480b11295 0x30ba414c8291325 0xa1c15f4017802e 0x24b412d89a2985f) (w 0x93412389209bbb 0x93412d891a9bbf 0x91c12089189bc3 0x246c12889329233))) (q (q (w 0x17fc4d949199232 0x17fc4ca4de39246 0x24c42ff89d89bcb 0x37966f2891e9263) (w 0x198c6f1854d13e5 0x96448d4de38cc2 0x91c47f4de78496 0x26d26f3cde71206)) (q (w 0x37443c44de99ba2 0x170c0a74deb936a 0x305a0a7c20d0426 0x37b631786310e6a) (w 0x288a0a1c14317dd 0x1a2c2f34def8a9a 0x37ce69c85e49be3 0xbc26fac5190c81)))) (q (q (q (w 0x6e44844df7817e 0x89411080a3121e 0x37ee23d86129bf3 0x37ca6edcddb13a1) (w 0x13cc67c4df3893a 0x37f6594854299f3 0x2ffc6588d8b05dd 0x33bc69c8a351652)) (q (w 0x11c2594cc69093a 0x1b32634c42d04de 0x153c5794cb192d6 0x12742f24af39116) (w 0x37fe17086ce9b17 0x26aa572ca1715c9 0x8840588dd90372 0x28ea700c8e5044a))) (q (q (w 0x9bc1084e03893a 0x156c1a2870c9c0b 0x1a6c51f4e078d36 0x244c36987ac947f) (w 0x2ce2704c9171222 0x2e5449e4e0b8ab6 0x1b4c5e24e0d9746 0x295652a83229c1f)) (q (w 0x3846216826d08e1 0x26ee49685f11375 0x2406480855b1281 0x2a0a709cb331389) (w 0xb8a70ac5470a86 0xc4429142e3962e 0x148e18a89048623 0x359a3e1c1670f85))))) (q (q (q (q (w 0x97c0e249058862 0xfb661d83ec838b 0x14b21f7cc3b07dd 0x192c6b2452d8caa) (w 0x2d461308b50962f 0x20fa66dc12f19b5 0x193c5dd483f8cba 0x21ce00488729777)) (q (w 0x28826b3c64b1b2d 0x8f446f4a219876 0x2f2661d8bc891bf 0x162328c6511929) (w 0x19744b240598482 0x259661d8d4a8cbb 0x86a326c64d1229 0x30ec650421b8ca6))) (q (q (w 0x245661d88f08ca7 0x160a2d7c64b0b5d 0x19c439b45838c96 0x32861338a94992b) (w 0x15826a5c7a71509 0x32c0f34561825a 0x294e2238a5283cf 0x25421cfc64f073d)) (q (w 0x30ec1f9464f8caa 0x19562248c1287e7 0x36ea325c64b1521 0x113c32e4951888e) (w 0x160e12085828cbb 0x15ba548c54f0a5d 0x11ec27d456f88f2 0x13ee559859f0b6a)))) (q (q (q (w 0x161e60080310b0d 0x2712609c7ad1389 0x270448789c71c0e 0x36ee1be83ec9b2f) (w 0x2514051823d091d 0x23944af89171392 0x45e2168116847b 0x26fa002c0051a49)) (q (w 0x11fc60d448f8bde 0x306e33589d2937f 0x2ca2692cc330f05 0x33bc3e88df30566) (w 0x37ce2ca86289653 0x30da63dcc7b08f9 0x304c4e34c378bd2 0x2aec3274c139382))) (q (q (w 0x191a0d7c1af0ae6 0x11fc5ef4e078496 0x1a6c5898e089c2f 0x13cc6588d109627) (w 0xcd45058b6c9963 0x37844a64a0b9822 0x31c41934b6d9bbe 0x96c48f4c71863e)) (q (w 0x103c6294ddf930e 0x268c4eb8993125a 0x314e2a38d9c925b 0xb0a704c4ef0585) (w 0x3402161c4ef182e 0x9ac6bd4e1983a6 0x21a624888689af7 0x21d270dc1c90709))))))) (q (q (q (q (q (q (w 0x21d606480751506 0xffc16084071461 0x34ac3864e1d880a 0x344605c8d109a57) (w 0x154c1e383c11805 0x22fc5368a530f8a 0xd0c50b8db1106a 0x300c2fa8b7a9807)) (q (w 0x300e1a18a3f0aae 0x25323a5c4ef0e95 0x9ac10646ed8dda 0x95412689329c3f) (w 0x9344a746ed8dda 0x18ec31649339332 0x267c12689549c43 0x67c57d819a9c47))) (q (q (w 0x3896027810495f7 0x88c13e80191b9d 0x1fc41e083c705d6 0x3034652865512ca) (w 0x3352652c40d11f6 0x285c4718445081e 0x30dc30d4cd59876 0x54c47d888516f6)) (q (w 0x1f46814c37981a 0x135e05b84d69a07 0x11826d0c3c71b41 0x309c425876901d6) (w 0x1145c08a190a06 0x17d450b88e3106a 0x1d0463f45038bf6 0x389e580853c9b9f)))) (q (q (q (w 0x1cf2714c2eb14e5 0x3642715c133026a 0x364603d807300f2 0x38b612e825b11fd) (w 0x254c4ab864f129d 0x38c646a86409c5f 0x38ce55f840f0b5d 0xcdc19c82b51545)) (q (w 0x161e00485869c6b 0x150a71bc2db0809 0x13b43144e3980ee 0x38f619a89609c77) (w 0x2e2271fc5971639 0x162c5ff4e3b9c76 0x390e36a821e9c83 0x239a62ac6d318a9))) (q (q (w 0x305a722c2ef0a26 0x348646a8bef1a42 0x30aa723c1df0709 0x5ac6564c2b82da) (w 0x392620f8b32995b 0x25c2725c7d7140d 0x214e4be893510a6 0x25fa726c6d30d81)) (q (w 0xb6c10e4e499c92 0x394628d86c89c9f 0x274c4da864f1391 0x13de28984f69ca7) (w 0x186c4e1ce131385 0x1f4c56680e71ca6 0x21c415187fa9c27 0x1614669805505d6))))) (q (q (q (q (w 0x161622e87870b4e 0x1fee018802d0bc9 0x384c1f681230b09 0x2fcc483458587de) (w 0x294483487192ea 0x1c8c4ab4e1392ea 0x186a72ac953129e 0x129a72bc7d30372)) (q (w 0x15bc6fa4e598ff6 0x1f4c11c86628adf 0x269c12e86629beb 0x6e461b4e5b8fa6) (w 0x397e12689a09cbb 0x2432730c24d1339 0x2672731c99904ba 0x2442732c90f04ba))) (q (q (w 0x46c5394e6784ba 0xa8c1a4839514e7 0x334c22e8b9507da 0x23bc4fc8a4b0f8e) (w 0x26640dc840f1bd6 0x30ec4a789b11356 0xe5661d8cd08693 0x255a730ce6112a5)) (q (w 0x6cc5984e699cbe 0x39b655c864e9cd7 0x193c737c3e71665 0x2c7c44288e30d82) (w 0x30ec68e88fb142e 0x25ca68ec7d30da6 0x24aa738c91d04b6 0x199a739c9a104b6)))) (q (q (q (w 0x199e51089a30a9a 0xa8c2d386d91975 0x1541ca87870f12 0x22522d3cc3b081e) (w 0x169c4d18b330da6 0x193c26d86170cce 0x262c55c889713f2 0x19844468acd1116)) (q (w 0x103c4e145a78fa6 0x31144764667933a 0x2714333854d1387 0x24cc1a44a218fa6) (w 0x30ec5bd4349936a 0x270c5994c458fa6 0x103c12689590a9a 0x2aec32f49c38fa6))) (q (q (w 0x268c4a6854d17ce 0x39a43e984db1386 0x33fa4e1ca21188a 0x1d0c4ac4c45814e) (w 0x22543274743938a 0x22564c58ab909b6 0x8c45da826518b5 0x377c12e81671212)) (q (w 0x278a12ec9870472 0x9963e98c3b1b86 0x19020edcdbb03b5 0x3625dac47708f2) (w 0x2bcc33140d98ff6 0x2bce3e9854f014e 0x218c62580e7189d 0x29c12c8a911242)))))) (q (q (q (q (q (w 0x71c06c42598fa6 0x38b40b38231046a 0x59c49040d98472 0x218e3e98cfd1996) (w 0x2a4661e8e5b122d 0x32aa61ec8810c9d 0x2f045bd8655159a 0x1b5c5984c4b8fa6)) (q (w 0x147c7184c4f873e 0x76a62dcbf90ce2 0x76e41a8837144a 0x15242a5805517e1) (w 0x28644fc8acd0b56 0x1ff45e0864b180e 0x1f7c5f94bf18fa6 0x260a3efc7d30a9e))) (q (q (w 0x103c61d89491896 0x1d1c62787889957 0x192c5668aab0376 0x2f0447d8e5504ca) (w 0x1f4c4ab8c3b0e3e 0x25cc4db8caa989f 0x2af41f74cab8f46 0x29d255ec1b91cae)) (q (w 0x122c17b867f0ece 0x1e241cf8b83184a 0x2aac45081bb0e8e 0x192c5c089f9159a) (w 0x2f0447d87b704ca 0x253c4ae89550ffa 0x1f4c61d840f157a 0x1e9c0008caa8ecf)))) (q (q (q (w 0x103c6f54a75930a 0x103c4d04b839332 0x2f0407382650c9e 0x3472612c7d31876) (w 0x1f4c3e44cab89b6 0x9946128b048f93 0xfb46948786960b 0x332e23f852c984b)) (q (w 0x15dc47185dd007e 0x1f262a687c91666 0x25d4207897f12fa 0x23d43334cff92e6) (w 0x1f4c53a8c3b19fe 0x23d6391897c8ccf 0x25fa67fce571ca9 0x59c6644d1d9956))) (q (q (w 0x153467e892b1942 0x70468e89cf13a2 0x1f4c61d88fb1556 0x32ae65587429943) (w 0x2f2411380b10599 0x2134091811d1016 0x137426a84131662 0x2f9c72b85af0bea)) (q (w 0x255c478839f0372 0x328465589cf13a2 0x1f1c0738aab12ea 0x1ff45e088fb1496) (w 0x1f4c61d871f0b8a 0xb364bc866714ea 0x76a26ac40f12e5 0x396411741db8fa6))))) (q (q (q (q (w 0x59c12f84dd8bca 0xf9461d8959125a 0x2d7c1cf8d588ccf 0x6f45ec85770c2e) (w 0x1f4c36d86dd0e92 0x25342a68862837b 0x199c0de8ca31332 0x1e243c381a70372)) (q (w 0x39c3fe89f904ca 0x2aac0e08bc1159a 0x6f63e98c3b11f6 0x17d4619878118ad) (w 0x1534478839f1772 0x26644d1899f0d36 0x235c0de840f0822 0x23ec50b8aab117e))) (q (q (w 0x13720dec7d31876 0x69c4ae892f02ce 0x994719823904b6 0x103c61d8bc119aa) (w 0x6f44ea89a50fa6 0x29d43228bb518b6 0x197a0dec2cd0d76 0x344f98b511506)) (q (w 0x1a447844dd8fa6 0x59c26e8c3b12ea 0x98c1198231005a 0x186c0d388fb1556) (w 0x2f040738bd90aee 0x395c4a487d31876 0x6f45ec85770b32 0x2f040738bb50c8a)))) (q (q (q (w 0x30ec53a82cd18b6 0x25f20dec9790fa6 0x12dc35342cd8c9e 0x22343e38584896f) (w 0x2a2c61d8573112e 0x152c59844dd8ae6 0x2ae455586170cc6 0x16163e98835107a)) (q (w 0x334c02a82a31975 0x169c2d58585072a 0x1b5c36c84db1876 0x310a2c2c7890f0e) (w 0x185c33185a58b4a 0x238c4768ab91556 0x1f4c26d85a70b0a 0x30d415384b68b0b))) (q (q (w 0x222c45f8b390cbe 0x268436988950a9a 0x104420989991346 0xfb225bc7d3081e) (w 0x2e542c287c70236 0x38cc12688870fd6 0x1c7c4ac87430372 0x16162e287c91346)) (q (w 0x6e412681db09b9 0x1c7c4e789a112ae 0x30d423f813e89bb 0x262c4a3852d0d7a) (w 0x153447188eb007e 0x4fe26d8b330da6 0xd2426ec58509b9 0x19e462d84b70002)))))))) (q (q (q (q (q (q (q (w 0x1d8c53a871f0b8a 0x81c0844349837a 0x151c491826b033e 0x2740a98179121a) (w 0x359c33183bd0676 0x334c4198b950cc2 0x76c3f5888d072a 0x24cc20781b91c66)) (q (w 0x1f4c4d88999129e 0x1d8c2e284dc83b7 0xb0455e8948896f 0x190428f85130d9a) (w 0x12dc5ec85770b6a 0x76c5da8349037a 0x76e53a86450002 0xd265998a8d0c9d))) (q (q (w 0x16ba0edc4d503b5 0x10bc4ac44b7957e 0x6f43d281da885f 0x31720dec98512f2) (w 0x103c62741db8fa6 0x2c1226ec94d12ba 0x59c296c231034e 0x24cc625458584be)) (q (w 0x103c61d8585129e 0x13722c2c9b31332 0x2efa26ecb050372 0x26944ae8e33049a) (w 0x171400084dc8b5f 0x184c62d86450b0a 0x25e40de8bb50b76 0x2e0c12d8c7c8ccf)))) (q (q (q (w 0x1a9e3e989991246 0x1e8c35380011385 0x17a462d86670c16 0x16144d54667837a) (w 0x137412f852c8b0b 0x69c60f822e89bb 0x8e47308e65184a 0x2f045bd8abf159a)) (q (w 0x161426e899d081e 0x19cc5f7834b0b32 0x184c2f48c3b0b8a 0x2ec50244dd8fa6) (w 0x398c117862b016a 0x30ec1328b7b034e 0x59c3e98999081e 0x38cc5df452d84be))) (q (q (w 0x2664296894f1266 0x2a740cd452d8fa6 0x34066802505c6 0x8c411a807503f6) (w 0x59c12f81c50d9a 0x7162dd861307ca 0xe7c4a68b310ecd 0x2aac0dc81bb0e8e)) (q (w 0x1c7c47d82650c96 0x171426a87d31876 0x9963e985ae8377 0x1b3433482c10375) (w 0x99435d86fd0d92 0x268c71989588377 0x30ec0dd88f11782 0x17a429681c50fa6))))) (q (q (q (q (w 0x184c289851f0a02 0x191426e89790b76 0x6f42dd8641176a 0x1e8c35341bb8cce) (w 0x1d8c2d3897c838b 0x182c2f4871f1ce2 0x6ec30581c50f46 0x2882132c1bd0bd2)) (q (w 0x17a40e282650f46 0x7160de81bb0c16 0x3045a88a590e89 0xbdc5cc83ea8183) (w 0x2b341ca87890546 0x225c44689f90f8e 0x103c61d866116a6 0x182c2f48e710fa6))) (q (q (w 0x6ec0e2871f12e6 0x16ec320851f0a26 0x15344e241bb837a 0x23c44bf41c59356) (w 0x1e9c61d826592ea 0x6ee0dd81bd0bd2 0x26120dec4db1725 0x15dc39141bb8376)) (q (w 0xb8e4e9867317de 0x30b21f5ccad0b51 0x26cc49d89230792 0x13563e98c3b1332) (w 0x25ca26ec49914c9 0x2ef4495452d9ba6 0x23ec3918aab13a2 0x2f4449145858fa6)))) (q (q (q (w 0x249c5738bd08b4f 0x39ca2d7c7d3133a 0x18ae2d785850e46 0x12641178c1d1221) (w 0x198c62681a70a9e 0x1c8c0738aab0c36 0x199e3e98bc111f6 0x1a9e11784991839)) (q (w 0x26840d38c4d1cce 0x1af63e987230c36 0x25f236cc79f0375 0x25d44bf8935035e) (w 0x1d0e2968979035f 0x1d164d58b171275 0x222a3a1c6d90e85 0x136c3a3c57303b6))) (q (q (w 0x17923b3c97f12fa 0x197c4ee847f00d2 0x76c441888b011a 0x25f42a684db0c2e) (w 0x18f463d857712fe 0x25e43e989750c7e 0x1e060dd87430db2 0x300c6f18a9b12c1)) (q (w 0x1f4c4d889b31876 0x59c3538c649067 0x8e4731825b1246 0x2aac30d81a71066) (w 0x31345e088fb01ce 0x30ec2e28999135a 0x1af2353c7d30c7e 0x1f4c5e0866701ce)))))) (q (q (q (q (q (w 0x18ac12f81670bca 0x32b40dd8c3b0d4e 0xfac2bb87430db2 0xfae1f287810ce6) (w 0x399410380b50209 0x126450c8aa5001a 0x97c0b38a790986 0x16bc6268c650a9a)) (q (w 0x18fc1f589ab138a 0x30ec65686d90e86 0x6ba1f5c7d30376 0xfac36c89790dda) (w 0x16a4097873c835f 0x30ec67f45af8bc2 0x31ec33985ae8ccf 0x2f0407386670aee))) (q (q (w 0x18fc3e983e51876 0x6bc1f581bb0c7a 0xda419b41af92f2 0x54c6e0894887d7) (w 0x303408d8a1a8b5f 0x1f4c2068c3b194a 0x199e3c78bf88c7b 0x1f4c6e2821509a9)) (q (w 0x15dc2d785e0842b 0x30ec5e080e70c36 0x190a26ac7d319c2 0x2fe4338851f18d6) (w 0x15cc3cf89408b5f 0x39c55582151aca 0x2f642bb8bc111f6 0x342210ac7d31876)))) (q (q (q (w 0x8544bc46a788ee 0x6ec0d785af0d4e 0x254c66e863c842b 0x13544e3899d127a) (w 0x25b40864215842a 0x3040d18207153a 0x97c0b3804f154a 0x2aac3cf8de31506)) (q (w 0x1f4c50c88fb0a8e 0x6ec10a8c3b189a 0x1f4c61d8e5c842b 0x253c2a6895884bf) (w 0x28643cf825f09ab 0x1ed212fc7d31876 0x97c4bc463d8782 0x1c3210ac2150376))) (q (q (w 0x1a6c2fa8bb90dc6 0x24fc1cf854d11e2 0x35943a289431282 0x23ec44588bf110a) (w 0x97e3e98c3b142e 0x97c4ce82551279 0x15dc2da86430a02 0x1e7c33386a717b2)) (q (w 0x6bc10a86bb0efe 0x32cc2f241af8376 0x36606c8b510f86 0x3045538a951c59) (w 0x25cc11c825b01b2 0x8540d78c4d195a 0x1e7410a89e90376 0x9044a440c18376))))) (q (q (q (q (w 0x2e920d7c93501b3 0x30210ac38f14fa 0x2662060c1bb0f42 0x9544a0425f9baa) (w 0x2dec12f88f11346 0x1b642f48c3b0fa6 0x169c4cc425f8182 0x2dec47b8ddd11e2)) (q (w 0x30461d87d30bd2 0x6ec12f863f0db2 0x1c8a060c1bb0f42 0x3044b841bb92c6) (w 0xe7e6eb822284bf 0x31122d3c4471a91 0x268c48584db0aa2 0x15463e985231342))) (q (q (w 0x2bca063c0c700fd 0x2584484863f89b6 0x184a333c9891322 0x1af65da85bb0f46) (w 0x2fd236cc3891545 0x354411d46e38a9e 0x32746498a708e87 0x25c445d83ff0e8b)) (q (w 0xf84649478184ee 0x20ce45d8d448f1f 0x1e041b4878f12e2 0x19140fa82030182) (w 0x50414247818002 0x20cc16883890946 0x324a3c7c40107fe 0x55c04f486382d2)))) (q (q (q (w 0x1184700822301d6 0x198444b89f91496 0x312c6f283c90832 0x252c6ec891f132a) (w 0x252244ac7d3130e 0x17843f88153044a 0x2a6419187351026 0x23ae3e989610676)) (q (w 0xb5c5c68a7f0509 0xb041c488eb0e8a 0x230c333840107fe 0x8e4060856f04ee) (w 0x258432281f50406 0x16a13bc0010f7e 0x27e4471846100aa 0x19bc4438ab9105e))) (q (q (w 0x25f426d88af0c2e 0x25cc4ba85770642 0x10041ff82c10e86 0x1c7c13b826b112a) (w 0x80c11c86790182 0x258432287a303ea 0x1f4c3c080010f7e 0x1e3c4b8405592f2)) (q (w 0x19140fa82030182 0x15be3e9811484ef 0x10041608d990645 0x17a433389730ade) (w 0x2584461897912c2 0x1af413582770f7e 0x80c11c80c100aa 0x2614000864503ea))))))) (q (q (q (w 0x17c05081be80ab 0x2ae429786170c9e 0x153c331888b007e 0x1b8a050c7d309b6) (w 0x2b4c00641bf8fa6 0x7243e0808a84ef 0x255c05089028117 0x241c6d281be8143)) (q (w 0xffa2b7c9750142 0x15ba333c4010db2 0x15412f808b03d2 0x199a36cc0c10c8a) (w 0x35ca371c83307a6 0x257472a8e2f0bea 0x69c0ff839e8e8b 0x312c5f8439f8fa6))) (q (q (w 0xe7c371840712e6 0x152c07387f10e8a 0x2f0447d85470a92 0x2a1438f8c071432) (w 0xa5c0a2439f8fa6 0x1c8c2fa8e6a828b 0x274c4af89d91ca6 0xe7c2a4854b01ce)) (w 0x1c7c5bd8a191782 0x1cfc7d3150a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,159),(1,1062978718233223343),(2,2140056527769685803014),(9,9329156161),(10,64987511112381206024683534),(11,1310783),(29,1062978720179241074),(30,13872987437871915532344),(31,3383631),(32,945853786672275573),(33,1842004685268148230),(34,96718677800160054565314592),(37,65289927187896921448718471),(42,343045006045318078232779713098963276529825),(44,562982392370028573),(45,1747432393037717551),(46,7969961830324536705174),(52,136350113390681),(54,129205167022126),(64,2892111),(65,968387733029593223),(66,851283145454321821),(67,103916399558813),(68,309519165923712737481087778833),(69,7932942221043431628957),(70,3481935),(76,71032730812578761746538634),(79,1824007878944710662),(80,4746475079831592228734848899203100),(96,8966113035201688485947),(99,61057211016663929829032075),(103,1058448728716075162),(105,1581176),(108,10603470877),(109,927837191354318991),(110,117658348617879),(113,1094503917571096746),(114,3357676760570014203930),(115,3416411),(116,968388282987126926),(117,1819489987075645487),(118,102816485294234),(119,138548934615101),(136,128108541042831),(138,166582320562208),(139,986394433816969373),(146,534854176828936409132123234440),(149,1581180),(157,2744607),(158,11879637135),(159,69820078277728850099691580),(160,1085494517078286505),(161,9298276039463033053394),(162,1040428282691068039),(167,465519862336850895076083253388),(168,124258908258418),(172,117657944973335),(175,14462634676551925514246),(184,10551947470165694996494),(185,12618090910408166268998),(187,16912728127),(189,1058449279075868826),(190,113809185431598),(199,2039872),(202,1094503917571219669),(203,113811198722191),(212,932356186829086859),(215,10604478497),(221,58035302313982785481228367),(222,109412398870107956041179215),(223,355825054640234513),(224,3514703),(225,2744623),(226,1080983771161509969),(229,8670924592677014536362),(235,1058470170803527855),(237,124829560836986353213890634),(243,1085481321395085451),(246,121508719665298),(247,62871780463815627174445190),(248,921139219441970303187357696050),(249,1751932692720738310),(266,534846318626551399663375892616),(269,856757874586221213928269291551),(270,1035924132972314758),(271,3099395317540793450536),(276,124259378307186),(277,30),(278,842274846889312426),(285,7969961829221736317074),(286,708177872841365309530366246959),(295,579421832554398342737652990090),(300,294039691916693888386030738059102722990097),(302,64986847191767575010164769),(303,8966113035201688486074),(306,131955220480062),(308,270353),(315,6457081089160232714374),(316,8634098642579275219111),(317,896312544523829383),(318,222104838832168),(324,124807925784691),(341,79172421034033),(343,1044962122311082153),(353,76171182131347190535807123),(358,1558374120038195226),(361,99517816004722),(367,15089576277628300705802),(369,41875712506516145350334435928069234750),(371,8633913992245169733770),(375,1040449725382910154),(376,968387729405624455),(378,47189399185387287729603570768208437274),(380,1058448728581586990),(382,1044962122311000233),(383,129206173704365),(384,76169411027718040785748122),(386,1080994218401956011),(390,41875144472763757057525538908229812372),(392,138554573168781),(400,136349642924089),(420,37783101309053013278031898),(421,119861331779735),(423,1842034374364004401),(424,990912328102273181),(426,869297544165146785),(427,3468397761807501574176),(438,132503232192657),(440,1094478076094881962),(442,4868293345967603203088656224075916),(443,1080969475564880016),(444,102816350888050),(450,846779545021571226),(453,1094478076094660755),(458,11806479192865622130720),(460,28723126303),(463,6957796175887723914168983425120001286568917292956454777329655354474749984),(464,8966135553747701547142),(467,1099011914909573335),(468,1040445325188653191),(469,9298023808193931870364),(471,1094498968963571893),(474,1040455770549117063),(485,299606879753503323454850826265),(486,2361439975203838165016),(487,990912328639307915),(489,792729753027223687),(495,136352328261784),(496,96768768532615),(497,1099011912359174291),(501,1085463728604979342),(502,1414163272303001626),(503,1414163272302936090),(504,1121529913046163637),(505,94904624852840169098043423),(525,1094495120471548039),(528,4612194984014454947872),(529,136347831410803),(530,1058466323049701515),(531,37478951172067865624117276),(535,8855491084563197567006),(542,106115557032093),(543,1134992872366907451),(544,9335110971468507898056),(546,4612109392530448449568),(549,1711436585125765149),(550,1504264403250921486),(552,940940819941246109653683388496),(554,1040428282691272873),(561,106115557187752),(562,986399381686542483),(563,4612194984014522056752),(565,8195009592078595304595239553302568),(566,132503232192687),(569,1040449725315334286),(570,216059672625224),(576,103366643761299),(577,130304678682797),(578,65893947393870761792094364),(580,13872496542763753201720),(582,30830486416546749686562822),(583,1135024762164027481),(600,1040448076048335047),(603,126039482375444899532595231),(604,85221950218374),(605,86871888756769),(606,1094495120404390089),(608,1094502817254269129),(615,1085496717980590253),(616,72846304000435343800713352),(618,1080977170870444062),(619,1085463728873414795),(620,968388282986668167),(622,968386083560824967),(627,1058459725644046478),(635,1053963823470985419),(636,1139531116342476954),(637,599233709255209296722970951818),(641,1393961290185095789729341695006257345292787744),(643,181972664418344),(645,1823983689688825871),(646,1040445326933483655),(647,972895730300936330),(657,1080969473349263407),(662,12886179873),(680,39881586432807230450748808650998276138),(687,15975159617400802197518),(688,10403111055),(692,132505379938449),(693,2515318405289453831147565816905772),(695,579418203895087817725518807068),(696,131955422773392),(697,193521630437408),(700,8523382168583801094294),(704,9298023808193931911324),(705,4243160998607302418461),(706,614088987254216143215759179808),(707,8929206034601757237383),(710,986403230916870298),(722,34457669766817254902194194),(723,11806425149670160719904),(724,1094498968359354514),(726,1974396),(727,5132051339615880605609152222970012),(728,70730204160228680669446282),(731,1103511116020621519),(735,1058466873409249419),(739,28413114460212457145368607),(746,977399330801049742),(751,3468280653922062172192),(753,972895731106103367),(769,136903762043084),(780,14020088509751536091181),(782,3468397755758845100058),(789,614088989689641262990892851262),(798,14315218372491477352488),(799,3948013102773798436881),(802,138553297944732),(803,12987016786332369551377),(805,563013731203137596),(806,12987624833858474270752),(807,1558304301049831450),(808,2951758292564691861526),(809,777500098112323837167787278395),(810,35738154893343),(811,1089973925906169995),(812,8486470663288824971398),(813,86441406115155582617075737),(814,355810211233259542),(819,8965964399368870363290),(822,8670987648569691422859),(840,8670811983992216232071),(847,995413729243398294),(848,8634121186418619629703),(849,1094498968963571890),(851,121510666248348),(854,1121523315976560841),(862,9298244502170476683416),(866,130305953980587),(876,188590986498657720310701867895335690777684857427025952),(879,18438037404183536125165574),(880,8966135553749580988562),(883,1139543212648317098),(885,1085496717980573866),(886,105563720744993),(887,1139539913509134509),(888,1058458625931436205),(913,481935193411280958),(914,986402131404865678),(917,1878064824006098994),(929,7969961829223145652376),(931,65289926868098461515464736),(933,71032730817082911062605962),(935,37480832969660159670714408),(937,1121529913046376658),(942,136355885244595),(943,1135041812513849533),(947,72544183225999969672093728),(949,111225640025567413313937456),(970,134706416558269),(972,7674777890850203615367),(973,28454928446),(981,213856219643910),(982,13577348635934797389872),(983,216055242899462),(984,3547439),(985,218254266155014),(986,213308745809960),(987,28186492990),(988,222652312666118),(989,224851335921670),(990,224853617901608),(991,105564794503231),(992,968376734960574611),(993,968361341193633816),(994,111225640025577860217970735),(995,3547451),(996,534855081346283549089822531644),(997,116560246309013),(1000,1040455773166624934),(1001,95),(1002,13023680565607273938958),(1003,1040449725651321031),(1004,309513422935706200340051525663),(1006,3547417),(1007,2914864804417272758289),(1008,193530153263136),(1009,532513),(1010,3514653),(1011,842270998598623371),(1012,106115288629401),(1016,3514655),(1017,3468267126628559273998),(1018,33853944816841031007174696),(1019,1058472370967634059),(1020,8523413693780991524998),(1021,118761685377159),(1022,28991799358),(1023,1666447868322136114),(1024,6125540258811087567217190901202984),(1026,3186987),(1027,32038452888361113923944458),(1028,17531121683048928624328710),(1029,3350827),(1030,842269899086766219),(1032,3481903),(1034,932347939015483531),(1035,31131758528153741401669642),(1036,3186995),(1039,3350835),(1040,932341339932188806),(1041,963857192078991494),(1042,128655343083563),(1043,936862535235256395),(1044,8855274904080005603375),(1045,932341341543014539),(1046,1135036313881682090),(1048,3468267135425726201894),(1049,73449180359629785277874310),(1052,2535600816705830098665558319235104),(1053,1044962121573064870),(1055,23878056036510077672480790),(1056,3219787),(1057,34760565381074806249078826),(1058,218258695880776),(1059,3285329),(1060,1139531116141191322),(1061,222656742391880),(1062,224306009833544),(1063,3318091),(1064,76171182131347190535807180),(1065,94909310753730187271462938),(1066,32039633624114613744893962),(1067,3246982775430384402449),(1068,76171182131347188388020378),(1069,127008760782983),(1071,12802463769505168965646),(1072,118211795427475),(1073,1040450275608043655),(1075,3121473),(1076,76472638732920062094139546),(1078,8634058129426230091926),(1079,1089992620221554834),(1080,86445796809556787676307482),(1081,1099011909875818634),(1082,21924609896084782307975804264379162182906825539616),(1083,3383639),(1084,3449175),(1085,3514711),(1087,117655462436947),(1088,2842911),(1090,3514715),(1092,37783101309054662612598832),(1097,3023201),(1100,1085481323139809415),(1101,27716730939),(1103,3383655),(1104,3449191),(1105,3481959),(1106,995409880751382670),(1107,9298140864396686942298),(1109,8855148803289835233310),(1110,3416427),(1111,3948044634570608992298),(1116,9298240006267967209642),(1117,846779546028187787),(1118,8486488679886492393677),(1120,936862532081139847),(1121,927828394320977935),(1122,8523206506205483950226),(1123,1139531114798727325),(1124,120410617364555),(1125,3416435),(1126,3449203),(1130,133605831188693),(1132,12886327359),(1133,133605831123122),(1134,139103053766856),(1135,279806791001833873330267201553),(1136,195616893917576365164294520846),(1138,10603716655),(1139,70730683825120790760251596),(1140,1378133375638200343),(1144,62128313196606),(1145,968361341596418201),(1146,1053892346087333950),(1147,119311441690777),(1148,8634058125577939419334),(1149,28723363902),(1150,1842020078430904330),(1152,1080949682140225564),(1154,102816485187731),(1162,62128313196603),(1164,86871888822305),(1170,136353804386393),(1172,1117019161626460249),(1176,1135043455740772441),(1177,927847086958428193),(1180,264946674384332416059409932302),(1187,3481969),(1192,4169319980766807318560),(1197,4612231017210527072316),(1202,423371354281426970),(1204,129206173802669),(1205,1135039063399211180),(1207,131955691233424),(1221,3383659),(1229,1040445877024571527),(1236,1842040971433844776),(1243,10603733025),(1245,1080981568514555993),(1246,9298212923638247186507),(1247,118761684787223),(1261,1504246261309063238),(1262,1504264403250921542),(1263,2072688),(1264,14832836817),(1265,601692660903777071423549833242),(1266,113813011112078),(1267,968358042658816138),(1268,12886196257),(1269,91276186993368266130579473),(1270,3383583),(1271,232752374644045708626650906638),(1272,1089974476467503274),(1274,6420237140058287759494),(1275,11678236735),(1276,3547457),(1277,23575750664013640577925126),(1278,7600923336362504347663),(1279,3449209),(1280,1040437628540108969),(1281,8080516174183870578843),(1283,1094495120471548102),(1284,3383599),(1285,73450324183863695800156299),(1286,4464634535077439012896),(1287,990912328639144093),(1288,13872496542763753201752),(1289,12483543103),(1290,2892063),(1291,27716730942),(1292,51682415722528),(1293,423371354281492506),(1294,4464634535077439062072),(1295,423388398255325210),(1297,423386748853665824),(1298,3383611),(1299,846779546095444138),(1300,1080950781651853342),(1301,34760565381074805980643366),(1302,95668787273871),(1303,36574286196931022201487422),(1304,19647258394225192691040270),(1305,8929215044004330725581),(1306,9150666051479267770566),(1307,972895730972352647),(1308,119311240405195),(1309,977397681265098894),(1310,34156139382775536758947882),(1311,36574175471425634928410672),(1312,116562259992721),(1313,71334740879533037279838348),(1314,954876934080757899),(1315,1589837196700614712),(1316,8486466158039661658246),(1317,3547423),(1318,2072696),(1319,1058448728514674830),(1320,37480722275684918531293224),(1321,11806425149669892284448),(1322,1906700021816972425492386522808334),(1323,114363101986887),(1325,1117024664621359272),(1326,109412398870107956040917039),(1327,10603733055),(1328,1094503917571219657),(1329,1121523315976298665),(1331,12482781247),(1332,37782400247195524602920989),(1333,1914091971287842864),(1334,8356652372349618029015633177739296),(1335,1044962120431952007),(1336,1094477525801844870),(1337,4206091864026900660247),(1339,1135043461982617785),(1340,118211527385238),(1341,96768768655499),(1342,102266997989522),(1344,13023694084103609909280),(1345,131955220938833),(1346,12886196287),(1347,842269349062525062),(1348,1139513522008596634),(1351,87421711769734),(1352,12987642848260205445244),(1353,1906764406486890646808698917437462),(1355,3088727),(1359,128105185640615),(1360,133055739748507),(1364,1058466322915647630),(1365,3514721),(1366,2892097),(1367,8523413693231168536710),(1368,1094503917571063974),(1369,8634062630277010899082),(1370,120407060603014),(1371,102814874558598),(1372,3383643),(1373,2892123),(1375,3416379),(1376,102816753819818),(1377,16644751449),(1378,2892119),(1379,101716571013289),(1380,9335142475223274987690),(1381,37783211800350326992076832),(1382,3416445),(1383,106114953126063),(1384,213310893555784),(1386,9798991883),(1387,1139513522210095258),(1388,842269349196808334),(1389,869297544030929050),(1390,103366643826827),(1391,102815008776326),(1392,1121523314097201318),(1393,136349643120727),(1394,4464580491881910616120),(1396,102816753819802),(1397,98967926169768),(1398,8633918497494601515146),(1399,1135043461982617789),(1400,1918659564040838266886),(1402,9298275992726473170974),(1403,91277847263391892178780174),(1404,455616342022563348727372857480),(1405,455612715245090992391564951686),(1406,1135028616293875868),(1407,990912328639144095),(1408,132505379938511),(1409,936862532349649030),(1411,173181470933052),(1412,129207784136843),(1413,1058466322848465038),(1414,129207784038539),(1415,100953939941841238550511630),(1416,73450730012249808406995078),(1417,7464550728467797449360258563366960),(1418,968370137823658119),(1420,1139531116342493384),(1421,986406529451647123),(1422,990912328639144083),(1423,3481963),(1424,103915594293390),(1425,96218677321870),(1426,103916332540050),(1427,1103514963975757970),(1428,74962330121229603585056975),(1429,1094502817254269082),(1430,87421443301514),(1431,73751411801024293963628692),(1432,34457559077345613054541842),(1433,1711436585461702716),(1434,116008879734918),(1435,1094495120404332698),(1436,13577366650333239574576),(1437,1040449725315760270),(1438,128104850071694),(1439,7084252354570109820987),(1440,118211594215559),(1441,121510599164104),(1442,1085485721589465289),(1443,8855301946026721869968),(1444,968389382498336903),(1445,1089973925570625682),(1446,8154433776310325674119),(1447,136355885326525),(1448,87421711687819),(1450,932353984919879819),(1451,113256610586695),(1452,1094495120471548054),(1453,435806883542358030672054009992),(1454,1094498968963555482),(1456,8634058125027780444298),(1457,1058466322915647686),(1458,118211594494102),(1459,79167991570447),(1460,95667175546895),(1461,8154384215269987958920),(1462,105563720712225),(1463,1135043461982658740),(1464,113259361722383),(1465,120410617782426),(1466,896308694488260742),(1467,27506272503542194532073478),(1468,37783396492988639521259576),(1469,51682952593440),(1470,869297544366366874),(1471,9298276039463032750258),(1472,50033282596926),(1474,1020100375767538236669171064861),(1475,127007620407462),(1476,8634067138824709456076),(1477,16107814993),(1479,7505387856700126030729720984199195),(1480,918845935957803149),(1481,13356005721448725102666),(1482,10551947470165694996502),(1483,138542827675707),(1485,12765628834200219279389),(1486,134702725243050),(1487,26599319789814406535397398),(1488,85765866643483),(1489,86441664356061815668711446),(1491,1040449725517127830),(1492,114363102093451),(1493,409875950105526298),(1494,113260301246479),(1495,1139539913509298381),(1496,3172948079714691530758),(1497,1040455772025503878),(1498,138553297944777),(1499,3246987288378746650656),(1501,1585333594590093344),(1504,27918057534),(1505,1058473471284658290),(1506,563013732344250430),(1507,1855551773738893372),(1508,423370803921633306),(1509,1058459725509836934),(1510,134154512908402),(1511,118761685926023),(1513,114363102478471),(1514,932356186828890247),(1515,968389382498762887),(1516,8486475169637500305608),(1517,9003105606939157643476),(1518,4169450592853186437152),(1519,13208413754460270772294),(1520,111611974123661),(1521,73450914556265487358607560),(1522,1040455772629491847),(1523,1558295503815794719),(1524,12618090910408166268950),(1525,1058466873409683661),(1526,1558295504352436253),(1527,9298276039463033012434),(1529,86441110967250403264249873),(1531,986403780672577675),(1533,1053937981860438159),(1534,98416425255046),(1535,1040450275608510671),(1536,118211594018951),(1538,190221619118106),(1539,50033685151776),(1540,279807092827397356973113868320),(1541,13208386729564038815782),(1542,3468267126628559306774),(1543,15975173135897138233376),(1544,1094495120404078731),(1545,911198831170329092483483123760),(1546,14020088509200169664563),(1547,9298240006267967611082),(1548,9298240006267967471818),(1549,9298212923639857995875),(1551,87420973490319),(1552,1058466322848104590),(1553,15637995687),(1555,940872213068901052623679529032),(1556,33853797224871843798024232),(1557,968361891486376071),(1559,8560118009301033877543),(1560,869298643810885777),(1562,13577366650333239771215),(1563,64983231202033828635074586),(1564,711653963477475462),(1565,516155),(1566,1292591923034972186),(1567,8523368657784717525126),(1568,103915929870504),(1571,13356005721448725102634),(1572,896344757853309730557782392874),(1573,37783396267791064087396383),(1574,139103053611165),(1576,792729752087707787),(1577,932356183070220359),(1578,1878069771875786859),(1580,14020088512500852465771),(1581,76171292811814381706494158),(1583,8929206035155875692742),(1584,37783101309056862575353898),(1585,15089792453708613804042),(1587,76171477315286115515269330),(1588,7121285486749087408273),(1589,1139544311555875029),(1590,1139544311555596466),(1591,1012735900909727103666564030482),(1592,6125797789633259066275666839552038),(1593,846779546028318867),(1594,116009685147786),(1595,1085496717980950733),(1596,8671005660219421343883),(1599,4612208487667115458592),(1600,13355924648408021327914),(1601,527418073891008798754985894024),(1602,1058449279075877039),(1603,8966104026352293486731),(1604,70124486732194071539032209),(1605,1058442681200779430),(1606,127008761258150),(1607,1139516821147566234),(1608,986391685037965469),(1609,1040450275608019079),(1610,1099011915513651410),(1611,15200409884801068564512),(1612,842271545871089778),(1613,1058449279075721355),(1614,118207768879242),(1615,623994928667413969166757707983),(1619,1135037413930393772),(1620,62871780364736984255660168),(1622,1094493471136538771),(1623,1657393389933232205),(1624,623994324019910590635405590667),(1626,118761684885527),(1627,139100906021032),(1628,968361341193699466),(1630,116008611340426),(1631,121510733349021),(1632,1040450275608092807),(1633,194072191795260),(1634,37782916783059432370339869),(1635,133055068405939),(1637,12323321316393806856271),(1638,1085496717980852429),(1639,136903761952921),(1640,96718677547956825963823136),(1641,11806479192865622065184),(1643,4280162592940142247998),(1644,7600770212331275804806),(1645,103366643605651),(1647,1094498968963342483),(1649,130306826453197),(1650,118211594469399),(1651,6862891406993494630427),(1652,1121529911972421813),(1653,53199119357155448965939336),(1654,569517707961641409315949715604),(1655,1044962122311327951),(1656,1058466323519676623),(1657,32342123337931203065126926),(1658,117658348617751),(1659,33851841631294956146851856),(1660,1058459725174284427),(1661,113809252556943),(1664,986399382491603098),(1665,114363102224523),(1666,76473708738656327737770163),(1667,1711436585998639164),(1669,932341891634348167),(1670,121510599155912),(1671,940872213216484013512457814088),(1672,1058460275534078091),(1673,1121529913046393045),(1674,1094495119531794579),(1675,136354006221005),(1676,1117020815256895700),(1677,1094495120403939478),(1679,1094477525197996179),(1680,623996742166846378499186073800),(1681,2150160748464547250445959834099739),(1682,940872213068905544127873450024),(1683,1630397080533745738),(1685,34155991750267354625736736),(1686,50179614501320403205255507223513284614),(1687,990912328840200339),(1688,1044962121035858055),(1689,1089990971155439762),(1690,1139544311555645621),(1691,1040449725315375251),(1692,9150666051479267909830),(1693,299615645129850378162666930208),(1694,508963937799503904),(1695,73450914497709894297575559),(1696,87971601793159),(1697,13577348635934461657136),(1699,8966104026902922125513),(1701,16174530623),(1702,5111707026057354508643886771110033),(1703,106114953126033),(1705,118761685672083),(1706,792729753027199111),(1707,1117024664621359281),(1709,98967926202513),(1710,1878069772211347516),(1711,36271648864101102483046444),(1712,1094495670428459155),(1713,1085494518957334697),(1715,1585329197348552721),(1716,74962367014719950362837190),(1717,68613440138143526198296711),(1718,74962256293718159898493070),(1719,842259452384067718),(1720,968361341394993287),(1722,193530691239968),(1723,96768164479022),(1724,747675611052908593),(1725,56825306493165181198278795),(1726,846779546229514387),(1727,1040445877024596103),(1728,423386197889646617),(1729,1914089222441812010),(1730,932341891634380939),(1731,120410953375858),(1732,70729798237268071574225031),(1733,1040450275608486038),(1734,1058466322915647623),(1735,1085496717511073962),(1736,1085496714557874315),(1737,1062978720179503218),(1738,8966135553199758000274),(1739,911198831170329092485899042863),(1741,1974336),(1742,936862535503691847),(1743,792727003308638254),(1744,96718529974004235079254033),(1745,842268248410013742),(1747,932341341542989959),(1748,102816485367922),(1749,842269349196734606),(1750,708130115142863273691581767702),(1751,50033685176382),(1752,34155622684767196247613472),(1753,16980295769),(1754,23878683284360327426474001),(1755,9298239962829606625341),(1756,8043492070650799079567),(1758,127008761061545),(1759,15089999668772650590265),(1760,28413114347620815381717014),(1763,1094478076094881946),(1764,129660651740331165289259022),(1765,981871590655615111),(1766,102260688543771),(1767,37783396492988639521243168),(1768,8855491110951476633678),(1773,6369300612288459074867893543829551),(1774,1080969473886650401),(1775,864793393237540897),(1776,86871619674145),(1777,106394622792125097779642400),(1779,86871620321313),(1780,9298240005716868702286),(1781,114857251103395488465535036),(1782,623995230898868868974619549850),(1783,4169387547407145222176),(1784,8523418197380820164758),(1785,1094495670428688586),(1786,23623639120),(1787,968387729405649031),(1788,47524322875161557932398246693529968662),(1789,1117012018358452376),(1790,74962256302714915336290446),(1791,1058470170803527819),(1793,8523373161384681005198),(1794,66498041368780108440174737),(1795,12987016786332369543185),(1796,1058466873409659027),(1797,13577366650333239312401),(1798,708167594684214036332414230550),(1799,4612208498113751269438),(1800,7121285486749087408281),(1801,113259361591311),(1802,1080972771884908625),(1803,13208765039629923311714),(1804,986399382491603083),(1805,846779545021571229),(1806,463043377573595008880301309966),(1807,56825306493165181198278796),(1808,1139531116342124698),(1809,1035933478015516705),(1810,62871558931738411075223692),(1811,1085484072322023622),(1812,34456304550111119189278738),(1813,133605830647955),(1814,83572547919905),(1818,6899915548466227757198),(1819,842270998598467723),(1820,936862535571259531),(1821,8634067138824709456011),(1822,96768432914478),(1823,990912328974688403),(1824,8966158070098450620623),(1825,279807396055062016701030105128),(1826,70730683838633239379574991),(1827,986391685037818015),(1828,14020606428656486064157),(1829,73450766923757856256327884),(1830,13356005721448724906026),(1831,8486344543253510054022),(1832,1058470171273437386),(1834,70730204155700334245167134),(1835,1558295504352665631),(1839,1053947873034772511),(1840,981890282486972449),(1841,927847086018904097),(1842,981890281547448353),(1846,1860045476083654682),(1847,114852565058373784709718043),(1849,1053947876122378273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573208 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd400685990e75 0xa14149845514f6 0x20cc21a8431169e 0xda40a287a3156e) (w 0x27a4322825f0db2 0x191402a825f0116 0x30f448846d992f2 0x1b8e3e987df0446)) (q (w 0x26644d0863f1215 0x7a4000856e8c7f 0x88a3a2c6450182 0x2bb23c0c7d3187a) (w 0x35045a8878f94e2 0x15dc2f1482f8392 0x1f4c26d87230a66 0x22562fa8b308bc7))) (q (q (w 0x6cc2f189d10a06 0x2343f881530446 0x19742f484b30a92 0x2dec50c879b11f6) (w 0x1f4c058871f0b8a 0x23c04882e48a07 0x4340128a708bc7 0x190428c80130212)) (q (w 0xdb42f1820d0b86 0x101c1ff84010712 0x25f43c081a71896 0x1982009c9610162) (w 0x222c30b852f0b4a 0x1fbc4f680e7011a 0x260a2d2c7d30fd6 0x1efc4ba89490026)))) (q (q (q (w 0x97c02a8745105e 0x26144b986450db2 0x38b2009c9790f46 0x178e417823102ce) (w 0x1d16499882f1cc5 0x59c26d86bd04b1 0x178c11889a11216 0x4c3a281c9105e)) (q (w 0x27a432280550db2 0x4c060897112c2 0x20bc73242598db2 0x4c12c898d1cc2) (w 0x191406080550db2 0x261c53387228027 0x355202ac9891322 0x20cc33380cd06c6))) (q (q (w 0x22e0e4808b0406 0x15bc1c4836d07a5 0x101c1ff88330cce 0x297c61b8c4b034e) (w 0x26d44cc89b3129e 0xe7a066c7d303d2 0x15bc2c2826b06d2 0x22c06681e90b8a)) (q (w 0x15dc060864500aa 0x4c33988d517de 0x191402a808b1a96 0x23540608bef0aee) (w 0x252a02ac0130ce6 0x3364c3824d04ba 0x96672a87231cbd 0x33404589331a96))))) (q (q (q (q (w 0x15dc32280c100aa 0x4c33988d517de 0x26240dd899080ab 0x23cc2c289748117) (w 0x2682066c1c911b2 0x25d417187230a06 0x19cc5f785771caa 0x15dc06687bf12c2)) (q (w 0x25d2066c67317de 0x6ee2bb88f30c56 0x3340dd82591265 0x2f04073861b034e) (w 0x15dc02a808b11b2 0x1bf432280c117de 0x1f4c009867311aa 0x72447940138f46))) (q (q (w 0x4e009897880ab 0x22e21682631c35 0x30d2009c7a70025 0x2aac45f88e308a2) (w 0x153436988b11316 0x330413b40cd8fa6 0x2c7c0de41bb8392 0x35bc41942599106)) (q (w 0x22bc4be425d9176 0xff413bc2c104c7 0x1ea2171c5770e6a 0x15344e7439f8026) (w 0x15cc22c8b3888a3 0x22c44c58aab117e 0x39b445f44598a9a 0xd3c1658b3900ca)))) (q (q (q (w 0x1b04337889d1016 0x107420c84591726 0x136c09f86d30a9a 0x26444cb89871326) (w 0xd3e18a86791312 0x33040dd820304b9 0x169411241bb995a 0xcdc006809d021e)) (q (w 0x6fc4898361101a 0x17143a387d312b2 0x38d43be45038e3e 0x8943c3809d0e7e) (w 0x225c4468a4b159a 0x274c4ab89cf0ae6 0x140e3e9850309b6 0x15be1ed804d0349))) (q (q (w 0x10d414289e90a05 0x9743458685080e 0x17845e785dd02a6 0x2cba281c1bb19d2) (w 0x7ec168877b0d5e 0xffc1fe84a314de 0x1616397873504ba 0x231435786a10019)) (q (w 0x10d4202828505b6 0x1cd42c282010862 0x2a1428145858b32 0xd3c2c281bb12ea) (w 0x128c53741bb8e3e 0x31e0e480c68a07 0xd8404e8a830029 0x11540b78b6d00fe)))))) (q (q (q (q (q (w 0xfd40638201050a 0x140c12e800d086a 0x148439d838d12ea 0x182c30187750ef2) (w 0xd3c2c28ce90376 0x374435f40158e3e 0x282063c9b5135e 0xa4c57041bb8dc6)) (q (w 0x128c14b86968b0b 0x10d453182848b4b 0x541f885a504ba 0x13dc060871f069e) (w 0x56322839f0026 0xd0c2a6845908cd 0x261c4c98961037a 0xd3e4c48991132e))) (q (q (w 0xff420081d114e1 0x29c4a8891288b3 0x118441a8a090646 0x2d4411c85230aa2) (w 0xef41ed823b029e 0x2b7403787310efa 0xa1466d82e503a2 0x23644b085e119d2)) (q (w 0x35f400640a78582 0x116405382d714e2 0x17743428975179e 0x191400a8669069e) (w 0x29e1cf80c10026 0x222c4c58c8112f9 0x53c16082390cc2 0x19a400681d10802)))) (q (q (q (w 0xe2a22cc7d30bd2 0x114222cc459039a 0x1f4c299853109b6 0x11440e1832288a3) (w 0x33a422c89748387 0x116630185210c16 0x4144f488c30375 0x6ee0f481a703ea)) (q (w 0x257c4ab81bd12b1 0x222c525898b1b5a 0x53c11c8661112e 0x9c4b089750376) (w 0x179c46c815302da 0x116400484a31802 0x182c30189e10a42 0xd3c67480a70bd2))) (q (q (w 0x19141cf80150cd2 0x29e3e980c10026 0x100c160826312e9 0x2820ddc669156e) (w 0x27a44618a4b0446 0x7d430d8105110e 0xffc3e981e9034e 0x324c3fd802712ea)) (q (w 0x6f646c89611982 0x2ae44458b6d0cc1 0x1f4c0d381c90c36 0x98c13b840284c7) (w 0x6f42f4860b12ea 0x190428c85210376 0x29c2bb85b50e6a 0xe7c00a8669069e))))) (q (q (q (q (w 0x29e06080130c8a 0x96c1188b510f85 0x27e454185a71266 0x37ac1a188ef08ce) (w 0x26644d789b112ce 0x1f244d141bb936a 0x222c22d8a911342 0x1144435803f13f2)) (q (w 0x17743be847f077a 0x101429187350e62 0x3404e8bfb16a2 0x6f64b08cad0466) (w 0x8ec3a1800b15d9 0x148c4618a3084b7 0x1d445783751342 0x190420285190582))) (q (q (w 0x16642da8735001a 0x3041a7825b0aee 0x98e3348b6d12c2 0x27a44618e1d0c7d) (w 0x694398804d0a46 0x6f413183db0efa 0x6ec35788d912c2 0x6ee33480c1069e)) (q (w 0x197c445803f161d 0x3404e8b511506 0x6f63e987c10466 0x1cfc6408c7f13a5) (w 0x262c202873b0582 0x98e3e986611116 0x179c04e847f08a1 0x29c41fa816f00fe)))) (q (q (q (w 0xfc2038263071a 0x98e3e986611116 0x136c4d085a7139d 0x27e4131857706ae) (w 0x6f45b68661112e 0x6f63e984070cd2 0x98e4d385a713ad 0x17a430581bd12e9)) (q (w 0x80420384f70376 0x258410182090416 0x29c21a8431050a 0x4c3228669069e) (w 0x6ee00a839f0182 0x6ec25182950d29 0x10c421a82850d5e 0x304334834f014e))) (q (q (w 0x54322839f0026 0x377c30581da814f 0x1b4c59c8bdd117e 0x258426d83430a9a) (w 0x26444cb89871326 0xef461741bb9312 0x27e43d88461063e 0x1abc5418df5112e)) (q (w 0xb0416b8551050a 0xddc291805114e2 0x9841ff84010472 0x25840e48055070a) (w 0x1ccc157877c80a3 0x2820dec6af0476 0x54c29189e9107e 0xab415885e116d6))))))) (q (q (q (q (q (q (w 0x1df43478733050e 0xa1435781bd07b6 0x1004538807505ae 0x7a455b838b07fe) (w 0xd0c69e40a187e2 0xfc402880a083b7 0x23644b081bb12ea 0x128c28786968143)) (q (w 0x18fa050c0a1000e 0x8ee3e986631502 0x377473987c9134d 0x148c541823b1c5a) (w 0x2fec2028a7116a2 0x1564b080550466 0x244c48887c9122d 0xb0403a8db506ea))) (q (q (w 0x6f42b780da8477 0x1fe005840500fe 0xdd42a889e90475 0xa1403f82c100ea) (w 0x23644b083f10f1e 0x10d420388d900aa 0x143c357869280ab 0x15400384a3050a)) (q (w 0x80410484350406 0x148428c89750142 0x1e3a02ac1bb07e2 0xbec400407f956e) (w 0x25445ee85a7073a 0x332c4d040a18686 0x31c414380a10d26 0x1ec401f897f0a9a)))) (q (q (q (w 0x198444b888b13f2 0x8e4142829f0d5e 0x10040a782c105ae 0x19e403f8ab70016) (w 0x23644b0897507e2 0x1443e9860b0bd2 0x1461f888d912ea 0x2db43308abb0599)) (q (w 0x17a44ba81a70392 0x45419140a18fa6 0x148c11b82c1013a 0x8e4130816d0802) (w 0x2c458741158fa6 0x25fc3e9854d1292 0x454330888b007e 0x25d4050814f0472))) (q (q (w 0x14400488d912c2 0x182c2f483f10a42 0x1e1c54840518fa6 0x203c4098acd1556) (w 0x1cfc3498287064a 0xa1439b85230d5e 0x2742ec834b16a2 0xfc411982310f1e)) (q (w 0x2ccc4d040a192c2 0x2b34131897f0b4e 0x198444b888d13f2 0x23644b080a116da) (w 0x2863e9860b0bd2 0xa1435782950d25 0x10d410180a10946 0x15402884070402))))) (q (q (q (q (w 0x235432081bb07e2 0xe7c5da8015014e 0x4c27b86450182 0x15c165401592f2) (w 0x22742cc880b001a 0xbb446a8bef0b4a 0x2e4c36086690cde 0x136c369813f019a)) (q (w 0x26444cb8993132a 0xc5433c871f1312 0xffc39a8c0080a3 0x2cf415e847103ea) (w 0x169434a86b906be 0x10b412e84a3052e 0x230c0e1405180a2 0x11fc708833b06de))) (q (q (w 0xb0412d85dd07ae 0x27dc4b0842d0802 0x230c23f81c280ab 0x61c19d836f0bce) (w 0x9b41eb820d1c22 0x25d402a85bb0c26 0x100416083ff0e6a 0x1564fb8961085a)) (q (w 0x3842050c2390ecd 0xe2c0a783d71b7a 0xe2403f840100de 0x29e2168ab707fe) (w 0x29c13686130141 0x1bc02a88d512ea 0x22c55b807f0802 0x100416b8285085a)))) (q (q (q (w 0x2adc1ff838900fe 0x2ed40288971085a 0x191400a80c10026 0x1d9c0828de680a3) (w 0x1fec28c8169004e 0x1565da8b4d1926 0x184c0b482e30bcd 0x7d40ff80550b76)) (q (w 0x19a44ba84a3176a 0x16ec0b4861280ab 0x28d2037cbcf0bce 0x2ed4251842d00aa) (w 0xffc39a8a3480ab 0x3044b8842d00aa 0x22c5da84a300de 0x4c00a864512e2))) (q (q (w 0x1464bc80510182 0x14202ac24b037d 0x30d200ac0150f4a 0x1a6c30b8883128e) (w 0x264c4ca898f09b6 0x1f4c4c48991132e 0x1fe0e48d7080a3 0x3842050c1c91629)) (q (w 0x23d44ba40a787ae 0x1441cf808b02ee 0x15dc00986450182 0x5433988d517de) (w 0x2a14391405192f2 0x25fc62a888c8183 0x2f6439f85e90cc2 0x25f406085770e6e)))))) (q (q (q (q (q (w 0x19cc00089e9130a 0x545da89750fa6 0x25e402887a50026 0xcec2038a268027) (w 0x144c001401588ba 0x16ec5ec40518a3e 0x14432080c18b6a 0x97c0098bb518b6)) (q (w 0x4564f4845c819b 0x4541de804b0641 0x10c41018973050a 0x1fec1ff807f080e) (w 0x1cd430d800d034e 0x39c5ec85770b32 0x1f4c50b88351782 0x17a46d789728097))) (q (q (w 0x1b3436482e10096 0x190428f85130de2 0x2ed412f86450182 0x4c62d80cd11b2) (w 0x66a08ac7a70097 0x184c53b802b0bb2 0x15dc5ec873b00de 0x7d40fd8ab70c36)) (q (w 0x30421683ff034e 0x230c191413f8fa6 0x9b405381050676 0x300403786130056) (w 0xb0439a828517b2 0x22c69086f10d9a 0x148428f85190182 0x326c53883890a26)))) (q (q (q (w 0x39c408813f085a 0x27dc4b08bc10f36 0x30432087d30116 0x4c62d8115176a) (w 0x334322825f0096 0x341018cda8097 0x72403f8233046e 0x2d44716887480df)) (q (w 0x8c4119816d001a 0x17a42008d1f0406 0x15ca045c7d30392 0x1f0465c40cd8472) (w 0x204c55580cd0462 0xb84037809d0646 0x25841a1808b0582 0x23644bf89730392))) (q (q (w 0x22e05887d480df 0x93470e81a714a9 0x25fc1a189490162 0x1fec03f897312ea) (w 0x2f642cc8735001a 0xb8416088d912c2 0x22c2b9407f8fa6 0x25cc1a18de11292)) (q (w 0x182c4ba806f12fe 0xb0446c896100fe 0x1443d186c90d9a 0x147c025864504be) (w 0x316c06086410a26 0x12c3d28bb50026 0x2e6c115401392f2 0x25fc2b9888b1572))))) (q (q (q (q (w 0x25f44b982550f3e 0x4c4bc8975126a 0x1be2d780128097 0x25ec4bf869b03b5) (w 0x118203fc9751306 0x14b403f4015802a 0x190c02889610f3e 0x4c03786a70182)) (q (w 0x12e4b9825f0096 0x26da028c24d12b9 0x2862037c2391c36 0x1e7c4ba897f0a9a) (w 0x10e403787d30026 0x25cc009804b04be 0x2a14050825c80df 0x12c21c806f11b2))) (q (q (w 0x287a025c25f0026 0x1e84025406f8fa6 0x4e009879d0026 0x1f4c26d885f0c2d) (w 0x1fe3e98a0c8097 0x892045c7d30441 0x1f4c2e540a18fa6 0x3363e986648183)) (q (w 0x88a08ac7d30cc1 0x1f4c113413f8fa6 0x61e3e9861a829f 0x198a0ddc7d30c2d) (w 0x1f4c32f41bd8fa6 0x70e3e985d0837f 0x173a0e4c7d30ba5 0x1f4c30f41db8fa6)))) (q (q (q (w 0x8863e985cc83f7 0x14ba111c7d314d9 0x1f4c29842258fa6 0x8ce3e98532844f) (w 0x1fca11bc7d313dd 0x1f4c5bd423b8fa6 0x97e3e9864684b7 0x2e8a131c7d316f1)) (q (w 0x1f4c50b42778fa6 0xaf63e98a1c855f 0x1eda166c7d30ff9 0x1f4c5e042d78fa6) (w 0xd2e3e988fa85c7 0x31ba1a7c7d30f35 0x1f4c5e443758fa6 0xe163e98c0c86ef))) (q (q (w 0x226a1c4c7d31989 0x1f4c222439f8fa6 0x11663e98a22888b 0x28aa22dc7d314d1) (w 0x1f4c66b44678fa6 0x14b63e98a1889ef 0x2f12297c7d3145d 0x1f4c4ad45318fa6)) (q (w 0x15463e98a1a8a67 0x31822b7c7d313c5 0x1f4c44445af8fa6 0x17363e985de8b97) (w 0x20c22e7c7d31085 0x1f4c2e345d18fa6 0x174e3e9861c8b8f 0x378a2efc7d312c9)))))))) (q (q (q (q (q (q (q (w 0x1f4c3ec45e38fa6 0x186e3e98d808c2f 0x295230ec7d31b61 0x1f4c707461f8fa6) (w 0x18fe3e98e0c8c57 0x2b92320c7d31bf1 0x1f4c69546438fa6 0x191e3e98dce8c8b)) (q (w 0x37ba32fc7d318fd 0x1f4c69d46618fa6 0x19963e98a3e8cc7 0x3702337c7d31525) (w 0x1f4c6d646a78fa6 0x1af63e98e068d73 0xd2a1abc7d306ad 0x22141a546d99b92))) (q (q (w 0xa6e017829a8dc7 0x2522378c87b0385 0xd9c4b0472f8142 0xccc088833486cf) (w 0x22c5ca8ce68223 0x1d0e05280a08e63 0x1d1616e84850d9d 0x1e1a2c3c02d0b0d)) (q (w 0x26fc1134747883e 0x1dee047820e8ecf 0x17f62fb85fd1099 0xccc55782d50ced) (w 0x150a3cdc35b028a 0x222c0de47b78172 0x6f23e0c5530f7f 0x14442b647c38a92)))) (q (q (q (w 0x1f260d5813e8adb 0x19400f82a10dbd 0x4fc19283230232 0xe7452587b10142) (w 0x1f4e04081bc8dbf 0x27e423086df08bd 0x5fc089808a8dbf 0x2aac0df411382aa)) (q (w 0x11c23eac5ef0696 0x27840d247d98fd2 0x278408647f3841e 0x7fc08247fd833a) (w 0x200607e821683ff 0xb8a406ca4b0599 0x2c628480f959a 0x23c0e3820e9027))) (q (q (w 0x1876223861c838f 0x15340668081044d 0x20be20f85a68103 0x452118c2670461) (w 0x12fc5b142678bfe 0x239430d44c5898a 0x23941a289ea9063 0x369c41043458432)) (q (w 0x16c62d885449043 0x20ce0f081311565 0x2cca12cc2591735 0x1ddc39d483f880e) (w 0x217e2bf806e9087 0x274243ac57f03f5 0xd8c4b048838cd6 0x223644081fa9113))))) (q (q (q (q (w 0x226e4358a4b027d 0x27c244ec33312c1 0xc844b948af9582 0x25ec335897c9163) (w 0x230e52789609177 0x2fca236c46d12c1 0x892462c2250276 0x22340b8489b9136)) (q (w 0xabc64b48d98372 0x23ae051813e91cb 0x2632479c57f030d 0x69231fc63f0e62) (w 0x251c1a741498292 0x23944a3876a8e63 0x91432d476b869e 0x72643d81c88cb7))) (q (q (w 0x1c8a395c72b05c5 0x303c16647238afe 0x23ee277863091eb 0x33202ac4db00a9) (w 0x222c3b984610e0a 0x1fb44f689ff106a 0x1fb60a3820e8e0b 0x33a2484c42d0801)) (q (w 0xd64513490d966a 0xd3a215c2d10856 0xabc5e3491f963e 0xa6c19949238da6) (w 0x1394258429b866a 0xcce52085410a86 0x52493c55b0379 0x1534066492d85ba)))) (q (q (q (w 0x24fe14b8da6925f 0x1b9a4a1c3531c15 0xa9c61446e785ba 0x4f609e854292a3) (w 0x16d431181350b39 0x15fc26d81fa8b3b 0x188e4bc897512fa 0x21323c4c80f0f11)) (q (w 0x23124adc5eb0bda 0xf44c148c5814a 0x33c0198bfc807b 0xbcc4a84963949e) (w 0x2596378834a92a3 0x4417983a315e1 0x1184089817f054a 0x1e22008c0a10302))) (q (q (w 0x1d042984113881e 0xd1c1a6863c82ff 0x3020c0c45f08ba 0x12fc68642a596ee) (w 0x11721a6c5410a86 0x2a1417140118022 0x1e2643d834a8747 0x25e248fc91f0d85)) (q (w 0xd0c18f417382e6 0x25b61b1845492cf 0x2582336c4ef0cd9 0xab452749898672) (w 0x26219ac2dd066a 0x31405b84550cea 0x2de19a82dd06c2 0x2d0a4c6c1331b71)))))) (q (q (q (q (q (w 0x13360cd819f099a 0x36e2b48b0101b5 0x7fa4d5ca150115 0x40440041f583ea) (w 0x2006058823283ff 0x18c24d8c2710219 0x1e1a4dfc62f15fa 0x257a433c45f10ce)) (q (w 0x255c4a78959186a 0x270e2f888fe929f 0x2e424e2c3431671 0x111c4b949e38a2e) (w 0x1bc44f7c34b13d7 0x268c6db845e8de3 0x275c1a189a693e7 0x1ae409d880093ef))) (q (q (w 0x15b6263856c8277 0x282502c2dd0d95 0x1f244af4a09942a 0x5c2506c997128a) (w 0x1b4c4d04a15901a 0x1c3438389f70686 0xd6e1ad896093ef 0x12d638484b51abd)) (q (w 0x2602504c09d1411 0x4045d44a179a3e 0x1e840bb41019026 0x286e10c8a19950a) (w 0x14442a14a1d8456 0x305472b4a1f8a8a 0x39c56683ed1443 0x5c40dc87eb157e)))) (q (q (q (w 0x288e062854282e3 0x2b22515c3f91405 0xc1437b8a2f8506 0x127c2728544860b) (w 0x17bc08a46f781a2 0x11e42c484f89463 0x16546f88672946b 0xf5c2384a3f8d46)) (q (w 0x10e46484a5586de 0x297e6a5897e94b3 0x1cda439c00b10e5 0xb6437547518ea2) (w 0x29561388a548dd7 0x71a35cc44f0d71 0x112432d41c784c2 0x196e61d87c884c3))) (q (q (w 0x13721e7c3cf1c75 0x2c41944dd88ee 0x111e22389668f93 0x187a241c4831409) (w 0x113c320461f889e 0x1a9e61d86a68c83 0x44a3efc24b0fbd 0xc1437941139876)) (q (w 0x171e61d85c6860b 0x160a379c2191061 0x112436f4583889e 0x20c60058a0a8dbf) (w 0x312a379c2470de5 0x182c20d44498892 0x259e18786f89067 0x76a505c0d11aa9))))) (q (q (q (q (w 0x78c71b4a659586 0xae40688dfc94cf 0x29a62508a6f0752 0xbba536c79307fd) (w 0x290426c4a7593c2 0x1c16382808a89b3 0x12740038e030a1d 0x29de3fc87d110b6)) (q (w 0xe2230cc4130c31 0x1dc2c64a7b8da6 0x99c4ae4a7f80e6 0x61c440813e84cf) (w 0xc3618682109103 0x6840cf827100a5 0xbf415c84548343 0x25766d5896085fb))) (q (q (w 0xa6a4fbc9f712fd 0xe3439e42d585aa 0x2c06b473d8b32 0x26f44e44a818012) (w 0x2a2e2a7852c937b 0x4fa028c0511349 0x2aac1a54a8d8fe2 0xd4c48145e38bc6)) (q (w 0x2a4e4a68a9192b2 0x2be254ac3530b99 0x58c09c4a9984ea 0x24dc20f89969537) (w 0x208419c443f887e 0x1c242a68de89043 0x21bc31849378e1a 0xf0c1e5486f8c5e)))) (q (q (q (w 0x38621e1c5f90c02 0xd8c15f43cb89e2 0x4cc53e45f98526 0x268c2a689988c03) (w 0x2a7627a8c8694fb 0x2a8e0608b5712f5 0x2d1217ac4b305e9 0x2a962488b011c72)) (q (w 0x17a42f7841b12ed 0x2a4654885cc954f 0x24d448388df12f9 0x350c4d248df92fe) (w 0x193a4cfc9a3133e 0x19ac5ef464f8dc6 0xecc0ce46e3890e 0x26341fe43b38346))) (q (q (w 0x5ec4b0498d8802 0xd2c3f88870955f 0x115622a896090e3 0x258255ecdcd12f1) (w 0x32144b04abf967a 0x2a14548894c9593 0x169e2d3897e9523 0x30fa569c33512c1)) (q (w 0x28dc177854300ee 0x2b8659b801295bb 0x1a02572c0091621 0x38aa340c2a90542) (w 0x18142f04ae78ce2 0x143c6464af18b16 0x2bce338849714c2 0x2be64c8866b131d))))))) (q (q (q (q (q (q (w 0xfba57ec5ef08b1 0x3444b04b05960e 0x2c3e2ca8c00960f 0x371a538ca71019d) (w 0x10a41b84b118852 0x2c5627981a886e3 0x34e258bcc3f093a 0x11f2346c68d0ef2)) (q (w 0x8ba0cac19514c2 0x258205dc0bb02ca 0x1cc4386416587d6 0xbec28384de8e63) (w 0x28c36f44df8a0a 0x16cc0ce43418682 0x255c130892a8a0f 0x15fc45342619372))) (q (q (w 0x25622d9c72d0e52 0x1b22453c9130146 0xb32489cbe10622 0x21ec0ed492b8682) (w 0x230601688c09373 0x254189851f0425 0x242c12f89a2812b 0x141e2dc85068627)) (q (w 0x23ea322c3430c89 0x393a597c131025a 0x1c72598c0070196 0x258228fc5190a3e) (w 0x1c0c0894b35817a 0x2582089c4450a5a 0xeac0bd47039026 0xd0c472417b819e)))) (q (q (q (w 0x2d0e1408b468757 0x114c4f5876b08b1 0x1c5c3474b478686 0x2d3614b885b066e) (w 0x35b20a1c143179d 0x34925a9c85b052e 0x5fa5abc3c1078e 0xabc44581bf0dfe)) (q (w 0x120e24188b88dff 0x2264ac80891299 0x16a41d38b4f0801 0x1cea2d4c5950c5a) (w 0x8c25a7cb25169e 0xd4c4d0423182ce 0x1c6409e4b5f9222 0x4f624e8cef0fa2))) (q (q (w 0x1fe4516803305e1 0x287c23e47198fa2 0x39145308d0c945b 0x4c24e853d15ba) (w 0x2c044f08e4094c3 0x276a530c01314c2 0x28b25b5c88b007e 0x2aec0dd4a2d893a)) (q (w 0x2ffc2c58a2c9577 0x1a1409785e6945b 0x120a39bc7370e76 0x11a4644448385ba) (w 0x1cee0ea8b7c88d3 0xd423a5c66d0e95 0x17f412d43518c76 0x2de61a58aab0f86))))) (q (q (q (q (w 0xf1619f83c511c9 0x6cc1c2811d03f5 0x8920fdc34b110a 0x1f4e31884d30fa6) (w 0xbd25bdc4d31809 0x14b447a82f58fca 0x29423f2c34b04b6 0xb452745098a12)) (q (w 0x15342964a518066 0xeee1ea83ba9707 0xeea5c6c2dd1739 0x1f42d843bb8296) (w 0xe9410f4b918a8a 0x1dbc17984b30bea 0xb5c4ff845d0c86 0x96a10fc2af106a))) (q (q (w 0x155413e884b0bea 0x1146d083470ab2 0x150a179c2af106a 0x321a3c3371846) (w 0x156665f85970b7e 0xab615c82ad0d29 0x53a2dfc2970d21 0x17cc3784b998372)) (q (w 0xb0441f84008be7 0x1cb235fc6d30d7e 0x1eac422837f0afa 0x1b943a788b5116e) (w 0x7417b82a70e02 0xc9c2e884af00c6 0x228c16687b11816 0x141417188cb069e)))) (q (q (q (w 0x341a153c66b123e 0xcb44b041eb83d6 0x1cfc2ca8652865b 0x1f1c15e82631302) (w 0x14ca1bfc40f059a 0x1d044914505882a 0x165623c8aa48afb 0x29605287670e85)) (q (w 0x2602329cab11301 0x12dc4c046a38d46 0x1b9645d8728896f 0x186e1c2861b1235) (w 0xf72378c47f104d 0x16f457747018762 0xcd456c82848e9f 0xd2a3b3c2dd01da))) (q (q (w 0x2b944c0483f951a 0xe2c3c68aee908b 0xe34715873911b6 0x33e0678960871b) (w 0x22241fc0b1107d 0x257c481894b04ae 0x1fd2044c91b129a 0x91447f47f585ee)) (q (w 0x92448d42459206 0xfb2122c24504ae 0x14c2124c1b9081e 0x1d6c64a42578db6) (w 0xd74645475b98ce 0x1d563aa8980916b 0x26023acc7591301 0x19c44c047398e72)))))) (q (q (q (q (q (w 0x19de38f86768ce3 0xe4239ac7351301 0x1c7c2d043918e3e 0x1d5e3ab89808b43) (w 0x26022c5c58b1301 0x164c4c0458f8b1e 0x167e38f859e8b27 0x26022cdc59b1301)) (q (w 0x1ccc4c045998b32 0x22de59b89808e67 0x19d247fc71f164d 0x2d744c046758e3e) (w 0x2a365f789809297 0x2602552c71f18bd 0x23544c04ab198d6 0x236e46d898091ab))) (q (q (w 0x260256ccd131301 0x2f6c4c04a07940e 0x2c9e68a898095cb 0x260259bcd691301) (w 0x1c7c64f4b5d9a8e 0x1b8637089809737 0x26021d7c3af1301 0x1c7c32b43f187e2)) (q (w 0x1d7e38f875e8caf 0x1e521d0c3a11301 0x1c7c55047958e3e 0xe2e1c589809543) (w 0x26021f1c3e31301 0x2f8c4c04b7f96fe 0x106e20d89809747 0x26021d3c3a71301)))) (q (q (q (w 0x33a44c04ba598da 0x2ee66088980976b 0x26025decd3f1301 0x2cac4c0456f8ade) (w 0x12f625e89809657 0x26025dfcd1b1301 0x337c4c04bc19a6a 0x21ce4398980978b)) (q (w 0x2602260c4c11301 0x38c4c04bc79b2a 0x2f266b0898081c7 0x2602594c71f1651) (w 0x37b44c04bd1992a 0x161e38f858697b3 0x2602418c8311301 0x4c4c04bdb9c56))) (q (q (w 0x97612e89808027 0x26025eecdf31301 0x392c4c046678cce 0x1e3e3c7898097c3) (w 0x22ba27dc71f09f5 0x1c7c4f848af8e3e 0x210e421898093e3 0x1e6a3a8c7511301)) (q (w 0x24344c0479b8e3e 0x2de38f80b6921b 0xc12519c71f1465 0x1c7c5a543058e3e) (w 0x2f8e38f8d329697 0x260251fca3f1301 0x1c7c51748339066 0x1d4e3a98980945f))))) (q (q (q (q (w 0x2602437c71f10dd 0x2a9c4c04ae195c2 0x2a7654e8980954f 0x260239ec73d1301) (w 0x2bcc4c04a6194c2 0x2c46588898095e7 0x26021b8c3711301 0x1cdc4c04ae795ce)) (q (w 0x6560ca89808e6f 0x26025a7cb4f1301 0x29c44c04a2d945a 0x2d665ac898094e3) (w 0x331a578caf11301 0x50c4c0471f8e3e 0x16a62d489808287 0x2602587cb0f1301))) (q (q (w 0x1d6c4c0438d871a 0x2ae40c389788eb7 0x260639a83fc830f 0x10025f7c66b1901) (w 0x193a5f8c38b150e 0x361c559464f943a 0x2fd62f4877c97e7 0x2662077c0ef12e5)) (q (w 0xc844724a8b9516 0xd3c3358d8297f3 0x30062f789c697f7 0x300e4ac8a290e15) (w 0x1c2a605c69b1815 0x15345db44b5896a 0x303e2f4825a981b 0x96a608c2410455)))) (q (q (q (w 0x28746074c1584a2 0x44a4823f183b 0x2b7c118423f926a 0x24744b989071856) (w 0x94412a82531292 0x24d460e82390482 0x94612a825a8463 0x3052129c4771bf5)) (q (w 0x2b7e49a8a1d0bd2 0x182c4c185050255 0x8fc4b98adf123a 0x287449a823112e2) (w 0x1e8412889728463 0x8fe2f48a1d126a 0x63a128c7a112e5 0x24d42f4825b04aa))) (q (q (w 0x391c4bc4255943a 0x217c4b88949080e 0x8e412081eb0a66 0x24d42f4825b0a0a) (w 0x8fc4c282af11c6 0x260c1188977143a 0x1e245f441eb84aa 0x2474123825a8463)) (q (w 0x1c7211fc0170bd2 0x1db44bf833b0d32 0x108c2be824d0b9a 0x10e4216898512e6) (w 0x25f410988d7080e 0x13ac28a8517055e 0x18e468089830a22 0x17a447b86090c16))))))))) (q (q (q (q (q (q (q (q (w 0x8fc0f581d5002e 0x144600b8c0e84ab 0x108c4bf86ff0ed9 0x25cc3d089850f4e) (w 0x14564c18511049a 0x5c15788d70bd2 0x167c28b87ec8dff 0x18345b986391a02)) (q (w 0x95437f8ccf0c1e 0x8fe0f581d5047e 0x96a12ac06310e9 0xd2c43d88850436) (w 0x25e44a485e912ee 0xabc46b85148c1b 0x5c2f4860d0c16 0x91c60345159292))) (q (q (w 0x8fc4bc8515123a 0x8fe4a480170bd2 0x14440c7c24d031d 0x10441e645119292) (w 0x14cc3b682a90826 0x260c2f4842304c6 0x182410d897684c7 0x261431d8c4d12f2)) (q (w 0x91c126891d04c6 0x96c46b887b110a 0x17a428882af0696 0x25c44a4801703d6) (w 0x98c09541eb847e 0x235c2f4825b048e 0x4ae4b98017055e 0x5c095824d181d)))) (q (q (q (w 0x4ae11f89711292 0x2cb211fc2470455 0x91e1178105011e 0x4131c9b704a1) (w 0x104660889348553 0x144623d85c30999 0x150c4b8891512e9 0x353c25f897f1622)) (q (w 0x7ac4b9847d06e6 0x6944db85e90b76 0x42c0fa8207048e 0x8e420881050126) (w 0x2304478897483eb 0x25fc21e8e051046 0x26dc4b9837306de 0x66c2f488f7165a))) (q (q (w 0x104411c8017034a 0x353c12389e8840f 0x7d4103814b03ee 0x4140858093011e) (w 0x26da0fac4110472 0x11c400689730176 0x8e410281f7028e 0x260a102c411011e)) (q (w 0x23dc66789770faa 0x8e400b8205034a 0x3f607e851d0a8e 0x25cc4db81c71659) (w 0x66c4f081ff1862 0x71e2088239034a 0x353c0ffc7e312e5 0x3f408181c70296))))) (q (q (q (q (w 0x71e208823903ea 0x25e42bb804b12f9 0x1acc5ee85e7166e 0x131c2b68d190256) (w 0xc401682bf0346 0x25d42a3809d005e 0x25cc2388411087a 0x15ba017c239136e)) (q (w 0x18bc4bc81b90a66 0x260c017800d00ee 0x8240fc8971164a 0x11c463487a5080e) (w 0x307c4a489b712e6 0x5340a38a410ad2 0x3e41548985002e 0xbe11c8411038e))) (q (q (w 0xbc3f985610335 0x71c208823901fa 0x4346188e1e805f 0xb8a025c4110472) (w 0x8e400b812b096e 0x1e944a482a9130a 0x82c4b8862d12f2 0x3cc2388c69080e)) (q (w 0x4b44db89730096 0x1044596800d0262 0x66c01681a5005e 0x2b82025c1c70472) (w 0x1cc0ba820f03d6 0x2d404780b900ee 0x66c016804b0016 0x71c2088239034a)))) (q (q (q (w 0x2d66a789e88097 0xbc11c82050219 0x51c60f80b50096 0x10440e3804b0296) (w 0x10f43fe8216805f 0x8e41e883d71a9e 0x2440c9818d0822 0xbc20881ff0fd2)) (q (w 0x7dc05d800c8097 0x8e4596819d028e 0x26dc208808f0096 0x104404887e912e6) (w 0x2d4459640b5805e 0x83205dc411136e 0x353c21e81030ac2 0x104411c83d107ae))) (q (q (w 0x2ec4b940f3830a 0x2ee05a802f01e6 0x8e405d8235136d 0x3cc60f89b681e7) (w 0x8e405d819d028e 0x25da079c4110096 0x5c3fd80f98faa 0x151c01783d91306)) (q (w 0x25cc6a7810d0206 0x2ec05a83b301e6 0x3e207ec04b0472 0x1cc04a847d14f2) (w 0x151c07e800d00ea 0x260c21e810d0206 0xf641eb87e91a9e 0x5340a380f312e6)))))) (q (q (q (q (q (w 0x2d405d819d0766 0x8e400b802f0096 0x4c107402f8822 0x59c60f8bbf028e) (w 0x10f42998973136e 0x261411c8017080e 0x252025c4110552 0x51c23e800d00ea)) (q (w 0x104411c820d029a 0x12e0258d16812b 0x25405ac43d03fd 0x12c26640958822) (w 0x307c0618161033e 0xec421d8973136e 0xa140a58e1f041e 0x260c2088239012a))) (q (q (w 0x2f342e087608097 0x235c43b8ab90436 0x1044bb8ac30ee2 0xef40cc83d10bc2) (w 0x10f4238821712f2 0x4b409a81cf0266 0x26dc0068973028e 0x12c54780731292)) (q (w 0xaa44c282391306 0x134023804f0822 0x10601780f101ea 0x10602087a503fd) (w 0xbc02680b50821 0x60c6bd8b2c8097 0x104411c8a8f045e 0x12c020802f008e)))) (q (q (q (w 0x2eb4406814e812b 0x8344b08b03034e 0x11c407f80fb06ca 0x5c0a9818b0306) (w 0x25244db8973008e 0x10440258239012a 0x291c0df4017805e 0x4242f085471586)) (q (w 0x67c1de87e906d6 0x26140f58aa10846 0x26dc4b980410552 0x2544a4818f1306) (w 0x12c208820d002e 0x2adc30040b58472 0x146423e85c1179a 0x8e43f4836b0212))) (q (q (w 0x144430840bb8822 0x8342ce80bb0342 0x229205dc2390822 0x4c578847d1482) (w 0x13402380b50176 0x12c4a4818f0082 0x32fc04a89b712e6 0x5c017804f0822)) (q (w 0x2443f484cc8083 0x104411c80410126 0x5c04a89b712e6 0x6446a78470802f) (w 0x10620882390296 0x85c04880fb0fb1 0x26dc4b98041002e 0x8e4017804b012a))))) (q (q (q (q (w 0x9a448340178822 0xdf45e64017802e 0x5c11f891c805f 0x25cc45880108083) (w 0x25cc4588cd08097 0x362c67a404f8082 0x19c4241409182a6 0x155c3b48d0e812b)) (q (w 0x238c296853104b6 0xabc47287c1055e 0xd1c653871c816b 0x2ee06285670a82) (w 0x30e13f82d10535 0x3c641e8aab0379 0x25c44bc8a151291 0x3d6120893c81e7))) (q (q (w 0x2844334873f074d 0x2f8423f897b17be 0x1e8445840f9940e 0x65447b803d01f7) (w 0x18dc3cf897f01f2 0x27fc445889f0c66 0x260c0208115111e 0x2f6c0978bbe807b)) (q (w 0x3f637080f98d46 0x260c54680fb00fd 0x1042f488f70c06 0x19cc4a583a70e7e) (w 0x41a03fcd8716e6 0x153c4bf890706da 0x2dac0de40fb8a9a 0x1dc038804101f6)))) (q (q (q (w 0x3423f84c312ea 0x1fc20d8a0716ba 0x2dcc23e84d3097a 0xebc6c3894b116e) (w 0x19cc07e86a306f2 0x2a14382897e80ff 0x1e843cf89731162 0x1d444c189490082)) (q (w 0x69c50385e902a6 0x78c1d0816915fe 0x361c2f380fd0c5a 0x5dc4d581148257) (w 0x2bfc0d389490256 0x179c0a980410c5a 0x3f450385e91b0e 0x34212807e8257))) (q (q (w 0x2dcc301841b17c2 0x3f435183791b0e 0x41c6a78272829b 0x2d240158e13020a) (w 0x4fc0a9809d0bce 0x5dc4a480410116 0x45444581df13da 0x148420d88330bd2)) (q (w 0x78c32483a10a32 0x2a340a681a703aa 0x3f41d78d870082 0x284452f410591aa) (w 0x54c349808b12f6 0x12644c18a4b13fe 0x225c447869f0982 0x45431b88dd0ea2))))))) (q (q (q (q (q (q (w 0x106c5a085e9020a 0x78c0ef83a11292 0x1cfc07e8d870082 0xf403f4105874e) (w 0x2d0401a85e90d26 0x2a345df8b2b0836 0x1fe6c388d5029a 0x1fc0068bb90b51)) (q (w 0x3f43518379029a 0x69c082407f91aa 0x3ec5db407f80fe 0x28e423e89750a2e) (w 0x127c01585e90452 0xe84587841b0932 0x4ac26981e308fe 0x3f403f8bdd0c5a))) (q (q (w 0xae6c38041075e 0x5dc4bf854d0ca1 0x104309879d0f46 0x179c0a981691292) (w 0x13ac4ba86730946 0xac23b847b09ca 0x106c31681a717ba 0x2e7a03fcd8715fe)) (q (w 0x2e2450d899b0a8e 0x3ee31681a70ce2 0x1ae44f6888b0229 0x13bc528897512c2) (w 0x1040a980fb0ce6 0x17a45878bdd0056 0x1fc6c38aff1292 0x2eb447040fb8836)))) (q (q (q (w 0x2e245278a1912c2 0x179c5a4847f12ea 0x2bfc4a4807f01f6 0x69c5ee84d30082) (w 0x361c5a08b0f0c5a 0x25cc458837e80ff 0x25fc3cf87a7130a 0x23dc5db89830a9a)) (q (w 0x25d433984eb0c06 0x179c5a4847f0946 0x134c0158d870082 0x30ec20d85e917ba) (w 0x252207dc07f12e2 0x25c461d816d070a 0x3ec0a9804100fe 0x1fe6c3862d034e))) (q (q (w 0x2745d682e712c1 0x13ac4ba8a3f11c2 0x12fc2de847d09ca 0x179c5ac8bcd08fe) (w 0x4b409989491426 0x1fc0068bc903b2 0x18b426981a700f6 0x1fe6c3804117ba)) (q (w 0x197c1f6873f005d 0x26140208971082a 0x25843488672805f 0x2045d684a31c26) (w 0x25244ba804108fe 0x5dc5a0865119ca 0x78c0ef800d1292 0x2b840d3802f164e))))) (q (q (q (q (w 0x32fc46e8d0d126a 0x1f1c2a6802b1b0e 0x25d403f892f112e 0x1a82040c0410bd2) (w 0x3ee0f1800d1682 0x2fcc003800102dd 0x192401e87c901f6 0x17a42dd802b03d2)) (q (w 0x1a7c30386090982 0x361c03f808108ee 0x258448489ee807b 0x25f421289630d8e) (w 0x1f4c269809d1726 0x18ec0ea8985116e 0xac334803d126a 0x222c4c58aab0a9a))) (q (q (w 0x1042f48975125e 0x361c03f84770d3e 0x1042f1403d8102 0x182430389711876) (w 0xf64bf803d0102 0x18e431b802f1269 0x252404581530d3e 0x292c6c381a70002)) (q (w 0x10408a88970f8e 0x25c461d807f0bd2 0x1e9c0278984805f 0x10413b89350c76) (w 0x180c47b822b1876 0xbc5df8b7302a6 0x292c4fc8d8712e2 0x17a40208115112e)))) (q (q (q (w 0x12a017c03d00fe 0x22c050805f0f4e 0x180c47b8153123a 0x27e43128513177e) (w 0x45444b87dd1496 0x252403f85e90082 0x12e01e80011a96 0x2d044838bad02c9)) (q (w 0x343ef813f161e 0x2b845938bf7034e 0x44a48d4b0096 0x361c4ba803d005e) (w 0x10408a88971496 0x1cba017c07f0bd2 0x2efc006815302d6 0x225c525862509e2))) (q (q (w 0x1fc2f48041022a 0x2c3c04e802f143a 0x340ec8948807b 0x22dc0d38ba9027e) (w 0xd3404e8b0f007a 0x45444b8a4b13c2 0x287403f85e90082 0x19444a4402f805e)) (q (w 0x3458181dd0a8e 0x19cc47d8b2f034e 0x361c0208bff143a 0x2d640a9841b0056) (w 0x1e7c3f0403d805e 0x2b34445844b130a 0x9dc36887eb13da 0x25c44a489350d9a)))))) (q (q (q (q (q (w 0x10940ee8a9d1772 0x104312812d001a 0x2d640a9841b00fe 0x361c017803d12ea) (w 0x2ac3dd85fc8097 0x8cc08a8549015e 0x27b4046888b13b6 0x17dc613404f8fde)) (q (w 0x238c0de81150ae6 0x18ec4c282af1116 0x25c45098277126a 0x13c35c896114e2) (w 0x54c23f807f0082 0x129c25589750d76 0x134c01e8a070ce2 0x25240b1891d021e))) (q (q (w 0x1cfc015800d02d6 0x22dc27a8bfd179a 0xbc20d8b590096 0x1e8c034404b9b0e) (w 0x9dc2b9894912fe 0x23bc4768a4b1556 0x54c02087870cbe 0x105401e897516b2)) (q (w 0x23744c28cbf126a 0x281c0158673092e 0x8aa027c07f005e 0x1cfc5e6837d00b2) (w 0x24d46c38971009e 0x125c46e8985197e 0xbc503802b0ce6 0x2622027c04b00fe)))) (q (q (q (w 0x2ee426980770276 0x25240bb800d17ee 0x237402780010f92 0x12c33984970d16) (w 0x1fc0158d870082 0x54c503847f0836 0xf44ba802f16b2 0x30ec020852c8057)) (q (w 0x260a017c54d12e2 0xac4bb80411462 0x1e8c61d834b1556 0xbe4b8802f12fe) (w 0x307201eca1d04b5 0x4a41c8404b8082 0x13e1ff8211075a 0x1caa02cca1d0a59))) (q (q (w 0x2cfc4d340698afe 0x203c599407f887e 0x3ee3698bfa8103 0x4160ed8a970ee5) (w 0x389a087cabb0379 0x14fa095c595148a 0x2232099c0b91482 0x11f209dcb950372)) (q (w 0x287c33b8b870b1e 0xb434b8b0b1182 0x1c403d820e829b 0x5860e4834a829f) (w 0x268a0b2c26b0ef5 0x342c4b04167849a 0x23043d1857482d7 0x5d401a802d143e))))) (q (q (q (q (w 0x5b6098859f08f2 0x38d20bbcb3d0d69 0x5dc3be8d8907aa 0xa0c1c84177800e) (w 0x6165a58aed05ca 0xf5418686ed0379 0x6263d2877d0312 0xf6c0d2827113ed)) (q (w 0x6140c486990d6a 0x2aac45f817712c2 0x159c3ce834b055e 0x23fc23c85b902da) (w 0xcc0038a1d0b3e 0x23042a38b0b004e 0x333c2a286210c4e 0xd40168a1f01ba))) (q (q (w 0x245a013c13102ea 0x28405188a70b96 0x257c21780b48147 0x28a05ac94d12b2) (w 0x148c05a897d101a 0xffa051c9e912c2 0xef4203877d0e66 0x11144728a951322)) (q (w 0x274c48889cf16be 0x172c4bf40b59342 0x5b419d8d0a82db 0x26142a38033143a) (w 0x1e944f480a3016a 0x11f45208b01098e 0x333c013858f0f3a 0x2c2c06e8153143a)))) (q (q (q (w 0x189c4608547143e 0x5d401680350a8a 0x123c4ec40278262 0x2d657e89a48147) (w 0x1fe03f843f130d 0x299206eca1d0695 0x2874013834b10f6 0x5344bb857702a6)) (q (w 0x4c40ba80350066 0x5365b4823a804f 0x43a0b6c7a713d1 0x23042a2854709a6) (w 0x25e2087c02d006a 0x15142698a1d1702 0x9c2bb802d006a 0x32013c13102ea))) (q (q (w 0x4c452084d90f6e 0xd6013858b0bb6 0x5de4558b991051 0x243a0c2c70b12fd) (w 0x22ac0bb823b0496 0xd2c45f87f1030a 0x1b444b48403055e 0x29ac4bf41778d9a)) (q (w 0x287400b80a10fde 0xafa00bc949013a 0x5c19d85230fd2 0x11f42638177050a) (w 0xa742a386d10a36 0x14f4366873512c2 0x4ac065807300ea 0x287400684f3161a)))))))) (q (q (q (q (q (q (q (w 0x2eca0bbc09d0b16 0x72a0c2cb170ce2 0x7bc4fa84f30992 0x4c40cb40d581aa) (w 0x62406a81768313 0xd42c5813102a6 0x175c2ed8169030a 0x148c00b40d5804e)) (q (w 0x151c4b586d10f42 0x1d429e86cd12c2 0x34279812b0196 0x4c40a980d50506) (w 0x176c0b480350b16 0x2f2c2a24017804e 0x176c0988169002e 0x43c4bc4017804e))) (q (q (w 0x15dc087cde701ab 0x4c400b816f006a 0xd62bb80d4802f 0x4c42bb810f02dd) (w 0x151c4f687be81ab 0x2c5c598800c821f 0x6f450485448257 0x7bc2a3800d09e6)) (q (w 0x83a095ca1d0256 0x43c0f7417784da 0x32087c3150c82 0x4ac0878961162a) (w 0x1ac0bb410f9292 0x34279854500e6 0x5a408789e90976 0x16e4098815301aa)))) (q (q (q (w 0x176c00b8aa50b6a 0x279a00bc0270bae 0x5ba06ac0270262 0x10409880d5006a) (w 0x9c2ed801719f2 0x2844558c02802f 0x225c4488a4b128e 0x25ac31d84bb037a)) (q (w 0x2e1c368829904fe 0x19d44b0862f0d9a 0x2c54039807514fe 0x2742778a1d0cda) (w 0x345b185471616 0x2d8c0168e271482 0x361c2c48b0b09de 0x176c0988153002e))) (q (q (w 0x379c02c4017804e 0x151c520800d02d2 0x16240988cbd0a7e 0x53201ac0270bb6) (w 0x4cc0d489490082 0x176c0a98a1d006a 0x1201ac0270b12 0x2e3c02f839b023e)) (q (w 0x8ec1c284f70e5a 0x1044be88bb001e 0x22b416b88cd001a 0x15dc0a98a1d05c6) (w 0x31d43e884d30262 0x5c33b803509e2 0xd64a480271b0e 0x25c206ac62b12bd))))) (q (q (q (q (w 0x3612087c9790276 0x1fe409e80cb1722 0x2e4410e411f8cee 0x143c08f829d0196) (w 0x4ae3fc829c823f 0x361209dc0330cae 0x4ec08786ed06ca 0x1f403d81650256)) (q (w 0x25bc05c854509a6 0xcc0b788f9023e 0x25242bb81530a1e 0x11ec00b86770262) (w 0x176c55285b50b72 0x47e01a80270bae 0x4ae0658b910671 0x4ee32081650c7d))) (q (q (w 0x83c0a7806b0a89 0x2874020813a80d7 0x69c020808a8277 0x25841a587f10276) (w 0x2874003816f0256 0x16e4098894902a6 0x175c2ed8aa50b6a 0x5c013811f006a)) (q (w 0x4ae5ea800c823f 0x11ec098811f09fa 0xd42eb85db154a 0x4aa08fc017004e) (w 0x2a9423d84fd0262 0xd401385d70bb6 0x744035412b802e 0x3d45f6893480d7)))) (q (q (q (w 0xd2c442823900d6 0x1f45a5406b943a 0x151450e8385034e 0x1ac50e823b013a) (w 0x16e42da811f0256 0x4c42bb8153154a 0x9c01a85db0bae 0x2cc45b4406b9292)) (q (w 0x1eda07aca1d0476 0x1cd4202411f9482 0x1f42638cef0257 0x1f656e8545145a) (w 0x32c03a812b0ff1 0x2d5203ec07d000e 0x47c07a807d00e6 0x162c4a485d702a6))) (q (q (w 0x1f601385db00d6 0x3d6483892712fd 0x150a08fc9ed1116 0x54c50e823b013a) (w 0x6a4269810e8257 0x2034320410f8aee 0x4ac520810f12c2 0xd40a98a1d00fa)) (q (w 0x176c035858b1292 0x389423e406b804e 0x2e409984e900e2 0x104035407d9482) (w 0x3401685b080d7 0x5c01a85db0262 0x5e000802700d6 0x269a013c4f10e49)))))) (q (q (q (q (q (w 0x26844d1898714f6 0x3345628220806b 0x2ce44498d6680d7 0x181451d410f8ab6) (w 0x8545e6412b8bb2 0x170c0c1814b0ec2 0x157a099c213041a 0x14b209dc2cd16e2)) (q (w 0x5c6c5414b889e 0x53e301814d97fe 0x3441d4871b1335 0x19c4666819482cb) (w 0x12746788e2682ef 0x194a0c1c4ef029a 0x8a453b4185852a 0x2d720c4c671029a))) (q (q (w 0x361c2778b19098a 0x34424f8a3a8317 0x63e3ce8482831b 0x2f0437782fd0509) (w 0x256338809505ba 0xcda0c8cac51461 0x29d40a6419386c6 0x2ac0db813e832f)) (q (w 0x6660aa82de8157 0x64a0cec1b318c5 0x21433341938526 0x13bc7288d8c810b) (w 0xcfc3de41a190a2 0x188434f41c7867a 0x72e558847c8393 0xb520e7c2671235)))) (q (q (q (w 0x90c4a641d984fe 0x77e12289211216 0x270a0f4c36112c1 0x96c0de89bb0ab6) (w 0x33ba0f5c2af1116 0x25e20f7c14d0996 0x8d44f441f586ae 0x134c3d381f50472)) (q (w 0x1de459b86e91b26 0x2f0c2f385771b0e 0x216c57985e9032a 0x19c40038c930946) (w 0x1a3439a85e683eb 0x169a0fbcc930946 0x7e64f582af106a 0x7fe16680b10dbd))) (q (q (w 0x25fc4ba83430456 0x81e0a98472840b 0x17c0d9801d0919 0x8ec1c281610bda) (w 0x1db202fc57f0462 0x82634e867f095a 0x83e3ad875917a1 0xd8c38e879f0df1)) (q (w 0x128c329421584fe 0x2ca2019c1f50066 0x27c20fac14d0c16 0x2a0210bc43505b2) (w 0x216205bc335016e 0xb84071867100f6 0x86e12e896081c7 0x1782110c8a90d49))))) (q (q (q (q (w 0x2874192422982c6 0x8c650e8322845f 0xc9a119ca1d063d 0x28742304235943a) (w 0x90e50e845e847f 0x282045ca1d0115 0x287409f40a1943a 0x91650e845c827f)) (q (w 0x8ea111ca1d0445 0x28745c0423b943a 0x92e50e8856848f 0x2e7a12dca1d180d) (w 0x2874157425d943a 0x9a650e82bc84cf 0xb5a136ca1d0599 0x28741714273943a))) (q (q (w 0xa6650e834e84ef 0x2b2a14dca1d0709 0x287402242af943a 0xaf650e8838808b) (w 0x116a15fca1d08b1 0x287423342cd943a 0xb5e50e84f685ab 0x14ba16eca1d0ca1)) (q (w 0x287469642df943a 0xb9e50e853285c7 0x1732186ca1d0b95 0x28742e7431f943a) (w 0xc9650e85d08647 0x174a193ca1d0c95 0x28746794335943a 0xd1e50e862a866f)))) (q (q (q (w 0x19821a5ca1d0c85 0x2874331434f943a 0xd8650e866486af 0x521b1ca1d0cdd) (w 0x28740374015943a 0xdae50e878080df 0x1d0a1b6ca1d10bd 0x28744724373943a)) (q (w 0x4650e801086ff 0x1daa0bfca1d02fd 0x28746d04385943a 0x60650e81808737) (w 0x1b621d0ca1d0e45 0x287449143a9943a 0xf4650e891e8763 0x23121eaca1d1259))) (q (q (w 0x287444d43d7943a 0xf6e50e896487b3 0x28321f6ca1d1271 0x28743954411943a) (w 0x10ee50e8866885f 0x237a21eca1d13e5 0x2874438443f943a 0x113e50e85e28897)) (q (w 0x302222cca1d11e9 0x2874440445b943a 0x117e50e8a1488bb 0x24aa1e2ca1d0789) (w 0x28741d54461943a 0x44e50e81128757 0x2de2233ca1d11d5 0x28743f24471943a))))))) (q (q (q (q (q (w 0x7ee50e81fa891b 0x95a247ca1d1705 0x287410f4257943a 0xa9e50e82a6843f) (w 0xbca24cca1d0e61 0x287441f42f3943a 0x12ae50e861a894f 0x292256ca1d15f9)) (q (w 0x28742be40a5943a 0x2d650e80b4896f 0x4ea25eca1d17f1 0x2874282413b943a) (w 0x130650e8a8a897f 0x35207dca1d01f5 0x287407940d5943a 0x58650e816081e7))) (q (q (w 0x2bda261ca1d17f5 0x287413244c5943a 0x20650e808084cb 0x7aa055ca1d0155) (w 0x28740ff41eb943a 0x81650e820483ff 0x17a034ca1d00d1 0xa0c10b405f943a)) (q (w 0x132637e8b12842f 0x132e0a68be3174d 0x8c226cca4b04d9 0x4fc1f3c24307ce) (w 0x9b43f889f90f62 0x6ac2ef44eb93de 0x1c03c821c89ef 0x13f606584f11676)))) (q (q (q (w 0xc7a282c2e71309 0x13f4392450f8556 0x1aa27ec0cb09e2 0x18441d98cf515c6) (w 0x25dc3d2846f159e 0x984045808880d7 0x1ddc4f681a319ea 0x1ea412188350eea)) (q (w 0x12ec49a807f006a 0x2b8c1b1408984ea 0xf744a48a9902b2 0xe3c39c80890f3a) (w 0x28cc2bb806b1686 0x146425d80530c52 0x11fc4f2847d1482 0x69c4bb85410a8e))) (q (q (w 0x7740ba81e303a6 0xcec0f38b230016 0xce4345866d1026 0x13f452481a900f2) (w 0x1ae27880070196 0x141c67a8ae307b5 0x2264bb87a91632 0x27b467a808b1291)) (q (w 0xeca0acc243106a 0x1fc01a8159199e 0xd9437680890f3a 0x25bc08080ff1ab6) (w 0x11fc4f2806b08f6 0x78c0d385410a8e 0x79c00581dd02ea 0x204c19d81d3126a))))) (w 0x1e419c868b0cda 0x32c27e8a490352 0x1ac4f1000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,159),(1,1062978718233223343),(2,2140056527769685803014),(8,435608955238943130092068502454892681674762),(9,995415378846400626),(10,96720965439677298989531168),(11,14161666199),(19,986402128183541899),(21,14698602610),(23,120409006424143),(25,1058472920454586482),(26,986402129592934539),(29,1062978720179241074),(30,720928),(31,3383631),(32,33),(33,1842004685268148230),(34,11806479223652350337056),(37,217),(39,66497856896837421186105459),(40,1116998271308333089),(42,481935193209561105),(44,655392),(45,1747432393037717551),(46,7969961830324536705174),(47,284757040001736913736574427158),(52,522480784801194034),(54,129205167022126),(55,6107578394),(62,64080706283422559432220811),(63,1135012671697158205),(64,68727060914236),(65,968387733029593223),(66,56523739202121217682391154),(67,103916399558813),(69,1288047087694594070),(70,3481935),(72,8523368653383382794263),(74,8855495628299160641650),(76,71032730812578761746538634),(79,1824007878944710662),(80,1288047087694561294),(81,1135043459901522009),(82,6775032974612055878588697816588305),(83,7121285482350571135129),(85,10551947481160811274251),(90,9150449799522517778464),(91,4766906060981850556087284066836595),(93,623994626214472008344639209617),(96,1540279456911474758),(97,1035930730445004973),(99,896344759624742151614636867626),(102,193519952724000),(103,1058448728715903022),(105,1581176),(106,9297870645669997142046),(108,10603470877),(109,8892285521559649763471),(110,428),(113,76171182131349937166835826),(114,3357676760570014203930),(115,3416411),(116,968388282987126926),(117,1819489987075645487),(118,102816485294234),(119,138551351279677),(120,21542600736),(121,981886983951613966),(122,193530153795616),(124,1017933926738583666),(125,4612203994514123972650),(126,1017933926738903154),(130,36573843362474465589395478),(135,37783101309053011197427729),(136,1049465168827113642),(137,563012080190840864),(138,23623041056),(139,986394433816969373),(143,157796025892896),(146,534854176828936409132123234440),(149,8006855315719552426126),(153,188591442939127396983696101886530426797348171933646962),(157,927820691297132586),(158,8892371099301170503857),(159,1288047087694594062),(160,1085494517078286505),(161,76171477238713925323776114),(162,1040428282691068039),(164,65289853400915678338375816),(165,43983619489823),(166,127008090284239),(167,1121523315238363340),(168,124258908258418),(175,14462634676551925514246),(176,47834259308566),(178,1085494517682266247),(179,1080969471201648671),(181,932341891030114350),(182,16174530593),(184,309519769796236659144075239438),(185,12618554794363924963398),(187,8892389116448593272946),(189,623992811276126011666770133146),(190,113809185431598),(191,68727597850732),(192,117277610963797497126060049),(193,8892389116448727556303),(194,8671010155020405497970),(195,227063781539866),(196,8671010164368804790386),(197,9335110967620418527346),(198,8006855318471955570823),(199,9187559541825710022831),(200,188574365048864),(201,1085494515534733454),(202,1058472920589369458),(203,1040453024387555530),(204,1841989291702673418),(206,123616022718818663056662538),(208,76171182131347190535807111),(212,932356186829086859),(215,10604478497),(221,190221619183690),(222,23622975520),(223,23623041104),(224,3514703),(225,1540279456911376406),(226,1080983771161509969),(227,1842007985212497967),(228,8154447287109207810198),(229,9335070433024010682482),(231,12987624807470731624478),(235,1058470170803527855),(236,1058472368081854637),(237,1540279456911474710),(239,864778000075456545),(243,1085481321395085451),(244,97318121644078),(245,8855401009273390161952),(246,121508719665298),(247,1040455773166624969),(248,921139219441970303187357696050),(249,1751932692720738310),(250,72544072590571531473723507),(251,72544072541012140537995378),(252,8855301882247194730528),(253,409868250168680467),(255,2914878324013321682975),(258,1080977164629041184),(259,1040449725315268631),(260,113652235457531251960594505),(263,9150643533480057020530),(266,72846414752957380297089193),(267,1058448728380383347),(269,6936818031165765992494),(270,1035924132972314758),(271,2454429078053575525455006456414240),(272,15053047625036465766440),(273,124523824041323385426673696),(274,1504246261309063182),(275,1504246261309030414),(276,972895731106128019),(277,30),(278,842274846889312426),(279,1360113478899384334),(280,1360113478899417102),(281,1360113478899417126),(282,1360112928808026126),(283,19647258394216945615552526),(285,17594266599438),(286,708177872841365309530366246959),(287,1441187618644951072),(289,1441187618913386528),(290,1441187618913452064),(291,6107578442),(292,94905288935630121780789279),(293,396360199998488593),(295,579421832554398342737652990090),(296,2072640),(297,136354006147224),(298,104576326557677773400432651),(299,68727262289997),(300,309519165923793816569373777949),(301,6107627552),(302,3246987262537337356310),(303,1585329197147226129),(305,16979836961),(306,16107815000),(307,413),(308,66528238829624),(310,432),(313,420),(315,416),(316,8634098642579275219111),(317,896312544523829383),(318,222104838832168),(324,124807925784691),(332,424),(333,17594266632214),(338,6936809416135599331503817682403334),(339,2515303550009019421672902249234470),(340,2072609),(341,79172421034033),(342,127006882013353),(343,4612208471722317774880),(350,309521584070535900715876286496),(351,5906235424),(353,76171182131347190535807123),(358,562998336295403549),(361,99517816004722),(362,517972787932479526),(363,63779392733266),(366,360305564456271894),(367,544999334170386520),(369,6125438744705404038538038238920710),(371,68727597850684),(375,1040449725382910154),(376,968387729405624455),(377,37783396339850306654568465),(378,8701374097776521122779507722526746),(380,1058448728581586990),(382,1040455770481967273),(383,129206173704365),(384,76169411027718040785748122),(386,8855504637148823773299),(390,563012083009585200),(392,138554573168781),(393,106394327428013047157358624),(399,35738154827808),(400,136349642924089),(401,517972787932512298),(402,26391433527334),(403,68727262109756),(406,97317987409966),(409,8523382166934332252302),(410,50032946708506),(411,3948013102772724670478),(416,15975173127648921772049),(418,11142342353119804121105),(419,68727262290027),(420,37783101309053013278031898),(421,66527433523256),(422,995414828620832910),(423,62128313196576),(424,1139531115805499549),(426,869297544165146785),(427,4464621020978478514208),(429,97318390079534),(432,544997684231667760),(435,132504104607790),(437,32342123337914710390685710),(438,63228026216474),(440,869297544567799922),(441,10551893412126692392977),(442,123624987840968476690931730),(443,32438948806682),(444,102816350888050),(447,35737886392352),(450,36574175408367542557081632),(452,4612172451171568713757),(453,846779544618819698),(454,1117016964952383602),(456,98968060182643),(458,11806479192865622130720),(460,28723126303),(461,11806461178465904492561),(463,3383355),(464,517972787127312463),(465,27918860446),(467,1099002568590942322),(468,409845160357371918),(469,508942495779250208),(471,1017933926738862194),(472,563013732679901244),(474,1040455770549117063),(477,75264635128894884081279129),(481,4464512927989814886425),(482,292759817054060569),(485,986402131270672523),(486,2361439975203838165016),(487,1053963273782313099),(488,58830449360938),(489,792729753027223687),(490,96722736381154319414001696),(491,24181431311140196295327761),(492,24181431311140196295327758),(495,136352328261784),(496,96768768532615),(497,1098981675721973874),(499,6491118808599484406086204083363854),(501,1085463728604979342),(502,32342123337914710390710286),(503,1414163272302936090),(504,1121520564580032626),(505,94904624852840169098043423),(520,708177871660773688811612012558),(525,986407080079450226),(528,4612194984014454947872),(529,136347831410803),(530,1058466323049701515),(531,37478951172067865624117276),(533,106115422871725),(535,63779392602162),(541,4612208471722317709344),(542,792357796324581029851909455904),(543,72544182955744959367077919),(544,9335110971468507898056),(546,562985691509030944),(547,11142342363015744405542),(548,4612230989720454430751),(549,927820690223259674),(550,1504264403250921486),(551,1117024662808887328),(552,100954161428869262558674958),(554,1040428282355720238),(556,35738154893344),(557,34156139261156903793066016),(558,3357676734178849406990),(559,409860003831472142),(560,292759816450072593),(561,106115557187752),(562,986399381686542483),(563,10551749296938616569873),(564,574462515872910868524393767057),(565,8195009592078595304595239553302568),(566,132503232192558),(568,224305673928729),(569,1040449725315334286),(570,216059672625224),(576,103366643761299),(577,9298240006267967332527),(578,65893947393870761792094364),(580,13872496542763753201720),(582,2398346972500066541594),(583,7583948832),(588,62129386946608),(595,355810211233259546),(597,5829855722266482130966),(598,66526292607008),(600,1040448076048335047),(602,7464223873909382567510261274902572),(603,4612231017211802509372),(604,85221950218374),(605,86871888756769),(606,1116976274834063392),(607,563016481592795165),(608,927847080649818129),(609,517973337956999210),(610,11142315338119445266446),(612,911200039874400415334211051568),(613,69823509831548701609443443),(614,66800678634040638034854036),(615,1085496717980590253),(616,72846304000435343800713352),(618,1080977170870444062),(619,1085463728873414795),(620,287),(622,118210990121095),(623,269898132273184108093777444874),(627,1058459725644046478),(629,475388622307086762605864542222),(635,270248416054075421),(636,1139531116342476954),(637,579422134970316159343226077299),(641,1044962121572802695),(642,138546586214460),(644,37480722275687667310362664),(645,1823983689688825871),(646,1040445326933483655),(647,648580473110888480),(655,1085495068377850032),(680,32989308665882),(684,71032472544653680582041734),(692,132505379938449),(693,2515318405289453831147565816905772),(696,131955422773392),(697,193521630437408),(700,8523382168583801094294),(704,9298023808193931911324),(705,517963988081041437),(706,1121523314097250473),(707,981902925864427635),(709,118211795902578),(710,986403230916870298),(711,120410819158130),(713,117112149532786),(716,118211661160562),(717,120410684416114),(720,981901281160478835),(722,1040455773166362759),(726,1974396),(727,4612194984015730008106),(728,8634058125027579117706),(729,916151799441142539984130727986),(731,1103511116020621519),(735,8671010148973494280327),(739,409875398806208543),(746,977399330801049742),(751,32989308600346),(761,58032903845419691739914262),(764,72846340961464289745772680),(769,136903762043084),(779,37782289463144991374442527),(780,14020088509751536082989),(782,508942496047685664),(783,14508844018487257410519054),(785,104580717454789895864901658),(798,14315218372491477352488),(802,34155991723241357808361504),(803,4612231017210124402720),(806,12987624833858474270752),(807,58829979639834),(809,1058472919313989746),(810,35738154893343),(811,842269347921617011),(812,8486470663288824971398),(813,10551803340134145040398),(814,355810211233259542),(815,563013731001794592),(819,6936818041063652671602),(822,1058470171944542347),(824,129208120270962),(826,15436898419),(827,15705333875),(832,1612345298024603689),(847,995413729243398294),(849,1017933926738837618),(851,409860003831472150),(854,1121523315976560841),(862,1585329197147217937),(863,940943844543340039500693594210),(866,130305953980587),(879,130868618266211813188427790),(881,886401642377635721902182555727),(882,13651644583309495656498),(883,9335137998015013806255),(885,1085496717980688557),(886,105563720744993),(887,1139539913509134509),(888,936862531476611143),(889,47831910178841),(891,8080642292017880490119),(896,1116998273389240488),(897,96767426256942),(908,8523413693780991525032),(911,116010557792371),(914,986402131404865678),(922,124808731189362),(923,73753072219680453824766066),(924,134155586650226),(925,986394433817034909),(926,1017931725836279922),(930,581900130816564151434351984796),(931,1711436585662685213),(933,8670987648569691291822),(935,1135043461982658749),(937,1121520566325100658),(938,136905640812658),(939,139104664330354),(942,136355885244595),(943,1135041810500395123),(947,1058448728514576526),(967,70729060313450380912541810),(970,134705007009907),(972,7674777890850203615367),(973,571992983282041853086264336499),(981,213856219643910),(982,13577348635934797389872),(983,216055242899462),(984,3547439),(985,218254266155014),(986,213308745809960),(987,936862535235281035),(988,222652312666118),(989,224851335921670),(990,224853617901608),(992,226506979254304),(993,193519348719648),(994,111225640025577860217970735),(995,3547451),(997,116560246309013),(1000,1040455773166624934),(1001,66196436950010233708871694),(1003,1040449725651321031),(1004,7121289985950399856793),(1008,193530153263136),(1011,842270998598623371),(1012,106115288629401),(1016,3514655),(1018,33853944816841031007215656),(1019,1058472370967634059),(1021,118761685377159),(1023,1666447868322136114),(1024,12322780866295170981919),(1026,3186987),(1027,32038452888361113923944458),(1028,17531121683048928624328710),(1029,3350827),(1032,3481903),(1033,96768768565387),(1034,932347939015483531),(1035,31131758528153741401669642),(1036,3186995),(1039,3350835),(1040,932341341542989970),(1041,963857192078991494),(1042,128655343083563),(1043,936862535235256395),(1045,932341341543014539),(1046,1135036313881682090),(1047,96718677764131256539545629),(1048,8080642274973436698738),(1053,1044962121573064870),(1056,3219787),(1057,1121511768352768114),(1058,8486470661086043594866),(1059,3285329),(1060,1139531116141191322),(1061,222656742391880),(1062,224306009833544),(1063,3318091),(1065,94909310753730187271462938),(1066,32039633624114613744893962),(1068,76171182131347188388020378),(1069,127008760782983),(1072,118211795427475),(1073,1040450275608043655),(1076,76472638732920062094139546),(1078,8634058129426230091926),(1079,8080637785666051260531),(1081,134150553231474),(1082,12765664862997775466522),(1083,3383639),(1084,3449175),(1085,3514711),(1087,117655462436947),(1089,9150638968851158327395),(1090,3514715),(1092,132503030800430),(1098,299615947176828843780154654738),(1100,1085481323139809415),(1102,96768433111086),(1104,3449191),(1105,3481959),(1109,8855148803289835233310),(1110,3416427),(1111,846779546699382899),(1112,136352327991353),(1114,1085496714558021798),(1115,986406529451376754),(1116,9298240006267967209642),(1117,128658296430691),(1118,8486488679886492393677),(1121,1058448727910498350),(1123,1139531114798727325),(1124,120410617364555),(1125,3416435),(1126,3449203),(1130,124259646742642),(1132,27506087995559712257204238),(1133,124259109585010),(1139,70730683825120790760251596),(1140,1378133375638200343),(1145,1558308699096408090),(1147,119311441690777),(1149,1058466323049865370),(1150,1842020078430904330),(1152,1080949682140225564),(1154,102816485187731),(1158,75262532168530987465097330),(1161,76171182131347187381174413),(1164,86871888822305),(1170,136353804386393),(1171,193521630052369),(1172,1117019161626460249),(1176,1135043455740772441),(1177,927847086958428193),(1179,911200040096166714914433204272),(1183,1040445325121503367),(1185,13577366650333239451665),(1187,3481969),(1191,911200040096166714917453103134),(1192,33853797224871844402069553),(1197,224306345467980),(1198,842268247806033966),(1203,1135037413930401981),(1204,129206173802669),(1205,1135039063399211180),(1206,1085494515534741673),(1207,131955691233424),(1216,8375772172352155369586),(1220,93469629595694),(1221,3383659),(1222,65893393987035604224016527),(1229,1040445877024571527),(1231,911198831170329078187952701488),(1236,1842040971433844776),(1240,62871263855890825760309384),(1244,1932092624492707862),(1246,9298212975317508284491),(1247,9298145413631751454874),(1250,111225787599529898595065903),(1262,1504264403250921542),(1263,2072688),(1264,14832836817),(1265,111611974221965),(1266,113813011112078),(1268,12886196257),(1270,3383583),(1271,28724166703),(1272,846779546363838579),(1276,3547457),(1277,23575750664013640577925126),(1278,7600923336362504347663),(1280,1040437628540108969),(1281,8080516174183870578843),(1282,1062978719843836079),(1285,932341891634372743),(1287,990912328639144093),(1291,842266599142613106),(1295,113813212414094),(1296,7708172341677995268204855988477983),(1297,936862535235526801),(1298,3383611),(1299,846779546095444138),(1300,1080950781651853342),(1301,8080525187430506422427),(1303,1139513521673158771),(1304,193522167373856),(1306,1139531116678127770),(1307,972895730972352647),(1310,34156139382775536758947882),(1312,116562259992721),(1313,71334740879533037279838348),(1317,3547423),(1318,2072696),(1321,11806425149669892284448),(1322,869298093518168209),(1323,114363101986887),(1324,1139531114798792861),(1325,1117024664621359272),(1326,109412398870107956040917039),(1328,8892371096552592826482),(1329,1121523315976298665),(1331,986391134678147211),(1332,9150666051477992497287),(1334,1139532214310420634),(1335,1044962120431952007),(1336,71031291772857637833588850),(1337,4206091864026900660247),(1342,1080977173152145472),(1344,927828394523099279),(1345,131955220938833),(1347,842269349062525062),(1348,1139513522008596634),(1350,9298276030116244635762),(1352,72542633438249964938723358),(1353,8855301933380122583070),(1357,64987511238522682488291475),(1359,128105185640615),(1361,12618608887587232473170),(1363,986362543550120025),(1364,1058466322915647630),(1365,3514721),(1366,2892097),(1367,1058449279075696686),(1368,1139534964968824946),(1369,8634062630277010899082),(1370,120407060603014),(1371,102814874558598),(1372,3383643),(1374,119859249930267),(1375,128104447197230),(1376,102816753819818),(1377,16644751449),(1379,101716571013289),(1380,1058449279075876910),(1382,3416445),(1384,213310893555784),(1385,1058448728111824942),(1386,9798991883),(1387,1139513522210095258),(1388,1121520566459342962),(1389,869297544030929050),(1394,9003029041347177382002),(1395,1058472916428152946),(1396,102816753819802),(1397,98967926169768),(1399,1135043461982617789),(1400,968391028141899890),(1402,9298275992726473170974),(1404,8634112156672665083962),(1405,455612715245090992391564951686),(1408,132505379938511),(1410,4612208468973471481882),(1411,113809051148334),(1412,129207784136843),(1415,986406525491798130),(1416,869297544567668850),(1420,1139531116342493384),(1421,986406529451647123),(1422,990912328639144083),(1423,3481963),(1424,103915594293390),(1425,96218677321870),(1427,986399381619105906),(1428,74962256293718162583183475),(1432,1035941726299480203),(1434,79724190687278),(1435,74962256311735308865028210),(1437,1040449725315760270),(1441,1080969475833340048),(1442,1085485721589465289),(1443,4464621016580431929376),(1445,842266599142604915),(1446,1085494518957334663),(1447,74961555222847426533671026),(1449,9150666051479267565703),(1451,7707625170971742303089255634182201),(1452,986407080079573106),(1453,435806883542358030672054009992),(1454,8080646800015688802418),(1456,8634058125027780444298),(1458,118211594494102),(1459,79167991570447),(1462,105563720712225),(1463,1135043461982658740),(1465,120410617782426),(1466,896308694488260742),(1467,27506272503542194532073478),(1469,190229135450138),(1470,869297544366366874),(1471,9298276030114096889970),(1474,1020100375767538236669171064861),(1475,127007620407462),(1477,16107814993),(1478,1103511113872875695),(1480,8634058125027579355278),(1481,13356005721448725102666),(1483,138542827675707),(1485,623994324019996184869802205299),(1486,134702725243050),(1488,85765866643483),(1489,71032952232058840738758770),(1490,1139534962686836850),(1491,1040449725517127830),(1492,114363102093451),(1493,409875950105526298),(1494,113260301246479),(1495,1139539913509298381),(1496,3172948079714691530758),(1497,1040455772025503878),(1498,1121511768487010418),(1501,1585333594590093344),(1502,71032472544640484764606578),(1503,986406526230118514),(1504,1139534963089514610),(1505,1058473471284658290),(1506,1017933924859535474),(1507,8338910223695174844530),(1510,134154512908402),(1511,118761685926023),(1513,114363102478471),(1515,968389382498762887),(1516,623994324019964650324212531314),(1517,124255217016946),(1519,13208413754460270772294),(1521,981904029939548275),(1522,1040455772629491847),(1523,1558295503815794719),(1525,1058466873409683661),(1527,109412029908202684592807978),(1528,6936818041062712983666),(1529,70730241089747271422132338),(1530,1121530463204606041),(1531,986403780672577675),(1534,98416425255046),(1536,1117012560395837527),(1538,190221619118106),(1541,108203325485551235583762470),(1542,4169360520861243195424),(1545,911198831170329092483483123760),(1547,9298240006267967611082),(1548,9298240006267967471818),(1549,9298212923639857995875),(1550,1777696),(1552,1058466322848104590),(1555,940872213068901052623679529032),(1562,13577366650333239771215),(1564,711653963477475462),(1568,103915929870504),(1571,13356005721448725102634),(1572,896344757853309730557782392874),(1574,139103053611165),(1577,932356183070220359),(1580,14020088512500852465771),(1588,7121285486749087408273),(1593,846779546028318867),(1595,1085496717980950733),(1596,8671005660219421343883),(1600,13355924648408021327914),(1601,527418073891008798754985894024),(1606,127008761258150),(1607,1139516821147566234),(1609,1040450275608019079),(1612,842271545871089778),(1614,118207768879242),(1620,62871780364736984255660168),(1623,1657393389933232205),(1624,623994324019910590635405590667),(1626,118761684885527),(1627,139100906021032),(1631,121510733349021),(1633,194072191795260),(1638,1085496717980852429),(1641,11806479192865622065184),(1644,7600770212331275804806),(1645,103366643605651),(1649,130306826453197),(1653,53199119357155448965939336),(1654,569517707961641409315949715604),(1655,1044962122311327951),(1658,117658348617751),(1659,33851841631294956146851856),(1661,113809252556943),(1664,986399382491603098),(1665,114363102224523),(1666,76473708738656327737770163),(1667,1711436585998639164),(1670,121510599155912),(1671,940872213216484013512457814088),(1672,1058460275534078091),(1675,136354006221005),(1681,2150160748464547250445959834099739),(1683,1630397080533745738),(1687,990912328840200339),(1688,1044962121035858055),(1691,1040449725315375251),(1694,508963937799503904),(1702,5111707026057354508643886771110033),(1705,118761685672083),(1707,1117024664621359281),(1710,1878069772211347516),(1713,1085494518957334697),(1715,1585329197348552721),(1717,68613440138143526198296711),(1718,74962256293718159898493070),(1722,193530691239968),(1723,96768164479022),(1724,747675611052908593),(1727,1040445877024596103),(1731,120410953375858),(1734,1058466322915647623),(1735,1085496717511073962),(1736,1085496714557874315),(1739,911198831170329092485899042863),(1741,1974336),(1742,936862535503691847),(1743,792727003308638254),(1745,842268248410013742),(1748,102816485367922),(1753,16980295769),(1759,15089999668772650590265),(1765,981871590655615111),(1773,6369300612288459074867893543829551),(1787,968387729405649031),(1791,1058470170803527819),(1794,66498041368780108440174737),(1796,1058466873409659027),(1801,113259361591311),(1802,1080972771884908625),(1803,13208765039629923311714),(1808,1139531116342124698),(1809,1035933478015516705),(1812,34456304550111119189278738),(1822,96768432914478),(1823,990912328974688403),(1825,279807396055062016701030105128),(1828,14020606428656486064157),(1830,13356005721448724906026),(1840,981890282486972449),(1847,114852565058373784709718043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573208 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c92035cac30181 0xd627880cb006a 0x22606e8aab01e9 0x162060c8bb0e59) (w 0x13c429e81018a8e 0x2e407a41598082 0x3745558041004e 0x376c03f82e683bb)) (q (w 0x1fc420887a30f4e 0x2d2c13687c701ba 0x21a424883cb03ba 0x65c33a866d02b2) (w 0xd44b0800b0c5e 0x9c0648075013a 0x162427888b70082 0x52a03ac4f10c62))) (q (q (w 0x1fe483897f0ab6 0x1e8c0a5cac30079 0x9c05c807f02b3 0xd44b080750082) (w 0x9e01380c91292 0x19b463c86750055 0x94203ac02700e6 0x25c41f78985081a)) (q (w 0x69c4128853126a 0x78c13687c703a6 0xd44b08075004e 0x21ec3ce806a80eb) (w 0x279458c857701ba 0x2cec4bb854508fe 0x9c03984f100ea 0x261420a85de80d7)))) (q (q (q (w 0x2584412893512e2 0x69c01a806b00ff 0xd601381e303a6 0xafa035c4d9027d) (w 0x25c41c489851b66 0xd436686d1126a 0x2cec2a085470082 0x74c03981e300ea)) (q (w 0x9e278802700f2 0xd60138e090019 0x254203ac52b0385 0x19541bf854b074a) (w 0x93425682690696 0x2e66c3862c80f3 0x1c22064c0d105e1 0x99c19288bf0cf6))) (q (q (w 0x10741e387b481a3 0x20d4022831f06fe 0x2f41f541c384ce 0x74e6c68034817b) (w 0x269a0b3c16712b1 0x130a0eec95f049a 0x123418f424d854e 0x1de46ab4261883e)) (q (w 0xa9e2fc896084d3 0xc7a192ce13027d 0xf402c865505ea 0x18c4fd42f58732) (w 0x8ec0ce829a8673 0x1fc405584710332 0x1620ccc97901ba 0x1b7c44b419d8a92))))) (q (q (q (q (w 0x11440e2822686c7 0xb4c3aa8bcc844f 0xdfe534896085a7 0x5321c4c5870065) (w 0x2d62095c4730256 0x338c47b438f91ee 0x14921cccb591b0e 0x179a1d2c53b0a72)) (q (w 0x26121d9c5e517c6 0x29042a043cb896e 0xfae5b2847c87b7 0x2112208c0170bb9) (w 0x135c4b0441582c6 0xda61b4896088a3 0x9b2237c1f912e5 0x12361a184738dbe))) (q (q (w 0x130e2f285d50bcd 0x1c6bf84a1049d 0xa6c65a806e800f 0x93e057804280df) (w 0xb5226bc1b30535 0xf4200dc01b003a 0x272200ec06500ce 0x136649e899d059a)) (q (w 0x8ce15182a10465 0xdd60ad85c906e9 0x2582278c35d12c1 0xb444b0442b8856) (w 0x13f62c2896085a3 0x2582283cb5312c1 0x21ec03a4015802a 0x1d615f80dd0476)))) (q (q (q (w 0x199a288c76712c1 0x2582042c085086a 0x163c3a94095812a 0xf561ea89608a27) (w 0x76228ac87904e5 0x75c4b041d986b2 0x9f4205818083af 0x2840ae87b90f56)) (q (w 0x225c4fc8a4b0736 0x92c06681b1036a 0x25d470989070a9e 0x336133888a8143) (w 0x256a0c0c5ef0079 0xf402f833511fa 0x30e1ae80c280bf 0x25e2125c557057d))) (q (q (w 0x117a1acc97d0742 0x25c455e805f04aa 0x17e4bb80dd110a 0x25e212acac304c9) (w 0x90a1aec97706da 0x9d457d43a18676 0x146e1e8897c8a33 0x260a26ac4d500b1)) (q (w 0x25cc4b88ac30142 0x330c51840a192ee 0xbe01789748a3b 0x26ca155c2ab0485) (w 0x256a290c5731462 0x11402d437586ea 0x1642948c048a47 0x14a606e87f1027e)))))) (q (q (q (q (q (w 0x200c147452b957a 0x7e19f801f0f5e 0x1ee427180211001 0x8d41f4846b109e) (w 0xe8c073852a851f 0xfa64bc80410432 0x532103c09d040d 0x81c22f446b8096)) (q (w 0x25d402f89710d4e 0x90a02fc3e90cf2 0xfa44ba420793f2 0x15dc64e8ba687d3) (w 0x13a4269809d11b2 0x239c177854304a6 0x972129c49d029a 0x2c042c58ba702a6))) (q (q (w 0x5dc2f482530a8e 0x17c4b881b9029a 0x171c4bb405f87d2 0x25e402f897102ef) (w 0x13840fd405f8082 0x17e02f897e84a7 0x221429443e9891e 0x25c44ba81b901ba)) (q (w 0x156c11144e392f2 0x274095422386a6 0xfa44ba435388be 0x13a6561825a87d3) (w 0x17a41ab83530641 0x17c4c18177029a 0x25cc4bc897107d2 0x7c147405f8082)))) (q (q (q (w 0x3740e081b50362 0xcfc13687b10476 0x26d40ce84a7067a 0xa3c20782e6851f) (w 0x9b43d889f907ce 0x7cc2918444851f 0xa3c05880ad136a 0x1e1a147c26d13f2)) (q (w 0x2612190c7eb159a 0x357441b4353888a 0x7042f480a486af 0x9b406e82bf1496) (w 0x178424b8558814b 0xaf21f3c5e51926 0xf9c0508ac30782 0xdcc32d8153126a))) (q (q (w 0x17c02589070642 0x26143a08971081e 0x25d4709879f1306 0xe8c465828e8143) (w 0x238a147c219094e 0x33dc17b8785073e 0x11466983950546 0x2614207874106ae)) (q (w 0x260c35d8615051e 0x28407089710f3e 0x25d433c805f0dfa 0x284247897e8143) (w 0x7cc31e40a192ea 0x57419f833d00f2 0x2c403a84a709d6 0x1f0c4ad40798bde))))) (q (q (q (q (w 0xa6c057888b0086 0x10e11d807504ce 0x1d62f7834f00f1 0x1e6050802f00bd) (w 0x2e5c2f786471309 0x25c40c1879f12ee 0x2864c1807900be 0x28c4445839f12e1)) (q (w 0x13bc0cb80e192ee 0x25845a3897e8307 0x74c01a85470a1a 0x2844c184ef0306) (w 0x23ea01ac05f00f2 0x2f94006859b15ce 0x9c01a86710e96 0x1044b9805f00f2))) (q (q (w 0x1e624d84d0806b 0x286518852113a9 0x222c0c1c7e112e9 0x153c052419784ce) (w 0x18641e38cf6814b 0x26143a08395008a 0x6d40d8801e83e7 0x2c432e84c5094e)) (q (w 0x238c41a80a503e6 0xd4c13687b104ce 0x25d44be898312e2 0xd437e86790f3e) (w 0x12b42a781f2803f 0x99c471883500ea 0x25f44c1897106a6 0x7c4bb879f12ea)))) (q (q (q (w 0x65c01a86790dfa 0x17d408a401f8082 0xd63e18bbb109a 0x25da00fc01f12e5) (w 0x260c23580758302 0x2ca40a5401f803e 0x7e020801e8303 0x17c0f9c02b0295)) (q (w 0xa6a00fc041003e 0xcca02fc23b049e 0x103427b424f818a 0x9f43e1884a851f) (w 0xe045d842a3882e 0x222c3cf8182857b 0x2f9a190c26705ef 0xcce06e888500c6))) (q (q (w 0x7ec3e6884109c1 0x15aa1abc9fb0166 0xeac3e284090816 0x64199835703f2) (w 0x117c35383350446 0x25ec4bc8abd12fe 0x260c00f8267117e 0x1e7c3bf83210a4e)) (q (w 0x25d21b9c9710d76 0xe7c17b43818ae6 0x18ec48042f792e2 0x151c55481d3018a) (w 0x25fc4bd869b0e0e 0x1b3c36882c1051e 0xbdc3a584ef0d92 0x19d44b8839f117e))))))) (q (q (q (q (q (q (w 0x7c3cf83731306 0x134c0fd89fa818b 0xc542d8854500ae 0xaf202bc09d0a4e) (w 0xfcc05485c70792 0x11fc02b89610756 0x3cc3538bdf0036 0x25f44bd89791176)) (q (w 0x1f1c13988a10432 0x260c4bf822304da 0x314133832112e2 0x2b4200dc79f003e) (w 0x3ce0fd87ab0af6 0xf4420480a909bd 0x7e424687c50516 0x4045118961104a))) (q (q (w 0x22ec6058bdf08fe 0x149c45f897d120e 0x22844bd82670446 0x260c4bf801f04e6) (w 0x1e7c062832112e2 0x1fd200dc01b0c2a 0xe540228785078e 0x26143a087c3081e)) (q (w 0x25c44ba898306a6 0x238c44588350dfa 0x31635d801b04ce 0x96c2fa85fb184d) (w 0x74e13388e300b2 0x2ae45668a210491 0x103c41a8837144a 0xa2e00d89848493)))) (q (q (q (w 0xbac02283c7100d 0x2c1412482af00c2 0x1d040dc81710876 0xa2c4bc8617081e) (w 0x5c64b889830d76 0x340428e8b4512ed 0x1f1c1f781a7137e 0x108c207878511de)) (q (w 0x1b3c36882c1130a 0x5c463b84ef0d92 0x7c33a898312e2 0x1dba062c0c50036) (w 0x238c2fa85fb16ae 0x1d0413382df11ae 0x264c4cb898f0d36 0x103c2244171932a))) (q (q (w 0x684013800c8373 0x6e44c141a18586 0x7c0b889850373 0x1572062c0c50036) (w 0x5fc02c86d705e6 0x206442380350386 0x48c1c1881b103e 0x233402282090e52)) (q (w 0x27e455588d71142 0xb5c13382730dfa 0x5c4136874101ba 0x26444cb898f15f2) (w 0x6e41454171932a 0x7c00d80c502e2 0x1c3417d85088037 0xf041e384570f5a))))) (q (q (q (q (w 0x6c4b940c58d36 0x17a45ae893a8037 0x13e44a0803d0ae6 0x99c4458d871c42) (w 0x25c44c181ab00ea 0x16b400d8abd034e 0x2d3c038813282e3 0x22dc0b1800d04d6)) (q (w 0x245c6c380b9177e 0x17a40518931154e 0x25144eb803d0446 0x260c13385ad02e2) (w 0x6c55e89710356 0x3a423e4071834e 0xf1c53940a39482 0x19a45d781ca81d3))) (q (q (w 0x12444bf897b17be 0x9cc45084c308fe 0x3743f8813f013a 0x2582099c29b02a6) (w 0x2b5405941638192 0x178423a85990f9a 0xf42f485f50bf6 0x324436847d0a02)) (q (w 0x54c00c8527062a 0xdda064c2670446 0xeac204840b01d2 0x3244b081f9104a) (w 0x4cc3398ab112fe 0x25c44c1879f0036 0x1fc409f829b0642 0x1d4038801f01ba)))) (q (q (q (w 0x6c0f989851306 0x46c0308bb0803f 0xe542a885df0792 0x4fc00c8971081e) (w 0x20d43f88abd0536 0x7c2e2826701ba 0x56c71440719306 0x2af414d85510bbe)) (q (w 0x103c1a98395078e 0x99c41a804512e2 0x6c4c1807112ee 0x1ba00fc01f0efe) (w 0x70a038c25b0bd2 0x2a428587ab01d6 0x3261338835008a 0x6e00d81f3003d))) (q (q (w 0x25ca00fc8f700b9 0x1e8c00dc0410036 0x3a6245880080bb 0xdd2099cc170c5d) (w 0x9945c580430f86 0x99c445897512e2 0x25fa021c0dd0382 0x44e4b889850226)) (q (w 0x17842f285890fad 0x6e614a828482e3 0x70e49a86390c5d 0xd944c28813097e) (w 0x70a0e5c4ed0f42 0x2eb4253865b034e 0x3427681cb12c2 0x5c42f089070b2e)))))) (q (q (q (q (q (w 0x25d410c8c93014a 0x3743f889830096 0x28c44bb40a582a6 0x25c427180a502e3) (w 0x2964c182671116 0x222c052805f0069 0x25c44ba898304ce 0x1e9c12a405f8f4a)) (q (w 0x1e94271805f0056 0x12c0a680e080bf 0x17e3d2898300be 0x5ca052cd170329) (w 0x7f43ec40e188fe 0x40e023810319d6 0x261202fc04100bd 0x25f44bf88250b5e))) (q (q (w 0x65602f87a11176 0x15940068cfb0f31 0x9c3188d010b36 0x2fc0818cf48387) (w 0x70c0d38ab50536 0x1fa081c21904de 0x134c19d81031742 0x1b4c52e86c101a2)) (q (w 0x3f44bb8043130a 0x25ec13b88ad032a 0xb1c4bf8345120e 0x9b43d8896112fa) (w 0x1043d0805f0ce6 0x171c038897680ff 0x1fc068cabd12f2 0x39bc07d407f8082)))) (q (q (q (w 0x1e940a5410392f6 0x40c07ec0fd032b 0x99c471897f12fa 0x40e4c2805f0ce6) (w 0x72e2a2827b0439 0x25d461a869b01a5 0x2e4c16084d30396 0x1fc4be88bb01f6)) (q (w 0x99c45f897f12f6 0x27402f8277115a 0x2614081813f01fa 0x17c33980dd0fe2) (w 0x270203fc0d10f42 0x249c05940d180e2 0x2ce3d987cf0ae6 0x2ca03fc04100fd))) (q (q (w 0x13bc4ba844d015e 0x25fc55e813309a6 0xe7c06e888b0382 0x1fc18a805f0cea) (w 0x2be0d881b5034e 0x2af44c1802b02e1 0x2bc3d282671116 0x11d40af40af8f42)) (q (w 0x32bc2fa83c30bf6 0x108c34d876d0912 0x10a059c7a51306 0x104c05985c51736) (w 0xb041bb85df0236 0x19d40ec88b9130a 0x641cf88d7117e 0x1fc409f897f12f6))))) (q (q (q (q (w 0x2bc02f829b01ba 0x2d62021c7a100fe 0x222c0a98d75183a 0x10c3d282670536) (w 0x249c1ab4043815e 0x222c27185270666 0x25e419a8019073e 0xa6c06e87f1027e)) (q (w 0x1fc4bf86bb062a 0xe02021c043015e 0x92a057cabd0e96 0x7ec3dd40b38bf6) (w 0x260c059884d10aa 0x25dc05185a30f4a 0x1d2c4bc833506da 0x27405680a909ce))) (q (q (w 0x119c09f8975120e 0x222c3f880af094e 0x1aec33a839f01ba 0x17e4bf805f12c2) (w 0xbc27781c301e9 0x2af449a82671116 0x652017c1a70356 0x1c44bc40af8056)) (q (w 0x10c02f802f015e 0x1e740a5402f80fe 0x25e4017817681a7 0x1fc021805f015e) (w 0xbe4b887a70082 0x124447b8411003d 0x363c1c7401f88fa 0x17e1a289068087)))) (q (q (q (w 0x256203fc74103a5 0x2be4a989031ace 0x24a2017c02f0455 0xf4207ec5e9029a) (w 0x233439685771192 0x3f4492410384e6 0x4ce1b2896081fb 0x25820afc3150539)) (q (w 0xa444b04177852e 0x6c653789608357 0x25820dac31505c9 0xd7c4b041c385b6) (w 0x86619789608413 0x258206fc31501bd 0xcac4b040cb8196 0x8ae1498960843b))) (q (q (w 0x2582124c32912c1 0x2c844b0424b902a 0x9ee591896084cb 0x25820a0c14112c1) (w 0x35ac4b040038006 0xa3e32b89608517 0x2582148c3151765 0x2b1c4b04293944e)) (q (w 0x26604c8960852b 0x258214bc4cf12c1 0xf844b041e783ce 0xabe6548960853b) (w 0x258213cc27912c1 0x2ef44b042bd8fce 0xb5e6398960858f 0x2582116c22d12c1)))))))) (q (q (q (q (q (q (q (w 0x280c4b042db9ac6 0xbce1aa896085cb 0x258217bc82b12c1 0x20c44b041a98352) (w 0xca66c889608643 0x2582195c66712c1 0xc543c7432f94c6 0xd162d289608667)) (q (w 0x25820a2c14512c1 0x4444b043538a06 0xd563a289608223 0x25821abc79b12c1) (w 0x1b9c4b0435f940a 0xdce4b6896086cb 0x25821bac93f12c1 0x28ac4b0437794ce))) (q (q (w 0x36e18a80da871f 0x25821cac6f712c1 0x20844b0439f9416 0xf4e1e989608793) (w 0x258217ec2fd12c1 0xc5438c43e1971a 0xed61da896087cf 0x25821f4ca7112c1)) (q (w 0x120c4b043ef9662 0x5ee0bd896087e7 0x2582204cb4d12c1 0x22d44b0440b8b7e) (w 0x103e5438960881b 0x2582208cd6d12c1 0x2f944b043318662 0x30e06189608827)))) (q (q (q (w 0x258205dc0bb12c1 0x5944b0441797e2 0x62618a818882cb 0x25820c7c18f12c1) (w 0x2144b041938326 0x85610a8960810b 0x25820c6c18d12c1 0x28044b040b7816e)) (q (w 0x2f605e8960862b 0x25820ecc1d912c1 0x72c4b0405780ae 0x93e12789608397) (w 0x7a21dc8f312ed 0xa1c4c4444595e2 0x115e583800c889b 0x225a22fc4c11215))) (q (q (w 0x180c2ee4207840e 0x58c24f8395002e 0x273c2b989ae88d7 0x12d223ac2671116) (w 0x1d32241c6d3083a 0xd1e1a3803d0b56 0x53e24e8a1f029d 0x372245c5e90d79)) (q (w 0x26f41eb449b9372 0xf5e4af89b5122e 0x34c2110c9a90441 0x6c4a444b582ee) (w 0x25ca00dc001005e 0x6c3ce802f0226 0x2d84254401b8082 0xec44d341138b62))))) (q (q (q (q (w 0x27e418f843d1342 0x1744a443b184da 0x6e000801b005e 0xeac13388bf0189) (w 0x151c378402f83f2 0x1f04687811480bb 0x120a254c88b11c6 0x16641694483873a)) (q (w 0x12fe34d864485a7 0xfca1f2c3e50035 0x130600d867504a2 0xfa406784f517b1) (w 0x82444e82e50356 0x1b42158371050a 0x130412889730036 0x1b3c27781968983))) (q (q (w 0x19d41f988c70dda 0x6c260845300da 0xe040c58d748987 0x1b446386ed12fe) (w 0x6c133888b08a6 0x114c3d484c30982 0x2c9c22b418b8982 0x1b41f784ef0396)) (q (w 0x13bc0eb86750036 0xe064ba81d78036 0x2cd439a8a830fa5 0x14441f480cf013a) (w 0x130600d87f703ae 0x1a0438582fb0545 0x222c45f83d50486 0x17ac2f689f91142)))) (q (q (q (w 0x30344358865007e 0x6c243854d13ba 0x338c2038980807f 0xbfc36886fb08b6) (w 0xcec1f9806d0006 0xfc4bd42a38036 0x19a42a682a309a6 0x25fc00d833b07e6)) (q (w 0x24d400682c712ee 0x130417281d503c2 0xfcc3fb806d0702 0x62c3d2879d12e6) (w 0x1e944f4801b0986 0xc143cb403f8316 0x18ec71088490eba 0x6c0ea843914b2))) (q (q (w 0x177400b85e48317 0x28d4434803d0bd2 0x320c52082ae8547 0xe7c0268017081e) (w 0x18b419d83bd1162 0xc7c22c850f050a 0x101c21983f50f26 0x2742157c01b05a2)) (q (w 0xbee26983231462 0x21ba17fc01b08ca 0x25ec4bb82ff05f6 0x212404d82a3055e) (w 0xb4416082671116 0x26e00d818b0386 0x20c14e833b0979 0x20e58382f1072a)))))) (q (q (q (q (q (w 0x56c11183390645 0xa6c4c1897b12fa 0x20c4bb8949027e 0x69c0f0800d001e) (w 0x149c0e182670136 0x292c3d082c112e6 0x25fc00d803f04da 0x38843628d04801f)) (q (w 0x10e41a88a590c76 0x18ba041c01b03aa 0x40c269837d14da 0x26e45d801b07a2) (w 0x17a424c87fb1af1 0xa1c4ba834f0a9a 0xa64451869b1816 0x25d437189768207))) (q (q (w 0xa6445189830206 0x26c0f0800d12f6 0x25cc4bf801b0582 0xfc3d0800f08ea) (w 0x20a007c01b0386 0x1e8400786ed0316 0x5f4226400f807e 0x25ec4be89071816)) (q (w 0x99c4b9897f0446 0x1e8437682991146 0x1bb40c180839306 0x222c3d0800f118e) (w 0x3e00d803f04ce 0x26e4e686d302fd 0x11fc2a28b1b08ad 0x19ac1e88bdf09a6)))) (q (q (q (w 0x70c16082991146 0x2762081c09b0036 0x5c20bfc9cb01f6 0x99c445817f0206) (w 0x1044be897f0582 0x5c607d89848207 0x5c40c1c48f1359 0x27520c5c97f02e3)) (q (w 0x3ec4bd417f82fe 0x62c4be40fb930a 0x40e16081030082 0x22740be833b0991) (w 0xa8e60582871312 0x260c1518c591399 0x99c47188bf12fe 0x6a157c2991146))) (q (q (w 0x744044117822e 0x27409f823b0232 0x8c19d82eb0662 0x2f7c4a78937050e) (w 0x22fc335869b1816 0x228c1368a4b04ce 0x62c0c183e50532 0x15cc4ea402392fe)) (q (w 0x24d406c80231366 0x222c4be82af022e 0xfc007810304ce 0x10040ea80ee8047) (w 0x25f408183cb080e 0x8c4bf89830036 0x1e94007c03f001e 0xa3c38f8ab28047))))) (q (q (q (q (w 0x3be00d80ed080a 0x25fa081c79d001d 0xb0407d411781f6 0xfc07dc97d12fe) (w 0xe1c00d41038206 0x62e6d4801a8307 0x6a143c4290035 0x10c400d42af8866)) (q (w 0xb6616c801a85e3 0x6a170c2e10035 0x326400d406d80da 0x78e0f1801a85f7) (w 0x6a0f0c1e10035 0xfec00d41d583aa 0xc8e1fb801a860b 0x6a0e8c1d10035))) (q (q (w 0x73400d4331885a 0xce61fe801a839b 0x6a1a7c4010035 0xffc00d43518806) (w 0xe1e21c801a8703 0xb3a1cac4050035 0xf941c142cf87ca 0xb2e1f282ca8707)) (q (w 0x6a168c2d10035 0xde400d41c38386 0xf561fa801a86f3 0x6a1fac4370035) (w 0xfe400d43f7886a 0x92e125801a87f3 0x6a1fdcb9d0035 0xc00d43fd964e)))) (q (q (q (w 0xa2e145801a8007 0x6a1ffcb1d0035 0x120400d4401942e 0x101642c801a8807) (w 0x6a214cbf70035 0xfc400d442d88c6 0xa3e147801a87e3 0x2022218cc8f0035)) (q (w 0xa4c00d443387ca 0xe2e1c5801a8527 0x6a21acadb0035 0xf8c00d40998132) (w 0x10de1f288e887c7 0x6a21cc8c30035 0x283c00d444d9b46 0x118e574801a88af))) (q (q (w 0x6a23acac10035 0x121400d4425884a 0x1196232801a8903 0x6a242cbb50035) (w 0xaf400d44878fee 0xb1e163801a857b 0x6a24ccad70035 0x2f0400d42d785ae)) (q (w 0x8b6116801a8983 0x6a261c9050035 0xb9400d44c5978a 0xbce179801a85cb) (w 0x6a213c3e5084d 0x257400d44c9996e 0x134655b801a899f 0x6a26fcc690035))))))) (q (q (q (q (q (q (w 0x5400d421b8436 0xcae195801a802b 0x6a180c3010035 0xccc00d40a7814e) (w 0x13866ff801a8667 0x6a271c8af0035 0xd5400d44eb93e2 0x13b6557801a86ab)) (q (w 0x6a067c0cf0035 0x21c00d44f7921a 0x140e5be801a810f 0x6a1afc35f0035) (w 0x2b2400d436586ca 0x1436569801a8a13 0x6a290ccdb0035 0x38fc00d442b8856))) (q (q (w 0xdde1bb801a8a47 0x6a294ca590035 0xe3c00d452b8dde 0xbe617c801a871f) (w 0x6a296cb4b0035 0x28bc00d452f8dd6 0x14ce4c6801a8a63 0x6a29ec73d0035)) (q (w 0xdc400d453f9622 0xf861f0801a86e3 0x6a1f4c3e90035 0xf9400243ef87de) (w 0xf961f9801a800b 0x6a1f9c73b0035 0x102c00d417b82f6 0x152635f801a8817)))) (q (q (q (w 0x6a1c6c38d0035 0x103c00d40ed81da 0x13e027801a881f 0x6a061c0c30035) (w 0x63c00d4417882e 0x25604a801a831f 0x6a042c0850035 0x144400d454b9636)) (q (w 0x85e10b801a8a23 0x6a05bc0b70035 0x2a2400d40e381c6 0x9ee13d82848037) (w 0x15464b9850f12fd 0xc7c53e455982fa 0x1b5417582ed0e16 0x302175c267117e))) (q (q (w 0x10ca060c11b023a 0x8ea030c06105d6 0x1a7c10184cd19ea 0x115c5b98295013a) (w 0x4bc094828504f6 0xe5429683f70e3e 0x46e0ea80ed069e 0x3b408ec44d04f5)) (q (w 0x25f4724893485d7 0x238c08d8973130a 0x8c081879d04ce 0x72a08dc03f001e) (w 0x240c5c9817d09a6 0x257c4ab89430cd6 0x46c4ac894d12aa 0xa6458f8267117e))))) (q (q (q (q (w 0x3c01181030f3a 0x123c4d7411b807e 0x10cc03081708867 0x292c09f80190f3a) (w 0x69c14d80c104da 0x18613988cd01de 0x268c4eb82611281 0x5c403084d482e3)) (q (w 0x46c07781a703aa 0x3c01181030f3a 0x19ac2a44061807e 0x1bb471181dd03aa) (w 0x1e74030816712fa 0x238c58f800f0046 0x3e01f82670532 0x52c1d3878b0171))) (q (q (w 0xc14351814a8047 0xfc00786730046 0xbec2cd81508047 0xa14104839f081e) (w 0x1860e182d10a7e 0x18418286a31ae9 0x2614726897c80c3 0x1ea205cc299163e)) (q (w 0x19cc133888b00c2 0x8e011800f007e 0x11f424a8e1500b1 0x68a030c72509ca) (w 0x9d40a98cf50eea 0xc140ea829b0e72 0x28a402c4103834e 0xad428980610206)))) (q (q (q (w 0x11ac1cf82b703d2 0xa14262800d160e 0x19cc01187a507e2 0x70c168800f007e) (w 0x1a8c1828bf28047 0x40e0f483d280c3 0x106a011c023032d 0x1a8c55882fb031a)) (q (w 0xfc33980d3004e 0x50c00640d3801e 0x35d407ccd8701f2 0xfc33982671116) (w 0x46e0698027001e 0x250c13d84cf120d 0x25f40068973160e 0x99c45f897f130a))) (q (q (w 0x46c1f887a5098a 0x8c007803f0ce6 0x3e0cb80d3004e 0x3e43b088d5079d) (w 0x8e1d783a71b0e 0x25644af808112ad 0x25cc1308934807f 0x1040074081930a)) (q (w 0x158c3588214801f 0x165c2918b73197e 0x30c17882851aea 0x99c445840f00da) (w 0x11642ff89a481a7 0x2a6c01e88b1123a 0xc041db8d750b2e 0x101c133888b01a6)))))) (q (q (q (q (q (w 0x1e9c1c0840f0f3e 0x4042a140d3801e 0xe7a080c49f01f3 0x4040a5411b9112) (w 0x2a8a069c0d3160e 0x117a080c9771586 0x50e19d8369063e 0x22ec4c284230e4d)) (q (w 0x9cc466879f02cf 0x3c0698ab30aee 0x3a069c06d0386 0x1e9c04041718f3e) (w 0x69c0ea800f02e2 0x22f423e40d381a6 0x5c65838b011132 0x5c4080c5150201))) (q (q (w 0x15dc2cd858f001a 0x1a8c0e1800f02a2 0x34e036867301a6 0x222c2f782ff1395) (w 0x7244bb8267007a 0x5c623283ff16e6 0xb042078bfd026e 0x34c1ea83050386)) (q (w 0x22ec28d41c980da 0x1c94269806d0582 0x34c18281c9160e 0xad644189ca8393) (w 0xad43a08c1b1399 0x10bc466872d0f3e 0x724559857704e6 0xdf40e1806d001e)))) (q (q (q (w 0x4020e4c0d3060a 0x2acc03081018aee 0x72417d832b0236 0x19cc069830507aa) (w 0x186007806d0386 0x101c1c783670285 0x34e0eb8339072a 0x110c10582030219)) (q (w 0x1e9c0bd411b8f4e 0xac408d85690c6a 0x11b414283ff113a 0x14b40768a81026e) (w 0xb9208dc51109da 0xd94069811b0e26 0x3c061867506be 0x25ca069c1d700c2))) (q (q (w 0x193208dc9f90486 0xb1c4bb811b112e 0xcec1b38369001a 0xddc20381e1071e) (w 0xfa20a1c339072a 0x22746cf81ab090e 0x62c1bc846d050a 0x30c0eb80d30286)) (q (w 0x852069c061001e 0x18c45b981110a6e 0x4dc236828504f6 0x14b407780ed072a) (w 0xabc14241118186 0xd9c3cf80808287 0x4440d381d505ca 0x34e0698061001e))))) (q (q (q (q (w 0xcec1b3811b04d9 0xce41ca8407071e 0x1dc08084288223 0x6ac00683ef0642) (w 0x11b4142889d1c7a 0x34c088818b06f2 0x18600780c300c2 0x2ee1b4879f0175)) (q (w 0x3a030c04100c1 0xd7a007c0610f46 0x18633a84ed0f22 0x28c5208517020d) (w 0x32740268c8307b6 0xaac1de88b102fa 0x101c4bf8285048a 0x27e414783810932))) (q (q (w 0x354a051c2d104da 0x1e844b980a3183a 0x97c48340a3881e 0x44c0be897f1b66) (w 0x99c445828f0146 0x16c2051c00f00c2 0x2c1c0b580d3806e 0x40402080a28203)) (q (w 0x28e0078061051e 0x7a46a9848b120d 0x103c089818315d6 0x44610e82671116) (w 0xeb40b985e919d9 0x2424f839112ee 0x252420383810222 0x8fc18f83bd12fe)))) (q (q (q (w 0x21ec4fc8973097a 0xcec13687a101ba 0x8742d8847f16c2 0xa3c00780610146) (w 0xe1c626804e8223 0x2d8408882390dda 0x1e8414780a3043a 0x20a027c00f00c2)) (q (w 0x184027834f070e 0x3982030c197009f 0x25f44998e2317de 0xa6458f82c100c2) (w 0x19d402780990f42 0x65a030c00f051e 0x1841a783870dda 0x25fa027c04f0f42))) (q (q (w 0x45c4be40618796 0x13c1f280fa8107 0xa8c04d40a38cea 0x3ee203834e8137) (w 0xf944be898300c2 0x13e02780a30cea 0x25e449a81ad05e9 0x101c1c389731292)) (q (w 0x88c08189068147 0x28c20b832b12e6 0x3c4bf82670f42 0x4460208983009e) (w 0x404207853d1ae9 0x3c29f82850412 0x1b433982d107de 0x17bc12d89788203))))))))) (q (q (q (q (q (q (q (q (w 0x4043d441139306 0x444133888b009e 0x2c1c08e41018082 0x44620080ed001a) (w 0x44208bc17d0a81 0x65c02783ef0202 0x11fc02b404f8082 0x4fc14d8bdf0032)) (q (w 0x25244bd89791176 0xa64451826d1496 0x1b413381a70446 0x1e844b9898312fe) (w 0x16c202bc04f001e 0x34404e866b1c2e 0x228c1368a4b027e 0x2bd406a40d18532))) (q (q (w 0xfbc068897681ab 0x16c42f780e081a3 0x35409f809d01a2 0x21ec1368a4b07de) (w 0x5fc068c97f01ba 0x69c007805712fa 0x15e036804f0582 0x35629e8163081d)) (q (w 0x19cc14d815300ea 0x13c0d3894900da 0x15e020898300ae 0x142419d8c051825) (w 0x37405188bf110a 0x134c36586d104ce 0x19d41f286cf0f42 0x26c4bf40e1834e)))) (q (q (q (w 0x22fc4c1897d0f42 0x38414c88a304ce 0x26e007804f00ae 0xf24006832d01a5) (w 0xfbc05184030526 0x404068897c8203 0x69c00780e10136 0x26e02b8983009e)) (q (w 0x9ec04e806b1291 0x1ae0d3837103b2 0x25fc15f8385133d 0x2c1c01b85430a8e) (w 0x100c19d82fb0792 0x28c45f85090672 0x3c4c183ef04ce 0x13c02b809b00d6))) (q (q (w 0x15c027806b0f52 0x4fc05740378136 0x10ac13d809d02fa 0x2c1c069406b86e2) (w 0xce420182fb0792 0x34405187a881a3 0x99c525888b00d6 0x3c04d803704da)) (q (w 0x15c1f7804f034e 0x2fbc4ba40378082 0x262027c97b12f2 0xdc0cb40579612) (w 0x21d44bc40378082 0x1ae4bb80dd110a 0x1eec19a895b0d79 0x56c0ae897f13f6))))) (q (q (q (q (w 0x22c09f806312f2 0x9b4525897700d6 0xda031c2671116 0x45c483406b8f3a) (w 0x1646b384d30a8e 0x25f445d89851726 0xa6458f82671116 0x25fc4bc867507ca)) (q (w 0x25e204cc06b001e 0x2740e5809b96f6 0x9b40738a4b027e 0x25243d2806d0746) (w 0x3c0368111034e 0x28e01b809907de 0x3400b818d179d 0x34e56c853d01aa))) (q (q (w 0x25f42a986d31a1d 0x16412d85ed12fe 0xe8c5668979130a 0xfbc3b180d312ee) (w 0x11f2069c6730f4a 0x9ec2f2886d074a 0xfdc3ba80170dea 0x2f1c46d820103fa)) (q (w 0xc8c0f2873902a2 0xfc408880d117b6 0x264051867301a6 0x1ac01b800f07de) (w 0x5201bc041032e 0x96c0e989f90ed2 0x260c4bc897304da 0x1aec37e87a7130a)))) (q (q (q (w 0x3c01b879f00da 0x1e9c4f480370f46 0x1e7c01b4015806e 0x27e41cd89a880d7) (w 0x17ec2fa8449109a 0x1642aa826d12e6 0x261448387a704b6 0x2ec4a4898312f2)) (q (w 0x5403580370186 0x5b401b87a3001e 0x202c1654099806e 0x2ac01a832705da) (w 0x25d44c28423009e 0x292c4bc897d1306 0x2c7c133888b04da 0x3c03589490532))) (q (q (w 0x2252027c0150132 0x96c0fd82470bde 0x25d426d87c31776 0x222c4be898312f2) (w 0x3c027894904ce 0xdc3d180150132 0x5f4267400f8082 0xa141fa82d6802b)) (q (w 0x3e000800e806f 0x1b420785971565 0x1ae1d48978809f 0x25f204cc0ed0509) (w 0x101c030c98300c2 0xadc158889c8147 0x9401484388157 0x103c08182848053)))))) (q (q (q (q (q (w 0x10d414240c385a2 0x356311897681a7 0x1fc409f80190535 0x78c006401981ba) (w 0x1e8403040e183c2 0x156c05a4101880e 0xcec0f482431216 0x18205ac22b1aee)) (q (w 0x156405a82850932 0xb4413689f90202 0x19dc0078b2912ee 0x2d61c08407019e) (w 0x772081c3f3035d 0x1bb40288529096e 0x101c05a897d0206 0x146067897f0702))) (q (q (w 0x2d606781010701 0x11fc080cac302e5 0x21ec20385591722 0x19dc594897701ba) (w 0x21ec08089768207 0x40c1c0410181ba 0x24d205ac0cf016a 0x27a4081c0d90a06)) (q (w 0x1460078051016a 0x20ec2cc8b6f0e6d 0x9e44c18075029a 0xe3406787a10a7e) (w 0x35dc1d08972816b 0x8ac136855913f2 0x101c05a87a90992 0x40c3d440b58702)))) (q (q (q (w 0x2d600780b504c6 0x103a081cc4912f9 0x3c028837f016a 0x141c207405185a2) (w 0x44633b800f016b 0x2740354117819e 0x95402789350822 0x126400d82850456)) (q (w 0x19dc0e182d1001e 0x1444a481170012 0x33c2038061019e 0x31a00dc0410702) (w 0xa645558b1f0fc2 0x24d433480d901ba 0x1e8429f850316fe 0x143c4b9404f819e))) (q (q (w 0x9544bf85990186 0xe043c68bcd080e 0x14402787a90932 0xe54020801b0582) (w 0x3c209840e8037 0x282027c06d0cee 0x442028c0dd1556 0x13e4080406180da)) (q (w 0x2ca434b8c8d08fe 0x8ac09b806d0cee 0x6c0278183050a 0x2e2050c00f05a2) (w 0x44c232897f09a6 0x19dc59489770582 0xf5402780a100da 0x25d2027c00f0036))))) (q (q (q (q (w 0x1a5c04e847f044e 0x2acc142822b0822 0x3c03081370306 0x70433b81c305a2) (w 0x6c027806d01ba 0xab414e404f8082 0xdfc12a81f70946 0xf5402782fb0656)) (q (w 0x6e00d800f0386 0x3b4027c42b0509 0x6c030c00f062a 0x25cc67a82368143) (w 0x2e64a482750336 0x1152061c1ad1339 0x101c2ac40c783d2 0x28400d834f05d6))) (q (q (w 0x26629880988037 0x65a050c04b0bc1 0x10b200dc0410036 0x1e9c00d40d9862a) (w 0x152c68685228203 0x191a088c14d03de 0x44e4c189851586 0x4460888117880e)) (q (w 0x1b433b8413081e 0x8645c8411d801e 0x546036849d0fa2 0x4740368677022e) (w 0xb6c14284990702 0x6c0368677001e 0x1a245c8411d85a2 0x13620adc06d1aee)))) (q (q (q (w 0x60c08e415d9802 0xb6c1428413081e 0x19dc168801b001e 0xd1427d411d80da) (w 0x19dc0e1800f081e 0x165c08b416380da 0x6c559879f02c6 0x476036811d0386)) (q (w 0x27644e381ad04c1 0x5ee49a8505134a 0x5fe4bb835912e9 0x252408e82f102f5) (w 0xa140808381080e 0x1b433b879f05b6 0x476168800f0036 0x25e449a81ad0c9d))) (q (q (w 0x6364a4897d12ea 0xa140c18409081d 0x3c00d867705b6 0x104036811d05a2) (w 0x179c3768112823b 0x85c20682970d16 0x4dc0978407050a 0x13b4076852d00c2)) (q (w 0x6c1b98099019e 0x14b2089c11d001e 0x264077834f0222 0x2522077c67706e6) (w 0x101c14283f702f6 0xdcc04c834f01da 0x1544cc409981de 0x3be4d0890b133a))))))) (q (q (q (q (q (q (w 0x3c00d81010131 0x2660208113023a 0x16640a6874f1799 0x3f40c881da8203) (w 0x21cc2bb8afb19ea 0xee41db8275179a 0xb441428701010a 0x14744c240fd92ee)) (q (w 0x50429c871d0da2 0x3f40c986ab1112 0x1b405d87a70cf2 0x25dc203816505a2) (w 0xbec4c1879f0202 0x2640b2840f082e 0x2ee0e1801b001e 0x3f60c980310281))) (q (q (w 0x2ec0e18bf30295 0x290a080c09900da 0x1aa43878715012e 0x103c0bb8353017a) (w 0xee45e685990b16 0x70c168800f05e2 0x1c7407b82a6812f 0x11ec430896707be)) (q (w 0x103c2cc8bcd15de 0x1aac44480fd01ae 0x4c04b82850326 0x6c007879f0f4e) (w 0x13fc04c838105a2 0x1c7204bc06d0386 0x129423b8b8712ce 0x1aac444814101fa)))) (q (q (q (w 0x63417882850456 0x1e7c1c08101012e 0xb44036801b001e 0x3f419540978176) (w 0x70c00783d505f6 0x2ec02080968177 0x41204bc01b0132 0x1a644588cf5124a)) (q (w 0x15dc0f6851f0a32 0x18bc4df897702ea 0x2ee38083210c62 0x25f44ba833712f1) (w 0x92c03b80bb1292 0x24d40bb82fb08a2 0xc3c1fb889d0076 0xa14236809d1306))) (q (q (w 0xd3c076839505d6 0x1e7c04b83730802 0x3c00d80990f4e 0xee33b81808037) (w 0x254a04bc00f00da 0x39c479409986da 0x18e03180988177 0x19dc00781e10169)) (q (w 0x28204cc06d0036 0xd14207812d026a 0x1b433b801b001e 0x374442809901aa) (w 0x1b400d81a7012e 0x112c4a440978082 0x5dc2098099817a 0x69c00781e1081e))))) (q (q (q (q (w 0x25c03686770036 0x3c0a8814a816b 0x2f605a806d0cee 0x4b409a8c1d0bc1) (w 0x6c0078345081e 0x2f40bf806d0cee 0x25c0b6806d016a 0x103c69b814a812f)) (q (w 0x2d6007801b06fe 0x25cc561841f0cbd 0x24d405ec73f130a 0x103c10d8d3707c6) (w 0x2d43d3879f02ca 0x3c04b801b07f2 0xd4c55f8a5a816b 0x95406ac41b161e))) (q (q (w 0x2d400d81e1081e 0xe207bc097001e 0x1fc40a9813f013a 0x1c3207ec0dd0536) (w 0xf6445f809d1af2 0x153464084db1316 0x25cc4be897512f2 0xd4c33486991292)) (q (w 0x3032080c1770a0e 0x25f44ba897909b6 0x17842f385e908fe 0x404207812d026a) (w 0x6c16081a712fe 0x3c3d080b500da 0x3de05a825501ee 0x3c0f080d5081d)))) (q (q (q (w 0x4fc04e828a81ab 0x22cc51e8a4b0676 0x26144be8c470da6 0xd4c33486991292) (w 0x40603682c10a0e 0x4164ba825912f1 0x4464be8949130a 0x4164c2810512f9)) (q (w 0x2f6c49a86690221 0x354080840f0436 0x6c1fc81a712fe 0x25c05a800f00da) (w 0x1444bb40d581ee 0x202028c0b501aa 0x5dc04c40d583aa 0x6c1fc81a70436))) (q (q (w 0x3c04b8051016a 0x1443d3879f0102 0x146020801b034e 0x3419d81270171) (w 0x5f422a82950156 0x9ec142809d00e6 0x1e842688407055e 0xdd400d88230a62)) (q (w 0x151204bc051001e 0x14cc24083c90512 0x25a04cc3550806 0x8ac22a82b91076) (w 0x26429882af050a 0x3c1ba80e109a2 0xa1204bc0510036 0x3643d440ab850e)))))) (q (q (q (q (q (w 0xc1c0398cb0816b 0x3c1ba8d9f001a 0x26404b80b48173 0x3c1ba80e109a2) (w 0x6a04bc0510036 0x3f44a440b581c2 0x5dc01489890062 0x6c0d3800f016a)) (q (w 0x336428640b580a2 0x179a06cc45503d2 0xe8c0a988cb0ffe 0xa244a482550536) (w 0xce4299837d0872 0x19a40d387a10992 0x36426880b500ae 0x3c00d8051012e))) (q (q (w 0x2ae21580aa81ef 0x40609681350bcd 0x25c06c80ab0f51 0x3dc007801b00a2) (w 0x179c57d8cf48157 0xbcc4a4829b02a6 0x11ec2d087a90266 0x10e400182890df6)) (q (w 0x14cc2408283075a 0x13ac19c840309c6 0x36407b80ab0a12 0x1440d3800f09a2) (w 0x6c04b80b500ae 0xe1c5a184ea812f 0xcc42a840ab8f42 0x2bd403440d9880e)))) (q (q (q (w 0xce41be80fd12a6 0xe244bb80ab01b2 0xa46cf89890062 0x2420581771b96) (w 0x69c00780b5012e 0x32014c0510036 0x141c006406986ea 0x6c00781e103c6)) (q (w 0x1a204bc0290cee 0xea034c1cd03a2 0x63201dc00f0052 0x188c4bb834509a2) (w 0x19dc00d81a7001e 0xec06e8885012e 0xca400640298052 0x3a01dc00f1a6e))) (q (q (w 0x45c04c406980d2 0x3843cf803b00d2 0x144014801b06ea 0x1c5c0d8403b801e) (w 0x5dc034c9890062 0x7840f182e5001a 0x3c02880290036 0x22741b480d6812f)) (q (w 0x79408082891312 0x2ae02b84d10652 0x2ac3cf81170a11 0x144014803b012e) (w 0x23cc0ae40b58036 0x221c203811a81b3 0xca40f280d90806 0x25dc05a833b06ce))))) (q (q (q (q (w 0x25c0d384d10156 0xa43cf801b0076 0xc944a440ab80a2 0x16cc4678a4b016b) (w 0x25dc178833906fa 0x10344c18389050a 0x102c0bb8dcb1312 0x15c334879f0156)) (q (w 0x6c0d3803b012e 0x3c028802906e6 0x3c1ba80e08077 0x2ae0a1829280af) (w 0x4fc3f580bb12f1 0x34dc4a489770177 0x69c71e8d9f013a 0x6c0288057001e))) (q (q (w 0x100c0f381e481b3 0x36409e84d1022e 0x6c1ba80570f3e 0x19dc00780510052) (w 0xd140bf40298076 0x6340e681d1001a 0xec33b8029012e 0xa6020801b001e)) (q (w 0x3c18a8371009d 0xce415787a88077 0x540be827b0316 0x2ac1418036809f) (w 0xde00784551b3e 0x2bec2f78cf504b9 0x25dc41182bd0f96 0x9ec1ee854712de)))) (q (q (q (w 0x1cc17b8ba91676 0x260c1ba81a700f6 0x2f3202bc2751292 0x3406881350f1a) (w 0xdc5a1805705f6 0x38401d804f09a2 0xa404a805106ea 0xec3d4801b001e)) (q (w 0x1ea2027c02900a2 0xa4028803b006e 0x4144bf40378036 0xce439c82af0cd2) (w 0xd6c142818b07f6 0x2524268893503d2 0x3840278051006e 0x3c01480950036))) (q (q (w 0x125c30485dc80af 0x1d5c1f5847d1872 0x4c29287970eba 0xc2c18482550ae2) (w 0xa1413284810672 0xdc5a189890456 0x13c02b8cd90076 0x6c00780e109a2)) (q (w 0xd22009c0510052 0x25d44bc8973083e 0x4c4bf898512fa 0x69c26880e1126a) (w 0x254028803b0036 0x4e014804f001e 0x1a5413487fb04a9 0x5dc6cf89890062)))))))) (q (q (q (q (q (q (w 0x6c02780130012 0x68a009c00f00a2 0xab434a83dd04d2 0xc401281df1686) (w 0x5dc4c48b35005a 0x6bc0e684d11b3e 0x3c00d80130472 0x4e02880290076)) (q (w 0x2b9c338882d1b3d 0x2f45e6402d801e 0x34dc0e68135126a 0xdd40f382fb001a) (w 0x3c009879f0076 0xde00d80510052 0x1a2c5e685e70179 0xde40968135126a))) (q (q (w 0x22746cf84d117b6 0x3c009879f0076 0x13e00d80510052 0x3bc12181871069) (w 0x15dc09a800d06ee 0x252419c8bcd080e 0x13c4142818b07f6 0x69c027833b06d2)) (q (w 0x1e7c01683730076 0x144014800f0026 0x367a014c0370036 0x3c004817700d2) (w 0xa426881ae805b 0x6c0288013005a 0x1a5c10c80f88027 0x6e0368677001e)))) (q (q (q (w 0x1df423e834d1a5d 0x1c94344853509ca 0x8ea014c00f1aee 0x2a443bc81a50122) (w 0x5f4347805304ea 0x1e94014809d0432 0xedc20384630986 0x103c0c183810772)) (q (w 0x1ab4168832f050a 0x5ca014c00f0026 0xb64bb85e90a2a 0x2740be806b1521) (w 0xa4016877d02b6 0x1e9400d847f093a 0x101c261893508c6 0x103c0c183810772))) (q (q (w 0x1b433b832f050a 0x6e168800f0026 0x25f44c2842112e9 0x6b40e2402992fe) (w 0x6c014402d80b2 0x60c24c8381080e 0x19dc1978285081e 0xb44007801300da)) (q (w 0x2c7c39081028037 0xa6418f83b102c2 0x93c2c8813902a6 0x101c24c82c112fe) (w 0xa140c18381076e 0x4c0368677065e 0x30a01bc2d1001e 0x101c01b835d063e))))) (q (q (q (q (w 0xe045a18949126a 0x53c4bb87a50986 0xcbc142840f0306 0x11fc10e833b05a2) (w 0x4c00d82490d2e 0xde007806d0cee 0xcec4bf8d3d12e9 0x1a3c34c80370077)) (q (w 0x1b433b801b0492 0x58c0bf401b801e 0x3c0048413068a 0x6a01bc06d0cee) (w 0x35200dc0370082 0x6c3d281a70f3a 0x1a6401d40378026 0x5dc20983b50d1e))) (q (q (w 0xd7201dc06d0cee 0x103c09681350142 0x6c0d380370076 0x4c3d289e9001e) (w 0xef422c89728037 0x192434385bb0efa 0x31c142808706ae 0x156455980d707ca)) (q (w 0x18b45b985790f2a 0xbac097871f080e 0x14b41ca828f069e 0x4c3ce806101da) (w 0x5ba01bc01b001e 0x3201dc4cb03ea 0x14b2027c2650196 0xfdc1a740518036)))) (q (q (q (w 0x127427e8053850a 0x222c121831280af 0x5cc43e887713f2 0x11ec3af877d0bd2) (w 0x14ec19d80030df6 0x13f4357845508fe 0x5f42038087045a 0x1e9428884ed042e)) (q (w 0x250c48340038f3a 0x25fc4be898512e6 0x240a030c267117e 0x2a4c4ab8953021e) (w 0xd3a034c95912be 0xc33b82fd010e 0x3c009805712ee 0x1172001c0370036))) (q (q (w 0x15e4bc857f035a 0x25341218aad015d 0x2e9c4bb80571526 0x2ff404e817d080e) (w 0x144427689350e3e 0x3c00987a5019e 0xc028800b006e 0x1e743d280608007)) (q (w 0x19dc17e8285002a 0xc00d800f0026 0xa12001c01b01da 0x14610b852d016e) (w 0x14433b82fd00a5 0xc01b801b001e 0x25dc02b84d480a3 0x160444e82890bce)))))) (q (q (q (q (q (w 0x1c7c5fe8935013a 0x33c28884ed051e 0x4c3ce87a507ca 0x14400180370036) (w 0xfb404e84ce80a7 0x25e449a8975087e 0xbf44a4828512fa 0x3c02880530cee)) (q (w 0x3b400180370036 0x28a407240038036 0x27405d89530afe 0x54132897709a6) (w 0x2e42218d3712d2 0x1e9426884eb01c2 0x6c00780130f3a 0xea01bc003034e))) (q (q (w 0x3841ae803b9a6e 0x69c00780370cee 0x2fd426c40378006 0x221c21c88f30d0e) (w 0xcec1bd811b02fa 0x1463ce87a5031e 0x5f428c8cf50955 0x34dc4bb805105f2)) (q (w 0x101c05c83b7025a 0x1e941f0809908ea 0x6c00780130f3a 0x13441418281034e) (w 0xde001803701c2 0x19dc01d806312ed 0x3c29380e1006e 0xeca01bc003034e)))) (q (q (q (w 0x27421c82890202 0xa6c3f88153027e 0x25e201dc1a701ba 0xe8c01d80e70876) (w 0x1e941f281a709aa 0x384268818d0f3a 0xe0098003006e 0xdec5a1830709d5)) (q (w 0x2cd401884fd0f4a 0xde0bb8989113a 0x5600a817d04f5 0x6c01b80410005) (w 0x35da001c00f0026 0x154200dc17d03d2 0x8ac00d84070f4a 0xa201bc00f0026))) (q (q (w 0x105c01b803b880e 0xa1400180950f3a 0xde007801305a2 0x13f401b84a1032d) (w 0x3c00982d1050a 0xbec0658028806f 0xe5404a80130f3a 0xdc175834f080e)) (q (w 0x3102014c003001e 0x5dc018889d09fa 0xdc1a782eb0052 0x22a014c00f0026) (w 0x1a40cf8cf5023e 0x78413a88430eea 0x208c09a812707c6 0x127400d840f0436))))) (q (w 0x69c3d2879d096a 0xc14357822b07f2 0x4c27e8003012a 0xb441428197001e) (w 0x1b8052 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,159),(1,131951999475758),(2,234215219377815558),(3,70730683825116388485349511),(7,1884206),(8,435608955238943130092068502454892681674762),(9,16644292654),(10,932344090321887278),(11,14161666199),(12,17594266632199),(13,8855247897332359217184),(14,58830448975883),(15,968390482010407065),(17,76171477274748770261327986),(19,14698537099),(20,8855247890185265201184),(21,14698602610),(22,72543592885053005351854107),(23,39880734403237081226094859236246151200),(25,1058472920454586482),(26,1837662170134470688),(29,9298240005716869357600),(30,720928),(31,9298240005713647075358),(32,33),(33,596758131408097923638817374322),(34,11806479223652350337056),(37,217),(39,7637803321962882187310),(42,481935193209561105),(44,655392),(45,1747432393037717551),(46,932323193627697223),(47,11142482000992471957535),(52,5111761502069282022016602526187550),(55,7969961763792337756186),(56,968323949811458074),(58,14362288160),(60,72846304000435343800205447),(62,64080706283422559432220811),(63,37783396492998536334106656),(64,1135012669682876442),(65,9298240005718479364138),(66,756691059396722734),(68,16107307040),(70,3481935),(74,1080993118688264238),(77,190230143000602),(79,1824007878944710662),(81,9298276037814302253171),(82,9150643533480527052914),(83,869291496448434329),(89,66528037380128),(90,10552465438556184379418),(96,13651644583309427793939),(98,7464233779847732975262144062267449),(100,2535600801592744571832816499810310),(102,353),(105,869293695538888858),(109,8892285521558575898671),(110,428),(111,7600770205733803311151),(112,14698111110),(113,9298240006268302483570),(116,100949106322925775902466055),(117,1819489987075645487),(118,12148097178),(119,70730204155719030103605279),(120,21542600736),(121,19109498344203116817389008955421835270),(122,193530153795616),(125,11409768509),(126,59847953002520384224092186),(138,23623041056),(141,1950164195794616352),(146,534854176828936409132123234440),(149,1040449725315358862),(157,927820691297132586),(159,1288047087694594062),(162,1040428280677720110),(164,65289853400915678338375816),(165,16644751392),(166,127008090284239),(167,1121523315238363278),(172,16174989344),(175,126455045472303),(179,111834936590387714158649426),(181,932341891030114350),(184,2765610947132982514463403541902648890192379936),(187,127004801294382),(190,113809185431598),(194,8671010155020405497970),(196,8671010164368804298799),(197,12148170866),(202,14362877984),(203,16107814944),(204,981828151623802905),(206,5302231072),(208,9298240006267967594703),(212,932356186828791854),(215,10604478497),(216,1044962120431624238),(218,1053936882281431087),(220,1040430481513177223),(221,190221619183690),(222,23622975520),(223,23623041104),(224,3514703),(225,11476754478),(227,1842007985212497967),(231,12987624807470731624478),(233,37783396497502135961477152),(234,14698127515),(240,14698111123),(241,14698111115),(245,8855401009273390161952),(248,921139219441970303187357696050),(249,136354139619360),(252,8855301882247194730528),(253,409868250168680467),(255,2914878324013321682975),(258,1080977164629041184),(259,1589806406616612896),(263,9150643533480057020530),(269,846763050601955374),(271,2454429078053575525455006456414240),(272,309518863618569940569451634728),(274,1504246261309063182),(276,972895731106128019),(277,127004935774254),(279,1360113478899384334),(280,1360113478899417102),(281,1360118426701742121),(282,1360112928808026126),(285,17594266599438),(286,708177872841365309530366246959),(291,6107578442),(294,307043890308155370335036063782),(296,2072640),(297,6693457639999320171120349900070922),(299,68727262289997),(301,6107627552),(306,103915459821614),(307,413),(310,432),(313,420),(315,416),(317,810742502336348206),(318,222104838832168),(323,12953559221),(328,1040455772025176111),(329,103365905563694),(332,424),(333,17594266632214),(338,6936809416135599331503817682403334),(340,2072609),(351,5906235424),(353,76171182131347190535807123),(358,562998336295403549),(359,1342130966025822218),(361,1121514516863148146),(362,517972787932479526),(363,103365704048686),(364,15772000427),(366,360305564456271894),(367,544999334170386520),(368,15771984011),(369,6125438744705404038538038238920710),(371,68727597850684),(375,1040449725382910154),(376,12685058205),(381,98415552807026),(386,12013887643),(390,563012083009585200),(392,138554573168781),(401,12685041819),(405,846769099258085422),(408,12953559197),(409,8633769856713981050927),(412,12617924778),(416,15975173127648921772049),(419,921065172587917931864058658848),(421,66527433523256),(423,12617859226),(424,103366039781530),(429,97318390079534),(432,544997684231667760),(433,106690101873919229694304270),(437,32342123337914710390685710),(438,63228026216474),(440,106115020177522),(442,1040445324785672238),(448,12617924762),(449,168228769128466),(453,103364428980338),(454,136354609651826),(456,98968060182643),(460,8744743097464490475634),(465,27918860446),(469,508942495779250208),(477,75264635128894884081279129),(481,4464512927989814886425),(482,292759817054060569),(484,932338592495321134),(486,2361439975203838165016),(488,58830449360938),(491,41875428490876227125304793127796867098),(493,954876934013198478),(499,8523413693780991475759),(504,136904365744242),(507,12684992669),(510,120410080436338),(514,9298240006267967193242),(519,94018043166766),(522,8486470661086244921458),(529,136347831410803),(530,129207314825355),(531,4575067278447493840924),(535,63779392602162),(536,139101174317210),(538,106114483306650),(539,168229104672791),(542,792357796324581029851909455904),(544,9335110971468507898056),(546,7933032308978427805810),(547,11142342363015744405542),(548,4612230989720454430751),(551,1117024662808887328),(556,35738154893344),(557,34156139261156903793066016),(560,292759816450072593),(561,12416622746),(563,10551749296938616569873),(564,574462515872910868524393767057),(567,1080969467712102432),(568,224305673928729),(569,2398292928205026484238),(570,12416622762),(577,61147023404446352143336132103339712560),(578,136903292002418),(579,129208053096587),(580,13872496542763753201720),(582,4169256920474808737806),(589,48384350765078),(595,355810211233259546),(596,1020100375730748353856055869472),(598,66526292607008),(600,1040448076048335047),(604,85221950218374),(605,86871888756769),(607,299615645461891779735977320480),(608,139103388999794),(610,124259511984242),(616,10537361542),(619,409845160357314579),(620,76170370280914671773614128),(622,118210990121095),(623,869295894964707473),(624,129207784521867),(627,1058459725644046478),(628,136353803886624),(635,9187293785461324038258),(641,106114818744474),(645,1823983689688825871),(656,12617703571),(661,139103993348269),(663,132506923581613),(670,124259243548786),(677,120410953302163),(680,1080969473349353504),(697,193521630437408),(705,517963988081041437),(709,118211795902578),(710,986403230916870298),(711,120410819158130),(713,117112149532786),(716,118211661160562),(717,120410684416114),(731,1103511116020621519),(761,58032903845419691739914262),(782,508942496047685664),(783,14508844018487257410519054),(809,1058472919313989746),(812,8486470663288824971398),(814,355810211233259542),(824,129208120270962),(826,15436898419),(832,1612345298024603689),(849,1017933926738837618),(879,130868618266211813188427790),(882,13651644583309495656498),(886,105563720744993),(889,47831910178841),(897,96767426256942),(911,116010557792371),(931,1711436585662685213),(938,136905640812658),(984,3547439),(987,936862535235281035),(988,222652312666118),(989,224851335921670),(990,224853617901608),(994,111225640025577860217970735),(1000,1040455773166624934),(1012,106115288629401),(1016,3514655),(1024,12322780866295170981919),(1026,3186987),(1032,3481903),(1035,31131758528153741401669642),(1036,3186995),(1043,936862535235256395),(1047,96718677764131256539545629),(1062,224306009833544),(1066,32039633624114613744893962),(1069,127008760782983),(1073,1040450275608043655),(1078,8634058129426230091926),(1084,3449175),(1087,117655462436947),(1090,3514715),(1104,3449191),(1105,3481959),(1109,8855148803289835233310),(1110,3416427),(1112,136352327991353),(1117,128658296430691),(1126,3449203),(1133,124259109585010),(1147,119311441690777),(1149,1058466323049865370),(1161,76171182131347187381174413),(1164,86871888822305),(1170,136353804386393),(1176,1135043455740772441),(1187,3481969),(1205,1135039063399211180),(1207,131955691233424),(1220,93469629595694),(1229,1040445877024571527),(1236,1842040971433844776),(1240,62871263855890825760309384),(1250,111225787599529898595065903),(1263,2072688),(1264,14832836817),(1265,111611974221965),(1270,3383583),(1271,28724166703),(1276,3547457),(1278,7600923336362504347663),(1304,193522167373856),(1307,972895730972352647),(1317,3547423),(1318,2072696),(1321,11806425149669892284448),(1322,869298093518168209),(1323,114363101986887),(1328,8892371096552592826482),(1345,131955220938833),(1350,9298276030116244635762),(1359,128105185640615),(1364,1058466322915647630),(1365,3514721),(1368,1139534964968824946),(1377,16644751449),(1382,3416445),(1394,9003029041347177382002),(1400,968391028141899890),(1405,455612715245090992391564951686),(1408,132505379938511),(1411,113809051148334),(1423,3481963),(1434,79724190687278),(1435,74962256311735308865028210),(1441,1080969475833340048),(1443,4464621016580431929376),(1453,435806883542358030672054009992),(1459,79167991570447),(1462,105563720712225),(1466,896308694488260742),(1467,27506272503542194532073478),(1469,190229135450138),(1474,1020100375767538236669171064861),(1477,16107814993),(1480,8634058125027579355278),(1481,13356005721448725102666),(1489,71032952232058840738758770),(1490,1139534962686836850),(1491,1040449725517127830),(1492,114363102093451),(1493,409875950105526298),(1494,113260301246479),(1496,3172948079714691530758),(1503,986406526230118514),(1505,1058473471284658290),(1507,8338910223695174844530),(1510,134154512908402),(1511,118761685926023),(1513,114363102478471),(1515,968389382498762887),(1519,13208413754460270772294),(1525,1058466873409683661),(1538,190221619118106),(1541,108203325485551235583762470),(1547,9298240006267967611082),(1548,9298240006267967471818),(1552,1058466322848104590),(1577,932356183070220359),(1595,1085496717980950733),(1606,127008761258150),(1614,118207768879242),(1638,1085496717980852429),(1655,1044962122311327951),(1658,117658348617751),(1661,113809252556943),(1665,114363102224523),(1667,1711436585998639164),(1672,1058460275534078091),(1681,2150160748464547250445959834099739),(1683,1630397080533745738),(1691,1040449725315375251),(1702,5111707026057354508643886771110033),(1705,118761685672083),(1723,96768164479022),(1731,120410953375858),(1734,1058466322915647623),(1739,911198831170329092485899042863),(1741,1974336),(1742,936862535503691847),(1743,792727003308638254),(1753,16980295769),(1759,15089999668772650590265),(1787,968387729405649031),(1794,66498041368780108440174737),(1825,279807396055062016701030105128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573208 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbec19c84d10885 0x1e943ce827b00e6 0xde00783750026 0x53a028c3f70435) (w 0x25ca029cd370972 0x1fac56689850e8e 0x2f34034873f027e 0x13c04e813503c2)) (q (w 0x1e943ce832304ca 0x14449a81a7012a 0x13e00780130006 0x1ddc0928cf505b9) (w 0x1a2c5ba8ae50eea 0x1a40d4854712de 0xf240f1807b1752 0x14c02782d7001a))) (q (q (w 0xdc13f805104ea 0x1e943ce8375002a 0x3c00180950026 0x5600d8029034e) (w 0xa14039822b1311 0x3c221833905f6 0x6f420f8206806f 0x78c03483d701de)) (q (w 0xc1c54182d7001a 0x4c3ce833b06b6 0xec149404f834e 0x134449a8037009e) (w 0x25400987a50f3a 0x5400d8029001e 0x3f403440378006 0x20d4386843c8077)))) (q (q (q (w 0x2d43f789ed128e 0x2a0c34c803b03aa 0xc459a80250362 0x5dc6cf89890676) (w 0x6c00a80370012 0x1e943ce8029034e 0x3c00180950026 0x46c44340158082)) (q (w 0xcec2f484d90376 0x1a142698d770efa 0x5f45c883db0d16 0x15dc04a87550f4a) (w 0xcac203846301da 0x214242859b0b26 0xc00a83f10502 0x6e00780130f3a))) (q (q (w 0x25dc13a8afb03d5 0x6c0168080804b 0x166c0988025007e 0x1e943ce800d05a6) (w 0x70c2318485012a 0xcac1db840701da 0x541408085126a 0x6e00780030026)) (q (w 0x5c01c80ff1685 0x1284583816b1336 0x1b4c22d401782ee 0x26144b9897f1716) (w 0xcac203809512fa 0xcec0a28550804b 0x101c00d8017004a 0xa043d2879d0656))))) (q (q (q (q (w 0x4c00a8485001e 0x2eac26c401b8006 0xcec343877d0bd2 0x1cc38184751312) (w 0x13dc268840f01c2 0xfc400787a50f3a 0x4d40d385770eaa 0x5c0cb4025890a)) (q (w 0x54242801b004a 0xc00780130f4a 0x2db417883ba801f 0x62c3aa800f035e) (w 0x4c00187a5002a 0xe00080130f46 0x4ec455805f12fd 0x41a007c2991022))) (q (q (w 0x4e02480bf06de 0x4c6cb81ad1809 0x151c5e984d313c6 0x24d44a4824100b2) (w 0x99c45f80dd110a 0x5668389828027 0x140c00680130509 0x19d417082d90342)) (q (w 0x20c1c887a10006 0x24c2009c7a10582 0x49200bc9831a0e 0x1fa402682710292) (w 0x90401e85e9002e 0x238c16c82851292 0x24d4198840704ce 0x21fc0dd40178662)))) (q (q (q (w 0x16ec4bc84d31aa6 0x9bc7028d4d182e 0x4a406e88850cea 0x160c4bc401b8702) (w 0x6c49a8919039e 0xa1452a80dd1556 0x19d4161801705b2 0xcc400a823c802f)) (q (w 0x99c47180dd0fe2 0x8e407a4015880e 0x6e06e8aab041a 0x2aac00d84bb01e9) (w 0x541c0812901ba 0xb6416180171226 0xc00980830cea 0x25d2009c7a10582))) (q (q (w 0x2d6c2a3809d044a 0x564f184d3021a 0x70400a8271089d 0x26c4227401581ba) (w 0x54364831112d6 0x12400ac6750082 0xb8400987a106de 0x3428182d9050a)) (q (w 0xb04009800f05c2 0xb0404183910006 0x3340df40178f42 0x42c32c8547124a) (w 0x140c29082bb0e3e 0xcc413780a709be 0xdbc004800b01be 0xb0400782d9050a)))))) (q (q (q (q (q (w 0x104026844e8037 0x3c1b7800b002a 0xb0416c82850006 0x1e8400980170036) (w 0x1e8416080830006 0x19d4202400f8f4a 0x1b92009c00f0862 0xd441be89850846)) (q (w 0x233400784310146 0x3e3d2801304e6 0xc009c20512e5 0x101c154846e802b) (w 0xbc4bd40178006 0x964b9801b9306 0xc00786bb0efe 0x11ba014c04112fe))) (q (q (w 0x4bc0b8402d880e 0xb41c083910e3e 0x109a016c2a90582 0xa844bc839d0b06) (w 0x25cc30e84470756 0xbe14c88111292 0xc611c820d0dd9 0xc0c018802f12fd)) (q (w 0x4a400581b505d2 0xb400b83810722 0xb0400780030052 0x10400a400b8efe) (w 0x94a00ac6750342 0x1d0442e850b04ae 0x25e43de827d0152 0x107420c82311306)))) (q (q (q (w 0x25cc0fc801b0686 0x149c4bf82991022 0x5402089490026 0x1aec16c8285053e) (w 0x20c160800f0006 0x7e2005c00b0582 0x3c001897301f6 0xd3a005c0410016)) (q (w 0x1e7400540138582 0x134c07981ba8017 0x306402c85570aa6 0x2eb40d084e712f2) (w 0x241c04e80ad0152 0x19d44b98461091a 0x564a489ef110a 0xb5404e805d1759))) (q (q (w 0x12344e28b93063a 0x25cc45d808312fa 0xe8c456897b130a 0x544a48267117e) (w 0x3c001800b12fe 0x3e3cf800b8082 0x5618e83170dbd 0x25d200bc7a70015)) (q (w 0x19c4bc880111f6 0xa3440b867d013e 0x8d403282ce8037 0x10bc39485770036) (w 0x16c40288190706 0x1b7c08c833d01d6 0x25cc35d823b027e 0x3740e087f104da))))) (q (q (q (q (w 0x9cc46682991022 0x150426981fa8037 0x324610856712f2 0x6c04e80ad175a) (w 0x118441a8907008a 0x25cc4c1842304ce 0x5c4bd8949130a 0x5e007800b0006)) (q (w 0x16002839705cd 0x8416a40298246 0x4fc00e8029051a 0x1ca406e87f10476) (w 0x12014c273119a 0x48c01480ad0152 0x260c211897d0e52 0x25240b389851176))) (q (q (w 0x5c13988cd12f6 0x6f2002c00f0006 0x5e2a1800f8a8e 0x10400587a30009) (w 0x1b741e183cc800b 0xb7c11987830db6 0x1e944c184230912 0x3b416087a1130a)) (q (w 0x238c46b839308a6 0x25fc14c881104ce 0xb60628a4c8017 0x7ec40b402f8efe) (w 0x107416084d3088e 0xbc4c280ed1832 0x2d9c61084e712f2 0x294c04e80a9175a)))) (q (q (q (w 0x2c4b9861d091a 0x1aec4bd894912fe 0x20d400283930cea 0xa644088267117e) (w 0x4c041400b8006 0xf42009c2870f42 0xc7423f8547104e 0x228c6058bdf06c2)) (q (w 0xb52017c09d0532 0x542a384d31b3a 0x261404189c51726 0x2eb401789830f3a) (w 0x25cc2468343013a 0x25fc45d897d0026 0x2c7c005897b1292 0x99c14c826d117e))) (q (q (w 0x8c2005c0050006 0x2a009c2991022 0x30844bc40318f46 0x6c04e8bad00fe) (w 0x1aec37e83930f4e 0x108c4c180031292 0x2c0028031130a 0x6e005879f12f6)) (q (w 0xb2416280c1102d 0x2044009822f0476 0x4e13988cd0532 0x15042698d2701d9) (w 0x2745d68b670ace 0x25f44a48299163e 0x59c21180288063 0x261401887a31306))))))) (q (q (q (q (q (q (w 0x25244bd8273119a 0xb52014c97d1176 0x134c23f86c3002a 0x25cc2b385410a86) (w 0x1e9c04e8bad16ce 0x2c7c13683930026 0x22ec4a4897b0532 0x84341401392fa)) (q (w 0x30400e87b9102e 0x3743f8823b027e 0x9cc46682991146 0xc641268682802b) (w 0xcf407580150636 0x1dfc00987a712e6 0x252445d897d0052 0x6c14c88a312f6))) (q (q (w 0x141c980030016 0x2746108bac800b 0x104002400b8006 0x25e45bd8c18800b) (w 0x241c009c1a109ce 0x119c09f809d12ea 0x37425387f1110a 0x1e9c00281a70cea)) (q (w 0x150200ac9490006 0x4fc04e8aa90136 0x241c3f888850ace 0x129c23089ef12ea) (w 0x69c001894912e6 0x2d9a00dc015000a 0x123404e8bad0026 0x22144a4897f12e6)))) (q (q (q (w 0x19d4001801b13de 0x4e00a8005034e 0x25cc1d5802d0c39 0x1aec13388bf0f42) (w 0x25fc001897b0efe 0x7c2009c0130f3e 0xd0c21b839d005e 0x99c41a8a530c3a)) (q (w 0x25cc4ef8273119a 0x25d44be897b1176 0x142c468881d094e 0x9cc466829b0182) (w 0x292c00281a7027e 0x2524009800304da 0xb8a00ac7a10efe 0xd0c18e8681073a))) (q (q (w 0x25fc0418a530c3a 0x9b43d88267106a 0x25ec45d82731142 0x261406489830f46) (w 0x134c62986828037 0x2e4c18e83190e16 0x22fc4bf80830da6 0x22b413988a104ce)) (q (w 0x25f44bd88bb04ee 0x25cc3d38985013a 0x3044ba80150036 0xa6c2538019027e) (w 0x9cc52588cd1292 0x1400981a704da 0x123412840058006 0x2eb43cf897f0006))))) (q (q (q (q (w 0x52a009c9490006 0x12c3ce8013029a 0xacc1f34013800a 0x15ca00ac7d119de) (w 0x1140e34019912e 0x6e13689f903fe 0x25244c180351b36 0x25d43d180dd1556)) (q (w 0x4c0018197130a 0x2c0ea8934803b 0x1e944b9848d105e 0x2aac4a48a311306) (w 0xc13689f901ba 0x17ac69181ba8043 0x15fc259855306da 0x844bc805904b6))) (q (q (w 0x37444285271292 0x1400e814d12ee 0x1aec00989850096 0x187451884828043) (w 0x374555834314a6 0x99c45f826d13f2 0x12c0a681948053 0x25fc33c802912e6)) (q (w 0x2614025814d12ee 0xc4bf802112fa 0x564002801d0026 0x14025801d029a) (w 0x1eec2388bb0800b 0x8d2009c119036e 0x2b4064401d859e 0x205c402801c8043)))) (q (q (q (w 0x1ec436f833d00b6 0xa627984e0803b 0x1a002c0410009 0x40024007817e) (w 0xb61d5897e800b 0xaa017c4ef0a95 0x1aac5d14031800a 0x2a341078479050a)) (q (w 0x66201bc6710a5e 0x25d4002891d0056 0xa01ccb6d1292 0x33d44ba89490cba) (w 0xe60008b6d0072 0x124c64681b90521 0x2e9446d852b0882 0xee00280030ce2))) (q (q (w 0xbec14284a10309 0xec26080290a56 0x25ca01dc0050ce2 0x1e7445880030756) (w 0xfe5b6879f12fe 0x27400183630229 0x25240a685e9029e 0xc4bf89730686)) (q (w 0x19c40d040458072 0x2524379891c8093 0x1e8c02289770006 0x12e6c38bd6808b) (w 0x24742a385f1057d 0x3402589771b1a 0x14277802707fa 0x234c1a3404d8072)))))) (q (q (q (q (q (w 0xf1430e83bf1352 0x25fc4be8985005a 0xc0268973123a 0x1e8c3b1803f000a) (w 0x107440b82e2809b 0x1ec405680a9077e 0xf141d5861d09ae 0x25e44c2826d0476)) (q (w 0xc1a1891d12f6 0x24740bc825a809f 0xc02783ab12f2 0xfc4b9897f1292) (w 0x1163d1804d008a 0x17cc22c84af0441 0x26141a583ab078a 0x33d448e8983124a))) (q (q (w 0xfc001803112ee 0x19e44b980451162 0x5e04e8016809b 0x2e9c436858b0c25) (w 0x222c00b823b02a6 0x6240a6849d04ce 0x12c200bc0050006 0xc17d829111b6)) (q (w 0x62c54f404f800a 0x12845e38bc30ca6 0x42004c04f0012 0x20d43ed8a4b0152) (w 0x9b411d891d124a 0x13400b8cf504ce 0xe402288b10006 0x32008c94912e6)))) (q (q (q (w 0x135c01040178096 0x25e44c189850476 0x25cc01f80030062 0x6dc00e4039808a) (w 0x11645258419027e 0x55c0aa80c904da 0x24744bd8983130a 0x1aec01c802b12f2)) (q (w 0x25cc458803f0006 0xae00280450022 0x24744c185ff04b5 0xac339802312f2) (w 0x140228011007e 0x2b409080c88023 0x261411d829b0936 0x25dc67a8983124a))) (q (q (w 0x25cc01f80030022 0x40208949008a 0x131c2a140118f4a 0x128442d8bc3166e) (w 0x38c1c68bc705f6 0xc0c486710092 0x143d287a70f42 0x13bc01780168047)) (q (w 0xf200bc005004e 0x4448e89830bfe 0x109417d40118082 0x19c46c386a30066) (w 0xb344da402b800a 0xce1a08906805f 0x2eb41a186df0031 0x25244b9897f12ea))))) (q (q (q (q (w 0x3c441740198006 0x75400584728073 0x26141a18039126a 0x151c001897312fe) (w 0xff4013800d17a6 0x252400c84ef000a 0x36cc2a384be8017 0x25cc4c1897f12f6)) (q (w 0x1e7401d800d17a6 0x9c00b83fd0016 0x14001801909de 0x5e27a84e08017) (w 0x11c2c7807908f9 0x241c00b800d006e 0x25d425685470a9e 0x131463b89771306))) (q (q (w 0x14338802b014a 0x2c3d1879f0022 0x27f4058802e802f 0x1adc38e833b0c3e) (w 0x2f344f087610502 0xb041828beb126a 0x17a447b81a703aa 0x2efc57883990086)) (q (w 0x340b48bcf09ba 0x440028d87082a 0xc24387a30f3e 0x2c3d180170296) (w 0xc145e640179292 0x16342c785b70d9a 0x2f4c2b18b010e22 0x13bc01383fd001a)))) (q (q (q (w 0x2e002800b002e 0xe2c00bcd110019 0x69c51b8907080e 0x1bc2a3855b0c3a) (w 0x25fc0cb897900b2 0x1400580110c16 0x91a00cc9730006 0x2b4054885516ee)) (q (w 0x155c2a984730bd6 0x25fc02c834304b6 0x25dc0cb852712f2 0x2c35d89730032) (w 0x81200cc9490006 0x9e00280030312 0x9c015c4e912f1 0x9e005801912e6))) (q (q (w 0x9c00186bb0049 0x2132012c77f0032 0xeac30e85531b7e 0x96c02c85fb0bea) (w 0x25cc4bc89851306 0x644bf80250006 0x963cf80198016 0x87a013c7a30031)) (q (w 0x6743b48765067e 0x1640e9825b03fe 0x25e44c18975130a 0x2c35d800312e6) (w 0x9c01280190dfa 0x33340148008805f 0x19c4297802f002a 0x6400580050006)))))))) (q (q (q (q (q (w 0x6c55580348013 0x260c4ba898513de 0x6cc010801c802b 0x1c41368749036e) (w 0x25ec4c1898503a6 0x1aec001897312f2 0x9400c86fd0016 0x2c01580270012)) (q (w 0x8a2004c949004e 0x2e00280110b32 0x12a2004c0410011 0x1b4c133830d0aae) (w 0x25fc1a1879d130a 0x244be89730ec6 0x663d180050006 0x6e00c800503e5))) (q (q (w 0x33ec64e8599174d 0x14177812b00ee 0x295c152401d8022 0x21e404e80ad0152) (w 0x25dc5618273091a 0x155c2a98907003a 0x2d1c2a38b8b0ab6 0x260c4bf801b12f2)) (q (w 0x96001801912e6 0x23dc43140278f3e 0x23c0498147001a 0x69c13582130422) (w 0x25d402a836b120e 0xa60088003175a 0x45400e8033112d 0x4ac2f4860501b6)))) (q (q (q (w 0x145308029029a 0x56400189790022 0x1124203841f126a 0x25cc4be8983130a) (w 0x2401280270036 0x3a4009401d8032 0x25d409f823b09b6 0x4e14c808d175a)) (q (w 0xf43e285f51c85 0x14041e383c10166 0x1e7c00f802d12fe 0x142e28ab10026) (w 0x260c4be86730022 0x99c45f897b12f2 0x27bc3f880750006 0x2400189731306))) (q (q (w 0x2600d8019003a 0x54c08480930889 0x8436f823b0676 0x1c449a81b304d6) (w 0x151c0058b8519f6 0x241c2f48ac30bf6 0x54230825b00b2 0x25cc4c1898512f2)) (q (w 0x6c004826704da 0x6400880050006 0x600080411292 0x1040cb40098f4a) (w 0x4c3d380008027 0x56004814a8027 0xcca00cc0410062 0x181403e800d1a6e))))) (q (q (q (w 0x9c4001814d093a 0x401180050022 0x8c00480070296 0x1e00c80010026) (w 0x17a42a3800b002d 0x2e009803d00b2 0x2c00bc1691bed 0x11a2005c0110026)) (q (w 0xd3c06986b30fd2 0x2ea41b88491086a 0x240028d030f6e 0xc008801702be) (w 0x2aac006800f0002 0x2c33980dd0a7a 0x1c0098011002e 0x2240208015000a))) (w 0x87a70082 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h46 h48 h55 h59 h61 h91 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2573208 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,Z707,(R (R Z1497 u95 95) u125 125),Z2243⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,(R u82 Z907 82),Z1751,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z399,Z3896,Z399,Z399⟩,(R u82 Z1107 82),Z1905,Z2872⟩,⟨⟨Z590,(R (R Z4047 u27 27) u91 91),Z590,Z590⟩,Z1254,Z2077,Z3195⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3582,(R u1 Z103 1),(R u1 Z103 1)⟩,Z747,Z1519,Z2307⟩,⟨⟨Z307,Z3787,Z307,Z307⟩,(R u18 Z972 18),Z1791,Z2665⟩,⟨⟨(R u1 Z424 1),Z3925,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1152 u55 55),(R u98 Z1949 98),Z2920⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,(R u18 Z1303 18),(R Z2115 u97 97),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨⟨Z148,Z3620,Z148,Z148⟩,(R u48 Z781 48),Z1548,(R Z2376 u112 112)⟩,⟨⟨Z334,Z3827,Z334,Z334⟩,Z1023,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z481 u2 2),Z3957,(R Z481 u2 2),(R Z481 u2 2)⟩,Z1190,(R (R Z2008 u111 111) u119 119),Z2966⟩,⟨⟨Z640,Z4127,Z640,Z640⟩,Z1407,(R u98 Z2160 98),Z3333⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3680,(R u1 Z206 1),(R u1 Z206 1)⟩,Z805,(R Z1631 u64 64),(R (R u48 (R Z2458 u46 46) 48) u64 64)⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,Z1069,(R Z1875 u33 33),(R Z2776 u50 50)⟩,⟨⟨Z539,(R (R Z4017 u27 27) u91 91),Z539,Z539⟩,Z1214,Z2041,(R Z3017 u114 114)⟩,⟨Z663,(R Z1444 u91 91),(R (R Z2219 u111 111) u123 123),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,Z716,Z1501,Z2258⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,Z923,Z1764,Z2630⟩,⟨⟨Z403,Z3902,Z403,Z403⟩,(R u82 Z1114 82),(R u34 Z1917 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z597,Z4053,Z597,Z597⟩,Z1268,Z2091,(R (R (R Z3201 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,Z751,Z1527,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z314,Z3800,Z314,Z314⟩,(R u18 Z985 18),(R Z1796 u97 97),Z2679⟩,⟨⟨(R u65 Z440 65),Z3934,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1156,Z1962,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z619,Z4103,Z619,Z619⟩,(R u82 Z1316 82),(R u34 Z2126 34),(R u128 (R Z3316 u112 112) 128)⟩⟩,⟨⟨⟨Z173,Z3637,Z173,Z173⟩,Z785,(R u63 Z1563 63),(R Z2381 u112 112)⟩,⟨⟨Z341,Z3833,Z341,Z341⟩,Z1039,(R u98 Z1838 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z489,(R (R Z3964 u27 27) u91 91),Z489,Z489⟩,Z1197,(R u48 Z2013 48),Z2978⟩,⟨⟨Z647,Z4132,Z647,Z647⟩,Z1413,Z2179,Z3341⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3686,(R u1 Z213 1),(R u1 Z213 1)⟩,Z811,(R u128 Z1647 128),Z2488⟩,⟨⟨Z366,Z3876,Z366,Z366⟩,Z1076,Z1882,Z2782⟩,⟨⟨Z547,Z4023,Z547,Z547⟩,Z1218,Z2053,Z3087⟩,⟨Z671,Z1464,Z2223,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,Z720,Z1507,(R Z2270 u112 112)⟩,⟨⟨Z287,Z3761,Z287,Z287⟩,Z949,Z1777,(R Z2643 u119 119)⟩,⟨⟨(R u1 Z408 1),Z3913,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1121 82),(R u98 Z1932 98),(R u128 Z2899 128)⟩,⟨⟨Z605,Z4060,Z605,Z605⟩,(R (R Z1285 u81 81) u91 91),Z2097,(R u128 Z3218 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3611,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z773 u95 95) u111 111),Z1532,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z320,Z3808,Z320,Z320⟩,(R u82 Z999 82),(R u34 Z1803 34),Z2692⟩,⟨⟨(R u65 Z447 65),Z3939,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1176 u95 95),(R Z1983 u55 55),Z2947⟩,⟨⟨Z630,Z4110,Z630,Z630⟩,(R u82 Z1325 82),(R Z2140 u46 46),Z3320⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3651,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u48 Z790 48),(R Z1574 u27 27),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z345,Z3848,Z345,Z345⟩,Z1051,Z1850,Z2753⟩,⟨⟨(R Z510 u66 66),Z3970,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1201,Z2021,Z2992⟩,⟨⟨Z652,Z4160,Z652,Z652⟩,Z1432,(R Z2195 u59 59),Z3399⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3703,(R u65 Z227 65),(R u65 Z227 65)⟩,Z820,(R Z1653 u95 95),Z2525⟩,⟨⟨Z380,Z3880,Z380,Z380⟩,(R u18 Z1083 18),Z1893,Z2789⟩,⟨⟨(R Z561 u91 91),(R (R Z4034 u27 27) u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,Z1227,(R Z2061 u112 112),(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z694 u46 46),(R Z1472 u61 61),(R u48 Z2230 48),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3553,(R u1 Z99 1),(R u1 Z99 1)⟩,Z724,Z1513,(R Z2298 u46 46)⟩,⟨⟨(R Z296 u66 66),Z3765,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z964 u81 81) u91 91),Z1781,Z2647⟩,⟨⟨(R u1 Z417 1),Z3918,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1132,(R u98 Z1942 98),Z2904⟩,⟨⟨Z611,Z4067,Z611,Z611⟩,(R u18 Z1296 18),Z2106,(R u63 Z3246 63)⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,Z777,Z1536,Z2364⟩,⟨⟨Z330,Z3816,Z330,Z330⟩,(R u82 Z1009 82),(R u34 Z1815 34),(R Z2699 u114 114)⟩,⟨⟨Z455,Z3946,Z455,Z455⟩,(R (R Z1181 u95 95) u119 119),Z1991,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z634,Z4119,Z634,Z634⟩,(R u82 Z1332 82),(R u98 Z2152 98),Z3325⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3665,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u48 Z795 48),Z1620,(R u63 Z2399 63)⟩,⟨⟨Z349,Z3860,Z349,Z349⟩,Z1058,Z1861,Z2762⟩,⟨⟨Z519,Z3977,Z519,Z519⟩,Z1210,(R u48 Z2029 48),Z2998⟩,⟨⟨Z657,Z4167,Z657,Z657⟩,Z1439,Z2205,Z3424⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z829 u112 112),(R u98 Z1736 98),Z2594⟩,⟨⟨Z389,Z3884,Z389,Z389⟩,(R u18 Z1093 18),(R Z1900 u97 97),(R Z2804 u114 114)⟩,⟨⟨Z575,(R (R Z4040 u27 27) u91 91),Z575,Z575⟩,Z1233,Z2065,(R u128 Z3114 128)⟩,⟨Z703,Z1481,Z2239,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,Z713,(R Z1498 u125 125),Z2252⟩,⟨⟨Z249,Z3738,Z249,Z249⟩,(R u82 Z910 82),Z1752,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z400,Z3897,Z400,Z400⟩,(R u82 Z1108 82),(R u34 Z1906 34),Z2875⟩,⟨⟨Z593,(R (R Z4048 u27 27) u91 91),Z593,Z593⟩,(R (R Z1256 u17 17) u27 27),Z2083,(R (R (R Z3198 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,Z748,Z1520,Z2309⟩,⟨⟨Z308,Z3789,Z308,Z308⟩,(R u18 Z981 18),Z1792,Z2666⟩,⟨⟨(R u1 Z426 1),Z3928,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1153 u55 55),(R u98 Z1950 98),Z2921⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,(R u18 Z1305 18),Z2117,(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨⟨Z158,Z3632,Z158,Z158⟩,Z782,Z1552,(R Z2377 u112 112)⟩,⟨⟨Z335,Z3829,Z335,Z335⟩,Z1025,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z483 u2 2),Z3959,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1191,(R (R Z2009 u111 111) u119 119),Z2969⟩,⟨⟨Z643,Z4128,Z643,Z643⟩,Z1410,(R u98 Z2161 98),Z3335⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3682,(R u1 Z207 1),(R u1 Z207 1)⟩,Z806,(R Z1632 u64 64),(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨Z356,Z3873,Z356,Z356⟩,(R Z1070 u81 81),(R Z1877 u33 33),(R Z2778 u50 50)⟩,⟨⟨Z542,Z4018,Z542,Z542⟩,Z1215,Z2043,Z3071⟩,⟨Z664,(R Z1445 u91 91),(R Z2220 u123 123),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,(R u65 Z28 65),(R u65 Z28 65)⟩,Z717,Z1502,Z2259⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,Z924,Z1765,Z2636⟩,⟨⟨Z404,Z3903,Z404,Z404⟩,(R u82 Z1115 82),(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z599,Z4054,Z599,Z599⟩,Z1271,Z2093,(R u128 Z3215 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3601,(R u65 Z118 65),(R u65 Z118 65)⟩,Z752,Z1528,(R Z2324 u111 111)⟩,⟨⟨Z315,Z3801,Z315,Z315⟩,(R u18 Z986 18),Z1799,Z2680⟩,⟨⟨(R u65 Z441 65),Z3935,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1158,Z1965,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,(R u82 Z1319 82),(R u34 Z2131 34),Z3317⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,(R u48 Z786 48),(R u63 Z1568 63),(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z342,Z3835,Z342,Z342⟩,(R Z1044 u17 17),(R u98 Z1839 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z497,Z3965,Z497,Z497⟩,Z1198,(R u48 Z2016 48),Z2981⟩,⟨⟨Z648,Z4156,Z648,Z648⟩,Z1414,(R Z2191 u59 59),Z3372⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,Z814,(R u128 Z1648 128),Z2499⟩,⟨⟨Z377,Z3877,Z377,Z377⟩,(R u18 Z1077 18),Z1886,Z2783⟩,⟨⟨Z551,Z4024,Z551,Z551⟩,Z1222,Z2056,Z3091⟩,⟨Z674,(R Z1469 u61 61),(R u48 Z2224 48),Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3542,(R u1 Z90 1),(R u1 Z90 1)⟩,Z721,Z1509,(R Z2275 u112 112)⟩,⟨⟨Z288,Z3762,Z288,Z288⟩,Z950,Z1778,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z411 1),Z3914,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1126,(R u98 Z1936 98),(R u128 Z2900 128)⟩,⟨⟨Z607,Z4061,Z607,Z607⟩,Z1288,Z2100,(R u128 Z3219 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z774 u95 95) u111 111),Z1533,Z2361⟩,⟨⟨Z323,Z3809,Z323,Z323⟩,(R u82 Z1000 82),(R u34 Z1810 34),(R Z2694 u114 114)⟩,⟨⟨(R u65 Z449 65),Z3940,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z1984 u55 55),Z2948⟩,⟨⟨Z631,Z4112,Z631,Z631⟩,(R u82 Z1328 82),(R u98 Z2145 98),Z3321⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3654,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u48 Z792 48),Z1606,(R u63 Z2394 63)⟩,⟨⟨Z346,Z3849,Z346,Z346⟩,Z1052,Z1852,Z2755⟩,⟨⟨Z512,Z3971,Z512,Z512⟩,Z1202,(R u48 Z2025 48),Z2994⟩,⟨⟨Z653,Z4161,Z653,Z653⟩,Z1433,(R Z2196 u59 59),Z3412⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3706,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z826 u112 112),(R u34 Z1723 34),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z382,Z3881,Z382,Z382⟩,(R u18 Z1087 18),Z1894,(R Z2800 u114 114)⟩,⟨⟨(R Z563 u91 91),(R (R Z4035 u27 27) u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,Z1228,(R Z2062 u112 112),(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z695 u46 46),(R Z1473 u61 61),Z2233,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3559,(R u1 Z100 1),(R u1 Z100 1)⟩,Z725,Z1514,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨(R Z298 u66 66),Z3773,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z967 u81 81) u91 91),Z1782,Z2652⟩,⟨⟨(R u1 Z420 1),Z3919,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1135,(R u98 Z1943 98),(R u128 Z2905 128)⟩,⟨⟨Z612,Z4068,Z612,Z612⟩,(R u18 Z1297 18),Z2109,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,Z778,Z1538,Z2365⟩,⟨⟨Z331,Z3817,Z331,Z331⟩,(R u82 Z1010 82),Z1824,Z2700⟩,⟨⟨Z459,Z3949,Z459,Z459⟩,Z1182,Z1997,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z637,Z4120,Z637,Z637⟩,Z1337,(R u98 Z2154 98),Z3327⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3668,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u48 Z796 48),(R Z1628 u64 64),(R u63 Z2401 63)⟩,⟨⟨Z350,Z3861,Z350,Z350⟩,Z1063,Z1866,Z2767⟩,⟨⟨Z525,Z3978,Z525,Z525⟩,Z1211,(R u48 Z2031 48),Z3001⟩,⟨Z658,Z1440,Z2211,Z3432⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3722,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z894 18),(R u98 Z1739 98),Z2598⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,(R u18 Z1094 18),(R Z1901 u97 97),(R Z2805 u114 114)⟩,⟨⟨Z581,(R (R Z4044 u27 27) u91 91),Z581,Z581⟩,Z1234,Z2070,(R u128 Z3115 128)⟩,⟨Z704,Z1490,(R u48 Z2240 48),Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3517,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z714,(R (R Z1499 u95 95) u125 125),Z2253⟩,⟨⟨Z250,Z3739,Z250,Z250⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1756,Z2623⟩,⟨⟨Z401,Z3900,Z401,Z401⟩,(R u82 Z1109 82),(R u34 Z1911 34),Z2878⟩,⟨⟨Z594,(R (R Z4049 u27 27) u91 91),Z594,Z594⟩,(R (R Z1259 u17 17) u27 27),(R Z2088 u33 33),(R (R Z3199 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,Z749,Z1521,Z2311⟩,⟨⟨Z309,Z3793,Z309,Z309⟩,(R u18 Z982 18),(R Z1794 u97 97),(R Z2670 u50 50)⟩,⟨⟨(R u65 Z434 65),Z3929,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1154 u55 55),Z1955,Z2922⟩,⟨⟨Z617,Z4077,Z617,Z617⟩,(R u18 Z1306 18),(R u34 Z2119 34),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨⟨Z159,Z3633,Z159,Z159⟩,Z783,(R u63 Z1557 63),(R Z2378 u112 112)⟩,⟨⟨Z336,Z3830,Z336,Z336⟩,Z1027,(R u98 Z1836 98),Z2736⟩,⟨⟨(R Z484 u2 2),Z3960,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1192,(R (R Z2010 u111 111) u119 119),Z2971⟩,⟨⟨Z645,Z4129,Z645,Z645⟩,Z1411,Z2170,Z3337⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3683,(R u1 Z211 1),(R u1 Z211 1)⟩,Z808,(R u128 Z1645 128),(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z364,Z3874,Z364,Z364⟩,(R Z1072 u81 81),Z1880,(R Z2779 u50 50)⟩,⟨⟨Z543,Z4019,Z543,Z543⟩,Z1216,Z2044,Z3085⟩,⟨Z666,Z1447,(R (R Z2221 u111 111) u123 123),Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3536,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z718,Z1503,Z2265⟩,⟨⟨(R Z272 u2 2),Z3759,(R Z272 u2 2),(R Z272 u2 2)⟩,Z936,(R Z1769 u33 33),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z405,Z3906,Z405,Z405⟩,(R u82 Z1119 82),(R u34 Z1924 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z601,Z4055,Z601,Z601⟩,Z1280,Z2094,(R u128 Z3216 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z771 u95 95),Z1529,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z317,Z3803,Z317,Z317⟩,(R u82 Z997 82),(R u34 Z1801 34),Z2681⟩,⟨⟨(R u65 Z443 65),Z3936,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1161,(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,(R u82 Z1322 82),(R u34 Z2132 34),Z3318⟩⟩,⟨⟨⟨Z184,Z3641,Z184,Z184⟩,(R u48 Z787 48),(R u63 Z1569 63),(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z343,Z3837,Z343,Z343⟩,(R Z1046 u17 17),(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z498,Z3966,Z498,Z498⟩,Z1199,(R u48 Z2019 48),(R Z2989 u50 50)⟩,⟨⟨Z650,Z4157,Z650,Z650⟩,(R Z1415 u27 27),Z2192,Z3384⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3692,(R u65 Z225 65),(R u65 Z225 65)⟩,Z815,(R u128 Z1650 128),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z378,Z3878,Z378,Z378⟩,(R u18 Z1081 18),Z1887,Z2787⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,Z1224,(R Z2058 u112 112),(R (R Z3092 u59 59) u64 64)⟩,⟨Z676,(R Z1470 u61 61),(R u48 Z2228 48),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3543,(R u1 Z91 1),(R u1 Z91 1)⟩,Z722,Z1510,Z2276⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,Z953,Z1779,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u1 Z414 1),Z3916,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1129,(R u98 Z1937 98),(R u128 Z2902 128)⟩,⟨⟨Z609,Z4063,Z609,Z609⟩,(R u18 Z1290 18),Z2102,Z3222⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z775 u95 95) u111 111),Z1534,Z2362⟩,⟨⟨Z328,Z3810,Z328,Z328⟩,(R u82 Z1007 82),(R u34 Z1811 34),(R Z2696 u114 114)⟩,⟨⟨(R u65 Z450 65),(R (R Z3944 u27 27) u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1179 u95 95) u119 119),Z1985,Z2958⟩,⟨⟨Z632,Z4113,Z632,Z632⟩,(R u82 Z1329 82),(R u98 Z2148 98),Z3323⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3661,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u48 Z793 48),Z1611,(R u63 Z2396 63)⟩,⟨⟨Z347,Z3854,Z347,Z347⟩,Z1053,Z1854,Z2757⟩,⟨⟨Z513,Z3975,Z513,Z513⟩,Z1203,(R u48 Z2026 48),Z2995⟩,⟨⟨Z654,Z4163,Z654,Z654⟩,Z1436,Z2198,Z3413⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3710,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z827 u112 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z385,Z3882,Z385,Z385⟩,(R u18 Z1088 18),Z1898,(R Z2801 u114 114)⟩,⟨⟨(R Z564 u91 91),(R (R Z4038 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1230,(R Z2063 u112 112),(R u128 Z3109 128)⟩,⟨Z701,Z1478,(R u48 Z2235 48),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3560,(R u1 Z101 1),(R u1 Z101 1)⟩,Z745,Z1515,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z300,Z3774,Z300,Z300⟩,(R (R Z969 u81 81) u91 91),Z1789,Z2655⟩,⟨⟨(R u1 Z421 1),(R (R Z3923 u27 27) u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1141,(R u98 Z1944 98),(R Z2908 u119 119)⟩,⟨⟨Z613,Z4069,Z613,Z613⟩,(R u18 Z1299 18),(R Z2112 u97 97),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨⟨Z146,Z3618,Z146,Z146⟩,Z779,Z1540,Z2374⟩,⟨⟨Z332,Z3823,Z332,Z332⟩,(R u82 Z1011 82),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z460,Z3951,Z460,Z460⟩,Z1184,(R (R Z2005 u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z638,Z4122,Z638,Z638⟩,Z1394,(R u98 Z2157 98),Z3328⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3670,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u48 Z797 48),(R Z1629 u64 64),(R u63 Z2402 63)⟩,⟨⟨Z351,Z3863,Z351,Z351⟩,Z1064,Z1867,Z2768⟩,⟨⟨Z530,Z3979,Z530,Z530⟩,Z1212,Z2034,(R Z3015 u114 114)⟩,⟨Z659,(R Z1442 u91 91),(R (R Z2217 u111 111) u123 123),Z3439⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3724,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2610⟩,⟨⟨Z395,Z3886,Z395,Z395⟩,(R u18 Z1095 18),(R Z1903 u97 97),Z2859⟩,⟨⟨Z587,(R (R Z4045 u27 27) u91 91),Z587,Z587⟩,Z1235,Z2074,(R Z3121 u123 123)⟩,⟨Z705,(R (R Z1495 u95 95) u125 125),(R u48 Z2241 48),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R u65 Z24 65),(R u65 Z24 65)⟩,Z715,Z1500,Z2257⟩,⟨⟨Z251,Z3741,Z251,Z251⟩,Z917,Z1763,Z2624⟩,⟨⟨Z402,(R (R Z3901 u27 27) u91 91),Z402,Z402⟩,(R u82 Z1113 82),(R u34 Z1912 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z595,Z4050,Z595,Z595⟩,Z1267,(R Z2089 u33 33),(R (R (R Z3200 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,Z750,Z1525,Z2320⟩,⟨⟨Z310,Z3794,Z310,Z310⟩,(R u18 Z983 18),(R Z1795 u97 97),(R Z2671 u50 50)⟩,⟨⟨(R u65 Z437 65),Z3930,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1155 u55 55),Z1958,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,(R u18 Z1308 18),(R u34 Z2125 34),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨⟨Z172,Z3635,Z172,Z172⟩,(R u48 Z784 48),(R u63 Z1562 63),(R Z2379 u112 112)⟩,⟨⟨Z340,Z3831,Z340,Z340⟩,Z1038,(R u98 Z1837 98),Z2745⟩,⟨⟨Z486,Z3963,Z486,Z486⟩,Z1196,Z2011,Z2977⟩,⟨⟨Z646,Z4131,Z646,Z646⟩,Z1412,Z2174,Z3339⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3684,(R u1 Z212 1),(R u1 Z212 1)⟩,Z809,Z1646,(R (R u48 (R Z2461 u46 46) 48) u64 64)⟩,⟨⟨Z365,Z3875,Z365,Z365⟩,(R Z1074 u81 81),Z1881,Z2781⟩,⟨⟨Z545,Z4022,Z545,Z545⟩,Z1217,Z2047,Z3086⟩,⟨Z669,Z1455,(R (R Z2222 u111 111) u123 123),Z3458⟩⟩⟩,⟨⟨⟨⟨Z88,Z3538,Z88,Z88⟩,Z719,Z1504,Z2269⟩,⟨⟨Z275,Z3760,Z275,Z275⟩,(R (R Z941 u17 17) u27 27),(R Z1770 u33 33),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z406,Z3908,Z406,Z406⟩,(R u82 Z1120 82),(R Z1929 u46 46),(R u128 Z2896 128)⟩,⟨⟨Z604,Z4059,Z604,Z604⟩,(R (R Z1282 u81 81) u91 91),Z2096,(R u128 Z3217 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3608,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z772 u111 111),Z1530,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z318,Z3806,Z318,Z318⟩,(R u82 Z998 82),(R u34 Z1802 34),Z2682⟩,⟨⟨(R u65 Z446 65),Z3938,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1167,(R Z1982 u55 55),Z2946⟩,⟨⟨Z628,Z4109,Z628,Z628⟩,(R u82 Z1323 82),(R u34 Z2137 34),Z3319⟩⟩,⟨⟨⟨Z185,Z3642,Z185,Z185⟩,Z789,(R u63 Z1573 63),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z344,Z3841,Z344,Z344⟩,(R Z1048 u17 17),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z509 u66 66),Z3969,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1200,(R u48 Z2020 48),(R Z2991 u50 50)⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,(R Z1418 u27 27),(R Z2193 u59 59),Z3385⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3697,(R u65 Z226 65),(R u65 Z226 65)⟩,Z817,(R u128 Z1652 128),(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z379,Z3879,Z379,Z379⟩,(R u18 Z1082 18),Z1892,Z2788⟩,⟨⟨(R Z559 u91 91),Z4033,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1225,(R Z2059 u112 112),(R (R Z3093 u59 59) u64 64)⟩,⟨Z688,(R Z1471 u61 61),(R u48 Z2229 48),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3546,(R u1 Z92 1),(R u1 Z92 1)⟩,Z723,Z1512,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R Z294 u66 66),Z3764,(R Z294 u66 66),(R Z294 u66 66)⟩,Z962,Z1780,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u1 Z415 1),Z3917,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1130,(R u98 Z1938 98),(R u128 Z2903 128)⟩,⟨⟨Z610,Z4064,Z610,Z610⟩,(R u18 Z1293 18),Z2103,(R Z3228 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z776 u95 95) u111 111),Z1535,Z2363⟩,⟨⟨Z329,Z3813,Z329,Z329⟩,(R u82 Z1008 82),(R u34 Z1813 34),(R Z2697 u114 114)⟩,⟨⟨(R u65 Z452 65),Z3945,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1180 u95 95) u119 119),Z1988,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z633,Z4114,Z633,Z633⟩,(R u82 Z1331 82),(R u98 Z2151 98),Z3324⟩⟩,⟨⟨⟨Z194,Z3663,Z194,Z194⟩,Z794,Z1617,(R u63 Z2398 63)⟩,⟨⟨Z348,Z3858,Z348,Z348⟩,Z1057,Z1855,Z2761⟩,⟨⟨Z517,Z3976,Z517,Z517⟩,Z1205,(R u48 Z2028 48),Z2997⟩,⟨⟨Z656,Z4164,Z656,Z656⟩,Z1437,Z2200,Z3417⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z828 u112 112),(R u98 Z1735 98),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,(R u18 Z1089 18),(R Z1899 u97 97),(R Z2802 u114 114)⟩,⟨⟨Z565,(R (R Z4039 u27 27) u91 91),Z565,Z565⟩,Z1232,Z2064,(R u128 Z3110 128)⟩,⟨Z702,Z1479,(R u48 Z2236 48),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3561,(R u1 Z102 1),(R u1 Z102 1)⟩,Z746,Z1516,(R Z2302 u61 61)⟩,⟨⟨Z304,Z3784,Z304,Z304⟩,Z970,Z1790,Z2664⟩,⟨⟨(R u1 Z423 1),Z3924,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1151 u55 55),(R u98 Z1948 98),Z2912⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,(R u18 Z1302 18),(R Z2114 u97 97),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨⟨Z147,Z3619,Z147,Z147⟩,Z780,Z1542,Z2375⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,Z1021,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z480 u2 2),Z3955,(R Z480 u2 2),(R Z480 u2 2)⟩,Z1187,(R Z2006 u111 111),Z2965⟩,⟨⟨Z639,Z4123,Z639,Z639⟩,Z1406,(R u98 Z2158 98),Z3331⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3672,(R u1 Z205 1),(R u1 Z205 1)⟩,Z804,(R Z1630 u64 64),(R (R u48 (R Z2456 u46 46) 48) u64 64)⟩,⟨⟨Z352,Z3866,Z352,Z352⟩,Z1065,(R Z1874 u33 33),Z2773⟩,⟨⟨(R Z536 u27 27),Z3980,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1213,Z2040,(R Z3016 u114 114)⟩,⟨Z660,(R Z1443 u91 91),(R Z2218 u111 111),Z3441⟩⟩,⟨⟨⟨Z244,Z3733,Z244,Z244⟩,(R u82 Z906 82),Z1746,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z398,Z3895,Z398,Z398⟩,(R u82 Z1103 82),(R Z1904 u97 97),Z2871⟩,⟨⟨Z588,(R (R Z4046 u27 27) u91 91),Z588,Z588⟩,Z1245,Z2076,Z3177⟩,⟨Z706,(R (R Z1496 u95 95) u125 125),(R u48 Z2242 48),Z3496⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
