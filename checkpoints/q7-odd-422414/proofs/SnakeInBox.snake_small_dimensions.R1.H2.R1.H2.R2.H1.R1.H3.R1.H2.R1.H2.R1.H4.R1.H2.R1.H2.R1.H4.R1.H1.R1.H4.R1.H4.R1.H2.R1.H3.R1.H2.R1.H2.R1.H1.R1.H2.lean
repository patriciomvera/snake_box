import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (lf 35736342749209) (lf 139100906021045) (lf 15101198496)) (node (node (lf 112710479093899) (lf 138548666662936) (lf 112710479093899) (lf 112710479093899)) (lf 783718705347707014) (lf 5973286921) (lf 139104127393965)) (node (node (lf 3422740499) (lf 11677769774) (lf 3422740499) (lf 3422740499)) (lf 1360112928808026126) (lf 62127843434573) (lf 66528306077785)) (node (node (lf 50029859676187) (lf 131956428636256) (lf 50029859676187) (lf 50029859676187)) (lf 12685090997) (lf 53332287332377) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (lf 88521357631633) (lf 1581215) (lf 15570878630)) (node (node (lf 43433863667727) (lf 138548935098396) (lf 43433863667727) (lf 43433863667727)) (lf 15637815465) (lf 120410416455883) (lf 132506990739664)) (node (node (lf 1220629) (lf 16643981366) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 132505178595473) (lf 139104127525053)) (node (node (lf 102815008776339) (lf 136355683172466) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 120960977617050) (lf 3506491))) (node (node (node (lf 9740205152083657170950) (lf 3383707) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 123708011454609) (lf 12953526449) (lf 1925227)) (node (node (lf 7600842263877932630150) (lf 138549069316126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 129205167038635) (lf 5436448843) (lf 134156727894194)) (node (node (lf 30238650327047) (lf 123158187999296) (lf 30238650327047) (lf 30238650327047)) (lf 106114751733905) (lf 63228026183699) (lf 3514795)) (node (lf 86322065875085) (lf 1116998273120764056) (lf 139103322218715) (lf 3342661))) (node (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (lf 434221) (lf 1468213065706651654) (lf 62129722712141)) (node (node (lf 97316510998665) (lf 15704809578) (lf 97316510998665) (lf 97316510998665)) (lf 7315365933) (lf 8707854109071898132620) (lf 136905641074869)) (node (node (lf 84122774184073) (lf 123159127523406) (lf 84122774184073) (lf 84122774184073)) (lf 133603213598867) (lf 7852466261) (lf 3391773)) (node (lf 1302559) (lf 35738222026805) (lf 9298167940976811344028) (lf 3211609)))) (node (node (node (node (lf 9518817198302440800262) (lf 3359083) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293663) (lf 106115557138589) (lf 16309379299)) (node (node (lf 112711552966797) (lf 10469425180) (lf 112711552966797) (lf 112711552966797)) (lf 7046766631) (lf 13490512009) (lf 1135037413930401964)) (node (node (lf 82814444134824463330082835) (lf 136351119769646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745452199) (lf 62127843434513) (lf 136905574121656)) (node (node (lf 32437673615371) (lf 15704342629) (lf 32437673615371) (lf 32437673615371)) (lf 16443220149) (lf 12691900403601361141784) (lf 3326251))) (node (node (node (lf 79187223900077411688054791) (lf 3342709) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106113677910161) (lf 105565599940766) (lf 66528037642281)) (node (node (lf 87420906365063) (lf 10603642910) (lf 87420906365063) (lf 87420906365063)) (lf 8560118009301034123400) (lf 120410282221707) (lf 1085497268139327664)) (node (node (lf 117108257235091) (lf 113262180548666) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 132506252353737) (lf 139104060407996)) (node (lf 120409073868947) (lf 35737953443865) (lf 53332555817045) (lf 3375425))) (node (node (node (lf 92919001391241) (lf 10939924496) (lf 92919001391241) (lf 92919001391241)) (lf 8265006124671624741008) (lf 869298094524989600) (lf 1630362445917274154)) (node (node (lf 1187857) (lf 1335350) (lf 1187857) (lf 1187857)) (lf 129205167022219) (lf 5436448781) (lf 2007157)) (node (node (lf 87421443301511) (lf 133053792796736) (lf 87421443301511) (lf 87421443301511)) (lf 7084346957107568115856) (lf 14295916691) (lf 3211529)) (node (lf 121506840682637) (lf 1414163272303001642) (lf 139103053766861) (lf 3162443))) (node (node (node (lf 10403045515) (lf 10939990040) (lf 10403045515) (lf 10403045515)) (lf 1482915) (lf 1646791) (lf 68727060930605)) (node (node (lf 114910844690577) (lf 16241680498) (lf 114910844690577) (lf 114910844690577)) (lf 15906218155) (lf 1504246261309063182) (lf 1135043461982617780)) (node (node (lf 101715631349909) (lf 133054732320846) (lf 101715631349909) (lf 101715631349909)) (lf 4094074931) (lf 16443416787) (lf 3408159)) (node (lf 1288046537603203086) (lf 33539064504349) (lf 1843297) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3539307) (lf 1204363) (lf 1204363)) (lf 35736342732817) (lf 139101174472861) (lf 893029)) (node (node (lf 1171471) (lf 113260167282716) (lf 1171471) (lf 1171471)) (lf 7046897705) (lf 1044949476249747592) (lf 1657386792527921232)) (node (node (lf 14161191059) (lf 548918) (lf 14161191059) (lf 14161191059)) (lf 35737416622125) (lf 123709085573325) (lf 2072701)) (node (node (lf 87421711769747) (lf 16912449637) (lf 87421711769747) (lf 87421711769747)) (lf 3825655847) (lf 1558296054712647754) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (lf 106113677893785) (lf 11806208974138999439392) (lf 16175145129)) (node (node (lf 113810124972175) (lf 113260301500446) (lf 113810124972175) (lf 113810124972175)) (lf 58827831877675) (lf 129206509461643) (lf 64329148424243)) (node (node (lf 117110136348821) (lf 128655343566906) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 8855446076609906966728) (lf 3195139)) (node (lf 8043618172539944263818) (lf 136902151184565) (lf 68725718605853) (lf 3506497))) (node (node (node (lf 900812294115631238) (lf 105562780467216) (lf 900812294115631238) (lf 900812294115631238)) (lf 811043) (lf 811075) (lf 129207851638955)) (node (node (lf 79724190736521) (lf 12886237248) (lf 79724190736521) (lf 79724190736521)) (lf 1417261) (lf 15906480331) (lf 139104933028083)) (node (node (lf 10671546503) (lf 14630469699) (lf 10671546503) (lf 10671546503)) (lf 32439284441139) (lf 14698569875) (lf 3522833)) (node (lf 121508719730837) (lf 12685107379) (lf 123709890928797) (lf 3408207))) (node (node (node (lf 13624369291) (lf 105563317338136) (lf 13624369291) (lf 13624369291)) (lf 98967590600866) (lf 13893165191) (lf 132507057873101)) (node (node (lf 7674638256168252850316) (lf 16912769148) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 114912858300559) (lf 205616728391734)) (node (node (lf 720660063086346376) (lf 14630559834) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825639445) (lf 16443416725) (lf 3522847)) (node (lf 10671546511) (lf 68723839311925) (lf 1585320401323032608) (lf 3408225)))) (node (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 53328528744465) (lf 9298023808194401697964) (lf 15637995687)) (node (node (lf 43432789811215) (lf 128653330300956) (lf 43432789811215) (lf 43432789811215)) (lf 11342766217) (lf 58829979639883) (lf 132507057856721)) (node (node (lf 12013756563) (lf 827446) (lf 12013756563) (lf 12013756563)) (lf 35737416622097) (lf 132505178595529) (lf 1711436585126035516)) (node (node (lf 120407060603027) (lf 138554169589866) (lf 120407060603027) (lf 120407060603027)) (lf 3691307031) (lf 121510733439179) (lf 3211577))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 123708011454621) (lf 1441187618644951072) (lf 136905372803273)) (node (node (lf 113810124955783) (lf 128653464518686) (lf 113810124955783) (lf 113810124955783)) (lf 90067113590792198824411146) (lf 1053955576194228362) (lf 134706483716275)) (node (node (lf 17044108140563) (lf 138550948364346) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849681) (lf 8855446076609906933904) (lf 3293443)) (node (lf 33537051025421) (lf 136902151184537) (lf 53332555702301) (lf 3195205))) (node (node (node (lf 1812062219) (lf 123154966773776) (lf 1812062219) (lf 1812062219)) (lf 1859747) (lf 1745097) (lf 129758144315562)) (node (node (lf 97316511015049) (lf 14631067738) (lf 97316511015049) (lf 97316511015049)) (lf 7315234859) (lf 14027432077) (lf 139104664576181)) (node (node (lf 48932092846101) (lf 16241279043) (lf 48932092846101) (lf 48932092846101)) (lf 63225878437907) (lf 1744981) (lf 3424537)) (node (lf 8117414157133615939732) (lf 12550824091) (lf 139103053717661) (lf 3162451))) (node (node (node (lf 86321394720907) (lf 128653061865496) (lf 86321394720907) (lf 86321394720907)) (lf 10846928731713944436742) (lf 7047028807) (lf 130307900154029)) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 114363102445710) (lf 8121131065)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (lf 93091568025198314593337364) (lf 14094483606) (lf 3260709)) (node (lf 18144022470673) (lf 106115557187757) (lf 15101296848) (lf 3539297))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (lf 53328528793625) (lf 103916399599773) (lf 123709823778976)) (node (node (lf 95118293082253) (lf 86871887822876) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 7047028745) (lf 1135039063399416012)) (node (node (lf 5570224147) (lf 128654538260526) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 53331750412361) (lf 66527500640313)) (node (node (lf 50031738724379) (lf 133055940280416) (lf 50031738724379) (lf 50031738724379)) (lf 12416622741) (lf 66526963769417) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3506545) (lf 2617434119) (lf 2617434119)) (lf 123705863954589) (lf 1532079) (lf 15168225446)) (node (node (lf 87420906365067) (lf 10603487262) (lf 87420906365067) (lf 87420906365067)) (lf 12416524425) (lf 129206509478091) (lf 132506990739632)) (node (node (lf 29138736029715) (lf 16912449590) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672337) (lf 132506252353741) (lf 139104597410012)) (node (node (lf 120407194820755) (lf 138554706460786) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023607) (lf 120960977551514) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (lf 7084274890716363292816) (lf 12953526433) (lf 59930564976683)) (node (node (lf 7600842271574581174410) (lf 11677319203) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 129204227498123) (lf 6241755211) (lf 134156727763122)) (node (node (lf 10256632912558071889926) (lf 12885729344) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 132504104607913) (lf 12470512450370236071954) (lf 3547567)) (node (lf 103914386186389) (lf 1116998273120665752) (lf 123709890977949) (lf 3162439))) (node (node (node (lf 10403029131) (lf 138548129792016) (lf 10403029131) (lf 10403029131)) (lf 10773348927599370633250) (lf 13893181639) (lf 68726792478797)) (node (node (lf 114908697043081) (lf 16107044899) (lf 114908697043081) (lf 114908697043081)) (lf 7315234829) (lf 1695823) (lf 139104664330421)) (node (node (lf 101715094462613) (lf 13825253454) (lf 101715094462613) (lf 101715094462613)) (lf 837768498751226002) (lf 5973385237) (lf 3490077)) (node (lf 1288047087694594070) (lf 35738222026797) (lf 9298167940976811278492) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3391851) (lf 1138823) (lf 1138823)) (lf 18143888220177) (lf 139101174472885) (lf 133056612294818)) (node (node (lf 918828891648401546) (lf 102265050841116) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825606697) (lf 15638077641) (lf 1135039063399170220)) (node (node (lf 10134659219) (lf 138550143057966) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 62128917192781) (lf 16712106168)) (node (node (lf 50029859659787) (lf 16107044965) (lf 50029859659787) (lf 50029859659787)) (lf 16443154581) (lf 1794139) (lf 3359023))) (node (node (node (lf 9597689991) (lf 3211639) (lf 9597689991) (lf 9597689991)) (lf 123705863954577) (lf 1581121) (lf 13282196222757233557544)) (node (node (lf 96216999387271) (lf 102265185058846) (lf 96216999387271) (lf 96216999387271)) (lf 1400875) (lf 129206375243915) (lf 1990771)) (node (node (lf 99516339626131) (lf 119859250413626) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 123709085524113) (lf 1139544861982818492)) (node (lf 120409073868939) (lf 66524816023577) (lf 53332555817037) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 95667175669776) (lf 110511187435657) (lf 110511187435657)) (lf 319523) (lf 581699) (lf 1630361895557480490)) (node (node (lf 26940249612303) (lf 12482723875) (lf 26940249612303) (lf 26940249612303)) (lf 6862972516324592599178) (lf 7315628109) (lf 68727597867123)) (node (node (lf 10671562903) (lf 136352327729216) (lf 10671562903) (lf 10671562903)) (lf 8855301943827497320616) (lf 133605361361107) (lf 3326217)) (node (lf 121508719763613) (lf 1414163272303001626) (lf 121510733389981) (lf 3244363))) (node (node (node (lf 11476787339) (lf 95667712540696) (lf 11476787339) (lf 11476787339)) (lf 1417385) (lf 13490512007) (lf 110016382146554406048989228)) (node (node (lf 6493974569610265067656) (lf 16643981347) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685025453) (lf 1504246261309030414) (lf 991347)) (node (node (lf 101715094446217) (lf 136353267253326) (lf 101715094446217) (lf 101715094446217)) (lf 3557187605) (lf 14295916693) (lf 3440927)) (node (lf 10805829783) (lf 68723570860085) (lf 53332287299617) (lf 3539291)))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (lf 53328528777233) (lf 139100905971869) (lf 958565)) (node (node (lf 17043571204103) (lf 119857237147676) (lf 17043571204103) (lf 17043571204103)) (lf 7046766601) (lf 1663051) (lf 1657386792527921200)) (node (node (lf 10403111059) (lf 13825065014) (lf 10403111059) (lf 10403111059)) (lf 62125695688749) (lf 132505178595533) (lf 1711436585663037532)) (node (node (lf 87421711769739) (lf 131957099724906) (lf 87421711769739) (lf 87421711769739)) (lf 3825655831) (lf 1558296054712647706) (lf 3522863))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (lf 123705863938201) (lf 1441187618913452080) (lf 16712016073)) (node (node (lf 96217938911371) (lf 119857371365406) (lf 96217938911371) (lf 96217938911371)) (lf 58827831894059) (lf 129207314768011) (lf 7718330419)) (node (node (lf 954862087250813074) (lf 131953878499386) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524493969) (lf 8265082710607389065360) (lf 3219847)) (node (lf 8043618171440365453450) (lf 136901614280857) (lf 68725987057749) (lf 3522881))) (node (node (node (lf 900812294652502150) (lf 9664225296) (lf 900812294652502150) (lf 900812294652502150)) (lf 1368227) (lf 696393) (lf 129758144512202)) (node (node (lf 97316511015053) (lf 13825064995) (lf 97316511015053) (lf 97316511015053)) (lf 3288703019) (lf 13758980237) (lf 136905641320661)) (node (node (lf 711652314142883974) (lf 15033172035) (lf 711652314142883974) (lf 711652314142883974)) (lf 63225878454323) (lf 16309182611) (lf 3424531)) (node (lf 121508719730829) (lf 12685107355) (lf 139103322218701) (lf 3457359))) (node (node (node (lf 13624500363) (lf 113259898847256) (lf 13624500363) (lf 13624500363)) (lf 1368103) (lf 1630343) (lf 132507057873069)) (node (node (lf 7674638256168252850312) (lf 11677384750) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 114363102478534) (lf 2039929)) (node (node (lf 828750302635278484) (lf 128657491050586) (lf 828750302635278484) (lf 828750302635278484)) (lf 7852204085) (lf 1098999269653364884) (lf 3178789)) (node (lf 720663361889681550) (lf 68723839311917) (lf 1585320401054597152) (lf 3473761)))) (node (node (node (node (lf 1543577607) (lf 3408241) (lf 1543577607) (lf 1543577607)) (lf 53330676293657) (lf 9298010295745849426076) (lf 15571108038)) (node (node (lf 43433863553039) (lf 131951865233436) (lf 43433863553039) (lf 43433863553039)) (lf 15637749927) (lf 50033081278475) (lf 132507057856689)) (node (node (lf 14161240211) (lf 15704342582) (lf 14161240211) (lf 14161240211)) (lf 62126769446959) (lf 114912858284177) (lf 139104664527069)) (node (node (lf 102814874558603) (lf 133057014022256) (lf 102814874558603) (lf 102814874558603)) (lf 1515577) (lf 121510733439131) (lf 3359035))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (lf 106113677861009) (lf 12953559225) (lf 136905372803241)) (node (node (lf 113811198697607) (lf 131951999451166) (lf 113811198697607) (lf 113811198697607)) (lf 90068884478223274941366282) (lf 1053962173263995018) (lf 134706483585203)) (node (node (lf 17044108140551) (lf 12885450816) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766673) (lf 8855446076609772716176) (lf 3326211)) (node (lf 85837127663781805736280084) (lf 136901614182553) (lf 68725987057693) (lf 3227973))) (node (node (node (lf 5033287691) (lf 128652524994576) (lf 5033287691) (lf 5033287691)) (lf 368675) (lf 1745101) (lf 129207784521898)) (node (node (lf 114908697059465) (lf 15033172003) (lf 114908697059465) (lf 114908697059465)) (lf 4094042157) (lf 15906611405) (lf 134706483601589)) (node (node (lf 84626873552489231146975240) (lf 16643981379) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 92487031301390908245950482) (lf 5973385299) (lf 3522841)) (node (lf 8117414157133615939724) (lf 102816351084699) (lf 139103053652125) (lf 3277139))) (node (node (node (lf 95117487743115) (lf 131951596797976) (lf 95117487743115) (lf 95117487743115)) (lf 11745435815) (lf 5973352521) (lf 139104396091597)) (node (node (lf 1812111379) (lf 113261375242286) (lf 1812111379) (lf 1812111379)) (lf 1360113478899417126) (lf 113813011087502) (lf 8121032793)) (node (node (lf 17044376608787) (lf 138553095848026) (lf 17044376608787) (lf 17044376608787)) (lf 12416622771) (lf 1720470) (lf 3309861)) (node (lf 35736342749213) (lf 106115557187741) (lf 123709823778976) (lf 3195235))))) (node (node (node (node (node (lf 286727) (lf 3309929) (lf 286727) (lf 286727)) (lf 35736342749201) (lf 139100906021037) (lf 1859683)) (node (node (lf 112710479126669) (lf 10940022812) (lf 112710479126669) (lf 112710479126669)) (lf 3288670247) (lf 14027399367) (lf 1135039063399415980)) (node (node (lf 5570256915) (lf 131953073193006) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 62128917192783) (lf 136905641238713)) (node (node (lf 32437673615379) (lf 136354475212896) (lf 32437673615379) (lf 32437673615379)) (lf 16443187381) (lf 53332287234073) (lf 3326247))) (node (node (node (lf 4764917767) (lf 3539313) (lf 4764917767) (lf 4764917767)) (lf 88521357598865) (lf 1532063) (lf 1908841)) (node (node (lf 96216999387275) (lf 10940039198) (lf 96216999387275) (lf 96216999387275)) (lf 15637881001) (lf 113813212455051) (lf 132506990543024)) (node (node (lf 10182981059645284720658) (lf 105565599039546) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416572945) (lf 123709085556881) (lf 139104597409980)) (node (node (lf 102815008776331) (lf 138555109113976) (lf 102815008776331) (lf 102815008776331)) (lf 66524279136281) (lf 120410617757850) (lf 3326269))) (node (node (node (lf 92919001325703) (lf 85771570872336) (lf 92919001325703) (lf 92919001325703)) (lf 8265006124671624773784) (lf 12953460897) (lf 1630362445917470794)) (node (node (lf 7600842271574581174406) (lf 11678277678) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 102816082649227) (lf 7315497035) (lf 1099011914909499570)) (node (node (lf 87421443301523) (lf 128655746220096) (lf 87421443301523) (lf 87421443301523)) (lf 132503030800529) (lf 14698586323) (lf 3383707)) (node (lf 121506572230805) (lf 1531963) (lf 139103053766869) (lf 3211591))) (node (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (lf 1384611) (lf 13893181639) (lf 68726792478765)) (node (node (lf 114910844559501) (lf 16107462768) (lf 114910844559501) (lf 114910844559501)) (lf 11879686315) (lf 44535523139599) (lf 1117027414004367540)) (node (node (lf 101715631349911) (lf 128656685744206) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 7852433429) (lf 3522845)) (node (lf 1288047087694594062) (lf 35738222026781) (lf 9298154428528259072156) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (lf 35736342732825) (lf 106115557073053) (lf 827491)) (node (node (lf 918828892453707914) (lf 105563585773596) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046832169) (lf 14027399305) (lf 1974385)) (node (node (lf 10403094675) (lf 12482723894) (lf 10403094675) (lf 10403094675)) (lf 792729753094504590) (lf 62128917192777) (lf 136905574121656)) (node (node (lf 50031738740763) (lf 16241279077) (lf 50031738740763) (lf 50031738740763)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3408175))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (lf 123708011454623) (lf 35738222010417) (lf 16712081641)) (node (node (lf 113809185431687) (lf 105563719991326) (lf 113809185431687) (lf 113809185431687)) (lf 32438747504683) (lf 129207314800843) (lf 7852679251)) (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526737) (lf 132505178546321) (lf 3162371)) (node (lf 6862900449933387776138) (lf 94300641405253634983526424) (lf 68725987057755) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 9664118800) (lf 110512261243017) (lf 110512261243017)) (lf 352291) (lf 614467) (lf 130307900334283)) (node (node (lf 82209907429036952849072140) (lf 12483584058) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8633913991695816810658) (lf 14027432139) (lf 68727597867061)) (node (node (lf 10268893319) (lf 138551351017536) (lf 10268893319) (lf 10268893319)) (lf 8855234388183685070992) (lf 133604958691475) (lf 3457297)) (node (lf 103914386137229) (lf 1414163272302936090) (lf 139103053766813) (lf 3342667))) (node (node (node (lf 13624270987) (lf 10200989720) (lf 13624270987) (lf 13624270987)) (lf 1482921) (lf 1695943) (lf 110016824868412175078228012)) (node (node (lf 7674566190327676371080) (lf 16644333688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686285) (lf 1504245711217672206) (lf 991287)) (node (node (lf 101715631349897) (lf 138552290541646) (lf 101715631349897) (lf 101715631349897)) (lf 7852171315) (lf 16443482325) (lf 3473695)) (node (lf 10671579287) (lf 68723570860077) (lf 1585320401323098192) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 53330676293661) (lf 139100905906333) (lf 15638225095)) (node (node (lf 43431850270727) (lf 123155772080156) (lf 43431850270727) (lf 43431850270727)) (lf 11879653543) (lf 50033081294923) (lf 1657386792527724592)) (node (node (lf 12013723795) (lf 14630469686) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 114912858316945) (lf 1711436585663037500)) (node (node (lf 120407194837147) (lf 133056611369066) (lf 120407194837147) (lf 120407194837147)) (lf 3691405351) (lf 1558296054712582170) (lf 3162419))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (lf 106113677893777) (lf 1441187618913452064) (lf 16712016041)) (node (node (lf 113810124955787) (lf 123155906297886) (lf 113810124955787) (lf 113810124955787)) (lf 58827026554891) (lf 1053962173398221003) (lf 7718199347)) (node (node (lf 954862087519248530) (lf 133053390143546) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849705) (lf 8855378520966094717072) (lf 3227907)) (node (lf 8043618172539877081226) (lf 106115288604825) (lf 53332555767837) (lf 3547567))) (node (node (node (lf 1138699) (lf 113259361976336) (lf 1138699) (lf 1138699)) (lf 1400995) (lf 11953940565911115726914) (lf 129758144512170)) (node (node (lf 114908697059469) (lf 13825761358) (lf 114908697059469) (lf 114908697059469)) (lf 4094009387) (lf 14832771277) (lf 136905641320629)) (node (node (lf 1253401) (lf 15704342595) (lf 1253401) (lf 1253401)) (lf 32439284424723) (lf 133605361344659) (lf 3277077)) (node (lf 6936696433977169445004) (lf 103916399648939) (lf 123709890863261) (lf 3490127))) (node (node (node (lf 7453250302387237781643) (lf 119856968712216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 30239724216359) (lf 5436416071) (lf 139104127639757)) (node (node (lf 7674638256168252833928) (lf 102266258800686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 936862535504150670) (lf 8121131113)) (node (node (lf 828750302635278472) (lf 131956025983066) (lf 828750302635278472) (lf 828750302635278472)) (lf 4094074901) (lf 14161600663) (lf 3195173)) (node (lf 1318945) (lf 68723839311901) (lf 12986944727638820388896) (lf 3490145)))) (node (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (lf 53330676293649) (lf 1581243) (lf 15571108006)) (node (node (lf 43432789794827) (lf 133051376877596) (lf 43432789794827) (lf 43432789794827)) (lf 12416589993) (lf 99739700883462732043010058) (lf 132507057660081)) (node (node (lf 14161436819) (lf 16107044918) (lf 14161436819) (lf 14161436819)) (lf 62125695688721) (lf 132506252353743) (lf 139104664527037)) (node (node (lf 120407060603019) (lf 136355548954736) (lf 120407060603019) (lf 120407060603019)) (lf 35737953558581) (lf 120960977617098) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (lf 123705863905425) (lf 12953559217) (lf 136904835670185)) (node (node (lf 113811198828687) (lf 133051511095326) (lf 113811198828687) (lf 113811198828687)) (lf 96218878664843) (lf 1053962173398212746) (lf 133605898215603)) (node (node (lf 30238650343447) (lf 113262583201856) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 1728595) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 864792845361676440) (lf 123709890978005) (lf 3260741))) (node (node (node (lf 2885902347) (lf 131951059927056) (lf 2885902347) (lf 2885902347)) (lf 434211) (lf 14228750536) (lf 1941613)) (node (node (lf 114909770817679) (lf 15033720928) (lf 114909770817679) (lf 114909770817679)) (lf 3288702989) (lf 14832738445) (lf 139104933028053)) (node (node (lf 84628054252200188107210772) (lf 16912449603) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 133603213615283) (lf 7852433491) (lf 3244315)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3293523))) (node (node (node (lf 112709673787531) (lf 133051108442136) (lf 112709673787531) (lf 112709673787531)) (lf 11342766215) (lf 7047094345) (lf 139104396091565)) (node (node (lf 5570207763) (lf 119858445107246) (lf 5570207763) (lf 5570207763)) (lf 1360113478899417102) (lf 1712209) (lf 8121032761)) (node (node (lf 17044376608779) (lf 15033213024) (lf 17044376608779) (lf 17044376608779)) (lf 12685058227) (lf 1622166) (lf 3326245)) (node (lf 53328528793629) (lf 139101174472891) (lf 15101296800) (lf 3309923))))) (node (node (node (node (node (lf 548871) (lf 3342697) (lf 548871) (lf 548871)) (lf 53328528793617) (lf 139100906021021) (lf 13060808269526108487714)) (node (node (lf 112711552868493) (lf 95667980976156) (lf 112711552868493) (lf 112711552868493)) (lf 3825541159) (lf 15638012103) (lf 1080994218401956012)) (node (node (lf 5570453523) (lf 133052584837166) (lf 5570453523) (lf 5570453523)) (lf 97318524477583) (lf 53331750412305) (lf 16712106216)) (node (node (lf 50029859659795) (lf 138553498501216) (lf 50029859659795) (lf 50029859659795)) (lf 12685058197) (lf 66526963769369) (lf 3244331))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (lf 123705863954585) (lf 1433759) (lf 66528037642313)) (node (node (lf 113809185431691) (lf 95668115193886) (lf 113809185431691) (lf 113809185431691)) (lf 15637749897) (lf 129207314784459) (lf 132506722107568)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 132505178579089) (lf 139104597278908)) (node (lf 120407194820747) (lf 35737953542169) (lf 1810525) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 86871082516496) (lf 110511187370119) (lf 110511187370119)) (lf 8265006124671624773776) (lf 106115557171361) (lf 1630362445917470762)) (node (node (lf 7600842271574514024582) (lf 442403) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 129204361715851) (lf 7315529805) (lf 133605831098546)) (node (node (lf 10268893331) (lf 131954281152576) (lf 10268893331) (lf 10268893331)) (lf 132504104607889) (lf 16309199059) (lf 3424519)) (node (lf 121508719730843) (lf 33539064422427) (lf 121510733455517) (lf 3342663))) (node (node (node (lf 13624254603) (lf 86871619387416) (lf 13624254603) (lf 13624254603)) (lf 1417379) (lf 113812943986823) (lf 68727060930637)) (node (node (lf 114910844559497) (lf 16241279011) (lf 114910844559497) (lf 114910844559497)) (lf 12684992683) (lf 1504246261309063238) (lf 1135041812513849524)) (node (node (lf 101715094462601) (lf 131955220676686) (lf 101715094462601) (lf 101715094462601)) (lf 3825639475) (lf 14832804051) (lf 3359007)) (node (lf 1288047087694561294) (lf 68723839311931) (lf 9298167940976408625308) (lf 3473755)))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (lf 53328528777241) (lf 139101174472877) (lf 860261)) (node (node (lf 918828892453732493) (lf 10469531676) (lf 918828892453732493) (lf 918828892453732493)) (lf 3825541129) (lf 15638012041) (lf 62129722499121)) (node (node (lf 12013707411) (lf 12885426230) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 62128917192721) (lf 16712007864)) (node (node (lf 85231410240267290920763402) (lf 16643981413) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 3825655859) (lf 51133398212635) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 88521223381137) (lf 35738221944865) (lf 16175145161)) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (lf 58827026571307) (lf 120410416439435) (lf 7852679219)) (node (node (lf 117108525703317) (lf 12483076154) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 132506252353681) (lf 3187075)) (node (lf 8043618172539944263826) (lf 106115288703129) (lf 53332555816989) (lf 3473729))) (node (node (node (lf 756688309946753158) (lf 102264245534736) (lf 756688309946753158) (lf 756688309946753158)) (lf 417827) (lf 680003) (lf 130307900334251)) (node (node (lf 82209907429036952849072136) (lf 12885426211) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8633859947400709554314) (lf 14832738507) (lf 112434528969722038816768052)) (node (node (lf 10671546515) (lf 13825065027) (lf 10671546515) (lf 10671546515)) (lf 1466419) (lf 16309248211) (lf 3490065)) (node (lf 121506572181645) (lf 1414162721943142426) (lf 139103322218709) (lf 3359055))) (node (node (node (lf 11476885643) (lf 102264782405656) (lf 11476885643) (lf 11476885643)) (lf 1482925) (lf 13893165191) (lf 139104396091627)) (node (node (lf 7674638247921714299016) (lf 16912449571) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906250925) (lf 114912858300615) (lf 942135)) (node (node (lf 6789122479188201341064) (lf 123159932829786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094107701) (lf 14832803989) (lf 3490079)) (node (lf 10671579279) (lf 68723570860061) (lf 1585320401323098144) (lf 3375457)))) (node (node (node (node (lf 89070240874630) (lf 3285391) (lf 89070240874630) (lf 89070240874630)) (lf 35736342700049) (lf 7084401006900703232156) (lf 15638225063)) (node (node (lf 25840603766799) (lf 10469810204) (lf 25840603766799) (lf 25840603766799)) (lf 12416524455) (lf 58829174317131) (lf 1657386792259289136)) (node (node (lf 14161207443) (lf 15033172022) (lf 14161207443) (lf 14161207443)) (lf 62125695688745) (lf 123709085573321) (lf 1711436585662906428)) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (lf 3691405335) (lf 1558295504352788506) (lf 3473717))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (lf 123705863938193) (lf 1441187618913386528) (lf 15638012073)) (node (node (lf 113811198697611) (lf 10604027934) (lf 113811198697611) (lf 113811198697611)) (lf 58827831861259) (lf 981897982156300426) (lf 134706483716307)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 8855446076609906966672) (lf 3260675)) (node (lf 1286173) (lf 136902151184553) (lf 68725987057741) (lf 3178821))) (node (node (node (lf 1006739467) (lf 119856431841296) (lf 1006739467) (lf 1006739467)) (lf 1466531) (lf 1679561) (lf 1062978719843958954)) (node (node (lf 88520417992841) (lf 14630469667) (lf 88520417992841) (lf 88520417992841)) (lf 3020251149) (lf 15906513101) (lf 139104664576213)) (node (node (lf 48932092846103) (lf 16107044931) (lf 48932092846103) (lf 48932092846103)) (lf 63225878470707) (lf 1089990970819895442) (lf 3211543)) (node (lf 8117288054694580748428) (lf 12550824107) (lf 139103322218653) (lf 3539279))) (node (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (lf 30239724199943) (lf 5973286983) (lf 139104127639725)) (node (node (lf 1204243) (lf 105564793733166) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 114363102478478) (lf 8121131097)) (node (node (lf 828750302635262088) (lf 133055537627226) (lf 828750302635262088) (lf 828750302635262088)) (lf 7852236853) (lf 1720518) (lf 3227941)) (node (lf 18144022470681) (lf 95509714816837451367415836) (lf 123709890896033) (lf 3514795)))) (node (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (lf 88521357631641) (lf 1581231) (lf 127558517047462)) (node (node (lf 43432789794823) (lf 136349911810076) (lf 43432789794823) (lf 43432789794823)) (lf 11879653513) (lf 99740291233316286277107722) (lf 132506789224625)) (node (node (lf 7748434236364146507923) (lf 16241279030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 123709085573265) (lf 139104664395965)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 990912328639266970) (lf 3473723))) (node (node (node (lf 9740205152083120300038) (lf 3539325) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 123708011454617) (lf 12953559201) (lf 1117024664621220008)) (node (node (lf 6420178585566483398790) (lf 136350046027806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102815948431499) (lf 1679437) (lf 134156727894226)) (node (node (lf 30238650327059) (lf 119859653066816) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833297) (lf 63228026200147) (lf 3482023)) (node (lf 121506840682651) (lf 1116998273120764072) (lf 123709890977997) (lf 3293509))) (node (node (node (lf 5033385995) (lf 133050571571216) (lf 5033385995) (lf 5033385995)) (lf 368681) (lf 1630279) (lf 68727060930667)) (node (node (lf 114910844559503) (lf 15704342563) (lf 114910844559503) (lf 114910844559503)) (lf 7315267629) (lf 15906480269) (lf 139104933028021)) (node (node (lf 88520954929301) (lf 119860592590926) (lf 88520954929301) (lf 88520954929301)) (lf 133602810945683) (lf 6241853525) (lf 3375389)) (node (lf 8117414157133615890572) (lf 1548349) (lf 8265136760400524181660) (lf 3342675))) (node (node (node (lf 95118293049483) (lf 136349643374616) (lf 95118293049483) (lf 95118293049483)) (lf 11745419399) (lf 7047159881) (lf 132507057627309)) (node (node (lf 1812127763) (lf 123156980039726) (lf 1812127763) (lf 1812127763)) (lf 1360113478899384334) (lf 53331750412365) (lf 8120901689)) (node (node (lf 32437673631771) (lf 128657893703776) (lf 32437673631771) (lf 32437673631771)) (lf 16443154611) (lf 14094483606) (lf 3162407)) (node (lf 18144022437905) (lf 103916399665309) (lf 123709823778976) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23fa4d3c54f0aed 0x19b24d4c859063a 0xca447b49ab8c22 0xc6c42849ad863a) (w 0x139a4d7c9ad1096 0x117c2bb49b18a0a 0x26d604b82fc9367 0x1ea44dbc8410ecd)) (q (w 0x1ea24ddc1e31373 0x26e421b49bd9082 0x27060c681e2937f 0x1ec23d9c7430f65) (w 0x270e3b784390e82 0x186a4e2c18d1259 0x21043c549c78c12 0x272e10485f29393))) (q (q (w 0x79c4e6c9b70fdd 0x2746420879a939f 0x274e45d850f108d 0x98c3df87ed0ef5) (w 0x1e2a4ebc45513ab 0xa6c31f49d9937a 0x27762a7859c93b7 0x20624efc03309f1)) (q (w 0x146c22e49e19082 0x138422e49e38a2a 0x279e08c86c693cb 0x7943b8c7430ee1) (w 0x1eec416881293d3 0x1d3a336c4550cda 0x272440c474f8fee 0x27ae18d84389027)))) (q (q (q (w 0x27b63c788210ed9 0x7924f7c14d0af9 0x27ce10489f1831a 0x21624fac2b305f9) (w 0x1a5a4fbc209040a 0x206421c85f30e06 0x5a381c7a90fde 0x1e524fcc25706c2)) (q (w 0xd6c3b987959062 0xf9c21949fb84c6 0x27fe1c286e893fb 0x1172500c4850af9) (w 0x4f40f34a038a26 0xdec1b14a058406 0x28264e887a8940f 0x8241f384350792))) (q (q (w 0x283633786a09417 0x79a507c6d10d85 0x1fc2508c4371372 0x1622509c8371072) (w 0x229a2c4c7330fc2 0x20d2399c421083e 0x52c0b847e18e8a 0x22b420888c0942b)) (q (w 0x28663fb87f4942f 0x28762f88a1b8f62 0x20843e94a1f886e 0x288629486008fa7) (w 0x1e443eac7f70fa9 0x28963f087669447 0x1eaa513c9cd0be1 0x5a514c8371072))))) (q (q (q (q (w 0x1f8a515c199033a 0x28be3f78a2d9082 0x1e72518c7410f41 0x28d63b48a339072) (w 0x24aa518ca310fd1 0x5a515c8cd1456 0x65c0cd88d991b2 0x20d2515ca2b033e)) (q (w 0x23c400b4a37945a 0x234646880169473 0x5a46ec8dd002d 0x205c3bc48cd919a) (w 0x49609282630eaa 0x173c3aac51708b9 0x28ee2fe86010ba6 0x1d5251ec46d09e5))) (q (q (w 0x173c22e47558b7e 0x286c21b4a3f8ba6 0x1e3e39f878e9483 0xbfa521c7af05fe) (w 0x6ba3c5c7450f16 0x11720d7c1b10022 0x291649e81b18a22 0x1d9a523c34f0795)) (q (w 0x1d0c412476793c2 0x1bb44894a498d2e 0x232400b4a4b92d6 0x29363a187929193) (w 0x20da527c5c908b9 0x1d043b74a519072 0x25041d189848edf 0x1edc22a4a53922e)))) (q (q (q (w 0x23c6478827094ab 0x295e45486ed117d 0x1cf6131873d0ef9 0x1df622a837113a9) (w 0x1c2a4eac1170b41 0x10944864a598da2 0x243c376894a94b7 0x297e376898494bb)) (q (w 0x1fd42f88a61922e 0x1b4436047418e82 0x1f863f087ce94c7 0x10da532c6090ca9) (w 0x21043e74a679486 0x1f92535c7ef14d3 0x118c27c4a6d9072 0x29c6368870694df))) (q (q (w 0x13ac539c7d30ed9 0x29de33d86a494eb 0x29e613d86310c41 0x1ee253dc39b0e15) (w 0x79a2c4c4550b12 0x29f645388fb14ea 0x13e4279806d017d 0x2a06257859c94ff)) (q (w 0x2a0e1f383e51141 0x2a1644e83e51269 0x2a1e44383f51215 0x5a544c9c303cd) (w 0x235400b4a8b918a 0x2a362e581d691ab 0x2a3e17f89ed03cd 0x2a462ed841503b9)))))) (q (q (q (q (q (w 0x1a9a549c5490af5 0x207a54ac2950536 0x19643054a978e7e 0x16c44b74a9980e2) (w 0x196254dc895130e 0x1a2a54ec2e705e6 0x116c29d4a9f89ae 0x21044044aa188b2)) (q (w 0x2a9623884f89547 0x2a9e1f782b30799 0xf061e1826d0781 0x10e21e1c3190871) (w 0x1ac0754a439486 0x27844044aa980ca 0x2aae32e86a29013 0xd22556c5450af1))) (q (q (w 0x28a421a4aaf853a 0x2ace55188349563 0x5a55ac2a50921 0x10d255bc151029e) (w 0x28241e54ab98f52 0x20c43964abb886a 0x98c0048773157b 0x2b0615782b5157f)) (q (w 0xc02561c30f0d49 0x276421b4ac58566 0x1cb400449d985fa 0x161c2fa472d8e5e) (w 0x2b1e528881a8e5f 0x2372564c03b09f1 0x20e43c64acb8346 0x21fa3cec79d159b)))) (q (q (q (w 0x10d2567c3a10746 0x28241e64ad19412 0x24dc159890895a7 0x2b5e28c845c95ab) (w 0x1c623a1c7430f45 0x274441a47a38cba 0x1bc038865a95b3 0x2b7625684fa95b7)) (q (w 0x196a56fc15111b9 0x10e2570c06b00da 0x19bc32a4ae38746 0x1f3e4f087ce95cb) (w 0x1cfe40f873f0f5d 0x293a40fc66f0e45 0x51c2bc49e18b8a 0x2b9e410880c949f))) (q (q (w 0xe24391479f8f3e 0xd5c1e54ae98e52 0x2bae159864886af 0x1e7e324879f0799) (w 0x1a1a576c8391015 0x19743944aef8d3a 0x18bc3504af187be 0x204e40982fc95e7)) (q (w 0x1f62405cacd1015 0x1f223ecc7b71062 0x12743db87c99062 0x16f43aa449d88aa) (w 0x2b3628e85f88eab 0x2e605c80bd1515 0x217257ac6dd0e4d 0xc6c57bc9050632))))) (q (q (q (q (w 0x26bc57b4af985f2 0x2bee32f871895ef 0x252a57ecab30e31 0x118c2be43a5874a) (w 0x2c062a785a495ff 0x13ea581c65f0d29 0x145c5224b0588da 0x1a427b4a45927a)) (q (w 0x2c26231845c960f 0x2232585c5bf08b9 0x118c2794b0d87de 0x2c4626785a0961f) (w 0x17e2250c4a108b9 0x121422e4b138916 0x2c562fc857d099a 0x1172561c65d1585))) (q (q (w 0xe143734b178ace 0x2c2a58cc7070e1e 0x7ac3004b0b8b7a 0x2c760f585fc9637) (w 0x2c7e31286c90e0d 0x2c861cd86250e1d 0x6c2591c2810c39 0x29243c941b18a2e)) (q (w 0x21a643480168f27 0x1d163a288350e31 0x11540048abd0f6d 0xd441aa8abe8f6f) (w 0x2af61c486e89493 0x10340ea4b258e3e 0x159c2fe4b2780fe 0x99400b4b298af6)))) (q (q (q (w 0x2cae294845c84cb 0x2cb630084d50bf9 0x17ba597c3df0e51 0x116c2f14a419482) (w 0x143c2f945e18bc2 0x2cc603884fa8bc7 0x15ea599c7f71045 0x129c2d14b358a9e)) (q (w 0x15b435f4b378b92 0x2cee2a585a11673 0x168259ec4ad09e5 0xa943854b3f8b86) (w 0x25c42642a58e0e 0x3ba5a1c8f31683 0x275a5a2c4d509ba 0x27342f742e385c6))) (q (q (w 0x2c442d24b4783c6 0x2d2641c87689623 0x8141e58a3503c9 0x126c3db4b4b87ce) (w 0x1214310449b892a 0xbcc3914b4d8916 0x167403884b8969f 0xfd421a4b518b42)) (q (w 0x17f411b853496a7 0x2d5622d84590bf2 0x1f8a5abc4db0d11 0x15ca3a2c5910e8a) (w 0xd0c3514b598aea 0x2d7632f864496b7 0x2d7e018848900a5 0x18b43534b618546))))))) (q (q (q (q (q (q (w 0x2d965a181e696c7 0x27043f2cb490fc9 0x2caa5a4c18d0b2a 0x6042ca4b2b8a46) (w 0xbbc5ab4b678932 0x1f9a5abc6a70d42 0x1644406c80d1042 0x17ca5b4c4990c96)) (q (w 0x2dae0f289cd939a 0x78a5b6c0990a0e 0x151425b4b6f82fe 0x7e44324b7188ba) (w 0xac0294b739086 0x15fa5bac0f501e2 0x16b42ca4b7788da 0x2c1e0388b0696f3))) (q (q (w 0x2dee2c98a2f0bdd 0x10e25bec2a300a1 0x19d43294b7f935e 0x2e0e05884f89703) (w 0x1a4a599cb330fe9 0x23f25c2c629064e 0xd3c3614b878a9e 0x17cc53584e69713)) (q (w 0x2e364e681e29717 0x1d25c7c5050d21 0x140c2f94b9180f2 0x2e56297884a9727) (w 0x221a5cbc20310d5 0x1f0422a4b99880e 0x2e6e021816e8f83 0x23da5ceca290e31)))) (q (q (q (w 0xf9c47a4b9f8e66 0xb244fc4ba191ee 0x2e962d888869747 0x2e9e1b180110595) (w 0x2ea62bb803b0af5 0x13ca5d5c4fd09e5 0x2e825d6c4f7006e 0x2e864538733084a)) (q (w 0x17b25d7c3ef0795 0x1a425d8c6911666 0x1bb44794bb38f9e 0x1b4c5dbc909176b) (w 0x2eee3048bb98d7e 0x7d418780f11095 0x1a52065c0910196 0x2e8c5d34bbd8a0a))) (q (q (w 0x18d430d861d007a 0x196c1bf82710dd2 0x19e430486bf0d8e 0x2eec22e84d10cea) (w 0x28bc2f84ba7918a 0x19c42a3845c977f 0x2f0e26b85f89783 0x2f1e22e8bc589b6)) (q (w 0xa5c3874bc98a8e 0x281a5e5c6350c3a 0x1b54360870b07ae 0x196c4628bcb04e2) (w 0x2f3622e84d10cf2 0x1b5422e867904e1 0x1eec22a46798ad2 0x18245e586788f77))))) (q (q (q (q (w 0x2f3233cc8c5174e 0x151c5d3811d0c12 0x2e9c30486790d82 0x20f437a87128cf3) (w 0x2ec42f687f50fee 0x242451e88fb0a0a 0x5ca37ac90b0b5a 0x1fc42ba85f103ea)) (q (w 0x20dc31f88390c36 0x1ba41c5871304da 0x1c4a3fac6c913fe 0xa0241bc691158e) (w 0x18fc30d861d08e6 0x23141eb83629763 0x1fd43608bb104da 0x28f443588fb0a0a))) (q (q (w 0x16b437a85870aa6 0x19d426b865b1216 0x1974462845d09a2 0x24244828609174e) (w 0x19e65d385470cf2 0x1bd630d89db0c45 0x19e65d38679170d 0x19e447f8bc9174d)) (q (w 0x1fd631687068cf3 0x19e65d38bc10cf1 0x1c8a4edc18d1741 0x2e5c4534ba78da2) (w 0x5c55b8147172f 0x8745cf4ab7918a 0x6341e74b9f840e 0x3b25e0c8f51763)))) (q (q (q (w 0x2a1c47b4bc98086 0x18042ea8bcd845a 0x88c5e64bcf8bf2 0x2f365e784d50bfa) (w 0x212a5e7c6c90e2d 0x6342ca4bd1846e 0x14245e8860297a7 0x1efc22a460389fa)) (q (w 0x2f46253859c8f7f 0x1afc363837f0dd1 0x2f5e1168b2c97ab 0x2f662748a6b0be1) (w 0x2e6447a4bdb8132 0x11525ccc18d0302 0x1fdc3f447d98fb2 0x2f7e0d585a497bb))) (q (q (w 0x2f8647a8425114d 0x1f8e21a89bd0fc5 0xd3c15583d71781 0x23d45d083c8937b) (w 0xd3c15583d7137a 0x6040c18be0937b 0x2f0609785729743 0x12da2e2c5c50e45)) (q (w 0x2f8632a865300e6 0x194a5f1c5cf0e45 0x2ea400b4be58926 0x12dc2d08be78232) (w 0x18fc5914be980e6 0x11c44fc82cb04d6 0x15b436986f517d2 0x1cc36386bf08b6)))))) (q (q (q (q (q (w 0xf5417382ca9647 0x4641ed836287ab 0x1cc46284b70b42 0x116c2b68b23159a) (w 0x1afc363837f118a 0x133c26685f887b7 0xf6c5f4c45d1647 0x19e453286090ca6)) (q (w 0x23145f38b3a87b7 0x116c03984b70d8e 0x1c5c4ed8b789677 0x21043fb88350fd2) (w 0x26f447a879b0f42 0x15da3cdc5ad07ae 0x299459d87e988da 0x210633c86090ca6))) (q (q (w 0x1c5a3cdc79b1215 0x1ca43cd48f595b2 0x117425384cf11fa 0x1b241ed88ff1082) (w 0x1cc1ea84930d7e 0x299430486c70ca6 0x1a821eac8c50cf2 0x90442543db8c5a)) (q (w 0x2640f2479b91ee 0x231622f84ea9083 0x7924dec3a10871 0xa024edc09914ea) (w 0x964305428184a6 0xb2e12a82ca8c17 0xb3a166c2550599 0x95c1b142cf84aa)))) (q (q (q (w 0x281e12b8a0686c7 0x2e253ac42b15ed 0x15b459240b9816a 0xaee12682ba95ef) (w 0x127a230c44b08c1 0x183c315449f889a 0x1b3e30986ce8c57 0x19aa1adc24f06b5)) (q (w 0x113c2a1466b8c22 0xae612682b88a87 0x181a13cc24b04f1 0x51c549460784a2) (w 0x2a460448a909527 0x2d524fdc24f13f5 0x96454c4b258ba2 0x2b061268ac09533))) (q (q (w 0x2224dc44d0935 0x1cec00447398e72 0x1cc639880088e77 0x2239ac7350011) (w 0x1d1c01440098e6e 0x4263a981088053 0x98a39bc77304c5 0x1ddc13147478eea)) (q (w 0x1dce3bc82628ea7 0xde2131c77b04c5 0x1ee422a43798f2e 0x11563de84548eeb) (w 0x1d82378c82b0de1 0x20bc3ac47619072 0xa641780288eb3 0x1d32084c82f0211))))) (q (q (q (q (w 0x1fdc3b1474d9042 0x1d463da87508ec7 0x1d923adc7b50eb5 0x20c43e147658f6a) (w 0x1de6418877e8eef 0x1cc23bdc8330ff5 0x20cc3a347319066 0x1dd641987748e8f)) (q (w 0x1d4a39ac82d0e69 0x20b43dd4753905a 0x2640b80088eff 0x11523b9c8170ee5) (w 0x1fb43ee4455902e 0x1ce63f687388f2f 0x1d2a3dac7ed0f7d 0x1e9c3c2474b8f4e))) (q (q (w 0x1e263d387888f0b 0x1cea3d2c7a70f49 0x94c00b473b8f4e 0x9a6134801684a7) (w 0x5a12cc259002d 0x95c00b425584aa 0x99e133801684af 0x5a3d3c8a5002d)) (q (w 0x239400b47b991d2 0x1ef644280168f77 0x5a3dfc8ed002d 0x212400b47c391c2) (w 0x3e0078270802f 0x9c2009c01304e1 0x11443034015802a 0x135c57742718c1a)))) (q (q (q (w 0x1f760378a988c0f 0x281a3f6c20716d9 0x11c437a870b07ae 0x12dc12a86c1159a) (w 0x152c2b3854d0ad2 0xd8a238c07308ba 0x4741eb82cb04de 0x299459184708a9b)) (q (w 0x19e4304865307aa 0x1fde53687d088e3 0x15ea3fdc183175d 0x3c12b4817822a) (w 0x133c27b48218026 0x20b61f284349057 0x1a92417c0b909f1 0x1ecc21b483189b6))) (q (q (w 0xf1e1e386489067 0x20e621b873f0d29 0x2ce2424c7e503c9 0x15a436348858ace) (w 0x29cc0f248a58d82 0x13cc03684ba91c3 0x1c1c5db48e589f2 0x15b444285770c2a)) (q (w 0x2c740a948e98ace 0x17f42bd8ba902be 0x23b63618573021e 0x2d7404c8b951209) (w 0x2c7457688a714fa 0x117c09b84e70fa2 0x13f40fa85770af6 0x1b5c2fc85fd1216)))))))) (q (q (q (q (q (q (q (w 0x2d4447e849911da 0x1174474890309c6 0x1a22474c60508e2 0x23b635086a705de) (w 0x2ee447487e911f5 0xbcc34348e988ba 0x2a665f18a7d8e4e 0x23a622e854711d1)) (q (w 0x1652577c3f30e79 0x16c40c18719146e 0x1b4c3fa4b2387de 0x289651287189673) (w 0x2cee1f3873f086d 0x2d9a5aac5470fd1 0x2a5c34a4b6d8b62 0x26bc41d8509172b))) (q (q (w 0x2f3411587191096 0x2ebe596871117ae 0x2e965968223174a 0x1c6404c83f50f35) (w 0x28b43b8883503ca 0x229c0c08b670fd6 0x2cb40fa865f175e 0x1e6e2ea88870b4e)) (q (w 0x165454388330fd5 0xc3c2228ba111ee 0x221c3cd89050d4a 0x169c26d85d509aa) (w 0x2cb40fa84990e22 0x221c11c89ac8f37 0x29b440c8b6d0d2a 0x26427487d114d2)))) (q (q (q (w 0x241432f8ba5114e 0x13f429285231096 0x1264596879b0bf2 0x2a8c30286448f37) (w 0x240c3cd88e89067 0x133c51e447188e2 0x144628885f90f37 0x10da4d6c53d16ed)) (q (w 0x144447d4b77973a 0x221a238c8e908e2 0x18145ae45118c06 0x2e8630286c68c07) (w 0x2e96138873b0ffd 0x23ea5d7cac70e29 0x2ee62498499147a 0x2a2a5e6c73b0fbd))) (q (q (w 0x2f8e0098015001e 0xd3c5f3c53d0d85 0x1894139862097d7 0x13a25f7c45f17db) (w 0x2fc604c88e191c2 0x23820d9c00d0365 0x2e825f9c0990a12 0x2e9a5d0c34f0a7a)) (q (w 0x242c2e98bb71786 0xf32238c8e908e2 0x18b45ab4bc395b2 0x19741878b7697eb) (w 0x2dde31686a10d4e 0x16fc2fc84cd13b9 0x23a423888fd17ef 0x23a6528871688e3))))) (q (q (q (q (w 0x139a24dc5410935 0x1ecc21a4bf988be 0x2ff651b859297f7 0x126438987e109cd) (w 0x12643a247e18cbe 0x1bbc4794bff8cbe 0x300e2388c01920e 0x1a92602c7e50b25)) (q (w 0xc3c38c8c078cba 0x60c5fe87169813 0x1f4c2764bfd87de 0x1fec35885929817) (w 0x26e421a46b18e2e 0x303e2038726981b 0x1a2a5fccbf90aed 0x304e32d8c1185d2))) (q (q (w 0x205260ac1370af9 0x2a2a335c66b0f6a 0x44c5454c1780da 0x1684038857b1752) (w 0x306e2a28c198b3a 0x275a5fec5b117f9 0x2a2a60ec6690cce 0x1c5260fc1a70346)) (q (w 0x197c3484c2194a2 0x1ab447a87fa9847 0x1fea35ac5b10d6a 0x29f43914c258e86) (w 0x5e42d14a7d8dba 0x1c8a614c493184f 0x14f42bd4c2b8dba 0xe6c364870a985b)))) (q (q (q (w 0x30c63648836985f 0x1ac62d881830d61 0x10e4619c73f0d2d 0x30de58f8696986b) (w 0x30e60c085b10b25 0x4ca61dc3890e51 0x30f60ef81db021a 0x15da61fc0370afd)) (q (w 0x1644620c45f0a7a 0x310e5348a2d1362 0x133c3294c458fde 0x1f663ec8542988f) (w 0x1182624c4990b21 0x28642f64c4b8042 0x313e0a5857a989b 0x31462ec85db08b9))) (q (q (w 0x6045cc88870e52 0x314e29e85909733 0x14f432984930b21 0x1f5a62ac3d50c12) (w 0x151c5e04c578f66 0xa9c0ba4c598dae 0x317610d843498b7 0x15f42bb81170aad)) (q (w 0x186a630c46918bf 0x3182631c4690c5e 0x14f42c94c6188b2 0x319e234861a98cb) (w 0x318a634c4690af9 0x4142a14c6b8c12 0x1a9424586a298db 0x31c60a5857c98df)))))) (q (q (q (q (q (w 0x9c42a187970ff9 0x2de42c88645020a 0x1c4c41a8a2d1546 0xd1c21c88f68f2f) (w 0x31b42c84c73861e 0x312c2734c6d96f2 0x31cc4254c4b89d2 0x13f42f585070d4a)) (q (w 0x1f9c3d987d31896 0x1f143ed8c6d0fd6 0x1e5c331877508aa 0x115624c88f91202) (w 0x1a9a2f5c47313dd 0x18245ea4c6d868e 0x840828ba498e7 0x16542c8864500b2))) (q (q (w 0x114c6254ba589d2 0x1cc43ed87c50a86 0x16401081050012 0x139c27485950b22) (w 0x17b43f78a69145a 0x860a581f28013 0x1afa63ac6090ca5 0x188263bc6d70a8e)) (q (w 0x129c3294c7988d2 0x6745454c7b8ce2 0x31f62ce85a30aa2 0x127a63fc4090025) (w 0x320627584e700b6 0x2e5a641c4d301d9 0x2ade55b8151029a 0x3062000c00108c1)))) (q (q (q (w 0xd1c2244b978a9e 0x321639e88069833 0x15da643c0390501 0x284c2f74c8988d2) (w 0x286c2f74c8b8e2e 0x31ca647c435191b 0x32241ea4bbb9776 0x324e17382ca9923)) (q (w 0x2c0264ac46913c1 0x12cc2d14c97833a 0xba422b868a9933 0x182463a865b0cf2) (w 0x188c243861c9937 0x327e1e98728993b 0x182463a84cf17c1 0x117c09b857e9943))) (q (q (w 0x3296239857c9947 0x300a653ca2703c5 0x317a654c5f90a52 0x32b622c8cab890a) (w 0x32be22b862f11d9 0x168a658c1371859 0x42c09a4cb38926 0x164a65ac17502ee)) (q (w 0x30140f14cb19962 0x32de39e8828980b 0x2aaa65cc4591631 0x171c22e4aab861e) (w 0x304265ec5cb1977 0x3046329865b09b6 0x1c5c1cd86c90e11 0x1fc43d98a51086a))))) (q (q (q (q (w 0x2ddc27e85f10ff2 0x1d4c3c382ba96ef 0x1d4e0a88ca48577 0x29523c3c62d16ed) (w 0x1c623e4cc810f92 0x16ec1f785f11426 0x320601e828096ef 0x186a65fc67b0e45)) (q (w 0x2412640c61d1902 0x330627e850517ea 0x3202661c39b0871 0x19c43294cc59796) (w 0x332631c845c998f 0x319a665c6330c35 0x1ecc6614c678c66 0x33362b68b189987))) (q (q (w 0x2c62667c62d0fea 0x10d2668c4590c72 0x334e1f38717185e 0x2fe6249859917f1) (w 0x1ca266ac29d17c5 0x1c3a66bc677153a 0x18b46624cd98772 0x33761f3843499b7)) (q (w 0x168266fc8050c55 0x2a2c2a88ce18332 0x10da671cc7d0952 0xa5c1404ce587ce) (w 0x15f430f803919cf 0x11a4675c70f19d3 0x2e062538b8099db 0x2cde59b8675193d)))) (q (q (q (w 0x327e22c848b1631 0x78a677c0991511 0x2c7c3484cb19962 0x29443f98a970e26) (w 0xe243734b1f8fe2 0x33ce20a872899e3 0xa743874cf58cee 0x33de337863b0d46)) (q (w 0x300a67cc2e50691 0x2cec34b4cfb88b2 0x2dfe5bf88f69677 0x33f632f8b1f0be1) (w 0x33fe209841517c5 0x1442680c6810e51 0x126a288c5a70b62 0xf9c520449b8a7e))) (q (q (w 0x221c67f87268a7f 0x17c2520c5a70b5e 0x1fc427486970196 0x134c26687d3152e) (w 0x124c5f087e714da 0x326c33c8c550a0a 0x18243168633120a 0x242c2d6858b09c6)) (q (w 0x121c2bb40cb8c4a 0x30021eac3d51937 0x1c5a065cbb70196 0x18246624ab19562) (w 0x30045db80cb1a07 0xf562a783d48197 0x1b1a682c54f1921 0x341447e4d078aaa))))))) (q (q (q (q (q (q (w 0x32e60088ff0196 0x18cc33c8ca1174d 0x1b44271858b0e0e 0x23f41ea87069a0b) (w 0x300406586d11a0a 0x330c38440cb976e 0x2f8c2f786d50ff2 0xc3c19f83450436)) (q (w 0x212c63686a711ee 0x13f42828507120a 0x1aac46188f90012 0x1f8a1eacbb71802) (w 0xcfc35447e387ce 0xf9c3c34cc38cfe 0x342662188189a0b 0x1264282865f0d22))) (q (q (w 0x18b44824d0b8b5a 0x240c5db8d0b1a1b 0x2ccc2f84d0b8c4a 0x34462ad85909a1f) (w 0x17b441a8797145a 0x141432f8b1f0e26 0x2f8a689c5ad0932 0x23b435083bb0cfe)) (q (w 0x241ea84fd10d6 0x1aac5db88c311f2 0x16b448184991802 0x197422a40099216) (w 0x1aac2c285810f2e 0xf562d684991802 0x2a8c21c8aab0c89 0x11563fc87ef0f66)))) (q (q (q (w 0x141c4768cc31095 0x82422a85f109fa 0x181435b8c4f114e 0xee46408be311ee) (w 0x241ea886b0776 0xe6c36a85ad0932 0x1b2468989050e1e 0x240c4858d0b0e0e)) (q (w 0x265db8c010d56 0x221c207821511ed 0xf561c08cff17c6 0x117440c88331109) (w 0x1c9432e84db0d22 0x31142f883d50e4e 0x1c2c24c85050c66 0x1b443838625054a))) (q (q (w 0x2fea1eacbb71802 0xf54686445587be 0x2436887071206 0xa945208bb71802) (w 0x2edc60080090da2 0x18aa004c0cb11fe 0x78a1eac6cf08a6 0x13442ce4453827a)) (q (w 0x6740eb479789b6 0x2aae50c880e9067 0x241435f865f1861 0x1894660862d0c2a) (w 0x15dc2d3890b1206 0x221c0fe88a697f7 0x2fe4580819d183e 0x1c4c55b883514d2))))) (q (q (q (q (w 0x1c1c58f86c90be2 0x15ec5d48b970b4e 0x242c32f85050a9e 0x2fe626a845c956f) (w 0x1c1c369846917ea 0x15dc5fd8ab7120a 0x30044818b970a9e 0x326c4f04ab7976e)) (q (w 0x1b443838b970a9e 0x32c00488fd156e 0x2647f8bb71802 0x1b0a065c5051845) (w 0x3aa55bc6d506ba 0x19cc66a4bfb8106 0x1c9260fc6a10d4e 0x18cc2384c318cfa))) (q (q (w 0x326e5db8c010012 0x11c4660c60918cd 0x330e5db80091802 0x29a45168aa31749) (w 0x12643f08713106a 0x23e466189030cbe 0x1b2448586ab1186 0x2edc6008c9b0e0e)) (q (w 0x2a1c55847e191fa 0x11a44d348f791ee 0x2e966008471150f 0x23da3f0c0090fc2) (w 0x18040fa82370482 0x1f8427e85091096 0xe6c38386c91216 0x2edc0048c9b0e1e)))) (q (q (q (w 0x7d411c8b7e8fc3 0x1b5460f88ec91ef 0x2cac31c87070e1e 0x115c67d87e1120a) (w 0x2edc0048c0108e2 0x300458984708fc3 0x14ac47b4b7f8012 0x2e5247bc5f90bfa)) (q (w 0x14ac11c87af135e 0x197c2fc85fd11ee 0x1c3c1cd8cc31206 0x169c5db851116fe) (w 0x2423885b1110e 0x1f8448588fd1802 0x169c6548905172e 0x14460048c010fc2))) (q (q (w 0x1b443f0c6330e0d 0x2edc600847111ef 0x54a004c5110012 0xfbc35845118016) (w 0x2dfe236861a8d63 0x1c2a60fc2e90595 0x277c2be4c9b8dc2 0x29c27d49df88de)) (q (w 0x330e2b4845c9953 0x335605680a71515 0x117253eca7d08b9 0x13e2615c9e11856) (w 0x11b451e89df182e 0x33fe0f388a6982f 0x342e2f88b330d29 0x15f2686ccbd0b45)))))) (q (q (q (q (q (w 0x1fa42368c17022e 0x4dc0f88cfe982f 0x118c62f4cff8122 0x1ac27b4d1388b2) (w 0x331e2518cc69a2b 0x177a68bc6cb0e2d 0xc9c39e4d1988b2 0x19e462a4d1b8642)) (q (w 0x31566488b871982 0x1cf4403882907a9 0x1a4434a828d05b6 0x13f460b43d586ee) (w 0x1aac461890107aa 0x1c4c38c87f3152e 0xf5632f87f114a2 0x209e3da88270d9d))) (q (q (w 0x19e422e84a318e9 0x23ec3048cc118ee 0x26b42c846798012 0x1dc427c8bb919fe) (w 0x11b43f78a2d0ff2 0x229c26b8b989053 0x335405c8a010a76 0x164c24984fb19fe)) (q (w 0x1fe43b888290b22 0x2e1c23687ef145a 0x2e63f4853d0aa6 0x145428d8b5508b9) (w 0x20a65cf8c171096 0x240a05cc8ff0172 0x28b448483d518aa 0x23ec48589050fde)))) (q (q (q (w 0x20a42f843d58012 0xf54414cc1709fa 0x1b3a1eac00911f6 0x158441346cf996e) (w 0xf54600437786ee 0x12c427b43d591fe 0x229e66a8a8b1097 0x151c461c6d30d7d)) (q (w 0x1c641bb87129203 0x300433c83d486ef 0x2e441446799212 0xf5447f800911f6) (w 0x2ed433c89031802 0xf562898ad68173 0x1fd43f486b716fd 0x23ec60080b90c5a))) (q (q (w 0x146458740b98012 0x19e62a9857a8a27 0x2422414c62d1a05 0xa7435340b98172) (w 0x241623688e49207 0x239205ccbb50171 0x269c47249ad88c6 0xdf41b14a8b88c6)) (q (w 0x2c3e3188b5a95af 0x6342ca87e503d1 0x2e1e3378c6e96b7 0x17ca5ccc4cf162d) (w 0x2ed63488b9f9666 0x13ec5dcc0331949 0x31562568c7d08de 0x122c01c8ce308b9))))) (q (q (q (q (w 0x306c60b857d0c46 0x3154305846d16fe 0x23f42dd88870b4e 0x23fc05c890b0b5a) (w 0x2e5a443c00911f6 0x23f44438b978b4e 0x23fc05c890b0b5a 0x242e2aa8ce0910f)) (q (w 0x11b42be81170fd1 0x229c66a8aa4982f 0x306e1dd870e914f 0x11946654c558c6a) (w 0x31f614a828098df 0x2edc36882a51481 0x2e447e8c01110e 0x2e5c05c488791fe))) (q (q (w 0x1a5a05cc8871802 0x119c27c48879666 0x23fe0c881f288cf 0x33ec520c1b10c01) (w 0x8dc5cbc00911f6 0x154c2bb4bb78172 0x51c0b84c0188c6 0x32de0d885f89923)) (q (w 0x29fa5cbcb970171 0x88c665c46313be 0x33ec0d88c03172e 0x2edc00488fb0172) (w 0x30044178cca972f 0x1e6c2f2482f88c6 0x33ec0d885f9172e 0x1e6e05c800911f6)))) (q (q (q (w 0x15da5cbca310799 0x2e943cd45998b32 0x118c2bb479b8172 0x344c51f4ba58a9e) (w 0x23ec67d81b10bf2 0x2ede3cd80b90012 0x11c460088a7105d 0x23ec67d81b1176e)) (q (w 0x115c4d680b90012 0x33ec0d88bb708e2 0x20be05c800911f6 0x1e6c41785c10bf1) (w 0x2447d8cfb0362 0x1b7c38540098172 0x1e6e09e8b488173 0x1c9a417c56d08b9))) (q (q (w 0x21245b648a78db2 0x2ede1db870e935b 0x164a601c4d30115 0x182437a4ccb8306) (w 0xe408b82528deb 0x2454256891a99ab 0x14fe2d6853e99c3 0x158c1b880fd0249)) (q (w 0x164c14582dd02b2 0x10d421b81bd0376 0x1fbc3d98765145a 0x1df207ec3e50ff2) (w 0xa2c16e84c90ac6 0x2322092c1bd0376 0x196448d41598322 0xdc632f891a85bb))))))))) (q (q (q (q (q (q (q (q (w 0x21b22b1c3ab1241 0xf9421b477d8296 0x29a4462857c99c7 0x16b450e8ce4918b) (w 0x24842c3877c99f7 0x33fe304865a8efb 0x15f268ec3f51245 0x18a460e4d1f88de)) (q (w 0x64c0ac46278c4e 0x18a639f8b0282b3 0x323a60ec4991229 0x1cea690c5870756) (w 0x10d2691c1850312 0xdcc38b4d2587e2 0x1cda1b9c3f1086a 0x3392693c311062a))) (q (q (w 0x1ce2694c3e715a6 0x1172695c1870316 0x17e4696c5d50ba2 0x2bd62ec8af49a5f) (w 0x98a53bc52714ed 0x1c3a698c311062a 0x2d865af8b61054e 0x34ce00a80131191)) (q (w 0x17542e98d1d1111 0xd41838c7c9a3b 0x2dee2d78b7a860f 0x28f2699c00f1a65) (w 0x6343f64d358946 0x87418c8cfa9a6f 0x34ee05b84fa9a73 0x167269ec37d0e4d)))) (q (q (q (w 0x187269fc5a30236 0x133425d4d4184f6 0x350e51785908977 0x29ac2744d458bde) (w 0x3c414f8b5e9a8f 0x10246994d4981da 0x4340ef4d4b881a 0x123c5ba410d83b6)) (q (w 0x1ca26a6c0f5054e 0x23226a7c2eb05de 0x304a6a8c0ad014e 0x341a609cc750c12) (w 0x1b02683c8c913f2 0x1c4a6a9c35d0daa 0x2c448947018e02 0x35562878505109a))) (q (q (w 0x75c0ec82f10115 0x35660c18aa69aaf 0x356e0898b071191 0x35761d783b51a65) (w 0x220a6afc18103c9 0x2fc27b4d618426 0x2a9c56c8afa9ac7 0x2b427c4ad987de)) (q (w 0x27842d0446f88de 0x333666687069acb 0x15f26b3c1371401 0xbfa6b4c57719aa) (w 0x144c50147938f26 0xacc409451389e6 0xba434448139606 0x35ae26685329407))))) (q (q (q (q (w 0x95a569cad3086d 0x159c5fc4d6d822a 0xd8a6b7c5a50b46 0x1b1c35f8d7186fe) (w 0x279e2a989e69ae7 0x1c5225dc4bb09f1 0x153c3634d758cca 0x1afc1bf86c69aef)) (q (w 0xb5455f4d798a9e 0x35e41b186c69af7 0x18a46724d7d8a9e 0x12e42cf46298652) (w 0x5440a788d89aff 0x188c14d82809b03 0x86c43a4d838c36 0xf9410884369b0b))) (q (q (w 0x2b2e0d38aca9b0f 0x1a2a6c4c4691b05 0x1e741e44d8b89b6 0x196c60f86528f3b) (w 0x202e4058648983f 0x188a6c6c14f10d1 0x11a422e4d8f88da 0x364e2368d829b23)) (q (w 0x17d65818b330be9 0x1c9c39284db0bbd 0x365e18e884e9b2b 0x18943648baf0d25) (w 0x26f25d7c70f0e16 0x11b42be49bd8636 0x366e23686209b33 0xa941c084470779)))) (q (q (q (w 0x1c7c67844478e16 0xd401b86229b3b 0x3686316861c9b3f 0x368e1a883eb0791) (w 0x18046d2c5d10361 0x19dc20287249b4f 0xa94503837b1042 0x1b0435f811d0e16)) (q (w 0x134432d4da98da2 0x2844234dab8caa 0x25c42a4dad8136 0x1a5a6d6cdad1162) (w 0x14145da4daf8a12 0x14146a385f2976b 0x36c618d8a889a8f 0x21426d9c3f51129))) (q (q (w 0x36d64a088ad040e 0x17ba6dbc54f0d7d 0x4f45444db98b76 0x36f633986549b77) (w 0x36ac6dfc90108b9 0xdec4108a070582 0x1afc08e82a50e16 0x47638386330d82)) (q (w 0x24f26e0c50509d1 0x1a4c2828dc38636 0x122c3864dc58d22 0x24f405088ac9b8f) (w 0x4c00787b89b93 0x4c00788cc9b97 0x373e3fb84e89b9b 0x3732462c8c50fdd)))))) (q (q (q (q (q (w 0x159c2ab4dcd802a 0x4c3d3459b8b36 0x1f3c2744dd1801e 0x374600a8dd09ba7) (w 0x3c009801511a1 0x1b0445289fe9bab 0x1a9c26b868893ff 0x6944684dd78d46)) (q (w 0xdec1df41a18342 0x182431141a5852e 0xefe304861c86f7 0x259a6ecc04702e1) (w 0x22826edc5070a1e 0x21d26eec5ad0b5e 0x1a9a6efc9790b0e 0x16bc4454de19656))) (q (q (w 0x29a42744de3925a 0x379e33786a29bcb 0x37a639e87ff04e1 0x13a26f5c49909cd) (w 0x2c4425c4ded8932 0x302c3f34def8b4a 0x25ea605c59108be 0x37766ee88930b76)) (q (w 0x37c62fe8b2d0bc9 0x1e8a6f9c6d10e49 0x136c34347a394a2 0x2f9e3648be69beb) (w 0x37de22b84590bc9 0x22e254dcddd1535 0x37d43934ddd8cbe 0x2ea40a94df58e4a)))) (q (q (q (w 0x14ac22e4df98af6 0x27842ef4dfb8a4a 0x15b462884d5147e 0x37fe0ce85a29bfb) (w 0x115c29c4e018966 0x116c29945378a6e 0x29c05687a68a73 0x380e28285f0815b)) (q (w 0x5c2702c8850bf1 0x382611d8e078096 0x32ba705c2410c01 0x102706c4591656) (w 0x17cc2758481003a 0x207a00ec507019e 0x1ca2020c66f1876 0x1a8a61dc7251bfa))) (q (q (w 0x18542bb4dfd8c5a 0x384603881ac9c1f 0x384e36f84010e49 0x22a270acb2b0bf1) (w 0x386645e8e178dde 0x22ca70dc6df0e45 0x12642ca4e1d8932 0x3886296845c9c3f)) (q (w 0x1c9a711c19f0b41 0x182408e4e258826 0xbf402c83cc9c4f 0x38a615989c913a2) (w 0x22ca715c2b30c8d 0x4460f4e2d8b5a 0x2e8c6e8827b06c6 0x182435f86c70daa))))) (q (q (q (q (w 0x38be31a861c983f 0x38c623985530f4d 0x307a719c4231901 0x374431a861d007a) (w 0x295c3048c7505d2 0x9ec5d182ca983f 0x374431a861d007a 0x1f5a01eca570c12)) (q (w 0x7744d88883184a 0x17e408c810f116a 0xd3c458845f0f4e 0x43c0068362821f) (w 0xf417382c11156 0x134c45983db1176 0x129c26684cf09a2 0x11746d58c1f0926))) (q (q (w 0x295c36a86d308da 0x38c423486090d8e 0x38c435f403d9182 0x36a201ec609007a) (w 0x108c662410f8c12 0x2e8c6d5845d0c66 0x182436986d506c6 0x43c01e80110016)) (q (w 0x295c304811d14ae 0x7766d58d908233 0xb063048119114a 0xb041618bcb1ba1) (w 0xf408c86c10daa 0xf63048a57021e 0x466338862f08b9 0x182400582c71b05)))) (q (q (q (w 0x18243118d69007a 0x169c39442c1807a 0x295c3198dbe8587 0xb046d5803d138e) (w 0x18cc22e403d8c12 0x2e8e03881b48583 0x20ba60fc48b0c7d 0x180459685fd0916)) (q (w 0x116422d8534905f 0x36a624c8998984b 0x1caa6dfc11b0af5 0x1a1e22d85cf0d0e) (w 0x3742395c48d00a1 0x1a52718c40d0812 0xcf46e846278c4e 0x18b452b4e358686))) (q (q (w 0x14742978dac9c6f 0x1afc08a8d709c73 0x35c645285470af6 0x38ee1db83b11ba1) (w 0x375a71ec03d1179 0x7dc2294e3f8c76 0x1dd4003827888a7 0x18ac40088030ef2)) (q (w 0x142003c60f0512 0x87445a48018912 0x5da4fbc9f7108e 0x39c6ad4e4181c2) (w 0x7540b98177005a 0x34ca6adc4491c82 0x13da721c343067a 0x2d0c076891309a6))))))) (q (q (q (q (q (q (w 0x391647980910142 0x244c1a08b5f09f1 0x2440508b431c8a 0x22a420f88f3088a) (w 0x14144894e458842 0xaac32c4e47923a 0x244a725c91b1c93 0x23cc0508b430a2a)) (q (w 0xaac15982dc9c9b 0x1a5c4128a4d05fa 0x393427e84cd09ae 0xcec29d4e4d91e6) (w 0x15b437085fd1a66 0x1a7c48e8e4d08ba 0x107c222830f0916 0x107448684211152))) (q (q (w 0x1c3c15086250e16 0x27a4412453b8882 0x143c444869702fe 0x2d0c42681df040e) (w 0x15c4699833b05da 0x27a6187856d0dc2 0x5fc726c1db1111 0x1dc40f28e4f82f2)) (q (w 0x143c1768697104a 0x2d0c426834d040e 0x1a5a728c91d061e 0x81c28785a71a1e) (w 0x343e19d884d1ca2 0x10f448e89e90581 0x243421088a9083e 0xa84312870b083a)))) (q (q (q (w 0x180448b84410e1e 0x11724f4c4450a76 0x27a472186390dc2 0x27a6220870f0e16) (w 0x24544448cbd03b1 0x7944f8817902fe 0x4dc5b788889ca3 0x391448981731ab6)) (q (w 0x23cc21e8e510142 0xd341c589e908ae 0x14ec31682a104de 0x1104385870f088a) (w 0x1084454841d121a 0x34d448d4e53883e 0x1a4c282865f1226 0x34d63b68a970d2e))) (q (q (w 0x244c0bc80a103d1 0x5cc6ad81d5026e 0x80c444886d010a 0x248c69a8e5303fa) (w 0x9bc36f838b069a 0x27a4312843d061e 0x245c316891d0542 0x1c3c222853b0c02)) (q (w 0x108445484410e16 0x34ca4f4c41f11e6 0x18b448e89e91a1e 0xa8429d8601122e) (w 0x1114187870f0c4a 0x22a420f843d0882 0x14ee20e890d0842 0x5e40bf85a71c99))))) (q (q (q (q (w 0x3340f285f100ee 0x1de3a7876f1432 0x29944f4c6eb123d 0xaac159865d1236) (w 0x1e4441182fd0d2a 0x2d0c426850f00ee 0xd04699482391e6 0xc3c4114d0f8676)) (q (w 0x208e6878e43123a 0x245444485c30bf9 0x34d60f289f102fe 0x345c32e8a65123d) (w 0x248c44483ef0e32 0x169c49085c10b86 0x247c2498cfe9a2f 0x24540c686eb0b2a))) (q (q (w 0x17f449085a71a2e 0xbf415582b31236 0x1db45368a510f1e 0x208c48b8d350ed2) (w 0x243421e8445061e 0x14ec49088f3083a 0x107c21088a91686 0x135c32c48239a1e)) (q (w 0x2d343004d17899a 0x17f42ea85d108ba 0x390e3c882ff04e6 0x7a4246813702e9) (w 0x245422e818d0c02 0x17f42e185d50ba2 0x21b44448e430ede 0x81c0ff81f9122e)))) (q (q (q (w 0x1104222830f1046 0x2d0c479841d121a 0x213420f84211152 0x111430048239a1e) (w 0x393601680509c87 0x394e0bb817301ce 0x13546fb85e50ade 0x2cac6fd834c9cab)) (q (w 0x1dbc5ee8cb09caf 0xf2c43687a103ee 0xfbc48a8e5502fe 0x248c2de8889069e) (w 0x15bc2e785d1071a 0x107c7218e570ada 0x1074486843d0882 0x22a4411826f04da))) (q (q (w 0x390e2d384450842 0xd1c48e86270d2d 0x1dc454b8e511686 0x80c39787f90fe6) (w 0xc3c48c88c71222 0x189c729886c8c4f 0x169c22c85590ade 0x4b40bb462789fa)) (q (w 0x394e05089129ca3 0x359c5b281e70a36 0x80c39787f90ee2 0x179c2468e5110da) (w 0x1104491862708ba 0x243420f88f3087a 0xd941368921083a 0x111421088a91046)))))) (q (q (q (q (q (w 0x14ec72189170b4e 0x22222f3c4d509fa 0x6340bf89150b9a 0x21b472888888c4f) (w 0x359c653820303fa 0x342a397c4fd091a 0x1a74444891d03fa 0x1cbc61d8c510cba)) (q (w 0xc3c27e85e70c4e 0x1074486843d0882 0x111421088a91046 0x179e72189170b4e) (w 0x124c313c4f71225 0x7942ca80910142 0x1fe43f78771145a 0x244c5cc84f68d3b))) (q (q (w 0x4dc04880a10af6 0x189a397c1e303ca 0x107c47980910142 0x2132313c4211152) (w 0x380c283891d068e 0x11b44894b658be2 0x164c29e857716ca 0x1a74397876914da)) (q (w 0x1084454841f11e6 0x179c72189170b4e 0xd3c364838c8d3b 0x6ec1e587170242) (w 0xfbc3b08a3314a2 0xe343b4872e871b 0x32f44f088891246 0x10f4220869d122a)))) (q (q (q (w 0x1074486841f11e6 0x169c21088a91046 0x45c6a8469d8bce 0x13e42bb857d14fe) (w 0x2d94489846313be 0x245c2d38421083e 0x244a397c5e71c86 0x79404880a114de)) (q (w 0x1a7439787f90ee2 0x1084454841f11e6 0x2a1c48f45e78bce 0x24544448cbd0dd6) (w 0x24342f3818d02fe 0x10844548921083a 0x12c72845e78a76 0x196c304891e8d3b))) (q (q (w 0x1bc397c91b0dd6 0x2d6c5d181b50932 0x24540b981370226 0x754050869d197a) (w 0x4b46ad8e411226 0x7f4426886d1112 0x245c2f382070406 0x10f422085a71c86)) (q (w 0x1074486841f11e6 0x22a4411853b1242 0x39322f3c4450842 0x39440ef81731c82) (w 0x358a543c26d025a 0x2eb6210841f175a 0x43409884a11745 0x2c1c5d68c0303be))))) (q (q (q (q (w 0x107442687ed1226 0x245c13784211152 0x246a250c1790bfe 0x32041598c038c12) (w 0x1e3c37582fd123e 0x117472281e50eda 0x1074486830f0262 0x9b431f81790406)) (q (w 0x21b42c384a1068e 0x14ec2ff8921122e 0x108445488230bce 0x107c4798445087a) (w 0x151c36d85729a17 0x117449086eb123e 0x128468581df010a 0x208c543886d0b0e))) (q (q (w 0x17fc48b8441087a 0x14ec49084450bce 0x245469b89128943 0x2042d18bad109a) (w 0x4c422e84d3010a 0x161c25081d903b6 0x10f42208a8710da 0x208c490841d121a)) (q (w 0x17fc48b84211152 0x128629d84450bce 0x244c5538cb119c1 0x2d944e88a2d0c4e) (w 0x1da43f8875f03ca 0x16ec1f7838d0376 0x4841c587271246 0x107c479843d0882)))) (q (q (q (w 0x1074486817f1046 0x245c21088a903fa 0x48622285e70bfe 0x4dc2c3817310d9) (w 0x1da43f881e30bde 0x7f40bf85bb071a 0x1c9c36c89e8871b 0x4841c6c38d1246)) (q (w 0x10f422084a11112 0x208c490841d121a 0x17fc48b84211152 0x128629d84450bce) (w 0x243421e84410719 0x22a44118921083a 0x179c2ff89170842 0x2daa1c6c53b088a))) (q (q (w 0x29bc48980a10a0a 0x247443685870406 0x22c1a380d31c82 0x7640ef817900c6) (w 0x10f4220838d1112 0x9bc490841f11e6 0x245c21088a91046 0x14ec22285e70bfe)) (q (w 0x17ca1c6c4a108ae 0x1fbc48e86278a0a 0x79442689b7068e 0x32ba36dc0a10fda) (w 0x11b448f862f138e 0x29bc6a8834d0dd6 0x107c47986db1226 0x4ac250826f04da)))))))) (q (q (q (q (q (q (q (w 0x161c21e838b0e4e 0x21b4101853b1242 0x208c0908889025a 0x179c2ff8917071a) (w 0x1b6e21088a9088a 0x244c3afc0a11a8d 0xd1c069891d08ce 0x124c03382690116)) (q (w 0x6340ed89150b46 0x161c10186db02f2 0x2224096812b10da 0x128422b838d0242) (w 0x23cc21e85ff122e 0x248420e890d083e 0x22a4411826f0a76 0x34e2f384450842))) (q (q (w 0x197415984931c95 0x1f4c34a82fd09d2 0x1172090ca970f1e 0x2a7c26b87270dc6) (w 0x300c640412b84de 0x248c3758813123e 0x7a46b3812b0e52 0x307c72781210eda)) (q (w 0xc3c1a380e5123a 0x248420e890d087a 0x1114411826d0a76 0x28406984fd0bce) (w 0x1084454841f11e6 0x81c2fe89168243 0x1286210838d9152 0x247a36dc5e7088a)))) (q (q (q (w 0x276c22f86eb138e 0x326404546e39242 0x634727891509b2 0x213427e86e302f2) (w 0x1dc69a89168117 0xacc17e87910ede 0x1a7c36d808b1236 0x284090884d069a)) (q (w 0x107c479843d061e 0x9b429d841d121a 0x1084454882304de 0x34c27e85e7088a) (w 0xbfc1398d9a8117 0x1a7c48b80770f22 0x21341a686db0a3a 0x107c479843d061e))) (q (q (w 0x9bc136841d121a 0x111421088a91046 0x22c48980d309fa 0x11b437a891e80ef) (w 0x248c409891b0dd6 0x146c48e812b0e52 0x10f41878077068e 0x1074486841f11e6)) (q (w 0x179c411853b1242 0x22c48980d309fa 0x3664643862080ef 0x2d0c1a38c1f08da) (w 0x34c045891300ee 0x22a429d882304da 0x17f203bc41f0842 0x287a045c70b0ada))))) (q (q (q (q (w 0x752069c3e5042a 0x39440b8838103da 0x5244644121825a 0x105c394412b828a) (w 0x181a0a2c4df010a 0x15b46ce443d85de 0x14ee08d859a89bf 0x2b22cdc9f71b69)) (q (w 0x1b5c2e240ad8162 0x179e00a88208b8b 0x209a303c44f0fb1 0x9ac71f46db8c26) (w 0x48610f81208dc7 0x312043c0870289 0x3162061c0c30016 0xfbc35a40c58bb2))) (q (q (w 0x1ad610d8d20828b 0x21a3ecc5c9166d 0x60c07e408789ba 0x261c0fe88a081fb) (w 0x229437486c08fdb 0x208e0198c3e9043 0x6b6005800d0359 0x6ca413cdfb0bf5)) (q (w 0x28642f741b38016 0x25b4283886293d3 0x287e24c8b2293ef 0x2bea543c4cd096d) (w 0x2d0e3f88b3794a2 0x18fa5b2c20f1119 0x211a5d6c61d193a 0xb2a601c8b50482)))) (q (q (q (w 0x299463a807305ca 0x3166642862a987f 0x321642c850912c1 0x2ee05d80b70f4d) (w 0x32be32a8dab0d15 0x3c00980150f7d 0x338624c85969963 0x1c5a685c4990c95)) (q (w 0x14a690cc39146e 0x20343254d35891e 0x4c00a8258901b 0x541294d37801e) (w 0x1b9e2b486e69a8f 0x356e42f850912d1 0x358e44f85b112f1 0x380a6b3c54f1751))) (q (q (w 0x4ec39d4b439686 0x36d60cf85a29b3b 0x196271fc4b317bd 0x2f3c3854d8b9b16) (w 0x2bec5638b02979f 0x390e3128dae9c83 0x1c3a722c6dd0e15 0xbbc32a4e4b8916)) (q (w 0xc744234e4d995e 0x395608987a69c9f 0x1c5a72bc8191605 0x22e25f3c59317ce) (w 0x1c3a72cc8bd007a 0x1c2272dc3b70c6a 0xec469b4e5d876e 0x1c2a72ec7091cba)))))) (q (q (q (q (q (w 0x5446c64e5f877a 0x4c00a88689b1b 0x2d3c3934e61801e 0x4c00787c2969f) (w 0x3c12a4e63802a 0x3c46a4e65802a 0x1a8a733c0150026 0x1c3a734c7090e3a)) (q (w 0x30ec3524e6b8c76 0x39b636e845d0cf6 0x19ec737ce4508b9 0x1c3c31c8e6d0e4a) (w 0x1c9434d87089cdb 0x39ce0bf88929ce3 0x39b273ac1e513e2 0x202c4fa4e719ce2))) (q (q (w 0x18b4640480b8566 0x39e637780769cef 0x1b4436f80151b96 0x39b419e8e6b1ce2) (w 0x2f8e20f8be29cdb 0x179c53186ef1b95 0x103c6e5c0151a6e 0x103c6998e6d0816)) (q (w 0x2262738ce6d0816 0xf241e582b302fe 0x39ee73a87691466 0x1e7a73ec6d10e11) (w 0x12644b7479f8566 0x6347394e7f92c2 0xd0c31d8e689ce7 0x17f2734ce6d1ce2)))) (q (q (q (w 0x12645a44e6d947e 0x3a0637787b89ce3 0xec433e8dcb1a65 0x39da6e5ce69076e) (w 0xedc69b8e8385f2 0xec45f18e690762 0x2ea25f1ce69076e 0x30c2742c45d0ace)) (q (w 0xcf473486a30e0a 0x2f8e6e58be3081e 0x246a618c09b12d1 0x23726e5c90d0566) (w 0x39a60098015001e 0x3a1e0c1818d1105 0x2162744c1811115 0x27c2745c1ff0406))) (q (q (w 0x17b2746c2fd13da 0x288c2744e8f8b0e 0x25c7464a2385fa 0xacc748c2071d1b) (w 0x121e24389a69d27 0x269a74ac485134d 0x121c22e88850c2a 0x121e2a785a11622)) (q (w 0x3a5e70180a1139d 0x15ea74cc17f08a5 0xc6c21b4e9b9ada 0xe8410084349d3b) (w 0xa26144862a9d3f 0x4400583b302a5 0x3a8e0508a8e9d43 0x7640ea80850bb9))))) (q (q (q (q (w 0xc6404b8a889d4b 0x1c2c417870e9d4f 0x2be44d78946905f 0x2e765ce89fc935f) (w 0xd8a754c29d0695 0xa7c1a54eab8022 0x3482756c0f101da 0x1802690c3f50b62)) (q (w 0x2e5c2ca4eaf844e 0xbd417780f0972f 0x63404b81e49d63 0x2bbe1f88aee9d67) (w 0x3ad62db85b30f81 0x2e4a75bc4b30cb5 0x1e7417d4b938b06 0x1b2c3668de88f3b))) (q (q (w 0x1a4423f85f28d97 0x1c042f646cd8a1a 0x16cc282849c8e03 0x2c0c36685ad0b6e) (w 0x294454b8a1915f6 0x10dc3d587af0f62 0x414303449d8cbe 0x3ae603c81d49bd3)) (q (w 0x19b275dc19b04b1 0x16b42f8466d8996 0x1cec3e384609d7b 0x3b0614a8c809d7f) (w 0x2ac441e86ff13d1 0x1bdc64749e98e2e 0x192a4f4c9e90df2 0x274455183cd1852)))) (q (q (q (w 0x6260c4872c9853 0x1824647c27b1c5d 0x1c6456184369c5f 0x3b0e28f86009587) (w 0x18042fe85d11bf5 0x36be1948dae9d8b 0x3b1e38c86430b29 0x2f9a764cb391655)) (q (w 0x380a5f3ca5114da 0x28d40f44ecb8fde 0xec43854ecd879a 0x143c75e4ecf8daa) (w 0x3b466fd86009d7b 0xc32769c1410e59 0x27c3964ed58556 0x3b6618784369daf))) (q (q (w 0x3e400f847b0f6d 0x1c5c26480570aca 0x7940f185ef0be2 0x286441a81bd0376) (w 0x1e844e887630ede 0xfbc0bf85bb0796 0x6342d68ca6803f 0x13263f28b6680af)) (q (w 0x1c9a2b2c5af1995 0xe3c1e547638da2 0x424f47b7886a 0x3b6e27e83da8003) (w 0x274417d83950791 0xe443ce4edd9392 0x3b743d489fd071e 0x6140c4479d87ce))))))) (q (q (q (q (q (q (w 0x6261cb81e8830b 0x3b4a76ec1850e6d 0x2d345794ed3827e 0x3b7e36b872695e7) (w 0x1a54349847d0c55 0x1a92770c2db05c2 0x14bc2ff4ee38cde 0xee438545ff8456)) (q (w 0x3b9e4f682fc9dcb 0x291c2d6818d17cd 0x12645e94ee9831a 0xb9417786589dd7) (w 0x38a424e86489ddb 0x1ea455182b30cbe 0x12761f3831b086e 0x1a94353867f1991))) (q (q (w 0x33262938e208cff 0xacc1e4467f8cfe 0x9841b6866b1c43 0x1c5c26385610db6) (w 0x11ec4e88a510e32 0x33ec29f87a90f56 0x9862d683e7086e 0xdb654b85050d2d)) (q (w 0x19ae317852d0d4d 0x27c236dc22f03b5 0x2bb47154e298142 0x2bae24c8aea9ddf) (w 0x17f2778c52b147d 0x20c0ef4ef3847a 0x26942d689789deb 0x2b8e18c8ae29def)))) (q (q (q (w 0x1c6277cc45f0c41 0xe7469887b5098e 0x79c4f68300898f 0x3bee2d6871693db) (w 0x23a277ec3f51121 0x1af408e48e98d92 0xbac6fe4eff8d76 0x18b448e4f0185e6)) (q (w 0x123e24780509e07 0x376c42a850510b9 0x2d1e0c08b469bb7 0x257a782c6350c41) (w 0x17bc2f985ad0a0e 0x394e72988a89e0f 0x158e567856310d9 0xe9656783a510e1))) (q (q (w 0x79a567c2731df1 0x4c7324ef98142 0x1b7c1d9870a9ccb 0x10142008e689e13) (w 0xf0c1c882fe9e17 0x179a786c7b3149a 0x2d1a787c33f068a 0x26c4ec4b478b5e)) (q (w 0xe8c4264f118632 0xc6c5de4f1390c2 0x3c562598658977b 0x3c5e5de8b331c05) (w 0x221e28288871c05 0x215a78cc49916f1 0x230278dc8630b5a 0xfd44cf4e2d9c5a))))) (q (q (q (q (w 0x6044ba4f1d9136 0x286c4f54f1f9136 0x13246af4f219c06 0x3c963b88d5e9e47) (w 0x213449185071a71 0x3c9e3cc83ac9a73 0x3ca64af81831121 0x3cae44486ed113d)) (q (w 0x1c3a00ec7490039 0xa3c39b47498c5a 0x20c0ed428f8e5a 0x10d44f58f1c9e5b) (w 0x3cc65778eb49e5f 0x179a799c5bb1139 0xfd44d24f3586fe 0x340da4f37913e))) (q (q (w 0xf7c17b4f398016 0x3cf60c6890c9e77 0x75a79fc67714f9 0x10547964f41810a) (w 0x13840868ba29e87 0x171c09781d69747 0x3d1e096816e9e8b 0x3d26096841303b1)) (q (w 0x3a8a56acad5132d 0x1e2a7a5c3910726 0x50a3c5c7a90732 0x1ea43db41438eae) (w 0x1d5e3b489b71466 0x23723dbc12d02e5 0x3b27a6c19b032e 0x2e8c0ed4f4f80f2)))) (q (q (q (w 0x3d4673f897e9747 0x41439a875d031d 0x85410e8844820b 0x38dc06588ba831f) (w 0x1bbc71e47358c4a 0x165424d85928ebb 0xecc36a870a8937 0x100c1ff8dd09ea7)) (q (w 0x259432f89669eab 0x286e50d8e029eaf 0x3d6648983a312d5 0x3d6e69983a31961) (w 0x1ef27aec12f02ed 0x3d7e009800f002a 0x3d861dd86350e11 0x4c00780150f75))) (q (q (w 0x3d9610a88909ec7 0x25c446b895113ad 0x26642d6897293af 0x106417881d69ecf) (w 0x3dae6d5845c9ed3 0xf6a7b6c83f0e2d 0x1b543844f6f9ad6 0x3dce0fe888c9ee3)) (q (w 0x22325d8c2b31761 0x19ec1ed4f758b5e 0x3de62d78b669eef 0x2036159880d17a5) (w 0x23427bdca370e25 0xb947324f7d8336 0x3a027c0c2a11eff 0x34cc0078013002a)))))) (q (q (q (q (q (w 0x3e0e0fe888a9d03 0x7f4792cf250fd5 0x3e1e0508f859ef2 0x3e2624c818117e5) (w 0x3ace4588eb310a9 0x34da7c5c33d1a6d 0x32c27c6c40f0816 0xed46ae8f8f8dda)) (q (w 0x289c6af4f91875e 0x1bb448a4f938b5e 0x18d47c64f9592f2 0x7f410388449f2f) (w 0x103c2058cb09f33 0x3e761408bac9f37 0x25e2727ce4f1175 0x265c4d2889f1ab2))) (q (q (w 0x5fc5534f9f926e 0x24dc4d2889f117e 0x1fb63f688c09f43 0x3e8e49982b31325) (w 0x3e9649186ed1349 0x3e9e45c87351181 0x211a792cf2516d9 0x22aa6b0cf991ac2)) (q (w 0x22ea7ccc9290142 0x3ea645588c11026 0x2dba6cbcd971265 0x1e8c3524fab83fa) (w 0x3eb63ae88a88f47 0x24da7d7c6ed10c1 0x3ece4868fb18dda 0x9927dac1f91129)))) (q (q (q (w 0x86c4a34fb78966 0x80c4384fb990f6 0x86c4334fbb8412 0x1bb44ce4fbd8412) (w 0x3c46c4fbf923a 0x21927e0c0150026 0x220a7e1c20303fa 0x3f0e7e18867041e)) (q (w 0x3f16439858712d5 0x3f1e4bc818d126d 0x210a7e4c587126d 0x3f1428388610b0e) (w 0x26927e2c5ef0be2 0x21ba7e5c8810b0e 0x16ec44f4fc99f92 0x22442dd896c9f9b))) (q (q (w 0x17bc2d689f69f9f 0x16b47e54fd18be6 0xd1c7b14fcb9f8a 0x3f344d24fd38676) (w 0x3f2e7e58fd09f9b 0x22844b680a11abd 0x81c10c88669fa3 0x211c10188429fab)) (q (w 0x3d5c4b64fd59faa 0x25b47ab87189faf 0x76c2b781329fb3 0xcec2244fdb83aa) (w 0x10247e04fdd846a 0x179c5314fdf881a 0x143c18e88129fc3 0x377c7834fe3812e))))) (q (q (q (q (w 0x3f147e58f1b12f6 0x3c1e26780749bbf 0x181a7e2c40d1fb9 0x17bc08385810b0a) (w 0x29b43f78bb10b26 0x1da44db84c11466 0x80c4e08b4900ae 0x25ea7e5c18d0b5a)) (q (w 0x1a927eec939031a 0xd1c4828a3d09a2 0x13542ee4fe58a42 0x215c0c6884e9fcf) (w 0x3fa60f381e3012e 0x31fa7f5cad91121 0x3e844cb4c7f881a 0x25a4283885e9f43))) (q (q (w 0x24a4759895e9fdb 0x24e415989989d67 0x32a62588ca89fdf 0x3fc61fd82350891) (w 0x37963f785071bc9 0x11b43f4856918bd 0x3fd6164865a9fe7 0x351e009800f1a8d)) (q (w 0x2847cc818d12bd 0x30527fbc1e703c6 0x378c4954ff988d2 0x3fee11a81d89bc7) (w 0xd0c7fec6311bad 0x14144394fff84d6 0x8c463f8448a003 0x222c0c0892aa007)))) (q (q (q (w 0x401e1878448a00b 0x224a64bc4b3192d 0x1122804cb6f1382 0x25d2805c3fb0462) (w 0x135c758500d95f6 0x14a341c6850d06 0x403e07580f1091a 0x4046430809b12d5)) (q (w 0x34d2618cc3110bd 0x2f405d4d35854e 0x2f617c89ae8177 0x3e424d7c14b1b19) (w 0xd047e94d8d8772 0x2a662e78a989f23 0x1b2a307c60f18b1 0x184433646cb84a2))) (q (q (w 0x31661178ec48cdb 0x3e227e9c2051d4d 0x7f400f4f8983f2 0x3b8612f8ee0803f) (w 0x2a62524c24f1491 0x184c3654a998dae 0x2e761f38b9c8d97 0x2d1a33fc33f0cfd)) (q (w 0x7f47c94b4783fa 0x404e28384e89f27 0x399229cc4590a71 0x60c5bd42e985d2) (w 0x399632f897e96f7 0xacc7d1831d10b5 0x405e0c188a0a02b 0x406649585b11115)))))))))) (q (q (q (q (q (q (w 0x357a80dc1ff1089 0x25ec450809703f2 0x219a80ec8c110c6 0x7dc4504b7396e6) (w 0x7dc44d501f9182 0x102473450219176 0x2dcc0fb901aa047 0x40962848812a037)) (q (w 0x39d2813c18315b1 0x3ed445a50298ee2 0x5da6b0cd6110b2 0x21ea395c6010e56) (w 0x7dc44a4fb5a042 0x305622f8c14a043 0x28b41e58beb1995 0xc748124beb93a2))) (q (q (w 0x22c42848fa8a04b 0x36b445c8e4f108e 0x40b60bf83caa057 0x16c4813502f87de) (w 0x22ac45c88831166 0x21f40fb889ca04f 0x2ca65948dfaa063 0x22ea813d0271175)) (q (w 0x322422e502ba056 0x15f45968d909913 0x40d671c8600a067 0x9e281bc88517a9) (w 0x1d1c4fd87810006 0x18447154003849e 0xda414280030c1a 0x2ec41e6830105b6)))) (q (q (q (w 0x1e3c127c2b313ea 0x1da43b68a3315da 0xd3c5d842db831a 0x220c105884686d3) (w 0x25e2308d01b16e6 0x28bc70f47818b5e 0x2dce0c185af1c06 0x406e7438e731165)) (q (w 0x38a281cc1831c3d 0x288a16dc0a105b6 0x954657503b8932 0x3eec7de88ac995f) (w 0x40fe10c8850a07b 0x4106492821b10dd 0x1b6a821c56d0d85 0x16b457d46db80f2))) (q (q (w 0x411e2828deaa08b 0x3df2824c22f1d71 0x22b40fe888d032e 0x1ecc4f541a18342) (w 0x2e7e5cf86969efb 0x3df2425c0a71095 0x17cc5cf87f90dfa 0x1cfc4f54b9f8636)) (q (w 0x1bec37f86971efb 0x40fc438504b8636 0x49c117816ea07f 0x3dce7b988aca09b) (w 0x1b0a75bc2c71d6d 0x8bc0ea504f8a8e 0x3dd67ba893ea0a3 0x3dcc10a82091105))))) (q (q (q (q (w 0x24f410488b09ee7 0x41562e685a0a0a7 0x65c82bc2090f4d 0x23420d0cf730342) (w 0x12c0765057a0ae 0x156c0818606a0b3 0x1fde3fb8dea8207 0x27a268ac0731a29)) (q (w 0x208282dc5ad07ce 0x954134825715ca 0x124c5d5505d84b2 0x34f61bf8d3c9757) (w 0x105a82fc30f19c9 0x86c42150618702 0x387c4585063843a 0x66c0d050659172))) (q (q (w 0x148442541a19ee6 0x41a610a87bca0cf 0x2142835c8850bb9 0x63e0c7888d0426) (w 0x41b651983e71dd1 0x2d3e5a784170e4d 0x41be2568d6f1679 0x13e2827c6d7209d)) (q (w 0x151c2bd507180da 0x169283ac1b120e7 0x12a42ce50778aea 0x41ee2b58170a0f3) (w 0x168a83ecc9f0a69 0x363a83fc4a90356 0x11b460b8d6904b2 0x41e683c8b50a103)))) (q (q (q (w 0x22c4448902f1251 0x2d44259859ca107 0x421e2a281b0a10b 0x35fe00881131afd) (w 0x329423980390c45 0x422e159864aa113 0x2a54182802f0501 0x18bc35386210922)) (q (w 0x2f545cc8c10805f 0x26c812508d910a 0x423e1088842a04b 0x2112848c1f50c01) (w 0x7ca849c20d042e 0x53c33c5095816a 0x423e84788648cf3 0x2eb2657c267195d))) (q (q (w 0x39025d6c25304ca 0x11ac2bc50978652 0x32be12c8caea133 0x23264cc1a71931) (w 0x23607680f305da 0x269a84dc3f515f5 0x1b24558509d9b22 0x427e38787070736)) (q (w 0x244c4268daf1239 0x24cc84d8938a143 0x1b8a851c88b1262 0x39dc316861d052a) (w 0x429e58e857aa14b 0x1c3a854c2270bf9 0x2f2c31686e1077a 0x111c3b150ab8fea)))))) (q (q (q (q (w 0x34b42fe50ad8da2 0x42c62b387e8a15f 0x1ee2859c4271b25 0xfd484b50b5834e) (w 0x42de39f8432a12f 0xf2a85cce951615 0x18246b950bb82f2 0x247459d890ca17b)) (q (w 0x159c62750bf9246 0x5d41c18134a183 0x19bc5f050c382e2 0x423e849908ea18b) (w 0x40ea863c6ed1235 0x25b44bd8fef0136 0x387a81dc99910c6 0x24a449887f78fee))) (q (q (w 0xe9448750c99256 0x25b470f897a874b 0x405c4bd50cb9332 0x433626784b4a02f) (w 0x27444fa90c71f3d 0x2a0c21887a91392 0x2b441e644319f66 0x3e7e806897295a3)) (q (w 0x10c4849821110c9 0x3e7a218c5630632 0x294453690cb0b26 0x1f6c1458772a01b) (w 0x33941b982d30c26 0x10d438b855d0a86 0x25cc714896485a7 0x34a43d482b3136e)))) (w 0x773886e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,817138957293764683090524438599),(1,282280554095039643588122443815),(3,36271648783038509220282407),(4,1425454),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(14,4371425231985412696714233838344356115507191822),(15,2535548817783202240660741470543901),(16,720663361889706126),(20,127242025229758921382625287),(23,132505111437510),(30,133606434652190),(32,1139543212648267957),(43,309514329630138465305336471574),(59,12953460790),(67,76472122120488911333630093),(69,1121520016569073824),(70,515044717463179285298995609736),(86,932325396946477086),(92,139104932528309),(93,932341339932188702),(94,1080969473349263407),(97,927837191354318991),(98,1139544310682984601),(101,111225787599529900205940815),(105,29319845686888028321480733),(126,58654213782778251633642296189116481565),(129,34458075608697675058839575),(130,1683603422718953213516427619811334),(132,127242468005662085500534803),(134,8117414157133615882380),(135,139104933011691),(140,1085497818096672980),(142,1121530463943221474),(144,6678437513345541177480),(146,212523165492200682788326650029407069528578917757329434),(149,716156463526002742),(161,14462490561363849658374),(162,4612203982417885093917),(172,716158662817660982),(194,117570471193471488694116358),(196,10551785336180995997710),(199,864776900026572833),(208,58035339135439730027274273),(210,1116998273120755879),(214,837756402579759239),(215,981886983952629915),(216,123709286916303),(217,981886983818403975),(238,1058470171474714794),(295,4036862325767564787850139144829966806031745038),(297,91819019944070),(298,94018043199622),(299,98416089710726),(300,124804368777350),(304,11419319741546961422224856298497859665496098856992),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,99515601338502),(312,23757471843),(316,1324087979945549830),(320,95668787273862),(324,1621361843598065703),(327,16616688727486171559200521059907477510),(338,16712106153),(348,10994520702001000833034),(349,2150183021712667094620374800023562),(352,136904835760332),(353,139104060145757),(357,837765199746654346),(358,1053944579064430763),(359,1053937981860438154),(361,34714232176000836032636528504545024312531860324370),(365,2312459641490674747247342876098591),(366,1062960574143217718),(369,18112759891526742782501742838389424141),(372,130304208887976),(387,11879637135),(427,11585073225236054728730),(429,11289920813158069854226),(433,102266662445202),(436,94907281256061970101428255),(438,15680241426592126591024),(440,1053911039865626678),(441,114859759342597481028821024),(443,517249969341432039186687935647780430217282),(444,128150416794022560659816468),(445,133606434980006),(454,8117288055237624733713),(466,1116998270905221177),(479,133606435258534),(480,136352328261784),(481,11806208971939372072977),(483,109411771653769707727052827),(490,132505379938511),(493,136905372827856),(536,2810231494007184989352489846138228169414680590),(542,130307833077937),(547,1121530460318736536),(553,10551785325185745502233),(554,1950162546862784544),(560,179225227747334),(563,936862535436583047),(567,114363102011527),(568,1094498417932353582),(579,133606300934298),(583,1049431081818857606),(589,57491443542417847953778846112267059206),(590,20771479611373918284407259527203119136),(591,12175328519691929477130),(592,8117436675124839587857),(605,70730204160228680669446282),(611,2329486767356351424437063343924869841002446768916767563810),(612,86744375574962615928217629),(623,134706416558269),(648,711652314142883979),(649,1085484072322023622),(667,1080987069898670224),(668,1008923428546789520),(669,133055739748507),(671,309514329630174497402702397472),(673,1522279351851835410),(678,950357939344203914),(689,136349642924089),(690,12765583798204147130397),(708,297135835857880420980431011864),(716,121510733373638),(717,1008911880251637793),(738,1139544312226996437),(752,1135030266232520860),(753,12987016787981636993041),(755,98968060395688),(757,1253511),(762,2535581007247682056356713288040480),(767,1085491220019667089),(769,13356465095208189386826),(771,34458075586179676921987090),(773,16242262243),(775,36271648728982117673140258),(776,711654513233231905),(787,12987016787981637378080),(788,309519165923712737481087778833),(789,1621361843598065704),(821,132504641470609),(822,307042076882487431396084695084),(828,16308756627),(831,1121528812594897041),(833,76171182140358783877128334),(835,626471413208890032881357258924),(846,60755311652693745165607057),(856,940939013525403965817992208413),(858,4464548965583463874585),(869,4612231018310374096936),(870,111234162421339913628229664),(871,2434178864865468816020628893401122),(877,66497856761726133561598091),(881,9298280541963685331113),(883,1135041812513841332),(888,215512333041718),(890,9150679567226556186822),(896,7708187196958688130282974519984208),(897,1020099166546597742856454406176),(917,557128634464950065476003823750),(918,14351864145614343323654),(919,909820591338242102),(920,14499438098204019736582),(921,12952387614),(922,911194294672766570551203979294),(923,14315123789751604543522),(924,14942159955973048975366),(925,15089733908562725388294),(926,15089887040847405711394),(927,3023169),(928,15828423431101860151328),(929,3547451),(930,37782916774058281973399612),(931,14499591230488700059682),(932,16712081592),(933,3350793),(934,3481873),(935,3514641),(936,3547409),(937,1302663),(938,1013431426891784399),(939,86742825904327642453377050),(940,3449113),(941,3547417),(942,129203219914782),(943,279803768576604378913216659487),(944,3416349),(945,1139547611231649980),(946,3547421),(947,3023135),(951,3514655),(952,3547423),(953,2609483948682194319512200457959218501728329754),(954,14499591248083033849922),(955,3187015),(956,3186983),(957,3219811),(958,9150301215920327696438),(959,14647165200672710262850),(960,9150566911255912357917),(962,3350823),(963,616566981956874076480680198176),(964,3350827),(965,11843057419692470886414),(967,3481903),(969,34155991687194967395319822),(970,3186995),(971,130306826453197),(973,227808473021290068920909422617),(974,37781330205429361757511722),(975,32644945066126123295170586),(977,126039408962314107372666940),(978,3350845),(979,711649014735487006),(985,3547457),(986,14942313105852063088706),(987,6789217058629136621718),(988,1089951383434608754),(989,1080944184179867760),(990,702641815480746012),(991,1116972981198831736),(992,15052993570294320398402),(993,1053922586415644778),(996,454634856505781752285016908601761049657410),(999,3023183),(1001,3481935),(1002,3514703),(1004,1139539913039519931),(1006,1090000867430719627),(1008,16712106185),(1009,12802603372845937917984),(1010,2842911),(1012,1720527),(1014,9298167906338033598497),(1018,16712106225),(1019,32342160285472444838887450),(1021,11585118278274758623261),(1024,896308694488260742),(1028,3023211),(1029,32644945066125572801159182),(1030,264948790484262715057731133471),(1033,309519165923712734181814820878),(1035,14094327955),(1039,1139544862318485724),(1040,9298276039463032750258),(1041,14094033031),(1043,1013430876665806993),(1044,1121529914053189806),(1045,995409880751382670),(1046,11806208973589243494429),(1047,136904298660000),(1048,1085489020191482032),(1049,66499000473371151367766155),(1051,37783212016548400826384464),(1052,34156139261156903793066016),(1056,10551893412126692425745),(1060,1562766664964194318),(1061,1058460275534078091),(1076,684627416971264024),(1090,133605831188693),(1091,34155991763780352463994912),(1106,133605831123122),(1107,1139544311153000629),(1121,1121529913046376658),(1122,1589853137203224590),(1124,80273610948662),(1126,837749804301860922),(1128,864771402066083904),(1130,927821796849270862),(1132,981864992377716826),(1134,1008886590141939808),(1136,24181431311140196295327758),(1138,8634058125577939419334),(1140,1878135743177261116),(1142,9298244509318241714380),(1144,1135006073687965820),(1146,1418702609883824188),(1147,139104933011657),(1151,5903674262249538740366),(1152,136905506963669),(1153,1085495067505270953),(1154,1053962173532463308),(1157,1094495670428213395),(1235,16309248198),(1236,8264925050529462878257),(1237,13429788191944845393964),(1238,2535566147130843000300927109513230),(1239,87421308977176),(1240,12322934001327489499206),(1241,1720391),(1242,11142049619144025038865),(1243,3383583),(1244,2629919),(1245,1445673074652561430),(1246,96718234826095207838384153),(1247,1292568831210160160),(1248,10551947470165694996502),(1249,1292568830941724704),(1250,8264979067335235330075),(1251,133606435258566),(1252,3383599),(1253,12986944725439260139551),(1254,1292586425275514912),(1255,1589788262728384526),(1256,3383611),(1257,8855148803293056737310),(1258,990912324880752787),(1259,539769061058762446553242501160),(1260,19647258394225192691040270),(1261,24181431293125797785845777),(1262,133605428519114),(1263,13960339591),(1264,139103053766856),(1265,116562259992721),(1266,71334740879533037279838348),(1267,133605830647955),(1268,37783396411922745173442592),(1269,11806425149669892284448),(1270,14206428078128464511811598),(1271,13288808583),(1272,10551947470165694996494),(1273,86441775180659589822799886),(1274,11142315338119512449038),(1275,9298086833846011830353),(1276,1094477525801844870),(1277,282280554095039643588122443794),(1278,11806479192865622130736),(1279,9298276039463032791218),(1280,14027399318),(1281,1135037413930401963),(1282,10551974489564368805902),(1283,102266997989522),(1284,2629947),(1285,309514328670813196232205615135),(1286,1139543212648366288),(1287,1139547611231568050),(1288,19647258394216945615552526),(1289,3121505),(1290,720663361822556296),(1291,6973580914923319853086),(1292,3514721),(1293,11843318655411913613344),(1294,1445708812874547232),(1295,37782916841612276182507549),(1296,132506252288160),(1297,24181431311148993462222862),(1298,1292601819780579388),(1299,1292586425543950368),(1300,3121473),(1301,707150362641645626),(1302,3383643),(1303,2892123),(1304,2842939),(1305,3416379),(1306,2580767),(1307,3121499),(1308,1134987379708313724),(1309,139103322103968),(1310,13960339658),(1311,139103322218696),(1312,123709286899872),(1313,19647110820272602746191886),(1314,8301989711202151415872),(1315,1414228693312036890),(1316,2028404386284037923462673126735878),(1317,16644685902),(1318,3547439),(1319,115462009725075),(1320,3416445),(1321,1117015865775882297),(1322,14315123807345938333762),(1323,16644292638),(1324,139104933011640),(1325,10670784566),(1326,16644571200),(1327,136354475016247),(1328,16644833376),(1329,1139547611231699122),(1330,133606502391978),(1331,19647258394225192422604814),(1332,3383631),(1333,2892111),(1334,3416411),(1335,114363102470286),(1336,139104933011688),(1337,2744607),(1338,1080959577744744497),(1339,1139543210634641553),(1340,132504440135849),(1341,16712106041),(1342,76473745650166570851860680),(1343,62871780463815627174445190),(1344,990912328639307915),(1345,1134992872366907451),(1346,8929061886975671803965),(1347,981899631557959818),(1348,19647110820264355939139598),(1349,8966171576498749276361),(1350,66196252509633430609363084),(1351,14508844000472858901004302),(1352,9334975834338937225364),(1353,14295441555),(1354,132505111175335),(1355,3481969),(1356,76473524289237686672859340),(1357,1135030266030686301),(1358,129206173802669),(1359,1135039063399211180),(1360,1080987070167130256),(1361,3383659),(1362,114363101986951),(1363,94905289007684416478355482),(1364,6494024117452704669832),(1365,2974049),(1366,120410819051670),(1367,7084382987553988771984),(1368,37783211921949166198521888),(1369,3121515),(1370,7674750867052342616200),(1371,1121529911972421813),(1372,1855518784631537696),(1373,19647258443769736931311642),(1374,1135043461982617789),(1375,2028404384168011861222355525255174),(1376,2170465435547780508135207559380998),(1377,7708108003858232444792497196466208),(1378,11142315338119445266446),(1379,3121521),(1380,936862532081139847),(1381,8265127720761850642528),(1382,132506252443855),(1383,15569838119),(1384,19647258443769736394440730),(1385,19647258443765338347929626),(1386,9150639005139001606187),(1387,103916332540050),(1388,309519165923766777377276010522),(1389,129207784136843),(1390,1058466322848465038),(1391,8264857500385557954656),(1392,129207784038539),(1393,96718529974000387191210001),(1394,1139543212648317098),(1395,3481963),(1396,139104060407989),(1397,109411771653779054783848495),(1398,3416427),(1399,123617277192009961460531234),(1400,139102985756733),(1401,132506990485670),(1402,1139547609218121885),(1403,136355885326525),(1404,1080943079768596527),(1405,14020088508102268911676),(1406,1634875391460737084),(1407,13893181590),(1408,133605361270938),(1409,13577366650333239574576),(1410,13893189774),(1411,114363102093451),(1412,116562125750471),(1413,123709890977992),(1414,7084252354570109820987),(1415,132506990420137),(1416,120410617782426),(1417,128108205932745),(1418,1013430876666159254),(1419,121510196510920),(1420,1135044011537268948),(1421,123709018071191),(1422,123709823377559),(1423,106696890622551815101317200),(1424,16710967353),(1425,4612172457219889520669),(1426,1080987619922919581),(1427,58337054090517623562469515),(1428,1013424825862111377),(1429,132506252378321),(1430,15101173920),(1431,139104060407869),(1432,932353984919879819),(1433,3023201),(1434,16309248150),(1435,15385147569556775731260),(1436,136905507086549),(1437,309519165813032273038830600224),(1438,1058466322915647686),(1439,1013430326775750810),(1440,648548036309671951),(1441,309519165923789313519502458912),(1442,8154384215269987958920),(1443,3579078226246335963158),(1444,27808651491856696322809878),(1445,309504657042854804172140847118),(1446,14027399334),(1447,76473561092630749182853276),(1448,8634067138824709456076),(1449,11806479192865420607517),(1450,16309199055),(1451,9298244509318241820880),(1452,9003002016999626956948),(1453,27808651491856696255627278),(1454,13356005721448725102666),(1455,109412682498185),(1456,136902553567369),(1457,136905372598448),(1458,7084252339176946802713),(1459,104576031414278396255133725),(1460,32342381650910976496230442),(1461,29319698112917294823981070),(1462,104576695564619044209549341),(1463,10551803340134145040406),(1464,7785453852792479875210),(1465,279806791223248854758038175773),(1466,515043509127709532471063355532),(1467,37782916796570231252451357),(1468,12765709902292852490266),(1469,29319808829438023770046493),(1470,900821639964467334),(1471,15571108047),(1472,1139539913509396685),(1473,936862535235395729),(1474,13577348635934797078569),(1475,1139543212648112304),(1476,134156727762995),(1477,29319698112943136233275424),(1478,29319698112917294823981078),(1479,13577312604388730871887),(1480,61057026490673648194666635),(1481,12987052816778052313120),(1482,1914091971287842864),(1483,27808651491857247890653210),(1484,121510196502728),(1485,55616491349509745386070151),(1486,37782916774043986778587184),(1487,299615645240530850851462701088),(1488,133597307232307),(1489,321263112565330333312722423503567937839244),(1490,133605361311945),(1491,1139547611231781084),(1492,1720455),(1493,113812741693515),(1494,9150666048725119484038),(1495,75262421235841874316984368),(1496,94904624852840169098043423),(1497,1508768004824694864),(1498,34156139369260888915304480),(1499,136904768495785),(1500,1171591),(1501,76171477315286114105671726),(1502,111225344855148633803726895),(1503,1562802403186180128),(1504,9003002017000365203609),(1505,1715904447336759322),(1506,15906644173),(1507,130307229122760),(1508,62870046267194771252543623),(1509,16711958697),(1510,12507189738243388162054),(1511,14020646993489933598780),(1512,1058466873409683661),(1513,12765561280205473407007),(1514,9298276039463033012434),(1515,123708817023135),(1516,29319845686895725909377038),(1517,240188175867049786649616834577),(1518,3514715),(1519,986403780672577675),(1520,8707921672962785788108),(1521,139104932995265),(1522,129758144512075),(1523,1032515441575152628765896966170),(1524,123709286867144),(1525,8377239354492949303023205873852442),(1526,13288415271),(1527,7047012391),(1528,24181431311140196295327761),(1529,34155069322960886986653713),(1530,9298280541963685699792),(1531,133605764063437),(1532,121510263660744),(1533,53199119357155448965939336),(1534,4612208486017445355549),(1535,309519165923766794971811274812),(1536,133604555956371),(1537,7121168378859754864656),(1538,27808651527870649867649046),(1539,132505111232621),(1540,114856845130850747745271857),(1541,60147454136610015368790030),(1542,1292568831210225696),(1543,1139544860908806301),(1544,9298240006267967611082),(1545,9298253519816232632522),(1546,581655),(1547,1695891),(1548,8892199941622528737425),(1549,136904768299161),(1550,981843547941068854),(1551,1117024664621293736),(1552,1878069771875745852),(1553,13577366650333239771216),(1554,1080981022584717456),(1555,120960977551387),(1556,1022604971449958754996294475818),(1557,9335174027361318961352),(1558,1228883),(1559,16711065657),(1560,8929151952371149299727),(1561,1445717609772875824),(1562,34155991687204313848217632),(1563,13577925098886459424816),(1564,12765709898993713274909),(1565,1139540462124204220),(1566,544757697290793403921059741836),(1567,8966180598540001484974),(1568,680007),(1569,124825760276270868144447562),(1570,106691872982051430523854922),(1571,1062978719844114637),(1572,12765628834750780817487),(1573,12323893258702270578760),(1574,1932097572630626384),(1575,14094164121),(1576,139103053611165),(1577,1558361475721683018),(1578,16711491737),(1579,2744641),(1580,123705595469969),(1581,8597011493599558443158),(1582,11806353092076122865689),(1583,133055538430150),(1584,16242131145),(1585,16175087817),(1586,1558361475721682970),(1587,16711958729),(1588,1646742),(1589,133606837936329),(1590,1085495067505336465),(1591,136904365957321),(1592,13288857753),(1593,9298276039463636992210),(1594,133606502392010),(1595,139104530219221),(1596,15570903206),(1597,1085496717980950733),(1598,97318457368710),(1599,869298643206905995),(1600,127558516850856),(1601,62871706699349633019265160),(1602,8265069165717538734161),(1603,95668787273879),(1604,14228799692),(1605,37783211944482009621430304),(1606,1445708812874612768),(1607,136904365695145),(1608,720660062952120456),(1609,851282595832750218),(1610,139103053766855),(1611,1094503916765421707),(1612,1058466873409265803),(1613,136903493353653),(1614,15168250022),(1615,1135044011537080521),(1616,8966180598542350631118),(1617,14093443095),(1618,1228935),(1619,29319845686869884500394006),(1620,1058459725174284427),(1621,1089990970819879113),(1622,133055538405577),(1623,9298240006262598221958),(1624,1116991675178483832),(1625,120960977158219),(1626,64079857652130375701569672),(1627,123709823811791),(1628,1135044011537268937),(1629,995415927863967901),(1630,121510733349021),(1631,1139544862318362829),(1632,136905507037385),(1633,134704336044232),(1634,136904768766126),(1635,1085496717980852429),(1636,132505379938449),(1637,12765561280206010277917),(1638,1135044011537268957),(1639,1135044011537342685),(1640,1135044011537342665),(1641,940931153109499728499986358304),(1642,116009685147786),(1643,1139539913106604205),(1644,136904768495769),(1645,136905372745902),(1646,11806479192865622130720),(1647,1819520227202367528),(1648,12765628834200420999194),(1649,11806208973588706623517),(1650,11806479192865622065184),(1651,101716503879814),(1652,1044959371652964526),(1653,1121523865732300974),(1654,1121523865732325550),(1655,195614173317910347790000766993),(1656,1135041812513849533),(1657,1139540462862180509),(1658,1139539913106366621),(1659,1139547611097555113),(1660,7084346957107501006992),(1661,309514329630138468605683433504),(1662,616531922665428433212449357856),(1663,133606435012778),(1664,1139531665762648237),(1665,1121529913650512046),(1666,616566981956874076480680189984),(1667,73450582456301171074187318),(1668,111527576260509947222679626),(1669,13355924648408021327914),(1670,986399382491603098),(1671,869293696008462390),(1672,12765561280206480253002),(1673,133055538389193),(1674,114363102224523),(1675,129206643695786),(1676,8265136760399987286172),(1677,123616834470152191827386402),(1678,8302030241391251529782),(1679,13892763783),(1680,37783211917454912755327005),(1681,123615100291544634567647238),(1682,11806479192865420779552),(1683,117269494144196338226946082),(1684,37781330205425513064038426),(1685,122407096840658888262115334),(1686,123709890822301),(1687,123709018407069),(1688,122105197422654854925770786),(1689,98967590600758),(1690,128103306305670),(1691,124806650757288),(1692,5111523776171343925250159546908719),(1693,932356186829086859),(1694,139102986346675),(1695,120960977551507),(1696,127558516859049),(1697,1589821252104241226),(1698,29319845736440270149992480),(1699,98967590600871),(1700,62871485144761566481203340),(1701,869298643206905910),(1702,70427603630808318149271692),(1703,139102986313901),(1704,932325396946477110),(1705,1121529913046163637),(1706,5866708692315268587574),(1707,544755278406032920444406988938),(1708,94905289007702009469853725),(1709,8929151952371149840465),(1710,869296444452053046),(1711,10551947455322220896270),(1712,1008893188419747873),(1713,9150566931049000927325),(1714,1139531116342476954),(1715,16309248135),(1716,13288923274),(1717,8265082710607321956496),(1718,98416425255046),(1719,986403230916870298),(1720,133605831123130),(1721,1094498968359354514),(1722,14020088509751536091181),(1723,133605831172274),(1724,133605831172277),(1725,16616688737389691836617105506075492358),(1726,1094498968963334290),(1727,579422437386256546727319494803),(1728,981872140075745370),(1729,124258102919302),(1730,8043465016613079097377),(1731,11806208973588706598929),(1732,124258304245894),(1733,76171182131344440615600298),(1734,106115288629401),(1735,15168299174),(1736,14228750535),(1737,124258706899078),(1738,76473561110659443088392348),(1739,8855274904080005603375),(1740,1695894),(1741,15570952358),(1742,1012654900665982928595003260938),(1743,15167774855),(1744,136905372745894),(1745,11585118260682304167978),(1746,1013431426220679325),(1747,1013431426086076573),(1748,9298212923638247186507),(1749,129207784546474),(1750,927828394320977935),(1751,13577312602188029632529),(1752,279794095989311702883513843726),(1753,8264843975289668640829),(1754,990912328102273181),(1755,134156727894235),(1756,12987070831177165439005),(1757,160949132097932079029763121166),(1758,1085496717980573866),(1759,10403102867),(1760,12322934001327489499150),(1761,7600923311624432263215),(1762,911186135677808726171221499951),(1763,1121530461661241528),(1764,7600923336362504347663),(1765,1053944571010342955),(1766,837768498281513018),(1767,1562793056464879630),(1768,810742502202261534),(1769,1661872248267030542),(1770,864790096045736000),(1771,9298244509318241452204),(1772,7416311777694326096007),(1773,1080977169931051089),(1774,8633787863964255625246),(1775,7140032177226632345236223594078240),(1776,1085495068646342832),(1777,8265123232005697019962),(1778,13023838208638473871374),(1779,1139543212648366256),(1780,34458075586179676921987099),(1781,12322906976431257542726),(1782,12322906976431257542670),(1783,8634062630277010899082),(1784,9298172442926768193692),(1785,1139547611231781052),(1786,9335151511563211866284),(1787,1135028616763613340),(1788,115459325362322),(1789,123709286916241),(1790,136905372827824),(1791,990912328102027403),(1792,1058466873409249419),(1793,12987016787981905813536),(1794,1094498969366208720),(1795,7416311777694326096017),(1796,7416460396482029322385),(1797,123709018349713),(1798,1135039612953829577),(1799,15638225106),(1800,7490215850328657715346),(1801,1139547610761617589),(1802,132506252443860),(1803,10604142622),(1804,16241639454),(1805,1139547610761887925),(1806,8043492043707663343646),(1807,12765628834750780792858),(1808,11585037196439035723823),(1809,990912328639144093),(1810,1139544860908757149),(1811,136905574211819),(1812,86441553765684210439553055),(1813,13355929156955920621615),(1814,9298140884736309698590),(1815,1121529913650045097),(1816,7121294485151041167390),(1817,127558516957352),(1818,8892199937224012447774),(1819,132506788806686),(1820,8892344068353730928655),(1821,9187347845151808798750),(1822,129203220398110),(1823,1058466323049701515),(1824,37783101309053563100954672),(1825,13577853039091116277777),(1826,139104932765880),(1827,1080977166776803382),(1828,129758144315435),(1829,136903225057464),(1830,9298240006267967250602),(1831,8855148803289835233310),(1832,6789217058629136621704),(1833,927828388281180175),(1834,5829869268256850755614),(1835,15200680128819680116784),(1836,86869069873182),(1837,16711688361),(1838,9187577554575019221164),(1839,9187577532581632344216),(1840,810742502202212376),(1841,1053941280395296874),(1842,8634085101539662078048),(1843,927840490828922958),(1844,1008905284121591904),(1845,136905372401833),(1846,139103322046624),(1847,1139547608614240440),(1848,264946977058585753522872246294),(1849,981870484633411611),(1850,86446239585456102966550542),(1851,1121528813534429352),(1852,12953460851),(1853,38884340828257813667862648739894386702),(1854,1139547611231748280),(1855,8265123242997524987979),(1856,133052987965608),(1857,1121528813534380079),(1858,121509726716039),(1859,711654509138894875),(1860,6862891406993494630427),(1861,1008885483583037465),(1862,225322920576877649162462814225),(1863,12987052816778924785689),(1864,240187872860692005465337618449),(1865,264948488215770193770485899281),(1866,133605361328329),(1867,279803768724178316658479456278),(1868,10551803352778528759833),(1869,115460734533766),(1870,11806425149670160719904),(1871,11806208974138932191257),(1872,9187311814154826997899),(1873,23878056036510077672480790),(1874,41875225666782005104206695762565955729),(1875,19647110815760756311769105),(1876,8855301948225745174700),(1877,102266662445195),(1878,4868293345967603203088656224075916),(1879,123709018071193),(1880,8744693534779314937998),(1881,5801308950768048777645503533146144),(1882,123315045737123898500644930),(1883,1058470171944280203),(1884,56825417187140972093513867),(1885,8375664068916520566918),(1886,106390084321065885076029457),(1887,21763284487978060213207046),(1888,1044959370243588263),(1889,123708950970513),(1890,123705796829329),(1891,7708172341677700124820318760296474),(1892,1121529914053107921),(1893,15200626076827052007456),(1894,18136064199188363872485390),(1895,136905506693301),(1896,123709286514833),(1897,117570471175457090184601610),(1898,792729752825872427),(1899,963141229284086599958348816394),(1900,1441249191900184608),(1901,136905372827729),(1902,16616688732437931716369072554770653190),(1903,1139544311153205436),(1904,13578425000094364835885),(1905,1139543212648169648),(1906,136905573802137),(1907,1292559484488859662),(1908,8458542304514273450104985848602655),(1909,104576031414278396255363103),(1910,129206173704365),(1911,15385071005063971299375),(1912,1139534415615631505),(1913,123709823328401),(1914,66497856833787026402869393),(1915,9298276025712023183453),(1916,10551893420373096783894),(1917,14020088509750865256508),(1918,7600761188634916823101),(1919,1121529913650340019),(1920,136905372442797),(1921,136904834940982),(1922,136902486597798),(1923,66800715464475091397607563),(1924,139104932503705),(1925,9335061411529963667552),(1926,1072075721095066102517565890574),(1927,1085466478256726161),(1928,23878683284360327426474001),(1929,1116971876787626000),(1930,1062978719373934731),(1931,279807093454708262015361998880),(1932,104576695564622343550132250),(1933,9298140877039728304144),(1934,9298239962829606625341),(1935,8855419025868774957083),(1936,279803768724178326555694850080),(1937,264946977058585738679398146062),(1938,309517351944682983435171766286),(1939,118479157797546218477649944),(1940,8043708243427744768027),(1941,16644276252),(1942,66497856833787026402918545),(1943,792357796324418850233786949664),(1944,20771215915288153484462613428554760226),(1945,8928926761944420720733),(1946,134702188298408),(1947,9298275991627162460221),(1948,981886983952621703),(1949,8707655931444491026493),(1950,837719562094108699),(1951,626472924366178059217324802221),(1952,66498483964537087903039633),(1953,76472675437228434505547921),(1954,66196547657538609962229900),(1955,55617266144289887205113992),(1956,76472675473257231524511897),(1957,23878388113937700028153887),(1958,8264983604474263158880),(1959,62870046285209169762017416),(1960,8634085152673193787467),(1961,136905506594969),(1962,6973711525362110013470),(1963,8855491110951476633678),(1964,1117005962520567865),(1965,9150395803062139101241),(1966,7859141725703172726920),(1967,810742502202245148),(1968,136905573605529),(1969,1080962878159519856),(1970,7600761173241754034209),(1971,9298212975316300472413),(1972,41875144472763757057525538908229812372),(1973,1058470171474722986),(1974,1945623766286172220),(1975,616566986052623280678301663376),(1976,1121529913448792245),(1977,864778000343506977),(1978,8043645193034236928064),(1979,1139547611097333965),(1980,104576031436796394391986205),(1981,1562817797959811164),(1982,13614206068893428342816),(1983,98967926169768),(1984,128105185681579),(1985,6862891410292029530143),(1986,32342344752912628957028366),(1987,32342344752912630030786589),(1988,34156102417216046910119953),(1989,8892353066758370107560),(1990,1139535513248047272),(1991,1116991675178483767),(1992,869293696008462448),(1993,3579078221848289452046),(1994,16644784218),(1995,9335174025712588300477),(1996,7600896314764337471503),(1997,9335169500120178032760),(1998,9150666048726998777990),(1999,940906974040123966614305194044),(2000,6369300612288459074867893543829551),(2001,8855491099955487432747),(2002,16913465468),(2003,911200039874801256040938201118),(2004,41875550106091177529371455989481717774),(2005,10551974491763392094230),(2006,15771877406),(2007,136349105971216),(2008,136351924568119),(2009,16644522042),(2010,8855148809893817745441),(2011,8670956114573656211590),(2012,8855301930079440609313),(2013,864774697848676383),(2014,711652310518341665),(2015,16644964464),(2016,981883686357368922),(2017,711654513232846881),(2018,869295894763380881),(2019,9150566947541339070491),(2020,9150422813660022513722),(2021,170160127129874611701270693198220056797206),(2022,9298275991627162722397),(2023,9298086840441269624910),(2024,5801393130689613225708247631265823),(2025,2398328957001978265617),(2026,711652313672720417),(2027,9298240005716868702286),(2028,940910601039015841510602686524),(2029,465519862336850895076083253388),(2030,9298140900131283918875),(2031,8043649714780571410522),(2032,76473745663672969002844328),(2033,309519165923789295375412879377),(2034,8892384605701469118609),(2035,9298167940976811344081),(2036,708167595791243854139286085654),(2037,34230785256878919311625955396861419546),(2038,8929151952371149709393),(2039,9298212957725321977899),(2040,7121285486749087408273),(2041,134706416533711),(2042,1058470170803527819),(2043,5801308950768048777592174132060182),(2044,1646615),(2045,66498041368780108440174737),(2046,9298244509314483323049),(2047,1135039612953567401),(2048,7600743167640612773912),(2049,58337459990950886725853323),(2050,8043618171433854951451),(2051,869298094524858417),(2052,86446239585456102966550550),(2053,7121285486749087408281),(2054,69291121041790809157195973726378098714),(2055,435805674616520401644369838214),(2056,9150512881256066572303),(2057,12322861933837510909966),(2058,594281947880267333963476230187),(2059,9298140883638609731611),(2060,8043618171438351753274),(2061,981871590654828571),(2062,708177872841365309530366246959),(2063,9297870667660967288857),(2064,8264843959342521901081),(2065,67706967192906584519057504),(2066,37783101309046414865981457),(2067,4868357726708106529163214493966366),(2068,130874263456293725137002510),(2069,5111761502068839273137235732848670),(2070,11584825526706189361181),(2071,11585118260681968443421),(2072,8928926776787827171359),(2073,123709286514838),(2074,8892344041415696048143),(2075,9298276039463033086162),(2076,104576031414278396255363101),(2077,41875428490876228158322461255531888687),(2078,864778000075071521),(2079,7084234350619175419937),(2080,7084387477404552478753),(2081,1094496219781808306),(2082,114852565058373787260248124),(2083,100949475383920686996774982),(2084,56825306493165181198278795),(2085,36574175408367542557073440),(2086,55616380669045303061651592),(2087,139104530112690),(2088,56825306493165181198278796),(2089,7600923336364719194145),(2090,1139531116342124698),(2091,58034269170230913495998497),(2092,62871558931738411075223692),(2093,37783396411922195417620512),(2094,74962367019223544285446278),(2095,11806713413031996907552),(2096,7084401006901038776476),(2097,684626314707607585),(2098,856725236946700783730016108570),(2099,1085496716705276043),(2100,47153494035810483368894497),(2101,76171292771278136769462476),(2102,1032515439619671655611617468447),(2103,8670956116774760267930),(2104,936862535571259531),(2105,16309198998),(2106,1094498418536603798),(2107,986399382424469655),(2108,8634067138824709456011),(2109,7859263322892843270280),(2110,623997044361407779714067169424),(2111,990912328303599755),(2112,13892665478),(2113,777488611213829415970521333810),(2114,8117553796213143863435),(2115,1013430326843285711),(2116,1851527),(2117,13355924648406880313391),(2118,623996742166846378499186073800),(2119,702645114417717281),(2120,15101198369),(2122,7637672709877644050571),(2123,309519165923766788923356061713),(2124,115462211027079),(2125,114852565058373786924490781),(2126,133605361352908),(2127,75264192123261402676166688),(2128,111230030769521959713120310),(2129,7707939643711617683618049972248634),(2130,9298280541963685740718),(2131,123709823795359),(2132,123709823377561),(2133,9187564040476662694040),(2134,9335174031209676415128),(2135,123708481208477),(2136,14832804047),(2137,124258706776198),(2138,73148092476746912555384946),(2139,1661864000654606384),(2140,1094498419342008529),(2141,1414215499172503602),(2142,1094503916161679506),(2143,5111761487557965824537955056091168),(2144,121510330359961),(2145,64078972100324597892792456),(2146,76473450479738995181469900),(2148,4746623651378161618327486150950938),(2149,856730678146176996341057290266),(2150,1053963823470985419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25343edc65f143d 0x223449f8945127a 0x387c44c4a1f928e 0xf341f788911126) (w 0x40243b48a3314da 0x1f6c45d50939ce6 0x22cc45888b91106 0xb4e08382d2a18f)) (q (w 0x1da45288a831585 0x2112561c9b70f52 0x21d2867c20503f6 0x3ed443c88730fb6) (w 0x43223edd0c703ee 0x22ac495888b0302 0x43460c68592a193 0x33ba869c09910c5))) (q (q (w 0x213c194813d0742 0x8cc11b892510de 0x4342677c1f50472 0x34b286ac9c10fca) (w 0x17dc86bcb570c5e 0x174459590d6a1b3 0x14246e98b02a1af 0x28646ef8a60a1b7)) (q (w 0x1eaa6efcce50f62 0x377c21a830f0f46 0x1e8e52e83e70ac6 0x251442d850719f5) (w 0x14e47f34ddf92fe 0x437e376884ca1bb 0x29344fa809b2022 0x438624c85910fd6)))) (q (q (q (w 0x438e48d86ed132d 0x244c872c2b30f39 0x17c2873c965127a 0x8742f850e983ea) (w 0x22d2875c987129a 0x25fc43b8e7f0f36 0x3a4c42a479b922e 0x2584458896512be)) (q (w 0x21dc74588b49d27 0x15c4bf4e8b9faa 0x414c4b04fd59ce2 0x25fc1048944a0a7) (w 0x43be104893ea1db 0x21523fbc18d0fed 0x43c64b0893d043a 0x43ce42b821d127d))) (q (q (w 0x27ea87ac21d10b5 0xd9c1c990f78202 0x27041e5828b0642 0x1dc43a18ce5086a) (w 0xf9c7ec883f0f66 0x259c4af893d031a 0x2bea87cc8b112c6 0x22d41f38bd3146e)) (q (w 0x26044b7897f1cfe 0x43bc45950fb9282 0x43f687688b8a1df 0x214287fca2d1c3d) (w 0x356442080090672 0xc3c672888d115a 0xce442b4d599d0e 0x2b0c3b988410012))))) (q (q (q (q (w 0x25ec49f8e7307ce 0x202a3b9c30f1166 0x34b450f480b8636 0x12647438b969587) (w 0x21c40fb88aca203 0x8044325103911a 0x441e3ed90c7220b 0x44260c183ef172d)) (q (w 0x361449f510b8932 0x251c28285f49b0b 0x1994367453f8a7e 0xa2c471898b0aba) (w 0x337457d8efb0e32 0xf1a2aec3e706e6 0x15744a38afb0cbe 0x387c24c85910a7e))) (q (q (w 0x2a8c51687f90f66 0x17bc3f88a510fde 0x24fc1f38f9e8a7f 0x1414626883c8abb) (w 0x43e22fac9750aba 0x22ea626c96d20a6 0x387a775c9751dd6 0x2a8c5168499078e)) (q (w 0x428c51b8b6c878f 0x3e7e49c89311116 0x43e659c8b2b17e9 0x88c510510d9496) (w 0x22142f2510f9a5a 0x4446650860909b6 0x3caa886d10f221a 0x438c24c82b32212)))) (q (q (q (w 0x444e2d384270012 0x4456300852f10ad 0x442a889d1131f29 0x43e488951178566) (w 0x2a0c5cb5113a21a 0x253480b8fef0932 0x169c889899912f6 0xf142138009221a)) (q (w 0x4442886c421221e 0x2faa886d10d221e 0x337455887a90d92 0x1d247ac510f87de) (w 0x444e0fd910f0736 0x424c76681f52069 0x332c29e857b026e 0x2a9c15987a117ba))) (q (q (w 0x444c49e841f0012 0x2244794896507de 0x3b364b6895f1162 0x1974352852f1e25) (w 0x2c8c6ac8841221e 0x1ecc3b8874303f6 0x387c3f58a571e56 0x443a81ace870932)) (q (w 0x265c48d81fb0746 0x3a1c81a88b91132 0x40d615991008747 0x169c76690f90745) (w 0x356435243a3a21a 0x37c42f281f5178a 0x1d0c52e8b391656 0x387c3f587b30ee2)))))) (q (q (q (q (q (w 0x3b3474383a3128a 0x39d21d1c5a7221a 0x39cc0508aa7146a 0x1dcc5e286a4954f) (w 0x3e5459c8b2b0bca 0x22cc49f889303f6 0x169c8868ecd0746 0xa141cc80028747)) (q (w 0x2844fa81e90602 0x1d0c44b88831762 0xfac1f68a4d0ee2 0xacc81a87eb2212) (w 0x438c74384991c3e 0x169c76690f90d56 0x44341d1841f0012 0x7d40fc91148007))) (q (q (w 0x22cc4b98893154e 0xe8c20f80090006 0xe2d3910d1d9a 0xce45ab86190619) (w 0x4dc431857d0a5e 0x210415580090122 0x440481a89f11ce2 0x22844608a8303f6)) (q (w 0x266470f87eb0ee2 0x14bc70542858b4e 0x253420f8009203a 0x387c3f58771050a) (w 0xc4cc897b202e 0x444488685a71d9a 0x3a7c09e89ba8007 0xe8e6358d2c850b)))) (q (q (q (w 0x28cc3b9ca4717cd 0xe8c86b48978ed2 0xc6413040038006 0x88443988550d6a) (w 0xf9c4a78963043e 0x3ac405182668747 0x1a9426d86891d0a 0x15b43fa896a8d6b)) (q (w 0x1ad426a85dd20b6 0x1e74187831910aa 0x259415986791226 0x257c21380090746) (w 0x1a3400185e112c2 0x9821d1c5a70d56 0x11642ee4261a0b6 0xc1d189bb88ae))) (q (q (w 0x1ad418790e68747 0x135433c84270012 0x21cc62785670bba 0xe8c0fa90f10436) (w 0x24f400189611376 0x169c5fa87a28747 0x178411090dd043e 0x215c1598f10948f)) (q (w 0xc5234bc592e6 0x3c443ce884c948f 0x31ae1f38ddf0566 0x216c32e8afd15d5) (w 0x31ac18783190d4a 0x169c86e8bc507ce 0x2e842c84afd87ce 0x12641598e210c96))))) (q (q (q (q (w 0x2e865518a2d13a2 0x2e844bf895504c1 0x1eac52887170c26 0xf9c3558ce50f52) (w 0xd8c1be8eb884c3 0x15ec361825903da 0x159c2b7856d110a 0x1ad426a85dd1d0a)) (q (w 0x184e33c89bb0bc2 0x9844b990e51229 0x169c57e8613061e 0x241d180030d1a) (w 0x98652383c5084e 0x1c2c789821d14a5 0x10cc38b839b0d92 0x25fa35ac7a9106a))) (q (q (w 0x302435a4a47a1ea 0x43745238ba1106a 0x1eda35ac3e70b4e 0x1c2c2b18f5b0296) (w 0x10cc38b839b0d92 0x1d223dbc7a9106a 0x1bb443c89970766 0x25fc48d8e630436)) (q (w 0xd1419f87b71742 0x169c35a8613061e 0x241d180030bc2 0x7d41f383c5084e) (w 0xc3c3ce46b584c2 0x43cc15989150c26 0x7d435a896f12e6 0x109c004800304c2)))) (q (q (q (w 0x37942f84261878a 0x1fd235ac5070136 0xcfc6ea87b78daa 0x17841108613068a) (w 0x1ad4523c85114ba 0xf1421380090b4e 0x24fc4a284991282 0x313c5368c5295fb)) (q (w 0x86480988710fa2 0x126457e8a470136 0x98449f89451282 0xf142d384270012) (w 0x216210cc3a30006 0x9868318877042e 0x32821d1c6792179 0xe8c2b385dd09b6))) (q (q (w 0x86400183c50747 0xc6481d42198842 0x291e1e289f710c6 0xcfc47887b71f49) (w 0x291c1108613068a 0x253400189870bc2 0x8641e284270012 0x86600183c50746)) (q (w 0x261c4fb90eb10c5 0x86621082188747 0x15ec30a81471ae5 0x417c52e46138aee) (w 0x1fac26d87b30d4a 0x14f42b390d10bba 0x295c3d186130b4e 0x166c86e83c50b4e))))))) (q (q (q (q (q (q (w 0x2d5c5fa82190006 0x3e523d1c00321ba 0x1e8c4b7893f1a0a 0x864001859b0b4e) (w 0x41b47a88bd28f47 0x1ea43d58e37145a 0x1f9470f49f799ca 0x41b43d58cdc948f)) (q (w 0x265a57ec9611eb2 0x29844f4883521fe 0x1a940c6865d0e32 0x27dc52b8afd061e) (w 0xf9c2d38b5717ea 0xf2c3a087a093ef 0x1b0c52b834f031a 0x17742b3856d1672))) (q (q (w 0x169c4fb84fd09aa 0x1d06001821907ce 0x25bc4f48d0512f1 0xc2d383e70e82) (w 0x1c4c37b83768e83 0x140c19c86a50cba 0x17bc00484fd09fe 0x1fbc41a8e290be2)) (q (w 0x387c3f58a2d0ee2 0x25044568945031a 0x250c49f893d1276 0x86435585a70e82) (w 0x2d5a3a0c7a30006 0x2ce452b49439c6e 0xc4a184d50bba 0x159c2ee49438432)))) (q (q (q (w 0x197435286c309aa 0x1c6419c834f0d92 0x20d400483cb0e2e 0x1fac51682b30e86) (w 0x63424c8e1f172e 0x10a24fbc5a721da 0x27dc4a14afd8672 0x8643a090530f46)) (q (w 0x375a4fbc3e70006 0x2f163168b390cfe 0x93a604c33914ba 0x37245d88b5b072e) (w 0x25143558c090012 0x293424c88ad031a 0x1f9c57387eb0e86 0x414c456818d1c3e))) (q (q (w 0xc2d389450432 0x1e8e3a087a313ee 0x1e8c4fbd0ef12dd 0x86610c80030e82) (w 0x328430484db20d5 0x1eac4e887728e83 0x282466e47738f52 0x1d0410c47a38796)) (q (w 0x289c42042198006 0x13544184c098a0e 0x314e30290369063 0x31ae5fa8b391fcd) (w 0x1cf26acc41f0011 0x1ffc180824f04ea 0x1d0c57383eb07da 0x9443068271149a))))) (q (q (q (q (w 0x20343f587e7172e 0x126470f80a10566 0x63420f90e30012 0x94635585a71496) (w 0xd1c19b8e930011 0x31ac128460d861e 0x1d0410c80031286 0x159c30942198006)) (q (w 0x184e6358f9484a3 0x86600182190e82 0x1d044a1cc6b1f49 0x3f62001c2190006) (w 0x364210cc93d07ce 0x377e2bb85d10baa 0x2ffc591853d1e56 0xf9c87184990cbe))) (q (q (w 0x292c2d38a5d1f7e 0x37aa6f2cf950006 0x20d42bb8a6908be 0x14145ff8afb0a7a) (w 0x29847df90e31d27 0x292c1f385a71d73 0x1bec0654ecd94ba 0x25cc2fa883b152e)) (q (w 0x257c4ba855d12f2 0x169c6f28ecd12de 0x2bac6ac45f58006 0x14f42c887e715ce) (w 0x3cac2e885d51912 0x197c52584991646 0xc2d390e31f7e 0x23ac30745f58bea)))) (q (q (q (w 0x2c0c23f828d0e02 0x206441a85ed0d22 0x141432f83c70fde 0x3efc87183eb07da) (w 0x2baa6f2ceb914c2 0x37945254eb995ce 0x3e5400185a70bea 0x14f424987448beb)) (q (w 0x379629586008e8b 0x1d12766d1110be9 0x32846448c130cba 0x3b342e885d50b4e) (w 0x29723a2c0030bea 0x43da3a2c74507ce 0x337467289c10516 0x17d43a287409827))) (q (q (w 0x40cc1358c868e8b 0x1a2c8468c9d083e 0x17542e88ca10c12 0x154c1b14c878472) (w 0xc64391109d9b 0x17d43a087450bea 0xb0438345f59f2a 0x25923a2c5d10baa)) (q (w 0x442a643c9671fd6 0xf144c9889b1f46 0xe6c0fa882e9ea3 0x3d4418d843319ca) (w 0x20be1f38773190e 0x3d6657d8ba11069 0x60c79488991136 0x444456183e7105e)))))) (q (q (q (q (q (w 0x33aa417c5a71bee 0x322431984690d6e 0x17442ea87451a5a 0xc2138009105e) (w 0xb5c609482f8bea 0x420c1e6839306d6 0x40245a981bb037a 0x7ec3b887650e86)) (q (w 0x258c10c8891107e 0xf9c74390c7078a 0x441c1288df08377 0x1c1c1cd8cdd03ea) (w 0x246a0dec3c50e16 0x40245588e1f0726 0x20d40fa8771145a 0x15b438b8df1107e))) (q (q (w 0x1dcc0dd81bd0d92 0x431c7438ac307ce 0x1aac2d38df72222 0x6ee41785f50006) (w 0x18cc23486b70c35 0x1d146968c89037b 0x9462e882198baa 0x20ea0ddc5f50376)) (q (w 0x197c38b897f06da 0x1c3c5d786c90c4a 0xc6c219839b0e16 0x2e741cd8bae85af) (w 0x3d5c4b3893d0636 0x15f430a86c086d7 0x33747dc814b140e 0x1b2438587070736)))) (q (q (q (w 0x2e843d488350e2e 0x2433c89811326 0x30da1b6c3c5084e 0x2a5c4bf87170a0a) (w 0x1eac3d78ba114a2 0xdb418d82d70f52 0x251216bc4270012 0xdac16b89471eb2)) (q (w 0x183a16bc4270012 0x1a4418b836b88fe 0x1fbc40c8b030bda 0x250432f83c70a0a) (w 0x233c49e8947128a 0xb5c1f383eb07da 0xb5e37984270012 0x40341e682d30795))) (q (q (w 0x380c3fc87f10e86 0x181a169ce031426 0x16442f8836d8a06 0x1ea43d88a2d1432) (w 0xdcc14586ce8ecb 0x15843b28cdd19ca 0x198c33284990a7e 0xdb22b0c7190e2e)) (q (w 0x17c41b6c55b09fe 0x20f45168a190b22 0x126429f8561106a 0x32c146836a8a7f) (w 0x1fbc40c8b030bda 0x250432f83c70a0a 0x233c49e8947128a 0xdae1f383eb07da))))) (q (q (q (q (w 0x14fc3a181010795 0x8243f587691382 0x22ec775818d20da 0x251c35588e31316) (w 0x1dcc16943c79d26 0x251445c818d0412 0xf1c35588df1326 0xdac16b90fb189a)) (q (w 0x1aac2d381bb0e82 0x6ee2fa86f30006 0x387a169c115140d 0x387a16bc65f1ef6) (w 0x33a21b5cafb146e 0x18cc2348e4b0d6e 0x14fe21081ba878f 0x37c473d85671711))) (q (q (w 0x1c2c77284430fb6 0x158620f8009218e 0x37c441f81f52051 0x1584364856d0e2e) (w 0x321c81a80a11132 0x3a1c2d3841f0012 0x3ae43f34561a18e 0x3d4444c8e1f0cbe)) (q (w 0x3a1c2b08c8707de 0x14fc00185a72222 0x6ec2fa841f0012 0x32241e386008ac3) (w 0x175411c8d2d0e8a 0x107c2b083c78ba2 0x27c22b0c5f50376 0x40ac6d6818d112e)))) (q (q (q (w 0x198e1e281f5046a 0x3f640c682b31785 0x3ba2367c8b112ca 0x38a43cd87691466) (w 0x1d961e2902b1d16 0x1dce26a84dd1a99 0x17742b38e0f1109 0xee422087650ee6)) (q (w 0x242d3870b0e0e 0x6241e54441883e 0x22e448d818d0142 0x20d43b887431742) (w 0x11043648717107e 0x2436785e10cc6 0x1afa0c4c5a7083e 0x25fa220c7070c2a))) (q (q (w 0x387c7ea89930a0a 0x110436487131eae 0x14f42bd8577026e 0x1da45368a5121a2) (w 0x40ac6d6818d13e2 0x107c00481f5046a 0x4f47e54663878a 0x22c44b288731226)) (q (w 0x1cd2367c96112c6 0x22e432f8aeb1012 0x1b0239ac8bb116a 0x1fac302874306d2) (w 0x63424c8e1f101a 0x80c09e8fd486d3 0x25fc43c891b0a0a 0x1b3c39a83691326)))))))) (q (q (q (q (q (q (q (w 0x1aac38587070772 0xee47e288548ecb 0x259473386cf1fc6 0x1b3e4b089671162) (w 0x1cd419d8cd916e9 0x1cd61e2902b1ba2 0x1fac3a183971761 0xb5c70f8b5b123a)) (q (w 0xb5e050818d0932 0x1dce101813d1d2d 0xc3c42d8207110d 0x33642248fc50c4a) (w 0x246c3b988790772 0xb5c4c9897f1cc6 0x135426e86cf0e6a 0x1b242b686d50bba))) (q (q (w 0x6241ef86630eca 0x1aac2d3841f0012 0x6264dd85e11cb6 0x62216bcddd1175) (w 0x6ec00185610e82 0x3b320c4c53f0bea 0x1c2c35f86c10762 0x14fe05080088377)) (q (w 0x8e43004561883e 0xf1e20f83c68cc7 0x22cc48a8e9910e9 0x2442b8427047a) (w 0x7d4672831b0652 0x1cd622085768d9f 0x1b3a3b2c5670ada 0x157441f87b30ee2)))) (q (q (q (w 0x169c44991111be2 0x1d9410c893f12ea 0x8660c485f50006 0x24701842721dd) (w 0x390441e831b1432 0x1d04282855d12e6 0x257c2d3821912de 0x24fc1f3800312ea)) (q (w 0x2ee45e442198312 0x7d455390268d9f 0x37c4004897317ae 0x37dc449911108ba) (w 0xf141e38765083e 0x8640c4895f0006 0xee4803479b8bea 0x80c05088751026))) (q (q (w 0x107c00484211166 0x7d472d8fdf0a0a 0x25cc32f8b1f1c06 0x17d410c85a70e82) (w 0x1e6c4b785050bc2 0xc0c4897512be 0x8660fa8df08313 0x3e941c78765086a)) (q (w 0x1ecc3a183cb1246 0x405c54190cb0fd6 0x17d60c485a72222 0x32247d281bd0e89) (w 0x17d42e885d51a5a 0x2efc5e941bd8312 0xe8449145d58412 0x1fe419487b30872))))) (q (q (q (q (w 0x884874888110c6 0x175446081f5043e 0x25b428289990932 0x22022fac97b130e) (w 0x28c10d81f30296 0x310c3f783a31c06 0x1d4c51c81930bea 0x12642ea88c10cf2)) (q (w 0x261c3a085051332 0x25b42d381bd0bc2 0x6244cf894d12f6 0x90480e41bd8006) (w 0x221422e8df117ae 0x1dc4573864b0c0a 0x3fbc24c87eb0fce 0x444480b89992196))) (q (q (w 0x25ec4b685a71bee 0xe8e1e2841f0012 0x6241d183c71f49 0x15846e043a3837a) (w 0x2f4c3f387d3078f 0x266424c84211182 0x169c1d189870e82 0x25b4001899f12f6)) (q (w 0x4412001c1bd0312 0x109c004418983f6 0xe8e7328980837b 0x2baa2facc491171) (w 0x1dcc6ac47458cbe 0x257c28289748f37 0x202624c8b5c8fb7 0x20364b78e291169)))) (q (q (q (w 0x8341d582b315a1 0x2244439896507ca 0x20be49e896b1e52 0x7ac2be8469147d) (w 0xf94788483b8c02 0x2cac41d8002912f 0x6f241dc0030b9e 0x438487148cf905e)) (q (w 0x2446fc0bd1f2a 0x233c64484270a7a 0x237c0de4a378456 0x12142bb853d119e) (w 0x233e51b86011bf6 0x3abc51bc48518e1 0x174c2d3883b119e 0xc2eb8a3f0b9e))) (q (q (w 0x233e234802e9077 0x28fc2e78aa79656 0x22c2568c0031587 0x295a58fc95f21aa) (w 0x2d6e7ca90e31ce2 0x14f42be8137163e 0x18425c4cc8908d2 0x2e765c481f51bca)) (q (w 0x2e86295823d0c01 0x24f4458820510a9 0xbd41788724975f 0xc2c35b8075011e) (w 0x2d3430d8cd50612 0x2450084850916 0x15dc29e8baf11be 0x2e240fa8601090a)))))) (q (q (q (q (q (w 0x6bc5688b9d1742 0x174c86685a71076 0xf142eb8a3f0b9e 0x11ac4f742f18006) (w 0x1e845ee85648c37 0xacc62783cd0a7a 0x22444b2882f07ca 0x25844af893d1e52)) (q (w 0x3cac81c90e2905f 0x3caa41dca2d1f2a 0x1ea446fca5d19c6 0x85479549ef9076) (w 0x27bc568ca6114ba 0x27be2d38831061e 0x219444a84fd1d1d 0xc3c1f286a7113e))) (q (q (w 0x2b442b18439086a 0x15dc627861514ba 0x27bc2ef8567110a 0x169c41d87a90fde) (w 0x20be2138009105e 0x2da43028c6308b9 0x292c7ca90e30566 0x242d38c890a7a)) (q (w 0x20bc2ec85db084e 0x2982417c00305e2 0x3efc79590e316e6 0x60c1f28b9693df) (w 0x225473f82b31713 0x27bc5254b9d92fe 0x2ebe18d81bc93df 0x25bc4ba850501a6)))) (q (q (q (w 0x292c4f7893f1126 0x20bc17885a715a2 0x12646228e0295a3 0x2f0e7df90e314c2) (w 0x1bb443f4bc98b4e 0x15f40a5877d17a7 0x1f4c2f689b108be 0x164462187e70fde)) (q (w 0x298428284990436 0x2f247df8a5d21c6 0x1764644853d0b4e 0xbc47ca8a4b0bb6) (w 0x17b60018ad1105e 0xc3c7898a770bbd 0x15ec46f84350ace 0x30241f281370f52))) (q (q (w 0x3cac52e8b5b1076 0x298474385a714ae 0x3e545308f731496 0x20be2f682f10006) (w 0x250444a81fb1169 0x3e544f7883b9ee6 0x20be2f682f1105e 0x1b1a467c8cf18a1)) (q (w 0x237e2bd8d73022a 0x233c24c84fd0ba9 0x169c52b8a5d21c6 0x17b44178a4b14c2) (w 0x27be7ca800305e2 0x169c58f8ff918a1 0x17d686885f495a3 0x322429e8bc315a1))))) (q (q (q (q (w 0x169c00185db0bb2 0x295c1048a5c95a3 0xbc45688a6116b7 0x3e544f7882f0bda) (w 0x17b619c866a85e3 0x1172417c1271921 0x31dc21389ef9b12 0x3284304875309b6)) (q (w 0x15f409b90d495a3 0xf464484690a7a 0xbc45688002807b 0x31dc01e845c9793) (w 0x169c650860909b6 0xf61788bc90006 0x182426d8c770bbd 0xf47ca4bc99942))) (q (q (w 0x304e22b8d18807b 0x30de45885051175 0x28fc2458485138d 0xbc40018bc90c02) (w 0x2982621c03d03ea 0x31160018c430bae 0x312649f82151125 0xa6c0d2869d0bcd)) (q (w 0x1b042cd903d138e 0x11a431186770e36 0x7d4650860915a2 0x31146218c510bd2) (w 0xf600182f1007a 0x1ea4213883b0869 0x60c1f2800917d6 0x25bc4a08895173a)))) (q (q (q (w 0x18cc51f41a58da2 0xef2178c6d10e0e 0x36542be83810296 0x281c531904f0c2a) (w 0x1b44152870714b2 0x2dcc45d469d8cf2 0x2b4686a88831172 0x2b444598e73194d)) (q (w 0x59458f80f51bb6 0x18542be813702ce 0xbac1de8a0714c6 0x135426e8381082e) (w 0x154c2b385df1b2a 0xa9431687350a7a 0x1c1c52c839b034a 0xbc434e85a70da2))) (q (q (w 0x20ec1e28003007a 0xf417883c50d3a 0x18cc62841a58006 0xf43688707034a) (w 0x40fc4a041a58006 0x43c0d2469d84c2 0x371201ec003007a 0x3b2a0d2c9eb0e7e)) (q (w 0xda452b4ad1945a 0x169c7ca90e31496 0xf4210841f0012 0x2c7e1598b6886d3) (w 0x39a25cec4210079 0x3d7c7e08e631f0a 0x183419e8e351b5a 0x28fc5878831068e))))))) (q (q (q (q (q (q (w 0x1b6438d86d708ba 0xc20f800906d2 0x304a306cb9d007a 0xda436b860d154e) (w 0x7f452b460d8006 0x29845258bc31e56 0xc2d38a3f1f2a 0x13a238dcb9d0c1a)) (q (w 0x2bac05082fd0d1e 0x126420f80090566 0x438c5258a571f7e 0x1f9c52687d315ce) (w 0x3e5474385930fd6 0x1c6c22b8c890a7a 0xf42d3860d173a 0x183600183690dae))) (q (q (w 0x295c7df8499078d 0x1f9c3e98a6121c6 0x318c5258f950bea 0x322429e86b70842) (w 0x175c36b803d0b4e 0xc3068c510bb6 0xe46c1436986d2 0xf1e2348c9d0afa)) (q (w 0x9046f245f58c12 0x107c2fa8a3e8c1b 0x2f24001803d06d2 0x3942347c00306d2) (w 0x117238dc363140e 0x176c2ec8aa78bea 0xf41b4841f0d1e 0x3e1c52b43698006)))) (q (q (q (w 0x29848718f2b1496 0x1a3e3128b8e8bb7 0x185422e85670aed 0x3e346f984db0c66) (w 0x1b4438382a50376 0xc1e2803d06d2 0xf67b2893c8007 0x10e20ddc30f0865)) (q (w 0x60c5f543698ac6 0x1ea487f90e2973b 0x3cac52b84370302 0xc3c52e8beb9496) (w 0x3ecc2d384251062 0x17842f28df103ea 0x2d9c45f4c138006 0x28b44b5889f132e))) (q (q (w 0x10e468e87a90dda 0x29745b3c5a70ac6 0x304c2128831061e 0x7d42f280031f66) (w 0x3cda609c5e11be2 0x29745f58d1d0dda 0x169c418830f1887 0x37c40fa8c13044e)) (q (w 0x10c2609c5e10bca 0x24a4492884f0136 0x54c21384250012 0xbd417686a28863) (w 0xf5c0618075011e 0x313c864842307b2 0x23b427e852f0862 0x35b408a845f0c2a))))) (q (q (q (q (w 0x3a14361857b0aee 0x116c2b3856d110a 0x37dc00185a71826 0x2022047c5e1219a) (w 0x14f45518bd50c0a 0xfd48518bff106a 0x24e444589251266 0x3efa17ac9291262)) (q (w 0x2d9a218cbeb0636 0x29742188f1d0636 0x3f42218c5a7084a 0x22844cc88c10992) (w 0x10c42f244c992da 0xc17a842308e2 0x17840478df70b4e 0x219c10688828863))) (q (q (w 0x29740c4842516cf 0x440c0c48b6697d7 0xbd45f584308313 0x10c62d38003011e) (w 0x3e925b3cefd12d9 0x169c6214beb87ea 0x10942118471017a 0x10c42f28df7047a)) (q (w 0x1784047800305ea 0xdac7df42f58b4e 0x10c65258fa521c6 0x295c21881811e55) (w 0x178417a8df08863 0x426a10cc5e10432 0x249449988091566 0x24a449889391116)))) (q (q (q (w 0x10c45f58f2a85eb 0x181417a842514ba 0x169c0478219110a 0x23e7ca91110006) (w 0x107410cc0031f65 0x114a047c08f05eb 0x305427644318302 0x22c2609cef917d7)) (q (w 0x22e2621c8911872 0x310c24c88991872 0x357c4584c438b22 0x43e42f04c459122) (w 0x3e7c4554c4d811e 0x108c2138929124a 0x32462849096990f 0x222c4928933109e))) (q (q (w 0x338e49489311272 0x216c4c98e430e0d 0x164438b84990d92 0x1ebc5168a51152e) (w 0xfd421b87a90f56 0x8ac2128ce299d3 0x2d9c5128c4499c7 0x1eaa512c93d1eae)) (q (w 0x14f421b873511d2 0x436a474cce907ea 0x226c4228c458932 0x3e244284ce99132) (w 0x23a44a288ad128e 0x2f46d68a2519d2 0x60414248e98992 0x21cc458891316ce)))))) (q (q (q (q (q (w 0x2472512c93d1122 0x3a745a9887b0742 0x1b2439a4ce987ea 0x294462187170a7a) (w 0x33a43d487ab145a 0xe846d84c4387ea 0x226c43280a1027a 0x310e62188831112)) (q (w 0x25144568dc91e49 0x13245128c43111a 0x11c467188e9047a 0x37dc00185a7190e) (w 0x178404781f5189a 0x23a65148e9c8993 0x108c1fa909b08e2 0x224c49f897312ea))) (q (q (w 0x169c264897b1256 0x31342f08df70006 0x3e2442744c983ea 0x24c444589331156) (w 0x3c7c4d64a259252 0x28924d6c9931176 0x6e40664a25883a 0x20943b8875103ca)) (q (w 0x142418e86951c82 0x25d445988570cbe 0x257c4bd889312e6 0x107c2388dad144a) (w 0x1c4a0dcc24103ea 0x2f5c0dc44719eae 0x1d942f28df10992 0x37dc00185a7189a)))) (q (q (q (w 0x23e88885e1011e 0x24b40dcc4990d69 0x24a44988009109e 0x178621384250993) (w 0x8842f084251255 0x43640fa80030b4e 0x141c5ed45e1811e 0x205e40b8df88ecb)) (q (w 0x3eca449c26b1ff9 0x31ac512c0030846 0x1a925ebc08f21b2 0x280e67c88311406) (w 0xf7403a85eb13f1 0x13245ab86311406 0x169c86e82490186 0x72c0fa90cd0006))) (q (q (w 0x23c86c81c9037e 0x4ec69541c98bc2 0x10e47fb81e51a62 0x17bc3fc87b30ee2) (w 0x27a47e483ab07e2 0x3e64496886f126e 0x24bc49389251156 0x28471b43ab9196)) (q (w 0x1ea44e482fd1496 0xc3c074836916ae 0x159c82140e983ea 0x3a4418845d1407) (w 0x205a074c3dd0556 0x3c3c418845d0ace 0x72c52e80e906ba 0xeac1178009037e))))) (q (q (q (q (w 0xc2d381c9045e 0x436463589bb03ea 0x2f5c2f08009011e 0x23c86c8c6b1f2a) (w 0x3a604790d91286 0x387c02c80950209 0x29a451684e90b22 0x126428385f10fde)) (q (w 0x1bb4635893680b3 0xc04790d7121a 0x228c02c8846812b 0x438a082c8b9115e) (w 0x21820e4c7650932 0x4140e4835da1be 0x2520e4ca611496 0x435c26443ab8846))) (q (q (w 0x6e442844c98b4e 0x7220dcc93d128a 0x43745fa81b7084a 0xc2d384c921ae) (w 0x7920e4c3ab011e 0x1ddc23044c9948e 0x13b4693813b0a06 0x29a41b48ef909d2)) (q (w 0x1fe43f787b30ee2 0x28443685870bde 0x3a922f0c919118e 0x4dc096857b0ace) (w 0xcfc1a28a891a66 0x1e412c4943861e 0x15bc4428a9303aa 0x250c418845d1d0a)))) (q (q (q (w 0x20c637689bb0dfe 0x29a477c8ca309d9 0x1fe43f7853d0ee2 0x178441885ef1a8a) (w 0x27a437683df07e2 0x438c26481790932 0x17862d380090142 0x1644274836d0bdd)) (q (w 0x26dc53687d30fde 0x302a1b6c7690eda 0x20c62bd857d0a7a 0xdb44a1cef9026e) (w 0x13240c385e1131e 0x295c05090e30932 0x2453086ab1496 0x435c07481c9084a))) (q (q (w 0x169c04783ab012a 0x435c6358fa514ba 0x435c3094095811e 0x298204ac08f012a) (w 0x109482940e9a1ae 0xeae1048a568393 0x3ecc074842516b5 0x25604780950006)) (q (w 0x252074c42521dd 0xbd404790d718d6 0x25486b8c6a812b 0x10744954095811e) (w 0x1c4c5c286ca8bc3 0x2a5c57388351012 0x16441f987e7145a 0x184e32f849917fe))))))))) (q (q (q (q (q (q (q (q (w 0x206441a87010195 0x197c4078aa31432 0x314c40446cb8a0a 0x14f46ef892d0d96) (w 0x249449989370c26 0x169c49489311272 0x1f9c57388088c27 0x12642c88fbf0d97)) (q (w 0x169c5258fa521c6 0x1c066ef853d0c0a 0x1c0421183c71a59 0x1c060cb8258878f) (w 0x2f0a0d0c1a11e99 0x292c5308a5d0756 0x184c1e385a7084a 0xeae001808f012a))) (q (q (w 0x2c0a1e3c5051325 0x286440c8e03085e 0x10be282880f1546 0x2c0c02e90ff1031) (w 0x1ffc3c48d1b0572 0x10bc5ae864904e2 0x197c28283f307e2 0x24cc49684991d26)) (q (w 0x24c44978939124a 0xfc617c88cb1252 0x26044048ab315f5 0x191a309c98712fe) (w 0x19264b689651eae 0x27e23ffc27b1e09 0x188a407c6c71752 0xfc2523c47304fe)))) (q (q (q (w 0xc35585a70846 0x23c1d58251012a 0x14142178e4087e3 0x24b400488090636) (w 0x24c449c89251266 0xb3c1ee442f9252 0x31546fc8011032e 0x3aec0ea48099a6e)) (q (w 0xef40b28163028e 0x177426e880904d6 0x1cd4387856d0d72 0x2ea42bb8615084a) (w 0x18142178ab70af6 0x254047825107e2 0x1ae61d585a70006 0x21cc10d8c8d1379))) (q (q (w 0x258449e89671226 0x1c060cd87009013 0x13b42758499078d 0x34dc750857c878f) (w 0x1c1c152870b0c2a 0x9641ee8425057e 0x29441bb47018e02 0x414c4de85850f56)) (q (w 0x259c48988731012 0x253c4b6893d1eae 0x22d2404c96112c6 0x36b43b881e5020a) (w 0x164c07687eb0b36 0x6dc2d38179037e 0x1c2c13783bc837f 0x6fc1ee82cf054a))))) (q (q (q (q (w 0x2ee40a6802d1012 0x1bcc2d38753194a 0x261a016c0090016 0xb438041bf8746) (w 0x177425f84d509ba 0x154c2b386bd0d6e 0x10bc35586b90a7a 0xeac12883f10c0a)) (q (w 0x169c0018095011e 0x1ecc0e48e9c805b 0x259c47d8fd9107e 0x2a240dc41c9927a) (w 0x3d405e8dad020a 0x17742bd84d5026e 0x1adc1cd8ea90546 0x40f4152870f0ada))) (q (q (w 0x169c30286130006 0x6dc2128c550012 0xc21781c90c6a 0x74c1ef85a70c0a) (w 0x100c1ff8d370396 0x944302842f005a 0x169c0018095011e 0x1882016c3f10756)) (q (w 0x2c0a082c47304fa 0x126418d85051a12 0x2494499892d0012 0x6de49489311272) (w 0x6e60cd819711a9 0x1c2c52886c908e1 0x6946e2839b1036 0x3d5c49e8cc50c4a)))) (q (q (q (w 0x2bea0d2c8fb12ce 0x414c0d241c991d2 0x169c4b68961084a 0x1f3c27641a584a2) (w 0x360c312845f0d26 0x126418d80a1198a 0x25044c088b5037e 0x221a0e9c00912fe)) (q (w 0x6843dd88d10636 0xf720d0c19b032e 0x203c4fc855304aa 0x24741c8843884fb) (w 0x251a217c887128e 0x824876894d0196 0x206417f842f1f4e 0x1f5c53487b3149a))) (q (q (w 0x1d41878091078e 0x9f400982bf05ee 0x2f2c312845f0342 0x10940e98cc51b06) (w 0x6946a984dd09b6 0x242d38251036e 0x1dcc43441a1a112 0x54699870502e6)) (q (w 0x39a47aa80131ec6 0x2f2c36386c10aea 0x109466283d11b06 0x74e2018d530012) (w 0x3c6b486350c3d 0x72c0e9800b08e6 0x6940d081d10806 0x169c12881b71aa6)))))) (q (q (q (q (q (w 0x69609e8ef88343 0x6de48e88bb10f6 0xb444281a10bb9 0xc1d5825107e2) (w 0xb604a90cd011e 0x108c47e80e91e2d 0x197c7ca825112de 0x24ac49f897312ea)) (q (w 0x169c016895f12f6 0xb604a808f0006 0x81c3b240e985ea 0x336440c868e8343) (w 0x1dcc6e0886f14d2 0x108449488ab1f32 0x197c20f8009121a 0x24e4499892d0932))) (q (q (w 0x169c20e89291262 0xb407485e104a2 0xb604a808f0006 0x289401685f51a59) (w 0x1d040164095811e 0x23a04ac095005b 0xb6016809504a2 0x23e10d83a11e41)) (q (w 0x15b455b82a51cbd 0xbc47d840958ace 0x3a6001802d121a 0x1fbc70187f51265) (w 0x109c4558f79145a 0x22ac7cc8f848397 0x72c00441d39252 0x1fd41cd89331e42)))) (q (q (q (w 0x169c445821514b2 0x1b44492892d1256 0x9463f08c508397 0xb47d986d10396) (w 0xc49880e91252 0x2421081d28397 0x222c498892b083e 0x86436882510006)) (q (w 0x3a4496802d0396 0x4dc46240038006 0x3a62828e971c06 0xb4001810f0431) (w 0x223479189448007 0x74e561802c8397 0x2840fd8f4b1511 0x267418d8425117e))) (q (q (w 0x4dc376889f1296 0x292c51f84690afa 0xc211800903a6 0x7ec77c41d3805a) (w 0x1fac3b884251152 0x15f429e81370b22 0x126451f84691912 0x2454444891b121e)) (q (w 0x169c211800903a6 0xb42e785d30006 0x8ac30041d39496 0x2a22128c52b0433) (w 0x242213ec0990652 0x10942ed86ed0846 0xbd67ca81d30006 0x2841d5c42311e5))))) (q (q (q (q (w 0x222421288a91f0a 0x244c48d8915122e 0x74e0e9800305ea 0x31dc2e98423154d) (w 0xc01686091792 0x84442341d383a6 0xf44b042f59106 0x226c10a8980807b)) (q (w 0x281430d887e87e3 0x19ac1a2836d0502 0x1ad42648861030e 0x265c45f84990142) (w 0x2984376898f12f2 0x1aac212862f0c42 0x108c0048a4b08d2 0x3d2c790436d8b4e))) (q (q (w 0x1bb44ce88bf0636 0x292c1b6842514be 0x74c62885d70b4e 0xc2118009005a) (w 0x314429688ce86db 0x108c00486b5109a 0x10be2d385d7122e 0x22a4282904b0ebd)) (q (w 0x12642178425123a 0x244c49089171236 0x108c004836d122a 0xb40e980030bae) (w 0xdb421185f486db 0xb40e9800318a2 0x261410488be86db 0x245c10488a8885f)))) (q (q (q (w 0x109421786ed08e3 0x74c2eb800306da 0x20420e9ca5d005a 0x10740e9436d8ee2) (w 0x387445c41d38006 0x14b6211800289bb 0x39822edc6d10549 0x34cc7b18e67011e)) (q (w 0x10142008dd51e16 0x1c8426a83db0bb6 0x169c04a8d950bbe 0x74c17886d10006) (w 0x2562968009005a 0x1014296cd371fc1 0xecc39a85671b2a 0xbc404a8a59054a))) (q (q (w 0xb40e986d10006 0x752001c003083a 0x23dc62840958336 0xe01681d30006) (w 0xb624c8dcf0b21 0x26820e9d0cf05e9 0x248217ac6ed0dde 0xbd448f85e18dd6)) (q (w 0x184e297885e8beb 0x17e230fcc611a59 0x18ec5db462f999e 0x1ad61d88c9a8d1f) (w 0x24a44988f231115 0x1a645f046b99256 0x28c466546998a46 0x78c4e08e888e03))))))) (q (q (q (q (q (q (w 0x1c8604c81e68e0b 0x11740c0854512ed 0x13f428d8515194e 0x305c2be815308de) (w 0x21f470c813d0fd2 0x1e6c4b4446f88da 0x386444e887d08de 0x8a411a823b1306)) (q (w 0x4202114c1f50482 0x24d2237cb05014e 0x1dc40f4818d083a 0x1a5c3c988250732) (w 0x1894316899b063a 0x25dc48382810c42 0x28f427e8e1908da 0x11bc42f8b050122))) (q (q (w 0x2a6c653473585ea 0x7640c689832062 0x10ec49a8f390bfa 0x1c2c391841d0886) (w 0x1fa47f98e850ad6 0x1334305864d08ba 0x386427c862309fa 0x5440a680330072)) (q (w 0x25dc6898d1f026e 0x363a3a0c2f508da 0x11b4256860b1ad2 0xc6c18680088ecb) (w 0x18b44cd8c35061e 0x13f430586510c4a 0x188c31082010742 0x252470c887d09f2)))) (q (q (q (w 0x5440a680330072 0x2c3b28d1f0e82 0x268a311c46d05ea 0x29f45a489830b5a) (w 0x108c42f89350a3e 0x24d2328c99b0652 0x29ec61a47418846 0x15f409b84930ca2)) (q (w 0x182c5bf86251b06 0x344c3f48b9912ee 0xbd47f987f51336 0x420425888e509fa) (w 0x11b462f845b0c46 0x7ec0eb889c8ca3 0x19c038865103ea 0x344c5cc86232102))) (q (q (w 0x1fa42368c5f0ad6 0x1d9621388bc8ca3 0x182c2368d830ca2 0x12bc31190810962) (w 0x360a328c6232102 0x4204258860b083e 0x11b431186511292 0xbd472d87348c47)) (q (w 0x11b469d8b05016a 0x3f4a328c00b0c46 0x3fcc2be813714f6 0x386442f86511292) (w 0x34ec05a80a7120e 0xbd43118b0508da 0x1cd65dc90808ca3 0xc741038273151d))))) (q (q (q (q (w 0x41bc4cd8983169a 0x151430585130362 0x217c4838d931c32 0x34ec05a80690ca2) (w 0x2ee439a813708de 0x2c1404887e90afa 0x11be2368623147a 0xc6c4f5878b1511)) (q (w 0x188e050831b1e96 0xe6441287711df1 0xc74328c7930d2e 0x25a4050885f1ab6) (w 0x18044c1479b88de 0x19423e7c4fd0a0a 0x16ec07446518142 0x103c4c1889d1346))) (q (q (w 0x137c74085fd1f8a 0x194418784490712 0x2843cd823b0f9e 0x1c2c72d846f12d2) (w 0x1d244cd8cd90c4a 0x3b72074c2f50772 0x1dc417e81e9055a 0x9dc4128365149a)) (q (w 0x1a5c740839904ea 0x2634187833b0f26 0x25a405088e712b2 0x7f444e427788de) (w 0x3a042fe8fc51306 0x9dc224838909be 0x1894385841d126a 0x3a40fa87cf19b2)))) (q (q (q (w 0x266c72d84211c32 0x25a417a83b90e92 0x42bc44e44df88de 0x217c10381f91306) (w 0x386407481f509be 0xbd466c86330842 0xfd438b40e99ab2 0x5f40bd8ed689bf)) (q (w 0xe740f181e70e6e 0xe4c55d417b8726 0x1d5c5b7817d872e 0x24d444e8a8502fe) (w 0xe4c3b887208fc3 0xca46d78c35104a 0x1f84117885f1ab6 0x189421384231c32))) (q (q (w 0x25a43a4870f1336 0x3a44a482f508de 0x33744d1480983ea 0x11743eb8a910f66) (w 0x117c234854509d6 0x27c44bb857d0af6 0x3a44a4846f12d2 0x26442081790e82)) (q (w 0x1622407c46f12d2 0x17c423b84c30abe 0x1fbc27584e91396 0x203c3b689b70fa6) (w 0x217c7f68e190132 0x8cc117821f1306 0x25a43768959131a 0x3a44a4815508de)))))) (q (q (q (q (q (w 0x108c3f0480f83ea 0x23160748949110f 0x3a0440787658eca 0xe6c1d9816502d2) (w 0xbd462a81f51012 0x13ac78687d682d3 0x260c22f85070632 0x89c2be885f1862)) (q (w 0x11bc4b4814b044a 0x20260fa80e91292 0x2a243c5c78b0871 0x19cc6fe830f101f) (w 0xe141cd860b1d02 0x266c3fa87491cee 0x202470c80a10c46 0x25a462a8169120e))) (q (q (w 0x3a44a482f508de 0x3054275416983ea 0x16ec513817a9013 0x1d1c00e417b873e) (w 0xfcc3a687d30fde 0x1c84508876d136e 0x24d200ec0990652 0x1f223a6cce5084a)) (q (w 0x199c2d985ad08fe 0x1a5c34a85f10be6 0x29a454b8a191606 0x1d343d487af0f62) (w 0x3a44a48959131a 0x14140a5857d08be 0x25245d7846f12d2 0x159c819474d81d2)))) (q (q (q (w 0xe1437348cf8bfa 0x266c474c7f50e92 0x313c46789830e9a 0x1c440b482f50296) (w 0x1ee4034830c8e9b 0x75c0ef811b05ce 0x1ee405280ea91ef 0x1fe247ec11102d6)) (q (w 0x14ec2f881d508aa 0x20c47e88f70b4e 0x30d4187832910be 0x231438386250c32) (w 0x188c004850502d2 0x11bc4b480e91292 0xbd41dd8e810736 0x386417a88e91336))) (q (q (w 0x1c2c38886e70e9a 0x15ec2be8ca50dce 0x1c2a22ac2f50e22 0x11541d981730716) (w 0x266a22ac16905ea 0xbd43c384351436 0x20ca462c46f12d2 0x16b444e897700fe)) (q (w 0x252419c5a70b76 0xf9c44e893500fe 0x20cc46283df07ea 0xecc1dd81631d02) (w 0x3a44a482f50736 0x5340a387b902d2 0xf9c3a0409588aa 0x217c1cf801c9067))))) (q (q (q (q (w 0x7542d38079118a 0x554473898d03b2 0x24419813702d2 0x38643a4899b0c46) (w 0x25423789690e9a 0x11540a681470f72 0x7617a80e91292 0x32f447bc07903ad)) (q (w 0xe24386863300a2 0x24d402b8977003a 0x51c3dc81370846 0x242828455029a) (w 0x25243a4899b0c46 0x25a43a68e1901d2 0x4b41b2826d08de 0xbd404a81691ca2))) (q (q (w 0x329c2d68976803b 0x386400e8179033a 0x51c3dc81370e9a 0x266c2828455029a) (w 0x25a417a80950e92 0xc845ca401d88de 0x380c0bd87f30cd2 0x25644c685bb118a)) (q (w 0x11bc4b4850511ce 0x1fc45288bce82f7 0x188c00488331c06 0x1d3470c87491336) (w 0x252404a846f12d2 0x3a021b2c2f501d2 0x584075832d0666 0x19a603c80a503ae)))) (q (q (q (w 0x217c04c83291421 0x16b44bb819d0cd2 0x227400e83650b4e 0x188c004883302f6) (w 0x1ee404a87491336 0x115409b8147029a 0x252417a846f12d2 0x1d3470c816901d2)) (q (w 0x2562118008803b 0x266c69686230fc2 0x17f43008ccf193e 0x1d3470c801d1306) (w 0xbd423789690e22 0x760b480e91292 0x28fc0bdc5c11959 0xa021b2c5fd0c02))) (q (q (w 0x318430d85cd110e 0x268c62a80e91292 0xbd43198621003a 0x11562348c711c32) (w 0x268c22a8c510ec9 0x380c4cd4669803a 0x136c5bd83db01fa 0x109422e893509aa)) (q (w 0x2634627853d0ace 0x2524237896911ce 0x5a41b2898301d2 0x27844bb85a705ea) (w 0x268c22a8c51113a 0x19bc76d40fd803a 0x13244cd8f93132a 0x38640c086230142)))))))) (q (q (q (q (w 0x2274334890701fa 0x11544f08c5112ee 0x252423789690b4e 0x268c1b2898301d2) (w 0x3f617a8169003a 0x11743408f010e51 0x1fd436f86dd1d02 0x10143f0445585ea)) (q (w 0x1c8c1c48e81082a 0x3a44a486698e52 0x744d18c5501fa 0x1a0479f474d85ea) (w 0x3f422a874d0ecb 0x268c62a8f091d02 0x19a23a6c2f5003a 0x1d34633860b0cee))) (q (q (w 0x3a0407e80e91292 0x744d18c551e12 0x42d42d1466985ea 0x26c44bb84930aa2) (w 0x1ea40698a690b5e 0xc6c74e889d126a 0x241c1ef8415080a 0x1d9428284270e52)) (q (w 0x117c23484551336 0x1d4c0a58c4f0afa 0x3c247408669117a 0x31541b2898301fa) (w 0x11bc4b4801d1346 0x5a4074894905ea 0x10546808a7c803b 0x3144740845519ea)))) (q (q (q (w 0x31542be84691e12 0x233c4c18215113a 0xbd40b4814b189e 0x3f60748949003a) (w 0xe6c3128c330865 0x10ce18d870b0e0e 0x1b9c1d9838b02e5 0xf9c4cd85050866)) (q (w 0x24d407e89a311d2 0x260c2138425120e 0x25a40a58c4f119e 0x3a44a482f508de) (w 0x316444e40fd82d2 0x8140fd898310be 0x7407e8e190412 0x187a00ec0e91292))) (q (q (w 0x26cc27540e98b86 0x38543e9856901fb 0x1c844cd876d0fea 0x13f442f809904fa) (w 0x3a42fe85f9046e 0xe8409e846f12d2 0xbd400e887d0402 0x7443e8201110e)) (q (w 0x1a9c7e9861282d3 0x266c544862d061e 0x5a448386230142 0x4f4237896905ea) (w 0x7443e82010742 0x2d3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,817138957293764683090524438599),(1,133605495619790),(3,36271648783038509220282407),(4,1425454),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,657604719695413264),(14,133051175551031),(15,2535548817783202240660741470543901),(16,720663361889706126),(20,127242025229758921382625287),(22,32342160285473544417697806),(23,132505111437510),(30,8265069192108703334433),(32,1139543212648267957),(43,309514329630138465305336471574),(44,1193221912967721508610925180425908607009390609),(59,12953460790),(67,76472122120488911333630093),(69,1121520016569073824),(70,515044717463179285298995609736),(71,279803768724178326555627741209),(74,1531950),(86,932325396946477086),(92,139104932528309),(93,932341339932188702),(94,1080969473349263407),(97,927837191354318991),(98,1139544310682984601),(101,111225787599529900205940815),(105,29319845686888028321480733),(116,133056008265885),(126,1504317729632018446),(129,34458075608697675058839575),(130,15570641031),(132,127242468005662085500534803),(134,8117414157133615882380),(135,139104933011691),(140,1085497818096672980),(142,1121530463943221474),(144,6678437513345541177480),(146,212523165492200682788326650029407069528578917757329434),(149,716156463526002742),(161,14462490561363849658374),(162,4612203982417885093917),(172,716158662817660982),(180,8929237504268106653727),(189,9335142496116747673801),(190,19647258443769185967489047),(194,117570471193471488694116358),(196,864778000343957537),(199,864776900026572833),(208,3579082724901046706193),(210,86441110935733452277014553),(214,837756402579759239),(215,981886983952629915),(216,123709286916303),(217,981886983818403975),(219,708174243850270131006313193504),(220,7600900817820719300686),(221,1441249191900184632),(222,1302574),(223,9298240005718076661856),(228,309519165923766780676683456544),(229,38883813485617791311710777597212483598),(233,711654512695713825),(238,1058470171474714794),(268,123709018071185),(276,599221315625425135269046878263),(295,4036862325767564787850139144829966806031745038),(296,123708548309137),(297,91819019944070),(298,94018043199622),(299,98416089710726),(300,124804368777350),(304,1008889889078911009),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,99515601338502),(312,23757471843),(315,22107364527489397352131483671488258625182770782239),(316,1324087979945549830),(318,279798327561762279809043578897),(320,95668787273862),(322,19647258425742143007178777),(324,1621361843598065703),(327,16616688727486171559200521059907477510),(338,16712106153),(348,10994520702001000833034),(349,2150183021712667094620374800023562),(352,136904835760332),(353,139104060145757),(357,837765199746654346),(358,1053944579064430763),(359,1053937981860438154),(361,102266997989527),(363,8855491084563197567006),(365,2312459641490674747247342876098591),(366,1062960574143217718),(369,18112759891526742782501742838389424141),(372,130304208887976),(376,1139547611231690973),(378,16644980791),(387,11879637135),(427,11585073225236054728730),(429,11289920813158069854226),(430,16644177936),(433,102266662445202),(434,139104463102112),(436,11807033183448947097632),(437,309519165923766794971609792538),(438,2973983),(440,1053911039865626678),(441,114859759342597481028821024),(443,517249969341432039186687935647780430217282),(444,128150416794022560659816468),(445,133606434980006),(454,8117288055237624733713),(465,8855491120847081283680),(466,1116998270905221177),(469,12549799982),(479,133606435258534),(480,136352328261784),(481,11806208971939372072977),(483,827016490425324027076103684110),(490,132505379938511),(493,136905372827856),(504,8855446047466539458593),(535,9150593953745940783137),(536,10551947467966604615705),(542,130307833077937),(544,1121530463943016647),(547,1121530460318736536),(553,10551785325185745502233),(560,179225227747334),(563,936862535436583047),(567,133054799429687),(568,1008893182312103969),(579,133606300934298),(583,1049431081818857606),(589,57491443542417847953778846112267059206),(590,20771479611373918284407259527203119136),(591,12175328519691929477130),(592,8117436675124839587857),(605,70730204160228680669446282),(611,2329486767356351424437063343924869841002446768916767563810),(612,264946977058585738679398121486),(622,8634058098081557733406),(623,14020088509750529499165),(648,711652314142883979),(649,1085484072322023622),(662,9335174031206992150696),(667,1080987069898670224),(668,1008923428546789520),(669,133055739748507),(671,95662813470735),(673,1522279351851835410),(678,950357939344203914),(686,7707909931336695836263705259753531),(688,106108173934607),(689,136349642924089),(690,12765583798204147130397),(708,297135835857880420980431011864),(716,121510733373638),(717,1008911880251637793),(738,1139544312226996437),(746,240188176272882659873069162527),(749,139104933011625),(752,16643940406),(753,12987016787981636993041),(755,98968060395688),(757,1253511),(758,132504641462417),(762,2031858),(767,1085491220019667089),(769,13356465095208189386826),(771,34458075586179676921987090),(773,16242262243),(774,123708548587665),(775,36271648728982117673140258),(776,711654513233231905),(781,13490135175),(785,34155069282441135797829663),(787,12987016787981637378080),(788,309519165923712737481087778833),(789,1621361843598065704),(791,9298280542513911308496),(804,896344759624742151614636867626),(808,2292169800922241342583818955259935),(817,123709018349725),(821,132504641470609),(822,307042076882487431396084695084),(828,16308756627),(831,1121528812594897041),(833,76171182140358783877128334),(835,626471413208890032881357258924),(839,136905372475561),(844,596758131924656327539518218446),(846,1008911879848984609),(856,940939013525403965817992208413),(858,136903493427381),(860,38884340952089902338576044580126580750),(869,104878927046553096636031055),(870,111234162421339913628229664),(871,7674566194725924208775),(877,66497856761726133561598091),(881,9298280541963685331113),(888,215512333041718),(890,9150679567226556186822),(896,11621863147636018077725),(897,1020099166546597742856454406176),(898,86445058993852977741291542),(909,56221655267120906954227848),(912,10551893412126692392977),(917,557128634464950065476003823750),(918,14351864145614343323654),(919,909820591338242102),(920,14499438098204019736582),(921,12952387614),(922,13892706442),(923,14315123789751604543522),(924,14942159955973048975366),(925,15089733908562725388294),(926,15089887040847405711394),(927,3023169),(928,133052651946042),(929,3547451),(930,896306371543924372040243961903),(931,14499591230488700059682),(932,16712081592),(933,3350793),(935,3514641),(936,3547409),(937,1302663),(938,1013431426891784399),(939,86742825904327642453377050),(940,3449113),(941,3547417),(942,129203219914782),(943,279803768576604378913216659487),(944,3416349),(945,1139547611231649980),(947,3023135),(951,3514655),(952,3547423),(953,279803768724178321057532600345),(954,14499591248083033849922),(955,3187015),(956,3186983),(957,3219811),(958,9150301215920327696438),(959,14647165200672710262850),(960,9150566911255912357917),(962,3350823),(963,616566981956874076480680198176),(964,3350827),(965,160949132097932087276167421966),(967,3481903),(969,34155991687194967395319822),(970,3186995),(971,130306826453197),(973,4908699685273573723696596567457823),(974,37781330205429361757511722),(975,32644945066126123295170586),(977,309504657079788838461712367642),(978,3350845),(979,711649014735487006),(985,3547457),(986,14942313105852063088706),(987,136905507086517),(989,1080944184179867760),(990,702641815480746012),(991,1116972981198831736),(992,15052993570294320398402),(993,1053922586415644778),(996,454634856505781752285016908601761049657410),(999,8928944770295549009999),(1001,3481935),(1002,3514703),(1004,1139539913039519931),(1005,8855419053355559501905),(1006,1090000867430719627),(1008,599219199820633730400519454751),(1009,12802603372845937917984),(1010,2842911),(1012,1720527),(1014,9298167906338033598497),(1018,16712106225),(1019,264946977058590268120166260767),(1021,11585118278274758623261),(1023,136902486646953),(1024,896308694488260742),(1028,1504246261308645390),(1029,279807093823562070999276314638),(1030,5801323809674264364125649811922976),(1031,160949132097932087276167487502),(1033,309519165923712734181814820878),(1035,115460734697624),(1039,1139544862318485724),(1040,9298276039463032750258),(1041,14094033031),(1043,1013430876665806993),(1044,1121529914053189806),(1045,995409880751382670),(1046,11806208973589243494429),(1047,720662262310920328),(1048,5534437603311664840718),(1051,37783212016548400826384464),(1052,34156139261156903793066016),(1053,1008911880251736097),(1056,10551893412126692425745),(1060,1562766664964194318),(1061,1058460275534078091),(1076,684627416971264024),(1090,133605831188693),(1097,1135039612953428137),(1099,195614173428586314130256011281),(1106,133605831123122),(1107,1139544311153000629),(1121,1121529913046376658),(1124,80273610948662),(1126,837749804301860922),(1128,864771402066083904),(1130,927821796849270862),(1132,981864992377716826),(1134,1008886590141939808),(1135,133605831098554),(1136,24181431311140196295327758),(1138,8634058125577939419334),(1140,1135044011537342675),(1142,9298244509318241714380),(1144,1135006073687965820),(1146,1418702609883824188),(1147,66496823744058005491163275),(1151,5903674262249538740366),(1152,136905506963669),(1153,1085495067505270953),(1154,1053962173532463308),(1157,1094495670428213395),(1185,5800996955117583566308168236785678),(1235,16309248198),(1236,8264925050529462878257),(1237,13429788191944845393964),(1238,2676407964343780667517497733288232014229774350),(1239,87421308977176),(1240,12322934001327489499206),(1242,11142049619144025038865),(1243,3383583),(1244,2629919),(1245,1135030266232520905),(1246,96718234826095207838384153),(1247,1292568831210160160),(1248,10551947470165694996502),(1249,1292568830941724704),(1250,8264979067335235330075),(1251,133606435258566),(1252,3383599),(1253,12986944725439260139551),(1254,1292586425275514912),(1255,1589788262728384526),(1256,3383611),(1257,8855148803293056737310),(1258,990912324880752787),(1259,539769061058762446553242501160),(1260,19647258394225192691040270),(1261,24181431293125797785845777),(1262,133605428519114),(1263,13960339591),(1264,139103053766856),(1265,116562259992721),(1266,71334740879533037279838348),(1267,133605830647955),(1268,37783396411922745173442592),(1269,11806425149669892284448),(1270,14206428078128464511811598),(1271,1017930077709910150),(1272,10551947470165694996494),(1273,86441775180659589822799886),(1274,11142315338119512449038),(1275,8265123235304366096417),(1276,1094477525801844870),(1277,282280554095039643588122443794),(1278,11806479192865622130736),(1279,9298276039463032791218),(1280,14027399318),(1281,133605495578802),(1282,10551974489564368805902),(1283,102266997989522),(1284,2629947),(1285,309514328670813196232205615135),(1286,1139543212648366288),(1287,1139547611231568050),(1288,19647258394216945615552526),(1289,3121505),(1290,720663361822556296),(1291,6973580914923319853086),(1292,3514721),(1294,1445708812874547232),(1295,5111761502069282085085689812615227),(1296,132506252288160),(1297,24181431311148993462222862),(1299,1292586425543950368),(1300,3121473),(1301,707150362641645626),(1302,3383643),(1303,2892123),(1305,3416379),(1306,2580767),(1307,114912455286937),(1308,1134987379708313724),(1309,139103322103968),(1310,13960339658),(1311,139103322218696),(1312,123709286899872),(1313,19647110820272602746191886),(1314,8301989711202151415872),(1315,15168036999),(1316,2028404386284037923462673126735878),(1317,16644685902),(1318,3547439),(1319,115462009725075),(1320,3416445),(1321,1117015865775882297),(1322,14315123807345938333762),(1323,16644292638),(1324,139104933011640),(1325,10670784566),(1326,16644571200),(1328,16644833376),(1329,1139547611231699122),(1330,133606502391978),(1331,19647258394225192422604814),(1332,3383631),(1333,2892111),(1334,3416411),(1335,114363102470286),(1336,139104933011688),(1337,2744607),(1338,1080959577744744497),(1339,1139543210634641553),(1340,132504440135849),(1342,76473745650166570851860680),(1343,62871780463815627174445190),(1344,990912328639307915),(1345,1134992872366907451),(1347,981899631557959818),(1348,19647110820264355939139598),(1349,8966171576498749276361),(1350,66196252509633430609363084),(1351,14508844000472858901004302),(1353,14295441555),(1354,132505111175335),(1355,3481969),(1356,76473524289237686672859340),(1357,1135030266030686301),(1358,129206173802669),(1359,1135039063399211180),(1360,1080987070167130256),(1361,3383659),(1362,114363101986951),(1364,6494024117452704669832),(1365,2974049),(1366,120410819051670),(1367,7084382987553988771984),(1368,37783211921949166198521888),(1370,7674750867052342616200),(1372,1855518784631537696),(1374,1135043461982617789),(1375,2028404384168011861222355525255174),(1376,2170465435547780508135207559380998),(1378,11142315338119445266446),(1379,3121521),(1380,936862532081139847),(1381,8265127720761850642528),(1382,132506252443855),(1383,15569838119),(1384,12802549347244810297376),(1385,19647258443765338347929626),(1386,9150639005139001606187),(1387,103916332540050),(1388,309519165923766777377276010522),(1389,129207784136843),(1390,1058466322848465038),(1391,8264857500385557954656),(1392,129207784038539),(1393,96718529974000387191210001),(1394,1139543212648317098),(1395,3481963),(1396,139104060407989),(1397,109411771653779054783848495),(1398,3416427),(1399,123617277192009961460531234),(1400,139102985756733),(1401,132506990485670),(1402,1139547609218121885),(1403,136355885326525),(1404,1080943079768596527),(1405,14020088508102268911676),(1406,8892195436922919960721),(1407,13893181590),(1408,133605361270938),(1409,13577366650333239574576),(1410,13893189774),(1411,114363102093451),(1412,116562125750471),(1413,123709890977992),(1414,7084252354570109820987),(1415,132506990420137),(1416,120410617782426),(1417,128108205932745),(1418,1013430876666159254),(1419,121510196510920),(1420,1135044011537268948),(1421,123709018071191),(1422,123709823377559),(1423,264948790484262719457119920175),(1424,16710967353),(1425,4612172457219889520669),(1426,1080987619922919581),(1427,58337054090517623562469515),(1428,1013424825862111377),(1429,132506252378321),(1430,15101173920),(1431,139104060407869),(1432,932353984919879819),(1433,3023201),(1434,16309248150),(1435,15385147569556775731260),(1436,136905507086549),(1437,309519165813032273038830600224),(1438,1058466322915647686),(1439,1013430326775750810),(1440,648548036309671951),(1441,309519165923789313519502458912),(1442,8154384215269987958920),(1443,3579078226246335963158),(1444,27808651491856696322809878),(1445,309504657042854804172140847118),(1446,14027399334),(1447,76473561092630749182853276),(1448,8634067138824709456076),(1449,11806479192865420607517),(1450,16309199055),(1451,9298244509318241820880),(1452,9003002016999626956948),(1454,13356005721448725102666),(1455,109412682498185),(1456,136902553567369),(1457,136905372598448),(1458,7084252339176946802713),(1459,9298086840439994327101),(1460,32342381650910976496230442),(1461,29319698112917294823981070),(1462,104576695564619044209549341),(1463,10551803340134145040406),(1464,7785453852792479875210),(1465,279806791223248854758038175773),(1466,515043509127709532471063355532),(1467,37782916796570231252451357),(1468,12765709902292852490266),(1470,900821639964467334),(1471,15571108047),(1472,1139539913509396685),(1473,936862535235395729),(1475,1139543212648112304),(1476,27808651491859996669722653),(1477,29319698112943136233275424),(1478,29319698112917294823981078),(1479,13577312604388730871887),(1480,61057026490673648194666635),(1481,12987052816778052313120),(1483,27808651491857247890653210),(1484,121510196502728),(1485,55616491349509745386070151),(1486,1022612225890252600466699935773),(1487,299615645240530850851462701088),(1488,123708548259985),(1489,321263112565330333312722423503567937839244),(1490,133605361311945),(1491,1139547611231781084),(1492,1720455),(1493,113812741693515),(1494,9150666048725119484038),(1496,94904624852840169098043423),(1497,1508768004824694864),(1498,34156139369260888915304480),(1500,1171591),(1501,76171477315286114105671726),(1502,111225344855148633803726895),(1503,1562802403186180128),(1504,9003002017000365203609),(1506,76171514208777561670287505),(1507,130307229122760),(1509,16711958697),(1510,12507189738243388162054),(1512,1058466873409683661),(1513,136349642842136),(1514,9298276039463033012434),(1516,29319845686895725909377038),(1518,3514715),(1519,986403780672577675),(1520,8707921672962785788108),(1521,139104932995265),(1522,129758144512075),(1523,1032515441575152628765896966170),(1524,123709286867144),(1525,1504245711217287182),(1526,13288415271),(1527,7047012391),(1528,24181431311140196295327761),(1529,34155069322960886986653713),(1530,9298280541963685699792),(1531,133605764063437),(1532,121510263660744),(1533,53199119357155448965939336),(1534,4612208486017445355549),(1535,309519165923766794971811274812),(1536,133604555956371),(1537,7121168378859754864656),(1538,27808651527870649867649046),(1539,132505111232621),(1540,29319845682366284873023505),(1542,1292568831210225696),(1543,1139544860908806301),(1544,9298240006267967611082),(1545,827030387353655325477812035598),(1546,581655),(1547,1695891),(1548,8892199941622528737425),(1549,136904768299161),(1550,981843547941068854),(1551,1117024664621293736),(1552,1878069771875745852),(1553,13577366650333239771216),(1554,1080981022584717456),(1555,120960977551387),(1556,1022604971449958754996294475818),(1557,9335174027361318961352),(1558,1228883),(1559,16711065657),(1562,34155991687204313848217632),(1563,8855364983771751915550),(1564,12765709898993713274909),(1565,1139540462124204220),(1566,544757697290793403921059741836),(1567,8966180598540001484974),(1568,680007),(1570,309519165923762284772831928334),(1571,1062978719844114637),(1572,8043645193034236903457),(1573,12323893258702270578760),(1575,14094164121),(1576,139103053611165),(1578,16711491737),(1579,2744641),(1580,123705595469969),(1581,8597011493599558443158),(1582,11806353092076122865689),(1583,133055538430150),(1584,16242131145),(1585,16175087817),(1586,1558361475721682970),(1587,16711958729),(1588,1646742),(1590,1085495067505336465),(1591,136904365957321),(1592,13288857753),(1593,9298276039463636992210),(1594,133606502392010),(1595,139104530219221),(1596,15570903206),(1597,1085496717980950733),(1598,97318457368710),(1599,869298643206905995),(1600,127558516850856),(1601,62871706699349633019265160),(1602,8265069165717538734161),(1605,37783211944482009621430304),(1607,136904365695145),(1608,309519165923766788373600247825),(1609,851282595832750218),(1610,139103053766855),(1611,1094503916765421707),(1612,1058466873409265803),(1614,15168250022),(1615,1135044011537080521),(1616,8966180598542350631118),(1618,1228935),(1619,29319845686869884500394006),(1620,1058459725174284427),(1621,1089990970819879113),(1622,133055538405577),(1623,9298240006262598221958),(1624,1116991675178483832),(1625,120960977158219),(1626,64079857652130375701569672),(1627,123709823811791),(1628,1135044011537268937),(1629,995415927863967901),(1630,121510733349021),(1631,1139544862318362829),(1632,136905507037385),(1633,134704336044232),(1634,136904768766126),(1635,1085496717980852429),(1636,132505379938449),(1638,1135044011537268957),(1639,1135044011537342685),(1640,1135044011537342665),(1641,940931153109499728499986358304),(1642,116009685147786),(1643,1139539913106604205),(1644,136904768495769),(1645,136905372745902),(1646,11806479192865622130720),(1647,1819520227202367528),(1648,12765628834200420999194),(1650,11806479192865622065184),(1651,101716503879814),(1654,1121523865732325550),(1655,4564002723181297032928555589623839),(1656,1135041812513849533),(1657,1139540462862180509),(1658,1139539913106366621),(1659,1139547611097555113),(1661,309514329630138468605683433504),(1662,616531922665428433212449357856),(1663,133606435012778),(1664,1139531665762648237),(1665,1121529913650512046),(1666,616566981956874076480680189984),(1667,73450582456301171074187318),(1669,13355924648408021327914),(1670,986399382491603098),(1671,869293696008462390),(1672,12765561280206480253002),(1674,114363102224523),(1675,129206643695786),(1677,123616834470152191827386402),(1680,37783211917454912755327005),(1681,123615100291544634567647238),(1682,11806479192865420779552),(1683,117269494144196338226946082),(1684,37781330205425513064038426),(1685,122407096840658888262115334),(1686,123709890822301),(1687,123709018407069),(1689,98967590600758),(1690,128103306305670),(1691,124806650757288),(1692,5111523776171343925250159546908719),(1693,932356186829086859),(1694,139102986346675),(1695,120960977551507),(1696,127558516859049),(1697,1589821252104241226),(1698,29319845736440270149992480),(1699,98967590600871),(1700,62871485144761566481203340),(1701,869298643206905910),(1702,70427603630808318149271692),(1703,139102986313901),(1704,932325396946477110),(1706,5866708692315268587574),(1707,544755278406032920444406988938),(1708,1581102),(1709,8929151952371149840465),(1710,869296444452053046),(1711,10551947455322220896270),(1712,1008893188419747873),(1713,9150566931049000927325),(1714,1139531116342476954),(1715,16309248135),(1716,13288923274),(1717,8265082710607321956496),(1718,98416425255046),(1719,986403230916870298),(1720,133605831123130),(1721,1094498968359354514),(1722,14020088509751536091181),(1723,133605831172274),(1724,133605831172277),(1725,16616688737389691836617105506075492358),(1726,1094498968963334290),(1727,579422437386256546727319494803),(1728,981872140075745370),(1729,124258102919302),(1730,8043645190835213647905),(1731,11806208973588706598929),(1733,76171182131344440615600298),(1734,106115288629401),(1735,15168299174),(1736,14228750535),(1737,124258706899078),(1739,8855274904080005603375),(1740,1695894),(1741,15570952358),(1742,1012654900665982928595003260938),(1743,15167774855),(1744,136905372745894),(1745,11585118260682304167978),(1746,1013431426220679325),(1747,1013431426086076573),(1748,9298212923638247186507),(1749,129207784546474),(1750,927828394320977935),(1751,13577312602188029632529),(1753,8264843975289668640829),(1754,990912328102273181),(1755,134156727894235),(1756,12987070831177165439005),(1757,160949132097932079029763121166),(1758,1085496717980573866),(1759,10403102867),(1760,12322934001327489499150),(1761,7600923311624432263215),(1763,1121530461661241528),(1764,7600923336362504347663),(1765,1053944571010342955),(1766,837768498281513018),(1768,810742502202261534),(1769,1661872248267030542),(1770,864790096045736000),(1771,9298244509318241452204),(1772,7416311777694326096007),(1773,1080977169931051089),(1776,1085495068646342832),(1777,8265123232005697019962),(1779,1139543212648366256),(1780,34458075586179676921987099),(1781,12322906976431257542726),(1782,12322906976431257542670),(1783,8634062630277010899082),(1784,9298172442926768193692),(1785,1139547611231781052),(1786,9335151511563211866284),(1788,115459325362322),(1789,123709286916241),(1790,136905372827824),(1791,990912328102027403),(1792,1058466873409249419),(1793,12987016787981905813536),(1794,1094498969366208720),(1795,7416311777694326096017),(1796,7416460396482029322385),(1797,123709018349713),(1798,1135039612953829577),(1799,15638225106),(1800,7490215850328657715346),(1801,1139547610761617589),(1802,132506252443860),(1803,10604142622),(1804,16241639454),(1805,1139547610761887925),(1807,12765628834750780792858),(1808,11585037196439035723823),(1809,990912328639144093),(1810,1139544860908757149),(1811,136905574211819),(1812,86441553765684210439553055),(1813,13355929156955920621615),(1814,9298140884736309698590),(1815,1121529913650045097),(1816,7121294485151041167390),(1817,127558516957352),(1820,8892344068353730928655),(1821,9187347845151808798750),(1822,129203220398110),(1823,1058466323049701515),(1824,37783101309053563100954672),(1826,139104932765880),(1827,1080977166776803382),(1828,129758144315435),(1829,136903225057464),(1830,9298240006267967250602),(1831,8855148803289835233310),(1832,6789217058629136621704),(1833,927828388281180175),(1834,5829869268256850755614),(1835,15200680128819680116784),(1836,86869069873182),(1837,16711688361),(1838,9187577554575019221164),(1840,810742502202212376),(1841,1053941280395296874),(1843,927840490828922958),(1844,1008905284121591904),(1845,136905372401833),(1846,139103322046624),(1847,1139547608614240440),(1849,981870484633411611),(1850,86446239585456102966550542),(1851,1121528813534429352),(1852,12953460851),(1854,1139547611231748280),(1855,8265123242997524987979),(1856,133052987965608),(1857,1121528813534380079),(1858,121509726716039),(1859,711654509138894875),(1861,1008893188151312417),(1862,225322920576877649162462814225),(1864,240187872860692005465337618449),(1865,309519165923789313520307920956),(1866,133605361328329),(1867,279803768724178316658479456278),(1869,115460734533766),(1870,11806425149670160719904),(1871,11806208974138932191257),(1872,9187311814154826997899),(1873,23878056036510077672480790),(1874,41875225666782005104206695762565955729),(1875,19647110815760756311769105),(1876,8855301948225745174700),(1877,102266662445195),(1878,4868293345967603203088656224075916),(1879,123709018071193),(1880,8744693534779314937998),(1881,5801308950768048777645503533146144),(1882,123315045737123898500644930),(1883,1058470171944280203),(1886,106390084321065885076029457),(1887,21763284487978060213207046),(1888,1044959370243588263),(1889,123708950970513),(1890,123705796829329),(1891,7708172341677700124820318760296474),(1892,1121529914053107921),(1895,136905506693301),(1896,123709286514833),(1897,117570471175457090184601610),(1898,792729752825872427),(1900,1441249191900184608),(1903,1139544311153205436),(1904,13578425000094364835885),(1905,1139543212648169648),(1907,1292559484488859662),(1910,129206173704365),(1911,15385071005063971299375),(1912,1139534415615631505),(1913,123709823328401),(1914,66497856833787026402869393),(1915,9298276025712023183453),(1916,10551893420373096783894),(1917,14020088509750865256508),(1919,1121529913650340019),(1920,136905372442797),(1921,136904834940982),(1923,66800715464475091397607563),(1924,139104932503705),(1930,1062978719373934731),(1931,279807093454708262015361998880),(1932,104576695564622343550132250),(1933,9298140877039728304144),(1935,8855419025868774957083),(1938,309517351944682983435171766286),(1939,118479157797546218477649944),(1941,16644276252),(1942,66497856833787026402918545),(1943,792357796324418850233786949664),(1944,20771215915288153484462613428554760226),(1945,8928926761944420720733),(1946,134702188298408),(1948,981886983952621703),(1949,8707655931444491026493),(1950,837719562094108699),(1952,66498483964537087903039633),(1953,76472675437228434505547921),(1954,66196547657538609962229900),(1955,55617266144289887205113992),(1956,76472675473257231524511897),(1957,23878388113937700028153887),(1959,62870046285209169762017416),(1961,136905506594969),(1963,8855491110951476633678),(1966,7859141725703172726920),(1967,810742502202245148),(1968,136905573605529),(1969,1080962878159519856),(1971,9298212975316300472413),(1972,41875144472763757057525538908229812372),(1973,1058470171474722986),(1974,1945623766286172220),(1975,616566986052623280678301663376),(1976,1121529913448792245),(1978,8043645193034236928064),(1979,1139547611097333965),(1982,13614206068893428342816),(1983,98967926169768),(1984,128105185681579),(1985,6862891410292029530143),(1986,32342344752912628957028366),(1988,34156102417216046910119953),(1989,8892353066758370107560),(1991,1116991675178483767),(1992,869293696008462448),(1993,3579078221848289452046),(1994,16644784218),(1995,9335174025712588300477),(1997,9335169500120178032760),(1998,9150666048726998777990),(2000,6369300612288459074867893543829551),(2001,8855491099955487432747),(2002,16913465468),(2004,41875550106091177529371455989481717774),(2005,10551974491763392094230),(2006,15771877406),(2007,136349105971216),(2008,136351924568119),(2009,16644522042),(2010,8855148809893817745441),(2011,8670956114573656211590),(2012,8855301930079440609313),(2013,864774697848676383),(2014,711652310518341665),(2015,16644964464),(2016,981883686357368922),(2017,711654513232846881),(2018,869295894763380881),(2019,9150566947541339070491),(2022,9298275991627162722397),(2023,9298086840441269624910),(2025,2398328957001978265617),(2027,9298240005716868702286),(2028,940910601039015841510602686524),(2029,465519862336850895076083253388),(2030,9298140900131283918875),(2031,8043649714780571410522),(2034,8892384605701469118609),(2036,708167595791243854139286085654),(2038,8929151952371149709393),(2039,9298212957725321977899),(2040,7121285486749087408273),(2042,1058470170803527819),(2043,5801308950768048777592174132060182),(2045,66498041368780108440174737),(2047,1135039612953567401),(2048,7600743167640612773912),(2049,58337459990950886725853323),(2050,8043618171433854951451),(2052,86446239585456102966550550),(2053,7121285486749087408281),(2055,435805674616520401644369838214),(2056,9150512881256066572303),(2057,12322861933837510909966),(2058,594281947880267333963476230187),(2060,8043618171438351753274),(2061,981871590654828571),(2063,9297870667660967288857),(2064,8264843959342521901081),(2065,67706967192906584519057504),(2066,37783101309046414865981457),(2067,4868357726708106529163214493966366),(2070,11584825526706189361181),(2071,11585118260681968443421),(2075,9298276039463033086162),(2078,864778000075071521),(2080,7084387477404552478753),(2082,114852565058373787260248124),(2083,100949475383920686996774982),(2084,56825306493165181198278795),(2085,36574175408367542557073440),(2086,55616380669045303061651592),(2087,139104530112690),(2088,56825306493165181198278796),(2089,8265069192108837552161),(2090,1139531116342124698),(2091,58034269170230913495998497),(2092,62871558931738411075223692),(2094,74962367019223544285446278),(2096,7084401006901038776476),(2098,856725236946700783730016108570),(2099,1085496716705276043),(2100,47153494035810483368894497),(2104,936862535571259531),(2105,16309198998),(2106,1094498418536603798),(2107,986399382424469655),(2108,8634067138824709456011),(2109,7859263322892843270280),(2110,623997044361407779714067169424),(2111,990912328303599755),(2112,13892665478),(2114,8117553796213143863435),(2115,1013430326843285711),(2117,13355924648406880313391),(2119,702645114417717281),(2120,15101198369),(2122,7637672709877644050571),(2124,115462211027079),(2126,133605361352908),(2127,75264192123261402676166688),(2128,111230030769521959713120310),(2130,9298280541963685740718),(2131,123709823795359),(2132,123709823377561),(2133,9187564040476662694040),(2134,9335174031209676415128),(2135,123708481208477),(2136,14832804047),(2137,124258706776198),(2139,1661864000654606384),(2140,1094498419342008529),(2141,1414215499172503602),(2143,5111761487557965824537955056091168),(2144,121510330359961),(2145,64078972100324597892792456),(2146,76473450479738995181469900),(2152,12765561280206010277919),(2153,9297807599670978142223),(2154,27808651527885493341773846),(2161,16644915306),(2162,37782879758955350617096239),(2168,8265069192107898028065),(2174,8634085138376321482785),(2181,309517351981630540618521722909),(2187,309517351981630540618521763869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b742c28f311345 0x11742f889cb0fea 0x1a9c74f84d709fa 0x1ea43f7866b1bfa) (w 0x26dc316830f062a 0x3be44cd8a8910be 0x263431180a11fa6 0x25a417a88e712b2)) (q (w 0x8041d0813d08de 0x5a44c1801d10fa 0x3540868df88717 0xc343f0841901ba) (w 0x19cc327827b0846 0x1b842b4860b077a 0x1d242b690ab0dba 0x1a9c26b845d0fea))) (q (q (w 0x18b42f683391bfa 0x21f4100842b05ea 0x38641c58009003a 0xfc091815a81bb) (w 0x1f043a58d1b0e76 0x27404f85810b0a 0x1d6450c8a051396 0x1ea43d687b1136e)) (q (w 0x141410083a1027a 0x16143e0427b864e 0x3ec55f44338b02 0x57404e809f06ea) (w 0x1fe43b8875b140a 0x57609e8b8d0be6 0x346c1bac3e10e81 0x1ed41418cde88ab)))) (q (q (q (w 0x16042c28283877a 0x380c4e583850996 0x286438787070d2a 0x1ebc3d88625152e) (w 0x8042158439186a 0x115474f46138a0a 0x24473827b0866 0x5a44c186130716)) (q (w 0x25a400e887d0742 0x256417a86ed08de 0x13145c7427b931a 0x1fcc5348a971896) (w 0x312a22ac5050fde 0x380c26184cb1766 0x1f1c403862b08aa 0xdd474f44558a0a))) (q (q (w 0x115468d838b0012 0x184c4738201064e 0xe840b489831336 0x11bc4b4801d10fa) (w 0x26344ac82f50dda 0xfc07d815a86eb 0x78c04e809f0e76 0x1eb44db8759140a)) (q (w 0x11543a583750f52 0x4f4473858504f6 0x260c30983270402 0x7443e83a102d2) (w 0xbd4376846f12d2 0xfe4cd898d12b2 0x5743fc87b31d3d 0xc84193803f0be6))))) (q (q (q (q (w 0x3744cd85050c26 0x239c4ac898d0192 0x11bc4b486ed05ea 0x7443e82010742) (w 0xfe70c81691306 0x1ffc06ec3850779 0x13ac22f87f50e92 0x1c844cd876d0fa6)) (q (w 0x217c7f6809904fa 0x260c1c58009007e 0x10ac1d0820102d2 0x4f4237896905ea) (w 0xfe00e887d1c32 0x16b44bb88e90b39 0x404c2f884930b4e 0xbd423789690a0e))) (q (q (w 0x13f407e40fb9346 0x3ec4c1862f11d2 0x1db44db87d30fde 0xbd404c81ff03ce) (w 0x21f409e846f12d2 0x107c73b40fb803a 0x1ad474086730c16 0x19ac6fe852708ba)) (q (w 0x3ec42f834718da 0xbd43168be30d1e 0x3f612085fc81f7 0x333458c845b0a62) (w 0x27c5e6415b993e 0x1654275854300b6 0x1db453687d30b26 0x3dc22f84530ed2)))) (q (q (q (w 0x25dc0a985770302 0x169c5858e850ace 0x156459485fd113a 0x14c422e8241164a) (w 0x11bc4b488e712b2 0x252407d801d10fa 0x16e27e8e19007e 0x20aec5611291)) (q (w 0x1dfc3ba87cb0f8a 0x17cc2d985ad0b0a 0x32c27584e91c06 0x26dc54b87d30fde) (w 0x610181e70eda 0x5a611a8f330451 0x14944c1815d0001 0x56c312805b097e))) (q (q (w 0x25644c684fd193e 0x21f409e846f12d2 0x386407d899b003a 0xfc4a482f510be) (w 0x353465c40019346 0x107c4a4405b96ea 0x260c2dd877282b7 0x9ee041889d1c16)) (q (w 0x1ad43858cf10891 0x16c13d8e810762 0x7443e846f12d2 0xbd472d80fb1336) (w 0x80c496405b9346 0x194413b841d1c16 0x3a041d8870f0c4a 0x21f402d830f0676)))))) (q (q (q (q (q (w 0x1f3c17a8e5b003a 0x11bc4b480fb1336 0x16c0ad800880b7 0x260a02dc94910be) (w 0x402d824102d2 0x252407d899b1346 0x642f8e19007e 0x54c3e2801908c1)) (q (w 0x16142be8d3f0eea 0x13a42f9845f0926 0x26dc3e987ef09d6 0x241c0508ef90eda) (w 0x16d42828977083e 0x22742d385b90b5e 0x90411a82291306 0x25a44ac898d03ea))) (q (q (w 0x7443e813d08de 0xfc4a480fb1336 0x190c4d5405b9c32 0xc5c189862b171e) (w 0x9c6ac8ea313da 0x201440a87c508c2 0x16042c287b50eea 0x13a470185f30986)) (q (w 0x2a5c3e987ef09d6 0x2814101876d136e 0xd943e7815d1306 0x2634000871100b6) (w 0x11bc4b486ed12b2 0x266c00e887d027a 0x386401f894901f6 0xfc0ad400190be)))) (q (q (q (w 0x1e6c5f68ea2804f 0x117c0138907063a 0x79c3b687d309d6 0x32404c850903fe) (w 0x252407d899b0002 0x4f42378969007e 0x600e887d1c32 0x1f140ca8cb31895)) (q (w 0x16b43ba889d12ee 0x16142d385bb0b6e 0x1fe42f98e030b02 0x7443e8959131a) (w 0x11bc4b485050002 0x21f44de81bc804f 0x252201fc001003a 0x1ecc01f805b8842))) (q (q (w 0x1c3a013c001004e 0x16042c28e1b0506 0x2ef42f9865d0996 0x169c54b8a190c4a) (w 0x23c3d787b1186a 0x25241d089bd0636 0x263421389070842 0x7443e86ed12b2)) (q (w 0x11bc4b485050002 0x9e01389a305ea 0x11bc4b4809b0379 0x30444ca403f8002) (w 0x18542738deb0926 0x159c4bb857708be 0x17f46fd8ccd1616 0x9441b287cf0c02))))) (q (q (q (q (w 0x260c01f885f0456 0x11bc4b482f5004e 0x241a013c68d0002 0x10842138949137a) (w 0x9c3eb87b3007f 0x9e000801d10fa 0x23e24c82b31445 0x356c28282191305)) (q (w 0x13aa07dc96909fa 0x29a461a82ff17de 0x1ea41d0831b1392 0x109c01f8949120e) (w 0x21f44b480270842 0x11bc00080fb003a 0x227407485fc804f 0x7d410d820d1306))) (q (q (w 0x7443e802700b6 0x23a42d040278002 0x16ec4bb889d032a 0x268c68285a70b5a) (w 0x33dc3058bca807f 0x21f410d803f00b7 0x25242128935003a 0x4013899b0842)) (q (w 0xef43a440fb85ea 0xfc07d87070dbe 0x10944a489350436 0x400e887d0842) (w 0xbd4013899b0c5a 0xef414e8de0807f 0x3ee1c28be30dba 0x3ec4748ccf214d)))) (q (q (q (w 0xfc4c187f50e92 0x4013899b0c5a 0x13aa00ec2f5003a 0x3372013c2ff159e) (w 0x30d201fc9f11372 0x1c1c07dc39b0c4a 0x26e40f2415b8e16 0x5a605384f882bb)) (q (w 0x1a52114c80903cd 0x1fbc40c85f10996 0x18e466142358a16 0x13aa13bc70f0e16) (w 0x16ac2f8427b8142 0x143c067427d89fe 0xbd626685308507 0x1cea189c17f03c9))) (q (q (w 0x3b9c0f343178272 0x3be428289cc86cb 0x6e00d828e86eb 0x17401182871af5) (w 0x79417f82fd01fe 0xdbc3b88a4d03ce 0x8c02e873a851f 0x79417f82fd01fe)) (q (w 0x2844db89c91df2 0x114e36e87f48717 0x11561ed82ef16c5 0x2e7a262c6731bf9) (w 0xa4430744cba096 0x10e414784368523 0x7448f428f8f66 0x1566500845c803b))))))) (q (q (q (q (q (q (w 0x3d3a2dac5d70bf9 0x64c0eb45b9814e 0x9b431f460f80f2 0x17cc53584ea8c27) (w 0xc744da461f8a0a 0x12ee25d84fa8c5f 0x19460d481171bdd 0x2342334c6cb16d9)) (q (w 0x1c9a347c151029e 0x1ad636f870b0702 0x12da365c7e50b2d 0x9bc34346e7899e) (w 0x37f2223c3bd088e 0xc0e30586590606 0x209a1d2c5630749 0x8dc2fe45638456))) (q (q (w 0x94473646878bae 0x339c72547418456 0x122c2428621084e 0x7cc21380c08e97) (w 0x175c11185fc8e9b 0x19ec3378b508eb3 0x1d9659583da8eb7 0x306a3bfc67d19e5)) (q (w 0x29c402d479b8c76 0x1b2c4f8405b8c76 0x114c3b247ad831a 0x17e427e84e88ecb) (w 0x13243b685a70fa6 0x17c23dcc49903ca 0xf0c3d88a190586 0x2584878832f11f6)))) (q (q (q (w 0x1d946fe84fd10aa 0x19f422a867f1e02 0x16c229893d1cce 0x1d241cd87f50dbe) (w 0x19ec637845c8587 0xf5422a83db1a6e 0x114c02d86df0586 0x278439342c38fea)) (q (w 0x1f2e51a83cc8f8f 0x1c1680487051255 0x2f823e7c66f1875 0x17c23f0c653099a) (w 0x80414247e58b4e 0x201e1948694850b 0x42ba40ac5b117cd 0x16b42f748339442))) (q (q (w 0x21f624c81a090bf 0x75a443c6310d4d 0x378c35c489d824e 0x22f630a87068d73) (w 0x293421c839105f5 0xe4c3c548c58f66 0x9b4137834a8f17 0x233e1d88f708697)) (q (w 0x37638380dd0e1d 0xa4c241855f05c5 0x1e4c34a85f1019a 0x143c11a82830bc6) (w 0x20643c88a190e9e 0x33618e82ff1392 0x28fa11ac5ad1c05 0x37d2141cef31742))))) (q (q (q (q (w 0x20ca149c26f0dbe 0xc1c27c42e38466 0x1aec1ec85a0860f 0x178e850890e8907) (w 0x365a35dcb0b0bf9 0x1d3e17f8301202a 0x2c2a3c9c629121d 0x38442d048e78a52)) (q (w 0x13f42fc48fb8b3a 0x29a45f5872091fb 0x5b40274907936e 0x13e414b80d70056) (w 0x180438784910c42 0x20b2015c63308ca 0x10147b1404f83f6 0x66c3dd40d78802))) (q (q (w 0x16c444c416d832e 0x409c460482d9332 0x25d40c689329213 0x24d67dd8940923f) (w 0x40ba4a4c31b05f5 0xf8468d4959946a 0x1cfe39f8bbc92d3 0x195639482e70ca9)) (q (w 0x6345a48bab194d 0x260e11c85b492ef 0x1a520aec15d086d 0x1334641498d9ba6) (w 0x266e08989d4932b 0x381a39fc73f1d39 0x2c9429849a1845e 0x26ae1d08dba9347)))) (q (q (q (w 0x1f3a31bc6370921 0x127a4d9cee3170e 0x278c537449f8a02 0x26d605084ec8a03) (w 0x3d24e6c097151d 0x37044b649d58476 0x26fc42049ed930e 0x26b44ba49bf8652)) (q (w 0x22d41008934935b 0x340249ad03d10ee 0x40022e9c5d3080a 0x15a42ab4a1b8436) (w 0x20de61b88369443 0x28964cf831b1299 0x1c2a518cdc312cd 0x38b445a4a5f9442))) (q (q (w 0x3be453989b494d7 0x166c0cd88f694df 0x250253dc1f51076 0x32144c04a859b66) (w 0x122c17a4a919bb6 0x7d4075859a85eb 0x2c14258860a954f 0x1ec8074ab39b1e)) (q (w 0x16b443e407b8016 0x258488b8894956f 0x24b44b7897f130e 0x197c4a24abb9536) (w 0x1a5c3488a250636 0x22ec05089ac944b 0x26b64b3899f1136 0xa4255fcec908a9)))))) (q (q (q (q (q (w 0x2444e7447d88fa 0x13ec26684f8939f 0x26a454788b49587 0x25645b749a99302) (w 0xf54838851292b3 0x116436e87c6959f 0x11642a28d648f8f 0x1b5c2a586c296b7)) (q (w 0x2e160b48a7e96f7 0x11225c3d0551075 0x21425cac341076a 0x74c44688ad03f2) (w 0x11be377846e83a7 0x1afa000c6ef0001 0x2f8c1614b9f8da2 0xae28b802a8587))) (q (q (w 0x2a6211dc23b1729 0x8843074a9988b6 0x2e5654090788c1f 0x4052540ca812109) (w 0x16c48854bab878a 0x19460088650975f 0x1ea4d5c2011355 0x7847fb407b84d6)) (q (w 0x2ede08b8d7e9767 0xaea5e1c2071811 0x116428042bb849a 0x2e160058b848a03) (w 0x268a5e4c67b0e51 0x26448349a388b2 0x10b621684c6920f 0x268a263c51d0d31)))) (q (q (q (w 0x16b4749469988b6 0x16643e80589347 0x572127c18d049d 0x3a0aec0970632) (w 0x6f25e6c3b5075e 0x100469b4bcf93d6 0x136c6f94bd7880a 0xc3934bdb8e4e)) (q (w 0xf4c38f85a097d7 0x11b40058d6887a7 0x15da38fcd931b1e 0xfb46ba4bed8d6e) (w 0x2fbe11c85fc87db 0x2302205c40b114d 0x261c116824121a6 0x302604d885c914f))) (q (q (w 0x14145bbc65f16ed 0x12d626684b49817 0x3046034806d1add 0x24b260dc2d30d85) (w 0x1b4c2204c31a082 0x24f47ba81ca8883 0x21da0e5c93f1282 0x179a619cfc32042)) (q (w 0x21242c94c3b9a7a 0x1a947c086a09093 0x1a866d586710fc2 0x6d40d7806303bd) (w 0x310e7b481d8835f 0x224e14082951125 0x24a2568cad10b25 0x312e458895f031a))))) (q (q (q (q (w 0xb2a626c18d19c1 0x40140f242cb9d56 0x2b6c0da4c539cea 0x154c1b086c698d7) (w 0x31be4e489f486c3 0x6d24f2c49113c9 0x12643d64c8380d2 0x23044bd89391332)) (q (w 0x36a44bd4c8592da 0x25b44cf89ed190f 0x38845788aea93db 0x2e9c17985e695d7) (w 0x20ea578ca630ec6 0x252a644c1f503b6 0x1a84862442f885e 0x33242428532991b))) (q (q (w 0x326e35186a70cf6 0x2e9a555caab1c05 0x191264fc76305e6 0x3e5452590e30932) (w 0x32e61f382849947 0x20ba661c1472099 0x16b44b64ccb845e 0x22ec050896699bf)) (q (w 0x1ecc21c8a5c99c7 0x3e6c3934ce78ff2 0x14f461c4ce9934a 0x47e0a3811e9873) (w 0x2a0c44583f51271 0x33ae36c8e249507 0x257a0d7c1af03b1 0xf443934cdf99be)))) (q (q (q (w 0x15dc242845d0dae 0x14147eb4cf18bf2 0x196a679c6970d26 0x2d7a174c65305d2) (w 0x3be07880ef045e 0x68e0d381a311a1 0x169c2d6881f1299 0x324e64986588ca7)) (q (w 0x216267cc6750e52 0x63c44a89410422 0x251c282893c831f 0x341628289329a03) (w 0x34263048bcb05d1 0x1b1a689c6d50239 0x16846b6811304b2 0x153c5d484b30af6))) (q (q (w 0x8940b84d1993ba 0x344c1744d1d8086 0x17cc2818eb49a3f 0xb7c39b4d318bde) (w 0x10d4145871906e6 0xf9c84f428b886e 0x49623d812485bf 0x11ee5d48e550af5)) (q (w 0x1c666288bc908b9 0x1a625e4c04317f5 0x1a663008dfb0a5e 0x159c0d890711479) (w 0x2c226a9c46d0fd2 0x6c427b84f9099e 0xc6a987349ab7 0x42c46ad4d6f9616)))))))) (q (q (q (q (q (q (q (w 0x115c28b8a8a9ab7 0x2a2e6ad8fad1ade 0xc2df85bd2139 0x356e70c8a8b9516) (w 0x17040018cad0c01 0x246a51dca3b147e 0x2474444884d1f12 0x5d41c181709adf)) (q (w 0x604743888a8707 0x221a6bace731256 0x117c13d4d7b8686 0x21d41d0893e9aff) (w 0x365603684e09b13 0x21324dfc205137d 0x24526cbc90f040a 0x42dc34a4da99e7a))) (q (q (w 0x201e28488069b63 0x42026d9c31b0d29 0x277c51e84f900da 0x17c409285ee9b77) (w 0x1ea43f78437086a 0xf943b489b70ec2 0x371658080029b87 0x373e44f822110c1)) (q (w 0x3562668c6ab19a1 0x10744278baf0566 0xe3c0dd8dfc9ba7 0x1d0c3fd835d109a) (w 0x19743f5885d0f66 0x60c5918e1f06d6 0x21441fa85b10932 0x19dc32a41bb9ba6)))) (q (q (q (w 0x37f426b8b6286bb 0xa2637d82888cab 0x29642ed83810a59 0x18244f34dd38ec6) (w 0x3776102815c9bb7 0x18242348d691939 0x151c74d88a49bbf 0x1adc28c8bea9bc7)) (q (w 0x318c84e8577005e 0x146638c845708d2 0x14645f5c5d91dbd 0xf941f3889f134a) (w 0xa6f2c94b07be 0x31ec3504905920a 0x31ee7ff8f8a8d43 0x219443b821510e1))) (q (q (w 0x37de10688949beb 0x2c2a47ac8f50799 0x327c6e94e079742 0x19bc62390c49ba7) (w 0x123e153848e988f 0x3eba6cbcd971151 0x1802705cd97040a 0x138c0014a45948a)) (q (w 0x17440fa8e0b148a 0x17460e9859b0b86 0x11b4522c4b11a75 0x1f3c5064e0ba102) (w 0x386624c8b969c23 0x7ca016c5ad0059 0x76a0a4c0a90292 0x4403c8133070e))))) (q (q (q (q (w 0x38d60c685969c3b 0x38de18c8097051d 0x11725edc6d117b5 0x390e725870b0ae2) (w 0x3cea564c0331591 0x395621c8435061e 0x22417b84db03b5 0x15a4252851285ef)) (q (w 0x180272fc57704ee 0x20ec0e981f51652 0x1f468a80749653 0x1f60538b07094a) (w 0x32aa583cba10d75 0x3e5c72e4ba18006 0x1bac09d83ac9957 0x1d1c4fd87390f32))) (q (q (w 0xeb6080836704c6 0x2643cccd991225 0x246415b83ad1696 0xc9409b8911118e) (w 0x21043cc431f863e 0xf343d0876f0f33 0xc7e09b83e7063e 0xeb439883a90285)) (q (w 0x7941e580930202 0xadc15889b713a2 0xc7c21b8d290f52 0x2444463891907ce) (w 0x1ea44db8798856f 0xadc21a431f826e 0x17d215bc3e7063e 0x1bc218fc6ab0e92)))) (q (q (q (w 0xeb61cd831f0de6 0x232413f88230619 0x165c48a854f172a 0x1c5438b86430b4e) (w 0x41c1d689210df2 0xc7c00e835b01ee 0x1cdc3a3891d0f2a 0xc3c19283290736)) (q (w 0x10d415582b106ce 0x1ea41e683cb19ca 0x26dc5198a6d14a2 0x231c15b81e30ed2) (w 0x57400486411232 0x5f40f1410787ce 0x41e1f381070eae 0x5760a8814f0f7d))) (q (q (w 0x5f62a784251ae5 0xade56b8af70d85 0x10d44de8de51f7d 0x1bb44a586ef003a) (w 0x227c34c8860863f 0x86c106821714c2 0x192c40887b3063e 0x2456a894b074a)) (q (w 0x24dc0f584270842 0x265c0be8605084a 0x169424984b3095e 0x53c0ae887f034e) (w 0x742a78b350296 0x21820aec6ed0dde 0x85c530889f1d8a 0x7d4376821b041a)))))) (q (q (q (q (q (w 0x366400185fc82fb 0x7ca192c6ef003a 0x1efa1adc1930146 0xd6c0a483678cf2) (w 0x1d4c3df43ad8296 0xeb43cac1910df3 0x227c10e886106b6 0x5741928a61042a)) (q (w 0x252c0be887f0296 0x740fa86ed0842 0x28c1b3417d8dde 0x1bbc00e86ed0152) (w 0x265c56a8e1886cf 0x2b6c3df43ad926e 0xf941d68ddb0c12 0x7479581b30b5e))) (q (q (w 0x1bb449b8f950dde 0xd6c3ca41b382f2 0x25ac1b381f30366 0x252c21384251b32) (w 0xc9453086ed0842 0x1e521b3c15d0296 0x36644b581b30326 0x252c213842502ba)) (q (w 0x1efa0d9c6ed0842 0xeb63048ae11b3e 0xe4406685191f7d 0xf843d4889f0786) (w 0x3e944e483df07ca 0x2b5487289f513b2 0x263c377801d132e 0x1bb449b88eb12b6)))) (q (q (q (w 0x302066c0090632 0x1824570871f1b3e 0x6cc0f98091019a 0xc94530836710c2) (w 0x252c213842502ba 0x41cc0be86ed0842 0x3060a586ef003a 0xc642d7850701a5)) (q (w 0x29844308f2b12d6 0x89c112821f1b32 0x5747ca814b0182 0x109c0048425126e) (w 0x30637684211296 0x124c4cb82ab19fd 0xc6480989f505fa 0x1bbc00e88612022))) (q (q (w 0x1be2066c6ed12d6 0x159444f8dcf06b6 0x24dc2bd853d0aa6 0x2baa064c0c9084a) (w 0x439417d8fa5072a 0x3e5406480cc8367 0x28b453489c91296 0x5f41d2831f0f52)) (q (w 0x24dc21084270012 0x1bb4060887f084a 0x326377801d02ba 0xc646b8856310c1) (w 0x2b5468581b30c0a 0x3e54377801d132e 0x27444e4894b02ba 0xe9418f87a91546))))) (q (q (q (q (w 0x1084213800902fa 0x30443f8425126e 0x32747b540cd8dda 0x290c17e82730556) (w 0x158c43090110632 0x298406686091ae2 0x36644b580030192 0x252c0ae86ef003a)) (q (w 0xe9418f87a91392 0x1084213800902fa 0x30443f8425126e 0x15d46b940c98dda) (w 0x124c58240cd9b06 0x2b54685864b12d6 0x3343028609132e 0x740648151029e))) (q (q (w 0x2a8c0ae8f950dde 0x5f41d2831f0f52 0x24dc21084270012 0x1bb4060887f084a) (w 0x3efc6f283c88193 0x27d4180831b072a 0x1bbc00e899715aa 0x1bb44a58009126e)) (q (w 0x57433c83ac82bb 0x27244e880c90122 0x21fc1d2831f0f52 0x24dc004817d0182) (w 0x7421284270842 0x22fc060c6ed0dde 0x17e454840c98dda 0x224c5a6415d89fa)))) (q (q (q (w 0x11746e987531052 0x42720bec53909ae 0x7b458887f50da6 0x31f20d9c54f166a) (w 0x271c1df842708e6 0x3324213817c843f 0x6cc0018dfd16c6 0x12145f68c6282fb)) (q (w 0x372112c8ed08ba 0x1fd463d86b7189e 0x18b410f8a710f6e 0x351a113c749053a) (w 0x89c30e90a5065e 0x1edc3a4821f053a 0x5f210fc62d14e2 0x87c6f08b6307aa))) (q (q (w 0x74060862d1672 0x3304112417d8dde 0x2ce43fa8a7108ba 0x368210fc62d0caa) (w 0x10a2112cd471a6e 0xa74112832f067a 0x1872113c7490f6e 0x89c10f42fb9d82)) (q (w 0x5f41e286ef003a 0x1a6c63c845c844f 0x413c36c8ae9197e 0xcd41828c3b1962) (w 0x102c658431f9a9e 0x353c18f84290686 0x1e3432e8eee864b 0x25c36c89f50e4a))))))) (q (q (q (q (q (q (w 0x3e6c00488611962 0x107c1a38343067a 0x32544824367861e 0x136c34d843d0c42) (w 0x3e545ce87a8875b 0x104c4f084371e56 0xeb43928af307be 0xc142e88cb10db2)) (q (w 0x10a419c8335065e 0xc942d383671296 0xc3c0be88bf078a 0x7430489970c0a) (w 0xd9e37682270dde 0x2c442d084691975 0x227c7ca854f134e 0x41c0bc817f031a))) (q (q (w 0xcdc430894b040a 0x265c0be88bf0672 0x1bb4377801d0c12 0xeb611383671f4a) (w 0xf265308e911f29 0x26ea21ecd2d197a 0x115c22c8e0d213a 0x3e84377801d087a)) (q (w 0x25c4fa878d1466 0x89c3768997117e 0xf2221ec3c502fa 0x124c21e8bef13ba) (w 0x28cc5768fa10c96 0x218404b89f50f1a 0x2b548728a5d068e 0xd9c7d283ad0012)))) (q (q (q (w 0x743028609132e 0x89c45f83c50dde 0xd9e187817d0dda 0x7d410385fd14c1) (w 0x36ac6b8845c875b 0x318c1558ad50793 0x3a346bc8f94887b 0xcf44308cb1075a)) (q (w 0x1e7452e83470686 0x741928fa5087a 0x89c45f83c50dde 0xd9c187817d0dda) (w 0x278481b43258012 0x1c7c001443d8a9e 0x1bbc00e8325087a 0xc961b38c63044e))) (q (q (w 0x2dfc6c7869f060d 0xf9c7d2430788da 0xc420831f0eae 0x3e540c6830712d6) (w 0x32c44a58d79040a 0xcd4197833710c2 0x741b383250672 0x1bb411388bf0dde)) (q (w 0xf9c3ab430782fa 0xe5c1c987a2863f 0xc961f3831f1382 0x3e540c6841f1296) (w 0x3e940be86ed117e 0x107c2174337844e 0xd9e37681f50bfa 0x21841ef87571081))))) (q (q (q (q (w 0x252c33d8a770e52 0xcdc63b841f08ba 0xc1c377801d06ce 0x22fc7ca818d18c6) (w 0xcde0be86ed044e 0x19ec3948b0f1f35 0x318c63b842908ba 0x2af456b86c0887b)) (q (w 0x358c11c8a608a33 0x1bb40fa88491dee 0x27fa2b1cfa51f2a 0x14642b18449140e) (w 0x35c45ea853d0aa6 0xc1c1e286ef003a 0x240508f95031a 0x1bb44b5817d117e))) (q (q (w 0xc7c4f94519844e 0x22fc0c68a61085e 0x21fc77986ed1296 0xf9c6ee828510c2) (w 0x10f47d285191296 0x25ac19b80090142 0x6341e286ef003a 0x1bb411388bf1f2a)) (q (w 0x15c530433782fa 0x366427e851d026e 0x89c0be88bf09f2 0x3e54185846d0dda) (w 0x10f60be822706ce 0xc2c28ccac308b9 0x1c7c21e8fa518ee 0x7419b846d1b1e)))) (q (q (q (w 0xc2e63182270dde 0x153c6be89e70b41 0xf14377801d0616 0x16840898b348617) (w 0x359c3df43378a9e 0x1bb42a78b95066e 0xcde377801d0c12 0x2b5a21ec3ad17e1)) (q (w 0x1b5c8278727022a 0x15ec22f87f71dee 0x33242978a610aee 0xf1427e843d10c2) (w 0x25ac24c88bf031a 0x7430489970fd2 0xcdc7ca86ed0dde 0x10f6113817d0616))) (q (q (w 0x14fa2b1c3070d4d 0x6344e081e906ce 0x22fc18583371f2a 0x14fe0be86ed044e) (w 0x1da45768c071945 0x18542bf81370a7e 0x1fa44b5843d0ac6 0x1bbc00e86090c0a)) (q (w 0xc1c18583370dda 0x16b458f443d844e 0x33246bd896b19d2 0x24530842f1fca) (w 0xeb41b385fd10c2 0x265c30288bf03ea 0xcdc7ca86ed0c12 0x151c29e822702fa)))))) (q (q (q (q (q (w 0x1bbc00e843d0d6e 0x332460343678616 0x26457388611946 0x126462687ad0fce) (w 0x265c30288bf09c6 0xcdc7ca86ed0c12 0x89c0be83070616 0x7421e85470a7a)) (q (w 0x1eb21d6c3670dde 0x144c27c84930122 0xeb44b5846d07aa 0x10f429e854706ce) (w 0x7418583371f2a 0x89c0be88bf0dde 0x11b46dd430b8dda 0xf521b3c003066f))) (q (q (w 0xeb6001836716aa 0x269c46f86150d4d 0xeb42a78307078a 0x10f6377801d0616) (w 0x4dc795817f194d 0x239c2bd8cbd14c2 0x22fc21e84fd1d2a 0xeb42a785a702fa)) (q (w 0x7437682270616 0x7f4795443d8dde 0x239c65e8a610a7f 0x158e377801d1d2a) (w 0x227c430866b1979 0x180453081fd040e 0xeb421e81f50ac6 0x89c45f83070616)))) (q (q (q (w 0x1bbc00e86ed02fa 0x89e60d870a82fb 0xb4e38582d30d89 0x151c36982270af5) (w 0x15ea183c45d044f 0xb4e2a386d305a6 0xc2e31d89030e1d 0x2e7c360855315ad)) (q (w 0x4f44e0443d8da2 0x53c0d382588ac7 0x153c59a8b1102a2 0x1876110835a8ba3) (w 0x10e44cf832910c5 0x10f43b1463b99ba 0x14662368518887b 0x15da34dc7e90a8e))) (q (q (w 0x306c38646c5917a 0x151c70782d28db3 0x35f42e888fa85a7 0x103400a46f98a9e) (w 0x11042bb47258812 0x185446f444188ba 0x18541b047578aee 0x6123abc5770eae)) (q (w 0x24e0f381e30126 0x18023cac2371d89 0x37a23ccc5fd11ce 0x5da3d0c5810b0a) (w 0x169c5ec47a3839e 0x20462d285a10926 0x124c3f787e50b39 0x5e40f288e1136e))))) (q (q (q (q (w 0x62c00d47e59022 0x33c1b983f301fe 0xf0c21b81e703ca 0x1ecc3b8875114a2) (w 0x16b42f887f90fe2 0xc4a00dc0970632 0x10ca067d02f146a 0x26401f4317862e)) (q (w 0xfce11f8600807f 0x7a23a8c1ff0e41 0x1bb44364811831a 0x1bac00e482390fe) (w 0x21c420e886e9127 0x21fa45ec3f507de 0x1e5442148939126 0x1a943d98ed891cf))) (q (q (w 0x60c2ca865d0fd6 0x23b61f385b11646 0x1c84438822d10cd 0x7d43d9877116a6) (w 0x241628e83369207 0x2c2a4a5c9a70759 0x159c4a58c5f005e 0x21fa4a5c5f90aee)) (q (w 0x7466789e78dd6 0x252c2348b0b06ce 0x22f47b6494b8bf2 0x21ba45ec5b11206) (w 0x219c01f8fd3012a 0x21945f7822310e2 0x210c4828873117a 0x7d4440894b0a5e)))) (q (q (q (w 0x1b242bd81370bfa 0x1fd466788e90736 0x21a2449c8930e92 0x15ec5d48a811336) (w 0x224c43a8b0b0a8a 0x252c29185291656 0x14a459c88228a53 0xeb2294c94b1656)) (q (w 0x4541b148938b82 0x151c69e857b19e2 0x17e470a8523209e 0x22f629488939126) (w 0x15ec5d4811310d1 0x148c2a28b5b1502 0x14a42e085f91c2a 0x385422989e69207))) (q (q (w 0x742948c61147e 0x2c52294c8bd1206 0x364c0668d1f0006 0x18245e5848705a6) (w 0x22f6008800b1a06 0x2204178c2f11ba5 0xc6c45e887921ca 0x109c064801d10d6)) (q (w 0x21c4294887b0dde 0x21b4212886f03c2 0x42b48728880917b 0x33fc00188790bfa) (w 0x21ac18d80c9160a 0x1bc377801d084e 0x21b445e81a700e2 0x109443781e110e2))))))))) (q (q (q (q (q (q (q (q (w 0x7245ec52910f6 0x252e58089038dde 0x23c43c8cff1205 0x1424436894b10ea) (w 0x210c439886b14ea 0x2d4059806900d6 0x22f4048806d0146 0x21bc438852910f6)) (q (w 0x19e443440b3884a 0x22f6377801d0ea6 0x21b2059c0b310da 0x239a4a5c01d0dde) (w 0x219c4388189040a 0x13541b348e78166 0xb4c319845d1616 0x21d216fc5a705be))) (q (q (w 0xfc24981791602 0x210c3d48907137e 0x32dc6fd843510e6 0x1c1c38786d30736) (w 0x252c47380b310ce 0x21bc1f3852910f6 0x210a01fc5f910e2 0xb4c59d8dfb0652)) (q (w 0x17e427e803f0c4a 0x21c4178888105be 0x21ec4a588e710de 0x25201fc8230a52) (w 0x78c4db87a91d3a 0x2cd42e181370312 0x219c438852910f6 0x1a6a169c03f0166)))) (q (q (q (w 0x354c43f87350056 0xb4c001886d0dda 0xb7e000886c85a7 0xb4e16988238166) (w 0x21cc473ca6f0129 0x117c23181370926 0x269c59a8b0b1602 0x21940c4818110ea)) (q (w 0x5e401f80b310ce 0xc28b8366920f 0x241c4a5c5c31a5a 0x2192169c2d31046) (w 0x21c416983f51296 0xfd443280e91102 0xb4e438888105a6 0xb4c2e08c61147d))) (q (q (w 0x54c5dc84669047 0x145c6008aff08cf 0x28fc2e088230006 0x252169c0b305a6) (w 0x6c2411c86d0c46 0x21c2483c87316aa 0x21ec05988671046 0x241c2fe81f50a52)) (q (w 0xb7c01f82d30bf2 0x30e443a403f8166 0xb4e85c80028167 0xb7e04c88090e41) (w 0x2ca404c41d007d 0x117c5368577134e 0x5fc42089db0ed2 0x2194440884310ce))))) (q (q (q (q (w 0x42b40fa8241045a 0xfc16985fd17de 0x13f4439880910de 0x41f40bd85348167) (w 0x2cc481417b89aa 0x371400040b390da 0x15dc08b8153035a 0x276c249845f0afa)) (q (w 0x142404c817f11c2 0x8b4432884310ce 0x180433181f50482 0x21ec43980b30bf2) (w 0x21bc01f886d0a52 0x6b619b80b39012 0x1fa4116c5471205 0x21b405981ad0362))) (q (q (w 0x72059c86d17a6 0x16ac52a41ad86f6 0x3874307437b8b52 0x198e5ed801c8a53) (w 0x202643688bd1f79 0x76c411c0031205 0x7d4436880900f2 0x22f2404c4e30b16)) (q (w 0x3ef443688090326 0xe6c32e8db09013 0x286c18d8003174e 0x18d443d801d1cfa) (w 0x3ef4060817d0dde 0x3ef4213886b10da 0x39841ef84e30b16 0x30c440484150826)))) (q (q (q (w 0x3ef42158df5084a 0xf22404c26110ee 0x21e41558cc10c12 0x7418d89a30f3a) (w 0x3040be86ef10f6 0x109c618886b07ce 0x21b44048881084a 0xf2643b8fbd0856)) (q (w 0x21b423785010d35 0x2146a4446f8162 0x2e0a280c5151586 0x20264f1845d08c6) (w 0x3ef41e4846f10e5 0x21a21e4c87704c2 0x15ec0f985510152 0x325c481446f935e))) (q (q (w 0x21ec69a8dd690cb 0xc3c18d807b01d6 0x21e4005888121ca 0x17345ad8528917b) (w 0x28c03c8865117a 0x21ac2128c3108de 0xf2443a8195084e 0x9847de8df510da)) (q (w 0x98643b81f50856 0x11be2e585c72139 0x153c237890b1bf1 0x72000c86d0002) (w 0x461945c79aee 0x984438842110ce 0x213404c89128003 0x218404c896a8b97)))))) (q (q (q (q (q (w 0x218410389848133 0x108445c4865917e 0x22f609e80b290d7 0x1c2a45fc5c10b41) (w 0x233c30549038712 0x72483c62d214a 0x3a5400e46c78d8e 0x180477885fc9297)) (q (w 0x108445449af8482 0xfa41a983ca93cf 0x27ee650801c87d3 0x3a2a4ffca0f0039) (w 0x2042507c1f51832 0xc5d348118142 0x290e377890e9437 0x3b0c58380031de5))) (q (q (w 0x2af256ac01d157b 0x20ec0c481d303ea 0x11543db8224957b 0x986130887095b7) (w 0x210a573ca1f1249 0x219a421c8470402 0x210e4218217040a 0x2bae0c683e70795)) (q (w 0x1c862838a270e41 0x2dda579c0a51721 0xe541e74af783fa 0x2c3e6048966960f) (w 0xcec58ac4211b59 0x2996532801c963f 0x399a5a5c6091a25 0x2c7c5258e5b1d9e)))) (q (q (q (w 0x3b3c064807696ab 0x37425c1cb550142 0x2e0c58a83410842 0x2c5658f8b550142) (w 0x2c5658a8e790039 0x722a7c54f0039 0x1b5400e435f86be 0x1b06360801c8dab)) (q (w 0x7235fc6bf0039 0x182400e46c38d86 0x1b9635586e48c13 0x182a4fcc9f90039) (w 0x1af400e460b8d56 0x1ade35b801c8d7b 0x722abc6ab0aad 0x1b5c00e46d18da2))) (q (q (w 0x151e2a3801c8daf 0x722a5c54b0039 0x154c00e45558aaa 0x1b4e369801c8aa7) (w 0x723eec6ab0fb9 0x1aac58c4b019602 0x2c7e5d3801c9633 0x7254cca990039)) (q (w 0x31cc00e4b5597ee 0x2e463558c5e9707 0x7259ccb390039 0x271c00e4b9d98ee) (w 0x316062801c938f 0x725cfcbbb0039 0x229400e4885910a 0x17162e2801c914b))))) (q (q (q (q (w 0x333a480c9010039 0x330400e4ba78d56 0x20a6414801c9777 0x31825eacc750039) (w 0x269c00e4bd98d56 0x2f6e3558cac934f 0x7237ac6f50039 0x2e9400e4bed9802)) (q (w 0x242e485801c974b 0x725fbcd7d0039 0x47400e4c019af2 0x301e683801c823b) (w 0x14ea604c6ab1999 0x389c00e453b8d56 0x306e702801c9833 0x72531ca630039))) (q (q (w 0x359c00e48219042 0x30ee6db801c9873 0x7262fcdf30039 0x35cc00e4c619ae2) (w 0x121e243801c98e7 0x7259acb350039 0x296400e47638ec6 0x30fe61f801c94b3)) (q (w 0x725f3cbe70039 0x33fc00e410f821e 0x31de717801c98eb 0x7263cc6ab1d01) (w 0x417400e4c7da09e 0x325e83a801c992b 0x722fac6ab0be9 0x237c00e40038006)))) (q (q (q (w 0x27764ee801c91bf 0x723dbc7b70039 0x19e400e4c9da13a 0x328677f801c8cf3) (w 0x23a2181c6ab0605 0x29c400e48e98d56 0x328e767801c94e3 0x721dfc3bf0039)) (q (w 0x120c00e48cf919e 0x2f165e2801c8907 0x7252fc6ab14bd 0x205400e4abf957e) (w 0x2dee5bd801c902b 0x2882559c6ab1565 0x230c00e4a218d56 0x2a2e545801c9187))) (q (q (w 0x7264fcc9f0039 0x346400e452d8a5a 0x32c66e2801c995b 0x7265dcd090039) (w 0x33ac00e440b8816 0x3336689801c9983 0x72578caf10039 0xd8400e45db8bb6)) (q (w 0x333e68f801c86c3 0x721d6c3ad0039 0x1be400e443d887a 0x2fae5f5801c8df3) (w 0x72674cddf0039 0x6cc00e436786ce 0xade15b801c8367 0x72220c4410039))))))) (q (q (q (q (q (q (w 0x1b6400e40cd819a 0x1a6e34d801c8db3 0x72675cdd30039 0x378c00e4227844e) (w 0x33fe839801c99e3 0x7210fc21f0039 0x1d5c00e45d18ba2 0x3a635580e88eaf)) (q (w 0x72501ca030039 0x42e400e48939126 0xbc6178801c9a07 0x5ea169c2d30039) (w 0xc1c00e417b8d56 0x11be237801c860f 0x72355ca1b0039 0x2af400e4a1b95b6))) (q (q (w 0x2b6e7a9801c957b 0x3bca00ecb4b0039 0xf9c6d84b4b9c0e 0x341e4c08987037e) (w 0x37ba3c0c7811309 0x3b1c1e64d098a9e 0x342e0c185b107de 0x344e199832d0025)) (q (w 0x1fea68ac5510af5 0x14f462647018e02 0x22d44e986949a33 0x6d40ed49d39176) (w 0x8fc45e4d1f821a 0x1a5423e8692847f 0xf2610d83c888fb 0x24325c5c5051715)))) (q (q (q (w 0x1bbc48e4d298dde 0x247482389129aa7 0x7f445c4d639236 0x3bd46ae4d679132) (w 0x27c0f44d718822 0x35de210890e9ae7 0x7f44f34d799152 0x35f6141884c9af7)) (q (w 0xee403bc0770891 0x80c104886d121e 0x222472d8d4a9b6f 0x112421088a903fa) (w 0x2d426e2c1f50772 0x27742a784cd195a 0x373e0fa85fc96a3 0x11746e9c1631401))) (q (q (w 0x1ca422484d71ae2 0x104420580c51a1e 0x35c42b886e48817 0x36dc03b8727075e) (w 0x21b442684110816 0x80c103890f1112 0x373c48b847103fa 0x2e82205c1f51152)) (q (w 0x17342ec8c5113c6 0x7f41038889109a 0x7d451d88a9122e 0x15e408890c28ae3) (w 0x173c242848d142a 0x15e60a58759147e 0x314444482151aed 0x15c42bc8917146e))))) (q (q (q (q (w 0x83c48b457183ea 0x15e66288a3f1112 0x173e101821b1af1 0x7dc42682511151) (w 0x245c2eb88890416 0x15e643685790b9e 0x8442eccd7d122d 0x7e42ec46e5842a)) (q (w 0x1b9448789e703fa 0x35e2372c5790bb3 0x175c48b8207043a 0x232251bc6e51112) (w 0x52c665835b0c36 0x1e40954a3b8096 0x31425d0c1f301da 0x15c44ea4a3b9476))) (q (q (w 0xebc6ae8d0f0106 0x11c4487841100ee 0x28dc426804b1476 0x1b944448c510bae) (w 0x27522b8c1f50af2 0x343c0b580830816 0x1dc1d78d711aba 0x7d4238890f0822)) (q (w 0x2322205c2830ae2 0x28c0548159113a 0x15e601080d581aa 0x109c6a78ea902e9) (w 0x33242bc81930256 0x5ba2bcc421025e 0x10540958d33053a 0x15e40ef860f0826)))) (q (q (q (w 0x34722bcc0d501d6 0x4ac0f981590382 0x35606a857900f2 0x5640e0812b1a39) (w 0x3540768ba100f2 0x2324093817081ab 0x35405180a90256 0x3d0c7a48d3281ab)) (q (w 0x354021804902b2 0x3562b881f50816 0x35606a85d91111 0x83c4548741122d) (w 0x354436888903ee 0x86c3438916841f 0x3544368421121e 0x16d448b440b841e))) (q (q (w 0x83c20588a90406 0x3560fa80d510da 0x21342b881f50719 0xe36210820f81aa) (w 0x243c10e8759122d 0x354426820f071a 0xe368548916841f 0x7e4109886d1152)) (q (w 0x213410788890416 0x245a06ac57101aa 0x1782107c8891af6 0x1782045c1f50116) (w 0x18046fd808b0772 0x7e442681f515aa 0x222410781f710da 0x37c2045c4211152)))))) (q (q (q (q (q (w 0x21b45a58ef32182 0x3540fd88a9041a 0x245c108884d03ea 0x2224045890f042a) (w 0x7de3d185fa8117 0x243a0fdc1f502ed 0x7046878ba108e2 0x3cc0fb81fb025a)) (q (w 0x7de04581f501da 0x2324487814908e1 0x7340e081270892 0x5dc045807903ea) (w 0x37ea072c0e503ea 0x22c0fa80e51eba 0x83e0fa802081cb 0x83c0c9812b02e9))) (q (q (w 0x4b4687890f08e2 0x3940758c5903f6 0x39604581f503ee 0x2a605180a91191) (w 0x245429e802d1235 0x17d44ee857f0dea 0xcc154848b05ea 0x3544918035006e)) (q (w 0x244c48b84fd0122 0x243c224808b1a96 0x1cba016c1f508e2 0x24542d6818d06d6) (w 0x2324035806d0b46 0x70c4868921005a 0x3fc46e283df03a2 0x22a4238890f0892)))) (q (q (q (w 0x3324489891d0152 0x248c097812713c6 0x245c07280df01aa 0xb60fa808b18b2) (w 0x1a408980331191 0x7d40168176806b 0x243c34c8470805b 0x232403c80f51a1e)) (q (w 0x4b401681f50066 0x7ec0938d510152 0x7d40ba80e50116 0x3b46648ea8805b) (w 0x524464403781d6 0x4ac0b881270382 0x37e045807903ea 0x39609781cf104d))) (q (q (w 0x1e40a681471191 0x7d404580e502e2 0x357448780df08e2 0x37e016808b0106) (w 0x22c072c1f51d89 0x70617584188293 0x3ac212812120a2 0x11c409580a30326)) (q (w 0x3540fa842b0292 0xb40b180df0116 0x3ac01a81d48243 0xebc1da8d0f1a96) (w 0xd60b1808b03ea 0x243a0fbcec508e1 0x37c01680350242 0x36c47768370806b))))) (q (q (q (q (w 0x24340ca83e7150e 0x11c4212835b03e6 0x33246fd8d33123a 0xc3c14e84fd13c6) (w 0x35449180eb01da 0xe0c06f802d0736 0x7d401a8171025e 0x2a40fb41218116)) (q (w 0xd40b881270242 0x3aa090c08b03ea 0x4844878d0f1772 0x7d401a80df0706) (w 0x1a417b855883ef 0x3ac0fb88c900d6 0x35746878d4b01ea 0x49c090890f076a))) (q (q (w 0xd40b88383025e 0x22c0fa802d01be 0x49c00181d6805b 0x11c40a580a9166a) (w 0x7d46a586eb121e 0x1ac17b40358116 0x4bc093845d1192 0x37e04581f503aa)) (q (w 0x243c23880b10069 0x22c06f8d4b006b 0x102401a40df9242 0x37c699812d20a2) (w 0x36fa01ac9210116 0xd403488c90226 0x36402480430096 0x202a01ac02d01a2)))) (q (q (q (w 0x246c48e865f0932 0x37e1798a9d0d4a 0x37c69983b31205 0x75c65e86e7122a) (w 0x23cc52d891320a2 0x28c0588159024e 0x243c23880a9015e 0x7d448b80351b8a)) (q (w 0x12c04580d51246 0x36c04880490086 0x316401680d101b2 0x316404540358116) (w 0x11c40ac80208153 0x22c0fa8d4b121e 0xd401680490086 0x412409540218152))) (q (q (w 0x7d40ac81f302c2 0xd401680430116 0x59c03b40af8042 0x2a40578471121e) (w 0x346016802103ea 0x754068853b0af5 0x3660fa80210116 0x33fc22e89e31055)) (q (w 0x32f401a80d90006 0x344016804b0116 0x20c6ae8172806b 0x243c04581f5006a) (w 0x34405480af08e2 0x5ac6878448806b 0x34604581f5025a 0x20c0708d5d0891)))))))) (q (q (q (q (q (q (q (w 0x243c068803503be 0x2a401080af08e2 0x8604581f5005a 0x8442681f50941) (w 0x365c10e838c805b 0x84426802d121e 0x197c24c898c805b 0x3abc2468a14806b)) (q (w 0x365c10e89171a5a 0x213404581f5121e 0x271a054c02d0042 0xc7401a891b17b2) (w 0x245420f88f30136 0x14d42e1848b090a 0x354491891d0a6e 0x8442680a90116))) (q (q (w 0x244c01684d509fa 0x245c10389e6815f 0x22c05782e301a3 0x2be0548021109a) (w 0x2bc6d280d11099 0x2a401680210116 0xb41f980d0805b 0xb6010884d0152)) (q (w 0x17f43008a011a59 0x243c10e89170296 0x213404581f50842 0x374c03b40a98042) (w 0x17f430081d11a5a 0x245c6cb802d03ea 0x213405488a9040e 0x35da010c08b0042)))) (q (q (q (w 0x21340ff88a9042e 0xb60a4802110da 0x21b401685cf122d 0xe9466e40218042) (w 0x2fba016c021121e 0x6c2045c2391b4e 0x11b42bb8dbb0a8e 0x26c04740a98bea)) (q (w 0x170c5ed8002815f 0x3462fe8d2d0a2e 0x36e11180d98c02 0x2e4206fc5f50005) (w 0x369c2fe40e188be 0x4ae3ca884c8243 0x1c2c383832901f5 0x241465b8569123a))) (q (q (w 0x17e427e80210fd2 0x26dc53482de81f7 0x189431685e28293 0x108c66e890c83ef) (w 0x23cc48e805b1246 0xe6c21c83c30652 0x20640fb870f01ba 0x3ec48981490f52)) (q (w 0x17f427e890f0466 0x3a42fc884d17de 0x22a401085f50f2a 0x1b4c65b40e981b6) (w 0x1eaa0fdc609023a 0x13f43c9420f9842 0xbc46978bef1246 0xac69681fb1236))))) (q (q (q (q (w 0x2134074890d0042 0x32ca015c91d0f2a 0x29a448a84e90b86 0x26fc3d48179031a) (w 0x22a401083e719ca 0x7ee194850901b6 0x7ec49185d719d5 0x7ee3ca884d01d2)) (q (w 0x172c0fd8bef121d 0x244c06d88a90f2a 0x8462e1800283f7 0x3a448e802b03f6) (w 0xa7406e402b921a 0x84459c8e1483f7 0xaa601580e90427 0x34bc185863901b9))) (q (q (w 0x22c17ac51d05c6 0x2a4015c02b0552 0x27c43ca85ca8553 0x243406d88a90042) (w 0x210409542f78552 0x842a785a102f2 0x3a42e180db1152 0xaa448982f7122a)) (q (w 0x8cc10885fc8257 0x4ac4db87a9005a 0x2434154802b01d2 0x3a41088bee805b) (w 0x2472016c02d0552 0xf7c18783291366 0x246c3d4843506d2 0x6344f887b9136e)))) (q (q (q (w 0xe942fc8b51122a 0x2134489890d0042 0x22a415487950b96 0x175c4c1890f01b6) (w 0xac016892301d2 0x4ae11985fc8057 0xb449185d70056 0x2a407482108057)) (q (w 0xf0c0a487a8805b 0x108c2fc88f309fa 0xe94489802d0042 0xac06d88a90152) (w 0x8e44878795109a 0x84c015c0d90466 0x8e401582f501d2 0x3ec426402d81b2))) (q (q (w 0x2a406c8239121e 0x2fb423340a98f2a 0x2a469685f715fe 0x3a406c823301b6) (w 0x10e459085e28153 0xac0a487a91032 0xca406d88a90042 0x142406c8239121e)) (q (w 0xb448e80a91226 0x3eca015c795109a 0x854496402d82fa 0x39da054c9251116) (w 0x3661358dfd065e 0x36e1d783b50025 0x3ee46e8207002d 0x27ba06ac6ef01a9)))))) (q (q (q (q (q (w 0x35242bb42a98016 0xbde0a78ade85eb 0x37da1adc6ef0041 0x2d944a0421b8436) (w 0x22d210dc2610436 0x22fc5c342619f86 0x1ebc54b869286d3 0x171c08a8b3486e3)) (q (w 0x30ea1f9cbf7071b 0x102e1f985c70906 0x119e2a78b111939 0xfcc0d58c39180d) (w 0x11b4442846688db 0x44c59a440b8816 0x1c461c88c908cf 0x11b62a789dd0b42))) (q (q (w 0x102a238c54f0fd1 0x6cc3be44838c12 0x2dbc70188a9123a 0x20fc41e87711432) (w 0x169c01087171916 0x11c44898b35026e 0x22241f78b0b122e 0x11a44f08923197a)) (q (w 0x243a0d9c46d134e 0x7c454842113d2 0x1b0c36c834f1242 0x24341f781b30d92) (w 0x8448888c71232 0x185459a85a70a9e 0x2c2c48b8cbd1112 0x102c23489e11246)))) (q (q (q (w 0xeaa0d9c46d134e 0x23245ef849314de 0x6cc21286511152 0x30e42a780210906) (w 0x2cd409b89a708be 0x19520d9c4711226 0x67446443ab8672 0x41a4468440b8332)) (q (w 0x237410e88d088db 0x1140b7421d802e 0x1fd41c28224808b 0xcd419784718e92) (w 0x120e77b8984865f 0x12865418b0d1299 0x388a28ec83519a5 0x169c70145718b86))) (q (q (w 0x16d682b88dc8af3 0x17c22e7c59b014e 0x278c0b445d99a86 0x29c4f184f482d3) (w 0x25047c9888c89eb 0x63436545e1927e 0x215c4278fe90bef 0x2acc5a6869a8d0f)) (q (w 0x17de2fb89c08d27 0x1a66033807103ad 0x1b2e4b785f71259 0x2492372c22f11ed) (w 0x17c2250c4a11506 0x1762397c8591e36 0x2b2427d84fd0926 0x360a2ecc0330076))))) (q (q (q (q (w 0x15d40a68e0b0c12 0x1e4e2d685d88eb3 0x54c2ba80390359 0x329a3acc1170eb2) (w 0x2a6c70b86cb1aea 0x6d420f82491aae 0x3a2c29e81370846 0x207c24981530016)) (q (w 0x17620dac1171442 0x92645a88b31c5a 0x17663d687931271 0x17643d1c6ef1229) (w 0x4dc3658687012e 0x15d401984fb0926 0x45c0a98e8b0492 0x362475345d98a7a))) (q (q (w 0x1a1e48a8857127e 0x25c18c83a11511 0x248c431894d1017 0x202c4a0482b9102) (w 0x1e4c48b885910ee 0x176420e86871056 0x207c0da80090492 0x277c27d84fd1542)) (q (w 0x4dc0a98e8b0066 0x116c08b8a210a7a 0x1d645c885670ad6 0x2b8c77b41b58aea) (w 0x9dc52985f10ca6 0x194c2f842498736 0x6c49142779282 0x24644638911122e)))) (q (q (q (w 0x9dc18c8a890492 0x13f44db87a90fde 0xbe404b8a7f03ce 0x17c44e784fa8037) (w 0x5c42c8f1b0962 0x2453f801b09fa 0x116c510841d0846 0x8c40eb40179722)) (q (w 0x2a6c6ba85928493 0x17c486a892c84ef 0x24b42c783568b27 0x24e22ecc9170d96) (w 0x16b44918fdd06ae 0x6bc1ef85930bb2 0x1cbc00d82770462 0x13f45198a6d0fde))) (q (q (w 0x3fa453f8769136e 0x6e510853d05f2 0x28e446685ad12ed 0x6c0048a4511ba) (w 0x159c2b5845b002e 0xcda00bc7a31722 0x2e4400b801b9542 0x18412440179f5a)) (q (w 0x9de25884fb00d2 0x9dc07dc0fb0f4d 0x6a13bc59b1ac2 0x53413b8017103e) (w 0x45c5108137036a 0x1d645c885670ad6 0x9a463c40178aea 0x53400dc26504ce))))))) (q (q (w 0x248a0dac759022e 0x17663c982778dde 0x1764329c6ef122d 0x54c3ac853d0f46) (w 0x1c8a2ecc117036a 0x13ec2ec8d8f0c9a 0x28840da81530066 0x1d645c88567022e)) (w 0xdaccd50aea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008926723255050264),(1,121510666289266),(3,36271648783038509220282407),(4,1425454),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,581899526353757937905169522832),(13,80273610948723),(14,136904969724018),(15,2535548817783202240660741470543901),(16,442401),(19,827035228701664509740657795086),(20,127242025229758921382625287),(21,15100780598),(22,136355616604215),(23,132505111437510),(26,309519165923762285324668370958),(27,35228436569034580907816840072040382600),(30,8265069192108703334433),(31,123707944271896),(32,1139543212648267957),(34,55616823422429918951276679),(39,11806208973589243486237),(43,309514329630138465305336471574),(44,145656971797817566969107077688709546737681),(45,139104932995241),(59,869298094524858422),(61,53199119357152700186869899),(62,936862535705043083),(67,76472122120488911333630093),(69,123708951240861),(70,515044717463179285298995609736),(71,264946674421302480245042307086),(73,7890565457472423925014783756255249),(74,1531950),(76,9150512881256066441231),(84,8265006138415385100321),(86,932325396946477086),(87,264946674421302480245042307089),(89,15100739608),(92,139104932528309),(93,932341339932188702),(94,1080969473349263407),(96,16644300855),(97,927837191354318991),(98,1139527814250438770),(100,16643448862),(101,111225787599529900205940815),(102,68311171780731326413455474),(103,37781108803955435071840270),(104,123709085188253),(105,29319845686888028321480733),(106,16979484705),(107,9335133469124001595504),(108,1121528814205943981),(109,869296444452053131),(110,1121523863450353816),(111,136354274689230),(112,119860995448903),(114,123705595404321),(116,123705595158582),(119,515043206896254627164032450700),(125,67705675727151245697269793),(126,123709823656081),(129,34458075608697675058839575),(130,15570641031),(131,309517350985362219609727647761),(132,127242468005662085500534803),(134,8117414157133615882380),(135,139104932946034),(140,1085497818096672980),(142,1121530463406276722),(143,7748434236364347834515),(144,123708950970525),(146,25942769225122153660669548427196984680334556897306),(149,123709823361177),(161,14462490561363849658374),(162,4612203982417885093917),(164,15237370936287136309265),(172,716158662817660982),(173,75264634791069379107094560),(174,1080984870673580113),(180,954876933744763019),(182,8855279414832968810608),(189,616566683415326498249984049267),(190,16173719607),(194,117570471193471488694116358),(196,864778000343957537),(199,1008911880117420065),(208,3579082724901046706193),(209,8080538682834816122944),(210,86441110935733452277014553),(214,129205905178738),(215,4462669911486872350414054800654482),(216,123709286916303),(217,14697775158),(218,4766920919889985027319148730990624),(219,708174243850270131006313193504),(220,7600900817820719300686),(221,356564514194065579107261063184),(222,1302574),(223,9298240005718076661856),(224,9298023808194401697969),(228,309519165923766780676683456544),(229,38884462676264131148999594988861120526),(233,864778000343892001),(238,1058470171474714794),(251,111230362932546567190741046),(253,9187523489386439516312),(263,1445724207648178236),(264,1013431426018943090),(265,9187564039926436831346),(268,123709018071185),(269,1008911880117485601),(270,67706930105748257946779681),(271,136905372336242),(274,1121528810447405224),(275,136903493369970),(276,100955857835763100998164494),(278,14295916599),(282,106390084321065885076414496),(285,869298093518168209),(287,8301904116411758010391),(292,66498041229166870657138828),(295,492781045625923436016862688577876807376910),(296,123708548309137),(297,91819019944070),(298,94018043199622),(299,98416089710726),(300,124804368777350),(304,8264852999535111446558),(305,14905419600110310195234),(306,92918531571846),(307,95117554827398),(308,99515601338502),(312,23757471843),(315,16912449651),(316,1324087979945549830),(317,12322785372643577421855),(318,12986944727088460570656),(320,95668787273862),(321,139103321661585),(322,2398346975798534291481),(324,1621353596187115559),(325,64475265903537215234865257122017591328),(327,71946493676246668789299004826024402958),(328,36271648728984866989113378),(329,9335174029561348718773),(338,16712106153),(340,1017930077709910155),(347,74961555222847426533671026),(348,10994520702001000833034),(349,262473513392659557448776220682),(352,136904835760332),(353,139104932995150),(357,6862999541770848927915),(358,1053944579064430763),(359,1053937981860438154),(361,1013431426220671090),(363,8855491084563197567006),(365,2312459641490674747247342876098591),(366,1062960574143217718),(367,100955857835763100998164497),(369,132506251927705),(372,1058470170803470504),(376,139104932864114),(378,63476280095962207840485516),(379,1008893737839968352),(381,127558516875438),(385,75264524664628514315952243),(387,1121508470824583282),(389,136905372598441),(393,10551803340134145040398),(395,136129065463146919049809389030130734678022),(399,86745039536134485736423450),(402,309512515282083773737479692314),(407,136905372344495),(411,1704143),(421,1080969475833340078),(427,11585073225236054728730),(429,942113),(430,1139539913509404845),(431,99517816004722),(432,124257364500594),(433,102266662445202),(434,14508844018487257410486286),(435,121510666305650),(436,76472638710391065552306209),(437,309519165923766794971609792538),(438,2973983),(440,1445717610041507888),(441,114859759342597481028821024),(442,279803768576604364068803043350),(443,517249969341432039186687935647780430217282),(444,128150416794022560659816468),(445,117269494288334069109948482),(449,815239503753166984),(453,8377647825138995449960361045000223),(454,124259511984242),(465,8855491120847081283680),(466,136352327991353),(469,1121528812125151377),(470,132505983991922),(479,129208186880114),(480,136352328261784),(481,11806208971939372072977),(483,827016490425324027076103684110),(484,8264825945497660825633),(489,9335156003616356540603),(490,132505379938511),(493,136905372827856),(500,11585073224685896048666),(502,14020088509751536082989),(504,8855446047466539458593),(505,124259512303730),(517,986374640459890742),(534,284361177655804617240852458975203837999482091549876258),(535,9150593972440189042721),(536,10551947467966604615705),(537,123314123386405014953541657),(542,9335174021863827783794),(544,1121511769628016754),(547,2821383229397899311282636729155942239196946584),(553,139104932995285),(554,136905372598445),(560,179225227747334),(563,120406926319730),(566,58034195383254618657792033),(567,121510732996722),(568,136905372303528),(573,945842793569402910),(574,7464223873909382364845528995692578),(577,9298276029017134923869),(579,128107802738802),(583,128102769434758),(589,57491443542417847953778846112267059206),(590,20771479611373918284407259527203119136),(591,817074581993870206836018864138),(592,1135012671697158205),(602,1053962173599563979),(605,8634058125027579117706),(610,1121528814138425517),(611,72846451650959024357851345),(612,264946977058585738679398121486),(613,36574175444396339576037408),(622,8634058098081557733406),(623,14020088509750529499165),(634,7822351843439678726283),(640,62569475050789542951002254),(648,711652314142883979),(649,1085484072322023622),(652,116562125717646),(654,1020159315623764066093530308640),(660,4462655047742924050855373231497355),(662,9335173996571838972018),(667,1080987069898670224),(668,1008923428546789520),(669,121510196109427),(671,1116978476004679711),(673,1522279351851835410),(675,14295916658),(677,120410819158130),(678,950357939344203914),(679,14698569842),(681,14161174642),(682,120410684416114),(683,981901281160478835),(684,116562259968150),(686,7707909931336695836263705259753531),(688,106108173934607),(689,86441553675610017862246425),(690,12765583798204147130397),(696,1013430326775996573),(700,12987503185538090393632),(708,297135835857880420980431011864),(713,58490575534829019647631834137311305750),(716,121510733373638),(717,1008911880251637793),(730,67706930159792552986853409),(732,62871780292669494613074056),(738,1139540462795399282),(739,124259512238194),(741,927820691699654671),(743,554659706595276793534137548833),(744,1022437525694963826),(745,1139534414541709485),(746,240188176272882659873069162527),(749,139104932405362),(752,554663031141271690275927089166),(753,111230030769548350676860982),(755,98968060395688),(757,1253511),(758,132504641462417),(762,2031731),(763,27506087995559712257204246),(767,1085491220019667089),(769,13356465095208189386826),(771,34458075586179676921987090),(772,15772442738),(773,15705333875),(774,123708548587665),(775,8117283551094550700171),(776,711654513233231905),(777,1117024664621220021),(781,13490135175),(782,716158662482206859),(783,34155733468823776454246414),(785,34155069282441135797829663),(787,12987016787981637378080),(788,309519165923712737481087778833),(789,1621361843598065704),(791,11142342353119804121105),(795,936859236700594312),(797,792357796324364807038459904032),(804,896344759624742151614636867626),(808,8634062628076712550547),(809,15033327712),(810,136905372573872),(817,1139547608681250930),(820,309519165923793816569373777949),(821,132504641470609),(822,307042076882487431396084695084),(828,10671513714),(831,1121528812594897041),(833,76171182140358783877128334),(839,864778549764112448),(841,941366132715143307),(844,8117481711128026448011),(845,113812876410994),(846,1008911879848984609),(848,8892389113699075989684),(853,9335174027361251868786),(856,940939013525403965817992208413),(858,139104932823221),(859,134705409843314),(860,38884462676264130927638662805811617806),(861,123709756604576),(862,124808731189362),(863,134155586912370),(864,134155586650226),(865,134154512908402),(866,136905574080722),(867,124258908258418),(870,111234162421339913628229664),(871,7674566194725924208775),(872,139104933027954),(873,136905641074802),(874,136905640812658),(875,139104664330354),(876,75264635327069211141005426),(877,66497856761726133561598091),(881,9298280541963685331113),(882,66496713050082214595928203),(883,995415378242396298),(888,215512333041718),(890,9150666053676546179186),(892,66499000676049078054961266),(896,37782326473739374294351901),(897,1020099166546597742856454406176),(898,86446239720617418101612566),(908,9335137985368885264541),(909,56221655267120906954227848),(911,15168299182),(912,29319845682366284872990737),(914,869298643206906003),(917,557128634464950065476003823750),(918,14351864145614343323654),(919,871585958248666644077842006032),(920,14499438098204019736582),(921,12952387614),(922,13892706442),(923,14315123789751604543522),(924,14942159955973048975366),(925,15089733908562725388294),(926,15089887040847405711394),(927,279807093454649707523289243680),(928,139103321710737),(929,3547451),(930,896306371543924372040243961903),(931,14499591230488700059682),(932,16712081592),(933,1121511219670540422),(934,510079659085119510680716787846),(935,747788327911460538984306098190),(936,10551893411576533925905),(937,1302663),(938,1013431426891784399),(939,128107198701682),(940,8670920087974922346610),(941,76473450488742895968469198),(942,129203219914782),(943,279803768576604378913216659487),(944,3416349),(945,1139547609687883890),(946,1139547611097563361),(947,3023135),(951,3514655),(952,3547423),(953,279803768724178321057532600345),(954,14499591248083033849922),(955,3187015),(956,3186983),(957,3219811),(958,9150301215920327696438),(959,1139543211641249949),(960,9150593986731289845789),(962,3350823),(963,616566981956874076480680198176),(964,3350827),(965,19647073926784454924361742),(967,3481903),(970,15100780689),(971,130306826453197),(972,132506252435616),(973,136905372278937),(974,37781330205429361757511722),(975,32644945066126123295170586),(976,282280555681626284707690012697),(977,14630674522),(978,3350845),(979,711649014735487006),(982,27506087995559712257204238),(985,3547457),(986,14942313105852063088706),(987,136905372377202),(988,557105359801759038414996586510),(989,1080944184179867760),(990,702641815480746012),(991,1116972981198831736),(992,15052993570294320398402),(993,1053922586415644778),(995,1139547609620979900),(996,454634856505781752285016908601761049657410),(997,1292566082363932698),(999,9335137998013873062076),(1001,3481935),(1002,3514703),(1004,1139539913039519931),(1005,8855419053355559501905),(1006,1062974317032202355),(1008,8707921672962785812686),(1009,12802603372845937917984),(1010,542281209391555010140188172302),(1012,1720527),(1014,9298167906338033598497),(1018,16712106225),(1019,264946977058590268120166260767),(1021,11585118278274758623261),(1023,136902486646953),(1024,896308694488260742),(1027,13577312604387052888081),(1028,954876934147530897),(1030,5801323809674264364125649811922976),(1031,160949132097932087276167487502),(1032,86441553765684210439544854),(1033,309519165923712734181814820878),(1034,1032495794575179479080858001434),(1035,115460734697624),(1040,9298276030114096889970),(1041,121510666289207),(1043,1013430876665806993),(1044,1121528814138409074),(1046,9298212941231439978587),(1047,720662262310920328),(1048,5534437603311664840718),(1049,132506251952285),(1051,326705303069922623958370387649535482232862),(1052,34156139261156903793066016),(1053,1008911880251736097),(1056,10551893412126692425745),(1057,711652313672458273),(1060,27808651527870649867649038),(1061,1058460275534078091),(1071,12987070831177367224352),(1074,9150593953747551846433),(1076,684627416971264024),(1077,128655813328926),(1086,32342344757422828875407377),(1090,124259646742642),(1091,132505111232681),(1097,139104395993202),(1099,195614173428586314130256011281),(1102,66496823744058005826723980),(1106,124259109585010),(1107,76169447804081806064082959),(1118,1013393482733314071),(1121,1121520566325100658),(1122,130868618297737561342558240),(1124,80273610948662),(1126,837749804301860922),(1127,1121523863517569138),(1128,864771402066083904),(1130,927821796849270862),(1132,981864992377716826),(1134,1008886590141939808),(1135,124258908323954),(1136,24181431311140196295327758),(1138,8634058125577939419334),(1139,56520196985852417506795542),(1140,1135044011469987955),(1142,4888575735318684794046332956573725),(1144,1135006073687965820),(1146,37783211921946417352228890),(1149,66499000698567076326113426),(1150,15101296721),(1151,5903674262249538740366),(1152,136904366006386),(1155,76171514199766511373426862),(1156,5111761502069281994995005567393822),(1157,990912325082046578),(1167,8855419042361449373723),(1178,1008911880251703329),(1185,5800996955117583566308168236785678),(1188,11142342363015744405542),(1189,120410550640754),(1196,37781108803955435071840278),(1204,1012669107979486760398422941730),(1226,7564079388915934544008),(1229,120960977133715),(1232,7416298266895443984529),(1233,37783101309056312618377276),(1235,14698463346),(1236,326708294157513406181957256344753058005006),(1237,2398324453952106733582),(1238,41875550224951558840868848560834469920),(1239,139103321989265),(1240,12322934001327489499206),(1242,12322780866295170981919),(1243,3383583),(1244,2629919),(1245,1135030266232520905),(1246,96718234826095207838384153),(1247,34155069282443883503108113),(1248,10551947470165694996502),(1249,1292568830941724704),(1250,8264979067335235330075),(1251,129208187142258),(1252,3383599),(1253,12986944725439260139551),(1254,14508844000472858901004305),(1256,3383611),(1257,911196412728069753011326812190),(1258,62871263855890825760309384),(1259,539769061058762446553242501160),(1260,19647258394225192691040270),(1261,24181431293125797785845777),(1262,120960977551474),(1264,139103053766856),(1265,116562259992721),(1266,4787223137138765071650748412035208),(1267,12952453150),(1268,37783396411922745173442592),(1269,11806425149669892284448),(1270,6774948801943641015287354764525582),(1272,10551947470165694996494),(1273,86441775180659589822799886),(1274,11142315338119512449038),(1275,8265123235304366096417),(1276,842271545871089778),(1277,8707921670214006718578),(1278,11806479192865622130736),(1279,1139547609016713330),(1280,14027399318),(1281,121510330515570),(1282,10551974489564368805902),(1283,102266997989522),(1284,2629947),(1285,309514328670813196232205615135),(1286,1139543212648366288),(1287,596754805902741702082668199969),(1288,19647258394216945615552526),(1289,3121505),(1291,6973580914923319853086),(1292,3514721),(1293,1121528812326420594),(1294,1445708812874547232),(1295,5111761502069282085085689812615227),(1296,1103501769634365555),(1297,24181431311148993462222862),(1298,7464550728467797665528642026471471),(1299,1292586425543950368),(1300,3121473),(1301,707150362641645626),(1302,3383643),(1303,2892123),(1304,8855365002462174257199),(1305,3416379),(1306,2580767),(1308,1134987379708313724),(1310,13960339658),(1311,139103322218696),(1312,123709286899872),(1313,12885844032),(1314,1058459725174530187),(1315,15168036999),(1316,2028404386284037923462673126735878),(1317,16644685902),(1318,3547439),(1319,115462009725075),(1320,3416445),(1322,14315123807345938333762),(1323,16644292638),(1324,139104932528242),(1326,16644571200),(1327,9187460449436949430387),(1328,16644833376),(1329,1139547610090455154),(1330,129758144053362),(1331,19647258394225192422604814),(1332,3383631),(1333,9298167939323516395550),(1334,3416411),(1335,23879015370789649801011222),(1336,139104932921458),(1337,2744607),(1338,1080959577744744497),(1339,1139543210634641553),(1340,132504440135849),(1341,554663635604321152065554440225),(1342,76473745650166570851860680),(1344,990912328639283339),(1346,8265006121920630620221),(1348,19647110820264355939139598),(1349,1013431422797365278),(1350,66196252509633430609363084),(1351,14508844000472858901004302),(1352,1080987069696835665),(1353,14295441555),(1354,132505111175335),(1355,3481969),(1356,9335133493865563725938),(1357,1135030266030686301),(1359,1135039063399211180),(1360,1080987070167130256),(1361,3383659),(1362,114363101986951),(1363,554655172533157426116802183201),(1364,6494024117452704669832),(1365,13392845157603515949088),(1366,120410819051670),(1367,7084382987553988771984),(1368,37783211921949166198521888),(1370,7674750867052342616200),(1371,37782879903088132489469969),(1372,1855518784631537696),(1373,5111746643766496111482519551737903),(1374,864778000343646241),(1375,1121528813467312242),(1376,2170465435547780508135207559380998),(1377,113813212414094),(1378,11142315338119445266446),(1379,3121521),(1381,8265127720761850642528),(1382,132506252443855),(1383,1085484072321990795),(1384,279803768724232379098615513114),(1385,19647258443765338347929626),(1386,1013397887357427826),(1387,103916332540050),(1388,309519165923766777377276010522),(1389,136901345615986),(1390,1058466322848465038),(1392,129207784038539),(1394,1139543212648317098),(1395,5111761502069282085085691826634816),(1396,139104060407989),(1397,94905288935630121780789279),(1398,3416427),(1399,123617277192009961460531234),(1400,76473745587108476802629746),(1401,61057211016662830317445259),(1402,1139547609218121885),(1403,309519165923789306921090277405),(1404,1080943079768596527),(1405,14020088508102268911676),(1406,8892195436922919960721),(1408,120410080493682),(1409,13577366650333239574576),(1410,13893189774),(1411,11584821020907001929754),(1412,116562125750471),(1413,123709890977992),(1415,8855364976076176875535),(1416,120410617782426),(1417,128108205932745),(1418,927847637989056527),(1419,121510196510920),(1420,1135044010866016371),(1421,123709018071191),(1422,123709823377559),(1423,1139547610761887858),(1425,4612172457219889520669),(1426,1080987619922919581),(1427,58337054090517623562469515),(1428,864778000343941153),(1429,132506252378321),(1430,15101173920),(1431,139104060407869),(1432,932353984919879819),(1433,3023201),(1434,14698070130),(1435,15385147569556775731260),(1436,136905372639346),(1437,309519165813032273038830600224),(1438,1058466322915647686),(1439,1013430326775750810),(1440,648548036309671951),(1441,309519165923789313519502458912),(1442,8154384215269987958920),(1443,3579078226246335963158),(1444,27808651491856696322809878),(1445,123709756219537),(1446,14027399334),(1447,76473561092630749182853276),(1448,990912328572190834),(1449,11806479192865420607517),(1450,123709756645490),(1451,9298244509318241820880),(1452,9003002016999626956948),(1453,139102919499930),(1454,13356005721448725102666),(1455,109412682498185),(1456,136902553567369),(1457,136905372598448),(1459,9298086840439994327101),(1460,32342381650910976496230442),(1461,29319698112917294823981070),(1462,104576695564619044209549341),(1463,10551803340134145040406),(1464,7785453852792479875210),(1465,279806791223248854758038175773),(1466,515043509127709532471063355532),(1467,309519165923789306921090285597),(1468,12765709902292852490266),(1469,1139531116543623282),(1470,900821639964467334),(1471,15571108047),(1472,1139539913509396685),(1473,9298276035064046960754),(1474,7674777888649368551563),(1476,27808651491859996669722653),(1477,34155733468823776722993184),(1478,29319698112917294823981078),(1479,13577312604388730871887),(1480,119860996128883),(1481,12987052816778052313120),(1482,1053963273782313099),(1483,27808651491857247890653210),(1484,121510196502728),(1485,55616491349509745386070151),(1486,139103389261938),(1487,76171477279243570774949934),(1489,321263112565330333312722423503567937839244),(1490,120410416423026),(1491,1135044011470069875),(1492,1720455),(1493,72544182901655031775617067),(1494,9150666048725119484038),(1495,37782879876059936313393181),(1496,94904624852840169098043423),(1497,708167596529302768272017711126),(1498,34156139369260888915304480),(1499,70730278001249820706267283),(1500,1171591),(1501,136904969887858),(1502,111225344855148633803726895),(1503,1562802403186180128),(1504,9003002017000365203609),(1505,3579082724898160984081),(1506,76171514199766510232281202),(1507,130307229122760),(1508,435807185773817442327222927495),(1509,16711958697),(1510,869296444452053127),(1511,11806632341641634447392),(1512,1058466873409683661),(1513,136349642842136),(1514,129758144315506),(1515,1139535512979595432),(1516,14631379059),(1517,119860794826867),(1518,3514715),(1520,8707921672962785788108),(1521,139104932995265),(1522,129758144512075),(1523,1032495794575179479632694444058),(1524,123709286867144),(1525,1139527816330846322),(1526,113812943560818),(1527,123709823656093),(1528,24181431311140196295327761),(1529,34155069322960886986653713),(1530,9298280541963685699792),(1532,121510263660744),(1533,53199119357155448965939336),(1534,4612208486017445355549),(1535,309519165923766794971811274812),(1536,124259512262770),(1537,7121168378859754864656),(1538,27808651527870649867649046),(1540,1135044010866090099),(1541,309519165923789306371334471709),(1542,1292568831210225696),(1543,1139544860908806301),(1544,986403230782185611),(1545,827030387353655325477812035598),(1546,581655),(1547,1695891),(1548,136905574146162),(1549,1017937225139748978),(1550,981843547941068854),(1551,1117024664621293736),(1553,13577366650333239771216),(1554,1080981022584717456),(1555,120960977551387),(1556,1022604971449958754996294475818),(1557,9335174027361318961352),(1558,1228883),(1559,16711065657),(1560,8265006138415116664865),(1561,8264852999535111446559),(1562,34155991687204313848217632),(1563,8855364983771751915550),(1564,14697947250),(1565,134155586986098),(1566,544757697290793403921059741836),(1567,8707921650969801506930),(1568,680007),(1569,5111711971772808855189187672096916),(1570,309519165923762284772831928334),(1571,76473450479738995382894798),(1572,8043645193034236903457),(1573,8043708259925788049435),(1574,104576031409769848825667615),(1575,14094164121),(1576,139103053611165),(1577,86446239720617418101612558),(1578,16711491737),(1579,2744641),(1581,8597011493599558443158),(1582,11806353092076122865689),(1583,1139547610761625714),(1584,124259109650546),(1585,16175087817),(1586,1558361475721682970),(1587,16711958729),(1588,1646742),(1589,71032730812567764683939986),(1590,1085495067505336465),(1591,15237492522483032907790),(1592,13288857753),(1593,1017928976990093426),(1594,129206173646962),(1595,1121525511576952946),(1596,98967590600819),(1597,76171219020332286338302129),(1598,139102516559986),(1599,869298643206905995),(1600,127558516850856),(1601,8043618172539877081231),(1602,41875428490876228158385511650449162254),(1603,9298212975317508284491),(1604,554663635604325655665584472097),(1606,76473450479738995181469876),(1607,136904365695145),(1608,309519165923766788373600247825),(1609,71335294236808805858263178),(1610,74962293205176722878677106),(1611,1013424829016227954),(1612,1058466873409265803),(1613,626470506219332373586554446000),(1614,120410751991922),(1615,1139547609687761010),(1616,1121525513992953970),(1617,136902151151730),(1618,1228935),(1619,29319845686869884500394006),(1620,1058459725174284427),(1621,76473745668177119258583212),(1622,129207382007922),(1623,9298240006262598221958),(1624,995408780903792754),(1625,120960977158219),(1626,64079857652130375701569672),(1628,37781330205429360616488985),(1629,1121525513388982386),(1630,121510733349021),(1631,1139544862318362829),(1632,1139531664151781490),(1633,6789108968389117878408),(1634,136904768766126),(1635,1085496717980852429),(1636,132505379938449),(1638,1121525514999603314),(1639,9187537018878160076914),(1640,1135044011469906035),(1642,116009685147786),(1643,1139539913106604205),(1644,136904768495769),(1645,136905372745902),(1646,11806479192865622130720),(1647,9298140911124588765262),(1648,12765628834200420999194),(1649,8855364983772758269967),(1650,11806479192865622065184),(1651,13024518314303406080032),(1652,129206106275954),(1653,139104932823154),(1654,1121523865732325550),(1655,4564002723181297032928555589623839),(1656,1017930623036211314),(1657,7464550728467797728579036809797680),(1658,1139539913106366621),(1659,1139547611097555113),(1660,626468692387795519981942587530),(1661,309514329630138468605683433504),(1662,616531922665428433212449357856),(1663,14295416946),(1664,8855365002463449587776),(1665,1013431426891784306),(1666,8855274878243026100282),(1667,41875550224953368170963243486224515120),(1668,8634062628074497851506),(1669,940939013525403961419945697309),(1670,986399382491603098),(1672,12765561280206480253002),(1673,810745251450986635),(1674,14698070163),(1675,129206643695786),(1676,104579868404599722252656671),(1677,123616834470152191827386402),(1679,4462669911486872350414054800588938),(1680,37783211917454912755327005),(1681,123615100291544634567647238),(1682,11806479192865420779552),(1683,117269494144196338226946082),(1684,12483190842),(1685,122407096840658888262115334),(1686,123709890822301),(1687,123709018407069),(1688,8276094665860160089353458796740640),(1689,98967590600758),(1690,128103306305670),(1691,124806650757288),(1692,5111523776171343925250159546908719),(1693,932356186829086859),(1694,139102986346675),(1695,120960977551507),(1696,127558516859049),(1698,29319845736440270149992480),(1699,98967590600871),(1702,70427603630808318149271692),(1703,139102986313901),(1705,16107069552),(1706,5866708692315268587574),(1708,1581102),(1709,123709890478110),(1711,10551947455322220896270),(1712,1008893188419747873),(1713,827016490425814922734827257910),(1714,1139531116342476954),(1715,8633787881006215995425),(1716,13288923274),(1717,8265082710607321956496),(1718,98416425255046),(1719,594281946773462707135102500895),(1721,10551893411576601034759),(1722,8043618172539943247899),(1727,12323321301549594304543),(1728,981872140075745370),(1729,124258102919302),(1730,8043645190835213647905),(1731,11806208973588706598929),(1733,76171182131344440615600298),(1734,106115288629401),(1735,15168299174),(1736,14228750535),(1737,124258706899078),(1738,71334740861516985543000203),(1740,1695894),(1741,15570952358),(1742,1012654900665982928595003260938),(1743,15167774855),(1744,136905372745894),(1745,11585118260682304167978),(1748,981886976972283931),(1749,129207784546474),(1750,927828394320977935),(1751,13577312602188029632529),(1752,34156139261156903793131568),(1753,13577312604387119996975),(1754,990912328102273181),(1756,12987070831177165439005),(1757,13960339654),(1758,1085496717980573866),(1759,10403102867),(1760,12322934001327489499150),(1761,390660774542806199975480254115423709274138),(1763,1121530461661241528),(1764,7600923336362504347663),(1765,1053944571010342955),(1766,837768498281513018),(1767,15101296673),(1768,810742502202261534),(1770,864790096045736000),(1772,7416311777694326096007),(1779,1139543212648366256),(1781,12322906976431257542726),(1782,12322906976431257542670),(1788,115459325362322),(1789,123709286916241),(1790,136905372827824),(1791,990912328102027403),(1792,1058466873409249419),(1793,12987016787981905813536),(1796,7416460396482029322385),(1799,15638225106),(1800,9335137998015416565948),(1801,1139547610761617589),(1803,10604142622),(1805,1139547610761887925),(1807,12765628834750780792858),(1808,11585037196439035723823),(1810,1139544860908757149),(1812,86441553765684210439553055),(1813,13355929156955920621615),(1814,9298140884736309698590),(1816,7121294485151041167390),(1817,127558516957352),(1818,12765556771658043711519),(1819,8782530966338704681682979587874833),(1820,8892344068353730928655),(1821,9187347845151808798750),(1822,129203220398110),(1823,1058466323049701515),(1824,37783101309053563100954672),(1825,1121511219872071829),(1826,139104932765880),(1827,1080977166776803382),(1828,129758144315435),(1829,136903225057464),(1830,9298240006267967250602),(1831,8855148803289835233310),(1832,6789217058629136621704),(1833,927828388281180175),(1834,792352958149339777467081490464),(1835,15200680128819680116784),(1836,86869069873182),(1837,16711688361),(1839,75264672261088106744578187),(1840,810742502202212376),(1841,1053941280395296874),(1843,927840490828922958),(1844,1008905284121591904),(1845,136905372401833),(1847,1139547608614240440),(1851,1121528813534429352),(1855,8265123242997524987979),(1857,1121528813534380079),(1861,1008893188151312417),(1867,279803768724178316658479456278),(1870,11806425149670160719904),(1871,11806208974138932191257),(1872,9187311814154826997899),(1874,41875225666782005104206695762565955729),(1876,8855301948225745174700),(1878,4868293345967603203088656224075916),(1880,8744693534779314937998),(1881,5801308950768048777645503533146144),(1883,1058470171944280203),(1886,106390084321065885076029457),(1887,21763284487978060213207046),(1889,123708950970513),(1890,123705796829329),(1896,123709286514833),(1897,117570471175457090184601610),(1898,792729752825872427),(1904,13578425000094364835885),(1913,123709823328401),(1915,9298276025712023183453),(1916,10551893420373096783894),(1917,14020088509750865256508),(1920,136905372442797),(1921,136904834940982),(1923,66800715464475091397607563),(1924,139104932503705),(1930,1062978719373934731),(1931,279807093454708262015361998880),(1932,104576695564622343550132250),(1933,9298140877039728304144),(1935,8855419025868774957083),(1938,309517351944682983435171766286),(1939,118479157797546218477649944),(1941,16644276252),(1942,66497856833787026402918545),(1943,792357796324418850233786949664),(1946,134702188298408),(1948,981886983952621703),(1952,66498483964537087903039633),(1954,66196547657538609962229900),(1955,55617266144289887205113992),(1957,23878388113937700028153887),(1959,62870046285209169762017416),(1963,8855491110951476633678),(1966,7859141725703172726920),(1967,810742502202245148),(1968,136905573605529),(1971,9298212975316300472413),(1975,616566986052623280678301663376),(1979,1139547611097333965),(1982,13614206068893428342816),(1983,98967926169768),(1985,6862891410292029530143),(1986,32342344752912628957028366),(1991,1116991675178483767),(1992,869293696008462448),(1993,3579078221848289452046),(1994,16644784218),(1998,9150666048726998777990),(2001,8855491099955487432747),(2002,16913465468),(2004,41875550106091177529371455989481717774),(2005,10551974491763392094230),(2006,15771877406),(2007,136349105971216),(2008,136351924568119),(2009,16644522042),(2010,8855148809893817745441),(2011,8670956114573656211590),(2012,8855301930079440609313),(2015,16644964464),(2016,981883686357368922),(2017,711654513232846881),(2018,869295894763380881),(2019,9150566947541339070491),(2022,9298275991627162722397),(2023,9298086840441269624910),(2025,2398328957001978265617),(2027,9298240005716868702286),(2028,940910601039015841510602686524),(2029,465519862336850895076083253388),(2030,9298140900131283918875),(2031,8043649714780571410522),(2036,708167595791243854139286085654),(2039,9298212957725321977899),(2042,1058470170803527819),(2045,66498041368780108440174737),(2047,1135039612953567401),(2049,58337459990950886725853323),(2053,7121285486749087408281),(2060,8043618171438351753274),(2061,981871590654828571),(2063,9297870667660967288857),(2065,67706967192906584519057504),(2066,37783101309046414865981457),(2070,11584825526706189361181),(2082,114852565058373787260248124),(2088,56825306493165181198278796),(2089,8265069192108837552161),(2090,1139531116342124698),(2092,62871558931738411075223692),(2096,7084401006901038776476),(2098,856725236946700783730016108570),(2099,1085496716705276043),(2107,986399382424469655),(2109,7859263322892843270280),(2111,990912328303599755),(2112,13892665478),(2115,1013430326843285711),(2117,13355924648406880313391),(2119,702645114417717281),(2120,15101198369),(2122,7637672709877644050571),(2124,115462211027079),(2130,9298280541963685740718),(2132,123709823377561),(2135,123708481208477),(2137,124258706776198),(2141,1414215499172503602),(2143,5111761487557965824537955056091168),(2145,64078972100324597892792456),(2152,12765561280206010277919),(2154,27808651527885493341773846),(2161,16644915306),(2162,37782879758955350617096239),(2174,8634085138376321482785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1766455820310dd 0x1936459820310e9 0x32a43ac835b0369 0x274a00bc575002e) (w 0x1dc454b81e71c9e 0x26a42f887f90fe6 0x9ac54f85cd1ac2 0x169c32e82730502)) (q (w 0x242d18659169a 0x2914034806b1822 0x13f456e8091095a 0x96432d41b5967a) (w 0x144c4f181b504aa 0x2b742568b3d0066 0x45c09b80170a8a 0x33546c740178aea))) (q (q (w 0x5c2a7860b036b 0x12b469d871e895b 0x5c2a7860b0aea 0x12b425781b4895b) (w 0x6d600b854f0c16 0x335439a8b4d0a31 0x322256c5751b76 0x122c5bf86b70e0e)) (q (w 0x322289c5470a32 0xa0430b82970e1a 0x1a1e1ef83dc8a33 0x38b44608fa915f6) (w 0x206c0648b1f14a2 0x117434b84d709aa 0x14643108b4d0c4a 0x364c72786bd0d6e)))) (q (q (q (w 0x1a405d806b0012 0x12b400585130122 0x151c1ea89e31176 0x22e445481b5022e) (w 0x36ec27e88b5002e 0x24e205dce170aea 0x2432289c97b0bee 0x146637789150bee)) (q (w 0x108c249841f0b36 0x14843058d931a76 0x2e4422d88e51ad2 0xe42118d928d97) (w 0x146420f883a8eb3 0x1c43728d930eb2 0x2a8405384fb0926 0xe40a988e50d96))) (q (q (w 0x2ec29e81371ad2 0x116c00b860b022e 0x15d45c885670ad6 0x1a6441d4519836a) (w 0x1a459846cb83ea 0x182c28c8d8e8eb3 0x1c347d74519802e 0xa044e68297109a)) (q (w 0x3efa386c2730c2e 0x59454b870b144a 0xf740eb876d080e 0x244035806103ce) (w 0x1c3431086930c4a 0x1af435b841d017a 0x13f421180091b26 0x1b942a38acf1b76))))) (q (q (q (q (w 0x45c00581530336 0x15d400b80bb0a32 0x108c1404793826e 0x1a4c2468177052e) (w 0x202e6dd800b0d36 0x29d450886bd0d0d 0x2dc03585e11b26 0x2c123880b0122)) (q (w 0x36ec27e8547159e 0x1e4c0b48759083a 0x151c05d81b5026e 0x2c0a985750a32) (w 0x307c3104169822e 0x36ec2118adb0502 0x2b3c005813504da 0x1941ee41358a8e))) (q (q (w 0x1c32032c19b03b6 0x2972123c009017a 0x91c34980911422 0x2f403283df0e16) (w 0x364c35e86b7083a 0x2c6dd84230012 0x16e2032c547159e 0x58409a806513c6)) (q (w 0x4dc0b4815f02c6 0x14642a380bb0aea 0x19608b800b02a6 0x1e411790591731) (w 0x4d64f180a709ea 0xaa403986bd07b9 0x17742038423160a 0x66c2a384f909aa)))) (q (q (q (w 0x36ec5a68bf882bf 0x107405e8a8f04e6 0x57c04880b70012 0x4d62a38acf026a) (w 0x177c25284d509e5 0x6d409b8065026a 0x15d428c85470176 0x19608b800b02a6)) (q (w 0x29c47d990d51f29 0x135422e85dd0916 0x151c29e85a71b76 0x242498d3a826b) (w 0x1dc45168fe90b22 0x57e2c987f90fde 0xa3419183eb0e6d 0x308c5818afb0126))) (q (q (w 0x3f743b88a9714a2 0x33ac3fc87f30fe2 0x25d47ca85f1194e 0x25cc4b788571256) (w 0x57c4a888d712e2 0x14f46dd84fd13c6 0x332049c547159e 0x1c2c00986b70656)) (q (w 0x396c1dc90031946 0x25ec78d8629127e 0x36ec67589e31536 0x25bc49589751f2a) (w 0x24c2a38acf12e6 0x45c0058153026a 0x6d405d851900ca 0x57e09b8575002e)))))) (q (q (q (q (q (w 0xc741e783951099 0x2ec20b4c6971756 0x5a448e8993072a 0x1d3c1398d9b0c4a) (w 0x240c68b050122 0x28cc54b878f1a76 0x17dc3b4876d0926 0x33ac49c41699382)) (q (w 0x91e4968fb30b5a 0x17dc0b4849309e9 0x2b3c29e815f048e 0x19409a80930a8e) (w 0x5c0da80bb0a32 0xcda00bc1370aea 0x117200bc01709fa 0x13d4252806720b2))) (q (q (w 0x364a032c9e3014e 0xee438586b7083e 0x1942cd86ed10ca 0x54c00b81f50042) (w 0x151c2ba81170016 0x14642a384ad0a32 0x12ec84384f8802f 0x24e00b85750e6a)) (q (w 0x1eb405f84231199 0x124c30081f5047a 0x14f459e84f311b2 0x1e9c0a980910aea) (w 0x45c00b80930066 0x29c278865a814f 0x45c019825504b2 0x45c00d40938126)))) (q (q (q (w 0x5c27c81b10a8e 0xaa00dc5750126 0x147c22182430dde 0x2ee38585f4814f) (w 0x6c0a685fd014e 0x6c45cc85470ad2 0x24c27c84fb0a2e 0x151a00dc0170aea)) (q (w 0x15d45c281b10bea 0x2e12049c0170036 0x17f2053c01b0aea 0x151c2b38a5f02ca) (w 0x24c05381b10a8a 0x6c0058153002e 0x59405d4093822e 0x2e642a385690bfa))) (q (q (w 0x34ec27c85170362 0x2c0a98093016e 0x45c2ba80170036 0x6c42b38b1d002f) (w 0x6c58d80168037 0x24945bb894c8037 0x22344a08945128e 0x261c3018c668127)) (q (w 0x169c2a38ceb08ba 0x2a8c2c886ef0182 0x14f45e787a9145a 0x2de1168ace814f) (w 0x25bc4bf80a71302 0xbdc25784b1094a 0x250443b83a10aea 0x124c00d8017122e))))) (q (q (q (q (w 0xcdc11683d4814f 0x1df416189228177 0x28642c885f30b5a 0xf0c0de40bf97ba) (w 0x148442680bf0f62 0x12bc27c891509fa 0x5442ba88c9016a 0x5c08b853d09c6)) (q (w 0x2ee05380bb0926 0x397c46483a110d1 0xe940a885750e16 0x5c08b80bb0736) (w 0x15d405b868e8177 0x2de05d890f002e 0x2ee00b81512101 0x297405fc4cb1241))) (q (q (w 0x371c0648fbf026b 0x13f40048281052e 0x182c35b869b084e 0x78419b86932166) (w 0x2ccc75e415f816a 0x12c40af41659606 0x29c00b81510176 0x52c00b8421016e)) (q (w 0x7c427d40a7802e 0x29e00b80a70aea 0x20245cc856b0d31 0x108434e821b0a36) (w 0x15d427d84f91586 0x2d405381f50036 0x5c0a580170176 0x6e2878164802f)))) (q (q (q (w 0x924053c2b703a9 0x1c6c36140b58462 0x15bc0b0812d0dd2 0x2d205bc1db03aa) (w 0x104420486e9025e 0x248a05acad70d86 0x245c48a890d00ae 0x1fa205dc8a90042)) (q (w 0x1bbc05d415f802e 0x4c0bb80491522 0x10340018d2d01b6 0x92420483fb0822) (w 0x115c0408a8d03aa 0xac05d41658462 0x3e54432805682d3 0x1bb47d28fb314c2))) (q (q (w 0x1bbc00185fb14ae 0x59429a823102d2 0x54c66c815f026e 0x32f454041698016) (w 0x34bc54881690a8a 0x14d480584490822 0x124153829f08ba 0x57c0b28231009a)) (q (w 0x2c0a98167026e 0x5962ab8002809b 0x1fc03c841f0699 0x1348018c7f03aa) (w 0x2c0a9823102ce 0x5dc59380da809b 0x2c0a98231009a 0x59e5ec8002809b))))))) (q (q (q (q (q (q (w 0x32740b4c60b0551 0x133c22e81670966 0x3f1406181db00ea 0x1124195807f05ca) (w 0x336405b41678462 0x2c0420e905500ce 0x5a2033c2310a9e 0x2de00584a91f6e)) (q (w 0x12420b4c1cf0b45 0x170c65e853720ee 0x19c05b816903b6 0xa8411d812f02c2) (w 0x112409680130662 0x17d2033c23102c6 0x3c1c0ed40b799b2 0x11a424841698102))) (q (q (w 0x20429b845d036b 0x2dc00181db0bfa 0x4c11d82a100ce 0x57c118844902ce) (w 0x4bc096816102c6 0x19e0058153009a 0x14dc63f84690c6d 0x1d2040c2310bfa)) (q (w 0x59e70084a9059a 0x3e544308ef710f9 0x1bb48718a611496 0x1bbc410422d94ae) (w 0x12ac03a84e10c9e 0x14dc0618e5b045a 0x11740b38a910176 0x4dc06185fd0102)))) (q (q (q (w 0x31fc20684110462 0x5840af841f07f6 0x2c0a9812f025a 0x7340e883fb15ae) (w 0x2ffa040c04d00ce 0x3e547df8fa51dee 0x1bb48718a611496 0x2ec1ef80b50a7a)) (q (w 0x13f42fa83fb0822 0x2a7c2d1865918aa 0x3ac4ea85fd00da 0x73404083411552) (w 0x10442068c7f03a2 0x4dc026816100ce 0x57c00581530462 0x2a4411680ba809b))) (q (q (w 0x19c37783be80cf 0x17f466c8a910176 0x5dc02482a70532 0x71c63f81c301b6) (w 0x6741188411081a 0x23c87140678336 0x292c7ca8fb318ea 0x36b454880b719b2)) (q (w 0x206224830f0012 0xcc40bb81c50bfa 0x8ec224829f0542 0xc1a05ac231076a) (w 0x20411684e10c66 0xbbc7e28d4f0a6e 0x6bc2fe812d0026 0x1bbc20f800318ea))))) (q (q (q (q (w 0x206118844900ee 0x58c1dc80df035d 0x19c0cd819d0462 0x2c0a9815f009a) (w 0x19c05a8081026e 0x6740cd806f00c6 0x54c09b804d00e2 0x233a026c15f0016)) (q (w 0x1bbc01680130c5a 0x112420e8077067a 0xa033cc7f0462 0x1fc01681df0366) (w 0xee406d85f5083a 0x8c463f806702c6 0x20843048ffe80cf 0x1044735826d0bea))) (q (q (w 0xd0c20e83630892 0x8c4033826d076a 0x2c0a9815f009a 0xee437687be809b) (w 0x19e026814d1192 0x1a8203bc14d04cd 0x13545ab407f998e 0x2d657784348103)) (q (w 0x20d43d4842d0f82 0xe4c48840b7862a 0x249c20e893b13d6 0x1ea40f3864b0566) (w 0x1e444e48aed0ede 0x30e228844d0f1a 0x24420afc3991221 0x24ec0af8a890722)))) (q (q (q (w 0x27d449382ff083a 0x107449d40c38186 0x30e061831b02bf 0x256c3a4839b101d) (w 0x241c63d41678dda 0x57a0e2d0a51bfa 0x30e061895702ce 0x57e3f480171b31)) (q (w 0x10740b3c17d124d 0x59e2118166838f 0x2af4104821312a5 0x22bc18780a10186) (w 0x249c4ad8425043e 0x24ec0be86ef0dda 0x71c4a781670012 0x6640ec40c382be))) (q (q (w 0x113471a41c7997a 0xbec10f41cd889e 0x1bb4304895b0c5a 0x59c06189550dde) (w 0x214c76289528187 0x22bc55e82050412 0x10940b3c1f51276 0x8160af894e83a3)) (q (w 0x74421288af0c46 0x1bbc49d80c312ae 0x84e09b8b3483a3 0x214a0e8c1d111f1) (w 0x26c4a984fd0432 0x13b44d884e7115e 0x866226844b136a 0x1aac2e285c91939)))))) (q (q (q (q (q (w 0x2bb4322865d0e46 0x113436882190fa2 0x74210cc94f08a2 0x422c4aa41d1883a) (w 0x7344a883f30c12 0x26d43e88a6d15da 0x249c228844d0896 0x8b421088ae845b)) (q (w 0x8b647c81d10dde 0x249c872821912b9 0x255c47c831b03a2 0xaac6d542198186) (w 0x2574480879d08ba 0x25540878bbb0c12 0x8b449d831b0432 0x255c37786ed12b6))) (q (q (w 0x74449388f90186 0x253a0e8c20509c6 0x4dc3e98d991362 0x59c0e685f70fce) (w 0x107c2138927115e 0x113c226844b0846 0x1bbc0e880c312ae 0x1854538895c82cf)) (q (w 0x1f4457689a716ba 0x25540af894f1362 0x112c21183f30c12 0x30c4ab8451089a) (w 0x2544376895b03a2 0xfca0b3c6ef02ce 0x11720e6c6090846 0x1f845928ccf09a2)))) (q (q (q (w 0x223c3048c771776 0x16445ae85b112aa 0x139c3e88a6d15da 0x254400185f909fa) (w 0x113c228844d0896 0x253c0e880c312ae 0x1bbc178895d02be 0x59c4a986ed12b6)) (q (w 0x108c23483068187 0x254c0618b55134e 0x1bbc376895b02ce 0x16b44f440c383a2) (w 0x7461f2902c82cf 0x8162538b710b41 0x307a061c0c31221 0x12dc55281b10da6))) (q (q (w 0xba45328dab0ce6 0x31cc1bf83d70bce 0x271c14d86bf0d8e 0x18246cf800d0016) (w 0x131c37a4219835a 0x11644528c1b1942 0x3caa116c9c70c12 0x29747d28f951a42)) (q (w 0x109411b86c91c7a 0x111461f83490d82 0x464352854d05ca 0x1bd46d585230bfa) (w 0x57c0018ce908ba 0xa6c10c853d045a 0x9fc0058609138e 0x1b4c5f44119835a))))) (q (q (q (q (w 0x46408e8633199e 0x6b44e3829b0c12 0x1bd40208d468233 0x57c0018ce906ba) (w 0x18240058119021e 0x4660d689c70536 0x57c22e80031625 0x108c1848c611b56)) (q (w 0x18246c189c7035a 0x18240ee41198232 0x1b4c60c41dd8232 0x151c0ee421983ba) (w 0x1f4c4da8a4a845b 0x38f471c81e70eda 0x10942fc813703ea 0x31cc5cf857b0bfa))) (q (q (w 0x2b3479a86311a82 0x31d4249845f1b7a 0x77445288850232 0x86411686090d7e) (w 0x18fc7198c728487 0x2994121868b04d6 0x18240ee84591b56 0x306a10cc22d0432)) (q (w 0x86400884b709de 0x77408c8dab18ea 0x2c9420b42198c12 0x17f421f83d109de) (w 0x1b5c3938d3d0bf2 0x221410c8ae50cee 0x299463a81dd114a 0x1f820eec1190c12)))) (q (q (q (w 0x27ec2fc42198362 0x1194251845c845b 0x4643048219045a 0x13bc2fc421997aa) (w 0x86422d888517c2 0x86608c860917aa 0x182445283d718c1 0x9b464041dd83ba)) (q (w 0x862116c3630c12 0x4620eec1dd178e 0x79208cc1dd08d2 0x36720c5c09d0316) (w 0x17e209cc0c30272 0xc67541dd9bf6 0x90e3558a5c8433 0x9423c805f1d7d))) (q (q (w 0xdd430f8b6b01fe 0x30c28280a10ebe 0x17e60681e2804b 0x3a7a123c9c303c9) (w 0x80610081a51372 0x2844db8a691825 0x9ce2a2845c8493 0x952046c2450119)) (q (w 0x1f2c0f142458aa6 0x21440ff88ac84ff 0x2082146c84310e2 0x1e5443142978c12) (w 0x407c10181ff130e 0x85c1e141ff9182 0xa6e634845c842f 0x12ac2bd8ca50489)))))))) (q (q (q (q (q (q (q (w 0xa6c6d5867517aa 0x2e0a122c609173a 0x1824008855319e2 0xd8c309822c854f) (w 0x20841368f9c845b 0x115c6d582c7045a 0x182463985470536 0x8b665282a7195e)) (q (w 0x8b214dccff0535 0x19c465784d11fea 0x3294153829b0c12 0xa9c12a807317aa) (w 0x182414d8dab194a 0x12ac6668cba80e7 0x91403986090536 0xa0413582ca80e7))) (q (q (w 0x1b1c1df835f0612 0x9542a983610eae 0xa6c6d58ca500e6 0x109445d40738c12) (w 0x91611088fe845b 0x10214dca59133d 0x33ac7b34041988e 0x1b2436042a98b4e)) (q (w 0xb0e29c8b18856f 0x10464642cb96c6 0x177c26a807c8083 0x278c42542fb8006) (w 0xe423981ac85ff 0x3c7c14241ad994a 0xf7c1fe8407128e 0xc3b18fbe8613)))) (q (q (q (w 0x53443d891d0612 0xcc25d81511176 0xc260d6800b08e6 0x2420e8935036d) (w 0x217444d84230f2a 0x21ec48e87510862 0x217a0dbc9671176 0x9f42d687751a22)) (q (w 0x11844c087c50406 0x37b427e84750bf2 0x108c0048ce3136a 0x26dc53687d30fde) (w 0x267c0db87690eda 0x259c00184990612 0x54443d88bb0976 0x262c09b8033029a))) (q (q (w 0x11cc00c800b12ea 0x329406181ad1326 0x20bc1518172836f 0x412184c1270466) (w 0x6ac3dd41058c6a 0x2d2c42e41a98352 0x3ed40fe81f91302 0x119a0fcc89b1176)) (q (w 0x12e2191c91d0dde 0x2c045888609182e 0x2474377855507e6 0x3422195c3230022) (w 0x15543638609182e 0x440068d5313f2 0x8b2191c32b0646 0x7e44ac432b8412))))) (q (q (q (q (w 0x2602198c8bb1136 0x22ec0fc82090ae2 0xcde0a3857a83f3 0xcf67d58a3503a1) (w 0xd0e4b38ded1325 0x24741aec6ef0cf1 0xdfe0a7807286eb 0x337210bc3a1042d)) (q (w 0x17f21e1c5ad143a 0xf56300812105a6 0x51c1ebc5530af5 0x247c1ef828487d7) (w 0x175c3688c0f0e4e 0x8e44a3823310f6 0x24cc48f8cb887f7 0x241fd899f0846))) (q (q (w 0xc8c48e88bd1fa6 0x8cc43d83751176 0x8dc42e8239128e 0x8cc1e0839b07aa) (w 0xa6a1e0c3d50472 0x3f4c04a429b87ce 0x8e44a3887b0742 0x247445e823710ba)) (q (w 0xdd445d83d50466 0xa1414d8fbe87f7 0x24741fd8933123e 0x8e443d89470782) (w 0x22ec19183d50466 0x1234300429b86ea 0xc26417830900a2 0xa6e48e86ef0535)))) (q (q (q (w 0x267a1e0cd5307d5 0xbc44c9896716da 0x29b47df811902be 0x25d448e84310ed2) (w 0x62c09c43d590f6 0xf041ea43fb83c6 0xdd445d829b1136 0x165214dcd530646)) (q (w 0x1da43038a6d0982 0x16b40f18c05194e 0x267c10185810b0a 0x4540a389ff10f6) (w 0x262c07b857b026e 0x26041ba88bb12ea 0x3efc19185530536 0x10441428946822b))) (q (q (w 0x169c4cf876307be 0x226c3f785ef10be 0x4f40f18b47136e 0xcdc43d43c18406) (w 0x154c7df81150782 0x22ec1918975123a 0x45614d898106ea 0x2b021e0c553023d)) (q (w 0x30c39c43d58186 0x105e061873a87fb 0x2952216c0c30f69 0x30c3e044318186) (w 0x110e0618774887f 0x1cc2222c0c30e59 0x30c1bb444b8186 0x113606187c886ef)))))) (q (q (q (q (q (w 0x348a227c0c31a55 0x30c24e44518186 0x7e061801e88cb 0x2922233c0c31da5) (w 0x30c0c244738186 0x11d6061866c830b 0xa3a02cc0c300b1 0x30c219428f8186)) (q (w 0xe2e061838a8867 0x492248c0c30b11 0x30c69841258186 0x128e0618dc2893b) (w 0xdea252c0c31c6d 0x30c18b437b8186 0x2de06180b6862f 0x30e36882a501ad))) (q (q (w 0x1d8c2c5815f0005 0x8b2061c99f0186 0x35e00484990492 0x35c116c15f12cd) (w 0x264a06bc6091326 0xa96249849917aa 0x24212824905ad 0x9241648a648493)) (q (w 0x264a124c65d054a 0x12b624984991fea 0x1afc36482490e25 0x259c2568d450a7a) (w 0xd840db871f0f76 0x1fbc2d6858b01ae 0x30c42f87f114a2 0x185406e40c38846)))) (q (q (q (w 0x182416740d784d6 0xf7c21183dd01ae 0x267c36485ad1562 0x1b1c4ff86c30022) (w 0x247440b8df90742 0x21ec20e8fb9128e 0x35e5d4816d0aee 0x37ac16a80b70571)) (q (w 0x1f4c5b48c5d0872 0x1f9c51682710f66 0x16443c487fd0fd6 0x12fc24c8433085a) (w 0x11a4039845d1326 0x238c4c5857d08be 0x16b41d085850b02 0x2dc2128152816f))) (q (q (w 0x154c29e87bb00aa 0x33ac4cf891d0a8e 0x21ec2c584e30006 0xf1420e89471f72) (w 0x2de116858b036e 0x7e42bb845f11cd 0x12bc4b384251176 0x1eec2d281370926)) (q (w 0x251c61c81a9166a 0x5b6191854f083a 0x21743eb87b3042d 0x17e427e852509ce) (w 0x247424c84230012 0x264c22e89670006 0x21ec039846902be 0x5b44ba841d128e))))) (q (q (q (q (w 0x15ec2a3857d08be 0x7e611989ac8353 0xbc42118b2d0012 0x3efc0b680032152) (w 0x15f4039846908ba 0x57c0d4857b0a8e 0x373c52080028353 0x15ec2a381a903ea)) (q (w 0xcac4a341a982da 0x338c04a42179302 0x267c2d68831084a 0x1264001898119d6) (w 0x57c4b380731326 0x3efc0b689750352 0x3cbc62b8dec8353 0xe841158223161e))) (q (q (w 0x259c48e887b02a6 0x7e2116c1f50536 0x264c0fa822d0296 0x17e408c85fd09fa) (w 0x7e60018ceb12ea 0x156c32e82a50b21 0x17c4281849106ee 0x29b452887ef04fa)) (q (w 0x22ec77c8769136e 0x4dc4c581550296 0x3c7c08a422d8b5a 0x2dc45d815301ae) (w 0xc675899f045a 0x85c06189670de6 0x3efc0db81f91302 0x6a40af84230012)))) (q (q (q (w 0x5b44ba841d128e 0x78461940b7884a 0x35e0f08d748187 0x982026c0110099) (w 0x17a41e440c38186 0x5b61038720822b 0x21320d4c68d1449 0x243c48689230c52)) (q (w 0x5ca0dbc91d1236 0x7e62b5907b16fa 0x22244918af7122d 0x1682116c91b121a) (w 0x2f347a342498a9e 0x3ac1a0833b11e2 0x218c4a68043010a 0x261c3f682070412))) (q (q (w 0x117459688c103ea 0x33fc0fa8a390c36 0x9861eb81ff1102 0x9841eb8bb91471) (w 0x321c289426184ee 0x25b42bb853d0a9e 0x188431983071586 0x23044408fa503fe)) (q (w 0x534019803b0072 0x6b4652813702a2 0xc6404d82fc8067 0xee21688048073) (w 0x546316832f0595 0x22aa0ffc60918e5 0x253214dc9250412 0x77a152c8c10412))))))) (q (q (q (q (q (q (w 0x89215cc083082a 0xb2e3fa879b0dc2 0x284167c5050fc9 0x16b451389f085fb) (w 0xf261638f148657 0xa421ebc14f1a29 0x10e4313836f08fe 0xf763d487ef086e)) (q (w 0x10b63898a130be1 0xfda256c345110d 0x10cc18b87a504ba 0x97609d85ad0b56) (w 0x118424a87770861 0x1fbc53484eb09d2 0x10d4190825d0be2 0x79c09d81570872))) (q (q (w 0x1ecc3b8818b13e2 0x14147c985850b02 0x18ac23a8b8e84bb 0xf7224ac3270642) (w 0x10dc34b869505c2 0x26dc00287a9092a 0x1ddc40181e508c2 0x10c422185ad0b1e)) (q (w 0x13a46f6827d0be2 0x1f5c3fc882509d6 0x14142c2858104ba 0x37ac23a8694800b) (w 0xfda12ec7d7104a 0x10e41d381571382 0x9743d98771086e 0x1a5c3b381e282af)))) (q (q (q (w 0x4e420b862b030e 0x11840ab825b04be 0x110c3bb87a51006 0x16bc2d5837b0866) (w 0x14142c285810b5a 0x55e002809f013a 0x96e2f88a2f0935 0x42609181090ed5)) (q (w 0x248c32e85ad0859 0xc2c02d8dfd09fa 0x1d2406e86c9053a 0x48e48e8f030fea) (w 0x9761e387db09d5 0x97e49f818d1249 0x27c0a1c44b0285 0xb860c589f11382))) (q (q (w 0xe0a1e3ccf51235 0x22aa1c1c14d0086 0x32401043f79f06 0x2fb4056442d8406) (w 0x278a218c0f116ea 0xcec3778431044e 0x841db8e3b0106 0xede0fa8e8b083a)) (q (w 0x3744369863d08b9 0x10c6651870b0e1e 0xd7e1af86d50d85 0x3d46a682991b35) (w 0x154c1af8dd10682 0x14540428501015a 0xedc7e286ef0862 0x840fa8e8b1f86))))) (q (q (q (q (w 0x108421682030bd2 0x396458a8812815b 0xc3c71d8a591182 0x283c61b86ef1176) (w 0x2b40108e310892 0x3f0c399841d0bb2 0x80c71d81f50bd2 0x20d214cc421085a)) (q (w 0x11bc38a86051852 0x1c2432686c907e6 0x18d445d89a30566 0x3eb40be88b905ae) (w 0x11241ef8a1706b6 0x10ac71d82990682 0x176405688b10042 0x3a2c7e18733083a))) (q (q (w 0x7d421684210bd2 0x11bc00142038406 0x1bbc14cc227187a 0x80c137840d0106) (w 0x10847458fc3083a 0x840fa842d015a 0xd6c65140ad8bd2 0x80c72d8e608407)) (q (w 0x278c1b34203815a 0x20c1138299187a 0x80c137841d081a 0x3a2c00081f506b6) (w 0x60568fc30bd2 0x2b40008bd30041 0x2b637680208003 0x2182000c4210001)))) (q (q (q (w 0x408a101c89f0416 0x26ea1afc4491f8a 0x35345ba8a71174a 0xa6411389e3187a) (w 0x10ec73480830dde 0x1074530835f0762 0xa66010800103ea 0xa640008e5b14c1)) (q (w 0x328c53042998f2a 0x1e5473483678dde 0x8414c83410676 0x1bbc16940018002) (w 0x842fe86011d86 0x108400080c303ea 0x170c5ed86008003 0x22c0fa82111a5a))) (q (q (w 0x10840008e8b0c22 0x10840008e8b0bfa 0x2f6c108400183ea 0x9b4395408b9a5a) (w 0x280c20e8a0706c6 0x6c40a3814d0ade 0x18042fe82d3192e 0x30e0fa800106b6)) (q (w 0x406186ef15a9 0x992061c02103ea 0x5d4108c14d009a 0x402483b51986) (w 0x2142ac429983ea 0x5ac0b180eb01e6 0xb4e22481af025e 0xae609382b90029)))))) (q (q (q (q (q (w 0x1e422e8463018d 0x320c2be81db010a 0xb4c09781631772 0x11241d782b9035e) (w 0x23c215cc411083e 0x11240ed83af0106 0x102420688f08683 0x1a40a382608763)) (q (w 0x43416943b79906 0xebc47883b70106 0xae41d884490682 0xd060fa80010532) (w 0x347c086806905a5 0x3f04034c08303b6 0x4367ef8449075e 0xebc734840d00d1))) (q (q (w 0xd0408685ad06be 0xa640fa80010186 0x2ee413340698b4e 0x6642248d8d021b) (w 0x1bbc1f94341833a 0xede010835f9a6e 0x99a215c001075e 0x6741a0842b1792)) (q (w 0x112403482990332 0x31a1a0c00103ea 0x121423180f3083e 0x58c5e6845d0afa) (w 0x20c03c812f02d6 0xd040ed8ffb010a 0x169c0fa80010892 0x1024206835e818f)))) (q (q (q (w 0x8403480c701e7 0x3cc01040698532 0x363422440c78532 0x3ce00081f5018e) (w 0x99c021810d17f5 0x5ac50080f4821b 0x6740ed81d5197a 0x3cc041810d009a)) (q (w 0x7d406384490002 0x49c70481c681e7 0x406380f3028e 0x36fc82840c783ea) (w 0x51c09380150106 0x3a9464180ee802b 0x117462889e3010a 0x15f44d0856702ca))) (q (q (w 0x3d2077c1af0af6 0x3ce0e7816513c6 0x20846418f2d1a6d 0x155c07982b905a6) (w 0x3bc097816b0af6 0xebc00a8a070772 0xebc00a80670892 0x7d400080c30892)) (q (w 0x235200ac0c70532 0x7a40508c73002e 0x2f9c20f87690012 0x3c69b81370dde) (w 0x3bea033cdcd031a 0x1d0c41a8357056e 0x34dc86887eb145a 0x19c6168dcd031a))))) (q (q (q (q (w 0x3f7c56b83b11cd2 0x10347188c7f0e4a 0x541ef84110812 0x30c0108069018e) (w 0x2e6a00ac41d0532 0x51c0b94067829a 0x1340b94069825a 0x4b4033806904d2)) (q (w 0x2a5c6794067875e 0x43443f390811c9a 0x1b1c66c853d0c4a 0x23c42d6830f1042) (w 0x4c2f38d371efe 0x14b47c74069801e 0xedc7e0835b00d2 0x37347c88dd11cd2))) (q (q (w 0x4061841d00ce 0xd1c14c81f50042 0x39a200ac0150676 0x19e7af8dd103fa) (w 0x1a6861907b0af5 0x11241dc81fd14c1 0x5411d80670676 0x31e00081f50186)) (q (w 0xcec22483b91e55 0x411d806703ea 0x31e06380150186 0x11a40a389e111f5) (w 0x3be2a789a7166a 0x11241dc80c70191 0x7d411d80670676 0x5406180010042)))) (q (q (q (w 0x20da079c43b018f 0x1c2c0af86250d92 0x5f466c88bb05ae 0xfdc2dd80c91f5a) (w 0x8420783f90fda 0x30c45a80c70002 0x3ce07980151106 0x5dc63e812915ad)) (q (w 0x176c064410d996a 0x107420d80210253 0x3cc06380151ba2 0x25fa079c0210dde) (w 0x176c53041639ace 0x541ad80670836 0x27720b5c0c70186 0x1e7c2d38a9b0926))) (q (q (w 0x22540b181bf15b2 0xbcc53287ed1302 0x240b5840f05ce 0x2254496817f083e) (w 0x31c1ef80c3002a 0x2e3a0b5c35b01e6 0x22443128715158e 0x1c2c0af8cd90d92)) (q (w 0x58c32f8f2b0772 0xb9c17987ed14ca 0xf7c0618001081e 0x3caa0b1c1fd1136) (w 0x58c033841b0bb6 0x30c00a816b03fa 0x10741ad80f3018e 0x151c7078c6081e7))))))))) (q (q (q (q (q (q (q (q (w 0xbcc35186a51992 0x10741a3835b018e 0xed408640f381e6 0x3cc033841b0092) (w 0x7d4063835b083a 0x19e06180150002 0xebc0fe870b1e55 0x31e00a800100ce)) (q (w 0x31c29f86ef0da9 0xd9c03380150042 0x5606180670042 0x8406486ef15b5) (w 0x5603380150002 0x1074010817d1259 0x1124137826d069a 0x35840fa83af0812))) (q (q (w 0x19e00080c3002a 0x31e103817d109d 0x84063817d1155 0x9b41a6841d00ce) (w 0x3584204844904de 0x41d780c3002a 0x3a033c41f03ea 0x1160a68bcd008a)) (q (w 0x40a3804d01f5 0x31e06180151ac2 0x1122079c41d1e71 0x4361da816f053e) (w 0x4344178801149d 0x3cc06380fb0236 0x7d40ec81df00c6 0x30c00a8d610002)))) (q (q (q (w 0x58e3768864821b 0x1c940b5c3b502e5 0x4342068045018e 0x19c06180151ac2) (w 0x5ca0e3c1f50002 0x31c0e380fb01b6 0x3584086840d008a 0x403380c3002a)) (q (w 0x66407d40db83ea 0x5ca086cd61033a 0x103402280c70876 0x546b0800103ea) (w 0x11720e3c0670186 0x5c40238031155a 0x4340a680450112 0x36c0e381d903be))) (q (q (w 0x546b0800103ea 0x3762023c0670186 0x12242be4089829a 0x224063817101b7) (w 0x358400081f5197a 0x11e02380c3002a 0x7d406d816b00a1 0x14606380150002)) (q (w 0x8406dc3b902c5 0x7d4063805102de 0x14600080c3002a 0x11c17680f303a9) (w 0x7d40338045081a 0x14406180151ac2 0x36c22440478002 0x144022840d008e))))) (q (q (q (q (w 0x3584000802103ea 0x11603380c3002a 0x11e007801301f5 0x33641dc821118b5) (w 0x15f4018848e80a3 0x13403b403182ea 0x336402880470062 0x49c03381f50772)) (q (w 0x546b08001008a 0x12a468640018186 0x840008162808b 0x2082000c0c3002a) (w 0x200ac25904ae 0x82c44640018842 0x2ad2023d08f10a2 0x20c22e800f08d6))) (q (q (w 0x7d4367400f810a 0x134300859a809b 0x1363a9800103ea 0x134028c6011269) (w 0x1363a9800103ea 0x1d4c00081f500a1 0x34b40e7808880a3 0x4bc00740678bf6)) (q (w 0x10c1c1817502e2 0x1440a680670b36 0x1d4c00081f5009a 0x3c300883a801f) (w 0x3e3a9800103ea 0xa32026c29b1259 0x24d4028c1890f2a 0x166c85781d280cf)))) (q (q (q (w 0x12343a9800103ea 0x1e540c44077801e 0x403b8043126a 0x402840438ea6) (w 0x59484c40518ea6 0x6c42fe85c31a5a 0x5c4007800d025e 0x10c0fa8051029a)) (q (w 0x7d4028814d00d2 0x24d2006c043001a 0x1d4c00680010bd6 0x15440cc859e801b) (w 0x3c6ff85b4801f 0x3e000883b001a 0x57c0ce835b1961 0x441d800d0b6a))) (q (q (w 0x268465e4043801e 0x3c0218147024e 0x42cd883b126a 0x6641b48260801f) (w 0x24d400881470aa2 0x261a021c0011076 0xd6c1244051854a 0x1442da85cd033a)) (q (w 0x441d800d0086 0x76c09681c08087 0x1664034c0790dca 0x12c07680eb090a) (w 0x1b42548f4508ba 0x20ec49a81f500f2 0x1de38880010b36 0x20e65e804b105d)))))) (q (q (q (q (q (w 0x20c0ec837d1885 0x16d40938551023e 0x24d400681f500ee 0x1c44000859b1076) (w 0x6740cc85b480ef 0x20ec007804300ee 0x373a007c00d0002 0x74a021c00f0b86)) (q (w 0x10c00081891696 0x1bac101400f801e 0x1d546818dfb02f6 0x17f430085bd0f32) (w 0x52c59f80b303ea 0x313c01f40438af6 0x6540d187bd041a 0x340008043034e))) (q (q (w 0xd6c2a7404387ae 0x11bc12440438086 0x20e01086ef00ef 0x7cc051846d11b9) (w 0x20c10d818f0296 0x7d41eb800d0002 0x2b2a041c00f0086 0x20c0d3819508da)) (q (w 0x400783d70086 0xd7446e400f801a 0xd742364043801a 0x400680210086) (w 0x20e4f184f68087 0x1384758817d1d59 0x226076804b08ba 0x2282061cb1f0181)))) (q (q (q (w 0x8541f888991346 0x196406184a1143e 0x2804664845d09ae 0xbec041803d0112) (w 0x3c62486ef19fe 0x1c401084270152 0x28c0f9806f00c6 0x86c0a5818f0086)) (q (w 0x2aea01ec1f50002 0x117426b86590186 0x1bbc17d80891402 0x109c004800f0106) (w 0x1bc03180710042 0x63c02180a303e6 0xf40fa821b0296 0x33fa01ec0010152))) (q (q (w 0x52c010803d0dde 0x30201ec0010436 0x10e01086ef044e 0x1d416682e500f5) (w 0x187405180790296 0x45434740638326 0x1c6000814b1b02 0x1c44f1807d1011)) (q (w 0x14a03dc00f1b32 0x1f607680f1053e 0x1f2041c1930a51 0x3542ee89bb09aa) (w 0x28c03c80830006 0x340fa814b00e2 0x75c088857a80e3 0x1f446881ef1046))))) (q (q (q (q (w 0x40fa8d85022a 0x1c430e8021001a 0x115c007804300f6 0x227203ec03d010a) (w 0x14b406040898322 0x7d40ef84190dde 0x82054c0010042 0xacc3e140c38182)) (q (w 0x16b41f388f500e6 0x23440618a631472 0x2400682590002 0x96446c82b7084e) (w 0x7d4042808904ae 0x3c377800d0c3a 0x21404488cd0042 0x30e006861d03ea))) (q (q (w 0x138438e86ef0d81 0x76c20c8dab097a 0x95c13380c302f2 0x22412c825504d2) (w 0x3c006800103ea 0x21430e807b0042 0x1c4010807d1046 0xf4007804300f6)) (q (w 0x23340448c3080fb 0x70c39440c383ea 0x43940488a3903e6 0x109c004831b011e) (w 0x1eec32b80a91cc6 0x2354134826704ca 0x2364468825904aa 0x3c006800103ea)))) (q (q (q (w 0xd6c33c861d0042 0x133466484d70186 0x21403e84fd09aa 0x1c430e800d0002) (w 0xf4007804300f6 0x15ec377855280fb 0x364463840858042 0x236446881150153)) (q (w 0x3c0068001010a 0x10c03d80710c3a 0x1c603e803d001e 0x3430e808511b9) (w 0x202203dc03d00e2 0x7c404188230a02 0x1c403d814b05ee 0x3c0fa80210086))) (q (q (w 0x64c84a4043807a 0x7d40c8874c80e3 0x52c006821d001a 0xa03dc0010d3a) (w 0x4a203ec15f06b6 0xbcc20c80130dde 0x76c1c3802103c2 0x52c0f9806103ae)) (q (w 0x3c03e80010d3a 0x7d4021807b0326 0x33ac0644085807a 0x3c03e802103c2) (w 0x7046fe80c08187 0x75c0ed83870042 0x1b404284e10a6e 0x7d40c981f300c2))))))) (q (q (q (q (q (q (w 0x1ec000869d0296 0x10c007803d00fa 0x30c5108c4e818f 0x138429b80c7197e) (w 0x1840368011010a 0x434e814b03e6 0x1ec0c9800f00fa 0x2a401e81f50086)) (q (w 0x7cc03081d7025e 0x52c0fa807b0326 0x10c03e80010d3a 0x1172030c00f007a) (w 0x31c42bd846303f2 0x1ee0a5800d03ea 0x22426984d91479 0x184038807b043a))) (q (q (w 0x10c34e814b00fa 0x3400081f5007a 0x7d4596403d801e 0x22c2fe4043807a) (w 0x280458b40618242 0x2ca038c14b189e 0x40308071008e 0x10c30081f50bfa)) (q (w 0x10e01e800f03ea 0x17f2023c31b21c9 0x8400781f51046 0x10c848851f007a) (w 0x29cc13d403d807a 0x41ad8abc8087 0x1ee072803d00e3 0x74c00781f500c1)))) (q (q (q (w 0x1ee000803d00f6 0x29b46268a6b0b21 0x2166f584990fa2 0x135426c889d0aad) (w 0x104c009408988b6 0x19cc165408b882a 0x2a626b845d0a62 0x2e9c061c12f0dc9)) (q (w 0x58455340c79992 0x345c372806900d6 0x1f74063853109aa 0x1e449a81f50fc2) (w 0x16d40ff859b1076 0x10bc05481470aea 0x1214006800f015a 0xf403d8001126a))) (q (q (w 0x22408d85568153 0x1cc474853108b6 0x2b421780a90af6 0x121441d893503ea) (w 0xf403d8001001e 0x36c419384728113 0x26041c782b11ae6 0xf344be88b5037e)) (q (w 0x12641f38b790796 0x2bec45d40a982fa 0x154054818d0b1a 0x15ec09b81470b6a) (w 0x1dc43a18a6d14a2 0x1f5c3e8817d0a7a 0x22487e8deb010a 0x24d427e805107ce))))) (q (q (q (q (w 0x414c00789f7009a 0x117c01e800100f6 0x10ba044c021001a 0x437686ef19d6) (w 0x840448c510153 0x403d883b090a 0x151c2bb4089807a 0x3324063c6ef015b)) (q (w 0x356000859b0042 0x344c0738ea11ca1 0x126453290fc81b7 0x135c0bc806f0b2e) (w 0x12c0b0853103ae 0x7d405280db01d6 0x20ec03c9053126a 0x2ffc72c40e58b36))) (q (q (w 0x2baa079c8bb14d6 0x28cc3d489fd071e 0x20443b489b70636 0xac4193873681f7) (w 0xd5487e8d07088a 0x1bc63a838f06a2 0x1a646b98aeb079a 0x5843b8874303ae)) (q (w 0x36c07280eb0fd6 0x260407d8009014a 0x8240c688db12fa 0x10bc02883e701e6) (w 0x2e440b286ed0152 0x3c4fb84fd03ea 0x15449a802120a6 0x3542cd883b00f2)))) (q (q (q (w 0x4dc026800d0b6a 0x1ec2bb853d0afa 0x31c0448001007a 0x15f2063c0890042) (w 0x24d404480c7028e 0x226000803d00f6 0x117426a8dbf03ad 0x7d441789a101c6)) (q (w 0x20ec49a8127028e 0xf4000807b0b36 0x3560008a42818f 0x1fdc2d6824300a1) (w 0x135c06a8bd521fa 0x117c242845d099a 0x414c4fb804d09fa 0x224456800f1282))) (q (q (w 0x38e000803d00f6 0xf7c5ea8bff21f9 0x117434c81af09ae 0x36c075804b02c2) (w 0x20440f480090122 0x16b486887eb0ee2 0x7d452e80a900a2 0x250482989f7009a)) (q (w 0x33244a388ad04be 0x31c2da80790112 0x842cd883b001a 0x401e807b126a) (w 0x15f409b800f0006 0x2e4407185770a7a 0x2972063c00f01c6 0xc2a38bc10da6)))))) (q (q (q (q (q (w 0x20ec04480c701aa 0x3c000807b126a 0x424403dc15f007a 0x117408d8f408113) (w 0x51c0938a930af6 0x3b46418068818f 0x1f2034c07901ea 0x2684063807d801e)) (q (w 0x31e093814703ea 0x7d406383090b35 0x51c01e800d0002 0xf400081471652) (w 0x2b65ac80ac818f 0x1a0c3cf83390011 0x2b422e84e10cba 0x12641c4838102e6))) (q (q (w 0xbac87e808b0026 0x3c463a80490096 0x320c03783df01da 0x75c36581af02f2) (w 0x27dc026807b03ea 0x1e40af9053001e 0x20ec00680c70b6a 0x401e80890b36)) (q (w 0x1a2026c35b00fa 0x7d40b080210152 0x31c2da800f00f6 0x13403e859b001a) (w 0xf400080891076 0x3d414e817480d3 0x3654078406f8092 0x22c00981c105e6)))) (q (q (q (w 0x15f4234845d00de 0x1e403d81f500d2 0x166c00680c70b6a 0x134097812d00fa) (w 0xf400080891076 0x11741778ba280d3 0x3c4024804b0026 0x1a46448c8301da)) (q (w 0x1f4026812d025e 0x20ec2cd85b500f2 0x3400081f50112 0x31c03d803d001e) (w 0x3e000803d00ce 0x12c4a5806d1e9d 0x2c0419b8cbd0b6a 0x7d40cf854f0492))) (q (q (w 0x166c41d8935001a 0x76a01ec00f0002 0x66c17f80790006 0xf02025c00f03ea) (w 0x16d44fc8197024e 0x20ec49a800f001a 0x390c14b404d8002 0x166c0fa80ed006e)) (q (w 0xdc0368c74806f 0xbfc0018a7b00f2 0xffc0098049080e 0x24d401e804b0806) (w 0x441d84230b36 0xde007804d0592 0xb2401b84ab18e9 0x12c1e8800f009a))))) (q (q (q (q (w 0x20ec026859b007a 0x362a01bc00f0002 0xc20184b120ce 0x4bc0628a7b03aa) (w 0x24d40fa82c9006e 0x1e4007819b007a 0x42cd883b009a 0x117423489e4806f)) (q (w 0x7d407a84e10542 0x4c0248a7b025e 0xc644840307fe 0x4400680750b9e) (w 0x13403c819b007a 0x166c49a800f1076 0x41144a0404b8002 0xd43e8831b14a2))) (q (q (w 0x1a1402584fd1bda 0xdc87e89f7042e 0x414c0488af30012 0x101c028840307be) (w 0x1d42e780031912 0x66c01e8011001a 0x3c2cd804d00f2 0x3d2025c0011076)) (q (w 0x1240258cc9068a 0x100c1ff812f0026 0x173c0018c8914f6 0x24d400681f500ea) (w 0x3c0cd8011007a 0x166c41d804d00f2 0xffc0ea400d8002 0x3904028404b825a)))) (q (q (q (w 0x2841ef840714d6 0xc24c8a231912 0x5dc09789e320a6 0xd1414e84fd042e) (w 0x12455480ed061e 0xb1403580090026 0xf44fb82ab057e 0x1e4025803721fa)) (q (w 0x20ec026819b0b36 0x7d40078001126a 0xa747ae89e280a3 0x12407680eb096a) (w 0x4bc58480648093 0x76c0ea81690006 0x1b402480130806 0xdc0258051001a))) (q (q (w 0xf4026819b00f2 0x20ec49a800f03ea 0x61ad80010b36 0x7d430080d100e1) (w 0x18430040018002 0x3c2128000801b 0xde13480148003 0x23645788cfb1471)) (q (w 0x9a4132831b0a0a 0x1bbc3dd83f30006 0x232400080c102fa 0x2446a8259119a) (w 0x364c21088d1084e 0x109c21288dd04b2 0x1b9c7a0403d8ea6 0x314467c4049896e)))))))) (q (q (q (q (w 0x23c22e89231236 0x244c634831b19f6 0x243448a89171aaa 0x4443778049121e) (w 0x42bd85530a92 0x109c0048421084a 0x2440c8822107ae 0xf40a782450162)) (q (w 0x23a433d845c8093 0x17d46648c6907b6 0xdd42bd85530a92 0xf601e814f0092) (w 0xd8c0ff8c7d0d11 0x9b413585f50d46 0x2d7c5b08d3501ce 0x183a024c5770a4e))) (q (q (w 0x37409885f5014e 0xd1434f833f0026 0x64c008804901d6 0x18740a582f51992) (w 0x88400580a300f2 0x2d844ca80628027 0x354c7df81ff060e 0xbd42bb84850022)) (q (w 0x28c03c861d0296 0x17d463e40498442 0x3aa415080830e1e 0x704175808b18a2) (w 0x8841a583631fb6 0x52c03c81930022 0x30409a40118c3a 0x440758b6114c2)))) (q (q (w 0x15dc00984850092 0x88400082f509fa 0x109c0048421084a 0x18740a580790146) (w 0x14142654013807a 0x3efc52e89211496 0x372024ca610182 0x12e69a870f0546)) (q (w 0x4424581fb1c95 0x12402580eb01da 0x108421282210002 0x28c00584270012) (w 0x4c00b814b00f2 0x8c03d0c3a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,33),(1,121510666289266),(2,1338198536159003219052619829314122733402136590),(3,36271648783038509220282407),(4,1425454),(6,123709689168029),(7,1523745),(8,1080987066542825617),(9,1008921775923503249),(10,76171477031510404481728626),(11,14161666199),(13,309519165923789312967666040849),(14,136904969724018),(15,309515236545769524621889232925),(16,442401),(18,2292172281940586796185709946601503),(19,827035228701664509740657795086),(20,127242025229758921382625287),(21,15100780598),(22,136355616604215),(23,132505111437510),(24,8597011488651286331536),(25,1135009369739460722),(26,309519165923762285324668370958),(27,9298275986130812846194),(28,11142189240628413808657),(29,1625854446699905096),(30,1008893738242678922),(31,123707944271896),(32,9335137998015014060238),(33,10588791429714879569951),(34,8080597252170094690443),(35,37783101309038718284652591),(37,1121501870533189766),(39,11806208973589243486237),(43,309514329630138465305336471574),(44,17780392065163277217872536828129804305),(45,139104932995241),(47,19647258430245742634549270),(57,15771811954),(59,120407060594802),(63,1085496717980836020),(64,9298244509318241820877),(65,544757696257681158551547027595),(66,343041848662144463806124594928179883851835),(67,76472122120488911333630093),(70,304927564827138246954231443308949397389448),(71,264946674421302480245042307086),(73,41875550224953371713215537228148113440),(74,1531950),(76,9150512881256066441231),(87,264946674421302480245042307089),(89,15100739608),(90,8296297847301297351307029624668192),(91,131953945624688),(92,139104932528309),(93,623989487689348250317785317398),(94,1080969473349263407),(95,614052415218981403631745884192),(96,16644300855),(97,66498779098929819039178891),(98,1139527814250438770),(100,16643448862),(101,111225787599529900205940815),(102,68311171780731326413455474),(103,37781108803955435071840270),(105,29319845686888028321480733),(107,981886983817388059),(108,1121528814205943981),(110,1121523863450353816),(111,136354274689230),(112,119860995448903),(116,123705595158582),(119,76472638602285982663516274),(126,123709823656081),(129,34458075608697675058839575),(130,16711491719),(131,309517350985362219609727647761),(132,710602367484690443780088840211),(135,139104932946034),(140,129207717544050),(142,1121530463406276722),(145,616552173611775533998540242976),(146,3166841946426044148029137236295895989476368410),(149,123709823361177),(156,15089589791725851959306),(161,16321753051493542756696070),(162,4612203982417885093917),(164,15237370936287136309265),(168,623997044324442232321261830259),(171,10962522408214554411048835632032982299795228188697),(172,716158662817660982),(173,75264634791069379107094560),(174,1080984870673580113),(175,207),(179,37783396411922195417628704),(182,3579082724898160951313),(189,616566683415326498249984049267),(190,16173719607),(194,14351832620417824284678),(197,10551947481160811274251),(208,3579082724901046706193),(210,86441110935733452277014553),(212,911200039874616583717674156079),(214,15771689074),(217,14697775158),(218,127557309112456),(219,5111761502068322764295470989099040),(220,7600900817820719300686),(221,356564514194065579107261063184),(222,1302574),(223,9298240005718076661856),(226,76171514199767613636616366),(228,309519165923766780676683456544),(229,38884462676264131148999594988861120526),(230,129207314538610),(232,11584848044704326213661),(238,123709823811729),(251,111230362932546567190741046),(256,23878683284364725808521241),(258,581898317464809291229072408714),(263,1445724207648178236),(265,14697775127),(268,1139547609553813618),(271,136905372336242),(274,1121528810447405224),(275,136903493369970),(276,100955857835763100998164494),(278,5111746643765315294641683496878111),(282,106390084321065885076414496),(287,8301904116411758010391),(291,19647110820264355939172366),(292,120960977158258),(295,492781045625923436016862688577876807376910),(296,123708548309137),(297,91819019944070),(299,98416089710726),(300,124804368777350),(301,1282428977981034861928598644399261375155879942),(302,6774919089568719059797132448415758),(303,8043645209524696244251),(305,14905419600110310195234),(312,23757471843),(313,120410684883144),(315,16912449651),(316,1324087979945549830),(317,12322785372643577421855),(318,12986944727088460570656),(319,18136064199188913963876374),(320,95668787273862),(321,139103321661585),(322,2398346975798534291481),(324,1621353596187115559),(325,64475265903537215234865257122017591328),(327,8782530966035846037480816169443342),(328,36271648728984866989113378),(329,9335174029561348718773),(339,9298276035059684262002),(340,75264266329084560239501405),(349,262473513392659557448776220682),(352,136904835760332),(353,623997043992400840645837717619),(357,1121528812661997721),(359,542281209981927381692559122446),(363,8855491084563197567006),(365,2312459641490674747247342876098591),(366,1062960574143217718),(367,100955857835763100998164497),(368,47521746744197034613650580761506676754),(369,132506251927705),(372,1058470170803470504),(376,139104932864114),(382,542281209981927381693565763615),(385,75264524664628514315952243),(387,1121508470824583282),(389,136905372598441),(393,10551803340134145040398),(395,16617317561419300461217300369379508230),(399,86745039536134485736423450),(401,131956093378672),(402,309512515282083773737479692314),(405,309514329630138465305336471566),(407,136905372344495),(408,4868320570371933720248125938352150),(411,14094114963),(414,29318849468124207614500886),(417,827016490425814930981164548110),(432,124257364500594),(433,102266662445202),(434,14508844018487257410486286),(437,309519165923766794971609792538),(438,2973983),(440,1445717610041507888),(441,114859759342597481028821024),(443,63140865398124028221031242144504447048),(444,128150416794022560659816468),(445,14315123814493904920648),(447,129203287777394),(453,1022662088029581465168818470943),(454,124259511984242),(465,8855491120847081283680),(466,136352327991353),(469,1121528812125151377),(470,132505983991922),(479,129208186880114),(481,309514329630138468605683499040),(483,9335043388333347389494),(484,1062978719373975691),(489,9335156003616356540603),(490,264949393471234821048244518918),(491,14698143891),(494,560805281397815643465989601895997036052512),(500,11585073224685896048666),(501,10268860530),(502,14020088509751536082989),(505,124259512303730),(509,8296213657101981575848109505986585),(510,1823976541990764550),(517,986374640459890742),(523,1841990940500246534),(535,9150593972440189042721),(537,15052993577442018426905),(542,9335174021863827783794),(543,1837523629186318408),(544,1121511769628016754),(545,1769969634775760968),(546,1751918947952836614),(547,2821383229397899311282636729155942239196946584),(550,55497419007053436558229603100800909382),(551,14942272545964605792262),(552,15089702383366206349318),(553,139104932995285),(554,136905372598445),(560,179225227747334),(562,2535581007247792759326507889188896),(563,14351814606019314769930),(567,121510732996722),(568,136905372303528),(570,37480722275694266527842348),(573,945842793569402910),(574,7464223873909382364845528995692578),(577,9298276029017134923869),(579,128107802738802),(584,36271464338120168576712728),(590,1010265462141132823407404638240),(591,817074581993870206836018864138),(592,1135012671697158205),(593,47688082829932397421023843468236267546),(594,1072086299564918101250582765585),(598,132505111175313),(610,1121528814138425517),(612,264946977058585738679398121486),(613,36574175444396339576037408),(622,8634058098081557733406),(623,14020088509750529499165),(648,711652314142883979),(649,5111707018196975146580953457221654),(654,1020159315623764066093530308640),(662,9335173996571838972018),(668,1008923428546789520),(669,121510196109427),(673,1522279351851835410),(675,14295916658),(677,120410819158130),(679,14698569842),(681,14161174642),(686,7707909931336695836263705259753531),(688,106108173934607),(689,86441553675610017862246425),(690,12765583798204147130397),(700,12987503185538090393632),(739,124259512238194),(741,927820691699654671),(744,1022437525694963826),(745,1139534414541709485),(746,240188176272882659873069162527),(753,111230030769548350676860982),(757,1253511),(758,132504641462417),(762,2031731),(763,27506087995559712257204246),(767,1085491220019667089),(772,15772442738),(773,15705333875),(774,123708548587665),(782,716158662482206859),(785,34155069282441135797829663),(787,12987016787981637378080),(788,309519165923712737481087778833),(791,11142342353119804121105),(797,792357796324364807038459904032),(804,896344759624742151614636867626),(808,8634062628076712550547),(809,15033327712),(810,136905372573872),(817,1139547608681250930),(820,309519165923793816569373777949),(821,132504641470609),(831,1121528812594897041),(856,940939013525403965817992208413),(858,139104932823221),(859,134705409843314),(860,38884462676264130927638662805811617806),(861,123709756604576),(864,134155586650226),(865,134154512908402),(866,136905574080722),(867,124258908258418),(870,111234162421339913628229664),(872,139104933027954),(873,136905641074802),(874,136905640812658),(876,75264635327069211141005426),(877,66497856761726133561598091),(881,9298280541963685331113),(888,215512333041718),(892,66499000676049078054961266),(896,37782326473739374294351901),(897,1020099166546597742856454406176),(898,86446239720617418101612566),(908,9335137985368885264541),(911,15168299182),(919,871585958248666644077842006032),(921,12952387614),(923,14315123789751604543522),(926,15089887040847405711394),(927,279807093454649707523289243680),(928,139103321710737),(929,3547451),(930,896306371543924372040243961903),(931,14499591230488700059682),(932,16712081592),(933,1121511219670540422),(935,747788327911460538984306098190),(936,10551893411576533925905),(937,1302663),(941,76473450488742895968469198),(942,129203219914782),(944,3416349),(945,1139547609687883890),(946,1139547611097563361),(951,3514655),(952,3547423),(953,279803768724178321057532600345),(956,3186983),(957,3219811),(959,1139543211641249949),(960,9150593986731289845789),(962,3350823),(963,616566981956874076480680198176),(965,19647073926784454924361742),(967,3481903),(970,15100780689),(971,130306826453197),(976,282280555681626284707690012697),(977,14630674522),(985,3547457),(987,136905372377202),(988,557105359801759038414996586510),(991,1116972981198831736),(995,1139547609620979900),(999,9335137998013873062076),(1001,3481935),(1002,3514703),(1004,1139539913039519931),(1005,8855419053355559501905),(1009,12802603372845937917984),(1010,542281209391555010140188172302),(1018,16712106225),(1021,11585118278274758623261),(1023,136902486646953),(1027,13577312604387052888081),(1030,5801323809674264364125649811922976),(1031,160949132097932087276167487502),(1034,1032495794575179479080858001434),(1035,115460734697624),(1043,1013430876665806993),(1044,1121528814138409074),(1046,9298212941231439978587),(1049,132506251952285),(1052,34156139261156903793066016),(1053,1008911880251736097),(1056,10551893412126692425745),(1060,27808651527870649867649038),(1071,12987070831177367224352),(1077,128655813328926),(1090,124259646742642),(1097,139104395993202),(1099,195614173428586314130256011281),(1107,76169447804081806064082959),(1118,1013393482733314071),(1121,1121520566325100658),(1122,130868618297737561342558240),(1124,80273610948662),(1127,1121523863517569138),(1130,927821796849270862),(1132,981864992377716826),(1135,124258908323954),(1136,24181431311140196295327758),(1140,1135044011469987955),(1142,4888575735318684794046332956573725),(1150,15101296721),(1152,136904366006386),(1156,5111761502069281994995005567393822),(1157,990912325082046578),(1178,1008911880251703329),(1185,5800996955117583566308168236785678),(1188,11142342363015744405542),(1189,120410550640754),(1196,37781108803955435071840278),(1204,1012669107979486760398422941730),(1229,120960977133715),(1235,14698463346),(1237,2398324453952106733582),(1239,139103321989265),(1240,12322934001327489499206),(1242,12322780866295170981919),(1243,3383583),(1244,2629919),(1246,96718234826095207838384153),(1247,34155069282443883503108113),(1248,10551947470165694996502),(1250,8264979067335235330075),(1251,129208187142258),(1252,3383599),(1253,12986944725439260139551),(1256,3383611),(1259,539769061058762446553242501160),(1260,19647258394225192691040270),(1261,24181431293125797785845777),(1262,120960977551474),(1264,139103053766856),(1267,12952453150),(1268,37783396411922745173442592),(1269,11806425149669892284448),(1270,6774948801943641015287354764525582),(1272,10551947470165694996494),(1273,86441775180659589822799886),(1282,10551974489564368805902),(1284,2629947),(1285,309514328670813196232205615135),(1286,1139543212648366288),(1288,19647258394216945615552526),(1289,3121505),(1292,3514721),(1293,1121528812326420594),(1295,5111761502069282085085689812615227),(1296,1103501769634365555),(1300,3121473),(1301,707150362641645626),(1302,3383643),(1304,8855365002462174257199),(1305,3416379),(1308,1134987379708313724),(1311,139103322218696),(1315,15168036999),(1317,16644685902),(1318,3547439),(1320,3416445),(1323,16644292638),(1324,139104932528242),(1326,16644571200),(1328,16644833376),(1331,19647258394225192422604814),(1332,3383631),(1333,9298167939323516395550),(1334,3416411),(1335,23879015370789649801011222),(1336,139104932921458),(1339,1139543210634641553),(1340,132504440135849),(1342,76473745650166570851860680),(1344,990912328639283339),(1346,8265006121920630620221),(1348,19647110820264355939139598),(1349,1013431422797365278),(1351,14508844000472858901004302),(1352,1080987069696835665),(1354,132505111175335),(1355,3481969),(1356,9335133493865563725938),(1357,1135030266030686301),(1365,13392845157603515949088),(1367,7084382987553988771984),(1368,37783211921949166198521888),(1371,37782879903088132489469969),(1372,1855518784631537696),(1375,1121528813467312242),(1378,11142315338119445266446),(1384,279803768724232379098615513114),(1385,19647258443765338347929626),(1386,1013397887357427826),(1389,136901345615986),(1392,129207784038539),(1395,5111761502069282085085691826634816),(1396,139104060407989),(1398,3416427),(1402,1139547609218121885),(1404,1080943079768596527),(1406,8892195436922919960721),(1409,13577366650333239574576),(1411,11584821020907001929754),(1413,123709890977992),(1415,8855364976076176875535),(1416,120410617782426),(1420,1135044010866016371),(1423,1139547610761887858),(1425,4612172457219889520669),(1429,132506252378321),(1430,15101173920),(1431,139104060407869),(1434,14698070130),(1435,15385147569556775731260),(1436,136905372639346),(1437,309519165813032273038830600224),(1440,648548036309671951),(1441,309519165923789313519502458912),(1442,8154384215269987958920),(1444,27808651491856696322809878),(1445,123709756219537),(1446,14027399334),(1447,76473561092630749182853276),(1448,990912328572190834),(1449,11806479192865420607517),(1450,123709756645490),(1453,139102919499930),(1457,136905372598448),(1459,9298086840439994327101),(1461,29319698112917294823981070),(1462,104576695564619044209549341),(1463,10551803340134145040406),(1465,279806791223248854758038175773),(1467,309519165923789306921090285597),(1468,12765709902292852490266),(1469,1139531116543623282),(1472,1139539913509396685),(1473,9298276035064046960754),(1476,27808651491859996669722653),(1477,34155733468823776722993184),(1478,29319698112917294823981078),(1480,119860996128883),(1481,12987052816778052313120),(1482,1053963273782313099),(1483,27808651491857247890653210),(1486,139103389261938),(1491,1135044011470069875),(1492,1720455),(1494,9150666048725119484038),(1495,37782879876059936313393181),(1496,94904624852840169098043423),(1497,708167596529302768272017711126),(1498,34156139369260888915304480),(1499,70730278001249820706267283),(1501,136904969887858),(1502,111225344855148633803726895),(1503,1562802403186180128),(1505,3579082724898160984081),(1506,76171514199766510232281202),(1509,16711958697),(1512,1058466873409683661),(1514,129758144315506),(1515,1139535512979595432),(1516,14631379059),(1517,119860794826867),(1520,8707921672962785788108),(1521,139104932995265),(1522,129758144512075),(1525,1139527816330846322),(1527,123709823656093),(1528,24181431311140196295327761),(1529,34155069322960886986653713),(1530,9298280541963685699792),(1534,4612208486017445355549),(1536,124259512262770),(1537,7121168378859754864656),(1540,1135044010866090099),(1541,309519165923789306371334471709),(1543,1139544860908806301),(1546,581655),(1550,981843547941068854),(1554,1080981022584717456),(1555,120960977551387),(1556,1022604971449958754996294475818),(1557,9335174027361318961352),(1559,16711065657),(1562,34155991687204313848217632),(1563,8855364983771751915550),(1564,14697947250),(1565,134155586986098),(1568,680007),(1570,309519165923762284772831928334),(1573,8043708259925788049435),(1574,104576031409769848825667615),(1575,14094164121),(1576,139103053611165),(1577,86446239720617418101612558),(1578,16711491737),(1583,1139547610761625714),(1584,124259109650546),(1585,16175087817),(1586,1558361475721682970),(1587,16711958729),(1588,1646742),(1589,71032730812567764683939986),(1590,1085495067505336465),(1591,15237492522483032907790),(1595,1121525511576952946),(1596,98967590600819),(1598,139102516559986),(1602,41875428490876228158385511650449162254),(1603,9298212975317508284491),(1607,136904365695145),(1608,309519165923766788373600247825),(1609,71335294236808805858263178),(1610,74962293205176722878677106),(1612,1058466873409265803),(1613,626470506219332373586554446000),(1614,120410751991922),(1615,1139547609687761010),(1617,136902151151730),(1618,1228935),(1619,29319845686869884500394006),(1621,76473745668177119258583212),(1622,129207382007922),(1623,9298240006262598221958),(1625,120960977158219),(1630,121510733349021),(1632,1139531664151781490),(1634,136904768766126),(1636,132505379938449),(1639,9187537018878160076914),(1640,1135044011469906035),(1643,1139539913106604205),(1644,136904768495769),(1645,136905372745902),(1646,11806479192865622130720),(1647,9298140911124588765262),(1648,12765628834200420999194),(1650,11806479192865622065184),(1651,13024518314303406080032),(1653,139104932823154),(1654,1121523865732325550),(1655,4564002723181297032928555589623839),(1657,7464550728467797728579036809797680),(1658,1139539913106366621),(1659,1139547611097555113),(1661,309514329630138468605683433504),(1662,616531922665428433212449357856),(1663,14295416946),(1664,8855365002463449587776),(1666,8855274878243026100282),(1668,8634062628074497851506),(1669,940939013525403961419945697309),(1670,986399382491603098),(1675,129206643695786),(1676,104579868404599722252656671),(1677,123616834470152191827386402),(1682,11806479192865420779552),(1683,117269494144196338226946082),(1684,12483190842),(1689,98967590600758),(1691,124806650757288),(1692,5111523776171343925250159546908719),(1695,120960977551507),(1699,98967590600871),(1705,16107069552),(1708,1581102),(1709,123709890478110),(1711,10551947455322220896270),(1713,827016490425814922734827257910),(1714,1139531116342476954),(1716,13288923274),(1717,8265082710607321956496),(1718,98416425255046),(1719,594281946773462707135102500895),(1727,12323321301549594304543),(1729,124258102919302),(1731,11806208973588706598929),(1736,14228750535),(1744,136905372745894),(1745,11585118260682304167978),(1748,981886976972283931),(1749,129207784546474),(1750,927828394320977935),(1751,13577312602188029632529),(1753,13577312604387119996975),(1754,990912328102273181),(1756,12987070831177165439005),(1760,12322934001327489499150),(1764,7600923336362504347663),(1765,1053944571010342955),(1766,837768498281513018),(1768,810742502202261534),(1770,864790096045736000),(1779,1139543212648366256),(1781,12322906976431257542726),(1782,12322906976431257542670),(1788,115459325362322),(1789,123709286916241),(1790,136905372827824),(1792,1058466873409249419),(1793,12987016787981905813536),(1800,9335137998015416565948),(1801,1139547610761617589),(1805,1139547610761887925),(1807,12765628834750780792858),(1808,11585037196439035723823),(1810,1139544860908757149),(1812,86441553765684210439553055),(1813,13355929156955920621615),(1814,9298140884736309698590),(1822,129203220398110),(1823,1058466323049701515),(1826,139104932765880),(1827,1080977166776803382),(1828,129758144315435),(1831,8855148803289835233310),(1833,927828388281180175),(1834,792352958149339777467081490464),(1835,15200680128819680116784),(1836,86869069873182),(1837,16711688361),(1843,927840490828922958),(1847,1139547608614240440),(1851,1121528813534429352),(1855,8265123242997524987979),(1857,1121528813534380079),(1867,279803768724178316658479456278),(1870,11806425149670160719904),(1871,11806208974138932191257),(1881,5801308950768048777645503533146144),(1883,1058470171944280203),(1890,123705796829329),(1896,123709286514833),(1898,792729752825872427),(1904,13578425000094364835885),(1913,123709823328401),(1916,10551893420373096783894),(1920,136905372442797),(1924,139104932503705),(1931,279807093454708262015361998880),(1932,104576695564622343550132250),(1938,309517351944682983435171766286),(1939,118479157797546218477649944),(1941,16644276252),(1957,23878388113937700028153887),(1963,8855491110951476633678),(1968,136905573605529),(1971,9298212975316300472413),(1975,616566986052623280678301663376),(1979,1139547611097333965),(1982,13614206068893428342816),(1983,98967926169768),(1986,32342344752912628957028366),(1993,3579078221848289452046),(1994,16644784218),(2001,8855491099955487432747),(2002,16913465468),(2005,10551974491763392094230),(2006,15771877406),(2008,136351924568119),(2009,16644522042),(2015,16644964464),(2018,869295894763380881),(2019,9150566947541339070491),(2022,9298275991627162722397),(2023,9298086840441269624910),(2025,2398328957001978265617),(2027,9298240005716868702286),(2028,940910601039015841510602686524),(2030,9298140900131283918875),(2039,9298212957725321977899),(2042,1058470170803527819),(2047,1135039612953567401),(2060,8043618171438351753274),(2061,981871590654828571),(2066,37783101309046414865981457),(2096,7084401006901038776476),(2098,856725236946700783730016108570),(2111,990912328303599755),(2130,9298280541963685740718),(2132,123709823377561),(2141,1414215499172503602),(2143,5111761487557965824537955056091168),(2161,16644915306),(2162,37782879758955350617096239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b41a2869f01b9 0x20a024c04b01d6 0x17d40d9854701be 0x5c00880490182) (w 0x2c21082210026 0x18740a580790146 0x153c3f2400b807a 0x28419589730023)) (q (w 0x24c4000841f0012 0x25944c98505083a 0x29640af87491332 0x246c37790e30772) (w 0x24c2009c4211172 0x2843f24017883a 0x1262d38b94807b 0x1104026c4591939))) (q (q (w 0x1bbc2e88c9c80a3 0x18401e88b880c3 0x153c4c982270a0a 0x24c4377817d07e6) (w 0x259448d8001083a 0xf620f800902be 0x107c00482a90ee5 0x246c01e815f12ca)) (q (w 0x5a009c01310f2 0x21aa00bc91b02fa 0x1bbc00b89930026 0x5e87180139236) (w 0x33ac538863313c1 0x18e1f18436807b 0x230a032c6090081 0x2ce433f40678a96)))) (q (q (q (w 0x4e009897e80d3 0x25ba035c3fd0f05 0x92c180406d938a 0x302c48e406f849a) (w 0x244c48688891236 0x29dc67f845c80e3 0x213409b83390bda 0x16bc2518bc31f56)) (q (w 0x3cac7d98919118e 0x78441d8a6114ba 0x27a4490407b805a 0x12845308a5d1246) (w 0xb40f0883b1536 0x1f403d891480fb 0x1ee01685f501ae 0x22644bf85af0945))) (q (q (w 0x1ae40e5824f1312 0x1da45768a3301ae 0x314c3b6878f00de 0x33203ec1e11076) (w 0x1cc0d68065054e 0x2454004807d0c12 0xb403d80090142 0x1ca03dc5f509c6)) (q (w 0x34642bd407d826e 0x205c63e40839236 0x29e464d8547018a 0x1dfc69983350c62) (w 0x22627180df1982 0x3e941f3816714c1 0x3ecc045ca5d1242 0x17d403d81e10112))))) (q (q (q (q (w 0x784214407b805a 0x3c64498407b80f6 0x403d4089925a 0x14bc476407b9f2a) (w 0xac24c884d1e56 0x29747d290e3020e 0x3ecc0c681191126 0x403d85f5005a)) (q (w 0x1ee0af8a4b1f2a 0x28e06b84a100bd 0x2a5c6d784790521 0x1db412383e307c2) (w 0xca428489db137e 0x63404c886113e2 0x175c095409991d6 0x2a603d8fbe814f))) (q (q (w 0x2b628283dd0d2d 0x1e41638ae100e9 0x17dc3df8c6b0926 0x6b446f853d0aa6) (w 0x37aa03ac1e10c12 0x1d44cb8c4d1882 0x16bc53687d31e56 0x270465387690eda)) (q (w 0x1d67d9818d14c2 0x1fbc6f584770c4d 0x31343f38a2d0fa6 0x105c1bd87df0a86) (w 0x23842d4809d08ce 0x4fc4cb84990baa 0x2403a807d0282 0x23ac49080990c46)))) (q (q (q (w 0x292c5308505131e 0x10fa03acfb3031a 0x160c381805f12d2 0x26dc2d485ab0dfe) (w 0x6344e08ca7171a 0x189c5c981028163 0x26dc53687ef189a 0x1f4c1bc40c18ed2)) (q (w 0x3e468d89b107c2 0xb8421f845f0202 0x161c2c1857d186a 0x1bb437d86f70dfe) (w 0x16ac2d480b1026e 0x15fa063c5050baa 0x1fbc22f8a2d1a32 0x30406386271716))) (q (q (w 0x246c24c85d50b56 0x231c058813700e6 0x141403a86ed1232 0x3e545308a4b1f66) (w 0x227a03ac0a90bea 0xa0c3ca83a5009e 0x26dc18f87a91f4a 0x33fc413404f9242)) (q (w 0x270443f8137047a 0x248404c804f0ac6 0x77204cc18d1496 0x197c59140b19532) (w 0x213444480b11246 0x2fcc04c86ed0056 0x37c7d98499031a 0x4648718f951496)))))) (q (q (q (q (q (w 0x17d403d80a900ea 0x1ee597843480eb 0x452e815f00e9 0x13fc2db85f080eb) (w 0x2a6219849c8133 0x2c604c83a70e7a 0x30670082051a19 0x3272063c8190159)) (q (w 0x1d43048b81173a 0x153c6308b8281a3 0x17d403a80d10c12 0x1ea403180c681a3) (w 0x1684022827280c7 0xb44904045833a 0x3e94077887e81ab 0x5fc1f28b77050a))) (q (q (w 0x248449b81e1113e 0x2ea43df40db8a0a 0x38e2a7890b172a 0x26943f883e7166d) (w 0x38c2d385cd1c06 0x265c4c2893701b6 0x1d406a899d12d6 0x3440f0842f0bea)) (q (w 0x36e18f81e281ab 0x171a06ac15f01a9 0xba071c25704b2 0x6ca017c4691296) (w 0x5040f340e58dda 0x191c30286c081cf 0xac41f686650d92 0x3b601681b281d7)))) (q (q (q (w 0x1d42fa80e501a9 0x16fc64e40d594ba 0x17d407640ef8b7a 0x84c0f140f180ea) (w 0x5e45f98861009e 0x3bc4ee82490926 0x292c7d980e51f7e 0x3c403a85f501aa)) (q (w 0x13e000815f14ba 0x1cda03ac5af1711 0x3560c6818512e2 0x1974078c20f0869) (w 0x246c670891281e7 0x170465640f5922a 0x2674167898481f3 0x4064dc8e9c81f7))) (q (q (w 0x2d8c0a88aaf0e91 0x36b44ec410388aa 0xc0c1ef82ab0012 0xc3c6b587cf1a2e) (w 0x28346f38bdb0a66 0x40a020c66f0082 0x18b40f080410586 0x1b746644041809e)) (q (w 0x11c2081ca0d0e0e 0x2ea083c455095a 0x436474857b026e 0x784377810709fa) (w 0x104027862d0206 0x41e229845c8083 0xa5470d80d91a8d 0x19547bb867b09aa))))) (q (q (q (q (w 0x13c6d08c67020e 0x2a54182834881b3 0x364161845516c6 0x1043058da10c5a) (w 0xce473b40d9809e 0x3322083cb63095a 0x4292083c10708a6 0x3640838b630672)) (q (w 0x44602780410c16 0x44427e86ef0219 0x10430580d9020e 0x351a020c04f03c2) (w 0x1fc5f08bcb0ce6 0x18b400e8609077e 0x4363168a7081b3 0x1c22088c30b1435))) (q (q (w 0x13a08ac6d50766 0xb7c397411f8222 0x26dc5348a191d66 0x10e400487a90f62) (w 0x78410f830f065e 0x13f408687490736 0x47e0278041023e 0x13c0f08afd16c5)) (q (w 0x2ce46644121823e 0x13c020811f0242 0x244c0a488188083 0x13c37781f7109a) (w 0x244c6d489da823f 0x117c3778121909a 0x47c38386dd1722 0x47e02780411522)))) (q (q (q (w 0x1be526806f051d 0x261c4c083e7137d 0x24b44b0806d10b2 0x2454195890c8253) (w 0x4a437789230b96 0x47e0208a91023e 0x194c094c6ef1c8d 0x1bbc6d4412b8082)) (q (w 0x15041ac8108825b 0xc5c22283fb1a36 0x55c2d5837b087e 0x160404e809f04b6) (w 0xf1a002c585000a 0x2384444849918a2 0x33d46b141099f26 0x1f4c248888908ee))) (q (q (w 0x169c2d485ab0b5e 0x4be4e08ca70eda 0x186446482bd0619 0x4dc0a1857d01ee) (w 0x24404e809f025e 0x17ac63c832d0212 0x231c002886d1e12 0x4c631a86f30dde)) (q (w 0x165a09ac6ef1231 0x20c29e861517ca 0x1974516857b0afa 0x2ed437787ef026e) (w 0x189409889cb171a 0x34a409687a3026a 0x3dc510408397b2 0x3de09b81430af6))))))) (q (q (q (q (q (q (w 0x27c07b812f1719 0x31e40aa8109013a 0x1c1c36f86f301ba 0x3de37788c7122a) (w 0x2443d98b4500f5 0x19d44e58b6b0ff2 0xa8c436860b000a 0x3dc1dd8c8f0666)) (q (w 0x1bcc3778915118e 0x1b7422e870f0736 0x4b409a8bd90e0e 0x4ac6a980831a52) (w 0x16020804f023e 0x10a400286ef1225 0x10e2002c1e10ca6 0x28b4632407b864e))) (q (q (w 0x17c409b87ef0af6 0x20e0c685ad00ae 0x1e8a07bc39d01a9 0x4a469482770106) (w 0x1602080050ca6 0x2de2041cd051251 0x270427283930fc6 0x14144cf831f13e6)) (q (w 0x28a466e411f831a 0x270403e83931fb2 0x25b41f3818d063e 0x1f6c041811f19be) (w 0xe7c03d411f9c8e 0x98c770828a80f7 0xdcc2278445100a 0x27c0734129830e)))) (q (q (q (w 0x22403e8ca681cf 0x62c03d80e70252 0x1dc45168a9714a2 0x1fbc3f987f10f66) (w 0x24342d685f10ff2 0x232c49c89291266 0x1cc48d407b925e 0x4dc1f385ad06d6)) (q (w 0x2ec4918913123a 0x15a044c18d03c2 0x28e2094c3c30726 0x11742a98dab058e) (w 0x18245dd890111be 0x144c62084e68257 0x24019812b190e 0x27043b686230fa6))) (q (q (w 0x117c04240338252 0x26642bd857d0a7a 0x784019813700fa 0x4a44cf896d0252) (w 0x47c379807b0112 0x154c36340338432 0x36ac16388d91ada 0x1cc0d6890108ba)) (q (w 0x157203dc6091776 0x2072042c5f11426 0x1204366809f0052 0xe4424880d508ee) (w 0xf9c66e8e9f073a 0x1b34228843e8053 0x1ebc4db8a9701ce 0xa64e580290f52))))) (q (q (q (q (w 0x1dc466e80e701ed 0x36c01487f90f66 0xc8404285b70b66 0x25cc32f8839064e) (w 0x1bcc311800900f6 0x25d44b888d7009e 0x1c1a014c92b07ce 0xaac052830d0c32)) (q (w 0x3c450588d90d92 0xe4c1cb8553061e 0x15f441c800910ae 0x11943148ca50af6) (w 0x4dc03e89730cbe 0x24544b8804f0052 0x25ec49583e712ea 0x86408f803312be))) (q (q (w 0xa60278041000a 0x1b44c38325122d 0x864014892d12de 0xc1a002c04f000a) (w 0x1a9435386710c72 0x1fe43b882288053 0x2092019c7ef14d2 0x2cec34b899100de)) (q (w 0x132020c0a10636 0x117c4d3404d88ae 0x40c305810680f7 0x19f469940858c5a) (w 0xcbc06e83b31bfa 0x226316805b0e92 0x37f206ac4290dde 0xe6c36480db81e6)))) (q (q (q (w 0x1d243fa832f07ce 0x10a437780e79246 0x34a402781e101aa 0xca40a4806281ab) (w 0x1c2c0e1906081e7 0x2d6c2a285730cee 0x117461586dd0f8e 0x41463c40f793c2)) (q (w 0x2ba469f8cd704b2 0x3dc33a84a70792 0xf22081c60b13c2 0x1b7c6b48d470cee) (w 0x11a438386210ffe 0x182c21481030c66 0x2e0463380f68207 0x78c60a89b0820b))) (q (q (w 0x2b4c4db8a690c86 0x3c9a083c0631072 0xd4c68d87470866 0x5fc19e805f171a) (w 0xd641fe411f864e 0xfa40e8809f04c6 0x1ea44db89d103ca 0x1864387839b1caa)) (q (w 0x232402a80a5061a 0x4dc2bd857d0aa2 0x5fc0838327023e 0xf7c20a82e71112) (w 0xb4419686810e52 0x12fc35a8c79010e 0x291c63389e114fa 0x3cc4268919191e)))))) (q (q (q (q (q (w 0x246c37988c7123a 0x13c0f08103020a 0x31bc03140558dde 0x154004831b0142) (w 0x391c08181051236 0x1bbc48988c7123a 0x1560f0804f0de6 0x34a2043c6df1c49)) (q (w 0x15600280d500aa 0x15b44cd8a8104b1 0x1514362857b1752 0x27c1608b18813f) (w 0x2ac76a827e813f 0x114686825902f2 0x45c08f8889197a 0x15dc1878321026e))) (q (q (w 0x185c30a90bf0afa 0x12fc2538b190c4a 0x1bcc04f845708b6 0xf9c48e88c71232) (w 0x2134305890d1246 0x231c48e8e4701e6 0x296379890d1226 0x380c23f85b3000d)) (q (w 0xcc0128a670cce 0x284020831b0e7e 0x14c4046402587ce 0x16845888053197a) (w 0x15ec0488113028e 0x3adc6578551059e 0x30c25c404183c2 0x15ec2cf8bb702a6)))) (q (q (q (w 0x14e65e845d0a8a 0x294466e8c2f0e29 0x32c412881b0f66 0x197c1f38b190c4a) (w 0x8b4205805308b6 0x323c52380411236 0x9400480a518ce 0x247472380f3109a)) (q (w 0x244c48688c71246 0x15406a80050de6 0x9637781e1009e 0x1e5c4ee83ab1edd) (w 0x18b422080810852 0x1824026803d0a9e 0x169c37c404187e6 0x5e45158113194e))) (q (q (w 0x1b643698c9d1622 0x30e44d381370c2a 0xfcc2a7858b166a 0xe3c19840538106) (w 0x169c23786c91562 0x96430a8b950db2 0x2cd461c89a7026e 0xf9c19186090a9e)) (q (w 0x1560f0803d133e 0x44c653804904b1 0x1b4c64e8b1102f2 0x269c09b86150db2) (w 0x30e4304854f166a 0x15602a85050093 0xe3c58887432175 0x1c540788c9d107e))))) (q (q (q (q (w 0x185436c86c90da6 0xf9c2a78b35134e 0x1544b68f570103 0xf4304804100a6) (w 0x140f081b307e6 0x1792020c04f004a 0x17f4596800d0ace 0x15609b823f0af6)) (q (w 0x15438282390019 0x2fcc07e8860801b 0x3e5424c8fc7011b 0x438c3768a4b1f7e) (w 0x17d408c8003005a 0x29616d8d588123 0x244c48680ab9236 0x46404880c3922a))) (q (q (w 0x183458540918bea 0x232065c2410bfa 0x16842ce81790926 0x292c7df854f01de) (w 0x2442fa802d01ca 0x23604885f50366 0x2ff42d886af0e01 0x28fc0ae81208123)) (q (w 0x24449189af17c6 0x15ec2be853d08be 0x24340748889122a 0x48461280e081ab) (w 0x2f8c51f815d0bf2 0x29443588923135e 0x1c143b48a3314da 0x22245ec80d5026e)))) (q (q (q (w 0x1bbc0748915121a 0xbc400640d5811a 0x216c0dd88a6801b 0x13ac4ed884510ae) (w 0xf3c159889881c3 0x1d3c642839512b2 0x14f420f80090142 0x17a4070845f0aee)) (q (w 0x78417880550232 0x2fbc06b85f909fa 0x28cc00185fd0482 0x1db43e9878f0ed2) (w 0x5f404680d5001a 0x2594685889080ab 0x1544af896d01c3 0xc5f782f10232))) (q (q (w 0x1da45288a6d1466 0x15604680d5001a 0x24c449c8b6d1115 0x29b402a892b1252) (w 0x341788bef0ed2 0x35408c808d0006 0x3606a81190186 0x1462a78b5500a1)) (q (w 0x1bbc02ac00d011a 0x124c32182dc8187 0x19742fc84fd11c2 0x1c5c38a82ab0b4e) (w 0x33c1f786af04fe 0x356074888902fe 0x372c24986771c91 0x245f98c790c5e)))))))) (q (q (q (q (q (q (q (w 0x170420f891d0d6a 0x1db43c78e5b17c6 0x5fc065884d1082 0x3c648680e91112) (w 0x23a422f815d09d5 0x1c5c2bd857d0b4e 0xfbc06a86af026e 0x1f4c0788923019e)) (q (w 0x21043b4876d14a2 0x32c0bf884d0b96 0x3a4489890d1112 0x23400680550186) (w 0x157c23b89d6801b 0x125c07585f30be2 0x154c1b18e7f1bda 0x13ac274845f0aee))) (q (q (w 0x2ec43ed806c80ab 0xe5413a8055079e 0x4c1598ac51b46 0x1e3c3e987ef13da) (w 0x26dc5198aed14a2 0x3be405087690eda 0x5f4006841f0012 0x15d46c140559946)) (q (w 0x6b430488df083e 0x1f6a02ac05500e6 0x3d5a036c5f310be 0x17bc1bb865d17aa) (w 0x26dc2498a510fde 0x2d24285850d0ed2 0x259c4e080570b5a 0x257c4b1896112da)))) (q (q (q (w 0x5f4379800d00aa 0x1d8c64f8caa80ab 0x2032046c6d1087a 0x1e443b787d504ba) (w 0x35640f080a1158a 0x4c09b857d08be 0x8c47e280308187 0xee44488cd91cce)) (q (w 0x21cc00f8adb18aa 0x258c4b088d312da 0x4f41cc83970186 0x5f402a813700fa) (w 0x7e001808d001a 0x87c0418cfd1265 0x328c72d8dcd0676 0x5b442780130063))) (q (q (w 0x24e449585ad1252 0x344968003011a 0x107c74b800880ab 0x24a402a80d91266) (w 0x23449c892b0b5a 0x156006892d0006 0x4c55b8031109d 0x24e42d6805500fa)) (q (w 0x34496892b1252 0x7e00f8003011a 0x1a448718625138d 0x9ec32e8ded08be) (w 0x104400487290142 0x2a5c3e98f2b083e 0x329c3b684830f02 0x29842828f9503c6))))) (q (q (q (q (w 0x12642b088e08063 0x1414018807d132e 0x37c7ca8fbf1f8e 0x298401686ed1496) (w 0x391a00fc01f001a 0x245c05d84fd0222 0xb408780aa805b 0x243448a891303c2)) (q (w 0xa9c20f80cc805b 0xc630481ad00e6 0x391c0048d7f1b05 0x18240188065083e) (w 0xb40528017035a 0x245c4e0876d0fa6 0xb64868913122a 0x244c48a80730155))) (q (q (w 0x7c0168137121a 0xb6377801f801a 0x23a42d68ad11239 0x38a2018c53d1246) (w 0x391c20f80090086 0x15f422f803117c6 0xc648989150af6 0x141c3168c6d1099)) (q (w 0x10e48984fd1c8e 0x28408480871a65 0x16bc444841f0012 0x10c05d8ca70b4e) (w 0x396c5ec8031026e 0x244c6d4890d0bea 0x7c0168917122a 0x32ca00fc00d03c2)))) (q (q (q (w 0x117c23489b513c2 0x15f42a28d90805b 0x153c07d40318af6 0x2840728fb302fa) (w 0x1bbc006841f0012 0x7a02aca4b003e 0x38aa041c6ef0426 0x21e49689870746)) (q (w 0x14c7d18b071589 0x5e40e28087059e 0x182458887970026 0xf402684410c0a) (w 0x2bb43c7854f07e6 0x79c3b4876d1466 0x2400680a10106 0x1bbc02a801f083e))) (q (q (w 0x78c1b6864880a7 0x4c0bc81c50566 0x18143048b110f2e 0xfcc01e804d0882) (w 0x24a420f80090a9e 0x15437780530426 0x792009c01f001a 0x17c43b885a7184e)) (q (w 0x394c13d80330fae 0x2324254841f0012 0x15f42bd845f0aa2 0x244c0f08ca50062) (w 0x7c09b80538086 0x4c00689170bea 0x118400c815280ab 0x12442a887c502aa)))))) (q (q (q (q (q (w 0x11dc26185770886 0x157c13d84e908be 0x1db42f885f30fa6 0x247298ef90066) (w 0x7c0f08053083e 0x10c37989191226 0x4c00689170bea 0x7c00981b300aa)) (q (w 0x28cc070400d82be 0x4292009ca5114da 0x3200cc60b083e 0x5c4bf400d8002) (w 0x7e6b78912802f 0x4e4af801312d9 0xcda00dc31d0035 0x4c49440438aa2))) (q (q (w 0x342108fac8027 0x3401e80c880a7 0x924022847a80ab 0x220c026854f08de) (w 0x22ac02a88c116ee 0x232022c00d1176 0x15600680c90006 0x23047168aab0e89)) (q (w 0x30dc02288b300aa 0x5c45888b51176 0x14c0be800d1156 0x1bbc21087331156) (w 0x344f3815f001a 0x11600680c8802f 0x57c00490251121 0x222c4508845084e)))) (q (q (q (w 0x15612c8bac80a7 0x20a2041c2f90501 0xbe4662408785f2 0x29617c8cda811b) (w 0x22055c2f91b05 0xbe485240bb98ee 0x33e64780088187 0x1c7a06cca470011)) (q (w 0xbe406640e185f2 0x3a60e68008819b 0x33b2075c2f91925 0x22400440f185f2) (w 0x2607380088113 0x5a073c6331cdd 0x2efc70f40178002 0x1084006875c81e7))) (q (q (w 0x3f600185fc81f7 0x23c45986ef0079 0x22ac0228dad1c9e 0x211c28480fb1172) (w 0x57c00688b11176 0x5c4d784211ab2 0x41e8128d58811f 0x44e0658109908e)) (q (w 0x2c8c4418ec50211 0x22e408988b309ba 0x42646082d71176 0x230408481071805) (w 0x22ac45c88b11176 0x3ec0af85e9001a 0x23e2108017011e 0x18b455f88cf0449))))) (q (q (q (q (w 0x23c5f18fff0032 0x5e022801701f6 0x279a00cc1450121 0x1472006c00d002e) (w 0x214200bc9d10f52 0x88c25040458016 0x2460de88aa811f 0x32207dc1bd1159)) (q (w 0x332068c00d01a2 0x18240d6807306fe 0x41e2b386c4819b 0x3aa073c0e70e1d) (w 0x172425387291932 0x3408240eb8cea 0x18b41658b18820b 0x52c474857a8213))) (q (q (w 0x2494020892c8227 0x3a449f4117801a 0x25044a68d0100ae 0x1437780e8823f) (w 0x344087800d023e 0x39640af811700fa 0x24fa074c6ef0c82 0x2534680805707e6)) (q (w 0x258202bc00d1282 0x15c02089810c46 0x1f40af811701d2 0x43c320800d1cb2) (w 0x15e377860901a2 0x1bbc02b80cd037a 0x1f6028811880af 0x437780d100ae)))) (q (q (q (w 0x1174242811080af 0x4744e3807f0da6 0x182402b862d003a 0xd0a02bc0d10dde) (w 0x13c048407f961e 0x34637782f1001a 0x22ac074c15f022d 0x3460688117837a)) (q (w 0xdaa08fc1950491 0x33bc25080d72032 0x24e402b8931001a 0x406464840d79256) (w 0x8ac111884f00a6 0xc2fe80d71156 0x45c0af80511252 0x1bbc06889391f66))) (q (q (w 0x3449280571262 0x15e458f40539266 0x1cfc3d8865d1432 0x197478b40d19d3a) (w 0xf7c3b18c5f0b4e 0x57c49480d181a2 0x3449286ef1f62 0x35e49680531266)) (q (w 0x169c2d6811f1255 0x24a439f8f170942 0x197c07488ab02be 0x1bbc49680d71272) (w 0x3449280571262 0x24da06bc0531266 0x35c37786ed05e2 0x22ac047883881d3))))))) (q (q (q (q (q (q (w 0x17f42fc862309fa 0x1440af80031252 0x24e4376865f126e 0x14c18d80d701d2) (w 0x249402b89310dde 0x13a2029c933001a 0x201c04d85090c86 0x4029408f8072)) (q (w 0x3402780c880a7 0xf40af821881af 0x102074c0d70dde 0x47e0af8117801a) (w 0x22d445d80d11161 0x13c07d4121915a 0x1241f940fb801a 0x97c2d680f28093))) (q (q (w 0x24f46808049127e 0x1bbc0de88ad02be 0x253402b894501ae 0x4006894101d2) (w 0x124195893e81e7 0x7840af8d011b92 0x35c4a6894101e6 0x34377805301d2)) (q (w 0x409402280928093 0x22b40af893d1a02 0x25144a380530092 0x2504074894d00ae) (w 0x11600080f3001a 0x2304024c15f0081 0x47c0224093801a 0x20604083f281e7)))) (q (q (q (w 0x57c4588b4314d6 0xf9c0798e5905ae 0x3a437780570126 0x14c0de804501ae) (w 0x24c02488ba8127 0x126022800d037a 0x22d40af80810009 0x1240df8987037a)) (q (w 0x3a402986ef001a 0x12602280d700ae 0x157c4a4803b0511 0x380c33089c908fe) (w 0x33cc5de80630c4e 0x1fe4412815f12da 0x23bc4c88fef118a 0x1bcc07480531332))) (q (q (w 0x11418d805701ae 0x1ec226403b8092 0x33ec23f85b31ece 0x14143138e030132) (w 0x28640af896519e6 0x1ec44c48a69152e 0x339487287a90f5e 0x14c377831b0076)) (q (w 0x15c024804501d2 0x185436986d88077 0x153c59a89a700c2 0x226c5d7897507e6) (w 0x259c08b88bb0016 0x3e8c8728af902be 0x1bbc01d899f1326 0x11406b80e900a6))))) (q (q (q (q (w 0x261a01dc0570092 0xec4c0897f008e 0x3a402980570092 0x3ea01dc001008a) (w 0x11601d86ef05e2 0x1e5424c8bf310a1 0x24fc12f8a1f127a 0x6f4456805102be)) (q (w 0x251c4a2804501f6 0x14c3778057001a 0x6f452b40458076 0xbc4024c00d009e) (w 0x2fc2030c03b0dde 0x23044b68863190e 0xf2c504863a80f7 0x22ea040c3970726))) (q (q (w 0x24e45c88470c52 0x1ec18f808103c6 0x3bcc11984a12036 0x15c0308045001a) (w 0x17e427e85fd037a 0x14c028815f0006 0x20602486ef0076 0x1ee4608fdd00f5)) (q (w 0x158c625875110ad 0x1ea44db88bd050a 0x20405983a10c76 0x17e427e807b07ce) (w 0xec028815f0006 0x1840de80490dde 0x24c022805300ae 0x184022805700f6)))) (q (q (q (w 0xc2fc84fd037a 0xec029805102be 0x37e2022c0490dde 0x151c2b9857b0216) (w 0x2040228dfb0da6 0x1440af80030bf2 0xec3778049037a 0x406c18f8c52808b)) (q (w 0x36b403d8909143e 0x1140068ef30466 0x13f42fe82f100ae 0x1440af80030bf2) (w 0xec06b86ef00a6 0x24f46e487b880c3 0x2514456893f04be 0x1ea431d407b801a))) (q (q (w 0x2ecc05189b7046e 0x17f4178800d117a 0x57c03d83a10006 0x35c377805300a2) (w 0x1840598057008a 0x11c46040618076 0x1ec03088bb1172 0x35c028815f05e2)) (q (w 0x11401d80530dde 0x23c431404780ae 0x20b44b940619332 0x1b2403090e51562) (w 0x27240d486250e0e 0x1ebc54b87a914d2 0x1fc4ba4061886e 0x1eac534801300c2)))))) (q (q (q (q (q (w 0x287c21b83a10f52 0x8ac11180bd0942 0x42a42fe84fd0166 0x1440af80030bf2) (w 0x11c0f080c905e2 0x1bbc02b800d008a 0x4e000803b00a6 0x20ca01dc05b1d05)) (q (w 0x2fd42fc40458446 0x2492023cb391656 0x14e009800d02fa 0x24b40af80410121) (w 0x14c009800d02fa 0x313c1de40618002 0x1fd43db829d0d6e 0x104455821f0e92))) (q (q (w 0x340be892d02be 0x184061860b00a6 0x15c06b80e90026 0x1bbc02340538002) (w 0x4c06b805701d2 0x94c6d0401380a6 0x4c454404784b2 0x6da027c00d009e)) (q (w 0x2474006884d0a1e 0xddc2f740538026 0x4c006890e80af 0x22a40d9800480c3) (w 0x9448b4005921e 0x4c006890f1152 0x34002402582be 0x16012815f0026)))) (q (q (q (w 0x12012c63301e1 0x2c038407b837a 0x57c009892300a6 0x3ac0184053800a) (w 0x2c4448565122a 0x14f4275809b109a 0x24342be857b08be 0x1c6009815f1226)) (q (w 0x1d4c3a586330369 0x3407580f680ff 0x76457a81328103 0xe6c44480b918a2) (w 0x3a744f583df07ca 0x1c1568948811f 0x189c2c0858508ea 0x36cc34b8e0304fa))) (q (q (w 0x1ebc3d88a971432 0x1fc0408915011e 0x7ac0f6886d0096 0x1c44038814f0296) (w 0x28b453489c90ea6 0x57c489890d00c6 0x248432088c70636 0x1e009800d121e)) (q (w 0x30241eb8c991191 0x42fc67d8625122a 0xc6c48680071246 0x391c26589210ea6) (w 0x34487891d02be 0x1e009800500f6 0x38842d386b31851 0x2dcc1f280d3122a))))) (q (q (q (q (w 0xe4426800b1112 0x27440038dcb1236 0x231c48680631392 0x132c18d8913000a) (w 0x243c0af807b1c8e 0x1e009891d001a 0x1e0038013122d 0x4c01cce47017d)) (q (w 0x12e03d806102be 0x244c06680d100a5 0x184025815f0026 0x16002800700f6) (w 0x14003c0131239 0x6ca002c013122e 0x356c779404b8026 0x372c0c18ad280a7))) (q (q (w 0x6cc06683e5122a 0xac2fa831b1112 0x4c006890f121a 0x24740028049009e) (w 0x40c08240498026 0x14942fc4063801a 0x1c663480311616 0xea416c809d0575)) (q (w 0x1abc528871501aa 0x9fc4ac8769074e 0x1c409b8b6f00be 0x2d2c43680631246) (w 0xf940af89131232 0x22240bf800d121e 0x4c48688a90056 0x1b745a7405f8c82)))) (q (q (q (w 0x28fc2fc86b51bf6 0x24545ec80191246 0x2224486800d00be 0x2eda02fc0130056) (w 0x2c2c0a985f90a4a 0x111a031cb4b00e2 0x17f46fd8e450dba 0x248c1418a3f0bf2)) (q (w 0x319c03189150032 0x17c30580cf01b2 0x2434024815f001a 0x4c002802b1112) (w 0x1174319870e8033 0xba45a583bd094e 0x2ec08c801d00ce 0x9c4334401d8c12))) (q (q (w 0x1bc4178877b1246 0x245401588890de6 0x6400e891b0096 0xf940bf89bf109a) (w 0xac48988a91112 0x4c006890f121a 0x66002804902be 0x22241f281010625)) (q (w 0x243401588a91ca6 0x57c009800d121e 0x18040bd85fc803b 0x1400e80188097) (w 0x660de8007800e 0x7611582510d75 0x29a454b81f7004d 0x361c3d487af1392))))))))) (q (q (q (q (q (q (q (q (w 0x213444485090136 0x34487890d1226 0x12c111815f0026 0xc6c85f4027817a) (w 0x13f46048625121e 0x8ac3a086010bfa 0x1240038013001a 0x640138019000a)) (q (w 0x14024815f001a 0xc6c0ad4019800e 0x180457386d309fa 0x57c00682f11da2) (w 0x4643ca81bd0456 0x640248007003a 0x144024401d800a 0x225a013c019000a))) (q (q (w 0x244c42688891b96 0x34487890d0056 0x6f4024c15f0026 0x6401381190097) (w 0x24740038005003a 0x2b52002c0010026 0x4c4864007847a 0x4c00680888033)) (q (w 0x640308009000a 0x2a2004c0050026 0x10448b40198132 0x1840af8013001a) (w 0x26dc1cd8ab8803b 0x22241f283130e92 0x243c486802b1ca6 0x140af8013001a)))) (q (q (q (w 0x22a4027801d0012 0x6f4004c0010026 0x2d347088112803b 0x20c30584551e02) (w 0x18b462a808d044a 0x143a487f5070a 0x2e9c06086e2804f 0x245402d829d19a2)) (q (w 0x1d24013812301ba 0x57c00681590c5a 0x245c00e800f0d1a 0x142fa8009008a) (w 0x10600487530026 0x16c14e80db1245 0x1b243a9802701ba 0xf943a487f50736))) (q (q (w 0x34487890d1112 0x24002862d0026 0x3c00e80410bea 0x9e00981b3001f) (w 0x21342838319015d 0x126403a88890016 0x1940de891b1b96 0x245c07689150116)) (q (w 0x34487890d1226 0x3c004815f0026 0x17fc0254041800a 0x57c013811901be) (w 0x1040078009000a 0x2c69c40418002 0x3c0048005021a 0x2434006890f0082))))) (q (q (q (q (w 0x245448b815f1226 0x2e00e8013004e 0x17c418784fd0051 0x20543d587f119ca) (w 0x248c00b87fb069e 0x3c0208005021a 0x84006890f07ca 0x24540c189170b5e)) (q (w 0x2c444890d004e 0x372c0de40178026 0x5c48d849900ea 0x2c4448027122a) (w 0x344878009122e 0x4c0af8913121a 0x2c00781188017 0x2ce4595400f804e))) (q (q (w 0x17fc2d38b96802f 0x126400e80491b96 0x24540c1800f1236 0x11444483e5004e) (w 0x243401089130016 0x57c009800d121e 0xf14002c009000a 0x2e20e80048013)) (q (w 0x12006c0950009 0x1004002400f816e 0x7616480048027 0x12010c1ab0009) (w 0x101c0024027833e 0x10621280048053 0x12022c3d90009 0x1f640024049880a)))) (q (q (q (w 0x13e70980048097 0x1202dce3f0009 0x6e4002405fa0fe 0x26004805880c3) (w 0x1202ccdb50009 0x194400240639fea 0x19e1e9800480cb 0x12038c5d30009)) (q (w 0xd84002407597ae 0x16607800480f7 0xe346008ba90029 0x22145ca40158a9e) (w 0x30ec2a780150dd2 0xac00f40159802 0x248c1fa8436803f 0x1fe487802b1112))) (q (q (w 0x24fc49e8ab71281 0x2064a2894d10a2 0x117c275849f1369 0x1741c5857d0f9a) (w 0x2a2412387a9026e 0x243a041c31b13d6 0x30744da40898016 0x342be845f005a)) (q (w 0x182c01d85f4805b 0x17c53e408b801a 0x14ec0bc80f51192 0x15ec016853d0236) (w 0x94489891b194a 0x1fac3eb800d0c16 0x197451f8728805b 0xdbc063847d122e)))))) (q (q (q (q (q (w 0x28444db82af07be 0x4dc0f383651512 0xc6c1478825005a 0x943758919118e) (w 0x244c2fa800d0c16 0x57c044891b123a 0xb637788a90116 0x1bbc016815f1ca5)) (q (w 0x1f1c160402d801a 0x28441cd83df0e1e 0x12c01881371512 0x11740388c788097) (w 0x2b436e8635122e 0xb5438580b90e1e 0x28441b289b70736 0x20943798ef91512))) (q (q (w 0x2464463831b051e 0x28fc2fc4071801a 0x9ec27e8505122e 0x1c409b857d08be) (w 0xa3c3eb804b17b2 0x231c005890f0636 0x12e489800d1232 0x19642d384930341)) (q (w 0x3dfc42689170e52 0x1d9467b804f00ea 0x19bc01d8dfd010a 0x244c729804b123a) (w 0x1bbc454802d001a 0xc02016c5f502be 0x164444404b87aa 0x380c2dd84930b4e)))) (q (q (q (w 0x13e3fc87d71b82 0xa1c13c80ff00d5 0x794041805d0046 0x26dc4ec8a671422) (w 0x1fc44487a907ea 0x162c02789170056 0x1bc3eb8923118e 0x8e48789190636)) (q (w 0x22243d489b71abd 0x8d448b802b00fe 0x1bc3fc8023122a 0x248c48c890f0636) (w 0x34489891d0016 0x2f4404f40238c82 0x17d45d380a511d2 0xcfc29c4059801a))) (q (q (w 0x42458c8455098a 0x17d4005862d0246 0x243a02ec68d122e 0x1ab40058a5109be) (w 0x16c46af88490ed2 0x17401588890302 0x248c0118059122a 0x17c42d3805e8047)) (q (w 0x329401880331192 0x1dc477c81370aa2 0x244c72382cf009e 0x20e2018c91d001a) (w 0x395a027c31b07ea 0x32c426831d0292 0x17e427e804f121e 0x22242fa80251616))))) (q (q (q (q (w 0x244c01889170056 0x247432f860b001a 0xcc11a40259236 0x222401589171c8e) (w 0x247401289151e4a 0x8c48d89131246 0x9406185f4804b 0x3472980230c16)) (q (w 0x57c01686ef1152 0x4e00982928047 0xc4418a80b10169 0x963d487ef0032) (w 0x4e413c82b50601 0x12a016c13b0f0a 0xc54693877904f2 0xc41d38d248063))) (q (q (w 0xb400c87f90f66 0x3be407f813b062a 0x28401289b703ca 0x124200cc0251392) (w 0x217c4d2402d8a06 0x8a018c98512f2 0xfd40e440238002 0xec061404b8b76)) (q (w 0x104011403b801a 0x182423480aa8047 0x54a027c023001a 0x6b4304807300f6) (w 0x21cc1d0891280b3 0x166011805880bb 0x37b422f89a7127d 0x17e011800d04f6)))) (q (q (q (w 0x17c27e81111a01 0x25144a0802314ba 0x1db43e98dc900b2 0x24f448788ad034a) (w 0x17e49a800d10e2 0x34443b89ab122d 0x8c086800f0636 0x2982035c00d0142)) (q (w 0x3403586230072 0xf201cc023001e 0x292c10c803d8046 0x1d6a01cc0230072) (w 0x1a94430866b13c2 0x26ac27e8507061e 0x3942a7887f0fca 0x43452580a10366))) (q (q (w 0x15da035c00d0046 0x1c642348c630d6e 0xa45f58005800a 0xeb47ca8f851e56) (w 0x438c52580a100d6 0x3401c810d14c2 0x17c49a80590046 0x391c01a89148073)) (q (w 0x246c49189170366 0x8c007831b0c46 0x203a035c00d0142 0x2452037c0a11e96) (w 0x1bc48b81b30246 0x34011821f061e 0x26dc50240718d1a 0x263c43f88eb004a))))))) (q (q (q (q (q (q (w 0x9605086ed00de 0x24542c38ce710bd 0x21b40d989210032 0x3e9401288c71232) (w 0x1c41d28a6121c6 0x66006802300d6 0x2cd468480650a21 0x337c1bb806c804b)) (q (w 0x1b340bc850b004a 0x2a5c50c81e31606 0x1ebc3d889b714a2 0x3f5c4de87a90f56) (w 0x8c006800f1462 0x25844b1805f126a 0x4f402c896512da 0x19648986ed10e6))) (q (q (w 0x87c316834501b9 0x4f47e9885500ca 0x21cc4898a4b00ba 0x24d402c800d0032) (w 0x6601c802300be 0x8c006810d0241 0x3c7be8bbc8073 0x196011800d05ae)) (q (w 0x153c012802108f5 0x41943d08590804b 0x22cc53584dd10be 0x28b450c8099004a) (w 0xc3c21c87a90f62 0xe44608065043e 0x24d402c802314ae 0xe8445a88b1116e)))) (q (q (q (w 0x64433805f1152 0x8c1788a5c8033 0x224c00740258032 0xe6011800d0c46) (w 0x245444481810f71 0xe448d81b30056 0xe600680230142 0x9401c82f11495)) (q (w 0x9600c80590046 0xc49f88fd1bd9 0x6943b680510fa6 0x24f44a28dc914ba) (w 0xe6011800d121e 0x21841fa87951e55 0x3c187821f1f4a 0x188c03782011fa6))) (q (q (w 0x3445e83a10dda 0x3c94444405f8046 0x248c0d9802b122a 0x34050805f1236) (w 0x151c220405f8046 0x17e46fd852b0a4a 0x1447e9800310aa 0x244c525805d117a)) (q (w 0xfc012803900be 0x6400680590046 0x3df46d940258002 0x13f400b82d7001e) (w 0xbc400188c10bf2 0x340118a5700a2 0x445488670742 0x16400c8025115a))))) (q (q (q (q (w 0x3bc12440198082 0x57c00c40258046 0x2c4422040198016 0xe6011804d0a9e) (w 0x153c021805b01c5 0xfe01180191872 0x117465784ab199d 0x2eec0d6807b18aa)) (q (w 0x1b4c01186090032 0x8c304810f023a 0x2a3c1c88a88809b 0x117400e8daa80b3) (w 0x1ec5ce804f00aa 0x760118609035a 0x3a5a027c49314dd 0x4dc5258fa50b5a))) (q (q (w 0x3e54039815f003a 0x3471e8a611f7e 0x76026803f0046 0x7401180870019) (w 0x117c0278062807f 0x1ec09b80ab192a 0x345258073035a 0x8c304803f003a)) (q (w 0x8c006860901c2 0x8c03e401d9f5a 0x8c07c403f803a 0x16c01b404d803a) (w 0x8c61c854f0086 0xde01f804d0032 0xfe01183eb0031 0x7401180370231)))) (q (q (q (w 0x4449e401d8002 0x340118d011b92 0x84023401182be 0x6461c80430072) (w 0x4600880378046 0xe6013802300ed 0x32008c0111281 0x7244b6404385fa)) (q (w 0x10c4b28b671f9e 0x8c0af854f001e 0x258201ec03d001a 0x260418d806f02be) (w 0xdc006803d0087 0x4600e80110072 0xde2dd83f50f0d 0x2f1403483451a6d))) (q (q (w 0x8c31681150076 0x440d9403d8032 0x41c44240118046 0x136c538863308ba) (w 0x14b464f804918be 0x6400986d11ec2 0xcc2f840478046 0x57c6808dc9127a)) (q (w 0x24fc4a685ad001a 0x25b2019c0111282 0x2592026c31b00de 0x13403788910096) (w 0x8c0af800f0636 0x13e00e8047001a 0x2a144bf81c91301 0x3454d804f130e)))))) (q (q (q (q (q (w 0x7400880470066 0x21541ef86da809f 0x259446a801b0392 0x1bc66f806112be) (w 0x17ac001831b009a 0x640af803f001e 0x74023800d0046 0x11c019804f0086)) (q (w 0x3e008801d001a 0x20200dc0230219 0x3c00d803d02be 0x16200dc01d0022) (w 0x33242bd8dad026e 0x1fd4088830f0d6e 0x340af821f1672 0x3c01d801b0046))) (q (q (w 0x1e2c02c400f803a 0x18941b889ea8037 0x19740738a710736 0x14b40248c5f0cc6) (w 0x6400986d11ec2 0x3448e831b0046 0xce0af89128027 0x248c2d6865f1e2e)) (q (w 0x2454487891d0026 0x4e006801d1236 0xca01dc02314e1 0x248c01e884d156e) (w 0x2454009862d0076 0x3c48b801d1236 0x57c090400f8022 0x460078023001a)))) (q (q (q (w 0xe44588e2d1e2d 0xb5c025888302be 0x3445d80111182 0x3c45c88b5115a) (w 0x57c4584011803a 0xe44598e2d0012 0xdc441803d108e 0x228c008810d1182)) (q (w 0x22e445a88ad0046 0x2974004c01d001e 0x460af8a4a801f 0x240078fbf0c46) (w 0x57c7234013801a 0x245c490891d0996 0x340048013121e 0x1140178d648027))) (q (q (w 0x1ca2017c0230a9e 0x19c64e867b0b92 0x153c0178b7b0d86 0x1c62017c0130046) (w 0x218401480c50cd6 0x3e141878319113e 0x1bb452580a100de 0x57c53090e31f2a)) (q (w 0x7400c8023001a 0xbc00780130012 0xa40628004801f 0x394c4898f851112) (w 0x6400683ad02be 0x245400e891b0046 0x4c0078917005e 0x169c32e8056800b))))) (q (q (q (q (w 0x294424382490d52 0x3e4db87ef0ed2 0xfd46dc812516a5 0x5e40138f2b1f9a) (w 0x1d843d487ef001e 0x263c7d28769136e 0x13f418780e511d6 0x3c1098ef8801f)) (q (w 0x2843f284ff0a06 0x29745308a4b00de 0x240098005001a 0x6cc0af80230a9e) (w 0x156c016400f8046 0x164427480310132 0x26dc53687d30fde 0x263c2d687690eda))) (q (q (w 0x3405084991286 0x16b4376801902aa 0x438c7ca8fa50022 0x14007800914c2) (w 0x17ac4644011803a 0x76c0ec8079024e 0x13244268179045e 0x347298913156e)) (q (w 0xeb40af85ad0032 0xfd444489150046 0x24542d689e907be 0x245c48d89211246) (w 0x140078011121e 0x295c004801d0026 0xbc2002c0010012 0x2d442fc40098046)))) (q (q (q (w 0x142e0802302be 0x460538018801f 0x24f2009c02300a1 0x25c0af81810f72) (w 0x2514428888d127e 0x64141801d001a 0x9e00780050022 0x36b4014c0bd0035)) (q (w 0x8c006815f1126 0x9c00280190506 0x224c0af85e2805b 0x60441282470dfa) (w 0x248448a8319094a 0x24644268b411112 0x3c013802d118e 0xa0c011800d0012))) (q (q (w 0x3e00280110032 0x14007800914ad 0x3e00980048013 0x1400c8023000d) (w 0x25c622893c800f 0x1c42880bd02be 0x24fc6ea8abf128e 0x740068945129a)) (q (w 0x31540118adb0012 0x4600780050032 0x2f400d801f1229 0x36b400185f9002e) (w 0x74011800d02be 0x3c0088007000a 0x9401082588007 0x8c00a85eb007e)))))))) (q (q (q (w 0x24002801d0032 0xc52e40078006 0x57c11e80fc801f 0x8c00380050032) (w 0xac17180288023 0x3e945258f251e56 0x446d690e31f2a 0x7400c800d02be)) (q (w 0x1c0018009000a 0xd44594003801e 0x1440ae88b11b5a 0x2afc45d8a8b02be) (w 0x8c56d8c551ba2 0x6402988470632 0x22e44608a57001a 0x740048003115a))) (w 0x2c0208001000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h91 h95 h97 h107 h108 h114 h115
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,Z783,Z1533,(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,⟨⟨Z282,Z3939,Z282,Z282⟩,(R Z964 u91 91),(R u34 Z1814 34),Z2799⟩,⟨⟨(R u1 Z420 1),Z4026,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1155 u31 31) u55 55),Z2014,Z3085⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,(R u82 Z1325 82),Z2236,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,Z805,(R u127 (R u95 Z1589 95) 127),(R (R (R u115 Z2645 115) u119 119) u123 123)⟩,⟨⟨Z320,Z3960,Z320,Z320⟩,(R u82 Z1009 82),Z1880,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z459,(R Z4048 u91 91),Z459,Z459⟩,Z1197,Z2047,Z3223⟩,⟨⟨Z656,Z4165,Z656,Z656⟩,Z1400,(R (R Z2325 u111 111) u125 125),Z3595⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3881,(R Z165 u2 2),(R Z165 u2 2)⟩,Z823,(R u95 Z1637 95),Z2700⟩,⟨⟨Z349,Z3980,Z349,Z349⟩,Z1058,(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z529,Z4070,Z529,Z529⟩,Z1225,Z2083,Z3337⟩,⟨Z702,(R Z1443 u91 91),Z2358,Z3641⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3916,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z894 18),(R (R Z1770 u43 43) u51 51),Z2756⟩,⟨⟨Z391,Z4008,Z391,Z391⟩,(R u18 Z1094 18),Z1955,Z3007⟩,⟨⟨Z593,Z4105,Z593,Z593⟩,Z1280,(R u34 Z2131 34),Z3452⟩,⟨Z724,Z1501,Z2378,Z3726⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3801,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z787,Z1538,(R u115 Z2525 115)⟩,⟨⟨Z293,(R Z3944 u91 91),Z293,Z293⟩,(R u18 Z974 18),(R u98 Z1829 98),(R Z2804 u114 114)⟩,⟨⟨Z429,Z4032,Z429,Z429⟩,(R u95 Z1166 95),Z2021,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z632,Z4143,Z632,Z632⟩,(R u82 Z1332 82),(R Z2247 u43 43),Z3525⟩⟩,⟨⟨⟨Z113,Z3849,Z113,Z113⟩,Z811,(R u95 (R Z1600 u91 91) 95),Z2665⟩,⟨⟨Z331,(R Z3964 u91 91),Z331,Z331⟩,Z1021,Z1887,(R Z2911 u128 128)⟩,⟨⟨Z489,Z4053,Z489,Z489⟩,Z1202,Z2054,(R (R Z3227 u125 125) u128 128)⟩,⟨Z663,Z1411,Z2330,Z3614⟩⟩,⟨⟨⟨Z184,Z3899,Z184,Z184⟩,Z828,(R Z1658 u128 128),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z353,(R Z3984 u91 91),Z353,Z353⟩,Z1069,(R u34 Z1918 34),Z2965⟩,⟨⟨Z543,Z4076,Z543,Z543⟩,Z1229,(R u107 Z2094 107),Z3352⟩,⟨Z712,(R (R Z1469 u31 31) u61 61),Z2363,Z3661⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3921,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z903 82),(R u115 (R u107 Z1780 107) 115),Z2768⟩,⟨⟨Z399,Z4012,Z399,Z399⟩,(R u82 Z1109 82),(R (R Z1982 u47 47) u55 55),(R Z3017 u114 114)⟩,⟨⟨Z603,Z4111,Z603,Z603⟩,(R u18 Z1293 18),(R u98 Z2151 98),Z3462⟩,⟨(R (R Z750 u31 31) u47 47),Z1506,Z2435,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3809,(R u65 Z28 65),(R u65 Z28 65)⟩,Z791,Z1542,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z300,Z3949,Z300,Z300⟩,(R u18 Z985 18),(R Z1850 u108 108),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4036 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1184,Z2039,Z3177⟩,⟨⟨Z645,Z4151,Z645,Z645⟩,(R u59 Z1350 59),(R (R Z2297 u47 47) u61 61),Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,Z815,(R Z1627 u31 31),(R u115 Z2680 115)⟩,⟨⟨Z335,Z3969,Z335,Z335⟩,Z1032,Z1894,Z2922⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,Z1213,Z2058,Z3319⟩,⟨Z668,Z1433,Z2339,Z3618⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3903,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),Z2745⟩,⟨⟨Z380,Z3988,Z380,Z380⟩,Z1076,(R u98 Z1937 98),Z2992⟩,⟨⟨(R u107 Z556 107),Z4083,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1236,(R u107 Z2103 107),Z3399⟩,⟨Z716,(R u95 Z1474 95),Z2368,Z3682⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3925,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u115 Z1791 115),Z2782⟩,⟨⟨Z403,Z4016,Z403,Z403⟩,(R u82 Z1119 82),Z1988,(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨(R Z613 u108 108),Z4125,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u18 Z1302 18),(R u98 Z2163 98),Z3467⟩,⟨(R u95 Z767 95),Z1513,(R (R Z2459 u47 47) u64 64),Z3759⟩⟩⟩,⟨⟨⟨⟨Z88,Z3826,Z88,Z88⟩,Z795,Z1548,(R u115 Z2630 115)⟩,⟨⟨Z309,Z3956,Z309,Z309⟩,(R u82 Z999 82),Z1866,Z2897⟩,⟨⟨(R u65 Z449 65),(R Z4042 u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1190,Z2043,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z651,Z4161,Z651,Z651⟩,(R u59 Z1361 59),Z2307,Z3582⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,Z819,(R (R Z1631 u31 31) u64 64),Z2690⟩,⟨⟨Z344,Z3976,Z344,Z344⟩,Z1044,(R Z1901 u97 97),Z2947⟩,⟨⟨Z513,Z4064,Z513,Z513⟩,Z1218,Z2062,Z3325⟩,⟨Z679,Z1439,Z2344,Z3633⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3909,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z385,Z3998,Z385,Z385⟩,(R u18 Z1083 18),(R u98 Z1944 98),Z2998⟩,⟨⟨Z581,Z4097,Z581,Z581⟩,Z1254,Z2117,Z3434⟩,⟨Z720,(R u95 Z1485 95),Z2374,Z3697⟩⟩,⟨⟨⟨Z275,Z3935,Z275,Z275⟩,(R Z941 u51 51),(R u34 Z1802 34),Z2789⟩,⟨⟨(R u1 Z408 1),Z4020,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,(R (R Z2009 u111 111) u119 119),(R u59 Z3075 59)⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,Z1311,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3493⟩,⟨Z779,Z1528,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,Z784,Z1534,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z287,Z3940,Z287,Z287⟩,Z970,(R u34 Z1815 34),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4029,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1157 95),Z2016,Z3091⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,(R u82 Z1328 82),Z2240,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3831,(R u1 Z102 1),(R u1 Z102 1)⟩,Z807,(R u127 (R u95 Z1594 95) 127),(R (R (R u115 Z2646 115) u119 119) u123 123)⟩,⟨⟨Z328,Z3961,Z328,Z328⟩,(R u82 Z1010 82),Z1881,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z462,(R Z4049 u91 91),Z462,Z462⟩,Z1198,Z2051,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z657,Z4166,Z657,Z657⟩,Z1401,(R (R Z2326 u111 111) u125 125),Z3596⟩⟩,⟨⟨⟨Z172,Z3895,Z172,Z172⟩,Z824,(R u95 Z1638 95),Z2710⟩,⟨⟨Z350,Z3981,Z350,Z350⟩,Z1059,(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z536 u43 43),Z4071,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1226,(R Z2088 u43 43),Z3339⟩,⟨Z703,(R Z1445 u91 91),Z2359,Z3642⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3917,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R Z900 u2 2) 18),(R u107 Z1777 107),Z2761⟩,⟨⟨Z392,Z4009,Z392,Z392⟩,(R u18 Z1095 18),Z1958,Z3010⟩,⟨⟨Z594,Z4106,Z594,Z594⟩,(R Z1282 u91 91),(R u34 Z2132 34),Z3456⟩,⟨(R (R Z747 u31 31) u47 47),Z1502,Z2379,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3803,(R u65 Z24 65),(R u65 Z24 65)⟩,Z788,Z1539,(R (R Z2539 u97 97) u114 114)⟩,⟨⟨(R Z296 u66 66),Z3945,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z981 18),(R u98 Z1837 98),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z434 65),Z4033,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u95 Z1172 95),Z2025,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z633,Z4145,Z633,Z633⟩,(R u82 Z1334 82),Z2276,Z3536⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3852,(R u65 Z115 65),(R u65 Z115 65)⟩,Z812,Z1606,(R Z2671 u51 51)⟩,⟨⟨Z332,Z3965,Z332,Z332⟩,Z1023,Z1888,Z2912⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,Z1210,Z2055,(R Z3229 u128 128)⟩,⟨Z664,Z1413,Z2331,Z3615⟩⟩,⟨⟨⟨Z185,Z3900,Z185,Z185⟩,(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z361,Z3985,Z361,Z361⟩,Z1070,(R u34 Z1922 34),Z2966⟩,⟨⟨(R u107 Z545 107),Z4077,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1230,Z2096,Z3359⟩,⟨Z713,(R (R Z1470 u31 31) u61 61),Z2364,Z3665⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3922,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z906 82),(R u107 Z1781 107),Z2776⟩,⟨⟨Z400,Z4013,Z400,Z400⟩,(R u82 Z1113 82),(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,(R u18 Z1296 18),(R u98 Z2152 98),Z3463⟩,⟨(R u95 Z756 95),Z1507,Z2453,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,Z792,Z1545,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z305,Z3951,Z305,Z305⟩,(R u18 Z986 18),Z1852,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4038 u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1186,Z2040,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z646,Z4158,Z646,Z646⟩,(R u59 Z1351 59),(R (R Z2299 u47 47) u61 61),Z3543⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,Z816,(R (R Z1628 u31 31) u64 64),(R u115 Z2681 115)⟩,⟨⟨Z340,Z3971,Z340,Z340⟩,Z1038,Z1898,(R u59 Z2927 59)⟩,⟨⟨(R Z509 u66 66),Z4061,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1214,Z2059,Z3320⟩,⟨Z669,Z1436,Z2341,Z3619⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3904,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1720 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z382,Z3993,Z382,Z382⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z2994⟩,⟨⟨(R Z559 u91 91),Z4085,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1242,(R u107 Z2106 107),Z3405⟩,⟨Z717,(R u95 Z1476 95),Z2369,Z3684⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3928,(R u65 Z239 65),(R u65 Z239 65)⟩,Z917,(R u115 (R u107 Z1792 107) 115),Z2783⟩,⟨⟨Z404,(R Z4017 u91 91),Z404,Z404⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),Z3071⟩,⟨⟨(R Z614 u108 108),Z4128,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u18 Z1303 18),(R Z2166 u108 108),Z3488⟩,⟨(R Z772 u111 111),Z1515,(R (R Z2460 u47 47) u64 64),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3827,(R u1 Z90 1),(R u1 Z90 1)⟩,Z796,Z1551,(R (R (R u115 Z2641 115) u119 119) u123 123)⟩,⟨⟨Z310,Z3957,Z310,Z310⟩,(R u82 Z1000 82),Z1867,Z2898⟩,⟨⟨(R u65 Z450 65),(R Z4045 u91 91),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1191,Z2044,Z3220⟩,⟨⟨Z652,Z4162,Z652,Z652⟩,Z1394,Z2309,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,Z820,(R u95 Z1633 95),Z2691⟩,⟨⟨Z345,Z3977,Z345,Z345⟩,Z1046,(R Z1903 u97 97),Z2948⟩,⟨⟨Z517,Z4065,Z517,Z517⟩,Z1222,Z2063,Z3327⟩,⟨Z694,Z1440,Z2345,Z3635⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3913,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z886 18),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z386,Z3999,Z386,Z386⟩,(R u18 Z1087 18),(R u98 Z1948 98),Z3001⟩,⟨⟨Z586,Z4099,Z586,Z586⟩,Z1259,(R u34 Z2119 34),Z3439⟩,⟨Z721,Z1490,Z2375,Z3703⟩⟩,⟨⟨⟨Z276,Z3936,Z276,Z276⟩,(R u115 Z950 115),(R u34 Z1810 34),Z2793⟩,⟨⟨(R u1 Z411 1),Z4022,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),(R u59 Z3079 59)⟩,⟨⟨Z619,Z4132,Z619,Z619⟩,(R u82 Z1316 82),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3495⟩,⟨Z780,Z1529,(R (R Z2483 u108 108) u111 111),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R u1 Z10 1),(R u1 Z10 1)⟩,Z785,Z1535,Z2488⟩,⟨⟨Z288,Z3942,Z288,Z288⟩,(R u18 Z971 18),(R u98 Z1826 98),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z424 1),Z4030,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u95 Z1160 95),Z2019,Z3112⟩,⟨⟨Z630,Z4139,Z630,Z630⟩,(R u82 Z1329 82),Z2241,Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3832,(R u1 Z103 1),(R u1 Z103 1)⟩,Z808,(R u127 (R u95 Z1595 95) 127),Z2647⟩,⟨⟨Z329,Z3962,Z329,Z329⟩,(R u82 Z1011 82),Z1882,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4050,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1199,Z2052,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z658,Z4167,Z658,Z658⟩,Z1404,(R (R Z2328 u111 111) u125 125),Z3604⟩⟩,⟨⟨⟨Z175,Z3896,Z175,Z175⟩,Z826,(R u95 Z1640 95),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z351,Z3982,Z351,Z351⟩,Z1063,(R u34 Z1911 34),(R Z2962 u123 123)⟩,⟨⟨Z539,Z4074,Z539,Z539⟩,Z1227,(R u107 Z2091 107),Z3341⟩,⟨Z704,Z1447,Z2361,Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3918,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z901 82),(R u115 Z1778 115),Z2762⟩,⟨⟨Z395,Z4010,Z395,Z395⟩,(R u82 Z1103 82),Z1962,(R Z3015 u114 114)⟩,⟨⟨Z597,Z4109,Z597,Z597⟩,Z1288,(R u34 Z2137 34),Z3458⟩,⟨(R (R Z748 u31 31) u47 47),Z1503,Z2380,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,Z789,Z1540,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨(R Z298 u66 66),Z3946,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z983 18),(R u98 Z1838 98),Z2859⟩,⟨⟨(R u65 Z437 65),(R Z4034 u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1178 u119 119),Z2028,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z634,Z4147,Z634,Z634⟩,Z1337,Z2283,Z3538⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,Z813,Z1617,(R u115 Z2678 115)⟩,⟨⟨Z333,Z3966,Z333,Z333⟩,Z1025,Z1892,(R u59 Z2915 59)⟩,⟨⟨Z497,Z4056,Z497,Z497⟩,Z1211,Z2056,Z3317⟩,⟨Z665,Z1418,Z2332,Z3616⟩⟩,⟨⟨⟨Z187,(R Z3901 u91 91),Z187,Z187⟩,(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),Z2732⟩,⟨⟨Z377,Z3986,Z377,Z377⟩,Z1071,(R u98 Z1932 98),Z2978⟩,⟨⟨(R u107 Z547 107),Z4078,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1231,Z2100,Z3395⟩,⟨Z714,(R (R Z1471 u31 31) u61 61),Z2365,Z3670⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3923 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z907 82),(R u115 (R u107 Z1789 107) 115),Z2778⟩,⟨⟨Z401,Z4014,Z401,Z401⟩,(R u82 Z1114 82),(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z608,Z4113,Z608,Z608⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3464⟩,⟨(R u95 Z762 95),Z1509,(R (R Z2456 u47 47) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,Z793,Z1546,(R u115 Z2623 115)⟩,⟨⟨Z307,Z3952,Z307,Z307⟩,(R u82 Z997 82),Z1854,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4040 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,Z2041,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z648,Z4159,Z648,Z648⟩,(R u59 Z1356 59),(R (R Z2300 u47 47) u61 61),Z3553⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,Z817,(R (R Z1629 u31 31) u64 64),(R u115 Z2682 115)⟩,⟨⟨Z341,Z3972,Z341,Z341⟩,Z1039,(R Z1899 u97 97),(R u59 Z2928 59)⟩,⟨⟨(R Z510 u66 66),Z4062,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1215,Z2060,Z3321⟩,⟨Z670,Z1437,Z2342,Z3620⟩⟩,⟨⟨⟨Z194,Z3906,Z194,Z194⟩,(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z383,Z3994,Z383,Z383⟩,(R u18 Z1081 18),(R u98 Z1942 98),Z2995⟩,⟨⟨Z565,Z4093,Z565,Z565⟩,Z1247,Z2109,Z3417⟩,⟨Z718,Z1478,Z2370,Z3686⟩⟩,⟨⟨⟨Z244,Z3930,Z244,Z244⟩,Z922,(R u34 Z1800 34),Z2787⟩,⟨⟨Z405,Z4018,Z405,Z405⟩,(R u82 Z1121 82),(R Z2006 u111 111),(R u59 Z3073 59)⟩,⟨⟨(R Z616 u108 108),Z4129,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u18 Z1305 18),(R u107 Z2211 107),Z3489⟩,⟨Z777,Z1516,(R Z2461 u64 64),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,Z797,(R u127 (R u95 Z1583 95) 127),(R (R (R u115 Z2642 115) u119 119) u123 123)⟩,⟨⟨Z315,Z3958,Z315,Z315⟩,(R u82 Z1007 82),Z1874,Z2901⟩,⟨⟨(R u65 Z452 65),(R Z4046 u91 91),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1192,Z2045,Z3221⟩,⟨⟨Z653,Z4163,Z653,Z653⟩,Z1395,(R (R Z2323 u111 111) u125 125),Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,Z821,(R u95 Z1634 95),Z2693⟩,⟨⟨Z346,Z3978,Z346,Z346⟩,Z1052,(R Z1904 u97 97),Z2958⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,Z1223,Z2064,Z3328⟩,⟨Z695,(R Z1441 u91 91),Z2356,Z3637⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3914,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z887 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2753⟩,⟨⟨Z388,Z4000,Z388,Z388⟩,(R u18 Z1088 18),(R u98 Z1949 98),Z3003⟩,⟨⟨Z588,Z4101,Z588,Z588⟩,Z1268,(R u34 Z2125 34),Z3445⟩,⟨Z722,(R Z1498 u125 125),Z2376,Z3704⟩⟩,⟨⟨⟨Z277,Z3937,Z277,Z277⟩,(R u115 Z953 115),(R u34 Z1811 34),Z2794⟩,⟨⟨(R u1 Z415 1),Z4024,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1153 u31 31) u55 55),Z2011,(R u59 Z3080 59)⟩,⟨⟨Z620,Z4133,Z620,Z620⟩,(R u82 Z1319 82),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3496⟩,⟨Z781,Z1530,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R u1 Z11 1),(R u1 Z11 1)⟩,Z786,Z1536,(R Z2512 u51 51)⟩,⟨⟨Z289,Z3943,Z289,Z289⟩,(R u18 Z972 18),(R u98 Z1828 98),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z426 1),Z4031,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1161,Z2020,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z631,Z4140,Z631,Z631⟩,(R u82 Z1331 82),Z2242,Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,Z810,(R u127 (R u95 Z1599 95) 127),Z2664⟩,⟨⟨Z330,Z3963,Z330,Z330⟩,(R u82 Z1012 82),Z1886,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,Z1200,Z2053,(R (R Z3226 u125 125) u128 128)⟩,⟨Z659,Z1406,Z2329,Z3613⟩⟩,⟨⟨⟨Z176,Z3897,Z176,Z176⟩,Z827,Z1644,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z352,(R Z3983 u91 91),Z352,Z352⟩,Z1065,(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u107 Z542 107),Z4075,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1228,(R u107 Z2093 107),Z3343⟩,⟨Z707,Z1455,Z2362,Z3651⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3919,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z902 82),Z1779,Z2767⟩,⟨⟨Z398,Z4011,Z398,Z398⟩,(R u82 Z1107 82),(R (R Z1979 u47 47) u55 55),(R Z3016 u114 114)⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,(R u18 Z1290 18),(R u98 Z2148 98),Z3460⟩,⟨(R (R Z749 u31 31) u47 47),Z1504,Z2381,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,Z790,Z1541,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R Z299 u66 66),Z3947,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z984 18),(R u98 Z1841 98),Z2875⟩,⟨⟨(R u65 Z440 65),(R Z4035 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,Z2031,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z639,Z4149,Z639,Z639⟩,(R u59 Z1345 59),Z2285,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z814,Z1620,(R u115 Z2679 115)⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,Z1027,Z1893,(R u59 Z2916 59)⟩,⟨⟨Z498,Z4057,Z498,Z498⟩,Z1212,Z2057,Z3318⟩,⟨Z667,Z1432,Z2333,Z3617⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3902,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),Z2733⟩,⟨⟨Z378,Z3987,Z378,Z378⟩,Z1072,(R u98 Z1936 98),Z2989⟩,⟨⟨(R u107 Z551 107),Z4079,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1235,(R u107 Z2102 107),Z3397⟩,⟨Z715,(R (R Z1473 u31 31) u61 61),Z2367,Z3680⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3924,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z910 82),(R u107 Z1790 107),Z2781⟩,⟨⟨Z402,Z4015,Z402,Z402⟩,(R u82 Z1115 82),Z1985,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z612,Z4124,Z612,Z612⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3465⟩,⟨(R u95 Z764 95),Z1510,(R (R Z2458 u47 47) u64 64),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3823,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z794,Z1547,(R u115 Z2624 115)⟩,⟨⟨Z308,Z3953,Z308,Z308⟩,(R u82 Z998 82),Z1855,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4041 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1189,Z2042,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z650,Z4160,Z650,Z650⟩,(R u59 Z1357 59),(R (R Z2302 u47 47) u61 61),Z3568⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,Z818,(R (R Z1630 u31 31) u64 64),(R u115 Z2683 115)⟩,⟨⟨Z342,Z3973,Z342,Z342⟩,Z1043,(R Z1900 u97 97),Z2946⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1217,Z2061,Z3323⟩,⟨Z671,Z1438,Z2343,Z3632⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3908,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),(R Z2749 u119 119)⟩,⟨⟨Z384,Z3997,Z384,Z384⟩,(R u18 Z1082 18),(R u98 Z1943 98),Z2997⟩,⟨⟨Z575,Z4095,Z575,Z575⟩,Z1248,(R Z2115 u97 97),Z3424⟩,⟨Z719,(R u95 Z1484 95),Z2371,Z3688⟩⟩,⟨⟨⟨Z247,Z3931,Z247,Z247⟩,Z934,(R u34 Z1801 34),Z2788⟩,⟨⟨Z406,Z4019,Z406,Z406⟩,Z1126,(R (R Z2008 u111 111) u119 119),(R u59 Z3074 59)⟩,⟨⟨(R Z617 u108 108),Z4130,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u18 Z1306 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3491⟩,⟨Z778,Z1525,Z2476,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,Z804,(R u127 (R u95 Z1588 95) 127),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z318,Z3959,Z318,Z318⟩,(R u82 Z1008 82),Z1877,Z2904⟩,⟨⟨Z455,(R Z4047 u91 91),Z455,Z455⟩,Z1196,Z2046,Z3222⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,Z1399,(R Z2324 u111 111),Z3594⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3879,(R Z164 u2 2),(R Z164 u2 2)⟩,Z822,(R u95 Z1635 95),(R Z2699 u114 114)⟩,⟨⟨Z347,Z3979,Z347,Z347⟩,Z1057,Z1905,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z524,Z4069,Z524,Z524⟩,Z1224,Z2070,Z3335⟩,⟨Z701,(R Z1442 u91 91),Z2357,Z3639⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3915,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z890 18),Z1746,Z2755⟩,⟨⟨Z389,Z4007,Z389,Z389⟩,(R u18 Z1089 18),(R u98 Z1950 98),Z3004⟩,⟨⟨Z592,Z4104,Z592,Z592⟩,Z1271,(R u34 Z2128 34),Z3451⟩,⟨Z723,Z1500,Z2377,Z3706⟩⟩,⟨⟨⟨Z281,Z3938,Z281,Z281⟩,(R u115 Z962 115),(R u34 Z1813 34),Z2795⟩,⟨⟨(R u1 Z417 1),Z4025,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1154 u31 31) u55 55),Z2013,(R u59 Z3081 59)⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,(R u82 Z1323 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3498⟩,⟨Z782,Z1532,(R (R Z2485 u111 111) u128 128),Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
