import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2576518 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133053390143546) (lf 90119) (lf 90119)) (lf 12684992683) (lf 7852433491) (lf 1711436585663037500)) (node (node (lf 14161191059) (lf 133055940280416) (lf 14161191059) (lf 14161191059)) (lf 16443154581) (lf 53332555817037) (lf 3522881)) (node (lf 120407194837147) (lf 139100906021037) (lf 16040927459) (lf 3375485)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 16175194287) (lf 12483584058))) (node (node (node (lf 10134610055) (lf 13826023502) (lf 10134610055) (lf 10134610055)) (lf 97318524477583) (lf 5973401623) (lf 3195139)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558581) (lf 123709890977949) (lf 3277139)) (node (lf 8043618172539877081226) (lf 175926223011896) (lf 16712016073) (lf 10201251864)) (node (lf 1368103) (lf 8634058123378647646346) (lf 7852679267) (lf 16241279011))) (node (node (node (lf 13624254603) (lf 16913031292) (lf 13624254603) (lf 13624254603)) (lf 1080969475564880040) (lf 136904298930389) (lf 3440927)) (node (lf 100615985488007) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3514795)) (node (lf 157232243359766) (lf 1728707) (lf 130307900334251) (lf 13087506460)) (node (lf 7046766631) (lf 183623744045126) (lf 136905641320629) (lf 15369355310))) (node (node (node (lf 96217938911367) (lf 16107044950) (lf 96217938911367) (lf 96217938911367)) (lf 133603213598867) (lf 122610379350219) (lf 3506479)) (node (lf 118757994471572) (lf 68723570860077) (lf 123709958095064) (lf 3309933)) (node (lf 106113677910169) (lf 47834057990151) (lf 132507057873069) (lf 10603749406)) (node (lf 129204361732267) (lf 925773) (lf 1684412238985347126) (lf 128655075131446)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 11879686285) (lf 14564368595) (lf 139104664527037)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 31339772698647) (lf 51133398294557) (lf 3227973)) (node (lf 120407060603019) (lf 106115557073053) (lf 15637995687) (lf 3539325)) (node (lf 434221) (lf 129206509478091) (lf 1958095) (lf 13825064995))) (node (node (node (lf 13355901063) (lf 14631329882) (lf 13355901063) (lf 13355901063)) (lf 1071953480082833550) (lf 5839052823) (lf 3416479)) (node (node (lf 30238650343447) (lf 138554706460786) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 121510733389981) (lf 3293529)) (node (lf 88521223397525) (lf 106115557105825) (lf 132506789159081) (lf 128653061865496)) (node (lf 100617059377319) (lf 6241755211) (lf 134706483585203) (lf 16912449571))) (node (node (node (lf 11476885643) (lf 13825253454) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 123709622395033) (lf 3178789)) (node (lf 1253401) (lf 846779546229620890) (lf 15101321375) (lf 3309923)) (node (lf 88521357582479) (lf 1459221260487196738) (lf 1071986469458690250) (lf 123155772080156)) (node (lf 15637749927) (lf 1071978770998051014) (lf 139104933028053) (lf 136351119769646))) (node (node (node (lf 783713206178758790) (lf 123159932829786) (lf 783713206178758790) (lf 783713206178758790)) (lf 8929061900174174208146) (lf 122610245066955) (lf 3211577)) (node (lf 32437673631771) (lf 35738221912093) (lf 1859683) (lf 3408241)) (node (lf 123705863938201) (lf 13893165191) (lf 139104396091597) (lf 119857371365406)) (node (lf 102816082649227) (lf 63228026200147) (lf 8121032761) (lf 138550679928886)))) (node (node (node (node (lf 1335435) (lf 123158187999296) (lf 1335435) (lf 1335435)) (lf 8707709976289488486540) (lf 14832836821) (lf 139104597409980)) (node (node (lf 29139004497941) (lf 16643981413) (lf 29139004497941) (lf 29139004497941)) (lf 3691405335) (lf 53332555767837) (lf 3162443)) (node (lf 120407194820747) (lf 139100905906333) (lf 127558517047462) (lf 10939990040)) (node (lf 1482915) (lf 129206375243915) (lf 202317723697256) (lf 14630469667))) (node (node (node (lf 145138219417606) (lf 15704342595) (lf 145138219417606) (lf 145138219417606)) (lf 106114751783081) (lf 48934106603545) (lf 3383707)) (node (lf 47830836371475) (lf 66524816023593) (lf 139103322218701) (lf 3490139)) (node (lf 8117288054694580748428) (lf 12953452704) (lf 59930564976683) (lf 138548666662936)) (node (lf 11342766215) (lf 14832738507) (lf 134156727763122) (lf 105564793733166))) (node (node (node (lf 95118293049483) (lf 133054732320846) (lf 95118293049483) (lf 95118293049483)) (lf 100617462112403) (lf 1794139) (lf 3309861)) (node (lf 88520954929301) (lf 102816283967642) (lf 1008928926708908190) (lf 3342697)) (node (lf 720663361889681550) (lf 1679561) (lf 1071985919098699946) (lf 133051376877596)) (node (lf 32438747504683) (lf 1071978770998018190) (lf 9298262528114529304756) (lf 12214362166))) (node (node (node (lf 927837191354310790) (lf 131956025983066) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094107701) (lf 999920078253867210) (lf 3506491)) (node (lf 50031738724379) (lf 95509714830349899516968988) (lf 827491) (lf 3277173)) (node (lf 1008894837821505688) (lf 15638143177) (lf 9298240007368016167116) (lf 131951999451166)) (node (lf 6862972516324592599178) (lf 133605361361107) (lf 16712106216) (lf 113262180548666)))) (node (node (node (node (lf 873787397950750854) (lf 133053792796736) (lf 873787397950750854) (lf 873787397950750854)) (lf 20267261990) (lf 14832803989) (lf 1958111)) (node (node (lf 99516339626131) (lf 131957099724906) (lf 99516339626131) (lf 99516339626131)) (lf 12282380438) (lf 105181121531399715324264476) (lf 3457359)) (node (lf 8043492070650799079562) (lf 9298023808193998979228) (lf 1621361843598295080) (lf 105563317338136)) (node (lf 1482925) (lf 129207314768011) (lf 132507124990128) (lf 1876131))) (node (node (node (lf 5033517067) (lf 16241942642) (lf 5033517067) (lf 5033517067)) (lf 132504104607913) (lf 66526963769429) (lf 3391773)) (node (lf 100615582834835) (lf 33539064487979) (lf 139103053652125) (lf 3375457)) (node (lf 8117414157133615890572) (lf 680003) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 12282290311) (lf 14832738445) (lf 68727597867123) (lf 11677646894))) (node (node (node (lf 112161729912970) (lf 15033172054) (lf 112161729912970) (lf 112161729912970)) (lf 133602810945683) (lf 1558296054712647706) (lf 3244331)) (node (lf 87971199107220) (lf 35738222026781) (lf 123710025212121) (lf 3457387)) (node (lf 999886538786652302) (lf 1876173) (lf 110016382146554406048989228) (lf 95668115193886)) (node (lf 58827026554891) (lf 794703) (lf 991287) (lf 119858981978166))) (node (node (node (lf 5570453523) (lf 15033213024) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 990912328639266970) (lf 3375425)) (node (lf 50029859659787) (lf 139101174472891) (lf 1876195) (lf 3277175)) (node (lf 319523) (lf 58829174317131) (lf 9298240007367613317292) (lf 11678277678)) (node (lf 1417261) (lf 1089987672217763986) (lf 136905574121688) (lf 12483076154))))) (node (node (node (node (node (lf 548871) (lf 136351925076026) (lf 548871) (lf 548871)) (lf 11611234445) (lf 7852466261) (lf 1711436585662906428)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 1098981675319574676) (lf 68725987057755) (lf 3547567)) (node (lf 102814874558611) (lf 139100906021021) (lf 15638225095) (lf 3391869)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 1958123) (lf 12886237248))) (node (node (node (lf 11208351879) (lf 704579) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 5839151175) (lf 3293443)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 35737953558569) (lf 139103053766869) (lf 3342675)) (node (lf 1286173) (lf 21475369020) (lf 16712016041) (lf 119856968712216)) (node (lf 30239724216359) (lf 8634058124478159274122) (lf 64329148424243) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 13825130574) (lf 10403045515) (lf 10403045515)) (lf 1080969475564863656) (lf 123709622493337) (lf 3473695)) (node (lf 711652314142883974) (lf 103916399648939) (lf 9298154428528259072156) (lf 3539297)) (node (lf 19193389082) (lf 1859779) (lf 130307900137643) (lf 113260167282716)) (node (lf 466985) (lf 122609439695047) (lf 139104664576213) (lf 128654538260526))) (node (node (node (lf 113810124955783) (lf 16241279062) (lf 113810124955783) (lf 113810124955783)) (lf 6863008549520194945170) (lf 122610379350171) (lf 3522863)) (node (lf 1269787) (lf 68723570860061) (lf 123709958095008) (lf 3342701)) (node (lf 123705863954585) (lf 13893181639) (lf 139104127639757) (lf 13087522846)) (node (lf 102815948431499) (lf 925793) (lf 2039929) (lf 131953610063926)))) (node (node (node (node (lf 1335431) (lf 113262583201856) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 14832804051) (lf 139104664395965)) (node (node (lf 14161240211) (lf 16108003440) (lf 14161240211) (lf 14161240211)) (lf 3825655847) (lf 51133398229021) (lf 3260741)) (node (lf 120409073885339) (lf 139101174472877) (lf 16040878247) (lf 3383707)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 1958063) (lf 13825761358))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 1071952929991475342) (lf 12617969311018801217558) (lf 3482023)) (node (node (lf 47830836387863) (lf 138555109113976) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542169) (lf 139103053766813) (lf 3359067)) (node (lf 121506840682651) (lf 12953551024) (lf 136904835670185) (lf 131951596797976)) (node (lf 11745435815) (lf 7315497035) (lf 133605898215603) (lf 16912769148))) (node (node (node (lf 13624369291) (lf 15369617486) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 136904298930329) (lf 3195173)) (node (lf 48929945346069) (lf 103366643826858) (lf 14967070927) (lf 3342691)) (node (lf 122606352326807) (lf 1646787) (lf 1071986469458690218) (lf 15369207836)) (node (lf 15637815465) (lf 999912930287337614) (lf 139104933028021) (lf 138550143057966))) (node (node (node (lf 927828394254614662) (lf 14630559834) (lf 927828394254614662) (lf 927828394254614662)) (lf 8929061901273685835922) (lf 122610245066907) (lf 3359035)) (node (lf 50029859676187) (lf 68723839311917) (lf 13060808269526108487714) (lf 3457393)) (node (lf 123708011454621) (lf 927851487757353094) (lf 139104396091565) (lf 123155906297886)) (node (lf 129205167055019) (lf 63228026216531) (lf 8120901689) (lf 105565599039546)))) (node (node (node (node (lf 1597579) (lf 15369502784) (lf 1597579) (lf 1597579)) (lf 1433647) (lf 16443449557) (lf 139104597278908)) (node (node (lf 46731190542357) (lf 16644874360) (lf 46731190542357) (lf 46731190542357)) (lf 3691307031) (lf 68725987057741) (lf 3244363)) (node (lf 120409073901723) (lf 7084401006900703232156) (lf 130857454583974) (lf 95667712540696)) (node (lf 1417385) (lf 129207314800843) (lf 132507057856689) (lf 14631067738))) (node (node (node (lf 1138699) (lf 15705071722) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 66526963769431) (lf 3211529)) (node (lf 30238650327047) (lf 66524816023577) (lf 123709890863261) (lf 3539291)) (node (lf 8117414157133615939732) (lf 1597507) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 100617059360903) (lf 15906480331) (lf 1099011914909499570) (lf 11677491246))) (node (node (node (lf 112710479093899) (lf 136353267253326) (lf 112710479093899) (lf 112710479093899)) (lf 133602945179827) (lf 51133398278219) (lf 3326245)) (node (lf 119307280507029) (lf 1548349) (lf 1843297) (lf 3359083)) (node (lf 999887088878043286) (lf 1745097) (lf 1941613) (lf 136349911810076)) (node (lf 58827026571307) (lf 8781650092016033906830) (lf 9298276040562678857908) (lf 13087719478))) (node (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 8191345281055680184474) (lf 3522875)) (node (lf 32437673615379) (lf 106115557187765) (lf 860261) (lf 3309941)) (node (lf 1008911880453079196) (lf 127557845983430) (lf 9298240007368016167084) (lf 133051511095326)) (node (lf 8633859947400709554314) (lf 133604958691475) (lf 16712106200) (lf 12482953274)))) (node (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (lf 166029410254886) (lf 16443416725) (lf 1949918)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 123709890978005) (lf 3490127)) (node (lf 8043618172539944263826) (lf 1581121) (lf 16712081641) (lf 10201096216)) (node (lf 1876141) (lf 8634058124478226456770) (lf 132507124957360) (lf 15704809578))) (node (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (lf 864788446912544936) (lf 53332287332377) (lf 3490077)) (node (lf 100615985504407) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3408225)) (node (lf 1302559) (lf 811075) (lf 131407546245323) (lf 102265050841116)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 112434528969722038816768052) (lf 119858445107246))) (node (node (node (lf 96217938911371) (lf 827478) (lf 96217938911371) (lf 96217938911371)) (lf 102816619585683) (lf 1558296054712582170) (lf 3359023)) (node (lf 972865490711134356) (lf 68723839311931) (lf 123710025212065) (lf 3506539)) (node (lf 88521357631641) (lf 1876181) (lf 110016824881924623227781164) (lf 100066161770526)) (node (lf 90068884532266470469812234) (lf 925775) (lf 942167) (lf 123157516910646))) (node (node (node (lf 10134659219) (lf 15369764960) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 999919527894007962) (lf 3408193)) (node (lf 50031738740763) (lf 103916399665309) (lf 1908965) (lf 3449251)) (node (lf 352291) (lf 58829979639883) (lf 16175194347) (lf 12214255651)) (node (lf 4094009387) (lf 1089990970752647314) (lf 2072701) (lf 15369453626))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550948364346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218155) (lf 7852499029) (lf 1711436585126035516)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 53332555816989) (lf 3178821)) (node (lf 120407060603027) (lf 106115557138589) (lf 15638225063) (lf 3416479)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 16040943823) (lf 1335363))) (node (node (node (lf 13355835527) (lf 1597526) (lf 13355835527) (lf 13355835527)) (lf 1071953480082866342) (lf 47834326425623) (lf 3326211)) (node (node (lf 17044108140563) (lf 138554572243056) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558553) (lf 121510733455517) (lf 3424599)) (node (lf 10478164998020038606868) (lf 21475369016) (lf 136905372803273) (lf 123155503644696)) (node (lf 30239724199943) (lf 1679437) (lf 134706483716307) (lf 16643981347))) (node (node (node (lf 11476787339) (lf 119860592590926) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 136903762026649) (lf 3490079)) (node (lf 819738705199775878) (lf 103916399648923) (lf 15101321435) (lf 3162467)) (node (lf 19193389078) (lf 630851) (lf 131407411962027) (lf 10469687324)) (node (lf 7046897705) (lf 113813078204559) (lf 139104664576181) (lf 131953073193006))) (node (node (node (lf 113811198697607) (lf 16643981398) (lf 113811198697607) (lf 113811198697607)) (lf 8929061901273753084066) (lf 121510733439179) (lf 3162419)) (node (lf 17044376608787) (lf 35738221977629) (lf 123709958062240) (lf 3285391)) (node (lf 123708011454623) (lf 113812943986823) (lf 139104127639725) (lf 113260301500446)) (node (lf 129205167038635) (lf 1728595) (lf 8121131097) (lf 133053121708086)))) (node (node (node (node (lf 1597575) (lf 12885606464) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 16443416787) (lf 139104127525053)) (node (node (lf 14161436819) (lf 16241279077) (lf 14161436819) (lf 14161436819)) (lf 3825655831) (lf 68725718605853) (lf 3293509)) (node (lf 102815008776339) (lf 139101174472861) (lf 130857454813382) (lf 85772107743256)) (node (lf 1384611) (lf 129207314784459) (lf 16040714415) (lf 704547))) (node (node (node (lf 891803995751956615) (lf 15033983072) (lf 891803995751956615) (lf 891803995751956615)) (lf 106114751783085) (lf 1777753) (lf 3514795)) (node (lf 47832447000599) (lf 66524816023605) (lf 139103322218709) (lf 3391835)) (node (lf 121508719763613) (lf 12953551008) (lf 9150666052578913616040) (lf 133051108442136)) (node (lf 100616656707719) (lf 761933) (lf 134156727894226) (lf 100067235512366))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3227941)) (node (lf 48932092846103) (lf 103366643826842) (lf 14967070879) (lf 3178857)) (node (lf 122606218076311) (lf 1679555) (lf 1071986469458493610) (lf 128653330300956)) (node (lf 127555161366694) (lf 1071970524325265550) (lf 9298276040563618513076) (lf 102266795671606))) (node (node (node (lf 927837190347636870) (lf 15369715802) (lf 927837190347636870) (lf 927837190347636870)) (lf 3825639475) (lf 122610245001371) (lf 3391803)) (node (lf 32437539397651) (lf 68723839311901) (lf 16309379299) (lf 3482023)) (node (lf 123708011454617) (lf 14564270279) (lf 132507057627309) (lf 15369224222)) (node (lf 129204361715851) (lf 63228026183699) (lf 136905641238745) (lf 12482797626)))) (node (node (node (node (lf 1335443) (lf 128655746220096) (lf 1335443) (lf 1335443)) (lf 166029410254886) (lf 14564368533) (lf 139104060407996)) (node (node (lf 86321931657363) (lf 16912449637) (lf 86321931657363) (lf 86321931657363)) (lf 100617327796375) (lf 53332555702301) (lf 3342667)) (node (lf 120409073868947) (lf 9298023808194401697964) (lf 130857051930790) (lf 100065759117336)) (node (lf 1482921) (lf 120410416439435) (lf 132507124990184) (lf 15033172003))) (node (node (node (lf 2885902347) (lf 16107044931) (lf 2885902347) (lf 2885902347)) (lf 132504104607919) (lf 53332287348761) (lf 3424537)) (node (lf 47830836371463) (lf 94300641405253634983526424) (lf 139103322218653) (lf 3244381)) (node (lf 8117414157133615939724) (lf 581699) (lf 1630362445917470762) (lf 10940022812)) (node (lf 12282355879) (lf 13758980237) (lf 133605831098546) (lf 13087653934))) (node (node (node (lf 112711552966797) (lf 138552290541646) (lf 112711552966797) (lf 112711552966797)) (lf 102816485367955) (lf 50033349713947) (lf 3162407)) (node (lf 119307817394327) (lf 35738222026805) (lf 6510321753) (lf 3391851)) (node (lf 999887088878043278) (lf 1876169) (lf 68727060930667) (lf 138548935098396)) (node (lf 58827831877675) (lf 7583948877) (lf 991347) (lf 113261912113206))) (node (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 999920078253867162) (lf 3277117)) (node (lf 50029859659795) (lf 106115557187757) (lf 893029) (lf 3342709)) (node (lf 1008911880453079192) (lf 1663051) (lf 8855504637150434525356) (lf 136350046027806)) (node (lf 8633913990596238000266) (lf 133605361344659) (lf 136905574121688) (lf 119859250413626)))) (node (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 5973401683) (lf 3162371)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 12282282134) (lf 123709890977997) (lf 3539279)) (node (lf 8043618172539944263818) (lf 175926223011896) (lf 16175145161) (lf 13087473688)) (node (lf 1876149) (lf 8043708269824413548682) (lf 132506990739632) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 16644595832) (lf 10403029131) (lf 10403029131)) (lf 1080961229026328744) (lf 66526963769369) (lf 3359007)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3473761)) (node (lf 157232243359766) (lf 1630403) (lf 131407546245291) (lf 105563585773596)) (node (lf 1384489) (lf 1062970472097464460) (lf 139104933028083) (lf 123156980039726))) (node (node (node (lf 113810124955787) (lf 1876054) (lf 113810124955787) (lf 113810124955787)) (lf 133603213631667) (lf 1558295504352788506) (lf 3408175)) (node (lf 118757524684948) (lf 33539064504349) (lf 123710025179297) (lf 3539307)) (node (lf 106113677910173) (lf 1026937276964864194) (lf 139104396091627) (lf 102265185058846)) (node (lf 102816082665643) (lf 7584096333) (lf 942135) (lf 12214640694))) (node (node (node (lf 10403094675) (lf 128657893703776) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 1810525) (lf 3473729)) (node (lf 87421711769739) (lf 139100906021045) (lf 1941733) (lf 3187075)) (node (lf 417827) (lf 50033081278475) (lf 1974511) (lf 12215148598)) (node (lf 7315234859) (lf 1744981) (lf 68726792364093) (lf 128655343566906))))) (node (node (node (node (node (lf 1138823) (lf 12885450816) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 7852433429) (lf 139104664527069)) (node (node (lf 14161207443) (lf 15705350250) (lf 14161207443) (lf 14161207443)) (lf 3825655859) (lf 68725718605909) (lf 3195205)) (node (lf 102814874558603) (lf 139101174472885) (lf 16040927399) (lf 3506557)) (node (lf 1859747) (lf 120410416455883) (lf 16040943791) (lf 1597603))) (node (node (node (lf 11208417415) (lf 14630469699) (lf 11208417415) (lf 11208417415)) (lf 1071953480082866318) (lf 5839151127) (lf 3350935)) (node (node (lf 17044108140551) (lf 136355683172466) (lf 17044108140551) (lf 17044108140551)) (lf 66524816023607) (lf 139103053766861) (lf 3539287)) (node (lf 1279072875734867994) (lf 175926223011896) (lf 136905372803241) (lf 15369175064)) (node (lf 10846928731713944436742) (lf 630859) (lf 134706483716275) (lf 16644333688))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 136904298930377) (lf 3522847)) (node (lf 819742003734659206) (lf 102816351084699) (lf 15101321423) (lf 3260771)) (node (lf 122606352326811) (lf 696387) (lf 129207851638955) (lf 119857237147676)) (node (lf 11879653543) (lf 122609439662223) (lf 134706483601589) (lf 133052584837166))) (node (node (node (lf 113811198828687) (lf 16912449622) (lf 113811198828687) (lf 113811198828687)) (lf 8929043885775664726162) (lf 121510733373595) (lf 3326259)) (node (lf 17044376608779) (lf 68723839311925) (lf 123709823844512) (lf 3375473)) (node (lf 106113677893785) (lf 13490512007) (lf 130307900154029) (lf 10603905054)) (node (lf 129204227498123) (lf 50033618231379) (lf 8121131065) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 119859653066816) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 14295916693) (lf 139104597410012)) (node (node (lf 15944596496403) (lf 16242221170) (lf 15944596496403) (lf 15944596496403)) (lf 3691405351) (lf 68725987057749) (lf 3342661)) (node (lf 102815008776331) (lf 139100905971869) (lf 130857454813350) (lf 86871619387416)) (node (lf 1417379) (lf 120410282221707) (lf 1974385) (lf 1335382))) (node (node (node (lf 204807) (lf 1876163) (lf 204807) (lf 204807)) (lf 132503030849709) (lf 53332287348821) (lf 3547567)) (node (lf 30238650327059) (lf 35737953443865) (lf 123709890928797) (lf 3473755)) (node (lf 6936696433977169445004) (lf 106115489988768) (lf 1925227) (lf 136349643374616)) (node (lf 12282306727) (lf 893005) (lf 134156727894194) (lf 102266258800686))) (node (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816619602099) (lf 1008925627771322520) (lf 3260709)) (node (lf 10330573028832560988180) (lf 103366643761306) (lf 14966972575) (lf 3211625)) (node (lf 122606218043535) (lf 1745091) (lf 1062978719843958954) (lf 131951865233436)) (node (lf 1400875) (lf 1071978770998050958) (lf 9150688575524852891828) (lf 105565330604086))) (node (node (node (lf 927837191354310794) (lf 128657491050586) (lf 927837191354310794) (lf 927837191354310794)) (lf 7852171315) (lf 120410684874907) (lf 3473723)) (node (lf 32437539397643) (lf 95509714816837451367415836) (lf 8929278099347788546210) (lf 3539313)) (node (lf 864779649745649816) (lf 15638012103) (lf 139104127393965) (lf 128653464518686)) (node (lf 129205167022219) (lf 102158438002440724053245970) (lf 136905574121688) (lf 13087752250)))) (node (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (lf 20267261994) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 99516071190675) (lf 16913309820) (lf 99516071190675) (lf 99516071190675)) (lf 12282380454) (lf 68725987057693) (lf 3359055)) (node (lf 120409073868939) (lf 9298010295745849426076) (lf 1908841) (lf 102264782405656)) (node (lf 1876137) (lf 129206509461643) (lf 1085498367919587504) (lf 15033720928))) (node (node (node (lf 5033385995) (lf 16107724912) (lf 5033385995) (lf 5033385995)) (lf 132504104607917) (lf 66526426882073) (lf 3375389)) (node (lf 47832447049751) (lf 1531963) (lf 139103053717661) (lf 3318163)) (node (lf 8117414155484147122316) (lf 614467) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 11745419399) (lf 15906611405) (lf 2007157) (lf 113261375242286))) (node (node (node (lf 94568470126730) (lf 14630469718) (lf 94568470126730) (lf 94568470126730)) (lf 133603213615283) (lf 1558296054712647754) (lf 3211559)) (node (lf 119307817394325) (lf 35738222026797) (lf 193520556802136) (lf 3441003)) (node (lf 999887088878010510) (lf 1745101) (lf 62129722712109) (lf 10940039198)) (node (lf 58827831894059) (lf 7584096335) (lf 991319) (lf 12214517814))) (node (node (node (lf 3422773267) (lf 138553095848026) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 999920078253801626) (lf 3350935)) (node (lf 32437673615371) (lf 106115557187741) (lf 958565) (lf 3252619)) (node (lf 1008911880453062808) (lf 50033081294923) (lf 9298226494919463764140) (lf 138549069316126)) (node (lf 8633913991695749628042) (lf 981901281160872082) (lf 16712007896) (lf 123157785346106)))) (node (node (node (node (lf 4764917767) (lf 13825065027) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 5973401671) (lf 3187075)) (node (node (lf 954862087250813074) (lf 138554169589866) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617260679318) (lf 139103322218715) (lf 3162451)) (node (lf 8043618171440365453450) (lf 175926223011896) (lf 16175145129) (lf 113259898847256)) (node (lf 1026919682631073954) (lf 8634004080183119200394) (lf 1990771) (lf 16107462768))) (node (node (node (lf 11476770955) (lf 16912449603) (lf 11476770955) (lf 11476770955)) (lf 1080969475564880044) (lf 12691900403601495457816) (lf 3408159)) (node (lf 100615985488019) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3490145)) (node (lf 157232243359766) (lf 1663171) (lf 130307900334283) (lf 10469531676)) (node (lf 3825541159) (lf 1695823) (lf 136905641320661) (lf 11677769774))) (node (node (node (lf 113811198697611) (lf 15704342614) (lf 113811198697611) (lf 113811198697611)) (lf 133602945163411) (lf 122610379350227) (lf 3457327)) (node (lf 118757994471574) (lf 68723570860085) (lf 123709890961569) (lf 3260781)) (node (lf 123705863954589) (lf 1630279) (lf 132507057873101) (lf 105563719991326)) (node (lf 96218878664843) (lf 794701) (lf 712759) (lf 15369420854))) (node (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 53332555817045) (lf 3506497)) (node (lf 102815008792731) (lf 103916399599773) (lf 2007269) (lf 3219847)) (node (lf 811043) (lf 58829174300683) (lf 16175194319) (lf 12482723875)) (node (lf 11879686315) (lf 5973385299) (lf 1711436585663037532) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19e4456c70b0c79 0xf3a458c141115f 0x1c2c33c48b3808a 0x22de4578322916b) (w 0x228c43f843d0e55 0x22ee07d81409173 0x22f643a87751006 0x1a0245fc04500d1)) (q (w 0x18b433f46818c5e 0xb32460c645064a 0x13b428648c381c6 0x231e385865a918b) (w 0x514464c8ad0d71 0x19ae385866a9197 0x196a466c3e30ee1 0xe4c23848b5916a))) (q (q (w 0xcfc1a18548919f 0x234e0e4852c91a3 0xf3a46ac70b0dcd 0xe5423b88d78086) (w 0x236e317864691b3 0xb3a46ec1eb0455 0x85c07188df839e 0x18c431e865b0286)) (q (w 0x2f40d9829c91c3 0x23961f1887091c7 0x85a473c8c70dcd 0x190a474c6310cb6) (w 0x1d3a475c65f0dda 0x28c14c48ed85b2 0x23c607d814291df 0x23ce3e485d70f71)))) (q (q (q (w 0x23d62eb85df0fcd 0x23d443285d90fad 0xec120821091ef 0x440cf804500be) (w 0x23ee0eb821691f3 0x6247ec7590eba 0x199247fc18504c2 0x62c12686490dfa)) (q (w 0x240616d831e8ccb 0xc840a182d31185 0x18c431586790c86 0x51232dc65b0cbe) (w 0x81430848c38152 0x19ac33c49038402 0xb6c19082bb120b 0x13240b28156920f))) (q (q (w 0x242e2ae85949213 0x143a486c4c509c5 0x16f42d8490f836a 0x22be45781449223) (w 0xbdc40249138646 0x11242724915903a 0xc3418187ea922f 0x1c1435d4915922a)) (q (w 0x2ec3eb49198e06 0x19c421491b82a6 0x19c0aa491d82aa 0x20943c78018923f) (w 0x248e31887009243 0x19fc35fc6c10d7d 0x1a663768698924b 0x13fc449844b0bf1))))) (q (q (q (q (w 0x8e419845f989f6 0x1a6e360869a924f 0x19ea491c9230c79 0xc8c494c7030e0a) (w 0x41408480189257 0x24be38586aa925b 0x1c1433649318d72 0x1fd249ac63f1267)) (q (w 0x24b63f78781125a 0x1e4e41487930031 0x24b40858103020e 0x24de4978700925b) (w 0x24e63d588410031 0x1e0e40487830031 0x1e5e3cb882d0031 0x1e063f787810031))) (q (q (w 0xcb41988207062d 0xd24313868e9277 0x12c4271493d8ca6 0x1394224844306ba) (w 0x12b41ae493f898e 0x6d411249418962 0x24fe49f88429287 0x86432fc62b0cbd)) (q (w 0x46a4a3c67d128b 0x6208dc11d001e 0x1e661ae811d8f32 0x252619f834108e1) (w 0x183a4a5c2450579 0x1a924a6c4fd09fe 0x175c45546a58df6 0x235431e494f90ce)))) (q (q (q (w 0x254604180c68c7b 0x20344a9c5df0f9d 0x1d6c2ef876692ab 0x1f4c3be801892af) (w 0x198e31786628efb 0x21924acc22d065d 0x256e40687d7054e 0xd724aec5df0fd1)) (q (w 0x10cc3f3495f894e 0x1c0a4b0c7db0fae 0x18b432249638e0a 0x19160e4819e8c5b) (w 0x62c33486ff0c95 0x259e2eb888292cb 0x8b40cf496990b2 0x21743c7819e92d7))) (q (q (w 0x25b634283488f1f 0x25be27e84ff0c21 0x1eae44b87ab033d 0x200a4b8c4c90c35) (w 0x1dd24b9c7f30bae 0x23da4bac7670bae 0x17643ba49778896 0x189c32949798eb6)) (q (w 0x10c11546278316 0x25ee2de85f28ca7 0x8c44b5497d8896 0xcac0ff82ca92d7) (w 0x1704322497f85ea 0x6042f985f709fe 0x260627f85ae8c8b 0x260e16680490595)))))) (q (q (q (q (q (w 0x1e5a4c2c9250645 0x15324c3c7bd03d2 0x133c0ac498983d6 0x1764441415980ce) (w 0x176c40c498b8fb6 0x8d4195498d901a 0x26462de85ae931f 0xc8a4c9c4ed0a95)) (q (w 0x131c30d4947928e 0x1a5e3858696932b 0x16d24cbc7050d59 0x2504270499989da) (w 0x22924cdc5f70a4a 0x236c09e499d8a36 0x26862de85ee933f 0x21824d1c6990c85))) (q (q (w 0x72c0cf49a58a36 0x81c2f985f704fe 0x26a611b832e934f 0x61414b49ab8616) (w 0x17e44d389ad8302 0xcb419885e30896 0x11c03445f982da 0xd724d3c3d10792)) (q (w 0x138c1e4833f0762 0x26c613b8296935f 0x25ae4d681b512d6 0x26b644985d710b9) (w 0x144a4d9c39508e1 0x8aa4dac1b50b16 0xf3c02689b7836a 0x1d524dcc05f0b1a)))) (q (q (q (w 0x20024ddc2db05b2 0x8aa4dec75105b2 0xd0c28a49bf83d2 0x23040a249c1867a) (w 0x25964b282b49183 0x18640f48653059d 0x1de43da80188ca7 0x20843c580189387)) (q (w 0x271613c80a08f17 0x271e3a480eb10d1 0x272627c84ff0b59 0x17c4e5c1e9044d) (w 0x8644758144939b 0x27460e4859a939f 0x274e0d482310451 0x2756179824f0595))) (q (q (w 0x275e27d84ff0be1 0x2e44ecc25b0531 0x27761b8859a93b7 0x1f224efc62b0dd5) (w 0x21a24f0c7b90866 0x278e3a48885091a 0x1b4a4f2c51d06e5 0xda41e8470b8e16)) (q (w 0xb8c0eb82be93cf 0x239e473859093d3 0x14d42c888d50da5 0xcf419f83c891ab) (w 0x27b6494832093d7 0x21824f7c70b0e01 0x13f42bb49f187c6 0x27d601483d093e7))))) (q (q (q (q (w 0xaf24fbc6790641 0x1bf430e49f9920a 0x62c002864913f7 0x27fe0eb821a93fb) (w 0x4f2500c5530b29 0x10540504a038c5a 0x281e33c8322940b 0xc8a504c2ed0645)) (q (w 0x12505c217116a 0x14d230ec61f0c3a 0x27c230fc6310da6 0x258c37446d3846a) (w 0x283611a859a8dd3 0xc8a507c5b70c01 0x7fc0fa4a11920a 0x2856382865c9427))) (q (q (w 0xb6c1914a178cda 0x286e09681769433 0x287615282a70e5d 0xcaa482c905057d) (w 0x64c0ca8239062e 0x200c0eb87c8943f 0x18be31786729443 0x1542339c66b0e01)) (q (w 0xf4a511c0490096 0xf6c43f4a258726 0x1140238550944f 0x28ae15383249453) (w 0x19f2516c3e3109d 0x105c25e462b8c56 0x18ae31586ea945f 0x1caa375c55d0c1d)))) (q (q (q (w 0x128c4af4a3187c6 0x257e51688468947 0x1b62519c4130b9d 0x28de3378a358dda) (w 0x28e630a827f0c1d 0x28ee1008207044d 0xaf251ec1c7044d 0x75c29b4a3f8496)) (q (w 0x290e38286d49483 0x1652522c40d07f1 0x285436a4a478a3a 0x285620b86148dab) (w 0x292619f834108f5 0x1a7e34286fd0d3d 0x18a6314865d042d 0x1a14348c6fd0d21))) (q (q (w 0x54a1c0c3490702 0x19c4e14a4b82ca 0x166c3b84a4d80c6 0x29462aa8604949f) (w 0x1382154c2a91035 0x205a529c4090816 0x239c10c4a5587b6 0x295e2c683ce91cf)) (q (w 0x1cf252cc49d06b9 0x19c52b4a5b85c6 0x29760cc824294af 0x186a52fc2070625) (w 0x57c2714a618afe 0x2996223835c94c7 0xc4a314c6290cd9 0x126c52c466d84ee))))))) (q (q (q (q (q (q (w 0x9040c9823e94cf 0x9060e585f6847f 0x85a534c1ed0455 0x19c1e94a6b8cbe) (w 0x1c4400c4a6d8b1a 0x1c0430247118e3a 0x27ec34246318c62 0xbc38ec349000a)) (q (w 0xbe0678093011e 0x23e13182770659 0x24e17c82f70985 0x21c2067c18d0031) (w 0x20c484418d87b6 0x97416849fb82aa 0x29c617a82ce94df 0x218249ec93d0315))) (q (q (w 0x18a415f4a7387b6 0x29d6209860e8c53 0x29de42b80f10e89 0xdaa53cc52b0bdd) (w 0x261426b4a7b86da 0x12fc1ab84c094fb 0x130612e829e897f 0x1f1253fc25d0531)) (q (w 0x16b2540c7b707b6 0xfc423a8a83882e 0x27e64fc8322950b 0x264a543c49f0c25) (w 0x232426b49938b06 0x11d2545c1411513 0x502546c47b0762 0x9742da4a8f8156)))) (q (q (q (w 0x2a4e12882989523 0x50a54ac7050c7d 0xb6c54bc2bd126a 0xddc1be871c9533) (w 0x2a6e27685ac86fb 0x2a3c54ec935057d 0x8343074a9f81d2 0x11c4025839e9543)) (q (w 0x16a42e74aa388ea 0xedc2bb4aa584f6 0x2a9e08982cc8aef 0x18c622b86310d55) (w 0x166a355c5550a65 0x2aae30c8aa98a36 0xcb2556c42109ad 0x2a543564aaf82ce))) (q (q (w 0x3ec22d88bb152b 0x1124221835c9563 0x11262208a648887 0x29961bd80eb08b5) (w 0x166c2ca820b0aed 0x1b6437686ae8aef 0xdec29c84570db3 0x640ef819e8ddb)) (q (w 0xb2a559c1b70356 0x50255ac27b04fe 0x120c22d4ab781d2 0x163451e822a9573) (w 0x235e02588d6947b 0x1164498c93109ad 0x2af612e85ae9577 0x15e255fc10102a9))))) (q (q (q (q (w 0x71c167859b0c12 0x18640dd82630326 0x15942e94ac184f6 0x6bc0cf85f71587) (w 0x16b42da827b1582 0xd4c1b783f70a1e 0x18642a5836b14f6 0x15842964ac189da)) (q (w 0x171c2df819f158b 0x67c2f98ac4958f 0x16b42d7840904a6 0x2b160e4835d158e) (w 0x67a564c7b507ed 0x16b42da827b1586 0x2b141a985211592 0x143428a81c90376))) (q (q (w 0x18643da87c10ef2 0xe440258ac109da 0x15442a583970732 0x18643da87c10ef2) (w 0x98a560c00f09da 0x16b42da81ef0b8e 0x3c3bc84ed1582 0x2b161ec87bc9587)) (q (w 0x29ba564c2d3059d 0x147c2874acb83de 0x15e4567c1af159b 0x79c2e385c3033e) (w 0x1de42768ac10b5a 0x2b0630c83570f82 0x2b0a347c68f0691 0xf643db4ac19582)))) (q (q (q (w 0x2b46186832c9587 0x135a1e6c6190799 0x1c0e38187050d76 0x154447f820503e1) (w 0x2b0427686190b6a 0x1eb2569c7790f6a 0x1de400c825f0bb2 0x16b42da85bf0f92)) (q (w 0x2b0456987b50a7e 0x1f2618187368a7f 0x2aba560c1ad0539 0x38c0a04ad385ee) (w 0x2b5e23e84d695ab 0x2b3256cc30d155d 0x2b360cf85790362 0x143456dc02b0a1d))) (q (q (w 0x170c5668193158e 0xd5c27685ad0b8e 0x1f043bc86190a7e 0x2b1e2d382968a7f) (w 0x17fa56ec5850c35 0xf8c3e24adf9232 0x2b8e0f788fe95c3 0x2b96131800f03e1)) (q (w 0xf22573c8c90281 0xaf2574c3cf004a 0x5b41964aeb85c6 0x2bbe16381f095db) (w 0x186a578c2390655 0x17da29fc5830a7e 0xf6c3db4af3885a 0x2bbe0248aee95eb)))))) (q (q (q (q (q (w 0xac0d78ae315c9 0x174c291850d0a1e 0x16d42a8827b033e 0x159c27685830b5a) (w 0x14fc1ae83b30ac6 0x14fe3da87c10ef2 0x2b963e283e30f79 0x1a1257bc0b70281)) (q (w 0x1a161a486c50dfa 0xa7a57cc0870531 0x186a57dc5150052 0x148c2fb4afd8b06) (w 0xd742b3819e95ff 0x2bfc2f9840d0b82 0x3c0f885509603 0xd741fb83b30ace))) (q (q (w 0x2c0c0438a7e9607 0x2c162c184ed07ee 0x1eb458284091601 0x143a580c7b90bbe) (w 0x16ba582c523035e 0x67c583c5c104a6 0x177c2b387ad160a 0x1de41f887b906ba)) (q (w 0x13b429f87b50f82 0x1ed429f8b010b06 0x11da580c7790f82 0xedc2b3855115de) (w 0x13b41f8835d0766 0x1a241a44aef8b06 0x1a2c1ee83488d13 0x9d42dd86f10dca)))) (q (q (q (w 0x24c422b46f18bfe 0x143c015836a9263 0xda428a4b098a1a 0x143446985149617) (w 0x174c13f82cc91a7 0x158c045808d0b5e 0x1de41ae83f71606 0x160c228853f0f6a)) (q (w 0x294c58087c109da 0x294e57087bd0a7e 0x154430982c304c5 0x102c1ce8acd0b5e) (w 0xa741fb8357081a 0x2401481950326 0xdac29681c9000e 0x114452984c71612))) (q (q (w 0x234c29f87b50ef2 0x1f0427685831602 0x2b6a529cae10f7a 0x1240ca80190a5a) (w 0x16bc2a884770ba6 0x2bbc1d98563076e 0xfc41fa84c506ba 0x2b843de8a530f76)) (q (w 0x1f043bc8b0111a6 0x160c276853f0f6a 0x2b3628d85ee94a7 0xd74204840d11e6) (w 0x1ed43e08a530abe 0x16f4307453f8a7e 0x2b8607d82c094a7 0x12761c6849d08e1))))) (q (q (q (q (w 0x2bbe2e082530b61 0x191e34186470289 0xd22341c0fb08b5 0x9ec2e9468d8d1a) (w 0x186a580c5ad0b6a 0x1f243d74b038af6 0xd223e4c0fb01d6 0x1b04358469f8d3e)) (q (w 0x2c3608b847a8d63 0xe72561c4cf1585 0x2c3e2a58549009a 0x1162588c4ad0c1d) (w 0x18c1e84b1381c6 0x2c564a0860e80c7 0x2c5e161820103e1 0xe7458cc4c509c1))) (q (q (w 0x138258dc04d0f6a 0x105c58d8b1d898e 0x2c6e2d683570826 0x2c7e27085ed1611) (w 0x3ec16d8a110581 0x79419587af0f62 0x1d64291819f03fe 0x2c0458f84c91612)) (q (w 0xe243dd86150f96 0x2c6c1ae838d0762 0x9140e787b50f82 0x13458b85ad04f6) (w 0x13b42da85830a92 0x2c6e3bc853f1326 0x13b42d685bf11e5 0x2c863398602963f)))) (q (q (q (w 0x1ebc3d882db0576 0x67c0ff81e50656 0x73c3e087790a46 0x2c2413d82450b6e) (w 0x18543e58b010906 0x16d40268b170b5a 0x2c6c3de87791326 0xe343dd83890762)) (q (w 0x1f043da8b1f06ba 0x160c29f84ed0a92 0x2c5e28d85948ef3 0x1ab4382863f0285) (w 0xa6401382968d5b 0x271603f89c49637 0x6ea134c18504d1 0xd041fb41bb8302))) (q (q (w 0x173e27f85ce87ef 0x13ba2e8c4ff0ba1 0xcf41b544ef830e 0x99e0c2826686d7) (w 0x7d20f8c18303e1 0x60c0f941f58306 0xe7619f839c83e7 0xfea1fcc34107f1)) (q (w 0x61413543fb8682 0x173627f85cc84d7 0x98a132c18504c9 0x13fc2e94263830a) (w 0x7de0c181f68ba7 0x15d21d0c33f0741 0xcfc1cf457589fa 0xe6e19f839a873f)))))))) (q (q (q (q (q (q (q (w 0x14b21d1c33f0745 0x13f42bc452d89f6 0x15c627e85708af3 0x295a2b9c4fd0ae5) (w 0x1745264a57899e 0x29161a08a44949b 0x284a519c4ff1465 0x133c5364a138306)) (q (w 0x29ee19e8a7a94db 0xe12552c4ff1549 0xcdc1c14385866e 0x5ee0bd81da8707) (w 0x16ea0edc4f30a31 0x5f4126451989ee 0x156e27a855a849b 0xfba2acc4f50ab1))) (q (q (w 0x5e40d343ef8672 0x5fe0bf84ea834f 0x2732275c36313c9 0x132c4d945bb8b1a) (w 0x273602d8a689367 0x2b024f2c4c715d1 0x132c4674ac1817a 0x2c7e26384e4919f)) (q (w 0x1992047c185011d 0x60c559417d82fa 0xdf619b837c8ccb 0x266a4d7c351135d) (w 0x188c002499b93ae 0x189631280048c47 0x62a002c6210009 0x192c0c546218c92)))) (q (q (q (w 0x192e326818a8c93 0x62a326c64f0315 0x1a1c1a4418b8ca2 0xd2634583488c9f) (w 0x18e22f0c6f90bc1 0x1bec31a46398e0a 0x18ee360863a8c6b 0x1952328c6fd0d89)) (q (w 0x1bfc00246558dfa 0x192637f8648800b 0x192a327c6ff0c9d 0x1bdc344464b8dee) (w 0x1a2637286c68d0f 0x1932345c6e50dbd 0x1b941a4464d8dca 0x1aa635b86a88693))) (q (q (w 0x1a32311c6b70c45 0x19dc333468d8d6e 0x189633b86248ccf 0x620c0c1810031) (w 0x61c00c41918322 0x60e0c18018830f 0x620c2c1850031 0x1e1400c418f831e)) (q (w 0x1ade3ab80188cef 0x62360c7a30031 0x1cd400c46c58f3e 0x1b7e3d380188d8f) (w 0x67a00cc79b0031 0x440cf400b8016 0x5600a819e8023 0x5fa0cfc787033d))))) (q (q (q (q (w 0x4720bfc4f10676 0x13e4277411d905e 0x13c62068aa489df 0x19da0c3c343030d) (w 0x20bc0cf46778666 0x1b962c389cc833f 0x1ada37bc57f13c9 0x20e436046b78ec6)) (q (w 0x1b1641b86c48d83 0x1b7a363c7410d8d 0x20cc00c46df907a 0x1be61ac89ae8033) (w 0x98a37dc6810645 0x2341fb46fd8372 0x72414c81ba8dff 0x21c046836b0a2a))) (q (q (w 0xe741ab83f70012 0x2bf426384c51612 0x264c2c18549009a 0x1ed429f877909da) (w 0x1cd649982bc8e0b 0x16423a0c0f115d5 0x2c0c2475793be 0x3ec54747858022)) (q (w 0x1e6e23e84e28f0f 0x7ca3cfc2d90641 0x8040f947a38092 0x22c3d3c2d1059a) (w 0xc5c196482f801e 0x27360558144935f 0x2bda39ac7350c7d 0x102c54149e581d6)))) (q (q (q (w 0x16bc20685b49507 0xf044d18142954b 0x2bae0a187589567 0xf441e480470741) (w 0x2c962c4861a9647 0x16542cd820b13e5 0x184c1068574964f 0x1aaa588cb111653)) (q (w 0x3fc16649ef93de 0x2d405886249657 0xd7c1e040b1828a 0x181449b845a965b) (w 0x2cbe171848d01e2 0x61a598c5bf1599 0x2992599c0c1017e 0x15f45404b35891a))) (q (q (w 0x1aca540c61b0b12 0x24ac3024b378df6 0x2cee2638af49673 0x21c1fb4b3d9502) (w 0x2d0628d85f6967f 0x2cf659e87c511e6 0x2bd25a1c4e90d55 0x2cec3e2861b0b12)) (q (w 0x1140f94af58f8a 0x1ba637486009677 0x19e45a2c8ad0285 0x11725a4c321168f) (w 0x15f430d46d98db2 0x5400589c29697 0xf942d84b4d8022 0x1b725a8c245169f)))))) (q (q (q (q (q (w 0x13a405585330c8e 0x165458487130aa6 0x1ed4479851b0896 0x131c3db837b0f72) (w 0x2a042648759167a 0x1c143e18af50afa 0x47e004811e8e0b 0x1c4e12f80bf0531)) (q (w 0x2bd62f88505052d 0x2ce259ec51b0aed 0x2ce628d85950aa6 0x2302540c4c51501) (w 0x2a043dd4b53816e 0xfb41be47058e0a 0xfb6340832086fb 0x18c2494c9290c05))) (q (q (w 0x1ee2318c55506f6 0x1162540c7c70bb6 0x168c22c4b55952a 0x16625abc6030e82) (w 0x8142bc4b598ac2 0x6025aec55116b7 0x9144774b5f8046 0x156434686e096c3)) (q (w 0x2d8e1c984768ab3 0x11bc46b8ae91385 0x2d96074814288df 0xcc419682070479) (w 0x8dc17a832e96cf 0x2dae2638adc96d3 0x183a5b6c5c90be5 0x2dbe2e48b299652)))) (q (q (q (w 0x2d5e24680f116ad 0x2dc6075848d08b1 0x27a5b9c27f0c29 0x2dd609c813500fa) (w 0x2dde29981fd0ab5 0xfba5a6c7c11699 0x12e41ae469f8d3e 0xdd422b4b79896e)) (q (w 0x13b42c183e50a92 0x104453a4b7b8ef2 0x2df635f84d694eb 0x15542ff4b7f8db6) (w 0x2e0e1f284589703 0x2c02462c5831189 0x237c3d74b8589da 0x2e1e276854891bf))) (q (q (w 0x1a140bf4b898b06 0x2e2e2e285ae8d0b 0xe7a5c6c1af0539 0xbac49e4b8f8766) (w 0x157c1c685489723 0x242e2bd890a9727 0x180a5cac6270da1 0x249426b4b978e06)) (q (w 0x28c0a249258642 0x45c1cc84789733 0x8141a885789737 0x13b45c385510a7e) (w 0xd9c28a4b9d8b06 0x97c5cfc9c30372 0x143a5d0c58309da 0x6ea5d1c51506de))))) (q (q (q (q (w 0xbe41674ba58326 0x2ea646584d6974f 0x2eae2d8860b0599 0x29f25d6c0b70289) (w 0x125c26b4baf85b2 0x2e1c1d88b0e9763 0xdc44854b0f89da 0x2ed608382ce9767)) (q (w 0x22c1fc4bb783de 0x3c1fb4bb988ee 0x2344174bbb873a 0x15240f28578905f) (w 0x7941674bbd8aa2 0x2c9a5e0c2f5177f 0x2f0e1a8857d0a3a 0x2825e2c25d052d))) (q (q (w 0x28606f80e100f6 0xd725aacb550281 0x2d6a252c4a9094a 0x2d6e2a48551076e) (w 0x2f1e2c1855d162d 0x143c286802b0375 0x3040dc829c9793 0x2cf62be8b3c9797)) (q (w 0x15225e6c42d0be5 0x14941ae4bcf8abe 0x2f4e290850c97a3 0x2f56286836d1611) (w 0x2f5e226844506b9 0x16525ecc5250bed 0x2ee42384bdb8abe 0x2f7608284749773)))) (q (q (q (w 0x18525efc5cb0be1 0x184a5f0c5650602 0x99a5f1c5cb05fa 0xb2c5f2c2cf0112) (w 0x2fa6457832097cf 0x93c1664beb85a6 0x9fc2e84bed85f6 0x2fc6188861497df)) (q (w 0x149c2fb4bf38aca 0x2fde23e84e097eb 0x2d325fcc57d0b35 0xdf25fdc30f0622) (w 0x141414e437d87d2 0x2ffe16d8a7c97fb 0x17ca600c02914f5 0x27b43014c038b82))) (q (q (w 0x9740f282ca980b 0x302657f8bc8980f 0x294a605c3f50b69 0xdc44624c0d8946) (w 0xb6c59c4c0f86da 0x184c5fd87369823 0x5025fdc47d090a 0xecc2384c138152)) (q (w 0x9741664c15876e 0x170412b85b0982f 0x306e2b586109833 0x30762d686ff0b5d) (w 0x1f1260fc2f50655 0x1c1422383db17b2 0x1c164798ac51502 0x16f4562c5210bdd))))))) (q (q (q (q (q (q (w 0x2d5e1718b569843 0x2baa01cc0390701 0x8140f84381949a 0x2bae2aa8590949b) (w 0xe0a611c40d06b9 0x1842612c96d0d22 0x2dbc1ae4c278aca 0x50c07380b096df)) (q (w 0xe5c45985509853 0xe245e74c2b8b0a 0x22c2374bcf8b0a 0xe4c2c288cf08ee) (w 0x233e0b8833088df 0x50a2dcc5b90c05 0x14fc5bd4c2d81c6 0x9b6136817c8a7f))) (q (q (w 0xf943bc8ba10b69 0xe4c1cb87bb08ae 0x1eb42768b9d06ea 0xfcc1ae43938bbe) (w 0xd8c4e1877916f7 0x2e863e087b506d2 0x30be2f885170b21 0x1bce34686f30a31)) (q (w 0x1f0c2aa86f10c09 0x1edc3d987bf0726 0x1f2c3e2859f0e0a 0x1aec4b186b9125e) (w 0x177c0dc87ac8727 0x1de41ae83f31386 0x2e8446285150a42 0x13b45ce8389072e)))) (q (q (q (w 0x1bc62c487c10f6a 0x1bca3dfc6470e11 0xf3a13ac2750806 0x9d42ff4b9d872e) (w 0xecc2ca42758c0a 0x1c1453087b69743 0x30ce59c87b09863 0x3072618cc3115c9)) (q (w 0x2a244784c358bda 0x2ecc53a835c986f 0x2e845934a758aba 0x2ece0ae832e9743) (w 0x1eda61cc26105a1 0x1bc63dc87050de2 0x38c07d88df0a69 0x100460e8abb09d2))) (q (q (w 0xb4c2db839307fa 0x1c2c4b186050bfe 0x1ee426b86b90d76 0x1f2c3e285550f76) (w 0x16dc3df85fe8727 0x1f142aa84210be6 0x1f0c1c9842d0f96 0x1d643dc85e30de2)) (q (w 0x1c143db84cb099e 0x303c29f439391e6 0x135c35c892f1682 0x16945e7835c8a7f) (w 0x14943bc85f30b7e 0x1ed429f842d0bee 0x14fe38287b70f82 0xb4427481cf0a71))))) (q (q (q (q (w 0x38c22a825d1522 0x109c45d81410f5e 0x1c2c36188db07ca 0x11562ef87ad0d72) (w 0xb3416982f71865 0x3ec39b87af04ba 0x115455d8b7101c6 0x1ae449785df0f5a)) (q (w 0x14fc3e187cb09ae 0x132c3dd8a810726 0x1edc3dc84cf0eb2 0x1ef461886190e0a) (w 0x1bc62168b408a7f 0x30c454083930a7e 0x2db21c9c8f30f7a 0x13b42d68c1d0812))) (q (q (w 0x132c54088f30b7a 0x30c41c987050f6e 0x3ec60b87ae8a7f 0x2aec3d680e30f92) (w 0x115626b84550bbe 0x1154216897b13c1 0x1d643dc853f0f86 0x1edc26587bb099e)) (q (w 0x30c41c98a810e0a 0x11f423743938f7a 0x1c143db84cb0726 0xe4c3e584830f76) (w 0x2e7c1ae44558f7a 0x2a141ca838707ea 0x1f043da847708ea 0x2c2a237c5890996)))) (q (q (q (w 0x4144e1853f8372 0x11be2c4846f0212 0x14841b281b90a25 0xfc41fa835d1386) (w 0x11dc23a8395070e 0x162426587c10f6a 0x236c1c083d08ef3 0xe0638287b70dba)) (q (w 0xe04355837515d1 0x42408289c306d2 0x11bc274877901c6 0x23cc2ef87ad0b12) (w 0x132c24b873708fa 0xe4c3e584830f76 0x2a0438287b70f7a 0x11543e187c50f72))) (q (q (w 0x11561fa8bdc8703 0x11be0dc83690a25 0x1eb43bc81091386 0x23cc2ef83810a36) (w 0x1cdc26584550f72 0x1f2c24187bb092e 0x16241c9847d0f7a 0xe0654087050f6e)) (q (w 0x2f4a39bc52106e5 0xc8a3bcc58906c6 0x132c59247af85b2 0x1efe0e381ba8f6b) (w 0x17c23e0c4cb0c35 0x16f45fd87c38a46 0xe4c1c08a8111e6 0x15d21c0c7bb0f7a)))))) (q (q (q (q (q (w 0x1f041c0439386ae 0xe0638287b70b12 0x1eda3ddc8ff0599 0x16241c08705132a) (w 0xa5a1c0c7050f6e 0x172c2f94705848a 0x138c22389408f6f 0x171430947c589ca)) (q (w 0xd741db85948f93 0x183c2f685948f97 0x82c30848df8ad2 0x278634d83c091e7) (w 0x17c4540c4130ba1 0x2e7e24b8b969617 0x2f4e0ca81990479 0x11625eec3b500b1))) (q (q (w 0x13b44694bfb81e2 0x9c04381809863 0x30ee1ec87d49867 0x12143f483030e71) (w 0xf8c3f14c3d8906 0x2ffe2418bfe987f 0x1f8a5d7c485175d 0x73c10b4c4187b6)) (q (w 0x31161ed87d49887 0x1f9a623c3d70fc5 0x1240c14c498566 0x313627685509897) (w 0xb42627c2e30c09 0xacc4924c5183de 0x22d410b4c53887a 0x315e45b814298ab)))) (q (q (q (w 0x316607980f70c49 0xb9c19082730c05 0xb6c4828a1898b7 0x12cc257835c98bb) (w 0x156a630c4e118bf 0xaac1904c63875e 0x443be4c6585aa 0xb3a633c7df002a)) (q (w 0x8843df4c698216 0x121455d42218046 0x319e0058c668f7f 0x31ae20984090b59) (w 0x5cc06c4c6d89da 0xf4e02f83d298df 0xfda638c4cb079d 0x9dc3094c738812))) (q (q (w 0x29662088a5898eb 0x31de1148a130455 0x143a5edcbdb0891 0x102459f4c798356) (w 0x152c1d9839c98f7 0x1f7c6334c7d8aa2 0x31fe182832c98cf 0x319a640c2610599)) (q (w 0x4e2641c309060a 0x1852642c13500fa 0x2d72643c2070416 0xd725aecb8709da) (w 0x17042d74c8986e2 0x6ac1124c8b84ae 0xbd41798c66991b 0xb3c04482ca991f))))) (q (q (q (q (w 0x324e10385989923 0x50a64ac0f113d1 0x280c3384c9781d6 0x1dc41f1876a9407) (w 0x27a43398a509933 0x68410c467385c6 0x11ce46b84729937 0x61246bc6631935)) (q (w 0x166264ec0850042 0x24141914c9f845e 0x81c13b8318920b 0x328e04281849943) (w 0x16d42d6827b04c5 0x8ac0248c76994b 0x32a61ed8846994f 0x7ec4fe4cab90fe))) (q (q (w 0x283628d8a0c995b 0x8aa657c1b50539 0x29b2658c1830302 0x6ea536c33d067e) (w 0x32ce28685150392 0x1624f3c58913cd 0x285c15d4cb5841e 0x15445268548996f)) (q (w 0x32e636a8536949b 0x49a4a2c9450cdd 0x32ee15e86710c76 0x184465ec3b70979) (w 0x125c3394cbf8c26 0x16dc37485909983 0x1ba62fb85f30a2e 0x852661c9d71125)))) (q (q (q (w 0x15ec52648b5916a 0x2fbe3058bee998b 0x86a663c20d0af1 0x9428a4cb7996e) (w 0xf8c3fb4cc98046 0xfe420584769997 0x6843824b0d961a 0x198c31782150576)) (q (w 0xa5c0608ca2999b 0x16c44404ccf853a 0x334e62a832499a3 0x143a508ca110575) (w 0x68410a4cd58a36 0x336622584e499af 0x250266dc56f0c29 0x8440084cdd86c6))) (q (q (w 0xf3c1c5844899bf 0x338e07e815499c3 0x15fc672c5250b29 0x322664485f099cf) (w 0x98a674c263033a 0xec413b854f0586 0x33ae2b1860f0c22 0x184423282c30a9d)) (q (w 0xd04644454f8c1e 0x16bc2d6808d19d6 0x3072307cc6b0b7a 0x67427e82630a9e) (w 0x16b40468c6b0c1e 0x16f42f985bd0b5e 0x152c1d985508a9f 0x32261ed87f08c1f))))))))) (q (q (q (q (q (q (q (q (w 0x33ae40883d71015 0x33b642783d910fd 0x244a677c3d7102d 0xf5c42c4cf1816e) (w 0x1f8c1eb87da99e7 0x1d5c35e4cf58faa 0x1d9407487428eaf 0x3a43a74cf78fe2)) (q (w 0x216267cc7ff0ee2 0x1d5c5d84cfb8bbe 0x1d5e1eb88550e86 0x33ec3ab85df1349) (w 0x9e409b8cf50a2e 0x159c291878504ee 0x2f5427e85530776 0x13142658b8916ba))) (q (q (w 0x3074234846b08be 0xd042a78afd0b06 0x10b42d785ad011a 0x14ac2f8475798d6) (w 0x79427e878506ba 0x33a42a485511916 0x15ec60e8b9308d2 0xd0463587571606)) (q (w 0x1d5e2d785ad011a 0x2e4e2bd85610a95 0x33a63ec85df10ad 0x1daa67accfb0fb5) (w 0x33f63b8876507ae 0x2042675cceb102d 0x1d5c2f94cff87c6 0x1dc41eb87648eaf)))) (q (q (q (w 0x340e1eb88429a03 0x331c1674d0590c2 0x3072663c60f0a96 0x152423b857906ae) (w 0x341e026804916b6 0x1b02534c58714d1 0x342644780110016 0x342e118822d0015)) (q (w 0x3436118822d0f09 0x1fec008800b0f01 0x344608982d09a1f 0x892689c58b044d) (w 0x4400581830302 0xf5c4454d15833e 0x8940218b5e9a2f 0x311c3ea4b5f844e))) (q (q (w 0x346e1ec87f09a33 0x21ea687c0151a1d 0x67c0c14d1d87c6 0x78c08782ce9a3f) (w 0x2d7e6488b5e9a43 0xb3a68ac0151a29 0x34540ee8b5f96be 0x1d92691c7630eda)) (q (w 0x4435b4d2587b6 0x1db400a876d0016 0x34a669287709a4f 0x202a695c0150f05) (w 0x446954d2d87b6 0xa7a695c8130016 0x327a697c1b3017a 0x16041124c9f8b02))))) (q (q (q (q (w 0x77c03081829a63 0x8bc69885810452 0x34ce1ec880a9a63 0x8041664d359022) (w 0x2e8c1b54d3785a2 0x34ee27685149a73 0xfda69ec30117cd 0x28542e74d3f8816)) (q (w 0x8ac0f08c76942b 0x350e1ec88549a83 0x327a6a2c3d910a1 0x15942a54d478ad6) (w 0x352e2c381e11a93 0x1626a6c4cf1875 0x28542e64d4f8776 0x28561ec8a2c8b9b))) (q (q (w 0x1d52516c3e30e9d 0x1e5a6a8c483090a 0x354e3fb810f021a 0x21c26aac3db0d89) (w 0x28526abc84507ae 0x15fc2cd4d598b36 0x11ec546839e8aff 0x35766a188849ab7)) (q (w 0x257e4af8a15144d 0x144a6afc58718f9 0xf5c38f4d618b06 0x214a6b2c43d1ac7) (w 0x35966b28d6787b2 0x22e26b4c49710ed 0x35a43a348b99aca 0x1141674d659aa2)))) (q (q (q (w 0xb326b4c10f02aa 0x184264ec155193a 0x35a464e4d6b8b7a 0x37c50280d8993b) (w 0x35a61f18724940b 0x15d26b6c2f30659 0xf6438f4d6f876e 0x357a6b9c7251ae3)) (q (w 0x133c50a4d5f83d6 0x23762c388dc9aeb 0x22625a7c5b7169d 0xf644214d7787b6) (w 0xd441a984c29af3 0x278e6b289e28987 0x16c26bdc3d91099 0x1dba6becc810116))) (q (q (w 0x35bc3094d7f8aaa 0x13141fb4d6f8c22 0x8401382289b03 0x349a6c2c6191b07) (w 0x36146514d87840a 0x348a6c2c29d052e 0x82c2c381930332 0x7845c94d23841a)) (q (w 0x2ad402482cc9b13 0x89255ac27b04fe 0x362e30c82050416 0x3636114804503e9) (w 0xcaa634c30318d1 0x2dcc3754d8f85f2 0x15f452346eb8aba 0x146c2be8596948f)))))) (q (q (q (q (q (w 0x36462be859896e7 0x364e2e582fd0c21 0x5ba6cac3d90ec9 0x149c2cd4d978606) (w 0x366e29385f09b33 0x1d9a6cec2330b35 0x36863b98d9f8bb6 0x368e6938d9b0b7a)) (q (w 0x369633d8639024d 0x1dca6d3c5df0eb5 0x2f7c6d14da98bb6 0xdec3b44da38a36) (w 0x36b61bd845a9b57 0x184a6d7c51b12e9 0x315418f4db1861e 0x75c4744c5583ae))) (q (q (w 0x36ce0eb853491d3 0x135c6dac4830ed1 0x98c0078a4c9b6f 0x2b8c69381af0356) (w 0x1d8c2d685b50b82 0x341a6dcc4ed0b06 0x16a463986b70996 0x6bc6d34d07811a)) (q (w 0x341c2d785c11a4e 0x13b42c1860f1b72 0x2e242b185670ece 0x1db4636835d0712) (w 0x341c2d74dbb8ec6 0x36ec2874d078b5a 0x2e242b18d070bda 0x31b41ae8bcf0712)))) (q (q (q (w 0x13b42c1876d0ec6 0x349a683c36306d2 0x36f62e08dbb95fe 0xd5c60e84cb1855) (w 0x2c146934c2b89da 0x30ac5ae854f04a6 0x2b3404686b7072e 0x160c6838dbd0b5e)) (q (w 0x2dea615c36909da 0x79c5c386b70712 0x1db43b18c2b040a 0x2dee1b183690b06) (w 0xe5c1ae83f30d6d 0x1d8c5bd85510c1e 0xda427685830eda 0x148c2874b7b86c6))) (q (q (w 0x159c6dc8d271857 0xd7430783891712 0x2dec2d685bf0b82 0x13b42c1876d0ec6) (w 0x1cca2b3c36306d2 0x2cbc107820d026e 0x2dee3bb85530af2 0xfda2b3c56712e9)) (q (w 0xe34683c36b0012 0xe6435b4db986ba 0xdaa5ddcbbb07ea 0x1dc26dec39d000e) (w 0xf6c5274dbf87b6 0x15441028dba949f 0xdb41b38bbb1712 0x159c276858306a2))))) (q (q (q (q (w 0x36ee4ba85c10b7e 0x183c5c485231b0d 0x36ec1ae8db91612 0x13b42c1876d0ec6) (w 0x25d42e085bf0ace 0x6ac57181f09b0f 0x349c291850f0056 0x25d427685830ec6)) (q (w 0xac12f86b69b77 0x98a6e0c50f1792 0x246e1c029053a 0x7846e0850906d6) (w 0x183c6dd819303ca 0x160c3b6876306ba 0x25d42e085bf0ace 0x369a6ddc4ed0b6a))) (q (q (w 0xd9c3b386b704be 0x13b46c385b51b76 0x16bc12987569b0f 0xe726e0c4ed1b77) (w 0x29346dc846906ae 0x16b42c18d4115fa 0x9743ab446989da 0x148c6e08d2708d2)) (q (w 0xd9c664802b1612 0x16b42d7808d0d6e 0x160c3b687631b0e 0xd9e4ba856709da) (w 0x349c2b289031325 0x153c2d78253160a 0x11a627685830b7a 0x31cc2f7852106d5)))) (q (q (q (w 0xe6400780070b5a 0xd9c0f385830aa2 0x361e2b384ed12ea 0xdb46dcc5210bed) (w 0x183c6c385bf06ba 0x94c5828d2703ce 0x25d41b3876d0ec6 0x349a6c3c4ed0b06)) (q (w 0x148457f8c091a46 0x152c307835d06da 0x16fc2e0826315c6 0x13b42c1876d0ec6) (w 0x25d41b3800f000e 0x13b46c387571b0e 0x71c5274ae392ea 0x293e3b282051a4e))) (q (q (w 0x160c2a8860f1775 0x16d41b380070ace 0x2eee2768ae3154a 0x1345c48567149d) (w 0x79c69385230a1e 0x16bc2e083671776 0x160c276897515c6 0x157c28e835c86cf)) (q (w 0x14b41a88b5c8a3b 0x17042b3c5c50a3a 0x349c12985af154a 0x7b40f38b891966) (w 0x1db43b18007009a 0x13b42c185150392 0x1ada527c367118a 0x16bc0f8808d036e))))))) (q (q (q (q (q (q (w 0x2b8e2e08c8b0b5a 0x95c35b81b703e1 0x2eee2d685af011a 0x2b8c5dd85c70acd) (w 0x1d8c10285431a4e 0x160c28a81c90eda 0x293c1b388c509da 0x30cc14c89788acf)) (q (w 0x171c13d85c51602 0x1d8c0cc8ae31776 0xd9c27685150eda 0x32ca2e3c583149e) (w 0x16a41fb80090532 0x171c69381e1081a 0x145461988c50392 0x293c276858306ce))) (q (q (w 0x1bf435b4ae38ec6 0x2b8a5ddc08d0dfb 0x174c290835d071a 0x1d8c5dd85af154a) (w 0x159c5c38a4f0eda 0x171c69385fb03ca 0x13b42c185150392 0x32ca2b3c367118a)) (q (w 0x145437e800904be 0x1ddc2de89748dfb 0x1bf42da85af0ace 0x349c0f28a4f03c2) (w 0x160c28a81c90b8e 0x159e1b388c509da 0x16bc2e3c25312f1 0x11a42b28d270b8a)))) (q (q (q (w 0xd9c46285150392 0x160c27685670a96 0x6d4691826288d3 0x145c4734a4f8332) (w 0xd9c28a81a1118a 0x13b42b3854b0aa6 0x16bc52787590b06 0x72429683530ba6)) (q (w 0x1dc41b388c50a2a 0x11a430785790332 0x160c27685670a96 0xd742df875691cf) (w 0x183c1b388c50a42 0x1db427685830ace 0x12c5bd4ae38ec6 0x2b8c12e875d0dfa))) (q (q (w 0x293c1f8840f0ed2 0x16fc5418aa50b5a 0x664473852106ba 0x23143b687630af2) (w 0x183c2a583670a2a 0x160c2b3855106ea 0x2a92234c46909da 0x2e4c28e8d270b8e)) (q (w 0x1db43b184690a36 0xd9c46285150392 0x160c27685670a96 0x349c12c8aa488d3) (w 0x1db43b18b930a3a 0xd9c46285150392 0x160c27685670a96 0x16fc61845c788d2))))) (q (q (q (q (w 0xd7237ec58306a6 0x1bf458088e78a42 0x9642d68d270aca 0x7243b68763011a) (w 0x152c1b388c50a2a 0x13b42c185670c1e 0x174a234c5c708d2 0x15e237ecd270aca)) (q (w 0x148437e81990b8a 0x11a42d78aa506ba 0x159c2a5860f0b8e 0xd9c46285150392) (w 0x1db43b1858309da 0x11a6025812086cf 0x185a1e5c3cd0795 0x1c5a1e6cb790622))) (q (q (w 0x13922b3c803086e 0x8342cc45c78992 0x21ec2198cc28dfb 0x10cc21b8724949f) (w 0x1cbc21a888295c7 0x10f43904b7b95c6 0x8c41984b8790b2 0x16a404682689777)) (q (w 0x2e1c4324d2384f6 0xdec44f4b7b96f6 0x1c7c21a88429b0f 0x37041eb8cec9b83) (w 0x371613d829699db 0x1ca24dbc58b136d 0x22026e3c87d086a 0x1caa6e4c72d086a)))) (q (q (q (w 0x285442c4dcb87ae 0x8b4185832a9b9b 0x374602282249b9f 0x9a26e9c3d70ee1) (w 0x375614e8297010a 0x375e18483051a4d 0x353a6e8cdd10451 0x4cc09c8615007a)) (q (w 0x8e411b8d269bb3 0x25e628d89789bb7 0x17546eec3670ee5 0x72c0e482289bbf) (w 0x276605f89d89bc3 0x2dea4e5c05b1395 0x34526f1c42d0bee 0x17ba6f2c4f90356))) (q (q (w 0x13fc1ad84fb089e 0x162c30d4de786aa 0x193c00181a69bd3 0x76c36686cf0caa) (w 0x319a001c4f30382 0x24320e0c239046e 0xd5c22746cd8942 0xd0c27746cf86a2)) (q (w 0x30ce1a08c3289df 0x2f725f7c41717dd 0x161c4c44bdd8082 0x2c5e2be8b169313) (w 0x2e1a6f5c16718fd 0x133455f4ae395c6 0x1e1600a8784957f 0x14725c3c58b1919)))))) (q (q (q (q (q (w 0xd5c37c451d89fa 0x25264a48aa28df3 0x1a7a4e4c9c91601 0x13dc379469f8672) (w 0x1bce19b8c2489ef 0xf32551c57b17b5 0x160430d43cd8336 0x2ce62be8b389603)) (q (w 0x1be037800700e1 0x15242a5804d0739 0x1276262849c80e3 0x35f23c2c19f0f09) (w 0x131c37c4bdb84c2 0x2d762c18b5c8df3 0x30c2587c583161d 0x8142ba4c258b06))) (q (q (w 0x12c23383a09863 0x343e3fd8d0e991b 0x35f655285d30b5d 0x27ea6f6c02702ad) (w 0x2b6c1b549fb8992 0x47a56dc8c509da 0x34545a6411f800e 0x166c2cc84fb041a)) (q (w 0x37c6183832a9bdf 0x7d26f9c3d90e85 0x150c0268df5840a 0x37de0338a57044e) (w 0x37d61128dd11be9 0xa626fcc0bf1525 0x13f40384dfb84ee 0x37fe27c8dfd86b2)))) (q (q (q (w 0x380627d84fd0b2d 0xa7264fc20d193d 0x97c14f4e038042 0x155429a4e05817e) (w 0x38263018d429c0f 0x14b62878ba30a59 0x52525c4c91495 0x133430d4e0b9bf2)) (q (w 0x383e5418c1c9c1b 0x152c2a4804d03e1 0x1340ff81f09c23 0x2b42709c9931712) (w 0x2e540ed4e1582ba 0x385e20d809e972b 0x16ba70cc4ef0a19 0x57463f4e1b8a16))) (q (q (w 0x333c0d981809c3b 0x388613f85f09c3f 0x388e032805f0d6d 0xa62712c4b50c25) (w 0xa5a713c5f104f6 0x183c2bc4e2984a6 0x546584e2b8a96 0x67c68580111c5b)) (q (w 0x1b7a685c22d0462 0x224c0058011002a 0x34e669c85149c5f 0x2204718c5db10b1) (w 0x38d61bd845c9c67 0x2c9a71bc37b0a71 0x166271cc5950776 0x13146f44e3b8ad6))))) (q (q (q (q (w 0x38fe04181189c7b 0x11da64fcc9f131d 0xbcc6f74e41898a 0x5c3c04def8426) (w 0x391611b8c1e9c87 0xb32723c0830599 0x6644ea87a38f46 0x15ec2cc4e4985e6)) (q (w 0x39362b586149c97 0x166a727c1af1789 0x173460d45298a52 0x8141654e518ad6) (w 0x22841ed88509ca7 0x4400a81869cab 0x1e1272bc4f90016 0x540c04e59849e))) (q (q (w 0x39760cf80111cb7 0x174272fc22d183d 0x193433a4e61881a 0x3996118832a9cc7) (w 0x3244167804b0231 0x39a62c689949ccf 0xd0c19f834d1779 0x39c0728624977b)) (q (w 0x39b605386249cd7 0xf3a737c10b08ed 0x39647244e71898e 0x276c47186b69ce7) (w 0xb3c17f8e589ceb 0x93c1644e7785a2 0x160c2a642c985f6 0x39ee12e82ca9cf3)))) (q (q (q (w 0xa6273ec0290539 0x39fe12e8bc5004e 0x6b4740ce590531 0x26242774e83804e) (w 0x3a161ec876a9313 0x462743c5cd0c21 0xe4c2e74e89896a 0x399a1c9cd6f1d0e)) (q (w 0x10442f9446788ce 0x5c41964e8b8b92 0x8e0118e029d1b 0x30a1b2c3650795) (w 0x93c2e84e038896 0x10c51d4e8f84ba 0x6cc1154e9185a2 0xb2608382c89d27))) (q (q (w 0x3742748ce910595 0x20c14c4e95840e 0x3a662c385509d2f 0x3a6e46e85871451) (w 0x3a76715820b0a95 0x8c14b8de11cb1 0x6d414b4e9f8366 0xa740d78e589d43)) (q (w 0xb0c1954ea38532 0xa7406a80c29d4b 0x39640e581c70bee 0x3a9e166832b065a) (w 0xbd417981af1a4d 0x11645a786029d53 0x3aae3588701169f 0x246626b89190b71)))))))) (q (q (q (q (q (q (q (w 0x17da754cea9052d 0x3abe2938ead9616 0x2c2e2918b0b15fd 0x3ac63b985d50eea) (w 0x3ace0d7851f0399 0xbd41798eb11a4d 0x3aa675482f904ba 0x8e475489790b35)) (q (w 0x15f417a82f31a4e 0xd9c3b749799932 0xcc2758c7731d53 0x16244ca4eb582da) (w 0x3ae617e82cc9d6f 0xdaa75dc4cb06d5 0x543884ebd9d6e 0x1c9c00587270022))) (q (q (w 0x1c9e21481448e23 0x184a75fc82f0b61 0x2c00c4aa19542 0x221e44380150022) (w 0x3242760c1a90539 0x2c0c14ec383ba 0x395c6be4ec5802a 0x44005878a9d8f)) (q (w 0x17c2764c84b002a 0x23ea765c6110b26 0x197c47d4ecd8cc6 0x3b4612882969d9f) (w 0x333c14e80bd02e1 0x3b5607487469da7 0x36ca76bc14311e2 0x23ea36ac2150daa)))) (q (q (q (w 0xcaa65cc1d71972 0xa5c0e04ecb9d96 0x3b6e28d8bc89db3 0x67c0c085dd1db1) (w 0x440058d09046e 0x16f42e58785002a 0x8dc5788ecb09fe 0x75c65b4ecb8656)) (q (w 0x26442ee8d08996f 0x330c00a8e570f0a 0x3b2c183830b0bc6 0x3b6414b8c669db3) (w 0x1e1400a800b0302 0x67c2f18cc30022 0x3b6676583070616 0x3b7627d84fd0b29))) (q (q (w 0x149c2f886090b39 0x167676c82391d96 0x21a2765c5bd0be1 0x3b5276cc84706f6) (w 0xdec5584ed581f6 0x3b7e2be8bc89563 0x3b7a770c2f90595 0x2a43904edf8a36)) (q (w 0x75c3f04ee3816e 0x17743ed4ee58f9a 0x2c3cb4ee79102 0x1cca774c011002a) (w 0x1cea775c0f101f6 0x2ac3f94eed81d6 0x1f5a777c7170eba 0x3bc677187150156))))) (q (q (q (q (w 0x3bce10b88eb11e1 0x2202774c87b1dd1 0xcb277ac8830baa 0x546844ef7860e) (w 0x3bee1ba85369df3 0x1dcc77ec1d71de5 0x15f4287489b9136 0x4c00b81209dff)) (q (w 0x304e0748c129e03 0x54a6a4c1e51a91 0xa941904f038042 0x3c1e1dd85789e0b) (w 0x73c10e82150701 0x291c5bc4f098342 0x2ad472381809e17 0xa5c14c802704fe))) (q (q (w 0x17044404f0d84f6 0x3c3e42c89690bb6 0x190a379c3a90de5 0x2dc42c4a6b94d6) (w 0x1bd2788c4cd0ed6 0x9bc12685190cce 0x1d142558612849b 0x218a28cc86710ae)) (q (w 0x171a333c5dd0bbe 0x2f320b1c1630896 0x180c26b85c78b6e 0x11401d8cde8deb) (w 0x2f362aa8db28077 0x272266fc00f04c5 0x3c4e1a18341069e 0x387a78ac25d0b61)))) (q (q (q (w 0x7ca4e5c9cb13b2 0x2fa22a2c58b0a8a 0x175c42b49d985b6 0x219c712874497d3) (w 0x362a712c2db05b2 0xab462a4f17836a 0x5fc30f4f1985aa 0x18842c886510dce)) (q (w 0x187e2ea82b10bd2 0x1946264816502a9 0x54a78dc3e310b1 0x19e450c4c9d993a) (w 0x123c13984f69e3b 0x294430083210926 0x123c34742738aaa 0xebc2ff4f1f8926))) (q (q (w 0x3c8e05e829c9e43 0x9541664f258372 0x123c2d0868484ab 0x258c52886010926) (w 0x16862aa83230cf6 0x1a162878de10a59 0x2182793c8f110ad 0x6a43c74f299e36)) (q (w 0x3a460f48e909e57 0x3272796c1031241 0x2d8a64ec0ff02be 0x2e8c1ae4b638216) (w 0x3cc605181409e5f 0x282a799c4ed0ccd 0x13b44314f35839e 0x180279bc8650baa)))))) (q (q (q (q (q (w 0x50c3b349ed93da 0x215c22a87449e73 0x3cee23e8483092e 0x1d1279ecae91241) (w 0x73c66b4f3f892e 0x215c07d87669e83 0x11dc0848f3c9e87 0x1c1c2f58b7c9e7b)) (q (w 0x24925bec603180a 0x17965be85e70bca 0x217c3eb8f330b5d 0x187607b861c8bcf) (w 0x2842492c51b0be1 0x218c125880d05b6 0x112c2f94a118fae 0x30160d58c2a96fb))) (q (q (w 0x1e3c7a2c58709da 0x14742cc4f478b82 0x179c7a388f68a3b 0x73c508885f03c2) (w 0x284607487448bcf 0x3d1e43089a50b35 0x9ca7a4c92510c1 0x1b7438586810e02)) (q (w 0x3d24139c5550a6a 0x144a7a5c1cf1046 0x284c10e80071d7a 0x21844d28f471786) (w 0x1d140b4890c9d7b 0x3ec074847d10ae 0x3c1415f8a510e42 0x1c2c340862f0e02)))) (q (q (q (w 0x3af42aa85350dba 0x23dc2ec8f4b10b2 0x1f5c2d7858b09d2 0x1d9c40682db0bf6) (w 0x1fcc2f3852f039e 0x8bc3c745358b3e 0x21847a38ebd8466 0xa1c4804f478b16)) (q (w 0x1c24340862f0576 0x17047a385550c02 0x1f5c29a85b711ee 0x179c0e7880d05b6) (w 0x14d63eb86670fe6 0x215c23e8f3b1e79 0xe242a645e78906 0x303c6dc4f3b8abe))) (q (q (w 0x3ccc3078aa506ba 0x1f5c412885d11ee 0x1f5a79ec85f0b0e 0x3cf679e8f478cce) (w 0x2c9a7a5c553162d 0x17ec2f38b170766 0x132c24b87450a36 0x179e59c848310ae)) (q (w 0x124c24784830071 0x218452886ab04e6 0x216c41183bf0bce 0x218201cc59f0a5e) (w 0x283c2d7427387ae 0xe443084e90aaa 0x258c1ec88430bce 0x176433c867b0e16))))) (q (q (q (q (w 0x1f5c42c832111ee 0x27b201cc58b0a5e 0xa4445d45e78b6e 0x3ec456866b057a) (w 0x3bc24f6c2db13ee 0x22b456681450896 0x24043c786790b82 0x146c2cd8233045e)) (q (w 0x3bc40a04f4d8b16 0x390427080e30896 0x1aac528837508fa 0x19ec456870b12c6) (w 0x27b442b83210cf2 0x27b647b82db0fae 0x3ec1bd86d90a65 0xf944f684c510ae))) (q (q (w 0x15542d785b109d2 0x3d3443085550bce 0xe447b8eb71086 0x244a01cc76705b6) (w 0x1f5c01c82db051a 0x199c79e8767101a 0xe63f987d70a6a 0x281c29ac8ad11e1)) (q (w 0x23c236cc2db0bcf 0x3ec15e86710c5a 0x29dc0ad891c93db 0xdd452b491d81c6) (w 0xaf433886b11572 0x24762678857123a 0xf5c52bcb3910c1 0xfda7a6c8f71e7b)))) (q (q (q (w 0x3d327a7c5b5154a 0x120c267884305b6 0x215c6f484c910b2 0x3cf27a6c58b1c1a) (w 0x203279ec48305b6 0xe63f980391e9a 0x3d3642183d910b1 0x295e2418a5114ad)) (q (w 0x1a7a48ec91d1085 0x3d4626b83a707fe 0x236c45d8aaf1de1 0x16d41f284590d66) (w 0xffc27b4f5381f6 0x180c26b8247074e 0x1ae415e8ab908b2 0x22b4499899712c6))) (q (q (w 0x3aaa123c4830c7e 0xa4415e86710cd6 0x120c2ec82471176 0x29ca123c0fb0b3e) (w 0x265c5a74eab846a 0xc243c74b4f92c6 0x3d5e0b583309eab 0x3aac5a7848d0e8a)) (q (w 0x3ec73488430c7e 0x1f5c123885911e2 0x92416042479046 0x9d442f869f0a62) (w 0x135c1d38f3307fe 0x120c55c8f5308b2 0x3ec2cf885b1046 0xcba1d3c7d70bb2))))))) (q (q (q (q (q (q (w 0x39a40b588431d56 0x265c49983a710b2 0x22b435c863f12c6 0xb4c171874511e2) (w 0x91e3b38857048e 0x1c821d3c1670661 0x5ac4864eab9186 0x243607487450942)) (q (w 0x13da7a9cd8d170d 0x49430183af080e 0x3d32203c4970c0a 0x91c6f484c50996) (w 0x50a01cc7f30072 0x1b4c42c424791b6 0x8c4116878e8da7 0x3d521d3c3a71bd6))) (q (q (w 0x5ac1964f55860a 0x1f5c01c86669eb3 0x3d6e50182be8073 0x243607d890d10ad) (w 0x37a27aec3db1085 0x133c6bc4f5f8992 0x21647b1c61b1ec3 0x162c01c861b0992)) (q (w 0x16046fb85988073 0x3c6c1ec88611086 0x35e26fbc16510b2 0x3a44fc4f658996) (w 0x14327b3c74513f3 0x3d9430d4f698b4e 0x2a6407d885710b2 0x163450a4a99848a)))) (q (q (q (w 0x5a442c8a990b02 0x3c1254cc7f30072 0x1f5c3908ef1115e 0x2a647b34f6b85b6) (w 0xb6c01c82451ed6 0x2a663f98767101a 0xf64421858b0f81 0x19ac15e80fb10ae)) (q (w 0x91416d83230cf2 0x21623e0c7f30072 0x215c3a287c10d9a 0x19ac15e80fb01d2) (w 0xe412283230cf2 0xc823e0c7f305b6 0x3d9e45d8679051a 0x20343b38a990f81))) (q (q (w 0x19ac3168f668f83 0x215c07d82bd0ce2 0x3cf448e4a998ece 0x23dc2c58e0d10ae) (w 0x247640682db048a 0x210c42f84cf15b9 0x383442b8f3d14ae 0x19ec4b188f70b16)) (q (w 0x247439082a50642 0x247640682db0fae 0xe448e8f5f10b1 0x32ea3e0c7c10fe6) (w 0x247617180e9092e 0xf8c43082351555 0x295e3e088f71bd2 0x243456ec7350281))))) (q (q (q (q (w 0x5ac778832d05a6 0xe412287f3074e 0x295c42c87670f82 0x1d9c0748a96874f) (w 0x1fcc1d3874505c6 0x3d321d3c039048a 0x2140448a4b02b2 0x9dc4c7415984c6)) (q (w 0x4940488406921b 0x19c4335863b0e02 0x5943698df68123 0x562203c3a70f82) (w 0xe4203832d04ee 0x1e3a01cc3a70f82 0x20320acc30f0622 0x8cc4f843a78646))) (q (q (w 0x2192203c86702b2 0x26c141463b8bb2 0x8bc119878f0b8a 0xe4433840713e2) (w 0x1f0652988f68da7 0x15746fa8de50b5d 0x219c2c087c10c12 0xc4409689f10072)) (q (w 0x292e01c8867061e 0x184c52bc5bd11ed 0xd74294878e952f 0x18542e185c50ad2) (w 0x219c412885d0c26 0x134265dc5810072 0x2de44ee8de909d6 0x160471d8cbb0956)))) (q (q (q (w 0xe4433882510ba 0x5a442c86d31496 0x13ae0b4885913e2 0x2162525cb830b61) (w 0x21741f183db127e 0x8cc49fc861104a 0x1b4c42c4b8382b2 0x1e3c2e28613096a)) (q (w 0xe4433822f0466 0xe44338b83127e 0xe43e088668da7 0x7242b18df48f83) (w 0x2e0e2f98ecb17ae 0x1f04304858b11ee 0x219c0ac882510ba 0x13ae27586d30072))) (q (q (w 0x1b0c22c8f510d05 0x2a6412382490d66 0x12d442b885901f6 0xb4c275847d0956) (w 0x219c3eb87f310b6 0x20343b3859f0072 0x13ae22184e6848f 0x1b4e01c8a9710cd)) (q (w 0x1f063eb8d6b0c75 0x292e31f89971495 0x1f0430380fb11e2 0x1b4c23e84ab10ae) (w 0xe443387f3048e 0x3a409342478ece 0x3ce23e0c67b0c72 0xb641918679115a)))))) (q (q (q (q (q (w 0x91c3a280e9101a 0x362123c7f30ece 0xb6462b4a9984fa 0x2a545324cbb81d2) (w 0x3cf622f85b09bef 0x21625a4c95b1691 0x16f431d4407880e 0xc7231dc4070c26)) (q (w 0x2fac406431d9162 0x3ec52588ba97d7 0x184c23e84ab10ae 0x219c3f98beb14ae) (w 0x1c841528ef10072 0x37d2525c7d7101a 0x292c3b34beb9bca 0x19e47824a4b848e))) (q (q (w 0xb64074813d115a 0x1c847788a4b0e8a 0x20343eb87f3048e 0x14a41ae413d8ece) (w 0x14a62428bfa848f 0x17da525c44b09cd 0x37d62b4852717ae 0x1e3a7a8c13d1e8d)) (q (w 0x209442e8df50ad6 0x92c4fc87669ebf 0x203416c87d710c6 0x3d9e07482bc93f3) (w 0x5647b5c5231d95 0x3d1c47b85bd0c26 0x20327b6c03910ce 0x19b25a4c0e91692)))) (q (q (q (w 0x16f45298613041a 0x3db43a289f91692 0xe47a8876710ce 0x353c30b466d8fe6) (w 0x1fc0cc827b026e 0x9ac132800f0112 0x4dc1078d4e84cb 0x3294007808900fe)) (q (w 0x184c30a85a71a46 0xb643a2807f84ca 0x1fcc7a8866d05a6 0x996406803910ce) (w 0x914125813d10c5 0x11d209ec7d70fe6 0x27b442b426b898a 0xe9a30bc7670956))) (q (q (w 0x1d9c30b87450f82 0x3ec5a343a788fa 0x135c1f4843e8c2f 0x22b44cb86b908b2) (w 0x25ec43188f10c7e 0xa8c226818b0d52 0x1e3442d895b054e 0x203407d80c90fae)) (q (w 0x215c42c8617064a 0x1d142558b79096a 0xe9c16b82d905aa 0x1d9c406882510ba) (w 0x185c19243a788fa 0xfa615284ab10ae 0xb6407487351825 0xe9c39083e90e8a))))) (q (q (q (q (w 0x1f5c3f9813d04ca 0x1d9c406803910ce 0x9964be895a827b 0x24821d3cb8302b1) (w 0x18ec43343e9808e 0x10fc2648a62887f 0xc3c1888bea887f 0x294c309858b1e66)) (q (w 0x1f5c47b85bd1322 0x10fc30bc03910ce 0x1fcc122824b10c6 0x92e09e80390fae) (w 0x184c6f484c9080d 0x199c43388f70b7a 0x162c1d344078fae 0x185c2de8a5300fe))) (q (q (w 0x219c412885d11ee 0x199c01c813d080e 0xe421f407f8fae 0x1f5c33387d7027a) (w 0x184c5c38158874f 0x23dc15d85bd039e 0x199c01c88670fe6 0xc8433c866b074e)) (q (w 0x92c03f8721054a 0x199a03fc80d0fae 0x1fc16987d70da6 0x9241bb869e80ff) (w 0x28fc15e845b07fe 0x21642428baf0a52 0x1324421885714ee 0x24bc6f484cf099a)))) (q (q (q (w 0x216c19186790cd6 0x1d1416c813d0fae 0x1fe40687f300fe 0x3ca20acc5bd0c25) (w 0x219c25a82499602 0x1eba125c07f0072 0x92424f8a771b4a 0x1fc23e803910ce)) (q (w 0x1fcc125874505b2 0x3d8442c407f901a 0x4f403f82498992 0x4f60b0833080ff) (w 0xc1c125c1591e8d 0xdde118822d0f1e 0x27c21d3c4cf1085 0x1fc47b88590b3a))) (q (q (w 0x28fa1ffc03910ce 0x25ec31f88631266 0x1c846f484dd1826 0x1f5c1698eb50662) (w 0x3d5c3a2876701d2 0x219c47b837707fe 0x92c3f9807f0072 0x92e01c886711ee)) (q (w 0xcc2203c30b0f1d 0xddc1ff824b02ca 0x23dc03f803910ce 0x182c53c878e8497) (w 0x250422383070616 0x1eda1bbc85d104a 0x21744128941088e 0xcbc26d8de8887f)))))))))) (q (q (q (q (q (w 0x399421f878f045a 0xe443383ff06ee 0xe612588f700fe 0x1fe16d85a11799) (w 0x24942db8f4b0c01 0xa3c15d424b90c2 0x2fe21ffc21506ef 0x283a21fc861134a)) (q (w 0x14a64c987570aa6 0x73c0eb885f1e66 0x231c335896307fe 0x199c50c86790cf6) (w 0x23dc40682db0fae 0xe43f987b910ce 0x231c33583fe8b43 0x185e474867887ff))) (q (q (w 0xaf2294c4ed0a51 0xa240a2463b81f6 0x19b60eb885e8513 0x18b415d82910289) (w 0x85c32e86611266 0x1f5c01c87b90fe6 0x3ce079861c8523 0x18840798a030581)) (q (w 0x694149828f0346 0x230c55787208c3b 0x187410d86610c5a 0x1ee43c6885b1046) (w 0xb7c17082d30fae 0xe414882e30e8a 0xa462d087f310ce 0xd742908c0f1811)))) (q (q (q (w 0x1d5c2c185bf0c1e 0x73c0eb885f1e66 0x1fcc412885d0522 0x199c01c87b90fae) (w 0xa463b387d711ee 0x940ae802902a1 0x14542678a7706d6 0x13b457e8e0d1746)) (q (w 0xcb216fc0e30b06 0x218419882391eaa 0x215c53b848314a2 0x2d2c2c48a1485c3) (w 0x57453b84cd1c1a 0xcc411081508c3b 0x13341fb80870443 0x3ccc57e85b5154a))) (q (q (w 0x1a7e07187d705be 0xb8617083ff0e01 0x2d2c354c5891a09 0x217c17084cd1c1a) (w 0x882170c7d70c3a 0x1d5c13d8263010a 0x1fcc16f8f330d3e 0x38c3eb85a10522)) (q (w 0xb7e169832c8443 0x88442f81d705c2 0xe43dc87f30c3a 0x219c42c85a10522) (w 0x125c048422191ee 0x217c2c18f628123 0x1c84171809113d2 0x208c0ae81610e8a))))) (q (q (q (w 0x16dc7a440918b3e 0x1ee2170c60314a2 0x24bc55c461d8c52 0x1334380837510ae) (w 0x2bf42c185290aa2 0x73c0eb885f1e66 0xb7c3eb87b90c3a 0x1ee43f982210122)) (q (w 0x168414888670072 0x199c47b85e310b2 0x251415e40918fae 0x12cc22484e48443) (w 0x14a64ff885e85bf 0xa4404884c915fa 0x187601c87b90fe6 0x1c04170c79b05c1))) (q (q (w 0x258c17046298cd6 0xaec147861d0cba 0x75c0b288670c52 0x1f5c47b8afd10be) (w 0xa4404884c90b42 0xb8601c87b90fe6 0x1d1416fc2df09c5 0x217447b82e105c6)) (q (w 0x5943f98867104a 0xa4404884c90b42 0x75c1ff89f68123 0x2644799829190be) (w 0x153a143c245050e 0x170c7d71e66 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4427691501835755372583),(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(17,12282093703),(23,381132868086438622484051445136945460723722),(28,102266796630102),(29,584376614251204040031361687691),(49,8781650092015765151879),(55,113261375897743),(56,71939794188743398680805580),(63,60150102390274691041656596535733346351),(71,7121280982050149761170),(72,138550948839510),(73,66801195268999683409158331),(80,7969948301930314039449),(88,123623216985055448724135946),(103,873791246241448070),(121,117570471193471488694116358),(141,981886983952629915),(142,125903880405126),(143,981886983818403975),(158,106114684543129),(172,1139547611231649980),(177,136904298455193),(189,10994736881380184383498),(190,282280554095039643588122443794),(191,23757471843),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(197,14905419600110310195234),(198,131956025802831),(199,873793445264703622),(200,873797843311214726),(207,107214464712872),(211,1324087979945549830),(221,819750800968704134),(224,8892199938323725557814),(237,197920146923560),(248,837765199746654346),(249,1053937981860438154),(250,1053944578930204810),(251,1053944579064422538),(272,2213875028714106175514),(287,131954281685166),(288,136903694622889),(291,596759038434490535833037570217),(292,14966579286),(293,14020646961053468115004),(294,36272091640008663909163026),(298,846779546430816403),(305,837769598330101906),(306,626471110423843632184900108345),(307,1089971177462849682),(308,1089973376486105234),(309,1013430877135978650),(310,282280554205729115229634494482),(313,131947905597519),(314,63140865398124028221031242144504447042),(323,42041886288354127142681967274335035439),(324,1288060833200660511),(328,579381932689026661179281825839),(340,9150449786876590481433),(356,6899906541816393212043),(367,75264044999740252650471581),(368,9335174031210683220054),(398,2398346976348290105366),(420,1805998431794724930),(434,932356187030143111),(435,133606434652190),(437,113263121064070),(443,11584825526706524995623),(446,284756435538809092576119111686),(448,1425454),(449,12175328513094859710474),(450,12175328519691929477130),(457,626472622208523650349258932396),(461,1053962173398221003),(462,981897982156300426),(463,1053955576194228362),(464,1053962173263995018),(465,1053962173398212746),(467,122606217510990),(485,113813011087502),(486,76473561164692741804105885),(489,71939277553795349765021835),(500,914310998302703702),(502,238048629981240),(503,12470512451469814947858),(507,119860996235410),(508,133055135768722),(509,133055538421906),(511,15237280853301016256554),(515,9334921799941045420118),(543,136901009735766),(545,8412728726838417309849),(548,9187505493132019597506),(554,8966117539901095518355),(563,547230857286301562250231775387),(564,8043694749126906568850),(567,1071984268556034183),(569,589326562200383418984390279307),(590,1058469622188753101),(593,9335079443522806939842),(594,8412710713539151020189),(607,1135030266232520860),(608,1094477526070509718),(609,1135028616763613340),(629,68917073743771113484451993),(631,16242262243),(632,136355885244595),(635,36272091640008665385680948),(652,9002857852875968266268),(654,72846562340434513287987376),(660,11142887310116333674534),(662,9150666055327558205606),(666,227055258525727),(671,1071980970021150855),(674,1076485117055426698),(679,9335174031210683580598),(684,277331515939669829996165742636),(685,13429788193594314162220),(691,9150422813659485626426),(696,1135039063399416012),(697,1135039063399415980),(698,1080994218401956012),(699,76171219038350535756120285),(700,1135039063399170220),(703,132506722099376),(718,139104932995265),(732,14020088512500852293692),(733,932347939015483531),(739,16711065689),(742,9150688575525389566132),(743,1117027414004367540),(744,1135041812513849524),(745,1135043461982617780),(752,1801505829296980022),(754,4612231007314788229180),(755,409863304245633055),(764,1121520015226888345),(775,1071985919098724522),(779,176478797389871),(783,164715443125939864841309377265914450624546),(784,14315123789751604543522),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(789,3023169),(790,3514655),(791,3547451),(792,309519165923766794971811274812),(794,3449113),(796,3416349),(797,11584965138844997795871),(798,3023135),(802,1121529912374952103),(803,29058392086),(804,14499591230488700059682),(805,14647165183078376472610),(806,14794739135668052885538),(807,1769969634775760962),(808,1013416029702013070),(809,8228094636420488282251),(810,3186983),(813,11179569179659203969055),(815,3481903),(817,3547439),(818,68915929865478613935382674),(819,1982519),(821,3383611),(822,1053889595764498475),(825,309519165923766777377276010522),(827,80273610948675),(832,3547457),(833,12765561280205473407007),(834,74962256325243357290086542),(835,1787984033285242946),(836,3285347),(837,3285357),(838,1824012830304206914),(839,1837523629186318402),(840,3187019),(843,3383631),(844,3481935),(845,3514703),(850,3449175),(852,131957435146326),(853,13356005721448725102666),(854,23287029786),(856,3514715),(859,711649014735487006),(863,3514721),(864,1089951383434608754),(866,1080944184179867760),(867,702641815480746012),(870,123709756276893),(871,123159866613912),(874,32644945174211963790901286),(876,562999985562935327),(879,1116972981198831736),(882,1058442130840871051),(884,9187451394953929654332),(885,1139543212648267957),(886,32342381650910976496230442),(888,16712081497),(889,32040223987483365108965386),(890,114860940492682696323727420),(891,1085491219147604103),(892,8781663602815117344928),(893,29058670652),(894,1085498364765012141),(895,119860996235443),(897,209463475404888),(898,12282282035),(901,3383659),(904,810742502202212376),(905,133602944999571),(910,247613398103490317664657686534),(915,157236001824799),(922,1292566082363998234),(923,136903694819526),(928,11585118278274758623261),(939,9187577560622870315190),(956,136904365957321),(958,819735405792378934),(960,837749804301860922),(961,864771402066083904),(962,1026919683100868776),(963,10551947485560669724697),(965,927821796849270862),(967,98967590600790),(969,981864992377716826),(971,1008886590141939808),(972,64080595611984007657504902),(973,123709957603421),(975,1441187618846343197),(977,70729097265498520043225259),(979,8633918497494601515146),(981,1135006073687965820),(983,175926223003677),(986,1794255),(987,139104932790453),(989,73449401725068866288173190),(991,3579078226249758515226),(993,16712106153),(994,76473745596118427655225504),(996,1139544311153000629),(997,596759038582136555363808903362),(1047,1053958323832209555),(1091,1053941280395296874),(1101,73148645874542980534591535),(1110,3383583),(1111,21542199318),(1112,176473696845846),(1113,8781650092016033685643),(1114,176474770718758),(1115,19260776508),(1116,74962256262181965846552665),(1117,1288079525166702614),(1118,86447346669393529881427990),(1119,783720354011013254),(1120,35737886253078),(1122,133606435258566),(1123,3383599),(1124,2892063),(1125,23689682966),(1126,131951999328286),(1127,8265010636517589352600),(1128,130857723322563),(1129,74962256325244460224544966),(1130,4169450608248966889514),(1131,29059506223),(1132,8781650099164000411787),(1133,3547423),(1134,1058448728514674830),(1135,76473745654672369502593229),(1136,1860090012746768415),(1137,100617059246215),(1138,131956025860186),(1139,9187528012779088347330),(1141,2482463),(1142,8855139778499468304443),(1143,12282380311),(1144,157236270161951),(1145,1139544858761240749),(1146,16644489303),(1147,2031798),(1148,39881627086777164891029225775240962187),(1149,166033436925999),(1150,11142671185719375781918),(1151,8965991420966902775942),(1152,1441220604597854264),(1153,139104596893867),(1154,292766965087682586),(1155,4611978784842518511658),(1156,1013416029701980302),(1157,139104396075240),(1158,1085473625216540847),(1159,1071984269831102639),(1160,1139547611231568050),(1161,35738154688534),(1162,851266649557827642),(1163,1013431975439237273),(1164,37783396492990289057349692),(1165,67101286662872519668318262),(1166,4612122900030191558685),(1167,8191286710067912761498),(1168,80273610948694),(1169,3121439),(1170,16712106225),(1171,132504104542368),(1172,1445724207648047164),(1173,25569009724),(1174,707150362641645626),(1175,3383643),(1176,3579082731499056414794),(1177,3416379),(1178,2580767),(1179,3121499),(1180,1134987379708313724),(1181,9298028310144358809756),(1182,247613398103490327562007412770),(1183,1139542657858740310),(1184,9335079445721964413122),(1185,1071957328440713386),(1187,35738154819622),(1188,70730351792736862400528588),(1189,1414228693312036890),(1190,16980418780),(1191,16913465468),(1192,819742004003135622),(1193,105565330792512),(1194,12886392896),(1195,12215107614),(1196,869298093920985248),(1197,1116998272918667321),(1198,138550679928919),(1199,16107962574),(1200,1117015865104736310),(1201,3416445),(1202,2434136757675242939008448914014232),(1203,136354475016279),(1204,16644833376),(1205,8412584596255769239727),(1206,1747451636638908482),(1207,16980418748),(1208,15973752991),(1209,16644522042),(1210,16644292638),(1211,123709622239385),(1212,8265010643666361106462),(1213,139104933011672),(1215,106115422896301),(1216,133606032556210),(1217,103366643826827),(1218,23689961532),(1219,67706745750898610778406958),(1220,8929287105995609694383),(1221,136354475720800),(1222,16241918016),(1223,132504104698031),(1224,1139547611231699122),(1225,133606502391978),(1226,15973753039),(1227,3416411),(1228,133606435078322),(1229,76473745654665222811222210),(1230,1135044010932404336),(1231,238046348001302),(1232,1139547611231748312),(1233,2744607),(1234,136904834941014),(1235,71939277553793149131014278),(1236,1085473625686253728),(1237,1139543209829310624),(1238,2031845),(1239,76169447916702588174860444),(1240,103916131229862),(1241,990912328639307915),(1242,127556637876399),(1243,100617059385486),(1244,999912929012080779),(1245,1134992872366907451),(1246,8929061886975671803965),(1247,8781492448434473517195),(1248,15973507238),(1249,783706608773414958),(1250,116560246309013),(1251,8265123215508995563547),(1252,9298276039463033012434),(1253,71938244446044782645862559),(1254,157236001497113),(1255,25841073643542),(1256,1085498363892539559),(1257,8781519474430888452238),(1258,869297544702107818),(1259,2040037),(1260,4611978784842518355990),(1261,102816619372691),(1262,1085498366644265136),(1263,3481969),(1264,235850546364486),(1265,1135030266030686301),(1266,10551947485560401289245),(1267,122059683381383),(1268,94905289007684416478355482),(1269,130856783569091),(1270,409860555399381023),(1271,14056981996249688064074),(1272,16106922070),(1273,1135037413930401964),(1274,8781650092012610896007),(1277,8301904115868982468750),(1278,2028404384168011861222355525255174),(1280,132507124957293),(1282,6641548528247993712786),(1283,27649384508),(1284,175930249584669),(1285,35738154819626),(1286,1121528814339891375),(1288,702608824829468699),(1289,1053944579265749130),(1290,16107815009),(1291,2580783),(1292,175930249584699),(1293,8265136746105329164440),(1294,1116976274834137143),(1295,9298244486775166017692),(1296,9150422825756194070571),(1297,1071985919098314891),(1298,71939757236704607076925582),(1299,131956428505167),(1300,1071985919098216587),(1301,175929981149239),(1302,131951865110556),(1303,9039913523944877555868),(1304,131951596675096),(1305,1117027414004408500),(1306,3481963),(1307,2974011),(1308,139104060407989),(1309,1071960626908471438),(1310,932341341543014542),(1312,13355929156954310008879),(1313,3416427),(1314,134706416476306),(1315,16175169737),(1316,122060489121946),(1317,1121520017038639257),(1318,71939757254709658328088714),(1319,125909114495063),(1320,14020088508102268911676),(1321,1139547611231781084),(1322,131954280882240),(1323,139104664576182),(1324,68917073748282960992862402),(1325,7084252354570109820987),(1326,1080969475833340072),(1327,7084401006900703273116),(1328,16175055055),(1330,104576031414278396255133725),(1331,8412728729038447247554),(1332,1058442130840731787),(1333,19260629034),(1334,113812541137055),(1335,1094477526070542490),(1336,869297544030929050),(1337,16106831951),(1338,76473450479740094625972418),(1339,981870486445580315),(1341,119310837670022),(1342,436899747295928380),(1343,133603213631638),(1344,1135041812513890484),(1345,133605831188693),(1346,8966135555399117086874),(1347,1139544861244612796),(1348,157786428899416),(1349,3579082729845963309078),(1350,999919527894032538),(1351,1288077324264357913),(1352,1094498968359362743),(1353,100617461874835),(1354,2842911),(1355,1139544311153000630),(1356,851279846114009238),(1357,134156727967954),(1358,1292566082363932698),(1359,26296350451642499535708185),(1360,139104597278893),(1361,616566986015765833424005963970),(1362,133605831123122),(1363,986391685037965471),(1364,136905372844208),(1365,136905372721328),(1366,1585320401323089943),(1367,106115489833113),(1368,32342160285471893740576790),(1369,355825057190371354),(1370,134702725243019),(1371,1288061931101593622),(1372,12765709902292852490266),(1373,3579082731499056414746),(1374,1099011914909311159),(1375,986376289995956366),(1376,100616656593031),(1377,1004398385086341166),(1378,136905573990601),(1379,1103515514603757734),(1380,102815746965565),(1381,8966176068551893532811),(1382,136905574195416),(1383,1085498367248097449),(1384,139101174235293),(1385,106115422724249),(1386,157240564899862),(1387,193528878342232),(1388,139101174210713),(1389,8966189605742343471304),(1390,2213875028713032335382),(1391,1589839395724034140),(1392,11584965138294637936671),(1393,123155503849561),(1394,131956429144110),(1395,194065882890262),(1396,1071978770998050951),(1397,1657393389933256808),(1398,123708011675801),(1399,1121529911972389045),(1400,132504104698025),(1401,16712007769),(1402,1121530462869053618),(1403,1288077325875011610),(1404,116010759110803),(1405,8781668093218792980615),(1406,1925342),(1407,16711876777),(1408,16175055023),(1409,16175161566),(1410,1121527164267061417),(1411,1121529913046130869),(1412,8781695138457936527554),(1413,1135044011536842921),(1414,599230082477696399194557923467),(1415,73450951463258936370118850),(1416,626471413208890032881827225804),(1417,1558330689396105298),(1418,76473561164708137047490754),(1419,16712081644),(1420,123709823869144),(1421,12282380423),(1422,123709823844559),(1423,123709555335328),(1424,1418702609883824188),(1425,71939720343215909902057670),(1426,1818831),(1427,9298244511517399384268),(1428,9335151511563212128460),(1429,846779546229530781),(1430,183631797149770),(1431,4612172457219889520669),(1432,1121529914053034197),(1433,1022417731398590602),(1434,104576695564619044209549341),(1435,23287308348),(1436,9187563984943204278332),(1437,1053937981860438159),(1438,9298280541963685757149),(1439,119860996235415),(1440,16712081624),(1441,13356465095208189386826),(1442,27716214810),(1443,21542199322),(1445,1974494),(1446,810743601982406702),(1447,1032515441575152628765896966170),(1448,134156726722611),(1449,391848905467682847),(1450,3394610782210705539094),(1451,940939013525403965817992208413),(1452,1085498367852019885),(1453,76171182144862937690120394),(1454,9298253519816232632522),(1455,71938244450550581296488618),(1456,12281339927),(1457,71032583247640519492722845),(1458,157234122448925),(1459,1080970025119318176),(1460,1085473625619144864),(1461,15772426447),(1462,139104932790485),(1463,5132066196407620016681475903127746),(1464,12765709898993713274909),(1465,136905372827824),(1466,544757697290793403921059741836),(1467,7383693401798483610300883088785451),(1468,9335079443521531822237),(1469,136354475475033),(1470,136905574064281),(1471,199567870754904),(1472,14020088509751939129436),(1474,76171477315286115313942738),(1475,96768768688297),(1476,133606502392010),(1477,1139544311555596466),(1478,12282306710),(1479,1067481768373346442),(1480,20771215883096574306943929423415803938),(1481,1085496717980573866),(1482,36271648855082907239514146),(1483,4612208489316651565116),(1484,19194372127),(1485,8670960626972128403595),(1486,8781708647057862017163),(1487,4612208489316382900253),(1488,9298244511517399384267),(1489,130857051955366),(1490,819750801304248454),(1491,1139516821147566234),(1492,436899747295649814),(1493,76473524203656097062863002),(1494,157236001693727),(1495,3579078226248617910301),(1496,1585335794821431325),(1497,869298093987979421),(1498,846779545692643467),(1499,1058449279075721355),(1500,8929224051753676865738),(1501,106114617516192),(1502,9298240007917838819515),(1503,1058449279075852442),(1504,1058452027854921882),(1505,138554640253129),(1506,133603213631654),(1507,139104932995307),(1508,8781695138456325701800),(1509,12282224775),(1510,109412398870107956040917039),(1511,1085496717980852429),(1512,75264524651118265860980930),(1513,131953543487662),(1514,8781695138458674774210),(1515,9187505488733100589209),(1516,136905372664009),(1517,1099011912359174291),(1518,13624508557),(1519,139104932921525),(1520,1139539913106481325),(1521,1139547609687875765),(1522,73146948904729977818603690),(1523,8929070911221921120426),(1524,14630723674),(1526,842273747780214938),(1527,134706416558269),(1528,1139540462862180509),(1529,1139539913106366621),(1530,136905372663977),(1531,123709958062173),(1533,12765561280206010277917),(1534,128108339847318),(1535,4612122917624928018491),(1536,119310837670039),(1537,136905506881717),(1538,1121527164266995881),(1539,8966176069101918019757),(1541,1094498968963268755),(1542,626472924476854024459007885506),(1543,133606435135689),(1544,75264524673579631094800443),(1546,1067475172176052429),(1547,1094478076094898330),(1548,1121529911972421813),(1549,1139544862318100653),(1550,1099011914909565140),(1551,106115422879917),(1552,1139547611231617225),(1553,9039931532844889342146),(1554,74962367014719950161510598),(1555,1139544861915447469),(1556,123623216985055448724135965),(1557,1121527164266946726),(1558,19194404895),(1559,1657461568445489260),(1560,1080994218401956011),(1561,116009685147786),(1562,75264598438093461590319316),(1563,3579082731499056226335),(1564,1094477525197996179),(1565,113261912268854),(1566,57128644878783260614418486),(1567,131953609941046),(1568,131953609793590),(1569,20268277807),(1570,113261912399926),(1571,1080963972637253686),(1572,9150404751430072582169),(1573,873792346357121158),(1574,1094505567106973866),(1575,14020088505352482938909),(1576,1058448728715903115),(1577,4464548965583463874585),(1578,3947895998738931843119),(1579,35738154688538),(1580,123615100291544634567647238),(1581,14020966716625669070901),(1582,562985691508981786),(1583,8412728729037172129949),(1584,68917073752784910211891357),(1585,1639378441600868396),(1586,1441187618846318617),(1587,819754099772031030),(1588,1139531114798727325),(1589,133605831155925),(1590,133606435135701),(1591,67706930159798051551756436),(1592,1071977121730609294),(1593,119861331779730),(1594,1139544860908757171),(1595,71939720181062681064751242),(1596,1071984269831037097),(1597,119861331779735),(1598,71939757254718455763255434),(1599,106115020095645),(1600,1094478076094660755),(1601,7121294492848293650486),(1602,8117414157133615882380),(1603,139102986313901),(1604,113262180835386),(1605,1121529913046163637),(1606,1053963822531436699),(1607,7121294495598012334134),(1608,103366643761299),(1609,1085498367919235245),(1610,94905289007702009469853725),(1611,157236269932573),(1612,131956429013022),(1613,20268245039),(1614,68010268581493312471687325),(1615,132504104591533),(1616,9298023808193931911324),(1617,873796744135131270),(1618,8966135548799832473746),(1619,71939720181062681064857742),(1620,123159127662688),(1621,131956429406304),(1622,16616688737389691836617105506075492358),(1623,12282355862),(1624,71938244391981243870298246),(1625,8781668101465398689926),(1626,130305819254922),(1627,3947873480190435123238),(1628,486447588594638895),(1629,35738087579677),(1630,8744765618765524795548),(1631,76473561110659443088392348),(1632,309519165923789295375412863002),(1633,1876088),(1634,72846451619420630209118346),(1635,623994324130717185555184304282),(1636,130857051480199),(1637,123157785485370),(1638,15975704559553589141546),(1639,873798944165191818),(1640,9003020029747459407968),(1641,35737886384170),(1642,1121528814340161702),(1643,166037463359530),(1644,1121520017172856985),(1645,1139531665762648237),(1646,76472970819354332942098626),(1647,837769598330101899),(1648,41377049146859843824510386100763738251),(1649,8191075032089131860107),(1650,1121528814340243657),(1651,1121528814205788361),(1652,14631223386),(1653,1080987069697228864),(1654,8855446074957014769753),(1655,1080969470195392576),(1656,391848905736118303),(1657,123152886317135),(1658,15033876576),(1659,7600896314770914394139),(1660,8855274911783164182555),(1661,15033172023),(1662,1080987069696950302),(1663,123158188138560),(1664,1080977170870575134),(1665,113257281757270),(1666,131955220553814),(1667,8043735295270669844679),(1668,8929034874177625145458),(1669,71939498851661743459262606),(1670,564559297937638673671957897362),(1671,837768498281513018),(1672,986391134678106271),(1673,96768768688270),(1674,71939498793112749145948328),(1675,131956764057679),(1676,1080977172481187894),(1677,113262180704314),(1678,15369764977),(1679,54408008332827574003646598),(1680,846779545893986443),(1682,113260301787166),(1683,810742502202261534),(1684,131955221053470),(1685,864790096045736000),(1686,113262583488576),(1687,824256600088977543),(1688,72844938756707060769087634),(1689,113262583357504),(1690,123159128309824),(1691,102816283992218),(1692,1071980969953902726),(1693,1094505567106941094),(1694,76473487157030168680571050),(1695,121510666330258),(1696,71937949244090909535092874),(1697,138552290541665),(1698,133054732320865),(1699,139104395583661),(1700,9335124487216131694765),(1701,1139539913509036205),(1702,1004402783132852278),(1703,130303671771274),(1704,1134992874514653275),(1705,8264857502583775559738),(1706,1080944184179867727),(1707,1080983771161567322),(1708,1071984268488867937),(1709,70730351788228314701971594),(1710,138553499172988),(1711,71032730812578761746538634),(1712,129208187142310),(1713,927825093706129432),(1714,1135026963334570077),(1715,136353267253345),(1716,123155503783960),(1717,1139547611231781052),(1718,106115422920864),(1719,9335151511563211866284),(1720,113259899002904),(1721,123159127982104),(1722,131956361912417),(1723,131957099675727),(1724,13825220694),(1725,128656685744225),(1726,9298276039463032750258),(1727,8633787863964255625246),(1728,1013432525933666450),(1729,1071953480082710663),(1730,67404772604471676373352586),(1731,9298212923638247186507),(1732,1085496717980590253),(1733,1067475718978773158),(1734,589330187723269991831885406374),(1735,139101174456496),(1736,16175169712),(1737,1139547610761617589),(1738,113260301656094),(1739,76471642491632744484028568),(1740,1121528814339752105),(1741,136905574195369),(1742,1085498367650685097),(1743,10604142622),(1744,16241639454),(1745,9335174030106943537182),(1747,100066162040862),(1748,133051510874142),(1749,8043492043707663343646),(1750,12765628834750780792858),(1751,132506788806686),(1752,1139544860908757149),(1753,13355929156955920621615),(1754,8043492053604476100638),(1755,106393515618140971850203166),(1756,16711876809),(1757,9187577560622870315189),(1758,8043708269824413597895),(1759,131951999180830),(1760,927825092632322126),(1761,60150922525369571753476231),(1762,134702456807590),(1763,8634085116382599127127),(1764,8929233021562488823895),(1765,1080947479962837016),(1766,131956429406294),(1767,139101174358189),(1768,1071953480082833547),(1769,1080950778497720350),(1770,1089973376687440038),(1771,7121294485151041167390),(1772,76472675504789026187223188),(1773,8892199937224012447774),(1774,129203220398110),(1775,129203220455454),(1776,1071984816164249742),(1777,127558382452825),(1778,71939461899624601726845095),(1779,136904567423128),(1780,1818799),(1781,106115020071065),(1782,8191106557836413485191),(1783,596759037143114858534882631848),(1784,139101174407344),(1785,113260167438364),(1786,626472924403071551762119073945),(1787,86744375574962615928217629),(1788,100617461948563),(1789,103916131229846),(1790,8781708650907428405454),(1791,1071985919300157646),(1792,132507124932784),(1793,75263934283211826116313222),(1794,1094475325906346131),(1795,13356005721448725102634),(1796,114857250950208222634147900),(1797,8412539550912639918227),(1798,15973703839),(1799,1099011914909589722),(1800,71939794188743396533059756),(1801,8966180598540001484974),(1802,139101174227101),(1803,1103480874954039442),(1804,1090001967412740294),(1805,1099011915781652647),(1806,106115020087453),(1807,7158160955549053763722),(1808,136904768463029),(1809,7637740263321761865758),(1810,73752776878049562263527483),(1811,1121523862846480534),(1812,133602945179814),(1813,76171182144862937689718954),(1814,39549157744366023161490262293113553030),(1815,1116991675178483832),(1816,15033327712),(1817,16242180192),(1818,12765628834200420999194),(1819,13355924648408021327914),(1820,9298244511517399384205),(1821,1139543212849234093),(1822,15101288623),(1823,8043492070650799120522),(1824,1013430877135913114),(1825,878304191180750906),(1826,132504104689837),(1827,846779546229465235),(1828,70729281732942006387622062),(1829,132506990764208),(1830,1139543211641372845),(1831,133603213631657),(1832,76473708765689468830515373),(1833,1067456478330634413),(1834,133057014775922),(1835,124806650757288),(1836,8412557571359201657000),(1837,564559297457987292910505246854),(1838,8412526040113757872262),(1839,106115422871725),(1840,1135041812513841332),(1841,11695686131284848214050),(1842,106115489980585),(1843,65893947393870761792094364),(1844,15101190319),(1845,123615100178952994481725446),(1846,1012654900665982928595003260938),(1847,8191345281055143190685),(1848,1071980420265492622),(1849,4746648406249975715556685142917288),(1850,56524034363531698090623006),(1851,68915671624569631903293594),(1852,129758144315562),(1853,1094478076094898346),(1854,109413689245831),(1855,133603213631623),(1856,8412557571358731862166),(1857,8412557571358731853959),(1858,123155906158622),(1859,9335169527061367193780),(1860,626465670110198494160244326538),(1861,139104932831445),(1862,8265010643114659119256),(1863,9298262511619103187123),(1864,8781492450084345192587),(1865,8781474434036232470663),(1866,8781501455634198216843),(1867,100617260589203),(1868,1058470170803429546),(1869,8670987630975357599883),(1870,76171182144862937689759914),(1871,589329887041391134360342986887),(1872,12282380463),(1873,1026923531660001430),(1874,869297544433631403),(1875,338959124366105155195476912329339973025926),(1876,133601266843678),(1877,1288113062083485727),(1878,1135044011537268916),(1879,9298280542513910939817),(1880,86869069873182),(1881,132503433511081),(1882,123708011577497),(1883,1843407),(1884,1139513522210095258),(1885,1004423126850265222),(1886,1085466478122491990),(1887,73753441168057331587858579),(1888,100617059377302),(1889,846779546028318867),(1890,68915929865476964667949194),(1891,76171477315255875388407976),(1892,927840490828922958),(1893,139104933011688),(1894,238051448545327),(1895,233653402034223),(1896,100617462005907),(1897,554655777254357689706776445063),(1898,981870484633411611),(1899,1288149350664855583),(1900,8265123242997524987979),(1901,75264524673635162472693928),(1902,16175186149),(1903,9187564040474582171816),(1904,1139516821147631786),(1905,83566574952471),(1906,8633913996085943459883),(1907,133055940837472),(1908,1008905284121591904),(1909,711654509138894875),(1910,6862891406993494630427),(1911,837756402310529047),(1912,100065758928919),(1913,409860004838195231),(1914,136355684024416),(1915,139101174407328),(1916,8929251051358054056050),(1917,1630414672786972714),(1918,481935191867514911),(1919,132506722255014),(1920,981891933634019483),(1921,8191075032088930541703),(1922,1441187618913443865),(1923,1135039063398908045),(1924,166038135464103),(1925,76473450484243694521696413),(1926,1103488573884522677),(1927,134705208270944),(1928,8265145768141748887575),(1929,138555110088899),(1930,1099011913835569335),(1931,1067475719515660461),(1932,4464593986735927894063),(1933,15033311318),(1934,226507784462395),(1935,15053106169082507141186),(1936,1711436585662906445),(1937,100616455266439),(1938,12282175623),(1939,1288149345967235103),(1940,16107962454),(1941,6752319075129434103894),(1942,6899789433930282745942),(1943,71939499000298125160628390),(1944,157240296464410),(1945,15772442679),(1946,94012606742575),(1947,136355214286934),(1948,157240766677018),(1949,8892402629445827535018),(1950,9003105605290091569330),(1951,702630267856855126),(1952,166037732778031),(1953,981871585957208091),(1954,1121529913650045097),(1955,16241836118),(1958,15034073174),(1959,1094498968896159890),(1961,589330187723269991831885389990),(1962,869298643206905942),(1964,123708011675805),(1965,2213875024314985824278),(1966,13825351766),(1967,76473745654671817061900374),(1968,122606217601110),(1970,122610244132950),(1971,11584825526706189361181),(1972,9039999101684585906355),(1973,139104933011625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576518,get4 s2576518 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576518 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c1708cb710bd 0xa2c14842878fae 0x1f5c3f9828705c2 0x199c04880390f72) (w 0x13b42a742878fae 0x203414388f68523 0x217c5bf8db2850f 0x17bc27484ed085a)) (q (w 0x2de42558521183a 0x5642a9847d096e 0x209442e85bd1ad6 0xb4c333854f90b2) (w 0xa1c47b82d90e8a 0x1ee43eb87f3101a 0x101a143c0910072 0x16863e18407860e))) (q (q (w 0x16846b585530da9 0x75c2de899109d2 0x154c6b5461d90be 0x16f427485a11b66) (w 0xd5c5418b6e8b43 0x128c309462986a6 0x98c76583070a42 0x16b4314808d183a)) (q (w 0xaec3378a350b42 0x1674412885d048a 0xa4442f81d70b7a 0xe43dc87f30122) (w 0x1b7431783768cdf 0x19bc4c8861d0b42 0x1f5c148885f03ae 0xe43dc8091050e)))) (q (q (q (w 0x1f5c33388f70fe6 0x19be046826286ef 0x15d44c885ad0332 0x11428183ca8d3f) (w 0x170c309450383e2 0xedc2d0869e8da7 0x16f46b5815910be 0xe43dc87f30522)) (q (w 0x2442ce837705a6 0x18722d0c8f7050e 0x18763338245051e 0x1b7433182e10a51) (w 0x2443eb86670b42 0x1fcc01c87b911ee 0x3bc07686228a53 0x62c326867505e2))) (q (q (w 0x3ec5d9876681db 0x3b416e87450a32 0xb0429481a50346 0x18bc0fc820b0c3a) (w 0xedc36e81d70aea 0x35ac0ac85a110be 0x167433382e10b7a 0x1e3442d882311ee)) (q (w 0xe43dc87d70fe6 0xa1c18d80910bf6 0x392a076c37705a6 0x170c79740ef8aba) (w 0x1d9a0d1c58309da 0x12d43a241a59de2 0xa1e16982d902b2 0x1f5c15282650e41))))) (q (q (q (q (w 0x19b41ff4265901a 0x1f5c18f867905c2 0x2443f9828704ca 0x1ee440688f701da) (w 0x57c16f40398072 0x209442e82d90e8a 0xe433342658992 0x148c20340398fae)) (q (w 0x3b2c22484b102b2 0x244412885d12f6 0xe601c88f701da 0x2466b084ef0a21) (w 0xe63eb80390ccd 0xb7624180fb169d 0x26dc07981cf18b9 0x208c69c8cc90036))) (q (q (w 0xe40da87f30f1a 0xfa423c40f38b16 0x31644db801b08fa 0x241c15e81cf01c6) (w 0xa7c122825f0b56 0x25b407981450146 0x215c6f484cb1e3e 0x6d42418493091e)) (q (w 0x19e4456866b0bca 0x1e3442d88230642 0x21943f982db10b2 0x120c2f2401b8072) (w 0x162c70680f390ae 0x21943f982db10b2 0x3ca00dc01b0ece 0x1fc43040f3899a)))) (q (q (q (w 0x208c57e8b4b10be 0x217a03fc7f310b6 0x1fc3dc42f198aa 0xc8433c870b0036) (w 0x21643f9886705b6 0xf040eb838480ff 0x1a4400e801f0436 0x3c7c4b680f718b2)) (q (w 0x132c4218143028a 0x120c249848f10ae 0x231c34b807f0bca 0x208c1908679115a) (w 0xb6c42c878d10b6 0x6c3dc88650fe6 0x2bf4178401f90ce 0x6c3dc87f305b6))) (q (q (w 0x216400f876701e6 0x21943f9886705b6 0x7e2ea88628037 0x34e200dc8650036) (w 0x11c4db407f89da 0x4242d58479009a 0x3a8405e8ca31a72 0x1d1426581b5195e)) (q (w 0x11f4241849710ae 0x20946f486190bca 0xacc39087f305b6 0x3de42c803910ca) (w 0x28c178cc9b0539 0x22b4463831f828a 0x3dc3dc83779e3a 0x6c3f988670ece)))))) (q (q (q (q (q (w 0x56c48d40f78072 0x125c42b87450202 0x216414285e50906 0x3cc01c87f305b6) (w 0x219c16d885901ee 0x6c15987210fe6 0x1754432401b90ca 0x6e00d80f390c6)) (q (w 0x3de07d894b05b9 0xfa60ff820b0a99 0xb6c1ffc6170645 0x166c2b68bd0891f) (w 0x231c17844938b32 0xc8c48986790146 0x14a6247885e8a33 0x15642b6c1d70575))) (q (q (w 0x100c27b818904de 0x258c3028603075e 0x2ffc33c867b0cd6 0x62624182db0646) (w 0xafc15d807704d9 0x15ec29487b880ef 0x133c30d426d8b02 0x19ec4b1824a84df)) (q (w 0x1fcc43382db0646 0x6e794858f0036 0x328a1d7c0a31225 0x32bc14b8dd11b06) (w 0x6c40644f7836a 0x22ec5b082bc8037 0xc8c33c88ad0cd6 0x102c59f452981f6)))) (q (q (q (w 0x17142d8829908be 0x94c75045a184a6 0x188e6e88d848c3b 0x3af46a3878f0352) (w 0x1936412861b0c3a 0x7a336cf2b1ba9 0x193643280390c9a 0x2f7a33ac01b10c2)) (q (w 0x1a464308ebd134a 0x1a4441284f70071 0x340a33ac01b0cea 0x19d2348c767099e) (w 0x2de233ac7b91e36 0x25ec765815906e2 0x1e3c1038e508d3f 0x66411d85988dab))) (q (q (w 0x6c2ae8213032a 0x94c5c547c18cea 0x157470980ee9187 0x241e28f890a91d3) (w 0x3bc10988e90daa 0x3ca400d86750f82 0x68e2b181a28dab 0x1fcc0eb82d31415)) (q (w 0xc942f584d68f83 0x1b7436d86810d7e 0x184c2a9847d1b66 0x230c27487c10c22) (w 0x1f0601c87f30b8a 0x19e43858a011b65 0xeac2ad48c38646 0x19745218db30a72))))) (q (q (q (q (w 0xb5c31386e3042e 0x6bc28784e91186 0x1f043c781bd0a3e 0x21643c6885b1e32) (w 0x1fcc0eb88650bf6 0x1da1d5c58f0072 0x315433c82b10cd6 0x1d1203bc1d70646)) (q (w 0xb4c16c86151e16 0xeac0fc856b00ee 0x209442e885b0b3e 0x1fcc4328039050a) (w 0xeae42f8865003e 0x31542ab85e90b21 0x19f42ea89df00ee 0x2b5c30a40778646))) (q (q (w 0x36cc19285530bd6 0x231c52186bf0cf2 0x5fc10b865d0cc2 0x167c0eb86270d96) (w 0x156e30b83248aaf 0xb5c16985570562 0x2194430807705aa 0x1e343f98039050a)) (q (w 0x217c1d5801f10b6 0x216440688650daa 0x1fca1d5c6750036 0x2c5a1ffc85f07fe) (w 0x2c143c785578ad6 0xb643a2854f09de 0x2f7c5e383ff05a6 0x3ca401c87f30a36)))) (q (q (q (w 0x19d4406801b0756 0x148422685f68757 0x153e47d87f287ff 0x21641d5857d0d51) (w 0x131479387668757 0x22b43f9861b0992 0x219c1d58a190cf2 0x3d0a2f4c80d0fe6)) (q (w 0x3c7230bc4c9098a 0x12340934675915a 0x1b2e5a28f1c824f 0x153a29ac53510ad) (w 0x3bec5dc454f8cc6 0x2a1c30a85c90aa6 0x3bcc3b346d5893e 0x14d43f9426584ca))) (q (q (w 0x13243b3880d140e 0x14d630d83ab098a 0x131c421864d14e5 0x193630d85e90756) (w 0x68a371c37b1481 0x197c371885f1936 0x218c31f86431486 0x19343dc85d50286)) (q (w 0x1d1425a86150aa6 0x14d416982d91c4a 0x2034412885d10ca 0x13243b386170bd2) (w 0x131442b84c71086 0x19363f983ab0c36 0xe23e0c1a91ba9 0x12d430a8f170cda))))))) (q (q (q (q (q (q (w 0xa1c71287450b96 0x1fcc29a82d305b2 0x186c2f4880d0072 0x375229ac64d0756) (w 0xa1c71281a10b96 0xe4191821905a6 0x19e4321865f101a 0x13243b38143115a)) (q (w 0x19343f983ab0c2e 0x186c29a87b90bd2 0x17a651984e08a6b 0x9b6433826d1019) (w 0x3d7230bc58d1eb9 0x23ec42f864d8b0a 0x19e446386170f72 0x219c13688611432))) (q (q (w 0x9b629a880d0fe6 0x154c371854f0db9 0xb643a284b50c2a 0x1624421807705a6) (w 0x162c3dc858310be 0x216c432857d10c2 0xeac4068039050a 0x1fcc42b826d0a6a)) (q (w 0x185e76686dc8a9f 0x282a336c57d0a69 0x193442f81d704ca 0x162c3dc866d10c2) (w 0xeac40687f30a9e 0x156a132c8570a6a 0xb5430a85530c3e 0x75c03b82d305ae)))) (q (q (q (w 0x15f4430864d10be 0x1e3442d858b0f72 0x14d401c82850fe6 0x9b41d58265093e) (w 0x14d203bc80d10ca 0x160c29a454f8b16 0xa1c52186d48ab7 0x23ec505865d05a6)) (q (w 0x1ee42ad885f03ae 0xeac40687f30a9e 0x99413685350c32 0x285c15f407780ee) (w 0xc52132c1d711f6 0x120c61b426d8136 0xeae677880a850f 0x229a29ac4331acd))) (q (q (w 0x9742a7c5d70bb6 0x23d430fc2990ab7 0x29f2326c1730296 0x120c43a466d85a6) (w 0xbfc63346d59156 0x132c42947b985f6 0x120c461c3d910ea 0x2eb445686b909ae)) (q (w 0x23a645587e70eea 0x2eb448dc4831511 0x252e6a78136928b 0x22b435f8bad1b6d) (w 0x203a4b6c6790cfe 0x25b4515875f128a 0x25b62658c3a928b 0x19e44568bad1b29))))) (q (q (q (q (w 0x25f45158d3292fb 0x2d4a4a2c9450996 0x20743f48777054e 0xa841518b9092fb) (w 0x2dc460891307be 0x1e9440d88ab0eea 0x10bc4b0883b1122 0x25b43ec49f78866)) (q (w 0x3d405a89fc93f3 0x50c0a282b101f2 0xb9c34088db064a 0x135c53e86c305d6) (w 0x1f3c3ad89f90906 0x25143ee877b0fa2 0x56c4fb88e912fa 0x77472c40f58c9a))) (q (q (w 0x3b040d9811d1cee 0x38c0518299053a 0x4764ed8143028a 0x166c0d98d8b1d3d) (w 0x21c443687930b32 0x1ae426b83e30906 0x276c2dd811d115a 0xb3c7a0829c8b77)) (q (w 0x51416980e30146 0x198c46d83230286 0x132c69948e98d02 0x16ec4748380928b) (w 0x21d424184d70d86 0x359a2ddc77509a2 0x206c2dd897d8996 0x6cc31145bb8bae)))) (q (q (q (w 0x16ec4a749f7801a 0x24b410e8e768b77 0x8cc72c8d2f052e 0x120c438886d045e) (w 0x27e615b84d707c6 0x3b224fec1e91769 0x8bc11981e90592 0xf64265884f0f16)) (q (w 0x238c4ed83e313f2 0x27f408e8e748593 0x1d7c5cc8ec0823b 0xbec10383231a56) (w 0x1a0446d811d05a6 0x3b0208ec2c90d86 0x27f473b82d3075e 0x1ddc164c1e9020e))) (q (q (w 0x47449c881d112e 0x21d208ec9db11c6 0x27fe24189f98bae 0x280611d81ff1ced) (w 0x132c501c5d710a5 0x1b0c26b83d913fe 0x4744ba838111d2 0x206a08ec94f0b76)) (q (w 0x47608e85bb8bae 0x7a4507c1071ced 0x27dc31186df0352 0x176c13a4a17907a) (w 0x228c1ef85990aa6 0x20ec43a848307c6 0x25f438484331122 0x293c50b838111d2)))))) (q (q (q (q (q (w 0x1b7a50bc4330eea 0xb264ed88e30592 0x229c50083eb1625 0xad2519ce7f1582) (w 0x6f433c832518b6 0x41c0588a01115a 0x19a451986df0066 0x27fc1ef864f0d1e)) (q (w 0x276c14280c910ea 0x1acc3d288911076 0xb241c088e90e12 0x285c4be80b19036) (w 0x293c40d88ab0eea 0x276c08e8433085e 0x3d6326815b01ea 0x22920dec3d91d91))) (q (q (w 0x80c09b42c987c6 0x135a326c2ff1cee 0x80418c45358a6a 0x86a327c2cd05a2) (w 0x73c10dc14511d6 0xa6416881a10146 0x81416746df852e 0x273a4ffc20d11d7)) (q (w 0x261c0518a018342 0x2b044ed8299052e 0xb3417d82ff1dd2 0x3d44b34a3385a2) (w 0x259e5a7888081eb 0x258c4f188690b72 0x5043cb863f022e 0x221414c80a3017a)))) (q (q (q (w 0x29f22dcc9db01c6 0x258c37a4a3f885a 0x1bd645686b90c7e 0x11e2520ca0b0701) (w 0x132c50a4a6387f2 0x10bc1ef868e94f3 0x2c4e78f84d695af 0x10bc78f8f210d1d)) (q (w 0x135c2138ae6967f 0x10845aa4abb9576 0x120c573cabb083a 0x2d16071810b19d2) (w 0x28fe6338a3f15fd 0x30fa5a4c2d305fe 0x144a5a9c5f70a36 0x1df429183690362))) (q (q (w 0x4dc101803f18ce 0x2d241678b5301ae 0x6c6241825704c2 0x6c416682fb1691) (w 0x56c2688ce90906 0x25b62ef896c8363 0x1d6c3f28b450362 0x56c07a85df0bb6)) (q (w 0xbbe73182ee8363 0x25725a2c4cb1a85 0x3c9436041b18362 0x276c12e8b538bb6) (w 0x61c5488b5296c3 0xa6414b80bd1866 0x2d864ed810716c2 0x396251ec05f1479))))) (q (q (q (q (w 0x35c14e81c90c9a 0x275c2f985f101aa 0x2b04326800a96ff 0x2e2e01f81369707) (w 0x120c3014b91859e 0x7241d7829c9767 0x2e4416982ff1cb2 0x2742fb8b83030a)) (q (w 0x2dfc7478a81069e 0x276c4eb825d049e 0x7240088d1e875f 0xbfc06a80bd0bee) (w 0xb3414c829705f6 0x275c5b083af05a2 0xebe0d880f513b6 0x41c35b8e7f16a5))) (q (q (w 0x9746d44b6193b6 0x7242fb4b7f82b6 0xbec17f80d51a4e 0x2dfc1668299052e) (w 0x6c40ad83af16c2 0x13b430741b181ea 0x177c2ed87e4875f 0x2dfe176874296c3)) (q (w 0x2cfa5c1c14702e5 0x17fc17584f50c4e 0x16dc31f89630dea 0x1ae426b842d0be6) (w 0x29ac0a24b3f915a 0x16a42d58756976b 0x2f4609d81729773 0x10b45cf4beb8362)))) (q (q (q (w 0x2fe62f885f70b6e 0x2ffe39984cd0e8d 0x1d6a604cd51092e 0x2fae5f585df1a9a) (w 0x2dce106820716e5 0x2f443bb84cf1a85 0xa6406a8c0297a3 0x2282609c25d0c9e)) (q (w 0x133c0b94c379672 0x31561768df2987f 0x30242ed83e3186d 0x30fc62a81730276) (w 0x2fac5e88b831826 0x34ca0d8c0f50362 0x6c44a94b83899e 0x2f4612e898c92a7))) (q (q (w 0x41c55a864d1a55 0x17dc2f987830392 0xa5c06a80d1017a 0x2f444ed88130532) (w 0x6c44a980f502e6 0x8aa068c1b11706 0x177c3ed41b180ca 0x22024a9c0d10c9b)) (q (w 0x2fae12e8bd18bb6 0xa6408380bd0f2d 0x1dac5f589db1466 0x28ce4a980d102b6) (w 0x5cc0a38c1317a1 0x3444a980f51466 0x10744cb8b7081a3 0x325c55d80f58c7e)))))))) (q (q (q (q (q (q (q (w 0x177c674873901d6 0x59c4b689e312ba 0x24942d3850e92a7 0x304e6ed88cc9467) (w 0x254e0b089531b4d 0x325a61bc3eb114d 0x1f6461fc4d71192 0x325a4b0c9610e72)) (q (w 0x125c6a14c5591b6 0x1f8a62dc5351be6 0x8e46cc4c5d8a36 0x348e24b8df29a3f) (w 0x351e72285271cb1 0x176c4394d4f8bee 0x35862ed88a09aa3 0x135c1f1842d1a9e))) (q (q (w 0x35826c1c25d13ae 0x17dc6a38d8587c6 0x29c26a3c25d13ae 0x39646d2cc1f03fe) (w 0x2a0414e85f10392 0x236c6168d4701aa 0x9741278d830d86 0x2ad40084d4793ae)) (q (w 0xb34179819e956b 0x72455a81190302 0x35405e85f70be6 0x59c14c829712fe) (w 0x360e4eb89db02c2 0x360a6dbc5db1151 0x254c0b389e31a8e 0x28542168d4e9a8f)))) (q (q (q (w 0x72414e4d4f89ae 0x16dc2f985f101aa 0x2b0475382d30c06 0x276c0b08da51cb2) (w 0x236c4b18c2d13ae 0x275c6a786c30d76 0x132c0b38d230996 0x2d4a616c4cb1a86)) (q (w 0x17cc32281c9156a 0xa5c4bf80d50bee 0x276c6a38c2d0532 0x30b6068895313ae) (w 0x21d407580f50281 0x395a07ac4330ea6 0x2ea2691cf4f1c9e 0x3d614c80a301ea))) (q (q (w 0x316a6a3c55b13c6 0x353e14c80a31196 0x10cc545c0eb1515 0x351c3aa88ab10ee) (w 0x28c6a784cb13c6 0x59c616855b0532 0x304a616c0d112a6 0x2f46254c13849e)) (q (w 0x304c14c82cd0596 0x30b44bc87630656 0x3444a989db02c2 0xf8c21988a2985b) (w 0x146c5194c4b89ae 0x351e616864c9467 0x17dc2f981c91569 0x261e36f8986956b))))) (q (q (q (q (w 0x260c16985b905a2 0x276c14c80bd0f2e 0x2f43cb8ab51106 0xa6414b897f01aa) (w 0x1dac6a389db17d6 0x59c0b08c2d10f6 0x2ab40a240d181a2 0x85c32f86430d7a)) (q (w 0x73c0ee83810b73 0x30b60e785b8956b 0xda46a3c5230a25 0x25b43be84d1036e) (w 0x30b41c081e90bbe 0x275c12b82610f0a 0xb3c23e8b61156a 0x3440b9812d0256))) (q (q (w 0xf7c38e4ab591ea 0x10cc2658874985b 0x369a709c4d70a6a 0x133425f4ab5956a) (w 0x4ac1664e2582b6 0x39460b98e4b825a 0x2ad60688e25156a 0x398e36186811455)) (q (w 0x2d4a73ac4171d1d 0xa740e48e5903c6 0x330c2f985f101aa 0x39d412d825d0bc6) (w 0x4ac09682cf156a 0x10cc08e412d81a2 0x1b0c26585349d3f 0x293c50b88e90162)))) (q (q (q (w 0x22aa058c433085e 0x4b42ad4a179d3e 0x3447128173156a 0x4b60688e251ca2) (w 0x17cc4eb80d51d45 0x118c6d28e750ab6 0x254c0688167097e 0x2fbc2f94a4f825a)) (q (w 0x25e46a78645156b 0xa6414b82cd01aa 0x132c2318da5149e 0x4b40b38953097e) (w 0x1f6a096c0d11c4a 0x4b44a9c5df17d6 0x293e0688e251ca2 0x19344ed8ac1130d))) (q (q (w 0xb3417982f51dd2 0x12fc231895305a2 0x4b43b58a4f02ce 0x2852068c0d11c4a) (w 0x177c3f1412d8a4e 0x113a527c3e3130f 0x17cc2f8841106e2 0x38962ef8c3a9a9f)) (q (w 0x39460688175099e 0x1c5274fc92510e1 0x1c62624ca1d1892 0x1c3a154ca1d0552) (w 0x3a3a056cef1015a 0x146c49285f70826 0x3a9e0558ba8943b 0x133c43987730906)))))) (q (q (q (q (q (w 0x2282766c5db0996 0x214412e83d7143a 0x9742ed88a91d9a 0x9742ed8dc90e5a) (w 0x9742a780d11ca2 0x44762472d9ca2 0x5641334dc9833e 0xc0c081812b17c6)) (q (w 0x4dc2b180589ca3 0x814007809503e6 0x1660ac861504ce 0x344216897b16c1) (w 0x16f460e4ec58c32 0x56465e8d6a9d9b 0x27942428a88997b 0x73c23e85b893cb))) (q (q (w 0xc0c72882cf02b2 0x3ac55d45b98702 0x1d6c2dc8739090a 0x3b142ef8b6119d2) (w 0x186406884cf0996 0x344a845b98c9a 0x17dc295835d01ba 0x22fc1e540dd899e)) (q (w 0x3745eb800d067a 0x7cc6e485630a86 0x184c09482050b92 0x260c4b78be30c2a) (w 0xc0c72582cd0596 0x4408c40dd899e 0x3740b94129802a 0x186406884cf0b72)))) (q (q (q (w 0x78c5828dc881bb 0x41c5db82cf09de 0x276c4eb861916a6 0x3742dcc24f04ba) (w 0x22fe30c80d10606 0x17dc10281c9033d 0x3545f186150306 0x2c6c72582cb1306)) (q (w 0xc0c45f8299052e 0x3744ed861901a2 0x1594733854c81bb 0x133c265861903ca) (w 0x133c06e8172917f 0x260c180801081bb 0xc0417e8ee892a3 0x28cc0e38bc89577))) (q (q (w 0x17dc13d8a810b4e 0x186421f89a5124a 0x218221fc3e310c2 0x10fe21f83e3143a) (w 0x19e40a2828d0649 0x85c33088c70c5a 0x1f5c72882cf039e 0x3d7c4f84a1d8606)) (q (w 0x93c1ff8b790c2a 0xe0421f8303143a 0x1e3a21fc82510ba 0x11142918cbd0602) (w 0x199c12b897b1d96 0x5ca50ec7d70996 0x20342678767087e 0x335a21fc0dd10b2))))) (q (q (q (q (w 0xda432185130cbe 0x40c0e781830286 0xb34165898301c6 0x21844d28b3905a6) (w 0x1d9c412861907c6 0x132c42b8483099e 0x133c406885902e6 0x10fc06e838110ce)) (q (w 0x16c475f8c72976f 0x199c17085bd12f6 0x2542170c7d70996 0x24843db85f70392) (w 0xa6414b8b1b01aa 0x10fc5db82e113b6 0x23d406ec0dd10ba 0xab4174818a887f))) (q (q (w 0xab619283230562 0x2ede451855d1139 0x10fa66bcac10015 0x394a21fc0dd0ab6) (w 0xc0445f4e518602 0x15047a7854e917f 0x1854081820503e6 0xc0c16682cb1306)) (q (w 0x12145454e539c96 0x10fc72981729517 0x34406e84cf0996 0x18b464b443f8c32) (w 0x3e421c8c2c9ca7 0x22b435f814309ae 0x19e433f80b3015e 0x256c616ca2b1182)))) (q (q (q (w 0x1e3442d88230fae 0x219c2418865101a 0x7e12e801e9d7f 0xb4c32d8c430595) (w 0x135c00f85e50bd6 0x219c24188e90d86 0x21944068ebf003f 0x50c07c871c8bcb)) (q (w 0x11fc05980af115a 0x30b446086790902 0x1e3442d88231456 0x256c3b3880d10b2) (w 0x132c42b88650fae 0x2be26780dd087e 0x24847288f0d19ad 0x260c30a86130206))) (q (q (w 0x218c12e8e4b059a 0x21740b983030baa 0x1d9c2f28865104a 0x10fc42c84cb10ae) (w 0x2bc267838101ba 0x2f8c02c82cc815f 0x31a425583030216 0xb4c0ac405982e6)) (q (w 0x208434084a30646 0x11342c883d70dde 0x13f42f8897b0a2e 0xb3a059c5bd0aa6) (w 0xc041028aa108c6 0x6641028be481bb 0x3c0f98c90887f 0x10fc6b785cb04ce))))))) (q (q (q (q (q (q (w 0x16b41a18bd6887f 0x17963d182ca8903 0x17ae2de8f3d14a5 0x152a32dc88f1df1) (w 0x1c7630c8e571b92 0x13423d1c301177d 0x186406880af00b2 0x23ae18088ea80b3)) (q (w 0x13f412b8f6b0f09 0x2f5c3db826692b7 0x7cc2b48013001e 0x23ac27e82cf087e) (w 0x5c6fa8a14887f 0x13f417e82670f0a 0x10fc2ae8a1484cf 0x23ac4ad88eb04ce))) (q (q (w 0x7fc2cc8a1484cf 0x10fe30c8301059e 0x11f469985df147d 0x364c6b58a5305a6) (w 0x99e133843f16c2 0xb4c0e78a411a65 0x2bc13382cd05a2 0x1640a3861901a2)) (q (w 0x99e1698f3480b3 0x124a02cc0590c99 0xb3c60d81ff0b92 0x393221fc6190602) (w 0x118e23184938602 0x398c29a84851be5 0xf643ea8853108a 0x13440ad898b1a66)))) (q (q (q (w 0x7ca29ac059015e 0x23ac23c804d0a86 0x184c166861509e2 0x31a425583030216) (w 0x14d426684f182e6 0x16630c80d100b2 0x11e40268543171d 0x184c0ac8615148a)) (q (w 0x31a425583030216 0x18641cc854c8a6b 0x262e0c0829692b7 0x5ca515c00b0022) (w 0x34405784d10a6a 0x14d602c89db0c32 0x28fe0e381c91ab1 0x10fc50a4a418c32))) (q (q (w 0x18542e484bd069a 0x290472c88eb1206 0x1e121a6c9d7059e 0x18641a68301147e) (w 0xa745f5824f13ae 0x13340a3814b0532 0x344057853502b6 0x3a1a1a6c0590c32)) (q (w 0xb343c2825d11d6 0x12f44a6453592de 0x14d2475c35906b6 0x52c30f45358602) (w 0xd3402c80af09a2 0x3441a684f080b3 0x16602c84cd0c32 0xe4a1a6c1930a69))))) (q (q (q (q (w 0x202a1c9c2cf03de 0x177442844f194aa 0x120c43845358faa 0xbb437a461f914a) (w 0x29066da8776947f 0x19e446382930431 0x22925c7c3251182 0x21c25dfc74f05da)) (q (w 0x8625f2c74f01d6 0x198c46d83250512 0xa9c61642898d02 0x238647086789837) (w 0xb42616cdf7192d 0xc92094cdc90252 0x124434748e191c2 0x235c14e4491892a))) (q (q (w 0x2bc7a644958d86 0x38c60b405980b2 0x235e16d8cf0815f 0x310e3fa87d910ee) (w 0x229444488350311 0x235c3fb41898ffe 0x2b9a46bc8850fb6 0x177c3e64c6981f6)) (q (w 0x31a4241895c9923 0x310c46b8cd79922 0x33a246bc4cb00b2 0x3bf43f04c438996) (w 0x32442ef8b610522 0x33c603b83811886 0x369c02c807711ae 0x235e267805900ee)))) (q (q (q (w 0x1cec3ff82ed1671 0x31a46744d59900a 0x38943264da79922 0x19326fac0771b6b) (w 0x37ca6fbc4d112da 0x235c6fa4df385b2 0x23d403b48d780b2 0x21d415388c09beb)) (q (w 0x24f623f893c9c97 0x255402c88d71be9 0xb9c0df8b3e91af 0x244c4608145139e) (w 0x28c24a8aac967f 0x307224ac483167e 0x3b2c06a844517fa 0x125440285bd12f6))) (q (q (w 0x1fd43ae85db1002 0x1dfc03b84cb099e 0x235c1c08d1b0fda 0x3ac5734b3f80b2) (w 0x25926fac73b1a37 0x86417282e9037e 0x198433f8323064a 0x125c1eb8d589cc7)) (q (w 0x2f5a6acc73b100a 0x227c4628bcf067a 0x6244ce8b4109da 0x227c2ed83e31152) (w 0x146416d88771dfa 0x132c4eb85e30702 0x11141a18c1c8313 0x275c4bd85bd0d3e)))))) (q (q (q (q (q (w 0x18542ae88a0933b 0x31a444d847d07c6 0xb4c2ed899d10e6 0x5cc0c4813b0a32) (w 0x235c02c80770702 0x226e265813b167e 0x1bd412288ef156d 0x146416d8d42979f)) (q (w 0x5646a24ebf8702 0x12ac28c85db05a6 0x4ec26881731d8b 0x2cfc44d8ebf0702) (w 0x226e02c807711ae 0x16f422f84a70901 0xb4c4de815912f6 0x12064eb85190bb6))) (q (q (w 0x1dcc1b3848f0edd 0x133c75fc7770bb6 0x18546738b789de7 0x1dc46d183110ad6) (w 0x1d8c4eb817307c6 0x3822673cef3099e 0x19ec2f989630b6e 0x26ec53e8323085a)) (q (w 0x1334268815b13c6 0xc447264e099d7e 0x12ac1f187711b46 0x1d426d1c4d102e6) (w 0x3c43a14e4d8bb6 0x37cc4a34ebf908a 0x52c14e81a11be7 0x339c7048da302b6)))) (q (q (q (w 0x1dc46b8b3f1136 0x14a244dc0590702 0x1a7c4404b3f85b6 0x5cc28c85db05a6) (w 0x221409d882d13ae 0x235c03b838106ee 0x339e02c889b0fee 0x3c40d082450441)) (q (w 0x21a414e829905b2 0x56c266814b0e92 0x226c3fb8ce70ed6 0x226e46b80590702) (w 0x235e44d805912e5 0xc9426b82b11279 0x22b433c86b907be 0x22ac43b843311e2))) (q (q (w 0xb5c41f88950f52 0x2c4a16ac2db05aa 0x209c43b8c590866 0x50c43a886b0f22) (w 0x19fc45686bf11e2 0x244c19180b50cf2 0x6bc6ea42d585aa 0x175c77e8bb685af)) (q (w 0x179c16983e30c2a 0x24f64fc8c6908fa 0x1dc1c088d705aa 0x25a4265889b00b2) (w 0x28c5d448d79136 0x684313829d0922 0x86417282e90562 0x359a158c323064a))))) (q (q (q (q (w 0x175c44e4ba98bae 0x235c5d4807698b3 0x1d4a46bc0591136 0x3bc4264ce78bae) (w 0x235c4b44da3909e 0x133c4ba48d79136 0x3bce46b889b1c13 0x13343a18baf1089)) (q (w 0x1d943f8843302b6 0x235c77983d910a6 0x25a402c80771136 0x3545a0415b9136) (w 0x684110489b8532 0x1452110c29d01e2 0x6842768c4d0786 0x85c10c898d039e))) (q (q (w 0x197c30c88fb102a 0x132c40788f10c86 0x56c3f583811a6a 0x2e0c3af405980b2) (w 0x1660ad881100b2 0x1bac52982d70e39 0xbc20adc55d17e6 0x22da46bc6430cbe)) (q (w 0x260c0c34ef385b2 0x3be612e8e7f1e9e 0x9c414587dd12c9 0xc8c0bc81bf03f6) (w 0x19e410c8217064a 0x178c32188ad0cbe 0x215c05b87d882f3 0x267458987e892cb)))) (q (q (q (w 0x19845b084210d7e 0x38c16781cf042e 0x1d407c86250fba 0x1dec0a18965016a) (w 0x5e40a280b70fa2 0x30f45a44b138192 0x259405b8b1305f6 0x2c4e0648179028a)) (q (w 0x92a5a4c28d11c1 0xb4c181886707c6 0x1f5c14487091692 0x3240bc81451626) (w 0x3be46a841798702 0x2d4a125c85713b6 0x16e64ed85b91306 0x135c579c9a515e5))) (q (q (w 0x24fa589c48307c6 0x2de45f186151ebe 0x20941ff8b1310ce 0xb4c77c824b0b72) (w 0x276c47486c30a32 0xe0402c817913ae 0x259472541798996 0x120c058424b8fb2)) (q (w 0x18644ed811d142e 0x153a058c9f90276 0x2c418189db1df2 0x3be2058c38111ee) (w 0x1754181886313b6 0x2c442b8865003e 0x132c0bc838111ee 0x97416985b8803f))))))))) (q (q (q (q (q (q (q (q (w 0x42c42186df0a32 0x210c4b68a030702 0x7e09d801f09a2 0x1edc2f985c90141) (w 0x1ce44568c968163 0x230419280b70cf2 0x1a3421784d6823b 0x189c0c583df0922)) (q (w 0x5e617282e90546 0xa2448988c10d86 0x209c3a387d912ca 0x398a144c86b0f22) (w 0x1dec39c82e59ca6 0x32414485df0fba 0x132c2f1801f0702 0x219c50e82e08513))) (q (q (w 0x22b433c832305da 0xa2442b8745192e 0x5e2144c01f0996 0x22b448988c10d72) (w 0x1d0c3ea8bad016e 0x210c40f87891092 0x1ce4242896082f3 0x27943138ad685c3)) (q (w 0x22443d2875305d2 0xa8c15089131076 0x47608e80b7054e 0x21943a284851835) (w 0x474411885b0f1a 0x132c144824b05c2 0xc208ec01f02f2 0x2d400286330386)))) (q (q (q (w 0x51447080e501ce 0x146431682d30286 0x209c3a380059cc6 0xa14064886b0f22) (w 0xc62f183810996 0x1e843a8888d05c9 0x14641698ef90bb6 0x132c14280c90062)) (q (w 0xc64ed85e30702 0x28fc21680b110cd 0x1d142428c9709ae 0x1b0c265803110ae) (w 0xac2018c38111d2 0x190c456865f0cf2 0x384c21984911852 0x209c3a388750163))) (q (q (w 0x3961c0886b0f22 0x10cc44887a51cc5 0x121464b84d70c5a 0xa1406480e519ce) (w 0xe0447486c30996 0x19e434682ac81cb 0x135c456843907be 0x21943a28485192e)) (q (w 0x208c42d878d10ae 0x23a4361803101ca 0x12018c4cb0702 0x210c14280c90bc6) (w 0xe044248789103e 0x140588852800b 0x1d0c22888e90d86 0x210c40f87891092))))) (q (q (q (q (w 0x7c08e803109a2 0x161c0813b00b2 0x7e1a1833d0a19 0x32f2018c2570bc9) (w 0x2a02058c97b088a 0x24942fb844d15b6 0x3d3a072c51b0c32 0x47673f80e7830e)) (q (w 0x346c3a8417984ba 0x78c16741c390e6 0xa260838f2c8497 0xa8600380090231) (w 0x18644ff81e50a95 0x4472c8eb88547 0x4a63c28128854f 0xab608b81150f15))) (q (q (w 0x12158c2ff0495 0x9ec3c2400587b2 0xba6176851885c3 0x48221cc2d30a31) (w 0x482226c0070012 0x310a248c0150022 0x395c76d45b999ae 0x16e403b46338c32)) (q (w 0x177c3ea47a5800a 0x1403b87a511c3 0x4ec6788df68f4b 0x1e963d2800500ee) (w 0x23a65eb8bd906b9 0x9b609a826d0261 0x4ec3d283bf1bed 0x3823d2c00500ee)))) (q (q (q (w 0x275c5eb88e9013a 0xef46428468927f 0x201424a87f492c3 0xe040c4877f0fda) (w 0x1e9400280770996 0xb6c28c83808313 0x36224ac8550fe2 0x62424a496d8136)) (q (w 0xd720c4c7a5000a 0x2f5c2f985c907fe 0x12e466d449593ae 0x3bf441949e58622) (w 0xcfc52687810f26 0xd0c0068013002e 0x279424a4a178c32 0x25ec0e48dd4943b))) (q (q (w 0x3dac16b4a3f8bee 0x132c4eb849115af 0xc3c6ec44918276 0x2c0c04b138136) (w 0x25ec51f8dd50022 0x1e145154a3f93ae 0x9a40e48eca9457 0x4c40698299053a)) (q (w 0x28ac56080cf00a6 0x4c625c89d7147e 0x4c404a80b901b1 0x12e458984910263) (w 0x132c50b8a1d092a 0x3b1426844918702 0x4ec02c81890922 0x1e9400280770702)))))) (q (q (q (q (q (w 0x63c05e88d68313 0x38c08481050286 0xefc49f8a148923 0x10e621c838091af) (w 0x124425480550269 0x15621c838111ae 0x5c3c083771271 0x1541bbc00d0026)) (q (w 0xddc1c040558702 0x2b044b6800a86ef 0xddc46b4439817a 0x235e0c2898a8923) (w 0x28aa082c109020a 0x4cc04d8095019e 0x9b4029851905a6 0x4141c084910952))) (q (q (w 0xddc4eb80550872 0x414589813080a7 0x275c50e84950872 0x9144c840558956) (w 0x18fc49982c116a6 0x11e40eb80e30286 0xcfc52687810032 0x341a08013002e)) (q (w 0x14c25580550686 0x1e940c483bf09a2 0xe0409d80590c32 0x1cea029c00500ee) (w 0x146204ac80505d2 0x2561c080951376 0x1fe43fa82e50e75 0x2c472641058efe)))) (q (q (q (w 0x31a2084c2d305b2 0x42428c4131890a 0x178c1c080c9020a 0x38ea082c4cb050a) (w 0x12041c041098c32 0x9b60098e428313 0x254082818909a1 0x1dc09d80530f4a)) (q (w 0x120c6344053800a 0x41643a88ab012b 0x62626582d512e5 0x25ca16aca211139) (w 0xe042658189127a 0x2ea4002805300ee 0x16002807700a6 0x273a01bc0370705))) (q (q (w 0x2e3c029c28b051a 0xb9628f859a8313 0x2aca174c3d71141 0x1e5a1bbc335066e) (w 0x2204792825d1306 0x33d21c1c9db0bb6 0xb4c1c18439800a 0x244a240c00510b2)) (q (w 0x21645f5849191de 0x120621c80050902 0xb2c4c18b1b0305 0x132c36c88688953) (w 0x37540d78ee88db3 0x125425c86131e1e 0x20b443d8a1d0d3e 0x1fdc36c888512d2))))) (q (q (q (q (w 0x1e9621c80050902 0x24f614c80b91e9d 0x25a426580b117a1 0x21643d286d9110a) (w 0x1b6600284810fee 0x1b6416985290871 0x12043fb84cb10d2 0x1544424439800a)) (q (w 0x146416c82db0e92 0x1344326882d12d2 0x12043fb813b0872 0x1641c0800510b2) (w 0x1565358142800b 0x1d6221cc9610269 0x133c3b444819586 0x133442245198996))) (q (q (w 0x2d0236cc5190eca 0x144ab475997aa 0x35342ef8f608f4b 0x324403b493f8f4a) (w 0x25b630c8c7c92c3 0x285e3ad84cd0fb1 0x184430985411c1d 0xba617488508a83)) (q (w 0x1dca51fc3d70ffd 0x1d8c2ed84a904ba 0x92c7514a6b8ece 0x275c4ed8b53021e) (w 0x34840c7424b8176 0x92c4128ea31e4a 0x29ac26680bb1df2 0x25d4125c9d713b6)))) (q (q (q (w 0x153e2a780f29587 0x92a589c0b90d6d 0x6e40c3424b800a 0x260c0868f4f1693) (w 0x133412e84c1059a 0x2b0c05d824b0a9e 0x2cf411f424b800a 0x27425d83b70076)) (q (w 0x3f4097813502a2 0x94c3c08a2b00a2 0xa6426687fb0e26 0x9b405d829d035e) (w 0x176c400403b9e4a 0x1dc02c8d590076 0x143ae84cf0fe2 0x92c4b9893f0496))) (q (q (w 0x2674058403b927e 0x9b64b985db1002 0x1d7426680770076 0xee002893f0496) (w 0x1e0407e8a2902a1 0x20042768f250e26 0x2ec30c85db1ab2 0x9b44b984cf0fe2)) (q (w 0x1dc3ae84cd0076 0x164002893f0496 0x3f62ee8ddc8077 0x92e22d837d08b1) (w 0x23a42f9841b01b5 0xbec69340db97ae 0x1554427426d85fe 0x395c4b6437d909a))))))) (q (q (q (q (q (q (w 0x23a617d878e8977 0x12ea49fc2070df9 0x13342678dc90022 0x34142ef8d188977) (w 0x25764ae8866933b 0x257447b82d31671 0x33a44ae8483133a 0x1e9426684cf0076)) (q (w 0x2c00a86c68f4b 0x3dac3c746c78022 0x2d824cec5df0cce 0x26743eb8c671ed6) (w 0x258447b82fd0602 0x343a3d2c03b0f4a 0x1ba24b0c311061e 0x1dc42aa8a7d085a))) (q (q (w 0x6bc1368c091672 0x1dcc1b38bc50ede 0x1d9c3bb89750bb6 0x39343a2426d85a6) (w 0xa740d08946933b 0x120413680bb05a6 0x176c7b5877284db 0x251e3b389751a4e)) (q (w 0x133405d88eb1d45 0xbf41818301128e 0x1e9401d800504da 0x1e145b98a3e84db) (w 0xa7414c8dfb035e 0x133c05d89730fe2 0x1e9413687fb0eba 0x1b1201dc0050076)))) (q (q (q (w 0x9b6008800b002a 0x396072851b1c4d 0x1e9644f848310dd 0x384251fc2071c75) (w 0x2b0e30c854b0402 0x19be2d6866f0b5d 0x143259cc0f10ea5 0x2f2c28d8b4114f6)) (q (w 0x2d4e267861909de 0x24942fb8a7b1ed1 0x33125c7c51b1e4a 0x2eb61a18013067e) (w 0x177c5b08c5d1d95 0x16f44924bcb8b1e 0x2de40ad4bd196a6 0x2eb406d83511be6))) (q (q (w 0x275c14e81a117a2 0x133c15b8bcb0176 0x249206dc4cf142a 0x1864608415b8b82) (w 0x285c3ea8483188e 0x2d4a50bc5df12ba 0x2e3c05d84cf01ca 0x2ec14c84cf0c32)) (q (w 0xba626782e896a7 0x17c422285051839 0x17b406f4b8f8be6 0xba45c785a70a1a) (w 0x2d4c1ff8f2506d6 0x285c05d829d0532 0x133c2ed861901b6 0x133c6b340db899a))))) (q (q (q (q (w 0xadc03b80db0bae 0x16400284810076 0x94c50e894680b3 0x2e3c5d782970e66) (w 0x16f44ab87630ed2 0x36e4ba897b085a 0x36c26580b31819 0x1d8c2de89250ee2)) (q (w 0x2ce4ba83ff0eda 0x1dbc059848f0eed 0x176c02c877306ce 0xadc002848100ee) (w 0xec430a403b8076 0x16656180710a92 0x2ce28d86190eb1 0x289a06dc569162d))) (q (q (w 0xa745c785a70166 0x1f6c44080bb0532 0x20b44b485df0bb6 0x133c42384cd10b2) (w 0x1601d80050ed6 0x184201dc9e30c09 0x73c2a982cb0b4e 0x13a427785390a66)) (q (w 0x16630c805881bf 0x3522174cb1719dd 0x198410c44818c32 0xdd423e84788eb3) (w 0x31cc5a08628928f 0x26442d68c1d011a 0x144aa46298b7a 0x28762e085f0942f)))) (q (q (q (w 0x18525a9c3511849 0x18642a48ac308c2 0x2ebe767864288c3 0x33aa570c1d715c1) (w 0x13bc00288090166 0x2f460598cee9797 0x2f425f5c80909de 0xa6414e8b8f0b4e)) (q (w 0x202c40484d10176 0x1450b8bcb1022 0x2f465f5880a9797 0x68414c80a3139d) (w 0x249405985130b4e 0x20243d886190a36 0x2ce002875f142e 0x133475d8bd10756))) (q (q (w 0x3c941ff88111796 0xba25e5c005142e 0x202c40484950ac6 0xba407283aa85d3) (w 0x285c40884d10176 0x33ba072c0051796 0x394266898d0166 0x141b5880b1022)) (q (w 0x2ce50b8f2507fe 0x34ac4f28a8b0e79 0x31ec29180a315de 0x18a42168bd717fa) (w 0x20244c6897b1d96 0x1faa072c80f1026 0x203449e825d18d2 0x204424184cf0ebe)))))) (q (q (q (q (q (w 0x1b7a174c4cb101e 0x31a457387eb01c6 0x1d7c40889250b4e 0xeae265880f099e) (w 0x9145708a371799 0x12565e282970fd6 0x17dc2ff842d0e05 0x12545c785050b6e)) (q (w 0x13a41d588170aaa 0x2074241898d05d2 0x285c406881101ca 0x20543d884cf0ebe) (w 0x1405984cb101e 0xe5c0f38c4c81cb 0x24f4695825f0f06 0x26342768b05160e))) (q (q (w 0x3c9405984cb01ca 0x2ce50b80050c32 0x2032072c20d0b2d 0x2cc174c81b0bae) (w 0x118402c4005800a 0x2ce49b85fe80b3 0x28521d5c1ff1b91 0x7fc5f344958472)) (q (w 0x14d61ec85348ac7 0x3b9a2cbcc550d65 0x547a745358a6a 0x23c43b746298f0a) (w 0xc1c72b46df8ffa 0x167447b4a178616 0x35ba570c005146f 0x1525c7c199060e)))) (q (q (q (w 0x1e142f24bcb81d2 0xc45e6c239046e 0x25bc6c78031846e 0x3746b74bd185f2) (w 0x2f9e2de8d6b0162 0x18a25f5c7851e9d 0x9dc2d74bfd899a 0x8dc11c86330b82)) (q (w 0x30240ad8e569813 0xcc41968239046e 0x9dc13f85ae9813 0x1d4c64a88748b5f) (w 0x3036401889d1156 0x1429a8c0911ed 0x18641948aa89813 0x170411c86329837))) (q (q (w 0x18ce60d832b124a 0x306e11b86fd0655 0x302429a86190c66 0x2854319c8f7000a) (w 0x1fc447d884c9813 0x1ffc0eb88989853 0xd6427d8b26987b 0x2ff672b8bfc86b3)) (q (w 0x35e2621c7851d8d 0x13344344c5581a2 0x99407480f10ed6 0x37ac196874905a6) (w 0xcc411c82371dd2 0x2f2c3b54c7d8fee 0x75c0b381610e92 0x2f2c63e8caa9797))))) (q (q (q (q (w 0x21f41c080050fee 0x249c7744bcb9812 0x145138d6d16d2 0x289e5e58c09108e) (w 0x2f2c29a8bd11955 0x216229ac0051812 0x289c29a8bd181a2 0x14d630c8c091796)) (q (w 0x8e471785d7080d 0xcb41858ef70b3a 0x28aa513ca150662 0x3acc515c19f002a) (w 0x3804195830b060e 0x2f2e29a80050c32 0x153c2e285a10c25 0x16844d68a2a8b43))) (q (q (w 0xca411b82391813 0x14d4513859d1796 0x28aa513ca15000a 0x226c6cc82770dfa) (w 0xcc419586191c02 0x16ba5e5c0050a6a 0x166c51589b10a0a 0x3acc37e86191c02)) (q (w 0xcac5e586190a9e 0xd625e5c0050a6a 0x273c6ca43598c32 0x2a640d080a30176) (w 0x28ac1c083291362 0x8e411b8a2706b2 0x31f600285351796 0x226c642c27b1249)))) (q (q (q (w 0xa643168b989137 0x25d447d82530cc2 0x35ec44d89730a9e 0x31f419681610702) (w 0x8dc11c83591456 0x289c00285351796 0x289e0e3829c9137 0x58405d833116ce)) (q (w 0x226e44d8a149733 0x8dc5e6824f0bc9 0x2f2e17c8d8f12de 0x2f3630c8c550661) (w 0x8e472c8e491455 0x2f2c1ac8bcd046e 0x285444d80050a6a 0x1d245b2876a9137))) (q (q (w 0x1daa5e6c16702c2 0x2a643a480bb01d2 0x8e41328ee91bd6 0xcb419882d3040e) (w 0xcc262acbaf179a 0x3ba25e8c61917a2 0x2f4411b82391ce6 0xe0462a87f71796)) (q (w 0x32ac43e887b000a 0xa5a29ac89b0a6a 0x145b381c712a6 0x254e27e8ac29137) (w 0x23d25e5c4bb1cae 0x16ba5e8c27f124a 0x291c2514c5589da 0x2d6630c8b58948f)))))))) (q (q (q (q (q (q (w 0x384207ec0fd0eb5 0x31f672b84bb09fa 0x325642a83db1149 0x347a63ec61918f9) (w 0x395c6fe4cbd8c32 0x5842668d6d0976 0x37f46e444bb8c32 0x331672b861912da)) (q (w 0xcb266bc5df0f1d 0x12ee0b084bb05ea 0x2f2a319c63312bd 0xcb414c820704ee) (w 0x339e0b080bb0662 0x18647008b591455 0x395c4a9878496b3 0x254e13b8b59040e))) (q (q (w 0x273c3b383671b51 0xa6414b80a30342 0x339c1c0895316b3 0x254e00285350c66) (w 0x285c23084fd1455 0x602230c30b060e 0xa6414b8b1b0172 0xa747698ca299d7)) (q (w 0x32ac4a98a1499df 0x339c268495392a6 0x33c600286330a6a 0x16430a84f9148d) (w 0xe0202ccbad0aba 0x14d43198ce716b2 0x17dc2a74a47800a 0x256c72b859304a6)))) (q (q (q (w 0x186410b81cf0aa2 0x190c32f8399046e 0x1cd25accd95028a 0x346e171814501d2) (w 0x1fdc3b588850e92 0x33bc05180d516b2 0x1fca5acc245053a 0x32143c24a119422)) (q (w 0x316c5084d2193ae 0x1d6431686bf0286 0x68469089691b2a 0x8dc02c8a4716b2) (w 0xcb41958aaf175a 0x14d43198ce712a6 0x1666788381000a 0x18b450a8bcd0fed))) (q (q (w 0x33bc0d082190cc2 0xfa44ad833f19d6 0x16411e81ff0416 0xcb4557832b19e2) (w 0x14d430c838112a6 0x2c2202cc0050c66 0x395c0cf835509f6 0x186417982f51456)) (q (w 0x270c4e786b686ab 0x2c6c4c180a30342 0x3423acc299052e 0x186472c878f12de) (w 0x11b41f44953849e 0x13443ac89531782 0x12ec1aa832d0656 0x14d430c805913b6))))) (q (q (q (q (w 0x2e6202cc0050c66 0x257a09ec13d0472 0x59c19883558472 0xcfc1cc80ce88db) (w 0xc5c077895e8977 0x64c002853508da 0x1641aa8059032a 0xd54195446d800a)) (q (w 0xd56002805908da 0x13a236c2391d65 0x45c0f7895b1e0e 0xbe42368bbd019e) (w 0x134425d81930c32 0xe4a067cac113b6 0x134450a8797022e 0xe4c0688dcc8727))) (q (q (w 0x2f1414e80d50bee 0xcac11c81cb038e 0xd544ed80cf065a 0x64c560813d00de) (w 0x14d43198059032a 0xc5a02cc0050c32 0x59c076806f97a2 0x1b7c43740cf800a)) (q (w 0xcc437e80ce827b 0x1451b80050c32 0x1bc2ef8c82819f 0x33c1038a3701da) (w 0x293c076406f800a 0x1ccc7758672819f 0x133c28c876f0eba 0x19321aac4cf0eee)))) (q (q (q (w 0x3b40378393819e 0x16e4267895680df 0x26a477444bb81da 0x3d6a29acdeb02ce) (w 0x3ec29a874905c6 0x21a444281d7016e 0x21f43ed87f70ed6 0xe042678ae10976)) (q (w 0x16426580ed000a 0x3b432680cf00de 0x33e50b8ac280df 0x12f41c485031e75) (w 0x8dc708871d1bd6 0x105c27f80ef1216 0x157406786150c22 0x3f2067c4cb0c32))) (q (q (w 0x33c07684cf0b72 0x1934002805900de 0xe24517406f81da 0x82c1f486150c22) (w 0x132c30c832b047a 0x1bc1c980ec819f 0x8f45e9856280df 0x23dc17c8be70656)) (q (w 0x2b84002806f15a6 0x6642e28d6e81db 0xbe456980ce81df 0x1402c8ae101da) (w 0x335c64740ed80de 0x1207ec2f305ea 0x3d1a1c9c06f15a6 0xcac4eb80d10062)))))) (q (q (q (q (w 0x3b407e8619065a 0xc647b800500de 0xcb425dc0d113e1 0x1407e80310c32) (w 0x4a2018c0ed00de 0x3b6a07ecd6d16d2 0x3443eb86191e66 0x132c30c89d701fa)) (q (w 0x1bc0768059099e 0x1bc56988f7000a 0x2332018c0050062 0x81c09444bd899e) (w 0x275c6b68331065a 0x12ee30c84ba8a07 0xe4c25d850311ed 0x1402c84cf0996))) (q (q (w 0x33d4076803100de 0x1be7b58e328063 0x293c076ccbd11ed 0x1401880ed13e2) (w 0x59c06883168063 0x3b630c83310656 0x28aa018c03119e9 0x30221c9c30b060e)) (q (w 0x23ac1c9832b046e 0xc42ce84cb15b2 0x46229ac00500b2 0x70a2b1c2cd1306) (w 0x2c605888cd0bb6 0x3b5a0e1cc691be9 0x70c3fa886f175e 0x2c42e68e7b12ea)))) (q (q (q (w 0xe4c30a861108fa 0x133c1c08ad911d6 0x82c06781ff17a6 0xe4c29a832b047a) (w 0x1642658ad911d6 0x14d44f880050062 0x2c423680308163 0x3dac3a8446d800a)) (q (w 0x14d60e185db090a 0x23922dcc8c91dad 0x35414e45358a6a 0xcb40e581c70bee) (w 0x2b6429a82f91b1e 0x175c24287528a6b 0x132c47285cd8386 0xbe477c854e8c67))) (q (q (w 0x12f429a863313b6 0xc40588ad90996 0x27c402c846d000a 0x16744b440b188da) (w 0x1fda236c0b1000a 0x33c43e8efd0706 0x1dac475839308da 0x2b64265886910b2)) (w 0x2c43de80050062 0x67c059099e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4427691501835755372583),(2,1008928924963815577),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(13,1135030264286101590),(15,15973810371),(17,12282093703),(23,381132868086438622484051445136945460723722),(24,1008928924292726937),(27,12175328513094859710491),(28,12483739734),(29,940910600448647946072283250748),(41,31339772764191),(42,25841342079002),(44,1008928925903339673),(49,8781650092015765151879),(55,1139547609956163680),(56,71939794188743398680805580),(59,12886425686),(63,8966189605740598313094),(71,7121280982050149761170),(72,133056477839526),(73,66801195268999683409158331),(74,4612122917624860860447),(80,7969948301930314039449),(86,6715326495140123959319),(87,1094478076094898203),(88,9335061430220788801633),(89,1562817797959811164),(103,9335061430220788924569),(104,623993719151244479538979348567),(109,139104932995277),(110,76473561169208987493032109),(111,896345061634804591300392607818),(114,8892402627795351896237),(115,8966099502407942750342),(118,5111721884662556494670592002433111),(119,9335147007963584495797),(121,16644980822),(122,41210489887765845457539625264115015711),(123,8458542304514273450104985848602655),(126,4888625281031545160051883502715036),(130,623996741243968666982792257567),(132,1139543211842601133),(141,981886983952629915),(142,73450287164278607306702986),(143,981886983818403975),(147,10478313633852252463130),(148,564566551271195428713596698780),(150,1121524414145699937),(152,3579078225698459213853),(158,10552591572333919191146),(172,1139547611231649980),(173,136905507086517),(177,136904298455193),(188,8966099507358228168842),(189,10994736881380184383498),(190,282280554095039643588122443794),(191,23757471843),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,35737819275295),(197,14905419600110310195234),(198,131956025802831),(199,873793445264703622),(200,873797843311214726),(207,107214464712872),(209,626471715551038917278355177638),(210,819742003801276439),(211,1324087979945549830),(216,8781582520427289559175),(221,819750800968704134),(222,927840490828922977),(224,8892199938323725557814),(225,56220806433131001501376543),(237,197920146923560),(248,837765199746654346),(249,1053937981860438154),(250,1053944578930204810),(251,1053944579064422538),(269,211692274780987414),(272,453131392454262399038860419101),(287,131954281685166),(288,136903694622889),(291,596759038434490535833037570217),(292,14966579286),(293,7017998479299053705295266750611462),(294,36272091640008663909163026),(298,846779546430816403),(305,837769598330101906),(306,481918149437284378),(307,103915324973103),(308,1089973376486105234),(309,1013430877135978650),(310,8855464075063215849584),(311,15973605535),(313,131947905597519),(314,63140865398124028221031242144504447042),(323,4612122917624927969311),(324,842259452384034902),(328,1139547611231772854),(336,981871590655615111),(337,8670987650767372263578),(339,626466575550026989830371754123),(340,1116998270905163831),(342,8080601748622762098766),(344,842268248611438731),(356,138554572243041),(362,9150639005139001606187),(363,1089973376687440041),(366,8458366497383650357368226083987487),(367,75264044999740252650471581),(368,1103507265045233832),(370,132507124498601),(372,16644571200),(375,2515266397298923014271456770277404),(376,166038537945135),(398,2398346976348290105366),(399,1360244329909968927),(420,1805998431794724930),(422,76473708517959602951004314),(426,41875428503255930782685204810836598814),(428,1135039612953862367),(434,932356187030143111),(435,133606434652190),(437,113263121064070),(443,43435205845018),(446,8855491110951476633678),(448,1425454),(450,12175328519691929477130),(457,9335079428127630745768),(461,1053962173398221003),(462,981897982156300426),(463,1053955576194228362),(464,1053962173263995018),(465,1053962173398212746),(467,122606217510990),(469,1026919682966642856),(471,1094505567106998442),(485,113813011087502),(486,76473561164692741804105885),(489,71939277553795349765021835),(500,1071985917487882413),(502,238048629981240),(503,12470512451469814947858),(507,119860996235410),(508,133055135768722),(509,133055538421906),(511,16711753881),(515,1139516821281767510),(540,39216688545571643131650155491791970444),(543,5132066196709630088123955753099418),(545,8412728726838417309849),(548,9187505493132019597506),(550,981886983952621703),(554,8966117539901095518355),(560,42041602285142275954330524486066356392),(561,76473450425691949281681563),(563,547230857286301562250231775387),(564,8043694749126906568850),(567,1071984268556034183),(569,589326562200383418984390279307),(576,9335110971469245931693),(583,563008781655957551),(584,824256592706240543),(585,1139543211641364653),(586,927847637990056033),(590,1058469622188753101),(593,9335079443522806939842),(594,8412710713539151020189),(596,7158183480145871257746),(605,623994323614154286853566701665),(606,1080986520007745566),(607,1135030266232520860),(608,1094477526070509718),(609,1135028616763613340),(629,68917073743771113484451993),(631,16242262243),(632,131955221332032),(635,1071963376224436399),(641,616560033142573852141706002588),(652,122609438769182),(654,72846562340434513287987376),(660,6751918194281941524511),(662,9150666055327558205606),(671,1071980970021150855),(672,76473561196237182259921067),(674,1076485117055426698),(679,2031858),(683,139104932995245),(684,277331515939669829996165742636),(685,1116995524207468631),(689,65893393987040002270527634),(691,9150422813659485626426),(694,11585037196439035723823),(696,1135039063399416012),(697,1135039063399415980),(698,1080994218401956012),(699,76171219038350535756120285),(700,1135039063399170220),(703,132506722099376),(715,190771374579741),(718,139104932995265),(720,9335169516612785463477),(727,133605830926517),(732,1589890525698678815),(733,136352327458880),(739,16711065689),(742,74960263707517303076347935),(743,1117027414004367540),(744,1135041812513849524),(745,1135043461982617780),(752,1801505829296980022),(754,8633923006042299809964),(755,409863304245633055),(756,74962440810697946293829812),(757,76473745663678469447049394),(764,1121520015226888345),(775,1071985919098724522),(779,199568541573167),(782,133602945179823),(783,9298239996914467348573),(784,14315123789751604543522),(785,71939314388726255191449766),(786,15089733908562725388294),(787,15089887040847405711394),(788,73450656274819708553101480),(789,3023169),(790,3514655),(791,3547451),(792,309519165923766794971811274812),(794,3449113),(796,3416349),(797,11584965138844997795871),(798,3023135),(802,1121529912374952103),(803,29058392086),(804,14499591230488700059682),(805,14647165183078376472610),(806,123157516910679),(807,76169411027718040785748122),(808,1013416029702013070),(809,8228094636420488282251),(810,3186983),(813,1089970077414260850),(815,3481903),(817,3547439),(818,68915929865478613935382674),(819,1982519),(821,3383611),(822,851233662061707329),(823,9003105606937009897652),(825,309519165923766777377276010522),(826,157788307726395),(827,80273610948675),(832,3547457),(833,12765561280205473407007),(834,74962256325243357290086542),(835,1787984033285242946),(836,3285347),(837,3285357),(838,1824012830304206914),(839,1837523629186318402),(840,1004364845820854302),(843,3383631),(844,3481935),(845,3514703),(847,76473745663674069454127261),(850,3449175),(852,131957435146326),(853,13356005721448725102666),(854,23287029786),(856,3514715),(859,711649014735487006),(863,3514721),(864,1089951383434608754),(866,1080944184179867760),(867,8412526040113757782044),(869,562985691508891674),(870,123709756276893),(871,123159866613912),(873,1139544311153205436),(874,9298276025712023183453),(876,122601586933790),(879,10552591554739853672539),(881,109411771653779054783848495),(882,1058442130840871051),(884,9187451394953929654332),(885,1139543212648267957),(886,32342381650910976496230442),(888,16712081497),(889,32040223987483365108965386),(890,10589552563342484930620),(891,1085491219147604103),(892,8781663602815117344928),(893,29058670652),(894,1085498364765012141),(895,119860996235443),(897,209463475404888),(898,12282282035),(901,3383659),(904,810742502202212376),(905,133602944999571),(910,71335294353921087464898728),(915,157236001824799),(918,41875509635375061392716696427816558679),(922,1292566082363998234),(923,136903694819526),(928,11585118278274758623261),(939,9187577560622870315190),(956,136904365957321),(958,819735405792378934),(960,837749804301860922),(961,864771402066083904),(962,1026919683100868776),(963,10551947485560669724697),(965,927821796849270862),(967,98967590600790),(969,981864992377716826),(971,1008886590141939808),(972,64080595611984007657504902),(973,123709957603421),(975,1441187618846343197),(977,1139539910891774106),(978,9298212975316300472413),(979,8633918497494601515146),(981,1135006073687965820),(983,175926223003677),(986,1794255),(987,139104932790453),(988,6973711533059362496566),(989,73449401725068866288173190),(991,3579078226249758515226),(992,8929061901823508865193),(993,16712106153),(994,76473745596118427655225504),(996,1139544311153000629),(997,596759038582136555363808903362),(1047,1053958323832209555),(1091,1053941280395296874),(1101,326708295151423289073183344980918927097943),(1110,3383583),(1111,21542199318),(1112,176473696845846),(1113,8781650092016033685643),(1114,176474770718758),(1115,19260776508),(1116,74962256262181965846552665),(1117,1288079525166702614),(1118,86447346669393529881427990),(1119,76473229064756467697295516),(1120,35737886253078),(1121,1117015311188238426),(1122,133606435258566),(1123,3383599),(1125,23689682966),(1126,131951999328286),(1127,8265010636517589352600),(1128,130857723322563),(1129,74962256325244460224544966),(1130,4169450608248966889514),(1131,873798942822842502),(1132,8781650099164000411787),(1133,3547423),(1134,1058448728514674830),(1135,76473745654672369502593229),(1136,113261912186958),(1137,100617059246215),(1138,131956025860186),(1139,9187528012779088347330),(1140,6973711527561804357718),(1141,1139536614840287388),(1142,8855139778499468304443),(1143,12282380311),(1144,157236270161951),(1145,1139544858761240749),(1146,16644489303),(1147,2031798),(1148,39881627086777164891029225775240962187),(1149,166033436925999),(1150,11142671185719375781918),(1151,8965991420966902775942),(1152,1441220604597854264),(1153,139104596893867),(1154,292766965087682586),(1155,139104396075177),(1156,1013416029701980302),(1158,1085473625216540847),(1159,1071984269831102639),(1160,1139547611231568050),(1161,35738154688534),(1162,851266649557827642),(1163,1013431975439237273),(1164,37783396492990289057349692),(1165,1292601819042373720),(1166,4612122900030191558685),(1167,8191286710067912761498),(1168,80273610948694),(1169,3121439),(1170,16712106225),(1171,132504104542368),(1172,1445724207648047164),(1173,25569009724),(1174,707150362641645626),(1175,3383643),(1176,3579082731499056414794),(1177,3416379),(1178,2580767),(1179,3121499),(1180,1134987379708313724),(1181,9298028310144358809756),(1182,8966135553197677625497),(1183,132507124605101),(1184,9335079445721964413122),(1185,1071957328440713386),(1186,1004423126312558656),(1187,986403777450582091),(1188,70730351792736862400528588),(1189,586850076478099532079491612810),(1190,16980418780),(1191,16913465468),(1192,76472970648195005167239307),(1194,12886392896),(1195,12215107614),(1196,869298093920985248),(1198,16912924796),(1199,16107962574),(1200,9334903783892463099962),(1201,3416445),(1202,981884780364947479),(1203,69290552980784394973034287180846432282),(1204,16644833376),(1205,8412584596255769239727),(1206,71032730835103358228185226),(1207,16980418748),(1208,15973752991),(1209,16644522042),(1210,16644292638),(1211,123709622239385),(1212,8265010643666361106462),(1213,139104933011672),(1214,1117015317832204385),(1215,106115422896301),(1216,133606032556210),(1217,103366643826827),(1218,23689961532),(1219,131953610063959),(1220,8929287105995609694383),(1221,7158160957197448724614),(1222,16241918016),(1223,132504104698031),(1224,1139547611231699122),(1225,133606502391978),(1226,15973753039),(1227,3416411),(1228,133606435078322),(1229,76473745654665222811222210),(1230,16241623068),(1231,238046348001302),(1232,1139547611231748312),(1233,2744607),(1234,136904834941014),(1235,71939277553793149131014278),(1236,1085473625686253728),(1237,1139543209829310624),(1238,2031845),(1239,76169447916702588174860444),(1240,103916131229862),(1241,990912328639307915),(1242,127556637876399),(1243,100617059385486),(1244,999912929012080779),(1245,1134992872366907451),(1246,8929061886975671803965),(1247,8781492448434473517195),(1248,15973507238),(1249,783706608773414958),(1250,116560246309013),(1251,8265123215508995563547),(1252,9298276039463033012434),(1253,71938244446044782645862559),(1254,157236001497113),(1255,25841073643542),(1256,1085498363892539559),(1257,8781519474430888452238),(1258,869297544702107818),(1259,2040037),(1260,4611978784842518355990),(1261,102816619372691),(1262,1085498366644265136),(1263,3481969),(1264,235850546364486),(1265,1135030266030686301),(1266,139101979648157),(1267,122059683381383),(1268,94905289007684416478355482),(1269,130856783569091),(1270,409860555399381023),(1271,14056981996249688064074),(1272,16106922070),(1273,1135037413930401964),(1274,8781650092012610896007),(1275,8781654582419776725127),(1276,136354072313943),(1277,8301904115868982468750),(1278,846779546028187787),(1279,130304678666394),(1280,91812375289878),(1281,136353266982990),(1282,6641548528247993712786),(1283,27649384508),(1284,175930249584669),(1285,35738154819626),(1286,1121528814339891375),(1287,68915671624569631903293579),(1288,837755298369495067),(1289,1053944579265749130),(1290,16107815009),(1292,175930249584699),(1293,8265136746105329164440),(1294,136905507012789),(1295,9298244486775166017692),(1296,9150422825756194070571),(1297,1071985919098314891),(1298,71939757236704607076925582),(1299,100617193595030),(1300,1071985919098216587),(1301,1026921332435419304),(1302,131951865110556),(1304,131951596675096),(1305,9187573055923932258470),(1306,3481963),(1308,139104060407989),(1309,1071960626908471438),(1310,932341341543014539),(1311,1139543212849340589),(1312,9298140884736309698590),(1313,3416427),(1314,134706416476306),(1316,122060489121946),(1317,1121520017038639257),(1318,71939757254709658328088714),(1320,14020088508102268911676),(1321,1139547611231781084),(1322,131954280882240),(1323,139104664576182),(1324,68917073748282960992862402),(1325,7084252354570109820987),(1326,1080969475833340072),(1327,7084401006900703273116),(1328,16175055055),(1329,73148129640482377456369810),(1330,104576031414278396255133725),(1331,8412728729038447247554),(1332,1058442130840731787),(1333,6936818045461028028446),(1334,113812541137055),(1335,1094477526070542490),(1336,869297544030929050),(1337,16106831951),(1338,76473450479740094625972418),(1339,981870486445580315),(1340,131956362403937),(1341,119310837670022),(1342,436899747295928380),(1343,133603213631638),(1344,1135041812513890484),(1345,133605831188693),(1346,8966135555399117086874),(1347,1139544861244612796),(1348,157786428899416),(1349,3579078226246335963158),(1350,999919527894032538),(1351,1288077324264357913),(1352,1094498968359362743),(1353,100617461874835),(1354,2842911),(1355,1139544311153000630),(1356,851279846114009238),(1357,134156727967954),(1358,1292566082363932698),(1359,26296350451642499535708185),(1360,139104597278893),(1361,616566986015765833424005963970),(1362,133605831123122),(1363,986391685037965471),(1364,136905372844208),(1365,136905372721328),(1366,1585320401323089943),(1367,106115489833113),(1368,32342160285471893740576790),(1369,355825057190371354),(1370,1121529362955043005),(1371,1288061931101593622),(1372,12765709902292852490266),(1373,9335061411529963667552),(1374,1099011914909311159),(1375,986376289995956366),(1376,100616656593031),(1377,71335294344913888814252206),(1378,136905573990601),(1379,1103515514603757734),(1380,102815746965565),(1381,8966176068551893532811),(1382,136905574195416),(1383,1085498367248097449),(1384,139101174235293),(1385,106115422724249),(1386,157240564899862),(1387,9335173999871112151209),(1388,139101174210713),(1389,8966189605742343471304),(1390,2213875028713032335382),(1391,1589839395724034140),(1393,123155503849561),(1394,131956429144110),(1395,3579082731498988888090),(1396,1071978770998050951),(1397,1657393389933256808),(1398,123708011675801),(1399,1121529911972389045),(1400,132504104698025),(1401,136896714580054),(1402,1121530462869053618),(1403,1288077325875011610),(1404,116010759110803),(1405,8781668093218792980615),(1406,1925342),(1407,16711876777),(1408,16175055023),(1409,16175161566),(1410,1121527164267061417),(1411,1121529913046130869),(1413,1135044011536842921),(1414,599230082477696399194557923467),(1415,73450951463258936370118850),(1416,626471413208890032881827225804),(1417,55314186107630342338822174),(1418,76473561164708137047490754),(1419,16712081644),(1420,123709823869144),(1421,12282380423),(1422,123709823844559),(1423,123709555335328),(1424,1418702609883824188),(1425,71939720343215909902057670),(1426,1818831),(1427,9298244511517399384268),(1428,9335151511563212128460),(1429,846779546229530781),(1430,183631797149770),(1431,4612172457219889520669),(1432,1121529914053034197),(1433,1022417731398590602),(1434,104576695564619044209549341),(1435,23287308348),(1436,9150287688078612455451),(1437,1053937981860438159),(1438,9298280541963685757149),(1439,6752071330963258826783),(1440,16712081624),(1441,13356465095208189386826),(1442,1135029716341719137),(1443,21542199322),(1444,1022417731935420554),(1445,1974494),(1446,810743601982406702),(1447,1032515441575152628765896966170),(1448,134156726722611),(1449,74962367014719950161551558),(1450,3394610782210705539094),(1451,940939013525403965817992208413),(1453,76171182144862937690120394),(1454,9298253519816232632522),(1455,71938244450550581296488618),(1456,16241836119),(1457,71032583247640519492722845),(1458,157234122448925),(1459,1080970025119318176),(1461,15772426447),(1462,139104932790485),(1463,5132066196407620016681475903127746),(1464,12765709898993713274909),(1465,136905372442797),(1466,544757697290793403921059741836),(1467,7383693401798483610300883088785451),(1468,9335079443521531822237),(1469,136354475475033),(1470,136905574064281),(1471,7600761188634916823101),(1472,14020088509751939129436),(1473,1004408280690991168),(1474,76171477315286115313942738),(1475,96768768688297),(1476,133606502392010),(1477,66497856824778177679360139),(1478,12282306710),(1479,9335151511563211907253),(1480,66497856896835771717288075),(1481,1085496717980573866),(1482,36271648855082907239514146),(1483,4612208489316651565116),(1485,8670960626972128403595),(1486,8781708647057862017163),(1487,4612208489316382900253),(1488,9298244511517399384267),(1489,130857051955366),(1490,819750801304248454),(1491,1139516821147566234),(1492,136353267064919),(1493,76473524203656097062863002),(1495,157787099717679),(1496,1585335794821431325),(1497,14020088509750865256508),(1498,25841342078998),(1499,9335169524304802873450),(1500,9187573052623585460403),(1501,106114617516192),(1502,9298240007917838819515),(1503,9298239962829606625341),(1505,138554640253129),(1506,133603213631654),(1507,139104932995307),(1508,8781695138456325701800),(1509,4766918435244271805560459502092447),(1511,41375933359277304466760458559694299165),(1513,131953543487662),(1514,8781695138458674774210),(1515,9187505488733100589209),(1516,136905372664009),(1517,1099011912359174291),(1518,13624508557),(1519,139104932921525),(1520,1139539913106481325),(1521,1139547609687875765),(1522,8855419025868774957083),(1524,14630723674),(1525,601707776203323052467007324306),(1526,842273747780214938),(1527,134706416558269),(1528,1139540462862180509),(1529,1139539913106366621),(1530,136905372663977),(1531,123709958062173),(1532,9187523452546893447197),(1533,12765561280206010277917),(1534,73450656261288018413158559),(1535,1004388484850630684),(1536,119310837670039),(1537,136905506881717),(1538,1121527164266995881),(1539,8966176069101918019757),(1540,76473708680091938516730024),(1541,1094498968963268755),(1542,6369300612288459218998474782474287),(1543,133606435135689),(1544,75264524673579631094800443),(1545,477901379198538342653357727774),(1546,1067475172176052429),(1547,1094478076094898330),(1548,1121529911972421813),(1549,132507124637869),(1550,1099011914909565140),(1551,106115422879917),(1552,1139547611231617225),(1553,9039931532844889342146),(1554,74962367014719950161510598),(1555,1139544861915447469),(1556,11142887376095554420783),(1557,1121527164266946726),(1558,3948017612972643049501),(1559,1657461568445489260),(1560,1080994218401956011),(1561,116009685147786),(1562,75264598438093461590319316),(1563,9150674997646566547539),(1564,1094477525197996179),(1565,113261912268854),(1566,8855491099955487432747),(1567,3579082731499055996957),(1568,131953609793590),(1569,76171477315282263801692328),(1570,113261912399926),(1571,1080963972637253686),(1572,1116992773347090489),(1573,12987624852547017867351),(1574,1094505567106973866),(1575,14020088505352482938909),(1576,1058448728715903115),(1577,4464548965583463874585),(1578,133606434906293),(1579,35738154688538),(1580,136355146186839),(1582,1121524412534620214),(1583,8412728729037172129949),(1584,68917073752784910211891357),(1585,1639378441600868396),(1586,1441187618846318617),(1587,819754099772031030),(1588,3579082731498989117471),(1589,133605831155925),(1590,133606435135701),(1591,67706930159798051551756436),(1592,1071977121730609294),(1593,119861331779730),(1594,1139544860908757171),(1595,71939720181062681064751242),(1596,1071984269831037097),(1597,119861331779735),(1598,581899222941571783801013862559),(1599,106115020095645),(1600,1094478076094660755),(1602,136905372377267),(1603,139102986313901),(1604,113262180835386),(1605,1121529913046163637),(1606,1053963822531436699),(1608,102266795909178),(1609,1085498367919235245),(1610,138554572914812),(1611,157236269932573),(1612,131956429013022),(1613,20268245039),(1614,68010268581493312471687325),(1615,132504104591533),(1616,9298023808193931911324),(1617,873796744135131270),(1618,8966135548799832473746),(1619,71939720181062681064857742),(1620,123159127662688),(1621,131956429406304),(1622,16616688737389691836617105506075492358),(1623,12282355862),(1624,71938244391981243870298246),(1625,8781668101465398689926),(1626,130305819254922),(1627,3947873480190435123238),(1628,486447588594638895),(1629,35738087579677),(1630,1121528813333258409),(1631,76473561110659443088392348),(1632,309519165923789295375412863002),(1633,1876088),(1634,581899224122280501407271682186),(1635,623994324130717185555184304282),(1636,130857051480199),(1637,123157785485370),(1638,15975704559553589141546),(1639,873798944165191818),(1640,9003020029747459407968),(1641,35737886384170),(1642,1121528814340161702),(1644,1121520017172856985),(1645,1139531665762648237),(1646,76472970819354332942098626),(1647,837769598330101899),(1648,41377049146859843824510386100763738251),(1649,8191075032089131860107),(1650,1121528814340243657),(1652,14631223386),(1654,8855446074957014769753),(1657,123152886317135),(1658,15033876576),(1659,7600896314770914394139),(1660,8855274911783164182555),(1661,15033172023),(1662,1080987069696950302),(1663,123158188138560),(1664,1080977170870575134),(1665,113257281757270),(1666,131955220553814),(1667,8043735295270669844679),(1668,8929034874177625145458),(1669,71939498851661743459262606),(1670,564559297937638673671957897362),(1671,837768498281513018),(1672,986391134678106271),(1673,96768768688270),(1674,71939498793112749145948328),(1675,131956764057679),(1676,1080977172481187894),(1677,4611951758295274070038),(1678,15369764977),(1679,1121528814339891369),(1681,601704752449770352158170251410),(1682,113260301787166),(1683,810742502202261534),(1684,131955221053470),(1685,864790096045736000),(1686,113262583488576),(1687,824256600088977543),(1688,72844938756707060769087634),(1689,113262583357504),(1690,123159128309824),(1691,102816283992218),(1692,1071980969953902726),(1693,1094505567106941094),(1694,76473487157030168680571050),(1695,121510666330258),(1696,71937949244090909535092874),(1697,138552290541665),(1698,133054732320865),(1699,1121527162387898534),(1701,1139539913509036205),(1703,1121530462668038296),(1705,8264857502583775559738),(1706,1080944184179867727),(1707,1080983771161567322),(1709,70730351788228314701971594),(1710,138553499172988),(1711,71032730812578761746538634),(1712,133057014005847),(1713,927825093706129432),(1714,1135026963334570077),(1716,123155503783960),(1717,1139547611231781052),(1718,106115422920864),(1719,9335151511563211866284),(1720,113259899002904),(1721,123159127982104),(1722,131956361912417),(1723,131957099675727),(1724,13825220694),(1726,9298276039463032750258),(1727,8633787863964255625246),(1728,1013432525933666450),(1729,616560033142573860389251195033),(1730,133057013882967),(1731,9298212923638247186507),(1732,1085496717980590253),(1733,1067475718978773158),(1734,589330187723269991831885406374),(1735,139101174456496),(1736,16175169712),(1737,1139547610761617589),(1738,113260301656094),(1739,76471642491632744484028568),(1740,1121528814339752105),(1741,136905574195369),(1742,1085498367650685097),(1743,10604142622),(1744,16241639454),(1745,9334980339584811745358),(1746,106115422855322),(1747,65893320177501174644793375),(1749,8043492043707663343646),(1750,12765628834750780792858),(1751,132506788806686),(1752,1139544860908757149),(1753,13355929156955920621615),(1754,123159128227927),(1755,138554706460759),(1756,16711876809),(1757,9187577560622870315189),(1758,8043708269824413597895),(1759,131951999180830),(1760,927825092632322126),(1761,60150922525369571753476231),(1762,134702456807590),(1763,8634085116382599127127),(1764,1026919682631098536),(1765,1080947479962837016),(1766,131956429406294),(1767,139101174358189),(1768,1071953480082833547),(1769,1080950778497720350),(1770,1089973376687440038),(1771,7121294485151041167390),(1772,76472675504789026187223188),(1773,8892199937224012447774),(1774,129203220398110),(1775,129203220455454),(1776,1071984816164249742),(1777,127558382452825),(1778,71939461899624601726845095),(1779,136904567423128),(1780,1818799),(1781,106115020071065),(1782,8191106557836413485191),(1783,596759037143114858534882631848),(1784,139101174407344),(1788,100617461948563),(1789,103916131229846),(1791,1071985919300157646),(1792,132507124932784),(1793,75263934283211826116313222),(1794,1094475325906346131),(1795,13356005721448725102634),(1796,136354408816670),(1797,8412539550912639918227),(1798,15973703839),(1800,71939794188743396533059756),(1801,106394622715503976704065623),(1802,139101174227101),(1803,1103480874954039442),(1804,1090001967412740294),(1805,1099011915781652647),(1806,106115020087453),(1807,7158160955549053763722),(1808,136904768463029),(1809,7637740263321761865758),(1810,113261912268887),(1811,1121523862846480534),(1812,133602945179814),(1813,76171182144862937689718954),(1814,39549157744366023161490262293113553030),(1815,1116991675178483832),(1816,15033327712),(1817,16242180192),(1818,12765628834200420999194),(1819,13355924648408021327914),(1820,9298244511517399384205),(1821,1139543212849234093),(1822,15101288623),(1823,8043492070650799120522),(1824,1013430877135913114),(1826,132504104689837),(1827,846779546229465235),(1828,70729281732942006387622062),(1831,133603213631657),(1832,1139541010403442861),(1834,133057014775922),(1835,124806650757288),(1836,8412557571359201657000),(1837,564559297457987292910505246854),(1838,8412526040113757872262),(1839,106115422871725),(1840,1135041812513841332),(1842,106115489980585),(1843,65893947393870761792094364),(1844,15101190319),(1845,123615100178952994481725446),(1846,1012654900665982928595003260938),(1847,8191345281055143190685),(1848,1071980420265492622),(1850,9298262516566905512115),(1851,68915671624569631903293594),(1852,129758144315562),(1853,1094478076094898346),(1854,109413689245831),(1855,133603213631623),(1856,8412557571358731862166),(1857,8412557571358731853959),(1858,123155906158622),(1859,9335169527061367193780),(1860,626465670110198494160244326538),(1861,139104932831445),(1862,8265010643114659119256),(1863,9298262511619103187123),(1864,8781492450084345192587),(1865,8781474434036232470663),(1866,8781501455634198216843),(1867,100617260589203),(1868,1058470170803429546),(1869,8670987630975357599883),(1870,76171182144862937689759914),(1871,1121530462264492122),(1872,12282380463),(1873,1026923531660001430),(1874,869297544433631403),(1875,3579082729849721446425),(1876,133601266843678),(1877,1288113062083485727),(1878,1135044011537268916),(1879,9298280542513910939817),(1880,86869069873182),(1882,123708011577497),(1883,1843407),(1886,1085466478122491990),(1887,8043708243427744768027),(1888,100617059377302),(1889,846779546028318867),(1892,927840490828922958),(1893,139104933011688),(1894,9335174031210079535316),(1896,100617462005907),(1898,981870484633411611),(1899,1288149350664855583),(1900,8265123242997524987979),(1902,16175186149),(1903,9187564040474582171816),(1904,1139516821147631786),(1905,83566574952471),(1906,8633913996085943459883),(1908,1008905284121591904),(1909,711654509138894875),(1910,6862891406993494630427),(1911,837756402310529047),(1912,100065758928919),(1913,157784281145373),(1914,136355684024416),(1915,139101174407328),(1916,8966099507908252721298),(1918,481935191867514911),(1919,132506722255014),(1920,981891933634019483),(1921,8191075032088930541703),(1922,1441187618913443865),(1923,1135039063398908045),(1924,166038135464103),(1926,1103488573884522677),(1927,134705208270944),(1928,8265145768141748887575),(1929,138555110088899),(1930,1099011913835569335),(1931,1067475719515660461),(1933,15033311318),(1937,100616455266439),(1938,12282175623),(1940,16107962454),(1944,157240296464410),(1946,94012606742575),(1947,136355214286934),(1948,157240766677018),(1951,702630267856855126),(1954,1121529913650045097),(1958,15034073174),(1959,1094498968896159890),(1961,589330187723269991831885389990),(1962,869298643206905942),(1964,123708011675805),(1965,2213875024314985824278),(1966,13825351766),(1970,122610244132950),(1971,11584825526706189361181),(1973,139104933011625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576518 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a406780b100dd 0x375c557406f8162 0xb8c6d78bf88163 0x34407e40cf8e66) (w 0x33c70443838c32 0x1db426583830eba 0x2c403787770ece 0x12f402c84cf000a)) (q (w 0x30742a740b180b2 0x395c27f835b13ae 0x37ac55783091456 0x23c417186f4819f) (w 0x70c3a288670fe6 0xb8c37a8ed688db 0x11b43fa874710ee 0x39646c1446d8996))) (q (q (w 0x275c23680fd1c8a 0x3f626584cf019e 0x23c412282dd0c7d 0x1fcc079891d05c6) (w 0xb760e1874510ce 0x1cec3a98433050d 0xb8c07b446d8eaa 0x10cc45388ab1006)) (q (w 0x1ae422c84d707d6 0x18fc4568933132e 0x3de23680eb192e 0x1fd442b85b91c25) (w 0x3d444b42dd85ba 0x3d64f183830ab6 0x97477c82d3169d 0x3ac0a1863f01e6)))) (q (q (q (w 0x11b642b88670e8a 0x3f416e89db01ea 0x133c06789e30162 0x132c03780050062) (w 0xb8c5e740f580b2 0x1d1c43b80fd923a 0x3f43f944bd8fea 0x12f40e1874510ce)) (q (w 0xc406789e30162 0x164265806f000a 0x3f425d850281fb 0xc403784cf019e) (w 0x3d400280590996 0x27e406780f681fb 0x91479b893c81ef 0x330448e885f01e6))) (q (q (w 0x219c43087f31422 0x278c05880f70e8a 0x1bc0028031019e 0x3f407a80590996) (w 0x2c425d8b668163 0x2c6037800501ea 0x18642f885a71609 0x120c31d8804819f)) (q (w 0x22b449986b91896 0x27c447281450c7e 0x28c12280cf119a 0x71c14e82971baa) (w 0xcc416982390396 0x132c0b38ad3155e 0xcb2067c195099e 0x17dc14e82d301aa))))) (q (q (q (q (w 0x3b40e581c717f2 0x1d9c3bb8e090e66 0x3ce2678193032a 0x2a0406a8bc5135d) (w 0x71c2fb85f1053a 0x3d60c981950396 0xcc418b8cbd0975 0x64c0ca80f50656)) (q (w 0xa5c2ad82dc81ef 0x64c0ca80ed038e 0x132c07b80f313c6 0xb744ed846c81fb) (w 0x278c07980f701fa 0xc426580b1019e 0x2c602c806f000a 0xa5c051824515b9))) (q (q (w 0x3ec77481c7053a 0xcc43fb82d30612 0x37ac0b38ad3155e 0x2d5c1228966819f) (w 0x24cc4cb89630e82 0x18fc47840f385c6 0x226c19840f381e6 0x3cc3fb838301a2)) (q (w 0x278c42c887b0c32 0x22140678749138e 0xc43b584cb10d2 0x133c03783810162) (w 0x25a2068c00500b2 0x6540c980ed01ea 0x21a4067885901a2 0x2c4018876b0996)))) (q (q (q (w 0x164267806f0702 0x17644514005800a 0x353c0ac40318fc6 0xc3c69540598b7a) (w 0x16f45298613041a 0x1fac48a8c1680df 0x2c65738c6901c6 0x11f440d8f6b00dd)) (q (w 0x17ec4c680b10bae 0x2ac21a8a8b0e7a 0x203c3af8719101a 0x132c2698213000a) (w 0x1646c289f080df 0x16742698213000a 0x2bc471740b1861a 0x1854309856b0b8a))) (q (q (w 0x135c1f1847d1146 0x175c0a288db0d86 0x1e3a067c30d0156 0x184c2b585c515e2) (w 0xf8c23e88610c2a 0x2bc3f940d189ae 0x1b0c46d88f10286 0x153c067885701a2)) (q (w 0x84c0028b7b061a 0x395c5f540af89a6 0x2c3c940cf802a 0x1cba068c0150022) (w 0x2bc076c7210bae 0x134c10980050162 0x1643b940af8996 0x1663b389750bb6)))))) (q (q (q (q (q (w 0x134c1098005015e 0xc1c56b40af861a 0x134c746839305f2 0x21d454587528163) (w 0x1d14545885681e7 0x1cba079c0f30bae 0x30fa07ac5d70156 0x3d43a28857090a)) (q (w 0x140588b7b01e6 0x3ce26988eb0426 0x3ca07bce3f0531 0xe4a079c4cb015e) (w 0x1644bc830715ae 0x14079805992ea 0x132c05788eb0426 0x25bc51540af89a6))) (q (q (w 0x3f6445826c81e7 0x280a037c0af00dd 0x175c45140af87ae 0x2be68280af04db) (w 0x233a16eca110285 0x84c00280af0472 0x2ebc4e640af89a6 0x11846878711110e)) (q (w 0xc2c18380af080e 0x1344109800505f2 0x84c0028e8d09a6 0x379c05840af89a6) (w 0x134c1098005015e 0x2c611b8108815f 0xf6438f843d10a5 0xe0e11c82e48213)))) (q (q (q (w 0x2bc3b684d300b1 0x1662698213000a 0x2be71785d70f1d 0x2852068c86d01a1) (w 0x4ac30a40b18162 0x198c46d831e8257 0x3ce18680f2863f 0x3ca084c10909ad)) (q (w 0x84c11e859d0b42 0x1254186832b0162 0x34cc02c830d0656 0x2734406405980de) (w 0x2c626780b080df 0xcb4079c14b05e1 0x542ed8d0885e3 0x23ac058878f17fa))) (q (q (w 0x2c626684d31c2a 0xcac5e9859d1811 0x84c0588199060e 0xe4e6e48ee08163) (w 0xcb4195814b144d 0x1fcc53b82bc880f 0xaf42eb8b3888c3 0xa72236c6c30c5e)) (q (w 0x8e4198814b13a2 0x2e0c05886191aea 0x1c4c77c405980b2 0x8145c440b1899a) (w 0x120c4334495989a 0x4144b944bb89ae 0x3bbc0a241058bae 0x414704450391e2))))) (q (q (q (q (w 0x10f4455453589a2 0x134c268455b8e62 0x23c43f945a188a2 0x168436188db1c12) (w 0x114426989e309ae 0x25d44e6872e8b43 0x16e636188db0bae 0x215a2eccba91af1)) (q (w 0x134c5bd4633820a 0xb7616e87668c77 0xb723accf3f10cd 0x1d6426b86c311b6) (w 0x1c7c67b8a8e85bb 0x226e0558ab68f7b 0x1431d85b905b9 0x1c32464c4d30426))) (q (q (w 0x125c3a948e5939a 0x1b7a485c5d7129e 0xc7c3ba88fd1bbe 0x1b0c46d86630426) (w 0x114426985350976 0x134c109800516f6 0x1b0c18f8d948977 0x1fcc47887668a6b)) (q (w 0xa5c51988cc8dbf 0x1dbc0eb82150342 0x1d742ed877306ce 0x198c46d86df0a06) (w 0x84c00286190d86 0x350a36fc4bb09a6 0x2bca47ec4d70906 0x1d9c433828707c6)))) (q (q (q (w 0x13b458349158fe6 0x1e9445482370f56 0xf8c77e85db114a 0x135c2418a41100a) (w 0x2d0451847a588a2 0x24543d2842d086a 0x84c00284bb0dbe 0xc7c3b346df89a6)) (q (w 0x38a218fc6c30b72 0x176c4e788510342 0x28ac1ec871f0156 0x144eb8a15046e) (w 0x35e46ca84d30426 0x3a7a2dcc32b0bb2 0x4142ed88730b82 0xf8c43882371456))) (q (q (w 0x132c28c886d10ae 0x16e619586df0b72 0x187a25ec9e30979 0x135c50a84cb07c6) (w 0x30c01485128c3f 0x72c14e8297010a 0x18642dc832b038e 0x16e62698213000a)) (q (w 0x13440858bed0379 0x13420dec23709a6 0x6f411e8da50216 0x134c109800502e2) (w 0x6f6195832d0b72 0x42608484830ab5 0x39645f681030951 0x187c11b80d10953))))))) (q (q (q (q (q (q (w 0x1c8c42b8e8d086a 0xcac269886d1052 0x210425487aa8ab7 0x2d045bd44a9912e) (w 0x12a424184d7085a 0x12a619584d3046e 0x1b7e398843510cd 0x1acc46d814114d5)) (q (w 0x28c1ba86df1572 0x8c1b4829d0796 0x17441a781850372 0x97407181070be6) (w 0x36942168b7b04b6 0x2f4c11e861f12fe 0xcac19681710952 0x16e40de84cb0ab6))) (q (q (w 0x6f62698213000a 0x21d2084c10911f9 0x2c6c06144a997d2 0x2fb412781030532) (w 0x376c4e687108ab7 0x304a2e8c2370f1e 0x25fc6d280e30286 0x5c42ad85d1047a)) (q (w 0xcac2698213000a 0x1e3a2adc8db065a 0x17466938711139a 0x16e40de855b0d85) (w 0x2f14756854e837b 0x65419581c70396 0xe7a0dec5b9037a 0x20c2bc84791c22)))) (q (q (q (w 0x353c1ab8409001e 0x148422784d10186 0x17cc2f88505124a 0x9fc4d882991636) (w 0x11e630c819904ee 0x156e6e5843504e5 0x233a25ec4d30979 0xc242698213000a)) (q (w 0x11e451581bd040e 0x134c109800513ae 0x242c26b4479837a 0x84c002863b05ba) (w 0x6f418288c909a6 0x221c5d785d085bb 0x395c68784fd1586 0x233a2dcc2131456))) (q (q (w 0x16e42e8c309040e 0x84c002847905ba 0x146216ec1bd09a6 0x1dc223cc4cb097a) (w 0x267423c8a8b06aa 0x249421685051c56 0x278c30c85f30be2 0x135a1aac4cb09a6)) (q (w 0xd545bd84799192 0x3c04381f10b62 0xa6458d80a30186 0x9dc13f89b113c6) (w 0x84c0028199060a 0xb7426581bd09a6 0x32e065812486ab 0x144eb85d11455))))) (q (q (q (q (w 0xd540de84d30426 0xc244f18478824b 0x3d5223cc4d301a2 0x70c2d04105820a) (w 0x2dec23c810513c6 0x132c1aa81251c12 0x134c109800505ba 0x24644474105837a)) (q (w 0x330c55e8497087a 0x1c4472b84ff0e96 0xbdc17a8a2b0f56 0x84c002810505e6) (w 0x4160de82d309a6 0x187a092c5d50cb5 0x14d40e1c6191a3e 0x4b42fb42dd820a))) (q (q (w 0x4b608282dd085a 0x187c08286190705 0x84c002812d0c76 0x84c002831f09a6) (w 0x187a096c12d09a6 0x347c21a80ab1196 0x186428c872310ae 0x132c2698213000a)) (q (w 0x1b7c24186f485bb 0x70e45686b90386 0x70c2818d1f1199 0x84c002861905ba) (w 0x12ec31941c389a6 0x4b426581c31c12 0x4140de82d305ee 0x72c5e28eac825b)))) (q (q (q (w 0x233c0e1c195038e 0x4b418b8213000a 0x134c0828193032a 0x393c2a742dd837a) (w 0x64c0ca812d062e 0x41616e81bd020a 0x4b626988b909ad 0xc245e583591455)) (q (w 0x5741968e1d05ee 0x57449381050426 0x280c42141bd820a 0x4140de8d7485bb) (w 0x180c2db8924837b 0x1d1c43b82e3063f 0x135c35d89630fea 0x28aa1aac4d313c6))) (q (q (w 0x52c11b8299190a 0xe0e4eb832d0656 0x22a223cc2d3063d 0x73c1ba889f189a) (w 0xafc22d8dad07d6 0x1d5442a80f117f6 0xb4c23c880510ce 0x24bc4b183550706)) (q (w 0x1b0c35c86bb0c5e 0x278c267861909ae 0x41426684d3037a 0xd5428d8de286ab) (w 0xd562698213000a 0xa64179814b0659 0xd547228e591456 0xd621aac10513ae)))))) (q (q (q (q (q (w 0xa641298c4318fa 0xcb4195814b046e 0xfdc1ab8b2686b3 0x9fc27685b10a0a) (w 0x186413b89b10b5e 0xc5a1c1c713099a 0x153c1ac8383127e 0x6f410983550c32)) (q (w 0x13e40084359820a 0x5e44bf8f4f05e6 0x1334389825d0162 0xd542a783590163) (w 0x175c3a24355820a 0x31cc57743598ea6 0xcc21c1c4cd1806 0xe0c515820701e6))) (q (q (w 0x2152079c9d70e26 0x30f42c883d706fa 0xcc478482151d3a 0x17c40a585170a0a) (w 0x26c413f8dfb0342 0x11e608284cf0c32 0x3cc23c8c9b1ba9 0x1af433189df05e2)) (q (w 0x6f44f184d70d86 0x414266835509a6 0x3cc2ad8dc081e7 0xd542698213000a) (w 0x3a8a079c105099e 0x11e60a581471b4a 0x12ee17982f51455 0xcac0a38da50479)))) (q (q (q (w 0x275c07984bb065a 0x3ce1aa81050426 0x1b0c317846d08c1 0x29dc2eb8c0c88c3) (w 0x9147a78b4f09da 0x1c4c17882d308c2 0x1b0c31786630d76 0x1334254894f12e6)) (q (w 0x278c079812d0a9e 0x41426784cd037a 0x134c109800506aa 0x414079854f0162) (w 0x70c23c83308163 0x97469140f3832e 0xc5c079854f0e26 0x2c40ca8193080e))) (q (q (w 0x2c608284cd037a 0x3752079c26d10c1 0xa1c40741059362 0x1d7c3f5881d128a) (w 0x4b421a880c825b 0x134c10980050e32 0xe0a096c0590162 0x26342eb881b1c16)) (q (w 0x6c0decd2b1026 0x134c02c80b1025a 0xdec24a881484db 0x108c1e0428786ea) (w 0x24bc143845705e3 0x135c4c686b90d2e 0x10d413682878906 0x133c407801b1016))))) (q (q (q (q (w 0x207430c812d099a 0x1402c80b10e32 0x2fb200dc4d30426 0x125c407873d0216) (w 0x10d4753412d8906 0x143af8719101a 0x206a136c4d30426 0x135c216843d0be6)) (q (w 0x4b403788ad0d72 0x202438c881d1e1a 0x1402c80b10ebe 0x4d2037c4d30426) (w 0xb34167872d0406 0x1cf417f810b101a 0x11f42418497101e 0x9b440e861909a6))) (q (q (w 0x164058806f1a56 0x6f4406401b8036 0x4d420c809e80df 0x1864143412d825e) (w 0x133440784cf1016 0x1bc38c8435103a 0x84c002801b101a 0x6e02c80b109a6)) (q (w 0x2c14037cac70f85 0x26342eb881b035e 0x2c400d812f8c32 0x164058880d00b2) (w 0x1665a58a148037 0x162058ccc30f09 0x844f34059964a 0xc6c00d8058837b)))) (q (q (q (w 0xa1e3c2899084db 0x384216bc19505ad 0x21da1aac57b0aba 0x3ab21c1c80501f6) (w 0x24743a944079c4e 0x228220cc8031156 0x75c44f443d8baa 0x93c7244461900a)) (q (w 0x11e65928a1488db 0x3aba21ec43d1145 0x2c72d44bb832a 0x35ba25ec011033e) (w 0xc2c613450391e6 0xa740e38e588a6b 0xbe44b78d8f0532 0x168600a898a8ab7))) (q (q (w 0x3f22dcc20b0479 0xc2419640fd87c6 0x187e05c8a928ba3 0x1d1a2e6c5cd10e9) (w 0x143a319cab71176 0x1b1a31dc1af0396 0x3542ad46bd8e96 0x156e17c832d0bee)) (q (w 0x2182363c5d710bd 0x217a37ac72b086a 0x10d43f9472d9b8e 0x10d43a2474b8e2e) (w 0x6e4667470d8e1a 0x39419747a591ae 0xc244d440e5846e 0x21b61d88c8c8f57)))))))) (q (q (q (q (q (q (q (w 0x388a44bc20f1e0d 0x131478848a980ce 0x23262be8ace9173 0x2b2467c5831899) (w 0x41c15840ad850a 0x12562c184948563 0x2892479c30312c1 0x162c48748fd8996)) (q (w 0x6c62c681b09217 0x2b6a487c61913ed 0x21472349158b06 0x24760ca8b0a9233) (w 0x188a27bc58b09ed 0x6641a646238c32 0x12ee2ce84ba869b 0x2e5249ec4ad1621))) (q (q (w 0x162c6f244f389e6 0x13d627a8558927f 0x10fa0d1c4ff0345 0x119c167443f8336) (w 0x37e29780de88cf 0x27ea2acc58511f9 0x170c49e48fd82ca 0x25160ca8ad6927b)) (q (w 0x1e3a4a9c57d1821 0x21824adc65b0bb6 0x2fc0c149619ac2 0xd5c59149678182) (w 0x262e1028dc892f3 0x1efa1c9c7850725 0x1b1c44e47bf81e2 0x26a60ff81f28d8f)))) (q (q (q (w 0x25a24d7c62f0579 0x3d7443049c784da 0x276e24f8c1c93a3 0x2a7a4fbc0ab1769) (w 0x39d427049f985c6 0x280e5518b4093f7 0xd042d64a118a36 0x18f631e8590942f)) (q (w 0x159c3f94a25828a 0x21cc64b87508acf 0x1e1c43b4a2f8ee6 0x28c63bb8731100a) (w 0x2c400580110b41 0x178c17981c3033e 0x3ab20e1c20713ae 0x24922d0c1950396))) (q (q (w 0xf6c16e4a3384fe 0x29062eb82d4946f 0x291e0798b25146d 0x291a527c20d1c55) (w 0x60469c4a479696 0x67c0058011002a 0x10dc3944a6b9cae 0x276c4a6472990be)) (q (w 0x6121adc4ff06b6 0x162c29649db84b6 0x10cc3fb452d836a 0x2ef45af44338fe6) (w 0x1dd23f9c58703d6 0x1d3a20cc8830832 0x29de39587711136 0x6d42c589c109ed))))) (q (q (q (q (w 0x2b1e4b18c4e9527 0x2b3e1c082350661 0x29de4308a770ffd 0x256256bc48309ad) (w 0xf6c42643098612 0x2b6e0e38b6692b3 0x2b763b88cf90285 0x24bc15e8b5117f5)) (q (w 0x59456e4ae18cd6 0x1f060ca87c095bb 0x3d9a573c48d169d 0x35543c54af385c6) (w 0x1fd464b873a8f17 0x2c462ed88609613 0x1d92593cd8d0449 0x10cc4014b398f7a))) (q (q (w 0x3bac76a87688867 0x2b760b58adc96a3 0x396414b821d0595 0x2d660d48dd096af) (w 0x1c0e24187031765 0x2da61678301054d 0xa9a536ca6d1961 0x60a153cb6903c6)) (q (w 0x2da616782cd04b6 0xc8a589c0bb1625 0x2e0e0d088b5916a 0x202a5cac30316d1) (w 0x2e6640a880f1c6a 0x302a5d4cefd1139 0x106c09b4bad84be 0x22ce02688b29783)))) (q (q (q (w 0x2d625e5c1750265 0x6a41124b598466 0x2f3e2c08233179b 0xb3c026800f1619) (w 0x2be2524ca4916d2 0x9ec63a4af9811a 0xafa5f3c26917a3 0x22c2da4be985b2)) (q (w 0x10241ae4beb8112 0x2fee3568dac97f3 0x31da2b6c2450ad9 0x30260d980650b1a) (w 0x29b62c6806714d9 0xb42605c37d0c01 0x14ac2fb4c0d83d2 0x3c08b8b0c9823))) (q (q (w 0xe3c08b8476961b 0x1fc42468c4e871f 0x11ca609c8450e86 0x1a400783f9072a) (w 0xfe62c484ef1216 0x304a239c05d1739 0x2bcc3f84b9d86fa 0x11c2609c7650e86)) (q (w 0x2c324a4c9490732 0x2b40d24c27872a 0x6961b18736815b 0x294239bcc450fc5) (w 0x18d40174c3f85da 0x1ce44f487cc805f 0x146c5ea46358fc2 0x3bfc0e38d989887)))))) (q (q (q (q (q (w 0x2422625cedf0a36 0xd72062c8fd018a 0x3292445c88b106e 0x23f61a18341002e) (w 0x1f8a154c2a90f9d 0x1fa43f087390ce6 0xe6e1d8839a8ce7 0x1162484c3db1879)) (q (w 0xa944604c4d81f6 0x22ec54a8c4c98b7 0x31f61eb88a498eb 0x22c2641c3d70fed) (w 0x2b32054cf050152 0x2cc6d648b18b82 0x24dc6d640b38aaa 0x35fc3b8493794a2))) (q (q (w 0x323e0b582de991b 0x1b8a120c2410661 0xdec35546e38aaa 0x26be4d786c29937) (w 0x1642658c5211281 0x75c3764cbd8c56 0x33065e9832a8ddb 0x205a667ceeb0579)) (q (w 0x3bf43b548ed91da 0x2b860788ae099af 0x1d925bfcb7f10a9 0x30fa673c74316e2) (w 0x1e12675c2ed1256 0xb92677c25703ba 0x27f43dd42e58afa 0xb3c67782cc8f77)))) (q (q (q (w 0x33c647f87a699df 0x305c02481030305 0x28d464d4d099cf6 0x40c0c34d218d5e) (w 0x162c0d58d469a47 0x40c0c182ca9a67 0x1eee4fe87bb11fe 0x348a602c58b1809)) (q (w 0x326c3b84d23820e 0xa5a6a1c7770ede 0x24ac5284d47835e 0x352615880109257) (w 0x20526a6c2f71eb1 0x1b72616c73d185a 0x1c2c06f4d5191b6 0x36ac3b740df8d72))) (q (q (w 0x30b6616880e9aab 0x39ea143ce57050d 0xa626accc170092 0x3b047404d6198f6) (w 0x614010822a9acf 0x3a4a6bac25b052a 0x3a543294d798042 0x18644e54d7b8c32)) (q (w 0x267e4cf86b29397 0x285a6bfc37b0a6d 0x15a41ae8a178686 0x360e4a68a530b7a) (w 0x2b677880ad0eb5 0x16ca6c2c2530161 0xac73e45b39ac2 0x25042248bd89ac3))))) (q (q (q (q (w 0x12c424f8c1d09f2 0x36362de8a17095a 0x1d923d5c16b0f55 0x27e43f84d95939e) (w 0x21543a187650e3e 0x36a626e85f293f3 0x215442283eb19cd 0x2ad42704ce79086)) (q (w 0x50445d8eec956b 0x5417989189b57 0xa6414b8e830186 0x391425d89d71cb2) (w 0x372e0f588ce9b5f 0x375e0f58e671d31 0x2202506c57d1419 0x10ec3474ddb87b2))) (q (q (w 0x5ac1fc8a2e9bbf 0x198411d862d02ca 0xf3c0d084e30432 0x82c37b87c7098e) (w 0x242c621850f1192 0x166c58b8b3d1742 0x2d04551844109de 0x199c3f28839111e)) (q (w 0x196a1e7c51b0afa 0x36c2248bf50aae 0x223c28d83cf17be 0x3ac09340db9072) (w 0x36e06d8e54824f 0x14c421583e70709 0x76c34785910862 0x41b083c107aa)))) (q (q (q (w 0x1a543688655034e 0x85c0fd86270c42 0x1a944ef865f0d32 0x190432181bf04e2) (w 0x27344e789131182 0xabc31341db8156 0xe166e285f286c3 0x111c657802906d5)) (q (w 0x34e21e7caff1a66 0x35e46ba80471312 0x37540ff820b136e 0x162c65784f7052e) (w 0xbe40e143e7836a 0x2bfc53d851087f3 0x13bc28a45318a46 0x36e75b80da8aaf))) (q (q (w 0xf8c44046218a9e 0x1a5645086558c42 0x17dc2f985251845 0x21443108dda8da3) (w 0x223e11a84f68def 0x9b41c086551142 0x199c3f288391032 0x1f924c4c6211102)) (q (w 0x28be41c866709ee 0x9a413d89250485 0xa5c0ff81e905ae 0x1f9418d81b5136e) (w 0x3c4c48a2f0cce 0x151c1e5426980be 0x35e416bc51509de 0xa5c651802306d2))))))) (q (q (q (q (q (q (w 0x20e42c68269036a 0x32bc37b86670fca 0x1892134c6670fca 0x9a42a74547814a) (w 0x18966e2892484d3 0x1bde003800f0185 0x11cc11d84ef0c75 0x15fc58b84cf0416)) (q (w 0x220433387e51a8a 0x9a44c4831b0c42 0x304360851b0afa 0x153c32a88a1017e) (w 0x2fe33387e50ee6 0x3246a28363089d 0x249415a85130826 0x175c2be851b1682))) (q (q (w 0x220433388630a9e 0x192433481a10c42 0x23044e781bf04e2 0x2fc4898bb503f6) (w 0x9a43e380a31312 0x1954450888d0f42 0x740df8cac817f 0x86410b8075006a)) (q (w 0x236c33181450286 0x15f4554401d84e2 0x1a0400e8324806b 0x1d626b8a7d0d86) (w 0x2f7c2778b050cb5 0x2c5c28d855d0ad6 0xad62e48acc8477 0x11ce58b820b0069)))) (q (q (q (w 0x146c5fa8e270cb6 0x153c33387e5017e 0x8ec54089248aff 0x15f42a7851b1c4e) (w 0x2fc33387e50afe 0x71427940bf8d2a 0xc8a11dc591038b 0x763408325003a)) (q (w 0x27a279c10f18a1 0x4d420a827901ae 0xb3c166803f026e 0xc4a2bfc107001e) (w 0x29f2310c6151926 0xf1c1144655890a 0x87c10e82d68cd3 0x1a5600e86ee85af))) (q (q (w 0x1dce26c8c111281 0x11da233c4671cf1 0x1ac51d47a18226 0x6c402f81848f8f) (w 0x96c04182d0830b 0x223612d82991103 0x30a450c99708b9 0x267c59a4a2f9af2)) (q (w 0x348459a499f81d6 0x30645d5864e9547 0x29461698a509553 0x14525d0c5b70be5) (w 0x6bc2984bab836a 0x304600d88108a63 0xf441e5858510d9 0x357c4fe8dd690db))))) (q (q (q (q (w 0x308e26384c50992 0x2bee30c81b915f5 0x31461f283eb19a1 0x16562ca81cb0b31) (w 0x227251fca3f1c5e 0x2f8c3c74c9386f6 0x2a5422e4cad80ee 0x33461d8839c952b)) (q (w 0x3486008800b1c59 0x2c8a66bccd710f9 0xb024f5c9eb19ba 0x15f400f4b23848a) (w 0x31241544cdd8a36 0x312618181588553 0x1b6a6a2c47d1b59 0x28e431049e193c2))) (q (q (w 0x28e647287448c43 0x268e0a289a30781 0x357e07d8a9511e1 0x3b225fbcbf717f5) (w 0x2b342e58aff08e6 0x15a43bc87989aeb 0x395c00a80110016 0x172c6ba8473162e)) (q (w 0x15f400f8aff09fe 0xad656682b50a36 0x1fd2566c10f054d 0x188a6bac6331b56) (w 0x181c60e4dab8352 0x13142638b0f095a 0x131c16e4dd789da 0x16bc0d580109bb7)))) (q (q (q (w 0x308c0238e9b1476 0x186427688cf12da 0x308e0f584c5098e 0x210c6f2c5db10a1) (w 0xcba6f9c4c71bcf 0x16f418585350a06 0x37d60ac88548a6b 0x37de190890105a6)) (q (w 0x342e30c8d0b0451 0x13740b5897b062d 0x37f61188e650662 0x273c0d084ed1855) (w 0x2a3c321865f1852 0x3b246fe83810156 0x3ec6ed88430c32 0x211426487650fe2))) (q (q (w 0x30ae6f984c5098e 0x21543de89231739 0x3074183830509da 0x300c6d48441065a) (w 0x1d9442184c50b82 0x37cc6ed84c9098e 0x16f46d485349247 0x17460b585d08a6b)) (q (w 0x304c12282b9169d 0x1d943f880fb1266 0x1ef215cc743091a 0x17444fc82b90c7e) (w 0x248c615853510aa 0x1d9442188450192 0x13142638ddb0992 0x81c76440c99be6)))))) (q (q (q (q (q (w 0x2bb42e083310482 0x131c5be844b02da 0xae4064871e8573 0x3266f98ddb098e) (w 0x215427682db1815 0x17c47658bd50b6e 0x1f5215cc8210bee 0x307415285051c52)) (q (w 0x17cc26c84411bee 0xae42918ec90b82 0x18fc45689630cf2 0x376c4218619151e) (w 0x13243b287f101f6 0x202c6f984c5108a 0x3b2215cc4c70192 0x2df422585c115fe))) (q (q (w 0x37cc6ed82b90e3e 0x22dc54742b9898e 0x154c4c9837c8a6b 0xebe30c83ae8ba3) (w 0x213c0e785d10dd1 0x1d0c0b48438916f 0x11f424682010406 0x180430185530ba2)) (q (w 0x22dc15f866b0e02 0xd7416d85350e3e 0x16f42df85ed10aa 0x210c42588210b6e) (w 0x13243b287f101f6 0x202c6f984c5108a 0x148415c84c70192 0xb6c6fa42b99bb6)))) (q (q (q (w 0x136438f853505a6 0x210c15c85f316fa 0x1d943f880fb1bb6 0x37cc26288450992) (w 0xae626380c91016 0x215438f82db0a69 0xae42fb8ecb0896 0x3ec6f980c91016)) (q (w 0x210c26288450fe2 0x376c26484c70eca 0x30c0418cf08193 0x39fc75082990dee) (w 0x214447089150b4e 0x112c2238bd50bb6 0x208430c85f70be2 0x376c26484c71086))) (q (q (w 0x14145e242b98192 0x32415c85df0faa 0x30d221cc4c71086 0x360229ac4c50882) (w 0x177c3ea8a9115f2 0x10e429a85f30b7e 0x3246ed84c71086 0xc0466d42b98572)) (q (w 0x210c15c8de48873 0x11f422c42b9898e 0x3944166861501c6 0x2cdc22e45358602) (w 0xbd444f881d06f6 0x5e22e8c2d30602 0x11720bcc25d1d2e 0x34dc07185351b0e))))) (q (q (q (q (w 0x227c6b58c588a6b 0x1abc51a8e3710be 0xb2c0e782050a6a 0x34dc07182b90ba2) (w 0x50229ac4e904ba 0x19e445685d1884e 0xb4c17a881d0646 0x50421283c0916f)) (q (w 0x1b7436d88db0d36 0x22dc16581cf1c6e 0x227c1bd8d3701c6 0xae4264877710ce) (w 0x25440bc442589d2 0x66c2628535084a 0x12a2212c25d1a6e 0x21dc1808e511ad6))) (q (q (w 0x3d3a29ac25d098a 0x34dc29a842517d6 0x34da212c4c504ba 0x36dc43345359d2e) (w 0x39447448614916f 0x14d445b830112a2 0x10940cd84c9098a 0x176c42b45359a6e)) (q (w 0x2b142a7487390e6 0x12d408c80131282 0x240c30982cf09b2 0xc040cd84c9098a) (w 0x20946dc89409247 0x173c26c80bf0bb6 0x96c491819b095a 0x6642fd84250a6a)))) (q (q (q (w 0x2dbc2a744258326 0xc0430a819b0ade 0x20942ed88388a6b 0x16c229ac5351073) (w 0xcaa491c27f04ee 0x254672f8e6516ae 0x274c0d48dd100d5 0x674179895093f3)) (q (w 0x26b64eb89ac946b 0x13242628d4d0252 0x2cde0b58c7e958b 0x17da5abc16d11c9) (w 0x302e14e8b9d9802 0x1f82474c2ff11d1 0x3bfa609c85f0bbe 0x30ae0e385f10b4e))) (q (q (w 0x198c192828b0429 0xc046b5428b8d02 0x30d62a9855510ce 0x2eca34ac6950b21) (w 0xc0c4ae8ad70b8e 0x171e47b803905a6 0x1a445d9c1890fad 0x218423c869190b2)) (q (w 0xa94669447990b2 0x11e45a580050e42 0xe416781cf0426 0x132464e44798fae) (w 0x1d9c01c882508f2 0x2d2c53944799766 0x3adc2648a739086 0x2d2c354861a98b3))))))))) (q (q (q (q (q (q (q (q (w 0x135c4d28de28d53 0x33a42428691193b 0x21643548005099a 0x1b0c23c874518b2) (w 0x23dc16781cf0516 0x1d9c10980390fae 0xf5c64e428b9766 0x210c2e38745090a)) (q (w 0x1426684cf19d2 0x84c47b88590d52 0x19ec4b18bb30ece 0xb4c191867f0d7e) (w 0x11e65d9876718b2 0x16f425884490be5 0x171e42e882502b2 0x2574176848d1255))) (q (q (w 0x2bf44308c130b8e 0x199c47b84c91696 0x33a407f87450fae 0xe423c828b0226) (w 0x135a2e3cbb30ece 0x269433f86bf1bc6 0x210c15283d7064a 0x1aa400284cf0e42)) (q (w 0x33a42e38859090a 0xa2c07f81130e8a 0x84c5d9876708f2 0xa2e3eb88f70072) (w 0x24bc35c86f109ad 0x217c1ba8dca88f3 0x1e3a2e3cdad08b6 0x13b47a282a31916)))) (q (q (q (w 0x306475e8aaa8547 0x210c1bd845707ca 0x38c151885e8d23 0x210c23c85c70d22) (w 0x219c62487448547 0x11e623e8483090a 0x210c23c82a304e5 0x23dc70684cf19d2)) (q (w 0xa2c1c08de90b16 0xa8e3eb86670072 0x34cc0f483690305 0x171e67782cf1902) (w 0x33bc1668c2b0b35 0x1a462c5832305a6 0x10b44588ebd0069 0xa3456a46a989ae))) (q (q (w 0x1a0446d83250d22 0x21844d286a90d86 0x23dc42e80391e36 0xa2c1c087d70cce) (w 0x1aa642c82a30ece 0x1a440858ecb0eb1 0x366c65646918a36 0x33ba378c4930b7a)) (q (w 0x217475e823305f6 0x38c37887590b36 0x1a4433c88ad1e72 0x162c18d885d0a36) (w 0x11e442b847d0546 0xe0447b88590d52 0x1f5c33380390516 0x215c265884304e6))))) (q (q (q (q (w 0x23dc42c86a908f2 0xe414583811bd2 0x33ba151c7d70cce 0xa34169814101c6) (w 0x1a0446d83250646 0x219c6c9878e851b 0x11e62a98555186a 0x269414686ef0b22)) (q (w 0x199c42e85170a46 0x257424385fe851b 0x17cc4d0868d0b6e 0x13a40bf8bd50d92) (w 0x216c23c853307aa 0x162c2ee8823104a 0x33a475b884306f6 0x308c609828d098a))) (q (q (w 0xa8c264876710ba 0xa2c1c086671bd2 0x1b7401c87d711ee 0x2f6c63943d58e12) (w 0x17044588e21090f 0x162c2cd8ebd1832 0xf545968d328d23 0x3adc421837b0d3a)) (q (w 0xa34348886119d2 0x1d9c42e8c231826 0xa8c6f484c50992 0x1f5c333828b0702) (w 0x1c821eac03911ee 0x1a4615285f70896 0x1a44192868107a9 0x308c3b38c13051a)))) (q (q (q (w 0xe046f482a30992 0x199c47b885d0516 0x2d7a145c0390fae 0xa360ee82f5045a) (w 0xdb41e3802506d5 0x6ac6998aff1a16 0x37a42c5828d0f1e 0x22e2012c85d104a)) (q (w 0x1afc42b81451762 0x1c243838aa311b6 0xb4c17b86010e8a 0x2f5427485a70bca) (w 0x10b429788251086 0xa362aa86190b6e 0x33a42418adf15ad 0xa3475b84cb10b2))) (q (q (w 0x186468f88610aaa 0x64c01c8a1d004a 0x3b2c4ae8aff085a 0x17c42db87d70cce) (w 0xd7c288428d91ee 0x1a6429983c109d2 0x18fc32181a11486 0x112c0568145139e)) (q (w 0x4ec151c3d710b2 0x2d2c430855515fe 0x16244218ecb12ba 0x941c0828d0c36) (w 0x199c145880d143a 0xf5601c88f70fae 0x5143a2802f0c81 0x296439080ad1cde)))))) (q (q (q (q (q (w 0x1e3442d844b088e 0x23dc42e8823104a 0x33cc01c842d0276 0xdec1bf837910ae) (w 0x210c02983d506ea 0x2d2c30d88610b12 0x941c08aff051a 0x199c145880d143a)) (q (w 0xbe01c88f70fae 0x29ca029c47311ed 0x14c139428d8f6a 0x210c14684c510b2) (w 0x354464d428d8f6a 0x564430814512ba 0x112c26c8473015a 0x199c47b83bf09a2))) (q (q (w 0xde6674813b0fae 0x3adc42c805313e1 0x2f2427483791086 0x1e3c14682f50c32) (w 0x203450e8025005e 0x23dc3eb86670516 0xdec15140538072 0x21842c484791086)) (q (w 0x33a40298b4b0c36 0xe40128381051a 0x2874017878f0276 0x1f5c333828b101a) (w 0xbe47b85f711ee 0x92430d858914e5 0x1e3a017c02f0ece 0x31ca029c2f305ea)))) (q (q (q (w 0x3064601808b08d6 0x21746f4802519de 0x3aac3b3405380a6 0x162430d84cf000a) (w 0x14c1ed88431d6e 0x11e42c886ef11b6 0xbc28b8523134a 0xe43eb866711ee)) (q (w 0xd72017c28b101a 0x1e3c29081e5075e 0x2bf442e88251792 0x203464580250b06) (w 0x1d5c2df80390516 0x199c017885f09da 0x113a029c8f70fae 0x303c75b8249800a))) (q (q (w 0x14c2918aff17aa 0x322c3ab80250b7e 0x217c2768afd0b06 0x2094145880d005e) (w 0xe43eb866711ee 0xbe05688c0804b 0x2a94045846b07ed 0x95c2d782cd0b6a)) (q (w 0x120410587f28073 0x133c6e64053841a 0xa365eb897a8517 0x6c2151c4c90009) (w 0x172c6b742cd836e 0x65452e43798332 0x24945408b4086ff 0x12942658b62875f))))) (q (q (q (q (w 0x154c0e7854c87ab 0x11e61718c4f057e 0xdce4a084df06e5 0x25b2017c2a9005d) (w 0x111c0d242a989da 0x12062c3854a834b 0x10f2333cb470649 0x2f1221ecea104ba)) (q (w 0x1aa64b08691836a 0x1bc657f8c011a65 0x1f92383c6531bd1 0x3ec3ff47598bbe) (w 0x2a1c0b847d790e2 0x183630686070956 0x70e19681c30661 0x1f961cb81ed1d31))) (q (q (w 0x3c08a882f1ab5 0x26a460f81f2905f 0x103c09b48b9859e 0x27c61818b2a9353) (w 0x84473c804119a1 0x29660f2856517c2 0x38ca52ecb7d0185 0x29c2539cae504da)) (q (w 0x397c0ff80690086 0x841278785183e 0x156c061406993ae 0x1a40c9891d0a46) (w 0x1a612e825b0042 0x9742adc24f1615 0x2a8e1178784923b 0x1e124fdc9fb0be5)))) (q (q (q (w 0x4c127825d07ce 0xf9e02f891d13ae 0x248248ece030491 0x97436089218bb6) (w 0x18ec1d546c184b6 0x23744878d7909de 0x8c14a824f04ba 0x23764eb86190d82)) (q (w 0x2d9c2dc812b02e1 0xc042ce8da51b1e 0xd961b284d08257 0xa5412e83710121) (w 0x2aae6dc86c10052 0x14d65f084930a69 0x14d43c285230121 0x3414a824f1282))) (q (q (w 0x2b5612e89d70052 0x1bbc56fc59112c1 0x176c1ed89a49657 0x3ab41d782b901b6) (w 0x9743608aab15aa 0xe841e540db849e 0x46256ac3570743 0x2f843d184a316f2)) (q (w 0x219c48d81408947 0x176c05f491b8ece 0x19b248dc91b165b 0x38c73b82cf1aca) (w 0x974719801b1236 0x1c340758da08037 0x368248dc0e31cee 0x2d7e4568b478282))))))) (q (q (q (q (q (q (w 0x2ae435988db168d 0x1b7c48d83cb06ea 0x1344439801b1c66 0xa401180a304ba) (w 0x30405e8ae513ae 0x176c68189a48037 0x6c2658e33017e 0x395c28d81e50946)) (q (w 0x1454048852309de 0x275c46e8aab01b6 0x93c12d825d0c32 0xa4060800d052a) (w 0x38cc02c801b8d82 0x3a94111405984ba 0x2c2c05840db9a1a 0x88e2f18c1f1b1e))) (q (q (w 0xeac30a81cb06e5 0x186c5d388b90a7a 0x82c29d857486e7 0x11c630a84710766) (w 0x88e12e824f0445 0x25841ed837d1655 0x34a40a088db192a 0x369475b8afd01c6)) (q (w 0x3ab42d085170016 0x2f40608daf0146 0x275c12e86c1049e 0x128e02c801b0446) (w 0x2a1c24f8a4508e1 0x6c12d861b0946 0x97406080591b5e 0x88c1fc86c1017a)))) (q (q (q (w 0x16846d2800a88e3 0x5ac238811906e6 0x36c11183f9065a 0xa54127825b04ba) (w 0xa401180c1001a 0x1644eb801b0d82 0x1554596885e8447 0xfe632386ee86e7)) (q (w 0xdce1fc83730b21 0x22da1fcc25d12c1 0x145c05183f906e6 0x3684127825d1d5a) (w 0xdce12e86c10182 0x2dba1fcc5db1019 0x148400589410872 0x11c600680910a46))) (q (q (w 0xdca21cc4b10871 0xa54127825d08e2 0x1b0402c89d70052 0x18521b9c01b15fa) (w 0x25042b487c51b2e 0x275c4cd84470892 0x1641118373075e 0x3406080bd0036)) (q (w 0x6e127825d0d82 0x13bc02cc57d19a9 0x2d02111c29504ba 0x157473c839114ea) (w 0x6c009822303de 0x2f5c061422393ae 0x93c11183ae86e7 0x2f04747422384ba))))) (q (q (q (q (w 0x16344df43919cea 0x1bd443f43af80ba 0x4c67089fa88e3 0x2c14566805d099e) (w 0x13bc2c4850f09f6 0x128e00d829504ba 0x20344338ceb0e89 0x8fa29dc9a510be)) (q (w 0xe2c2b8821114e6 0x5da1c5c1e30082 0x14f61048051183e 0x191e087817702a9) (w 0x13ec56682ff0715 0x133c0aa853d009e 0x1b060f1805d021e 0x1b0432382f50715))) (q (q (w 0x78c251853d009e 0x2c1427d8acd0f0a 0x5541d785890a1e 0xa5412784cf00ba) (w 0x6c08780bb0446 0x2cb202ec25d09de 0x88c02e89d104ba 0x25c4145861a80bb)) (q (w 0x97402e8b2d0b06 0x7a44db405d8446 0x6c14a87068517 0xf9c4db438b8702) (w 0xa9a1d7c01b03d2 0x275c1c582c50de2 0xe2e1c083af0036 0x2bfc1b984b90afd)))) (q (q (q (w 0x4c0038107054e 0x17b404843e793ae 0xd5c2538cbf0123 0x128c04886128947) (w 0x4c00383731802 0x15bc57f87848123 0x4c47389d7049e 0x2442fb85f30b92)) (q (w 0x6c02e89d707ce 0x185412e825b052a 0x119e0f784668947 0x1dc444c8bfb10e1) (w 0x21f45fd8868894f 0x129e25383d70ed6 0x129c423826d047d 0xf457f87850422))) (q (q (w 0x11f416780e3022e 0x2442f9860708ce 0xf9c251829513ae 0x93c111838b0426) (w 0x97400d805d04b6 0x119e57f82a6847f 0xf9c048823f058e 0x6c14a825b04ba)) (q (w 0x2922048c05d13ae 0x39da11fc007022e 0x3ab44eb81cb0756 0x6c083824f04ba) (w 0x8460f1821087cf 0x844251c5230f09 0x247411f84bf07ce 0xdc420883b9076e)))))) (q (q (q (q (q (w 0x96c73a85f306e6 0x275c00d8013000e 0x3ab41c5805d0426 0x84612e8091049e) (w 0x17cc06b8415013d 0x96c1c88137026a 0x2442ad40d7849e 0x2dfc489423f84ba)) (q (w 0x18f21c8c7651016 0x213c42a814106fa 0x45c4f184a70eca 0x145c05182cf01c6) (w 0x35a1becead03c6 0x1e141be810700a2 0x93c12e8211047e 0x275c02e82230036))) (q (q (w 0x134457e40518122 0x1440f782cf022e 0x2972028c05d0036 0x2efc19140919502) (w 0x282440540d7902e 0x35a108c74310aa 0x22b433c821107b6 0x30a06bc0a3028a)) (q (w 0x17402882118bf2 0x8fe12d801b000e 0x7bc5cd8e671cf1 0xbb43748553191a) (w 0x1dc43af87330eee 0x39d4730822301ae 0x17402880910be6 0x96c127801b000e)))) (q (q (q (w 0x2e4211fc23f04ba 0x39d411f841b020e 0x97404885f31d1e 0x6c003824f04b6) (w 0x14c2083c05100ba 0x9740f7898b09de 0x41c30a89d7000e 0x2b7a11fc24f0036)) (q (w 0x17dc28b8b5f0dce 0x38c06180a30896 0x18542a9823f059e 0x6c003825b04ba) (w 0x41c028822300ba 0xdf62238db8847f 0x144083823f1282 0x1464eb801b0026))) (q (q (w 0xa9c5078b0d097d 0xdc41d8891d0a46 0x17c41b98a5d0822 0x4c0038bef0be6) (w 0x14061410793ae 0x17cc1538e60847f 0xe3c23a837315fe 0x275c0098007047e)) (q (w 0xbd4596853a8773 0x17dc4eb8aff0f0a 0xb0c08383b913c6 0xe2c1098051058a) (w 0x96c127801b00ba 0x6c2338afd04ba 0xf9e02882c513ae 0xe4460889131b7d))))) (q (q (q (q (w 0x119c57f878505ea 0xb4c4eb80a307ce 0x1741c58051058a 0xe46127801b0446) (w 0x21fc3a78a8b10e1 0x244c616880a87cf 0xb4c0518afd19fa 0xdcc1ab8351123a)) (q (w 0x1c1c8801313ae 0xb0c08383b913c6 0xe2c1098051058a 0x96c00d822300ba) (w 0x128a20dc24f04ba 0x275c756841b14e2 0x93c02882c50586 0x281c408441b84ba))) (q (q (w 0x119e0a283d7115a 0x1d0c4238a8b1089 0x1da21f3c3e708ce 0x1dac3af87330caa) (w 0x10b420d82f907ce 0xee416980a30722 0x14416282c3020e 0x88c02e838b0426)) (q (w 0x97412d824f0036 0xc0c5858e768723 0xb144eb824f0722 0xe4612e80510586) (w 0x1da4191848d1251 0x35c3af87330eee 0x1c04885f30b6e 0x35c2918e7681af)))) (q (q (q (w 0x9ac1698ead13ae 0x1c04885f31cc2 0xb0c0838391049e 0x88c02e838b0426) (w 0xb1412e825b0036 0x174003821100a2 0x2461c8825b0036 0x2bfa06bc44116d9)) (q (w 0xe4404882a71c06 0x96c4eb8051058a 0x14602e801b000e 0x97406185f914e5) (w 0x1a406d8223000e 0x6c00989d700ba 0x1a612d824f052a 0xdbc15388f910d9))) (q (q (w 0x138430389410a56 0x297470185f7156a 0x275c0098007098e 0x1c329823e8123) (w 0x88c0348091164a 0x174028825d049e 0x36e12d82950036 0xa9c51e823f1649)) (q (w 0x1c06d82c3058a 0x144034809113ae 0x93c00d822300ba 0x142034c25d04b6) (w 0xae411f4091964a 0xefc03483af0122 0x1c111805d00a2 0x217a00dc25b0036)))))))) (q (q (q (q (q (q (w 0x146433886115d6 0x18640f78a23198d 0x267464b885680bb 0x26da034cb2d1b42) (w 0x11cc3c2409180be 0x36c30c8edc81b7 0x36e12e824f1d5e 0x359a083c1b51af5)) (q (w 0x41e00d810713ae 0x3a8a108c01b0539 0x2822111c01b13ae 0x267443380510c56) (w 0x2cb44068b2d0a2e 0x146127825d1d5a 0x864330862d00d1 0x14453881170702))) (q (q (w 0x684756850500ba 0xac40f1824f04ba 0xa7406d81070446 0x5dc0a840518036) (w 0xac42648e79008e 0x17608781e313fe 0x217c5b9892b10c1 0x1741698b2d10ce)) (q (w 0x272c15183811822 0xac416789e31942 0x43c009801b03c6 0x97402884cd0992) (w 0x1a600d8ea280bb 0x1a40f18a7100b9 0x146028810f13ae 0x1e5a02ec1471b49)))) (q (q (q (w 0xa7457281b904da 0x96c00d8e4500a2 0x9b477a401b9cbe 0x97400d838101b7) (w 0x4ac743401b9cbe 0x93c12e8c1f0416 0x397c00282f50326 0x41c02e832c820f)) (q (w 0x36a00dc2f50036 0x347421e405d84ba 0x41e02e8ae512a2 0x8d4774826d1699) (w 0x93c195810715e2 0x1741c041078036 0x8d45e78dee80bb 0x176161861900ba))) (q (q (w 0x2c632d85d50161 0x186405882311799 0x2b92058c24f04ba 0xb0c02e80b101b6) (w 0x17600d825d020e 0x172058c1eb0901 0x28aa00dc01b0446 0x2ef202eca350352)) (q (w 0x7bc48c819119ba 0x28ac4ea82f308da 0x178c661805d0c32 0xa6458d81af01b7) (w 0x41e00d829712fe 0x24643cb826d1385 0x41c17c812b9306 0x25fc14c8b1b00ba))))) (q (q (q (q (w 0x6c2f182971986 0x2c6c0958298820f 0x6bc515412b8036 0x25fc02e812b05e6) (w 0x492095c01b052e 0x67427f84f9157a 0x4ac4bf8893032e 0x380200dc1070036)) (q (w 0x3a82083c619046a 0x28aa092c61104f6 0x25bc73281251b9e 0x16b422f8c1c824b) (w 0x8c46d5412b9506 0x188c46881f4828f 0x8c40d48dd1044a 0x41c68b41518c32))) (q (q (w 0x212c18583071456 0x54451588eb0996 0x494185830d060e 0x285c31141078036) (w 0x28ac11881a90f82 0x13f41858609060e 0x345411a80fc824b 0xd945bc40fd8c32)) (q (w 0x8c0b8860d0a86 0x13f430c80bd1af2 0x2e3c77b829d0296 0x41c092898f04f6) (w 0x5de14b8bd10036 0x235c534805f1429 0x9ec5c78ed102ee 0x6c0838125131e)))) (q (q (q (w 0x5de30c89c1052e 0x1ec14186071295 0x187c14c81710106 0x1ee46b82511bf2) (w 0x399407e81b502ed 0x41c00d812509fa 0x21d207ec1071e2e 0x133c26587750f0e)) (q (w 0x2eec1848e2e820f 0x2a24083417798fe 0xf64429886516f6 0x120c0bb81670e5e) (w 0x22ac00d88031186 0x31a4432410781fa 0x3f445588c30906 0x229a0bbc01b1006))) (q (q (w 0x1ae41f585b715c2 0x2dec08487bf173e 0x1dd4267816110ca 0xb8c461848302ee) (w 0x6c40181070ea6 0x932084c0fd1156 0x2e5c03c84010b46 0x1e617184830f7e)) (q (w 0x21920bbc8ef18e9 0xcb449d8923186e 0x1064122817707ca 0x200c45584830eea) (w 0x37ec49d41778036 0x5dc5bd80bb065a 0x1e44d741778036 0xb8c14281771762)))))) (q (q (q (q (q (w 0x200c3a980f11156 0x230c08381090036 0x3c4c311407981fa 0x2bc11881a90f82) (w 0x175430e8988820f 0x94c3a087508213 0xc6c0844177848a 0xe0407e810700f2)) (q (w 0x3c5c2cc41078036 0x3c4c11684f68213 0x3f403c85d504d2 0x78e100894280f3) (w 0x1e61c08079020d 0x78c19541078426 0x38ca0f1c22d0c32 0x78c0a88ee90c3a))) (q (q (w 0x52c26841ef8036 0xb4c182803a8447 0xee6f8832b110a 0x29a412984ef0a59) (w 0x9360da8ea1070a 0x187c06a879700be 0x20b40a38ee911c6 0xedc09b424f83c6)) (q (w 0x2640418579112e 0x1bdc0b880c300f6 0x73c591407b8296 0x2660d981b11636) (w 0xec194824f00f5 0x2644b181ef0aa6 0x24cc43480fb0446 0x1dac05181450c7e)))) (q (q (q (w 0x20b40a38ee90296 0xee00d87f703c6 0x22143a48c5116e1 0x263c6f8830504fe) (w 0x216401d8235121a 0x20b40a38ee910d2 0x51431f899703c6 0xee0a5876b0146)) (q (w 0x132c655882d111d 0x25ac196403b8076 0x26643d807b8662 0xee04c803b195d) (w 0x2662f980d502e1 0x15e41ab83b714c5 0x11c27784d10a9a 0x3f4296821f00be))) (q (q (w 0x6441c2824d0086 0xec0f188e301aa 0x3b44657814b032a 0x18644e084f7046a) (w 0x10e7508253036a 0x28bc01482d71429 0x8d4768803b0186 0x52c0218ea104a6)) (q (w 0x18644e084f7195e 0x10e0ce807b036a 0x78c03dc9d71455 0x84c03c80fd8086) (w 0xea03cc03b1776 0x59c061403b820e 0x243c14e814f002e 0x5440a38125062e))))) (q (q (q (w 0x399411881a913a6 0x10c03c803b01fa 0xee00d861903c6 0xd441ab82490bed) (w 0x347c14b85790392 0x1430c80c3010a 0x27742bc40438076 0x3ab42df844f06a2)) (q (w 0xa740e485f70be2 0xec00286190086 0x10e2f18cc31456 0x1e643e8cb70fed) (w 0x3ab42d38ac304da 0x9140d081c90be2 0xec1c08299053a 0x351a07ec2d30036))) (w 0x10c07e80c3010a 0x178c6618a2b000a 0xec00d831702ba 0x438656))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4427691501835755372583),(2,123160269013145),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(13,1008928925031030967),(14,130869909619371662761017375),(15,15973810371),(17,12282093703),(18,1491030),(23,74960485185573317100707871),(24,136355549462640),(26,16712081584),(27,12175328513094859710491),(28,1094498969231777973),(29,1008928925030998191),(33,343046002621486707490544305334299749785734),(40,76171514118675878886400139),(41,594282856382782349497553248429),(42,25841342079002),(44,136905372745894),(46,68915893003520062222860455),(49,8781650092015765151879),(52,9187505472239016763564),(55,9187573048223659794598),(56,71939794188743398680805580),(58,2028481148541329181534812146778143),(59,12886425686),(60,579423645094077561859459112998),(61,1121496924610199720),(63,8966189605740598313094),(71,7121280982050149761170),(72,932345739925078155),(73,66801195268999683409158331),(74,4612122917624860860447),(76,75264635291013474208153751),(80,7969948301930314039449),(84,2398346975798534291481),(86,100066162573335),(87,136351522848936),(88,1062978719843836079),(89,309520072839559989372977274906),(95,1982578),(98,68009198616277896521695366),(100,1080987620593844302),(101,703177750891737809656326856727),(103,8966144560396730990760),(104,981883686357368922),(107,139104932864213),(109,343046002601130019671146746638719387885702),(110,76473561169208987493032109),(111,106697038655912803757285450),(114,8892402627795620307104),(115,8966099502407942750342),(118,16644243480),(119,9335147007963584495797),(121,16644964464),(122,1116976276310319127),(123,65893209479055873278173322),(130,1089975026156232870),(132,72846562286363827552772269),(141,981886983952629915),(142,73450287164278607306702986),(143,981886983818403975),(147,10478313633852252479517),(148,564566551271195428713596698780),(149,1099011914909606109),(150,465519862336850895076083253388),(151,8228112648619571208256),(152,3579078225698459213853),(158,10552591572333919191146),(163,8228121661317324333225),(172,1139547611231649980),(173,136905507086517),(177,136904298455193),(187,6369129756311500936870677155897403),(188,8966099507358228242570),(189,10994736881380184383498),(190,282280554095039643588122443794),(191,23757471843),(192,873790146729820294),(193,873792345753075846),(194,512565815771121345115649622159),(195,124804368777350),(196,35737819275295),(197,14905419600110310195234),(198,131956025802831),(199,873793445264703622),(200,873797843311214726),(207,107214464712872),(209,76473598089726430331551910),(210,136904298848457),(211,1324087979945549830),(221,819750800968704134),(222,122059683455111),(224,8892199938323725557814),(225,9298280515572252205216),(226,4427691486990737702946),(237,1338198536158800365239070529739607132325797913),(248,837765199746654346),(249,1053937981860438154),(250,1053944578930204810),(251,1053944579064422538),(264,1121499123834839206),(269,211692274780987414),(272,453131392454262399038860419101),(285,911160140858078901958682705954),(287,67708073929989314959261830),(288,1121515067424448672),(291,596759038434490535833037570217),(293,7017998479299053705295266750611462),(298,846779546430816403),(305,837769598330101906),(306,481918149437284378),(307,103915324973103),(310,106115153797167),(311,15973605535),(313,131947905597519),(314,63140865398124028221031242144504447042),(323,76473745663674068514472104),(324,842259452384034902),(325,842273747377438859),(326,76473745663674070125265049),(328,1139547611231772854),(336,981871590655615111),(340,73450914515725943349526666),(342,8080601748622762098766),(346,1139547611097399374),(348,131956496654414),(356,138554572243041),(358,113811198918791),(362,9150639005139001606187),(366,16644685902),(367,75264044999740252650471581),(368,1103507265045233832),(370,16174678185),(372,16644571200),(375,2515266397298923014271456770277404),(376,1504250109868236874),(388,869290946961080477),(398,2398346976348290105366),(399,14020647024826014990396),(420,1805998431794724930),(422,9335169496821240537242),(426,76473450479738993033724076),(428,16644276252),(429,1139544311757291745),(432,1012665177679264893948108488729),(435,133606434652190),(437,113263121064070),(441,5050884557558932928429125058838662),(443,43435205845018),(444,9335174029561348718773),(446,16711950537),(447,131954281717937),(448,1425454),(449,9298140900131283918875),(450,1121515066753458342),(455,8191345281055344517259),(457,76472970675220451356410024),(461,1053963823470985419),(462,981897982156300426),(463,1053955576194228362),(464,70730204160229230425260170),(465,1053962173398212746),(467,122606217510990),(469,1026919682966642856),(485,113813011087502),(486,76473561164692741804105885),(487,9187491971885495083177),(489,71939277553795349765021835),(490,581900735316453022437379367069),(500,1071985917487882413),(502,238048629981240),(503,12470512451469814947858),(507,119860996235410),(508,12885844032),(509,133055538421906),(511,16711753881),(515,9298280542513306984598),(530,5132043911673192086503807662874797),(537,1117015865373171770),(540,1139534414541709485),(543,626472924403008482675168485530),(545,8412728726838417309849),(548,9187505493132019597506),(550,981886983952621703),(554,8966117539901095518355),(560,9298212957725321977899),(561,76473450425691949281681563),(564,8043694749126906568850),(566,8633945524040772264110),(567,1071984268556034183),(568,1080987066072694873),(569,16712081581),(572,63144699065729541132234931429791997978),(579,73753441096016232439054523),(583,563008781655957551),(584,824256592706240543),(585,1139543211641364653),(586,133606435012781),(590,1058469622188753101),(594,8412710713539151020189),(596,16644784218),(605,1121529364297031849),(606,1026919682631073959),(608,1094477526070509718),(609,1135028616763613340),(629,68917073743771113484451993),(631,16242262243),(632,131955221332032),(633,1058448728715944075),(634,33853944816845430664478764),(635,106664910258351),(641,9335151511563211866289),(652,122609438769182),(654,72846562340434513287987376),(660,6751918194281941524511),(662,9150666048727602815144),(666,9335142493366559137965),(671,1071980970021150855),(672,76473561196237182259921067),(674,1076485117055426698),(675,1012654900665982928595003195398),(679,2031858),(683,1090001967412461734),(684,1058466322848465038),(689,65893393987040002270527634),(691,1116994972370542650),(694,11585361481450796834863),(696,1135039063399416012),(697,1135039063399415980),(698,1080994218401956012),(699,76171219038350535756120285),(700,1135039063399170220),(714,132507124990121),(715,190771374579741),(718,139104932995265),(720,1135044011536818345),(727,133605830926517),(729,73753441132045579616444594),(732,1080994214576505000),(733,136352327458880),(739,5050921699084768174258539610890394),(742,614084152805609036579018039327),(743,1117027414004367540),(744,1288077327754059802),(745,1135043461982617780),(748,16644685921),(752,1801505829296980022),(754,8633923006042299809964),(755,409863304245633055),(756,74962440810697946293829812),(757,76473745663678469447049394),(764,1121520015226888345),(775,1071985919098724522),(779,199568541573167),(783,100617461899411),(784,626470506440747350063704391836),(786,1121528810648805542),(787,15089887040847405711394),(788,73450656274819708553101480),(790,3514655),(791,3547451),(792,309519165923766794971811274812),(793,10552519480646496935958),(794,6369256027706776000641441565368346),(796,3416349),(797,1071980968410489001),(802,1121529912374952103),(804,14499591230488700059682),(805,14647165183078376472610),(806,123157516910679),(807,76169411027718040785748122),(808,1013416029702013070),(815,3481903),(817,3547439),(818,68915929865478613935382674),(819,35737886253082),(820,71939314447281846440288422),(821,3383611),(822,851233662061707329),(823,9003105606937009897652),(825,41875550224940676663520618621694238746),(826,157788307726395),(827,80273610948675),(832,3547457),(833,12765561280205473407007),(834,74962256325243357290086542),(835,1787984033285242946),(836,3285347),(837,3285357),(838,1824012830304206914),(839,1837523629186318402),(840,133603213631663),(842,2292179711696885356113830747586591),(843,3383631),(844,3481935),(845,3514703),(847,76473745663674069454127261),(850,3449175),(852,1080966727188471920),(853,13356005721448725102666),(854,23287029786),(856,3514715),(859,711649014735487006),(862,810742502202245148),(863,3514721),(866,1080944184179867760),(867,16644915306),(869,562985691508891674),(870,123709756276893),(871,123159866613912),(872,75264524628593670587252930),(873,1139544311153205436),(874,9298276025712023183453),(876,122601586933790),(879,1134990677303369817),(881,896306371543924372040243961903),(882,1058442130840871051),(885,1139543212648267957),(886,264948790484262719457119920175),(889,32040223987483365108965386),(891,86871620378763),(892,8781663602815117344928),(893,29058670652),(894,1085498364765012141),(895,119860996235443),(897,4612208489316584456252),(898,12282282035),(901,3383659),(902,702645111263797276),(904,810742502202212376),(905,133602944999571),(910,71335294353921087464898728),(915,157236001824799),(916,1053925883809448025),(918,1053965468308422745),(922,1292566082363998234),(923,131955221250102),(933,837753100084912186),(939,9187577560622870315190),(940,133053121708119),(953,626472923923402159903175360681),(956,136904365957321),(958,819735405792378934),(960,837749804301860922),(961,864771402066083904),(962,1026919683100868776),(965,1080977170065604742),(967,98967590600790),(969,981864992377716826),(972,64080595611984007657504902),(973,123709957603421),(975,1441187618846343197),(976,8191345281055143190687),(977,1139539910891774106),(978,873798943695323274),(979,8633918497494601515146),(981,1085491218207842461),(983,175926223003677),(986,1794255),(987,139104932790453),(988,6973711533059362496566),(989,73449401725068867697614982),(990,5801279234161443803774831741747231),(992,1089973376687399081),(993,16712106153),(995,589321725353208649169840980102),(996,1139544311153000629),(997,596759038582136555363808903362),(1003,8855419042361449373723),(1010,1058470171138973835),(1017,76171182131326297667141807),(1047,70730351788226114403811475),(1052,1982659),(1081,16242131034),(1088,842273747041968275),(1091,1053941280395296874),(1093,1080980472493310064),(1094,102816619511955),(1101,10551929455767118389273),(1104,1878051077896093722),(1108,932341339932188702),(1110,3383583),(1111,21542199318),(1112,1121529914053034165),(1113,1071978770997797003),(1114,292766964282376230),(1117,1288079525166702614),(1118,86447346669393529881427990),(1119,76473229064756467697295516),(1120,35737886253078),(1122,133606435258566),(1123,3383599),(1124,132506319249577),(1125,23689682966),(1126,131951999328286),(1127,133606435012778),(1129,74962256325244460224544966),(1130,4169450608248966889514),(1131,873798942822842502),(1132,8781650099164000411787),(1133,3547423),(1135,76473745654672369502593229),(1136,113261912186958),(1138,10552240255272455757852),(1140,851283145185796182),(1142,8855301932278463569979),(1143,12282380311),(1144,157236270161951),(1145,1139514620849135674),(1146,16644489303),(1147,2031798),(1149,166033436925999),(1150,133603750527158),(1151,8965991420966902775942),(1152,1441220604597854264),(1153,139104596893867),(1154,292766965087682586),(1155,139104396075177),(1156,8855491099953272840235),(1157,127558516924591),(1158,1085473625216540847),(1160,1139547611231568050),(1161,35738154688534),(1162,1094503917638238408),(1163,1013431975439237273),(1164,103366643605651),(1167,8191286710067912761498),(1168,80273610948723),(1169,133604757184693),(1170,16712106225),(1171,132504104542368),(1174,707150362641645626),(1175,3383643),(1176,3579082731499056414794),(1177,3416379),(1178,2580767),(1179,309519165923766794971609792538),(1180,1134987379708313724),(1181,9298028310144358809756),(1182,76473524289237686672859340),(1183,8375632554165831827623),(1184,9335079445721964413122),(1185,1071957328440713386),(1186,1139547607406141609),(1187,986403777450582091),(1188,67103500542408132340056203),(1190,16980418780),(1191,16913465468),(1193,9187563984943204278331),(1194,12886392896),(1195,12215107614),(1196,128656685801578),(1197,133052987965608),(1198,16912924796),(1199,16107962574),(1201,3416445),(1202,981884780364947479),(1203,7158160953350030549130),(1204,16644833376),(1206,71032730835103358228185226),(1207,16980418748),(1208,15973752991),(1209,16644522042),(1210,16644292638),(1211,123709622239385),(1212,71939720343215910304735430),(1213,139104933011672),(1214,1117015317832204385),(1216,133606032556210),(1218,23689961532),(1219,131953610063959),(1221,1067478468093370536),(1222,16241918016),(1223,132504104698031),(1224,1139547611231699122),(1225,133606502391978),(1226,15973753039),(1227,3416411),(1228,133606435078322),(1230,16241623068),(1231,37782879876059934434238486),(1232,1139547611231748312),(1233,355825057190371350),(1235,71939277553793149131014278),(1236,66498779342142890883367052),(1237,1139543209829310624),(1238,229),(1240,103916131229862),(1241,990912328639307915),(1242,127556637876399),(1243,100617059385486),(1244,999912929012080779),(1245,1134992872366907451),(1246,8929061886975671803965),(1248,15973507238),(1250,116560246309013),(1251,1117015865843703855),(1252,9298276039463033012434),(1254,157236001497113),(1255,25841073643542),(1256,16107814998),(1257,8781519474430888452238),(1259,2040037),(1260,4611978784842518355990),(1261,7158178974346951868550),(1263,3481969),(1264,199566662647878),(1265,1135030266030686301),(1266,139101979648157),(1267,122059683381383),(1268,94905289007684416478355482),(1269,42041663159608489037454554040161132748),(1270,409860555399381023),(1271,14056981996249688064074),(1272,1139513522008613021),(1273,1135037413930401964),(1274,8781650092012610896007),(1275,391839008923312153),(1276,4827723575302706235039292648046726),(1278,846779546028187787),(1279,130304678666394),(1280,91812375289878),(1281,75264524660127665212891330),(1282,6641548528247993712786),(1284,175930249584669),(1285,35738154819626),(1286,136905372475567),(1288,9187564045425471922370),(1289,1053944579265749130),(1290,16107815009),(1291,16376553667),(1292,175930249584699),(1293,8265136746105329164440),(1294,136905507012789),(1295,9298244486775166017692),(1296,9150422825756194070571),(1297,1071985919098314891),(1298,508966138500341782),(1299,100617193595030),(1300,1071985919098216587),(1301,1026921332435419304),(1302,131951865110556),(1304,708177872841491411419981119575),(1305,136905372442805),(1307,16644685937),(1308,1288115265535729692),(1309,1071960626908471438),(1311,626472622171621156102163824760),(1312,9150639005139001335851),(1313,3416427),(1315,2031838),(1317,1121520017038639257),(1318,71939757254709658328088714),(1319,623994324130726197704858771626),(1320,14020376745075893166172),(1321,1139547611231781084),(1322,131954280882240),(1323,139104664576182),(1324,626468692314013039590217482413),(1325,7084252354570109820987),(1327,7084401006900703273116),(1328,16175055055),(1330,104576031414278396255133725),(1331,8412728729038447247554),(1333,8781677113062565707944),(1334,7637740263871517638790),(1335,1094477526070542490),(1339,86447051377357769156001904),(1340,131956362403937),(1341,119310837670022),(1342,436899747295928380),(1343,133603213631638),(1345,133605831188693),(1346,8966135555399117086874),(1349,3579078226246335963158),(1350,999919527894032538),(1351,1288077324264357913),(1352,1094498968359362743),(1353,12282364079),(1354,1292583126337929242),(1355,1139544311153000630),(1356,851279846114009238),(1357,134156727967954),(1358,1292566082363932698),(1359,26296350451642499535708185),(1360,139104597278893),(1361,72846193157825370428661928),(1362,133605831123122),(1363,986391685037965471),(1364,5050921696969258661389631197773978),(1366,1585320401323089943),(1367,106115489833113),(1368,32342160285471893740576790),(1369,355825057190371354),(1371,1288061931101593622),(1373,9335061411529963667552),(1375,986376289995956366),(1376,100616656593031),(1377,71335294344913888814252206),(1378,68010305470477310037950632),(1379,15385147566806989758493),(1380,102815746965565),(1381,8966176068551893532811),(1383,132504104468526),(1384,139101174235293),(1385,106115422724249),(1386,70730204187252477456924810),(1387,1585335794821455960),(1388,139101174210713),(1389,8855306447427124650144),(1390,86447051553017398090276976),(1393,123155503849561),(1395,1032515441575152628214060523546),(1396,1071978770998050951),(1398,123708011675801),(1399,1121529911972389045),(1400,132504104698025),(1401,11585118260681968443421),(1402,1121530462869053618),(1403,1288077325875011610),(1404,14161469587),(1405,1017936123614609543),(1406,1925342),(1407,16711876777),(1408,16175055023),(1409,16175161566),(1410,1121527164267061417),(1411,1121529913046130869),(1412,10552519497145681133599),(1415,73450951463258936370118850),(1416,16107069552),(1417,6752197464743073595422),(1418,76473561164708137047490754),(1419,16712081644),(1420,123709823869144),(1421,12282380423),(1422,123709823844559),(1423,123709555335328),(1424,1418702609883824188),(1426,1818831),(1427,71939720181063231424790694),(1428,9335151511563212128460),(1430,1982551),(1431,4612172457219889520669),(1432,1121529914053034197),(1433,1022417731398590602),(1434,104576695564619044209549341),(1435,123708011618461),(1436,708163969013848120577982390350),(1437,1053937981860438159),(1438,9298280541963685757149),(1439,6752071330963258826783),(1440,16712081624),(1441,13356465095208189386826),(1442,1135029716341719137),(1444,1022417731935420554),(1445,1974494),(1447,1032515441575152628765896966170),(1448,981871590654828571),(1449,74962367014719950161551558),(1450,3394610782210705539094),(1451,708169711669759217893015543836),(1452,8892402600856377434251),(1453,76171182144862937690120394),(1454,9298253519816232632522),(1456,16241836119),(1458,157234122448925),(1459,1080970025119318176),(1460,58639839069354975732777094),(1461,15772426447),(1464,12765709898993713274909),(1465,136905372442797),(1466,544757697290793403921059741836),(1467,7383693401798483610300883088785451),(1468,9335079443521531822237),(1469,136354475475033),(1470,136905574064281),(1472,14020088509751939129436),(1473,752136875925692458),(1474,76171477315286115313942738),(1475,96768768688297),(1476,133606502392010),(1477,66497856824778177679360139),(1478,12282306710),(1479,9335151511563211907253),(1481,1085496717980573866),(1482,626456299680560257235109888134),(1484,856725237389638869256136818714),(1486,1121523864390131863),(1488,16711876725),(1489,130857051955366),(1490,819750801304248454),(1491,1139516821147566234),(1492,74962034432815491925270559),(1493,1071980969417171119),(1494,1094498968963309715),(1495,157787099717679),(1496,1585335794821431325),(1498,25841342078998),(1499,9335169524304802873450),(1500,9187573052623585460403),(1501,106114617516192),(1503,9298239962829606625341),(1505,138554640253129),(1506,133603213631654),(1507,139104932995307),(1508,8781695138456325701800),(1509,4543804502870635771214118203359380),(1511,1085468127255675049),(1512,139102986346675),(1513,131953543487662),(1515,9187505488733100589209),(1516,136905372664009),(1517,1099011912359174291),(1518,13624508557),(1519,139104932921525),(1520,1139539913106481325),(1521,1139547609687875765),(1522,8855419025868774957083),(1523,9335142493365619548306),(1524,11584848044703789326362),(1525,133605830647955),(1526,842273747780214938),(1528,1139540462862180509),(1529,1139539913106366621),(1530,136905372663977),(1531,557140121030885110659537952794),(1532,8412692694742863511746),(1533,3948017612972643049498),(1534,73450656261288018413158559),(1535,1004388484850630684),(1536,119310837670039),(1537,136905506881717),(1538,136904365695145),(1539,8966176069101918019757),(1540,70729798237272470224715911),(1541,9187523497083960484006),(1542,842270998598467723),(1543,133606435135689),(1544,8265145753304180457519),(1545,15704965226),(1546,1067475172176052429),(1547,1094478076094898330),(1548,1121529911972421813),(1549,132507124637869),(1550,1099011914909565140),(1552,1139547611231617225),(1553,73450914538247790918066351),(1554,74962367014719950161510598),(1555,8929224051203115540619),(1556,11142887376095554420783),(1559,1657461568445489260),(1560,1080994218401956011),(1561,116009685147786),(1564,1094477525197996179),(1565,113261912268854),(1566,8855491099955487432747),(1567,114852565058373786924490781),(1568,131953609793590),(1569,75264524673635164821766338),(1570,113261912399926),(1571,1080963972637253686),(1573,9187564047074604794030),(1574,12765561280206010277919),(1575,14020088505352482938909),(1576,73752739939530917873901651),(1577,4464548965583463874585),(1578,133606434906293),(1579,35738154688538),(1581,292764214429425686),(1582,1121524412534620214),(1583,8412728729037172129949),(1584,68917073752784910211891357),(1585,1639378441600868396),(1586,1441187618846318617),(1587,819754099772031030),(1588,3579082731498989117471),(1589,133605831155925),(1590,133606435135701),(1591,67706930159798051551756436),(1592,1071977121730609294),(1593,119861331779730),(1594,3394610782212584628246),(1595,71939720181062681064751242),(1596,1071984269831037097),(1597,119861331779735),(1598,1135039055814991951),(1601,1008908578696323130),(1602,136905372377267),(1603,139102986313901),(1604,113262180835386),(1605,1121529913046163637),(1606,8855491084563197567006),(1607,75264044999740252650741917),(1608,102266795909178),(1609,9150638968849547518027),(1611,157236269932573),(1612,131956429013022),(1613,109412398870107956041179215),(1615,132504104591533),(1617,873796744135131270),(1618,8966135548799832473746),(1619,71939720181062681064857742),(1620,123159127662688),(1621,131956429406304),(1623,12282355862),(1624,76473745618638075261067458),(1625,8781668101465398689926),(1626,130305819254922),(1628,486447588594638895),(1629,35738087579677),(1630,176479200444520),(1631,76473561110659443088392348),(1632,1080970026058948782),(1633,1876088),(1634,581899224122280501407271682186),(1636,130857051480199),(1637,123157785485370),(1638,15975704559553589141546),(1639,94906506713487256108621874),(1640,995415378242396298),(1643,70730425300422352389496879),(1644,1121520017172856985),(1646,16712081603),(1647,837769598330101899),(1649,8191075032089131860107),(1650,1121528814340243657),(1651,856730677555827116400691798094),(1652,14631223386),(1654,8855446074957014769753),(1655,73450656103665879947215002),(1658,15033876576),(1659,7600896314770914394139),(1660,8855274911783164182555),(1661,15033172023),(1663,123158188138560),(1664,1080977170870575134),(1666,131955220553814),(1667,8043735295270669844679),(1668,73449401725068868234485894),(1671,837768498281513018),(1672,986391134678106271),(1673,96768768688270),(1674,71939498793112749145948328),(1676,1080977172481187894),(1677,4611951758295274070038),(1680,589328374629706489465985630350),(1681,1022419930287661190),(1682,113260301787166),(1683,810742502202261534),(1685,864790096045736000),(1686,113262583488576),(1687,824256600088977543),(1688,72844938756707060769087634),(1689,136902486646953),(1690,123159128309824),(1691,102816283992218),(1692,1071980969953902726),(1693,1094505567106941094),(1694,76473487157030168680571050),(1695,121510666330258),(1696,71937949244090909535092874),(1697,7342856270845887489854323978526750),(1698,12766142253354638237722),(1700,8412557569709195894923),(1701,1139539913509036205),(1703,1121530462668038296),(1705,8264857502583775559738),(1706,8634058098081557733406),(1707,1080983771161567322),(1708,1094478076094898315),(1709,70730351788228314701971594),(1710,138553499172988),(1711,409872651033993247),(1712,13356163207),(1713,927825093706129432),(1716,123155503783960),(1717,1139547611231781052),(1718,106115422920864),(1719,9335151511563211866284),(1720,113259899002904),(1721,123159127982104),(1722,10552519497145680912406),(1723,131957099675727),(1725,8228090126223656927371),(1726,9298276039463032750258),(1727,13355929156955451023402),(1728,1013432525933666450),(1729,76473745663681218024734920),(1730,8965941876972485673080),(1731,9298212923638247186507),(1732,1085496717980590253),(1733,1067475718978773158),(1734,9335174031211086225629),(1735,139101174456496),(1736,16175169712),(1738,7600770169993567715350),(1740,1121528814339752105),(1741,136905574195369),(1742,1085498367650685097),(1743,10604142622),(1744,16241639454),(1745,9334980339584811745358),(1746,106115422855322),(1747,65893320177501174644793375),(1748,1121530462735163553),(1750,12765628834750780792858),(1752,1139544860908757149),(1753,13355929156955920621615),(1754,123159128227927),(1756,16711876809),(1757,9187577560622870315189),(1758,8043708269824413597895),(1759,131951999180830),(1760,927825092632322126),(1761,60150922525369571753476231),(1762,134702456807590),(1763,8634085116382599127127),(1764,1026919682631098536),(1767,139101174358189),(1768,1071953480082833547),(1769,1080950778497720350),(1770,1089973376687440038),(1771,76473524266714740599529666),(1772,76472675504789026187223188),(1773,136354543165518),(1774,129203220398110),(1775,123314123386405014953541657),(1776,1071984816164249742),(1779,16242032718),(1780,1818799),(1781,106115020071065),(1782,8191106557836413485191),(1784,139101174407344),(1791,1071985919300157646),(1794,1094475325906346131),(1795,13356005721448725102634),(1798,15973703839),(1800,71939794188743396533059756),(1803,1103480874954039442),(1804,1090001967412740294),(1805,1099011915781652647),(1807,7158160955549053763722),(1808,136904768463029),(1810,113261912268887),(1812,133602945179814),(1816,15033327712),(1818,12765628834200420999194),(1819,13355924648408021327914),(1820,9298244511517399384205),(1821,1139543212849234093),(1822,15101288623),(1823,8043492070650799120522),(1824,1013430877135913114),(1826,132504104689837),(1831,133603213631657),(1832,1139541010403442861),(1835,124806650757288),(1838,8412526040113757872262),(1839,106115422871725),(1844,15101190319),(1845,123615100178952994481725446),(1846,1012654900665982928595003260938),(1847,8191345281055143190685),(1848,1071980420265492622),(1853,1094478076094898346),(1855,133603213631623),(1857,8412557571358731853959),(1858,123155906158622),(1861,139104932831445),(1864,8781492450084345192587),(1870,76171182144862937689759914),(1872,12282380463),(1873,1026923531660001430),(1876,133601266843678),(1878,1135044011537268916),(1880,86869069873182),(1882,123708011577497),(1883,1843407),(1887,8043708243427744768027),(1888,100617059377302),(1889,846779546028318867),(1892,927840490828922958),(1893,139104933011688),(1894,9335174031210079535316),(1898,981870484633411611),(1899,1288149350664855583),(1900,8265123242997524987979),(1902,16175186149),(1905,83566574952471),(1906,8633913996085943459883),(1908,1008905284121591904),(1909,711654509138894875),(1911,837756402310529047),(1912,100065758928919),(1913,157784281145373),(1915,139101174407328),(1918,481935191867514911),(1920,981891933634019483),(1921,8191075032088930541703),(1926,1103488573884522677),(1927,134705208270944),(1929,138555110088899),(1930,1099011913835569335),(1931,1067475719515660461),(1937,100616455266439),(1938,12282175623),(1940,16107962454),(1944,157240296464410),(1946,94012606742575),(1954,1121529913650045097),(1958,15034073174),(1959,1094498968896159890),(1961,589330187723269991831885389990),(1965,2213875024314985824278),(1970,122610244132950),(1971,11584825526706189361181),(1973,139104933011625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576518 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c0d685230399 0x10e2f18cc31456 0xa5c2f885a70c75 0x3f60e381cb0b42) (w 0x330c51586190086 0x3f419840438bc6 0x330c51586190086 0x24d466740438bc6)) (q (w 0x1d243b588691136 0x3f63fb872510b2 0x6c51589450085 0x32aa021c5e31986) (w 0x8843a441078996 0x1dac5b3815d0296 0x64c083886913da 0x6c01d83810fee))) (q (q (w 0x53e2678ca8824b 0x22142d385fd185d 0x68430a82971baa 0x197c341821908fa) (w 0x190c1ba899713be 0x23c41f4854b0c7e 0x7fc105861919ae 0x1fdc43f814f0ed6)) (q (w 0xcac00d803b0702 0x21a20a7c04305a6 0xe02083c14f020e 0x68401d814f939e) (w 0x91414c80a3052e 0x5460218107024a 0x5443b5814b16cd 0x41c09282450532)))) (q (q (q (w 0x306c02181930076 0xe0413680430c32 0x271c1c040438076 0x10e02181078076) (w 0x10c787892512d1 0x49601d838104da 0x22b407585d116e1 0xd9c646414b925e)) (q (w 0x19ec4b186050296 0x5462468b2d0cf2 0x39ec12e804901ed 0xb4c39d80f7982e) (w 0x22bc0b8c3231432 0xbb418f8150833b 0x52c4b187750ebe 0x12342eb86790cf6))) (q (q (w 0xb8c07b87ea82a3 0x52c31b812705a6 0x54450487cf0ebe 0x114459685df0246) (w 0x155458b8816824f 0x11a409b414b8aa6 0x307420783f30816 0x357a0a8c4ed1536)) (q (w 0x6b61ba875f07ca 0x1ac40a0842708b9 0xb04338862d0363 0x3ec0d685b5048a) (w 0x18a40d6c1e50fd6 0x73c1ba8b05160e 0x160c4c98b8909da 0x2cb42a9814b102a))))) (q (q (q (q (w 0x1f3c2eb881b08a2 0x52e3af88130bbe 0xdd43af81cf0359 0x2c144098629092a) (w 0x206c2768b070b06 0x11442ef87cf0bae 0xd7c55941ad965a 0x14843bc88c51016)) (q (w 0x1fac2df80fb06ba 0x83c1068c0702a2 0xdd40d6854b0c1e 0x2c145838629092a) (w 0x1144596858309da 0x177c3e785d71036 0x6b63af88091026 0x1b7436d88db0361))) (q (q (w 0x3bf41c041b18a6e 0x202a0f1c58b039b 0x1340d8837b1ce2 0x20544db8c77039e) (w 0x6c62ef87cf036a 0xa5a0f7c1a518bd 0x19402f878304be 0x177c3e781b5165a)) (q (w 0x2e641bd82f0843f 0x265c34c821f1016 0x6c40a1863f0c86 0x78c4088efd0f62) (w 0x114415b80fb012a 0xbec69541b1902a 0x39fc68441e38bca 0x393c0f182ff043f)))) (q (q (q (w 0x6c43f5825d0d22 0x20243af814b035a 0x2cb42ef873d0f9e 0x40c08e414b824e) (w 0x114417f8c171ab2 0x3cc208ecb2d04ba 0x5c433c8299115a 0x474399864f01c6)) (q (w 0x52c09385fb08a2 0x476596825d0332 0x5c61f184730fc5 0x11642aa8693006d) (w 0x107413a868708ae 0x135c1eb83dd085e 0x176c35986c30e12 0x177c3ee87d10bae))) (q (q (w 0x5c43f340378906 0x177c08e87db0bae 0x33bc00e838082e3 0x50c3ad41ad81c6) (w 0x64c46d81ad0bbe 0x1dec3e8875b0336 0x177c59682ff0fba 0x1f4c15c82de835b)) (q (w 0xdec24a8c128363 0xf040f1cb2d06ea 0x5a40d6869d0362 0x1d6c0cd84291de2) (w 0x175c2ef87e708e6 0x5ec2aa823a835b 0x195c32c81a70002 0xb9c0df86490c96)))))) (q (q (q (q (q (w 0xc941918bb5139e 0x22b433c864313be 0x78c5a14001828a 0xaa43ea8cc90fc2) (w 0x6dc734822b1bd2 0x162c0ee87bb13fa 0x18fc52180010702 0x11cc3f181ad028a)) (q (w 0x1f743e982ff02e2 0x1d6c3f3877b0e72 0x175c2ef81f9023a 0x2cb40a5812708a2) (w 0x322c6028628823b 0x1a6c39383c082e3 0x326c36e86db11b6 0x1f5461187e106f6))) (q (q (w 0x1f7c5968e691bd2 0x29442e3417b8bbe 0xf5c35d87d512c6 0x5140a18aad01c6) (w 0x1f6c241803711b6 0x175c3f38b2d02f6 0x5ee2ef87d30fbe 0x170460c84871161)) (q (w 0x166c1198c670f72 0x1f840bd87e318ba 0x162c0b884e909da 0x175c3f38451165a) (w 0x10aa0b8c5df0fbe 0x17fc229844b015a 0x1f6c58b85530a66 0x16dc216835f15ae)))) (q (q (q (w 0x71c4928b410a26 0x1b74384815b019e 0x166c00e86a70d86 0x1d6c228857d0a36) (w 0x1dec3e885d70fce 0x1f8427487dd0fbe 0x5ee2ef8b2d09da 0xb7c00081691de1)) (q (w 0x381c3ed82b903a6 0x7436e80371936 0x13b43f0817b0fc6 0x1f9c3ad8b2d09d2) (w 0x1f7c3bd87d10bae 0x5ee2ef87d30fba 0x244a0d3c97715fd 0x69c056800105d6))) (q (q (w 0x1d6c00e80370fb6 0x1dec3e885d70fce 0x312a01bc5df0fba 0xdc3f181a78afa) (w 0xe040bd8c8b019e 0x1d6c596845102e2 0x177c3ef85d70fce 0x3d3a01bc5df0e72)) (q (w 0x5c612e8a9115f2 0x5ee0e782d31705 0x348c051819d0e65 0x2cb412e8e7f0532) (w 0xe020cecb2d02e2 0x29bc5e2869102f6 0x47401b819d182e 0x52c0938451165a))))) (q (q (q (q (w 0x141450e8e56806f 0x1bc067411d835e 0x1be08e87fb1c52 0x5ee2ef82970f99) (w 0x28920cec05f1945 0x28c2f8875d0a2e 0x175c40189250ffe 0x24943ff8555053a)) (q (w 0x177c3e6817b0b4e 0x13b43fe85d71006 0x324630417b965a 0x5ee01b817a8193) (w 0x175c3bf85df0001 0x332a0d6c3810ff2 0x3bbc14c85a716fa 0x177c3e681ad0146))) (q (q (w 0x2cb42eb88030eba 0x6fe23987fe835b 0x7e40bd81b5035a 0x52c2288b2d00de) (w 0x175c40185df0f9a 0x11cc687406f806e 0x1d20bdc8c902b6 0x1fe43f6877f0906)) (q (w 0x177c3e6890b0702 0x112c777800080eb 0x1d7421680750fee 0x5ec3ff87f90efe) (w 0xe0459685d71006 0x6b62ef87cd1216 0x2064c3bf0191 0x3243fb80750842)))) (q (q (q (w 0x1fbc4858381035a 0x1fec3fc877f0eba 0x177c3e6817b0ffe 0x175c4018779165a) (w 0x7fc0488ca280eb 0x1fbc27b8caf052e 0x1f340da851506d2 0x343a048c5890bbe)) (q (w 0x2c145968091160e 0x1f342eb88030b12 0x16cc60140918bbe 0x17da064c2530b82) (w 0x76c38b8c830896 0x200c3bf875d0fe2 0x343a0d6c7f90fda 0x162403a8b0503f2))) (q (q (w 0x1ffc4858381035a 0x175c40180c902f6 0x2cb422885df0f9a 0x1dfc34a875c80eb) (w 0x1a520d6c7f90fda 0x1ffc3fc87ed0efe 0xd742df815083a7 0x152c1c482030402)) (q (w 0x154c2aa87fd092a 0x5462c487fb0fde 0x5440e980910701 0x145c0bd87ff0eba) (w 0x1d42918d0f0a42 0x1f342eb88030192 0x24659684510bbe 0x34e40038cc91a81))))))) (q (q (q (q (q (q (w 0x12520a8c1b50b16 0x10a43fe83c106ea 0x7400085550d3a 0x1fc40a88381035a) (w 0x148c68781f90122 0x1ffc06480750a2e 0x1fb43fc806f02f6 0x1cec3ae877f1006)) (q (w 0x2cb42ef80370f9a 0x52c09384510bae 0x247c04181568003 0x70a01bc067099e) (w 0x17da037c32d05f2 0x6a459340758892 0x75c5da40919a2a 0x1dda0abc74d0297))) (q (q (w 0x273a0bdc461176a 0x1cca0d6c75d1dde 0x5ac56841c39472 0x76e56d833083a7) (w 0x1540eb8afd1099 0x5ac0b2876519ee 0x2c9413688470fe2 0xc5a0f1cde90702)) (q (w 0x81c0e58ecb191e 0xcb45b381db020a 0x211c41089d703c6 0x37a41c0826d164a) (w 0x1cd45b24105948e 0xb4c3a1876519ee 0xcc4195816b02ca 0x2f4c08241e38fe2)))) (q (q (q (w 0x9b4423824503c6 0x4166f48381164a 0x76c0f1c1651b29 0xa6414b80a30342) (w 0x9b45928847020a 0x211a082cde90702 0x28c68d41db83c6 0x78e14b829d048a)) (q (w 0x8865b381b51361 0xcb2111c5cb171d 0x298408242499362 0x9c5b98e5c849b) (w 0x2d940e1424f8532 0x70e10c86610c5a 0x2d94321865f1851 0x5ac0b287430eca))) (q (q (w 0x1fc41c081051606 0x3bdc7644251849a 0x41412889271356 0x8dc7644251849a) (w 0x249c19683311466 0x27a4508884c84b7 0x33dc5b2863f1266 0x5ac0b287430eca)) (q (w 0x94442a8a4704b6 0x212c4108381020a 0x211a128c24d0fe2 0xe04126825104da) (w 0x2142082c1051602 0x1ef42ea863f169e 0x5b4169848d10a6 0x9fc42a87431b52))))) (q (q (q (q (w 0x2cdc198832b04ee 0x211407d88431be2 0x13243b287f1098a 0x18fa126c105098e) (w 0x83457687bd158e 0x215424685990aa6 0x1fc426487650c32 0x1d0c42184c5108a)) (q (w 0x41409284c70f56 0x94608286191c76 0x1ef418b8baf1b45 0x249c75a838102d6) (w 0x944764814715e2 0x13243b2858f049a 0x131c42187f11042 0x1baa0a3c105024a))) (q (q (w 0x9360928ef709b6 0x12344288177169d 0x93442a8ce705c6 0x18fc4268933132e) (w 0x2cdc3a18b651dfa 0x8dc11c83811d92 0x211407d8147046a 0x131c26287650fe2)) (q (w 0x51e08281250992 0x346c63a824518a1 0x2ac434874913c6 0xc146604177910a) (w 0x184c745896884a3 0x9440bb8307197e 0x133c265876b10b2 0x1fdc42387251e1e)))) (q (q (q (w 0x10c1c0800504da 0x4140a382b90076 0x9b459288468077 0x10e1c0803b0036) (w 0x397c034805d052d 0x291c4eb804300bb 0x172021c03b0036 0xae401d8a4713ae)) (q (w 0xae4523405d8086 0x84414b41058086 0x5de2838406828f 0x1d9438f80ab1085) (w 0xae42698b2503b6 0x5942fc805d0702 0x51c0d0804300de 0x15f4021c03b020a))) (q (q (w 0x186c26e801a80bb 0x51c037864500ba 0x17601d80431c8a 0xbcc581898f08d9) (w 0x17425d8e5d01b6 0x39140348e830532 0xec4eb859d028e 0x17652380438086)) (q (w 0xec02e8ddb0035 0xa4260401b8086 0x80448c403b8056 0x395c4c040439102) (w 0x61c1a08a9080bb 0x39ec48c80db8306 0x10c2a28a90820b 0x29fc0078881010e)))))) (q (q (q (q (q (w 0x211473f82ac8087 0x1d940a0863f15ce 0x38c169874310aa 0xc0412e82ff0c9e) (w 0x28c2c4801b0332 0x44c06080e683b7 0xbfc32781db021e 0x97400d81990602)) (q (w 0x386c4d840e78086 0x393c76441db84fe 0x29fc0ed80e70b12 0x412073c25d0c36) (w 0x29fc0738d591cfe 0x16042938d9c81cf 0x8461ec82b483b7 0x34f2128c23305c9))) (q (q (w 0x96e61885750332 0x390423b84cd047d 0x9ae27e898a84d3 0x226202ec05d1b91) (w 0x2f458942759b66 0x9de2c08b58817b 0x1e8214ac5bd0b59 0x133c48f42a3899a)) (q (w 0xab60f28b92854f 0xf4a158c3571279 0x356408242c18b1a 0xb162c58c78820b) (w 0x236216bc4f906b5 0x26cc4a442e78996 0xbc62658c2685d7 0x8fa029c0530161)))) (q (q (q (w 0x3b742bb40b1898e 0x65e0cb8772847f 0x1b42186c19f1a41 0x96c2b8431f8682) (w 0xd6e00389a684b7 0x14420d8c7df0361 0x143c2c4829d173a 0x14a1b2c523035e)) (q (w 0x133c0584053855a 0xd9e66e8c428163 0x39021c5c23113f1 0xbf472b4387870e) (w 0x45c60643918602 0x184c1db8d6a875f 0x148c290839106ba 0xe4430943b98b7a))) (q (q (w 0x41e0838a4687a7 0x291a1f3c3d90035 0x25d21f4c107098a 0x1d721f9c10702ca) (w 0x2d5c3a244019972 0x25ca203cc9702d6 0x153c27684791522 0x116c1f283750d8e)) (q (w 0x12340758b3516e2 0x265c4b1894f06b2 0x12a4203863f1266 0xfcc0b583e90036) (w 0x102e0838a470c32 0x1a3220cc0ab133d 0x318a20dc48b0912 0x1c720fec53303fa))))) (q (q (q (q (w 0x93430a89070616 0x21842ae8b0309b6 0x106c5fd442790ba 0x28fc30a441b81d6) (w 0x18644518bb7049a 0x136c00d83db0a5e 0x936523840b020e 0x109a214c3db0035)) (q (w 0x41c12684290bae 0x7f471b424d8816 0x1b243708a4302fe 0x101c1bd841b0c7e) (w 0x215c42d874510be 0xfa400d85d71046 0x102c2fd83f302d6 0x163c2cf824d020e))) (q (q (w 0x2acc21188a083fb 0x325c1bd84078c7e 0x21d4432889d01d6 0xf6c079440b8ea6) (w 0xc1e18387c88837 0x93420581fd0835 0xfa4083816b07e6 0xa7a0fec54f0036)) (q (w 0x12f400587850186 0x93630c8edd002a 0x8dc197820d1b21 0x70c4ba432f83fa) (w 0xc5c12481a1035a 0x13240fe832f159e 0x7f41968107148e 0x395c0b8895a87e7)))) (q (q (q (w 0x109e0fe832c8817 0xfcc21382f30815 0xcbc0fe892707d2 0x102e6b68ac487e7) (w 0x18b44ba863312e5 0x68405182190cc2 0x102c18b82491532 0x291c26483f315da)) (q (w 0x2b3c49383e9020e 0x36b2124c1fd065e 0x349c4cb84c90f36 0x221c47d8efd0cba) (w 0x84c687835501e2 0x25bc1c943559cae 0x265c6a2439385f2 0xfce47d865d09c6))) (q (q (w 0x34435e839306a9 0xfa408382491dee 0x7f41978acf124e 0xfcc00d42498036) (w 0x92459b80d1159e 0x7f449383e9020e 0x3bf46934355865e 0x34456783550992)) (q (w 0xfa40838249166e 0xd5619781fd124e 0xe4e6628dff0021 0x6c1df857b148e) (w 0x41c1248b3707d2 0xfce0fe8927065e 0x3ec69384c9148d 0x343c1f9888706aa)))))))) (q (q (q (q (q (q (q (w 0x41c1248b3701a2 0xcbc0fe892707d2 0x291c264824c81a3 0x2cdc06882f7155e) (w 0x41c493832f0492 0x34600d841b03fa 0x342083c6190725 0x1ec06841fd928a)) (q (w 0x3bdc124c1fd00f7 0x10a41f3887e849b 0x13140bb861a85ef 0x51c0518be514fe) (w 0x34456e81450286 0x35aa0bbc1650ee2 0x373c6ea832b0b72 0x51c0cc81930616))) (q (q (w 0x162c2ab432f81a2 0xefc3db82531802 0x34414e82970036 0x81c110807a86ab) (w 0xd92110c32d0662 0xa5c0e585f10b4e 0x88419881c70b42 0x2be44cc422181a2)) (q (w 0xa6443080c3165a 0x2bcc15f8245187a 0x6e40da89330702 0x33e417181e30c7e) (w 0x1ffc56e88a50ee2 0x59406885f90e9e 0x6c1ed822102d6 0x18b41ed817683c7)))) (q (q (q (w 0x6840b582190cc2 0x78c0a381b50702 0x5de00d822101a2 0x186c0f1c5070bed) (w 0x16e430a84db09be 0x1bc17c81c7036a 0x8860bb80d1028e 0x16e43b38d6b1659)) (q (w 0x59419481ad0386 0x7f406881d30bf2 0x2d9c110838102ee 0x5dc11081fd0342) (w 0x6b4197823c835b 0x6b60bb822103fa 0x172c1aa8da915f9 0x373c0da824d00f6))) (q (q (w 0x34411081fd035a 0xc2c12441ad82ee 0x6b41958df11b1e 0x2f0a0bbc2f702ee) (w 0x113c06881770b3a 0x146c06a85f10826 0x1bc0928b031682 0x5dc72280690532)) (q (w 0x1a606885e31986 0x93a037cb0302ed 0x330c28d8e2105ca 0x34419581770bc6) (w 0x354122807881ab 0x684136832b05a6 0x5dc092806f00d2 0x5dc0928b0280df))))) (q (q (q (q (w 0x56c6008e1880f3 0xa6428d857d1682 0x1ec068801b077e 0x3560bb82370472) (w 0x8e403d8079190a 0x3440378177046e 0x8dc11c8d8480df 0xd40bb80d10bc6)) (q (w 0x1bc0688177052e 0x1e43128dd480f3 0x1bc068817700d2 0x1e637e807a80df) (w 0x5dc0378c9f0701 0x9fc04c8298835b 0x167418b890d0133 0xe0411a8331131e))) (q (q (w 0x5dc068806900de 0xe2c03d41c3835a 0xefc01181c3060a 0xe044c785810036) (w 0x6e0d6817700de 0x372448683050131 0x6b400d822713a6 0x263c2c085e31986)) (q (w 0x1bc1c082350662 0x166200dc0d102ee 0x113c1ab8b0313e6 0x388413f85250be6) (w 0x330c1138a3b1b92 0x263c2c081250bc6 0x6c0ae8a1f02c2 0x1bc1c082350662)))) (q (q (q (w 0x5dc068859d00d2 0xa6448680788133 0x57450f80990292 0x8d44c783310036) (w 0x1a403783810b02 0x6e06881770b3a 0x146c06a8cdd1405 0x6c06885e31986)) (q (w 0x8e403d8c8502ee 0xd40bb80d1046e 0xc8a00dc0d102ee 0x2f443c2406985a6) (w 0x41c28f82c480df 0x337c6be40799b12 0x7840298d4b0552 0x13b403c81070a5a))) (q (q (w 0x1e62bc807080a7 0x18644b68a23059d 0x46c01e813880f7 0x3bf4402403d8242) (w 0x2663bb889f10ee 0x34638b82b31005 0x2e1a06ac1670611 0x185208dc2c50396)) (q (w 0x38d2090c3011ca2 0x784154412581f6 0xeec1da85488293 0x3b5c584415d8c32) (w 0x31dc0ef822a82cf 0x227c1bd8d5e82ef 0x21543bb8877100a 0x5de30c8176835b)))))) (q (q (q (q (q (w 0x294a0e1cd8710ed 0x5020e9c159041a 0x16520f0c321019a 0x28c53f41fd8c32) (w 0x1f8477e87cc8443 0x2812113c75b0fb2 0x120c42a417382e6 0x186449f8f52846b)) (q (w 0x158a11bc2310326 0x8e612b82f317b6 0x26ec39d82ed1009 0x9262e28db0847b) (w 0x211201ec03d0265 0x236c6ba4235846a 0x93e1198aa2849b 0x7b40c2c1850455))) (q (q (w 0x3a840da80b91946 0x9ac2a8422b995e 0xec4038426b8a92 0x139430c84e70a92) (w 0xaa620887ca84db 0x1de03b801b0049 0x9ac162c5c11b75 0x22c044891085cb)) (q (w 0x285c5fc85b085e7 0x1e6217bc5c517a2 0x395c00a819f154a 0xbdc00887850016) (w 0x35640f98e7a802b 0x87e181821e833f 0xf94071825d1551 0x2cbc31889370eba)))) (q (q (q (w 0x1ccc1bd855505da 0x250462f87690eee 0x11f43b1876d14ce 0x3aa41be801b0ebe) (w 0x1ddc093873285ef 0x299c4a08c5f0ed2 0x6c17b8765034a 0x1db43b3895712ea)) (q (w 0x17da17bc7710ec6 0xbdc28d857d0552 0x25d46d087630eda 0x148441c835c8553) (w 0x321c25884ad0336 0x17dc103820b1ad6 0x3bc2a082ca85ef 0x158a182c2fd04ae))) (q (q (w 0x28407089c5012e 0xc5e48c85628613 0x384050827d0611 0xfdc2d88b2c8613) (w 0x28414089c5012e 0x136c25684c501c2 0x25e03b84b509b2 0x12b426d84d90611)) (q (w 0x25c26484c5096a 0x3ac775873a812f 0x38676a87f50143 0x255a140c30b0659) (w 0x11f45aa43098036 0x25c184801b015a 0xfac3ac43298992 0xca600d80250652))))) (q (q (q (q (w 0x33a2197c4db1ded 0x90447b43558036 0xcbc00d82d7019e 0x131426d84d90502) (w 0x24c05083288483 0x136c1848355065a 0x131425a84ad0962 0xc8a049c2410992)) (q (w 0x11641f58819137a 0x18fc45689970cf2 0x11f403b80a11aea 0x131425a84c90126) (w 0xbdc52c84248127 0x1e3c180854f08e6 0x131c0498b2d004a 0x92a049c4c509b2))) (q (q (w 0x1c8407580a70d5a 0x216c3c6884310c6 0x25c23e84c70e8a 0x36845968093096a) (w 0x24e26288730992 0x65a050cc971471 0x24c596854f104a 0x13242eb87668127)) (q (w 0x65c6108774832f 0x24c26484d90552 0x2a4476688f6832f 0x5e2120c3430682) (w 0xc0447b834d1ab2 0x9044a084d91842 0xb5c26284ad019e 0x290402a42418126)))) (q (q (q (w 0x166411780558702 0x33c30c8d8d0ad6 0x38403b809305ae 0x131426484b5032e) (w 0x2ac444e424b8482 0x175c25480f512e6 0x285c65840f580ee 0xae407a89a10b7a)) (q (w 0x25c26c847d0496 0x65c120809305ae 0x13b41364241898a 0x136c26382410aca) (w 0x24c16b80cf09b2 0x3d415c4241898a 0x8cc02a40f5898a 0x7f43038a17048e))) (q (q (w 0x12b423e861901ea 0x24c16b80970962 0x65c07080770482 0x25e26284c9096a) (w 0x6bc1fb80870981 0x12b426288f71e2a 0x24c120897b012e 0x6a414f40f589b2)) (q (w 0x23dc12e819f062e 0x132404b80f50c16 0x25ec0c984b5098a 0x25e26c80930482) (w 0x18646eb81af1381 0x23dc04b82410126 0x24e26c809312f6 0x153a04bcb2d0049))))))) (q (q (q (q (q (q (w 0x3d604984d90f6e 0x16c41fb80810505 0x94c47b41978b8a 0x24c0778d8d032e) (w 0x23da077c4ad098a 0x248c4bd83f715f2 0x12b426284d901de 0x171450b8dd70126)) (q (w 0x2cb403b40938126 0x24e04980f481df 0x19e406887af0ea5 0x38403b8a8f115a) (w 0x3bcc54740d18566 0x14144d840f580ee 0x5647658ecd0626 0x1314400819783a6))) (q (q (w 0x1d420d4c0d70126 0x24c0d480f5032e 0x131406880d701c2 0x1ebc3e640d18992) (w 0x34445686790e72 0x38403b8a8f054a 0x200a068c4c9098a 0x5642eb87530f3e)) (q (w 0x34419082d3137a 0x2a3c45686790126 0x132426280e100ee 0x1da068c0770bb6) (w 0x4744d840d78bb6 0x74c07ac2870b5e 0x255440d812f02b2 0x35c40c811d8bae)))) (q (q (q (w 0x1dc049894d01a2 0x74c4a280f481a3 0x1cbc38a80f582b2 0x1dc4a685d70bbe) (w 0x1dc04980d1165a 0x1d0c16c880a81a3 0x65e0eb884c825f 0xc4c100820d1325)) (q (w 0x2ea20d4c0ef18aa 0x1dc25489730bae 0x8940da88f6841b 0x74c100820d0702) (w 0x24c30c831314be 0x9060d480ef098a 0xfdc5be861f11ed 0x34412085c51246))) (q (q (w 0x6a407782b1098a 0x25cc3d7811c8353 0x59c456867906b2 0x56403b894d098a) (w 0x6a607780930352 0x91a120c5d71079 0x654119809111fa 0x15a42e180550326)) (q (w 0x185430981590aba 0x18640ca81930626 0x38403b8093129a 0x6a407784c9098a) (w 0xe0475088f680ab 0x16c4221831f041a 0x33c03785c5142e 0x25342ae85690ad6))))) (q (q (q (q (w 0x3bc06884c50126 0x6a431080550352 0x25d202ac0930c32 0x2534596895701ea) (w 0x154048c0770126 0x132404840558992 0x15400d8a568123 0xe042ef822681a3)) (q (w 0x131403b84ed046e 0x33c00d866f0992 0x253426280d11542 0x3460498055060e) (w 0x6a603b84c711c1 0x34403b801b16c1 0x273403b405580aa 0x28846bf40d18122))) (q (q (w 0x154c5f98f17113a 0xb54274811a844f 0x7d41bd85370a66 0x2e340d186f7113a) (w 0x20f411380cf035e 0x154c47b82dd0952 0x253430a861302b2 0x46e03b85d70492)) (q (w 0x3ec0d787050579 0x33c7b588f70952 0x290c08d82d30622 0x131c068863f1266) (w 0x15404882490992 0x1314049894d01de 0x25140e982868123 0x175c04887150e5e)))) (q (q (q (w 0x24c1248077129a 0x1dc2ef805501de 0x1f3407a8b2c8123 0x1dc049894d0bbe) (w 0x24604889730122 0x32d2068c05515b2 0x27401e8139001e 0x376201ec5cf06ae)) (q (w 0x15404881690126 0x4d478084ea813b 0x253426289e5041e 0x15404881690992) (w 0x23da077c0930c2a 0x5a427380d3171a 0x24c04881691bb2 0xf407780cf00aa))) (q (q (w 0x2440b486150c26 0x1314049894d00aa 0x2e343e6403d8992 0x1fac48980a3016e) (w 0x28c5c6896481a7 0x472077c80f1226 0x34c07780fb18ae 0x131415c8dbf00ee)) (q (w 0x3442648093129a 0x7f42b4844281a3 0x5a4049894d09ce 0x90406880550122) (w 0x24c4a684c5019e 0xf418882d300ee 0xf603b8b2d00aa 0x664187809b0139)))))) (q (q (q (q (q (w 0xf204dc0550122 0x5a4049809b1496 0xb2a01ec0550122 0x4a40378dc911e6) (w 0x2bfc02ac2b7129a 0x1314049803d17c6 0x177c620406f8992 0x3b2a04dc2b90123)) (q (w 0x16f47668a170772 0xf4049894d098a 0x3460d78146813b 0x27401e8b2d004a) (w 0x2f8c02a806f0882 0xf404984c50992 0xd4c2e78b2880df 0x1bc2a7409d86a2))) (q (q (w 0x3be120882481a7 0x34c0378e4f11ed 0x131404982fd00aa 0x23da02ac4c9007a) (w 0x169c03d40f580de 0x87c07b407b8596 0x34c02a80ef01ea 0xf426284c900de)) (q (w 0x48412e853480ab 0x1be049803d00aa 0x124c21c8a9704b5 0x24c180861517c2) (w 0x36e2069c03d00aa 0xd2c04e80ef8892 0x10e4069825d00de 0x6642498be10242)))) (q (q (q (w 0x24c4a6803d00aa 0x138441c8448807b 0x17a401e84390336 0x1565508199007a) (w 0x2bf2037c03d1649 0x3bc2e74093807a 0x250425684390332 0x71204ec0550336)) (q (w 0xc94191859104e2 0x1abc34089df0baa 0x218442f8dad0d66 0x176c00d878d101a) (w 0x1844167855301c6 0xc040fc809d1206 0x1bc0498de708fa 0x127c0c680bf00aa))) (q (q (w 0x20e402a806f1bce 0x36a02ac03d1696 0x39ec6ac80431cfe 0xf418080550c36) (w 0x1dd421b870e80ab 0x153c0a3807680df 0xa3c3ed409d965a 0x197c00d8af30432)) (q (w 0x18fc32188111266 0x1d243b58b651976 0x2ec445240d3910a 0x2d9445683e30d72) (w 0x3be0698a2d119a 0x20d420183df09e9 0xf8c627860303a2 0xb8c24b89e9057e))))) (q (q (q (q (w 0x18fc4b1893301d2 0x28b446682c916ca 0x2faa069c0d301de 0x12dc36940ef89da) (w 0x3de59082be81eb 0x353a08dc5831a75 0x16f4146897b0892 0x31b4607835c823b)) (q (w 0x13347818abe8243 0x162423741298202 0x3adc60883808273 0x6c0168065164a) (w 0x33fa016c3690372 0x4e428d8817098e 0x279c00d85d71036 0x1e0c406802d0042))) (q (q (w 0x353c5f3402d8036 0x11720c6c147052e 0x162429f419b81f6 0x71601089f48347) (w 0x13ba0e8c1b9028d 0x153a0fec1a31cfe 0x7f40dc83690236 0x2a0fec1b9028e)) (q (w 0x1c0fe8d4113ae 0x83e2c680650366 0x278c11e8a7d01f9 0x3f41f18470843f) (w 0xf2a113c23d043e 0x1134113812d17ba 0x5d41228559062a 0x387c14b8d611d96)))) (q (q (q (w 0x83c0e582330f82 0x24016800d0036 0x1c0fe8c771a82 0x163403281b30452) (w 0x6c6a78bca82eb 0xa5c13c827b1362 0x31dc6b08559089a 0x387c03281b30b1a)) (q (w 0x1c004800d02ea 0x346c387420f83fa 0x1b7c38684350e96 0x83c11e821f01fa) (w 0x3470f8077005a 0x91414e80a30012 0x31dc6b08559052e 0x1c0d9858d03fa))) (q (q (w 0x94c13d818d00ca 0x6cc0048175052e 0x2ba207ec1b31e46 0x2a3c39541758762) (w 0x4e20c6c7710fae 0x2ebc0c641b38a36 0x1ffc07e8f250702 0x6e41b4811b1132)) (q (w 0x7f409d8077165a 0xecc44540fd8366 0x131c1588b150792 0x162400685bd01fa) (w 0xda408d81b30a42 0x7f403b8b2d0372 0xe0207ec13909f6 0x16241e8806504ca))))))))) (q (q (q (q (q (q (q (q (w 0xb6c44c84c706d2 0x63404a887e831b 0xb43eb80fd114a 0xda408d80070012) (w 0x1ffc03b8b2d0372 0x3f60d9887103fa 0x3f43b884cf00c5 0x18e1b481b30b12)) (q (w 0x113a07ec4cb0379 0xda42c48f2512f2 0x6363da81390a42 0x22b438586ab0279) (w 0x282c031867908c2 0x74c09b82d30646 0xe041298785013e 0x13a42918caf0536))) (q (q (w 0x7f4226802d0346 0x5bc0ba84410f6a 0x1c3d2801b0df2 0xdd42f68b7d0012) (w 0x11242c48ae9076a 0xda40dc811b031a 0x84006813909f6 0x2b54227402d93ce)) (q (w 0xb42638f250046 0x1c3da81390a42 0xb61b481b90236 0x6e414b85a70be5) (w 0x1dc596802d0346 0x10043b7402d83fa 0x27e0038c0880c7 0x4e63a183d90e91)))) (q (q (q (w 0x9209eca4f0a95 0x63614281758bbe 0x1620d9c57d1c19 0x9d202cc4bd1cae) (w 0x162c5d541bd8e16 0x87e1298f4e841f 0x161c09e8e9d0fe5 0x131400241eb83d6)) (q (w 0x245c53384e2844f 0x7245934237898a 0x151c6ef42418326 0x92e00d898c848f) (w 0x17c3c1825f1d41 0x92c00d87b100ca 0x2a4c129824e80cb 0x1ec4409824f9d42))) (q (q (w 0x390212dc01b0496 0x96c52a4265893e 0x19600d80651016 0x22ca12dc01b19fd) (w 0xf6c405825b0572 0x26d47508d611946 0x205c1218a270396 0x8a44db81ff1012)) (q (w 0x1ec42c581b500ca 0x56c17442438036 0x7fc12182331a56 0x6d40328229136e) (w 0x6c3d8824b0b16 0x1fe2c1807e80cb 0x2fa121c1b5028d 0x6c04b411b8236))))) (q (q (q (q (w 0x82c6b588f6812f 0x25c17c801b1b1e 0x16f41488d6e8417 0x167410582f90036) (w 0x25e00d88f7012e 0x82e24f803d13d5 0xb820abc1570e75 0x137457f424b89fe)) (q (w 0x16d405f425b8662 0x9d601e861a84db 0x2fa140c0ad1769 0x244405f4283961e) (w 0xa3e2668d5a851b 0x82a14dcc39017d 0x22c402c420b8962 0x49c40e429f88e6))) (q (q (w 0x2034262803d101e 0xaa66088064854b 0x1cf415282b192aa 0x1d0c0938842854b) (w 0x217a15ec855108a 0x3ac093848d17f6 0x219c2038c96857f 0x131407582bf0386)) (q (w 0x8840a240eb807a 0x282433c88ad02ce 0xa940758ce910ee 0x131c262803d057a) (w 0x357c2118ab281d7 0x1d34000837b16a2 0x3ac3a287470eaa 0xf426284c7057a)))) (q (q (q (w 0x1da4093877681d7 0x3ac0b3c7330ece 0x59a075c03d098a 0x315a0b3c03d098a) (w 0x38401e82a5047a 0x131407584ed02e2 0x164c689416782ce 0x7b451488d300e2)) (q (w 0x30740c8835306ae 0x37fc029827b04b2 0x14240d584ed0c32 0x2d4c03c405380fe) (w 0x1e627686191bfe 0xe4156851f019d 0x49c39c407f89da 0x942ef895d19d2))) (q (q (w 0x59e262803d02ce 0xf4c308856f0239 0x13e41a18e570722 0x64630c8942823b) (w 0x132417f82f502cd 0x131c0f2807b03db 0x1864535407b898a 0x5c401241e5898e)) (q (w 0x13b42a7422180ee 0xaf64c980be855b 0x2fa15fc4ed0589 0x95c05f425384a6) (w 0x96612c80be84af 0x2fa164c5c1017d 0x16b405f42d78b8a 0xba62d880be85c3)))))) (q (q (q (q (q (w 0x2fa17ac4ed017d 0x167c27742f791fe 0xc1e2d380be85f3 0x2fa184c5ab017d) (w 0x16f405f43118b4a 0xc5e1f880be8627 0x2fa18fc59f07f5 0x16a405f432187ea)) (q (w 0x97612e80be8653 0x2fa197c5bf017d 0x97c05f426184c2 0xd2e54880be84bf) (w 0x2fa1a6ca85017d 0x2b2c05f43559392 0xda652980be86b3 0x2fa1bec4c1017d))) (q (q (w 0x2e1405f438b95de 0xe4e59880be8723 0x2fa1d9c8c5017d 0x2a0c05f43b58e26) (w 0xf2655280be8777 0x2fa1e8cb89017d 0x300c05f43d3983a 0xf9e61280be87bf)) (q (w 0x2fa1f4cc6b017d 0x115405f43eb98da 0xfce3ab80be87e3 0x2fa1facb5d017d) (w 0x264405f43fb97b6 0x100e6be80be8803 0x2fa203c915017d 0x39ec05f440b9cfe)))) (q (q (q (w 0x106e5e280be8827 0x2fa212ce4f017d 0x3c4c05f44279ad6 0x10be76580be8853) (w 0x2fa21ccc19017d 0x301c05f443d994a 0x5660ac80be8887 0x2fa229c97b017d)) (q (w 0x2c1c05f44558d3e 0x116e7a780be88b3 0x2fa230cb4f017d 0x233c05f42918522) (w 0x11a67a280be88cf 0x153a236c5eb017d 0x167c4ce446f8b3e 0x120624a80be88f3))) (q (q (w 0x2fa243cbfd017d 0x2eb405f44939536 0xbc62cf82f0892b 0x2fa24bcbeb017d) (w 0x342405f44a39ab2 0x12b667780be894f 0x2fa25bc8fd017d 0x29bc05f44b99772)) (q (w 0x33e06780be8977 0x2fa25fcecd017d 0x285c05f4295852a 0x13ae4d080be8983) (w 0x2fa276cd83017d 0x5e405f40398072 0x13be61180be82f3 0x2fa27ac691017d))))) (q (q (q (q (w 0x305c05f44f7943a 0x13ee49180be89f3 0x2fa073c0e7017d 0x4ac05f415b82b6) (w 0x13f62cf8eac8257 0x2fa1dcc3b9017d 0x17405f44ff95ce 0x36e06d80be80bb)) (q (w 0x2fa283ca7f017d 0x10c05f4105820a 0x32606480be8087 0x27201dc03b017d) (w 0x74c05f409d8b3e 0xbce17980be83a7 0x2fa182c305017d 0xa1c05f41498292))) (q (q (w 0x92612480be850f 0x2fa162c2c5017d 0x8e405f419f833e 0x5600a80be8473) (w 0x2fa172c2e5017d 0x87c05f40f581ea 0x3be07780be843f 0x2fa090c121017d)) (q (w 0x381405f417182e2 0x93e12780be8a13 0x2fa14fc29f017d 0x14c05f40eb81d6) (w 0x1e603c80be80a7 0x2fa03fc07f017d 0x47405f416782ce 0x7b60f680be823b)))) (q (q (q (w 0x2fa03dc07b017d 0xafc05f42218442 0xafe47687fe817f 0x1a12287c42d0be9) (w 0x1245c545118b16 0x149e38086008a3f 0x1b32295c5db0049 0x3e40a1452d82be)) (q (w 0x23dc2ed83de81f3 0xf7a297c02512ee 0x22c6c045318896 0x14ce1f282e08117) (w 0x13240af82df11ed 0x6c229ac7d30fbe 0x18020d8c7e307b6 0x286416d867b12c6))) (q (q (w 0x16dc18987e90aaa 0x3ec1c387d88a6f 0x1a40ac438781c6 0x22b43f4867900d3) (w 0x1f3c1c381410d96 0x112c22480ad191e 0x14d43ad87d30fbe 0x317c63084c70a56)) (q (w 0x1f343e987df034a 0xe1e3f18c45098e 0x166c0e3815b18cd 0x31742be84730a26) (w 0x1fa229dc58f06be 0x317c27681450cea 0x112c2238441015a 0x14ac3ad87d30fbe))))))) (q (q (q (q (q (q (w 0x1f343e78b410a6a 0x13dc0e0453d870e 0x14f42be851b0b36 0x31821c3c3870a56) (w 0xe1c47b453d97b2 0x6c60d888f6870f 0x7020f5c1eb1791 0x1fa400080351ada)) (q (w 0x9415b84e3007a 0x15841648c66806b 0x33942f7823f17ea 0xb7c22385250c32) (w 0x14d401a84b518be 0x1f7c3e986cd0fb2 0x23dc0d8852b070e 0x5ac01787ce8363))) (q (q (w 0x14d43ad81b102d2 0xbbc00087d8805f 0xaac1ba81fb1cde 0x2ed41e08913055e) (w 0x1f7458087ad064a 0xe1c15b81230ef6 0x19e438a816b0f9e 0x5143218699115a)) (q (w 0x940d88169015a 0x1d6c295802f0a76 0x2d02091c7d50a6a 0x137c5a041c189ba) (w 0xbc0d881c10246 0x1f641888c148247 0x458b81a7124a 0x137c27680250fd2)))) (q (q (q (w 0x14f422384490882 0xbc09184c71602 0xadc29a87d30fbe 0x6c40b5852b070e) (w 0x15541ea87e0805f 0x7ec000823b0fb2 0x5643d682170fd2 0x6946f489df0cbe)) (q (w 0x230432182d304e2 0x1f7c3bd81451226 0xadc29a875b0fa6 0x1f3c3f1852b070e) (w 0x178c26381b102d6 0x94056802f11ee 0x7bc29a81b102d2 0x311447b87d30fbe))) (q (q (w 0x23da017c02f0fc6 0x20413641238892 0x69665e83228103 0x1f3a0d3cce50fc5) (w 0x1f4c11b816d1976 0x1ce409d80ad0fbe 0xf643ed87cd005e 0x7062be83668363)) (q (w 0x14aa0f7cde10619 0x176c39041fb8036 0x133c2ed8f4c846f 0x1b54441423b8992) (w 0x10b45a08cec847f 0xcb413f893a84e3 0x8f452d881c85df 0x5ec22a8732861b))))) (q (q (q (q (w 0x282c16982db05b2 0x3774758875d03ae 0xd046cf897501ce 0x28c4d6801b0ebe) (w 0x22a405883bf0702 0x16421b3c0870042 0xbc418f43d58aa6 0x25d2178c3bf01ce)) (q (w 0x12d604380c3005a 0xfdc20685f312e9 0x137e04384cb18e6 0x13b626f89b90179) (w 0xb6c2c88ccd0ddd 0x1ddc3b885170aaa 0x25d422983930bea 0x6c3af838103ae))) (q (q (w 0xc7c20684ed1d62 0xbc43ae8c7307ee 0xe4e04384df017a 0x31c21adc58906b5) (w 0xe4c1ca858906ce 0x2a5205ec4b5017a 0x1fac1b3c8bb01f6 0x46c1d04393901e)) (q (w 0xfdc18f83570743 0x71626581c4896b 0x61c01080fd0969 0x30cc04385890a2a) (w 0x1402f83ca81fb 0xf2e07e84c70dee 0x17c1e5804d136d 0x3f437b84c7000a)))) (q (q (q (w 0x21a41b387f68797 0x3f41e589b8896b 0x1d1c0eb8be889bf 0x1174407886f0fea) (w 0x38431f8933132e 0x244c1c940e19aea 0xe04070813705a6 0xe5c020804b09be)) (q (w 0x6c1f280a306ea 0xfdc2078d3f017a 0x21c07e83cb05e2 0x3860a583808097) (w 0x12c0a5c2c106b5 0x52a025c0fd0796 0x3f402583950996 0x119c16a8bb48097))) (q (q (w 0x1faa07ec0770bae 0x55c0bd8a0901a6 0x2cf41b18a67094a 0x3f42298467135a) (w 0x1a9433c842b085a 0x5141c08641115a 0xf941a0805f008a 0x1dc1ca835f0036)) (q (w 0x1142c48c70808b 0x16241734045872a 0xbc403b85db008a 0x21c05e80a30996) (w 0xa2c00240458096 0x34e1df80e71d6e 0x52e69f8c731639 0x25cc07e837506cd)))))) (q (q (q (q (q (w 0x26e445983810952 0x14441848ea081fb 0x3f400283c7036a 0x1bca07ec58907ca) (w 0x3134448836701c2 0x10ac21985d70952 0x18fc32089970d4a 0x3f41278077028a)) (q (w 0xcc1af83e5077e 0x34a019c9ad07fa 0x34e1df80e7078e 0x52c06985f30065) (w 0x31cc1fb831f081a 0x30c05e80a3008a 0xce02580870052 0xa4019834111ad))) (q (q (w 0x31a019c0870096 0x1160198087038a 0x12e186823d0fd5 0xe82022c5890089) (w 0x840148027000e 0xd5c18f8033018e 0x86043804507ee 0x9e3ec83670f99)) (q (w 0x8601084cf1649 0xd72014c4651a7d 0x26b44a04033935a 0x2f64d68664808b) (w 0xe42069c9ad0891 0x26b459e40e1935a 0x464d6801081fb 0x1292005c9ad0015)))) (q (q (q (w 0x26b45eb414b935a 0x5ee4d683e682af 0x3a0a0e2c9ad16f1 0x26b4751423d935a) (w 0xb064d684548517 0x28aa16fc9ad05bd 0x26b424342e7935a 0xc264d684ac85e3)) (q (w 0x299a186c9ad1a91 0x26b462f431f935a 0x33e4d680ce86b7 0xeaa1aec9ad09dd) (w 0x26b425e435f935a 0xe4e4d683b88723 0xa1a1b9c9ad06e5 0x26b403a4287935a))) (q (q (w 0x564d6801480eb 0x162090c9ad0241 0x26b403f4059935a 0x7964d681e480ff) (w 0xa7a127c9ad049d 0x26b4105429f935a 0x48e4d681228417 0x33d20f7c9ad03dd)) (q (w 0x185c6d943958036 0x177c3ed89b50702 0x12fc01984e906da 0x20b42f7841110b2) (w 0xedc2a9887d0626 0x6921b6c159084e 0x1fdc00d881105b2 0x216432687490aa6))))) (q (q (q (q (w 0x146c290887f038a 0x1fdc416836d0a2e 0x51a0d2c159084e 0x2b2419141c5847a) (w 0x75c3f68ba7100e 0x20fc0718539039e 0x18b433c86ab0286 0x197433088c71486)) (q (w 0x1f4211ec33b066e 0x6840518293053a 0xdb4564891286db 0x20ea1b6cba7100e) (w 0x207c073802d0baa 0xeae2ef88228743 0x45c33b83a10fa2 0x117441381150996))) (q (q (w 0xddc40f8339066e 0x38c0a1863f132e 0xdb411e88fb0fda 0x73c47d87ed0432) (w 0x141a0a1c23d042e 0xa4c00187d10baa 0x1b9c0a285910146 0x1aac36e870b11b6)) (q (w 0x1fb40a1883f0aaa 0xcdc11e88fb0432 0x50e1a383450676 0x66e19c83370335) (w 0x20aa0a1c1430ec1 0x357c3b0423d87ae 0xdb62eb883a8527 0x6e45d18033065e)))) (q (q (q (w 0x124c24e82eb0cee 0x160c41184c50666 0xeac3e882f5092a 0xcc1c68a4c85d7) (w 0x6e408d8ba30076 0x12542c183330cee 0xee1d587d105ea 0xec1cc8a231c81)) (q (w 0xbd42c182eb062e 0x9ac22c836c85d7 0x2e8c01d81af0732 0xbd4175831f0936) (w 0xeac3e883330b06 0x44c0a1403b9046 0x27bc61f41438f4e 0x20fc5e1873f106a))) (q (q (w 0x11f418f849f0942 0x201c19d8333066e 0x20c41d587d10036 0x9741c7814285d7) (w 0x1ecc1d587d11062 0x15541b4883e8287 0x85400188d50aa6 0x75c29c86dd0cc6)) (q (w 0xcec19b81430fda 0x1ecc1d58347068a 0x17c2001c83b1062 0x16460a88c90622) (w 0x11cc28d815b162e 0x20ec0698003106a 0xec1758b190bae 0x13141d587d10666)))))))) (q (q (q (q (q (q (w 0xe2628de91046 0x8f201dc7b5103d 0xe41a803b0006 0x2d2c001403b8366) (w 0x1c6c05589a281a7 0x207c19b8335044e 0x208c069824f0996 0x1f4401d87610006)) (q (w 0x175c41140038756 0x34e5fa829e8077 0x34c01dc03b1075 0x50e129829881a7) (w 0x31ec0a186ff0805 0xfac2af8b1701c2 0x1f4419982f50242 0x34e06980030756))) (q (q (w 0x36cc2db870b0a4d 0x1fb449287b305b6 0x154c02c842503b6 0xcec0ad8b1708e6) (w 0xeac3e8801b100e 0xec0698831107e 0xec28d842e81a7 0xfa41e9403b81a6)) (q (w 0xec11e883481a7 0x5c4285841a8287 0x6ce1d587d10006 0x278435541db8c36) (w 0xcdc19a82f51062 0x85601d88350676 0x85441f82750285 0xeac3e881710366)))) (q (q (q (w 0x8414c41438006 0x1f4440f825d051a 0x20fa010c1430756 0x207c26780210002) (w 0x6c41181db0286 0x1f4415b8003104e 0x86411836d0756 0x1f9406783c51a81)) (q (w 0x11a4107845904d6 0x50e0da858905ea 0x6ce33b85090525 0xc4138339066e) (w 0x1f4401680210fda 0x77c00841db8756 0x3240ed805f136e 0x1f440da800306ca))) (q (q (w 0x7bc28740118756 0x28c12983070856 0x1b5c6578ea10d4a 0x26dc0e781df0a72) (w 0xcec19b833500be 0xeac3e885890672 0x50c41880110366 0x209c19c8337036a)) (q (w 0xb401087ed0006 0x4641183ab0fa2 0x1ac40cd826f0ec1 0xcdc0eb85390db6) (w 0x209c01087ed0676 0xf22001c5890006 0xe2433b803304be 0x1de41b2826b072e))))) (q (q (q (q (w 0xc41882f508b2 0xb42c480110f66 0xccc41185d71076 0xf6c40f83ab0fa2) (w 0x208c2ed803b106a 0x4616c8f668007 0x9ec125807b04c5 0xe7403f8a4c8043)) (q (w 0xf4c1a9835702f6 0x2dac30d845b0042 0xecc0e482f50b06 0x2408d81b70372) (w 0x8422d403b800e 0x17b401983b109c2 0xfcc29082e5065e 0x72417a85830076))) (q (q (w 0x6e400680090766 0x37a465940218236 0xee010858305ea 0x10f422d84b900a5) (w 0x1e2029c4b705ea 0x96405f83c90a3a 0x5244b68107043a 0xd7425b8053001e)) (q (w 0x32cc01d84c7007a 0xecc0e482f50b06 0x4da01dc0210236 0x2b0c12f84970102) (w 0x33442a1818302ba 0x29344b6833f073a 0xa44d4405382e2 0x5a470b40299b02)))) (q (q (q (w 0x174a02fc135026e 0x17c1dd835b0a42 0x2e4c09e802905c2 0x9ac1c88041009a) (w 0x4c0078a23043e 0x131c01e816700a6 0x72417a85830992 0x6d400d80210766)) (q (w 0x8657e811b0076 0xd3c1e4825f0301 0x1d42b280e08053 0x2e8c15e81af0496) (w 0xbd42c1860f0066 0xf430384e08077 0x2bfc14f81ea8083 0xec21e804101c2))) (q (q (w 0xf4c007845b07ee 0xcc1b1836f073a 0x183c0908467057a 0x8419e82f50b06) (w 0x119c58e8dbc8077 0xcf42c1860f0242 0xec1dd83530042 0xe24019403b85ea)) (q (w 0xc52020c33d06c6 0x101a03cc27f0402 0x341c17080e10bda 0x206049802105ea) (w 0x9b4004802b1b85 0xf4c683836b00f6 0xb1457f84e1019e 0x1ee040802105ea)))))) (q (q (q (q (w 0x1ee03d8d0701c1 0x104038828306a2 0x8419e82f50b06 0x1c2020c3d10126) (w 0xd5c1f483bb163a 0x10617a85830082 0x164c03f82291499 0x101c0038cc90056)) (q (w 0x842c184e106d6 0xd5c1fa8b1d06a6 0xec02085430126 0x1fe17a83e90776) (w 0xcf401983b700f5 0x1fc02080930042 0x5c400781f080f7 0x8741258bc908b6))) (q (q (w 0xfd42cd83d3038e 0x160c1a88ba306de 0x150c049802105ea 0x1fc01d8041040a) (w 0x844ca807a8043 0x5c45d240218b06 0x2bfa01dc1f703e6 0x10665981bb14f6)) (q (w 0x136c1ad83ff0259 0x5c403c816700be 0x186c26480410036 0xfdc13d8355017a) (w 0x3c024803f08b6 0x26541e980070026 0x5c40da81f6807f 0xef41ad81668093)))) (q (q (q (w 0x2f2429080331b4a 0x64c1028203001a 0x12426481f30076 0x6ac184400d8042) (w 0x10f416382c3001a 0xe8c22d83f706aa 0xfc024861b132a 0x34dc02e400d8042)) (q (w 0xe624b803904c2 0xef41ad832b02cd 0x26a02ec4c90066 0x66410285d3162e) (w 0xec0d5803903ea 0x186c024800d0012 0xf4c1108021007e 0x1e0407d80b2801b))) (q (w 0x24e43c986b70032 0x6621e81b90d8a 0x6400b8db90065 0x841aa80fd0572) (w 0x136423e84c90b6e 0x1cc2cf0966 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084261361771176714298),(1,67),(2,123160269013145),(5,98967590600839),(6,5111756547891531612806555452629106),(8,11584848044704326213661),(10,626464158805286995980201558130),(12,1544935115890992917508811774193040240600936873212919906383),(13,1581239),(14,130869909619371662761017375),(15,15973810371),(16,129207717544050),(17,12282093703),(18,1491030),(19,539798078894022058797917528086),(20,68312167945452498931728498),(22,136903090692231),(23,123707273224246),(24,136355549462640),(25,116561924391106),(26,41377109986659502095105121019088298038),(27,932341340871843987),(28,12656139113303429303416482425031147328597095779427162260586610),(30,16980386015),(32,616566078989242610242850971782),(33,1076463127560872050),(34,1139534415615557826),(37,1135012671697158205),(40,76171514118675878886400139),(41,2654108581605264234068017339041227463585742962),(42,1139534413333717165),(44,1121528810447405224),(46,321263943434249649517464016735904600260722),(49,70729023347879346392391710),(50,12281446446),(52,11807055754783800311873),(55,9150296712869919252510),(56,71939794188743398680805580),(58,1121523865665241282),(59,1523798),(69,1013432525933666459),(71,7121280982050149761170),(72,131953609859151),(74,4612122917624860860447),(75,16980123835),(76,76170960693835118029013039),(78,12282282099),(79,8634008573885799587975),(80,1288115265536221215),(84,2398346975798534291481),(86,100066162573335),(87,136351522848936),(88,8228180197664971964550),(89,309520072839559989372977274906),(95,136904969724018),(98,68009198616277896521695366),(101,703177750891737809656326856727),(103,981883686357368946),(104,136901748514985),(105,1099002568523849842),(106,869290946961055897),(107,1523827),(109,56524034345510701504708722),(110,76473561169208987493032109),(111,106697038655912803757285450),(114,8892402627795620307104),(115,999901933895303246),(117,70730462486697256642904178),(118,16644243480),(119,129203019341938),(121,16644964464),(122,1139527816330846322),(123,37783211921946417352228890),(124,157236269932555),(126,1135044011470176477),(130,6936818045460558168178),(132,72846562286363827552772269),(141,129205905178738),(142,626472924513706957667174776946),(143,981886983818403975),(144,1058465223135477874),(145,1013429226861772982),(146,104576031409769848825667615),(147,7084261361771176714269),(148,986376289995956359),(149,1099002568859426930),(151,7600923335263932358715),(152,3579078225698459213853),(156,123159128014876),(161,616565171999734499890871787634),(163,136901748514982),(165,995415927595483293),(167,95660062007318),(168,8338856165106819391661),(171,1121515617918664857),(172,1139547609687883890),(173,136905372377202),(177,136904298455193),(179,8302039241449922592882),(184,1017933375104016498),(185,554655172680731386403932520594),(186,1490999),(187,70730388533078430749868174),(188,8043622689883399733362),(190,282280554095039643588122443794),(191,23757471843),(193,873792345753075846),(194,589322027769149009063056818322),(195,124804368777350),(196,35737819275295),(197,14905419600110310195234),(198,55),(199,873793445264703622),(200,1004403334030155946),(203,8634004010904221769771),(206,62569069307998209798430854),(207,70729097265501268822294642),(209,124258706972807),(210,5132066194593862307324468281622624),(211,75264413984149777064788022),(212,1013432524188598350),(214,623992510003987374281667346514),(216,66195551632394933783224343),(222,1022611016632481673851699683375),(223,1121498573407387706),(224,1121528813534781646),(225,9298212975317508284491),(226,1121499123834781831),(230,783685165141942303),(232,136901748514951),(233,1139547609687761010),(240,792368066622559034004939685913),(241,136905238446247),(242,1013432523785863336),(246,8302039239802601447538),(248,837765199746654346),(249,1053937981860438154),(251,1053944579064422538),(253,1581171),(254,113812004331655),(261,9335124486666309050575),(262,9150639022731992358943),(263,124258102993071),(264,1139547611097399393),(269,211692274780987414),(272,124259444605014),(273,9335174029561348759733),(277,589330490729569215776520609926),(282,9298140911124588765262),(283,10201489432),(284,604180632749720056539406106738),(285,14966579315),(287,9298276029017134923869),(288,71939720392737911536476329),(289,136901748514991),(291,136129065463146919049809389030130734678022),(292,1139531664151781490),(294,15975862254816289087510),(295,132503433502834),(296,16174669993),(297,100617462112370),(298,846779546430816403),(299,102816485367922),(300,99517816004722),(301,9187491981232015016105),(302,102816619585650),(303,100617327632498),(304,102816350888050),(306,1139534415481356442),(307,103915324973103),(308,544759813427459538689281114246),(310,124258908258418),(312,9187487468283786698841),(313,131947905597519),(315,1085468127255666827),(320,6715326495137439498271),(323,9335173996571838972018),(324,842259452384034902),(325,102816619528342),(326,1139547609016713330),(327,70730241067229273620955274),(328,1139547610694467698),(330,1139547610090717298),(333,842266599142613106),(335,1121528812863291506),(336,981871590655615111),(337,990912328102273183),(338,1004408280624365632),(339,932341340871843994),(340,1008928924963889216),(342,16644923619),(344,123160269160512),(346,1139547611097399374),(348,131956496654414),(350,129758144053362),(351,8855301948774091194429),(352,9335174004269494018162),(356,136905640812658),(358,113811198918791),(362,9150639005139001606187),(363,139104664068210),(366,16644685902),(367,9187491980682326179997),(368,134155586912370),(371,100617394946216),(372,134154512908402),(375,9298262501173675425948),(376,8228058599376662290546),(377,1139547605325471858),(378,15772442738),(379,7158178972145177116786),(380,15705333875),(386,76473561182717035448541298),(387,134705409581170),(388,6936818041063652671602),(390,842272097640358027),(393,139104933027954),(395,120410819158130),(398,2398346976348290105366),(399,1013431426891710658),(400,120410684416114),(404,134704335839346),(407,136905641074802),(420,1805998431794724930),(421,1017928977057505394),(422,8338928240844812271730),(426,9298276030116244635762),(428,8670811988389457387634),(429,1013431425616593053),(431,98967926169768),(432,1012665177679264893948108488729),(434,136904365760681),(435,3357676757270472679446),(441,616559731316978837805251838086),(444,9335174029561348718773),(446,842273746773524594),(447,131954281717937),(448,1425454),(449,9298140900131283918875),(450,1121515066753458342),(451,1013412182954844214),(453,1121511768218574962),(456,98967590600871),(457,626472924107878601790399668338),(458,15033966688),(461,1053963823470985419),(463,1053955576194228362),(465,1053962173398212746),(467,122606217510990),(471,986391134678147211),(474,100615985455218),(477,124259646742642),(486,76473561164692741804105885),(487,9187491971885495083177),(489,1099002568523808882),(490,202326045237352),(495,136903694655602),(500,124259378307186),(502,238048629981240),(503,12470512451469814947858),(504,8191345281052122964082),(505,9187577556224219463794),(507,119860996235410),(508,12885844032),(509,1098981675721973874),(511,16711753881),(512,1139547610090455154),(515,1058473469606953074),(517,102816619225202),(521,846779546565165170),(524,309517351944719038070713983001),(525,102816619479154),(530,102816619503730),(531,1139547610761625714),(532,138555109695602),(535,139104932921458),(540,1121511768487010418),(542,8338874179505261527154),(543,626472924403008482675168485530),(545,8670816494190054449266),(550,981886983952621703),(553,139104932790386),(556,1121520564311597170),(557,1017933374499733618),(560,1032495794575179479632694444058),(561,76473450425691949281681563),(564,1121525511576952946),(566,76473745632146124961103986),(567,2031731),(568,1080987066072694873),(569,16712081581),(572,10469924892),(576,129206173671538),(583,563008781655957551),(584,824256592706240543),(586,1017933924591100018),(587,124255217016946),(593,846779546564911218),(595,58639839069354975934070898),(596,16644784218),(602,554663030919640546513952956438),(603,107214867447922),(605,842273747041992818),(607,9335174021863693779058),(608,16376160370),(609,1135028616763613340),(629,1139547610493419634),(632,131955221332032),(633,1058448728715944075),(634,102816619552882),(635,136904768397426),(636,846779546565034098),(637,115461405974642),(638,1135044010865754227),(639,1032495794575179479080858001434),(641,9335151511563211866289),(643,102816619348082),(644,824250001945419890),(652,122609438769182),(655,8117414163180929843339),(660,6751918194281941524511),(661,1491059),(662,123709756268701),(663,123707273420953),(664,1121520014421336178),(665,134155586125907),(667,5050926636938846930977585495498806),(691,1116994972370542650),(694,11585361481450796834863),(697,1135039063399415980),(700,1135039063399170220),(715,190771374579741),(718,139104932995265),(733,136352327458880),(742,614084152805609036579018039327),(748,16644685921),(752,1801505829296980022),(755,409863304245633055),(787,15089887040847405711394),(791,3547451),(794,6369256027706776000641441565368346),(796,3416349),(797,1071980968410489001),(806,123157516910679),(808,1013416029702013070),(815,3481903),(819,35737886253082),(820,71939314447281846440288422),(821,3383611),(822,851233662061707329),(825,41875550224940676663520618621694238746),(826,157788307726395),(832,3547457),(835,1787984033285242946),(836,3285347),(837,3285357),(838,1824012830304206914),(839,1837523629186318402),(843,3383631),(852,1080966727188471920),(859,711649014735487006),(863,3514721),(866,1080944184179867760),(871,123159866613912),(876,122601586933790),(879,1134990677303369817),(881,896306371543924372040243961903),(882,1058442130840871051),(886,264948790484262719457119920175),(891,86871620378763),(893,29058670652),(897,4612208489316584456252),(901,3383659),(902,702645111263797276),(904,810742502202212376),(916,1053925883809448025),(918,1053965468308422745),(923,131955221250102),(956,136904365957321),(958,819735405792378934),(965,1080977170065604742),(967,98967590600790),(975,1441187618846343197),(977,1139539910891774106),(979,8633918497494601515146),(986,1794255),(993,16712106153),(995,589321725353208649169840980102),(1003,8855419042361449373723),(1047,70730351788226114403811475),(1094,102816619511955),(1110,3383583),(1114,292766964282376230),(1117,1288079525166702614),(1118,86447346669393529881427990),(1119,76473229064756467697295516),(1123,3383599),(1125,23689682966),(1126,131951999328286),(1133,3547423),(1135,76473745654672369502593229),(1136,113261912186958),(1138,10552240255272455757852),(1140,851283145185796182),(1142,8855301932278463569979),(1143,12282380311),(1144,157236270161951),(1146,16644489303),(1147,2031798),(1152,1441220604597854264),(1153,139104596893867),(1154,292766965087682586),(1156,8855491099953272840235),(1161,35738154688534),(1168,80273610948723),(1170,16712106225),(1171,132504104542368),(1174,707150362641645626),(1175,3383643),(1176,3579082731499056414794),(1177,3416379),(1180,1134987379708313724),(1181,9298028310144358809756),(1186,1139547607406141609),(1187,986403777450582091),(1191,16913465468),(1193,9187563984943204278331),(1194,12886392896),(1195,12215107614),(1196,128656685801578),(1198,16912924796),(1199,16107962574),(1201,3416445),(1203,7158160953350030549130),(1204,16644833376),(1208,15973752991),(1209,16644522042),(1210,16644292638),(1211,123709622239385),(1214,1117015317832204385),(1218,23689961532),(1219,131953610063959),(1227,3416411),(1240,103916131229862),(1242,127556637876399),(1243,100617059385486),(1248,15973507238),(1256,16107814998),(1260,4611978784842518355990),(1261,7158178974346951868550),(1263,3481969),(1265,1135030266030686301),(1272,1139513522008613021),(1273,1135037413930401964),(1275,391839008923312153),(1279,130304678666394),(1280,91812375289878),(1284,175930249584669),(1285,35738154819626),(1286,136905372475567),(1289,1053944579265749130),(1290,16107815009),(1292,175930249584699),(1293,8265136746105329164440),(1304,708177872841491411419981119575),(1307,16644685937),(1313,3416427),(1318,71939757254709658328088714),(1327,7084401006900703273116),(1330,104576031414278396255133725),(1334,7637740263871517638790),(1339,86447051377357769156001904),(1340,131956362403937),(1341,119310837670022),(1349,3579078226246335963158),(1350,999919527894032538),(1351,1288077324264357913),(1353,12282364079),(1358,1292566082363932698),(1359,26296350451642499535708185),(1363,986391685037965471),(1369,355825057190371354),(1371,1288061931101593622),(1373,9335061411529963667552),(1375,986376289995956366),(1376,100616656593031),(1385,106115422724249),(1387,1585335794821455960),(1393,123155503849561),(1402,1121530462869053618),(1403,1288077325875011610),(1404,14161469587),(1405,1017936123614609543),(1407,16711876777),(1409,16175161566),(1416,16107069552),(1421,12282380423),(1423,123709555335328),(1426,1818831),(1427,71939720181063231424790694),(1428,9335151511563212128460),(1433,1022417731398590602),(1434,104576695564619044209549341),(1436,708163969013848120577982390350),(1437,1053937981860438159),(1439,6752071330963258826783),(1442,1135029716341719137),(1444,1022417731935420554),(1445,1974494),(1450,3394610782210705539094),(1453,76171182144862937690120394),(1458,157234122448925),(1460,58639839069354975732777094),(1466,544757697290793403921059741836),(1467,7383693401798483610300883088785451),(1469,136354475475033),(1472,14020088509751939129436),(1478,12282306710),(1482,626456299680560257235109888134),(1488,16711876725),(1489,130857051955366),(1496,1585335794821431325),(1498,25841342078998),(1501,106114617516192),(1503,9298239962829606625341),(1505,138554640253129),(1507,139104932995307),(1508,8781695138456325701800),(1511,1085468127255675049),(1513,131953543487662),(1519,139104932921525),(1521,1139547609687875765),(1522,8855419025868774957083),(1526,842273747780214938),(1528,1139540462862180509),(1529,1139539913106366621),(1531,557140121030885110659537952794),(1535,1004388484850630684),(1538,136904365695145),(1541,9187523497083960484006),(1545,15704965226),(1565,113261912268854),(1566,8855491099955487432747),(1567,114852565058373786924490781),(1570,113261912399926),(1571,1080963972637253686),(1577,4464548965583463874585),(1579,35738154688538),(1581,292764214429425686),(1586,1441187618846318617),(1587,819754099772031030),(1588,3579082731498989117471),(1591,67706930159798051551756436),(1593,119861331779730),(1594,3394610782212584628246),(1595,71939720181062681064751242),(1597,119861331779735),(1598,1135039055814991951),(1604,113262180835386),(1606,8855491084563197567006),(1608,102266795909178),(1609,9150638968849547518027),(1612,131956429013022),(1613,109412398870107956041179215),(1617,873796744135131270),(1619,71939720181062681064857742),(1623,12282355862),(1625,8781668101465398689926),(1629,35738087579677),(1644,1121520017172856985),(1649,8191075032089131860107),(1652,14631223386),(1659,7600896314770914394139),(1660,8855274911783164182555),(1661,15033172023),(1664,1080977170870575134),(1666,131955220553814),(1672,986391134678106271),(1676,1080977172481187894),(1681,1022419930287661190),(1682,113260301787166),(1683,810742502202261534),(1686,113262583488576),(1687,824256600088977543),(1688,72844938756707060769087634),(1689,136902486646953),(1690,123159128309824),(1691,102816283992218),(1692,1071980969953902726),(1696,71937949244090909535092874),(1697,7342856270845887489854323978526750),(1703,1121530462668038296),(1705,8264857502583775559738),(1706,8634058098081557733406),(1707,1080983771161567322),(1709,70730351788228314701971594),(1710,138553499172988),(1713,927825093706129432),(1716,123155503783960),(1718,106115422920864),(1720,113259899002904),(1721,123159127982104),(1723,131957099675727),(1725,8228090126223656927371),(1733,1067475718978773158),(1740,1121528814339752105),(1741,136905574195369),(1743,10604142622),(1747,65893320177501174644793375),(1748,1121530462735163553),(1754,123159128227927),(1756,16711876809),(1759,131951999180830),(1760,927825092632322126),(1762,134702456807590),(1763,8634085116382599127127),(1768,1071953480082833547),(1769,1080950778497720350),(1774,129203220398110),(1780,1818799),(1781,106115020071065),(1782,8191106557836413485191),(1800,71939794188743396533059756),(1808,136904768463029),(1810,113261912268887),(1816,15033327712),(1819,13355924648408021327914),(1820,9298244511517399384205),(1822,15101288623),(1823,8043492070650799120522),(1832,1139541010403442861),(1835,124806650757288),(1839,106115422871725),(1845,123615100178952994481725446),(1846,1012654900665982928595003260938),(1858,123155906158622),(1864,8781492450084345192587),(1872,12282380463),(1880,86869069873182),(1883,1843407),(1887,8043708243427744768027),(1888,100617059377302),(1889,846779546028318867),(1900,8265123242997524987979),(1905,83566574952471),(1906,8633913996085943459883),(1908,1008905284121591904),(1911,837756402310529047),(1913,157784281145373),(1918,481935191867514911),(1926,1103488573884522677),(1931,1067475719515660461),(1940,16107962454),(1946,94012606742575),(1965,2213875024314985824278),(1970,122610244132950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576518 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c26482ef02cd 0x177c1c3403b8256 0x3414d803b0532 0x21c04580091a72) (w 0x18641dd83f70652 0x13140958221098e 0x343e38038807f 0x98469c80410076)) (q (w 0x24007849704be 0x79426384c9098a 0x2bfc095826d04f6 0x18641dd803f06aa) (w 0x2e8c02e403989b2 0x341af82031382 0x131430c82cf13fe 0xa82006c1e503da))) (q (q (w 0xee5d18d3906b6 0x13241ad832d02cd 0xac17b404189b6 0x130c290830d0a1a) (w 0x1324262803b0082 0x9ec0f281ed098e 0x136430c8aff0256 0x20dc05988408057)) (q (w 0x38c01588291066 0xe6c23e843d001a 0x9b413d85b7098e 0xae426c8aff0256) (w 0xeec01f835501fa 0x3601c84c50042 0xd6c00980191381 0x6c0b88db902ce)))) (q (q (q (w 0x3f415c8039001a 0x842db803f06aa 0x1314264812b09b2 0x361dd847d0c32) (w 0x4e00180a51cd9 0x13f200cc2fb04a9 0x348c22d402b8a46 0x102c12e810b0206)) (q (w 0xee35487fe8073 0xa5a01fc2670701 0xd940d787c3060e 0x8cc4af404199d2) (w 0x257a024c005099e 0x12426786191b32 0x72c1c982408093 0x10bc22284c107a6))) (q (q (w 0x17630c84530626 0x304c00085370fc5 0x944ae85df0562 0x17c460283071d42) (w 0x10411982310396 0x6ac3348d3280bf 0x1402e805f0c32 0x14234804909a2)) (q (w 0x1242258afe8093 0x6bc60585128093 0xba02ec5230c32 0x174012805f8bbe) (w 0x96c26484c702ce 0x64c02f805680f3 0x29ec00383a3077a 0x1742898075004a))))) (q (q (q (q (w 0xf40c98573003e 0x13640e38619098e 0x15e03c81cb0bee 0x106c01285df0069) (w 0x38e40b38b75062a 0x13642208057124e 0x71c0e585f709ba 0x64c0ca861900f2)) (q (w 0x132401e80490082 0x148c21740358042 0x17e1f484be80af 0x177c4ae8ad70fb5) (w 0x69c2274075804a 0x1f842db832f1702 0x148c09085f113e6 0x120c56b86bb12c6))) (q (q (w 0x18643ed87d30fd2 0x177c367842d0326 0xd40248041004a 0x2141b9404180ae) (w 0x2e34267802d052e 0x148c00f805d035e 0xd436780410c32 0x1c52020caff0092)) (q (w 0x10447b40498bbe 0xbd40de86b880f3 0x154c25f84d709d2 0x56421380f508fa) (w 0x23b445285db01e6 0x114418d886105b6 0x3fc000407b85a6 0x8142138bbf114a)))) (q (q (q (w 0x5c420982f503e6 0x3cc3f184a309f2 0x218418d85db0bbe 0x1ec3ff82d308a2) (w 0x134c43f84710426 0x1fe16088a480f7 0x1b72040c70b1c6d 0x1932042ce3707da)) (q (w 0x21e01284c907b2 0x21c01284cf11c1 0x22e1d28032810f 0x129c17d82ff019d) (w 0x323426782708127 0x258c35f860509ae 0x254c50c867b0cfe 0xac424182db18d2))) (q (q (w 0x135a04dc01b09a6 0xaa2052c4d304e2 0x2ce269801b130a 0xe2c1eb81bf019d) (w 0x1fc41bd845707ca 0x44b984cf0082 0x1dc05982db0ffa 0x6c154848308a2)) (q (w 0x2ce35c892f09a6 0xb4c251817909f1 0x1a04059832308a2 0x134c00d82a90d86) (w 0x1c8421d83488167 0x134c571885b0bc2 0x26c00040bd8006 0x9c42678285017a)))))) (q (q (q (q (q (w 0x10414f847107ba 0x135c5bd842d08a2 0x120c269801b0166 0xb4c07184608137) (w 0x2ce12e84431a6e 0x177c3ed8cbb00c9 0x1fdc03b80050426 0x1314266876b0e92)) (q (w 0xb74064c3d9017b 0x4440540e18996 0x1f5414c801b048a 0x18bc55b8af70146) (w 0x2e8430140f591b6 0x135415a8d5d05c6 0x237c0ab40fd885a 0x135c42a847d056a))) (q (q (w 0x1d0c30c80fd1762 0x1b0c384895f1042 0x1fc43a18cf701ea 0x1dc26584510db2) (w 0x38405e84c5099a 0x23945ff40bd8192 0x5145b28eee8193 0x114459c80c91d0a)) (q (w 0x131405e80770996 0x6c32640c9899a 0xf643fb8ef31022 0x38626280c900ee) (w 0x2154779859d1015 0x37043f88a151762 0x131426580e1108e 0x32445686b9017a)))) (q (q (q (w 0x2f626284cb0272 0x2f426585d912d1 0x7240a340bd898a 0x56401840c98bee) (w 0x38661e85388063 0x1f8c07ac5df10c1 0x177c14c87e281fb 0x20e041808910c2)) (q (w 0x30f41c0806b136d 0x1ae0078009039e 0xb6c03588ef1eb5 0x125414682f5114a) (w 0x3cc2ed832104be 0x1ffc09d84cb10c2 0xe02044c01b102e 0xb6c07b89b5187a))) (q (q (w 0xcc45283630a42 0x11f420b85b70626 0xba407982f5073e 0x1254546847b08ea) (w 0x3c00b832104be 0x6c40b87ff0106 0x3d43f180891622 0x1c2c07083808113)) (q (w 0xd8c2908701136a 0x11f40a583750c06 0x5c1f8847b1ab6 0x22642db84e9001e) (w 0x229416d849505ea 0xc8412f82e90626 0x6c40b808301e6 0x251c30140e18ffe))))) (q (q (q (q (w 0x1bec36e87090a72 0xb6c07084cb00d6 0x16dc1898899114a 0xba407984e905ea) (w 0x6c12f8495102e 0x3f419087ff0106 0x4ec0448cf91622 0x3f435487a68113)) (q (w 0xbdc190826d05ea 0x3c00b80091622 0x1ed414740e18106 0x3d43f1849505ea) (w 0x1dc4041800f0642 0x3e58880e10112 0x1422041c2db1225 0x176c1da4089836a))) (q (q (w 0x38607a87e310c2 0x3ca021c0430c35 0x199a07ac01705be 0x1f5c39588a30566) (w 0x3de00780e10ee2 0x315c16982db00fd 0x5c3ff87d701ee 0x5a40708771001e)) (q (w 0x1fe07a816b102e 0x13e425d86a9007d 0x5ac40b807f0206 0x316c395403f81ea) (w 0x1f8c771816b102e 0x1dc407a8169007e 0x129c3ff403f81c2 0x5c00482d305b6)))) (q (q (q (w 0x2004c01b102e 0x3840078871056e 0x1ac54e40178036 0x1ffc3eb802111e2) (w 0x229407e8009002e 0xfc263803d10c2 0x3843b8800f10e2 0x3ca004c8610bb6)) (q (w 0x114c45240178896 0x21c400b80f3024e 0x243a780e1001e 0x336200bcb1110c2) (w 0x6c4c3403f82da 0x5e430801700d7 0x38da035c06b10c1 0x4a03fc37b16ee))) (q (q (w 0x1b7446d814101f2 0x1a24345817f00fe 0xa32009c6a10d46 0x177c07987e304be) (w 0x122c1f2801307de 0x299422e88a50912 0x1d3c3ce8073166a 0x24395877117ca)) (q (w 0x8444c837b01c2 0x213c00788711622 0x1dc43a788710b2e 0x5c0708009001e) (w 0x2efc10580308027 0x2f943f180a905a6 0xc60108589102e 0xabc155817d0021))))))) (q (q (q (q (q (q (w 0x18fc18e81d51266 0x218453b80ab153e 0xa1402187ff057e 0x4c01088990062) (w 0x1cac035881702ce 0x1d3c4448073002e 0x3843b8800917ca 0x1a1a004cb11001e)) (q (w 0xc346400f8006 0x4e001868e8023 0x7200bc0031cd5 0xc123401d8006) (w 0xc601c84ba8007 0x1da01cc28900ed 0x13240b3406b91d2 0x1fe00d82a880e7))) (q (q (w 0x23a054c59d0445 0x6c062408f8036 0x3d616b8304818b 0x8aa07bc58d0309) (w 0x2d1444240f98b0a 0xe0c55940fd898a 0x2be463941078386 0x1242085c3df0716)) (q (w 0x6c40e825d05a6 0x102c0828298824f 0x49e093812d84ba 0x4340a68b4906f9) (w 0x22d41c04135821e 0x43c16881cf03d2 0x4b40d0893905a6 0x1ddc1da841b0816)))) (q (q (q (w 0x6c40e825d024e 0x1dc00d85ba824f 0x179c2648974825b 0xf4096894f05b6) (w 0x4b626284a912e6 0x2c6c26c82790265 0x26c46e283851b52 0x4b426484c5089a)) (q (w 0x355464680628267 0x18c4848bb480c7 0x8423980990572 0x1324262803d0146) (w 0xe0403b85db025a 0x186401180071a82 0x4cc0f24007853a 0x1cc02081b9000e))) (q (q (w 0x1dc262801b0bb6 0x6e404e4007825a 0x1e00381b90836 0x29b2011c5b70a65) (w 0xbd421e412d9bda 0x4de25b81828267 0x83c0fb85831499 0xcf40c385dd0fa6)) (q (w 0x7c209cc183067e 0x4dc10781f70902 0xcfc19e81870272 0x248406d41378306) (w 0x7241c84139826e 0x32cc00f851503ba 0x95c136401f867a 0x4dc2ee8341003e))))) (q (q (q (q (w 0x4e43be81870306 0x16242be878a803f 0x11cc680401f803e 0x6441808a5e826f) (w 0x6c48183cd0c22 0x251209cc1b51b16 0xae01580d181a2 0xba209ec01d0d85)) (q (w 0x2f220a0c2590592 0x27a0a4c58305ea 0x3c342f9409f83fa 0x52e0128077104a) (w 0x1c94216821116f5 0x1c9436f8d6908e2 0x5762658d7282af 0x2028c05113b5))) (q (q (w 0x1c3c04a81678036 0x1c8c39080490e42 0x35c20abc1570e4a 0x55e3928157099e) (w 0x55a0b5c4cb1ae1 0x90c012415782ba 0xe445f415d80ee 0x51a0bcc0770f46)) (q (w 0x1dc0ae83811402 0xc345ca417b804a 0x8ec0bd8d9e82fb 0xc0ec821682f7) (w 0xc9433c88c707ba 0x1e340bd80a7019a 0x5741c08d9f10b6 0xad4238801b101a)))) (q (q (q (w 0xb40bc872d077e 0x1e3c11d84d1004a 0x10d42168b7b0296 0xe40be400382ae) (w 0x29e4128077004a 0x4fa001c0030dbd 0x19ec45686390196 0x1c3417683230cf2)) (q (w 0x14469b80e30072 0x8ec2688d9f005a 0x2034412807716f6 0x120c2fd80250036) (w 0xc0ab843510ae 0x10b45bd814b0f1e 0x10fa001c157086a 0x132c13840cb88c6))) (q (q (w 0x10b45bd80c90006 0x55c21a802500ee 0x45408b818e8007 0x38c2066c0511a6e) (w 0x18fc0f040038006 0x1c3417684ff0cf6 0x13443b3802d0126 0x38c00d880d104a)) (q (w 0x3241ef878f1a6e 0x1b7c03b802504ba 0x215c2168b7b08a6 0x5c409a8157086a) (w 0x3241ef878f1a6e 0x10d403b802504ba 0x4d62168b7b02ae 0x4d409fc40b0199)))))) (q (q (q (q (q (w 0xf7c064878f08a6 0x10d40128077104a 0xc0ab8b7b085a 0x189c1578900826b) (w 0x31942298013110a 0x2d5425a86790752 0x22ec07d841d115a 0x21e43ca842d0156)) (q (w 0x3ee3fb88690862 0x371c09c86ed0701 0x20b420e82f50a42 0x13ac1ef813510b2) (w 0x4ac274847d085a 0xc5bd81d30626 0x133c42387f710d2 0x3ba40fc80fb0ed6))) (q (q (w 0x2044020842d07be 0x55c00188590036 0x42095c13516f6 0x62c290832f0116) (w 0xabc15585f70be6 0x3b64240872c8023 0x19e434b83c106ea 0x1e5420f80111202)) (q (w 0x1fdc218882d10f2 0x3ec3b584cf108e 0x10b41ef8ee903f2 0x216400d88110082) (w 0x22145bd81570006 0x216432681350256 0x3944213408b826a 0x6e41be40fb9576)))) (q (q (q (w 0x4095cd53029a 0x6c15b886910b2 0x3ba407d88851a6e 0x22c12e842d07be) (w 0x4d45bd80030082 0x22e09a88590c9a 0x4422989d901f9 0xf7c4088ee903f2)) (q (w 0xc5bd842d0036 0x10c441688790f2a 0x22c266876b0156 0x4d43fb885902ae) (w 0x10b467d87db15fe 0x4fa07dc13516f6 0x114c774864d105a 0x3ec1ef813510b2))) (q (q (w 0x10b45bd808b0006 0xc064864c8007 0x21645bd842d01f6 0x1e7c24c4003826a) (w 0x189c35a82af1202 0x19e4009800f18ca 0x22ec63a88ad0752 0x282007c0ab06ce)) (q (w 0xbb41918679115a 0xe400d880d0e8a 0x1443c7808b9a6e 0x215c3b388670192) (w 0x10b403b88250296 0x11bc26284c9007a 0x14ac2ed8003000e 0x19e404087288143))))) (q (q (q (q (w 0x73c1698327055a 0x203401884a70566 0x6c00384e900e6 0x1dc42b82211086) (w 0x131c262802510ca 0xc01e80a10852 0x8464983668103 0x1bc0508567083a)) (q (w 0x21d426388530992 0x59a064c003098a 0x21d401e88ab0992 0x23d415b84c5086e) (w 0x10dc03780ab0192 0x1be00184c90102 0x206003809300e5 0x9403b88250036))) (q (q (w 0x4946bb40c9898a 0x18fc08389970002 0x840a2841f083a 0x132401e842d053e) (w 0x6c26280350192 0x3a07dc0a10006 0x1e243f8880b083a 0x131c26980fb1092)) (q (w 0x6c06480ab0862 0x10b41ef80cf03f2 0x1314050806f006a 0x444ec400f8006) (w 0x20a443b87f5101e 0x7e4007879110d6 0x10b400d83df019e 0x3240558431007a)))) (q (q (q (w 0x284262806f006a 0xdec013400f8006 0x842ef841d1826 0x33a426280350192) (w 0x324055800f0352 0xc05084c5006a 0xa7c6df400f80de 0xd426484c70eca)) (q (w 0x1bc216800f098a 0x34da007c0030142 0x5c403980cf1a46 0x6c00383df04ba) (w 0x242008c4c5006a 0x131c2ef87d5053e 0x4426280350192 0x10b4037800f0023))) (q (q (w 0x3b4007c0a10006 0x108407d8714804f 0x131439187210bbe 0x3c38f84c90e1e) (w 0x440138003098e 0x284001842d004e 0x3e18184a68007 0x2a2c013c0a30a0d)) (q (w 0x26c433800f0e8a 0x13443b381fd055a 0x215c11088250006 0x37a01ac46f00ee) (w 0x121462984d705a6 0x219c1bd89f10e8a 0xc156809b10be 0x97400d880d10ca)))))))) (q (q (q (q (q (q (q (w 0x215c01a83a700ee 0x2c201ac46f0442 0x2a4c14e829704be 0x68c057863b035e) (w 0x92430c82ad17e6 0xe0416a821680df 0x3a8412f80c28123 0x1bc048809f195e)) (q (w 0x1d4c4a7847d0cbe 0x2a2c04a8c690c86 0x175c2548973117a 0x2ac23784d10006) (w 0x3c3a9406f806a 0x12a40008a8b024e 0xd0c15b801b0bae 0x2ac03781fd02e2))) (q (q (w 0x11bc00184d112ea 0x133c2ec400f806a 0xd64be800f801e 0xd42eb8f65001d) (w 0xd4c1e9400f92d2 0x133426782f5080e 0x3e00788f6806b 0x3c262846f0041)) (q (w 0x73c169808480df 0x3ac01884a709d2 0x203415985d50442 0x210c42f801b000e) (w 0x219403b882510ae 0x131c26484c5004a 0x3c03785db0063 0x2462128092810b)))) (q (q (q (w 0x21d42148b3f1006 0x1c04fc7e71156 0x1dd401e84c50fce 0x177c26480eb1036) (w 0x3c0378031010a 0x21400d88f4810b 0x175c007806f0062 0x3b4007806f0062)) (q (w 0x3a840d0814e801f 0xc60038051028e 0x1dc412803d004a 0x134401e803080df) (w 0x1dc012813b077e 0xc345b44031904a 0xe45f6802b00d6 0xb442c8a8b08f2))) (q (q (w 0x11440188843098e 0x1dc012800f0006 0x9ca015c5db104a 0x132c421800f178e) (w 0x17da018c4c510b2 0x132c01cc51b0382 0x3c01882f904e6 0x131442c84cb1086)) (q (w 0xc62ed802b10ae 0x944928f0d09f9 0x146c2ed882500ee 0xc42ed800f04e6) (w 0x132c262884310b2 0xae2ed802b10ae 0xc603b828b0049 0xe04242813d09ad))))) (q (q (q (q (w 0xb4053815d0e8a 0x4ec001885709a2 0x3440cc885b0f1a 0xf442c800f004a) (w 0x132c0658d0480d7 0x1dc01e885900d6 0xac0518031104a 0x22a035c00f0bb6)) (q (w 0x3c268800700a2 0x209403b80250276 0xa62042c85710ce 0x94007802d00a2) (w 0x332045c82500ee 0x1ac045808503a2 0x209401580a30062 0x176c1fc802500ee))) (q (q (w 0x172c6a7402b801e 0xc6262800f17c6 0x2a2c01680930e89 0x104064885909a2) (w 0x4ec007800310ae 0x1ae4128077004a 0x37428381c50185 0xc4c146846d0642)) (q (w 0x9403b825d001e 0x13d410d8380810b 0x684061888d039e 0x3c0e281470532) (w 0x9403b825d0276 0x3c0358085027e 0x9403b88250276 0xac0128077004e)))) (q (q (q (w 0x1ae085800e804f 0xc4c042cd4f03a5 0x46a050c00f0117 0xe5c1e180330052) (w 0x12043bc833f0712 0x4a014c02d05ea 0x11fc632832506c2 0x22b46348679075a)) (q (w 0x1ea444a8a31100a 0x29e0fc813b0136 0x32bc75086f71945 0x20a4016848f0702) (w 0x29c3fa886f10ee 0xa600780290276 0x1fdc44286751175 0x33c050802910d2))) (q (q (w 0x4ec15884d100d6 0xac02080270156 0x42c0f24029801e 0x108c08340a78082) (w 0x2058c13b035a 0x22b433c813b1432 0x1fd2061c0ab028a 0x22b433c80c31432)) (q (w 0x205a061c0ab028a 0x205403287eb0dc6 0x290c05880c3101e 0x11cc15c81450c7e) (w 0xf42638021014e 0x2ac015800f0052 0xbcc6394029804e 0x21a2053c453051a)))))) (q (q (q (q (q (w 0x49c4f1800109ae 0x2a3c45686b9014e 0x33c0498d3701c6 0xc268806b005a) (w 0x3c02080270276 0x5c41a1825d056e 0xd0c040802b0052 0x3c020802902e2)) (q (w 0xdc400a40298056 0xe2c5ef86cf08be 0x1314007828707be 0x3c265805c802b) (w 0x20404280148103 0x56262800f0626 0xb2422c825315e9 0x24e007808185ce))) (q (q (w 0x3a058c05d001d 0x11cc53c40c388e6 0x20c3fb40c9801e 0x131401380ab0192) (w 0x132c058809301fa 0xac00a84c50562 0x17404940158052 0x61a041c4cb001e)) (q (w 0x11ac08b826d0816 0x9740418d37022a 0x560158029002a 0xa63e9830f0581) (w 0x20e09d80950001 0xc4c0148085019d 0x2a2c39c808312ba 0x177c3ec80030fb6)))) (q (q (q (w 0x1ca014c00f0082 0x366c63340b1805e 0x2f425582491652 0x2f600782910626) (w 0x2f4018805718cd 0x2ac01484530d9e 0x177c00a80b1001e 0xc4c042802b004e)) (q (w 0x177c00a80b1001e 0x311a018c02b004e 0x1f543ed800f124a 0x177c05880290996) (w 0xac16480270156 0x311a02bc015001e 0x1b3c22781211786 0x1f4c2f885f7065e))) (q (q (w 0x177c00785230fb6 0x2f60618c46810b 0xc40428c670fb6 0x2ac01484cb0faa) (w 0x177c02b802b0162 0x74a00ac015004e 0x81c165402788fa 0x18646bd822505ee)) (q (w 0x30c02c402983ba 0xc609b800e8057 0x15e00a823b1b3d 0x216007810b12ad) (w 0x1b8c27481510701 0x19e43858d430193 0x415b82db0646 0x1d943af876712ae))))) (q (q (q (q (w 0x349c23987710eee 0x1da4268803d010a 0x10400a8ddd1d62 0x219a065c00f00ae) (w 0xbd469b809b014e 0x88442c808104ba 0x104012807710ae 0x249468c4081801e)) (q (w 0x3c16485df0fb6 0x13240358081014f 0x1c0a066c0570196 0xb841eb85b700f6) (w 0x31f4241893107ca 0x54423983750702 0xc17a848102e2 0x31f203dc057001e))) (q (q (w 0x28403d809b0186 0x15c02080cd05e2 0x32c26482b1001e 0x115c011860280f7) (w 0x145c1ea80708047 0x18641e9803506ae 0x91457d403585ea 0x73c0f382bb00a6)) (q (w 0x16dc3008553057a 0x277c01189e3006a 0x19f4335892f12c6 0xb6c19186790cf6) (w 0x11cc1ba87f710fe 0xbd4240817102a2 0xd626488850c32 0x19e438580c91935)))) (q (q (q (w 0x14e3fb82db0646 0xadc12e812b1a6d 0x21f4061887f00a6 0x1ec0508885006a) (w 0x15c02080cd05e2 0x32c26482b1001e 0x1fc416d8022806b 0x2cc497896306ea)) (q (w 0x1ae435d82f50902 0x8d442a80a50136 0xbc401a88470142 0x3c02b8041019a) (w 0x8e06584c90562 0x8c3ed80bd0fa9 0xbc426480810bbe 0x3c02b8041019a))) (q (q (w 0x30c6ab40238196 0x334178802310d2 0x3c02080cb0992 0xc4049402380ae) (w 0x1334262876b00ba 0x8c2668957001e 0x1dda011c057002a 0x1dac007809b0116)) (q (w 0x21406789571bba 0x1464263800f0082 0x8c26780570996 0x9344ab4015802a) (w 0x8e4f184d70d86 0x2f4c07b851f1425 0xba419583950046 0x105421c84fb0282))))))) (q (q (q (q (q (q (w 0x353c054844f0812 0x1304290851b0a0a 0xb2427b80bf01a6 0x13442ed800f07be) (w 0xc00d8025015a 0x6946d389568047 0xa440e9830b08fa 0xc600d8025012e)) (q (w 0x6c4ab88cb00e9 0x8c067803119d2 0x9405685db0082 0xc00780150036) (w 0x8e0fd80148007 0x5400d8e250049 0x9432680030996 0x30ea001c0150036))) (q (q (w 0x11cc68c40318036 0x177c05387db18ce 0x104267801b004a 0x5400784cd0476) (w 0x106439c40038006 0x2574609802f0faa 0x944ab8ce90bbe 0x1324263803d0042)) (q (w 0x131401180150036 0x5611b80038006 0x122011c02b001d 0x1c84011802b80d6) (w 0x3c00a80410006 0xd623982f08047 0xc00a802b0e41 0x3c00a808a8057)))) (q (q (q (w 0x14c041873080a7 0xc39187250e42 0x104387802b0e22 0x3e001800f002a) (w 0x1cac00784cf1ac5 0x5ac00187250046 0x122007c0030e4a 0x1c8400780158036)) (q (w 0x2cfc38a400f8006 0x1c8c39085df0002 0x1324387803d0e62 0xc38c800f098a) (w 0xe0018721002a 0xc00281b50139 0x9444af400f8a56 0x660818018802b))) (q (q (w 0x11bc037805111dd 0xf403b88250ece 0x176c00780070992 0xd6c273400f8a56) (w 0x2c1c88d388047 0x2e0058d388057 0xa5a015c6190055 0x12600781b504a6)) (q (w 0x1f6c3e681310e71 0x14603b85df19d2 0x1dc2eb85cd12d1 0x97c0ff80f680a7) (w 0x1047508a93019e 0x6d402489c100a6 0x14007861900a2 0x3c0ad40538006))))) (q (q (q (q (w 0x176117810880af 0x1342035c00f049d 0x2e400f405380a6 0x3b045608277179e) (w 0xf8c01d401f8006 0xee00180050fee 0x140a037cf1717e1 0x3e4169863b060e)) (q (w 0x2b042948ea11526 0x11f411f806f015e 0x175c4b484a918d2 0x6d44e0807f001e) (w 0x14024806b0c32 0x1ac01d80770006 0x5da01dc003000a 0x3a8465780cf033a))) (q (q (w 0xec01680410286 0x18640da80491382 0x14c0018005001e 0x23d403b402d89a2) (w 0x1da029c02d0077 0x11cc067406b9922 0x1be007804100ae 0x17c4282837f164d)) (q (w 0xf7c16480bf01a6 0x3c03786190332 0x1fa2038c003000a 0x177c04a8c69004e) (w 0x33c3268ce9001e 0x1ac020807700e2 0x9e007802d00a6 0x1bc466402d92ea)))) (q (q (q (w 0x9e01680270ed6 0xb6013801b0075 0xc6f580d5019d 0x6c0284053801e) (w 0x3c016804100a6 0x1460018005004e 0x1443b58a0d1199 0xc0028027005a)) (q (w 0x270469880ce804f 0x6d4024801f0112 0x1401d800f0c32 0x133c4af80270006) (w 0xd4038801f804e 0x3c00f8041004e 0xb601384cf12be 0x13ec13e8c7b01b1))) (q (q (w 0xcb411680cf07be 0x10401681610662 0x140078027003e 0x3c27a401f8006) (w 0x1400f88f7004f 0x19b41fd402d8006 0x3d42168c7313c6 0x7c21c83df0592)) (q (w 0xb4007806f054a 0xc4c08e805e806b 0x146007804108a6 0x38fc08c807d18dd) (w 0x17c41838d371d22 0x18641a180290a0a 0x10406781dd059a 0x1401a800f09a2)))))) (q (q (q (q (q (w 0xa600f802d0006 0x14e00784970535 0x77402980c702e5 0x140078041019e) (w 0xb34014801f0006 0x134401a80cf03ba 0xc00f80050486 0x21c007802d0082)) (q (w 0x7c002802d0486 0x31cc1ef40298006 0x6600784390032 0xb3449680011271) (w 0xc3401282b709a2 0xc240ee824300a2 0xc00282ff1d86 0x7c0148019019e))) (q (q (w 0x3fc007802d0082 0x6406782ff0612 0x3c01680410052 0x6600f8003000a) (w 0xc00280270c99 0x6600c8859003e 0x3c11c82c90059 0x33a013c019003e)) (q (w 0x397c00d802700f2 0x640078003000a 0x2b4c0014027803e 0x9e00f8019004e) (w 0x5845dd8d6d019d 0x7c00c8e5f004e 0x660018005001e 0xea00fce570055)))) (q (q (q (w 0x9e00180050092 0x132c013805712bd 0x186402e40278032 0x7c4af8003000a) (w 0xec01380190996 0x7c239895e8053 0xa400c84cb004e 0x132c0018005002a)) (q (w 0x6c43ea40158032 0x11ac25d401f816e 0x3c0c380db0696 0x9c05c8506804f) (w 0x3c12e83af1a5e 0x1600c8003000a 0x132c1ec87d502ea 0x193400a80050032))) (q (q (w 0x1600a8005004a 0xf403b85d7013d 0x1c142800f098a 0x1cc1098065000a) (w 0x13244ba8005001e 0x83200ac03b000a 0x3c00284c50042 0x13244ba80150702)) (q (w 0x177c0584015800a 0xd0c1ff80328033 0x139c00684af0966 0x5a401e80150896) (w 0x14001800f00e6 0x14bc017893a801b 0x6c03b803d0bbe 0x34002800302da))))) (q (q (q (q (w 0x5600c8024801b 0x1c0b883430121 0x540078005098a 0x3c0028073001a) (w 0x23dc4bb8010800f 0x34002800f0006 0x2d2c001c0070036 0x732003c95f000b)) (q (w 0x154c15e400d9bd2 0x46001861a801f 0x3bc09940158b06 0xc17a834d062e) (w 0x9e10783808033 0xa64db804d18ed 0x37a2015c58b0701 0x2412016c3810006))) (q (q (w 0x2d6c23b4035825e 0x1f3400687e08077 0x36010818d0fb2 0x23da01ec00309c1) (w 0x177c03b40418036 0x6c06b800c8093 0x3c300400d8006 0xfcc7ad85b7039e)) (q (w 0x18d417182f5003e 0x18fc4b1893301d2 0x3e3e6873916ca 0xa442258ee50501) (w 0xe1c00787e908a6 0x38f41c080770bbe 0x34020813b0036 0xc43ed400d81ae)))) (q (q (q (w 0x2c94006818d0036 0xc01f400d8006 0xc18f84e2801f 0xc6001803a803f) (w 0x19c01b812d194d 0xde001858d054e 0x23a01dc0031649 0xfe2008295011a)) (q (w 0x14639c80f10ce5 0x39402c8e210659 0x17c2029c9270a36 0x186c01f83130a02) (w 0x15f4029403f8006 0x15e0018b0280a7 0x54a02cc00309c9 0xc0aa405d8006))) (q (q (w 0x19600182de80bf 0x2fda035c00319c5 0xc417406f8006 0x1ce00180e680e3) (w 0x7a001c0030085 0x31200fcb1f088e 0xe02021c651023e 0x84c036406180c2)) (q (w 0x1d6114838080db 0xe0203cc1b50701 0x19c1c0405b80b6 0x1ee372838080cf) (w 0xe0203ec2131499 0x84c708407f9ba2 0x20e1098b3a8103 0xe02042c2130f4d))))))))) (q (q (q (q (q (q (w 0x84c0384087879e 0x226109826880e3 0xe02045c213033d 0x84c0a4408d994e) (w 0xa60148380811f 0xe02048ccaf0701 0x395c0054037806e 0x1f6c01d8c3a8017)) (q (w 0x12600d80490127 0x10a04ac01b02e9 0x594033803700d6 0x6c62240378092) (w 0x6343f180110b0a 0x142021c0570036 0x7c01b87d9091a 0x1f4c007802f0e72))) (q (q (w 0x1f340fd803f0fd2 0x594021804100a6 0x634006875b0092 0x14c3f18c450036) (w 0x6343ad81650082 0x3600d800d0092 0x20200fc15f00c9 0x44401840378af2)) (q (w 0x64c01b40318732 0xe340198521011e 0x160c00c803100fa 0x6625b82f50522) (w 0x1e0088589000d 0xc640a8efd101d 0x257a019cee51415 0x65c3f840378076)))) (q (q (q (w 0x3afc01a803f8076 0xd601d800d0fe2 0x684335856d052d 0x75c19188b50cf2) (w 0xec0068d2c8087 0x14601d8c888093 0x1fc03a80610d89 0x11c036405381c2)) (q (w 0x2afc094805d0112 0x11e0af84a10202 0x28da01ac3db0069 0x12a02bc0f30076) (w 0x17600682d302b2 0x128418f83ff02dd 0x15c0068059007a 0x27dc38f403d806e))) (q (q (w 0xfe1ed803b007e 0xec01e844b1a4a 0x15c016801500ee 0xc43af4059806e) (w 0x172018c00d0fd6 0x116006804b008a 0xb400a80350061 0x5a4011403180b2)) (q (w 0x18c3b2402387fe 0x2640188023007e 0x5402c807708a6 0xb406b803700ae) (w 0xec69240238076 0x54011844b007e 0x15c01b802d00ee 0x5461e8bb48047))))) (q (q (q (q (w 0x112c03b872b0156 0xb43b88057006e 0x35c01040318046 0x21c43eb806f1132) (w 0x213c3b88031007a 0x8e01b803b0046 0xc601d818d1889 0x124028804312b1)) (q (w 0x12c018803d802a 0xb4296803b08a6 0x35c011803700ae 0x640194031801a) (w 0xb40c6800d0f9e 0x14b40188447008a 0xdc02b80d70046 0xc42238045007a))) (q (q (w 0x15c01d852d005a 0x6606b8023006e 0xdc02b801f0045 0x840168049006a) (w 0x6601b80d70032 0x824014808d009d 0x2c02d807b06be 0x3041bf86c5010e)) (q (w 0xac03c809100a6 0x2402b803b001a 0x63400c87e3006e 0x7c15f40098046) (w 0x2400a8c3d1416 0x15c0118019102e 0x2102004c037001a 0x176c021829505b6)))) (q (q (q (w 0x15c03b80151066 0x1f4c40487ef004e 0x241a18341067a 0x26002818d001a) (w 0xbf4004400b856e 0x6608b8008801b 0x2200fc1130011 0x4340044021821e)) (q (w 0x9e12e80088047 0x22014c34b0011 0xdf4004402b86b2 0xce20980088063) (w 0x2201ac41b0011 0x12ec0044037810a 0xfe2798008807b 0x22021c2a30011))) (q (q (w 0x1c4004404589f2 0x600580008093 0x22005c0730011 0x141c004404b828e) (w 0x1460828008809f 0x22029caa70011 0x22c004405580aa 0x1660b8800880af)) (q (w 0x2202dcd110011 0xc004405d8816 0x2609380088007 0xbc39c8a090fd1) (w 0x6bc02540618f9e 0x349c006837880c7 0x176c794400d80aa 0x176c4e84065800a)))))) (q (q (q (q (q (w 0x5423782f90072 0xe475b80648073 0x514051804e8073 0x36d401240658072) (w 0x1ae0c4802c80cf 0x114c09184b100d1 0x22b433c80610072 0x255447b85df028a)) (q (w 0x255c0338025015a 0x8640d0803480c3 0x190c32f8039005a 0x19e030803580ca) (w 0xe40308e850015 0x146e9406980ce 0x13c37b803680db 0xde01c8027005a))) (q (q (w 0x1da400c805d0d6d 0x18c00680090002 0x1a400280390006 0x1d9c00a8061006e) (w 0x6033897500ce 0x9c02d8967009d 0x15f427840038072 0x260008d3512e2)) (q (w 0x3600281750e6d 0x20c0218a1b00bd 0x14c0158201009a 0xb400f800300b6) (w 0xe400680270002 0x3401c804e8033 0x8479a803c8057 0x14459982d3006f)))) (q (q (q (w 0x402c802b0182 0xb401c800d0012 0x99c02240198032 0x16c02682648057) (w 0xe4013801f0006 0xc401b8b32803f 0xb4c00f80590a16 0x4402a801500ae)) (q (w 0xe400680090002 0xa6200fc019005a 0xfc00180591666 0x26c2001c039004e) (w 0x11c18c88b50342 0x1240e7820105a6 0xe4013805b00a6 0xf2001c003005a))) (q (q (w 0x9e01680390056 0x8c5998b490061 0xc02c80270042 0x240008039003e) (w 0x601d8019001a 0x6c2be8737012a 0x601d80010022 0xb4c051891309e1)) (q (w 0x73c0d080330062 0x190c32f82170432 0xe00583bf00ca 0x3264049806b12a9) (w 0x3601a8009800a 0x1dac01c806d0015 0x114a004c009001a 0x23dc00080390896))))) (q (q (q (w 0x1014009400b8012 0x30fc00b860107c2 0x315c3f180b50aaa 0xbb423987091226) (w 0x1ce43f48c67003a 0x1dec3ee802f0fc2 0xb401289550bbe 0xe4298800b002a)) (q (w 0x24000844b15fe 0x42005c95711ee 0x4225804b03c6 0xe4001800a801b) (w 0x25d2001c005005a 0xc004800b001a 0x1c0b180008007 0x13a002c8f70006))) (q (w 0xe400180050176 0x3c02040038002 0x600180070002 0xd0400040038686) (w 0x176c01487d2800b 0xc00280010bbe 0xc41280008007 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h92 h95 h107 h115 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2576518 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4062,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1107 82),(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1334 82),Z2331,Z3619⟩,⟨Z648,Z1535,(R u115 Z2621 115),Z3873⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,(R u127 Z2841 127),Z3986⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1161,(R u59 Z2180 59),Z3319⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1395,Z2359,Z3703⟩,⟨Z670,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u115 Z2681 115),(R Z3929 u107 107)⟩,⟨Z917,Z1903,(R u59 Z2914 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4102,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1233 u72 72),Z2261,Z3463⟩,⟨Z555,(R (R Z1473 u31 31) u61 61),Z2379,Z3763⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 (R u65 Z1694 65) 98),Z2733,Z3948⟩,⟨(R u18 Z974 18),(R (R (R Z1984 u7 7) u47 47) u55 55),Z2995,Z4027⟩⟩,⟨⟨⟨Z343,(R Z4120 u107 107),Z343,Z343⟩,Z1280,Z2304,Z3542⟩,⟨(R (R Z617 u68 68) u92 92),Z1509,(R (R Z2482 u104 104) u128 128),Z3816⟩,⟨Z809,Z1764,Z2783,Z3967⟩,⟨Z1053,(R u40 (R u8 Z2027 8) 40),(R u59 (R Z3042 u51 51) 59),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1114 82),(R u98 Z2145 98),Z3221⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1349,Z2336,Z3635⟩,⟨Z653,Z1540,(R u115 Z2630 115),Z3879⟩,⟨(R u18 Z894 18),Z1881,(R u127 (R u115 Z2849 115) 127),Z3993⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1180 u95 95),(R u59 Z2190 59),Z3331⟩,⟨⟨Z518,Z4166,Z518,Z518⟩,Z1404,Z2364,Z3730⟩,⟨Z698,Z1646,Z2692,Z3935⟩,⟨Z948,(R u34 Z1910 34),Z2948,Z4015⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4106,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,Z2267,Z3488⟩,⟨Z565,(R Z1494 u95 95),(R u127 Z2418 127),Z3773⟩,⟨Z755,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z2747 u125 125),Z3952⟩,⟨(R u82 Z1000 82),(R Z2005 u104 104),Z3003,Z4032⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4124,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1286,Z2313,Z3582⟩,⟨Z621,Z1514,Z2488,Z3827⟩,⟨Z816,(R u115 Z1791 115),Z2793,Z3971⟩,⟨Z1063,Z2070,(R u59 Z3080 59),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4070,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1126,(R u98 Z2154 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z471,Z4149,Z471,Z471⟩,(R u59 Z1357 59),Z2342,Z3661⟩,⟨Z659,Z1546,(R (R u115 Z2644 115) u123 123),Z3921⟩,⟨(R u82 Z903 82),Z1888,(R (R (R Z2881 u24 24) u55 55) u64 64),Z3997⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z4093,(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,Z1213,Z2227,Z3341⟩,⟨Z525,Z1412,Z2369,Z3739⟩,⟨Z719,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2710,Z3939⟩,⟨(R u115 Z953 115),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨Z281,Z4111,Z281,Z281⟩,Z1264,Z2276,Z3495⟩,⟨Z592,(R (R Z1499 u95 95) u125 125),(R Z2430 u107 107),Z3800⟩,⟨(R Z771 u95 95),(R u98 Z1735 98),(R Z2752 u125 125),Z3958⟩,⟨Z1025,(R Z2009 u104 104),Z3016,Z4036⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4129,(R Z351 u72 72),(R Z351 u72 72)⟩,(R u18 Z1299 18),(R Z2323 u125 125),Z3595⟩,⟨Z628,Z1526,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R Z825 u72 72),(R u98 Z1839 98),Z2800,Z3977⟩,⟨Z1070,Z2096,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4076,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u98 Z2161 98),(R u127 Z3260 127)⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2355,Z3684⟩,⟨Z666,Z1552,(R (R Z2671 u36 36) u51 51),Z3925⟩,⟨(R u82 Z910 82),Z1898,(R (R Z2909 u104 104) u128 128),Z4004⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1226,Z2235,Z3452⟩,⟨Z541,Z1452,Z2375,Z3758⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R u115 Z963 115),(R u98 Z1949 98),Z2966,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z4115 u107 107),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1271,(R (R Z2299 u47 47) u61 61),Z3521⟩,⟨(R (R Z612 u68 68) u92 92),Z1503,Z2462,Z3806⟩,⟨(R Z776 u95 95),(R u98 Z1740 98),Z2776,Z3963⟩,⟨Z1039,(R u40 (R u8 Z2020 8) 40),(R u63 (R u59 Z3025 59) 63),Z4040⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4133,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),(R Z2327 u125 125),Z3614⟩,⟨Z633,Z1530,(R u98 (R u82 Z2577 82) 98),Z3855⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,Z2805,Z3982⟩,⟨Z1076,(R Z2114 u107 107),(R (R Z3123 u92 92) u128 128),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4063,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1108 82),(R u34 Z2131 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1337 u92 92),Z2332,Z3620⟩,⟨Z650,Z1536,(R u115 Z2623 115),Z3874⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,(R u127 (R u115 Z2843 115) 127),Z3988⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4081 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1176 u95 95),(R u59 Z2184 59),Z3325⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,Z1399,Z2361,Z3706⟩,⟨Z671,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u115 Z2682 115),Z3930⟩,⟨Z922,Z1904,Z2922,Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4103 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1234 u72 72),Z2262,Z3464⟩,⟨(R Z560 u107 107),Z1478,Z2380,Z3764⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2736,Z3949⟩,⟨(R u18 (R u4 Z984 4) 18),Z1995,Z2997,Z4029⟩⟩,⟨⟨⟨Z344,(R Z4121 u107 107),Z344,Z344⟩,Z1282,Z2306,Z3543⟩,⟨Z618,Z1510,(R (R Z2485 u104 104) u128 128),Z3817⟩,⟨Z810,(R u115 Z1778 115),Z2787,Z3968⟩,⟨Z1057,(R u40 (R u8 Z2031 8) 40),Z3071,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4067,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3222⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u59 Z1350 59),Z2338,Z3637⟩,⟨Z654,Z1541,(R u115 Z2633 115),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,(R u127 (R u115 Z2850 115) 127),Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1181 u95 95),(R Z2192 u47 47),Z3335⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,Z1406,Z2365,Z3733⟩,⟨Z701,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2693,Z3936⟩,⟨(R u115 Z950 115),(R u34 Z1911 34),Z2958,Z4016⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4107,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,Z2268,Z3489⟩,⟨Z569,(R (R Z1495 u95 95) u125 125),(R u127 Z2422 127),Z3774⟩,⟨Z757,(R u98 Z1730 98),(R Z2748 u125 125),Z3954⟩,⟨(R u82 Z1009 82),(R Z2006 u104 104),Z3004,Z4033⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4125,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1287,Z2315,Z3589⟩,⟨Z622,Z1515,(R Z2512 u51 51),Z3829⟩,⟨Z819,(R Z1794 u107 107),Z2794,Z3972⟩,⟨Z1064,Z2076,(R u59 Z3081 59),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4072,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1129,(R u98 Z2157 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z472,Z4150,Z472,Z472⟩,(R u59 Z1361 59),Z2343,Z3665⟩,⟨Z660,Z1547,(R (R u115 Z2645 115) u123 123),Z3922⟩,⟨(R u82 Z906 82),Z1892,Z2898,Z3998⟩⟩,⟨⟨⟨Z194,Z4094,Z194,Z194⟩,Z1215,Z2229,Z3352⟩,⟨Z529,Z1413,Z2370,Z3741⟩,⟨Z720,Z1659,(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨Z960,(R u98 Z1937 98),(R Z2962 u123 123),Z4020⟩⟩,⟨⟨⟨Z282,Z4112,Z282,Z282⟩,Z1265,Z2281,Z3496⟩,⟨Z595,Z1500,Z2435,Z3801⟩,⟨(R Z773 u95 95),(R u98 Z1736 98),Z2753,Z3959⟩,⟨Z1027,Z2010,Z3017,Z4037⟩⟩,⟨⟨⟨Z406,Z4130,Z406,Z406⟩,(R u18 Z1303 18),Z2324,Z3596⟩,⟨Z630,Z1527,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R Z827 u72 72),(R (R Z1850 u68 68) u104 104),Z2801,Z3978⟩,⟨Z1072,Z2100,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4054 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4077,Z88,Z88⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2163 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R (R Z1391 u92 92) u123 123),Z2356,Z3686⟩,⟨Z667,Z1606,(R u115 Z2678 115),Z3926⟩,⟨(R u82 Z912 82),Z1899,(R (R Z2910 u104 104) u128 128),Z4008⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4099,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1229 u72 72),Z2236,Z3456⟩,⟨Z544,(R (R Z1469 u31 31) u61 61),Z2376,Z3759⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),Z2729,Z3945⟩,⟨Z964,(R u98 Z1950 98),Z2989,Z4024⟩⟩,⟨⟨⟨Z340,(R Z4116 u107 107),Z340,Z340⟩,Z1273,(R (R Z2300 u47 47) u61 61),Z3536⟩,⟨(R Z614 u92 92),Z1504,Z2465,Z3808⟩,⟨Z804,(R u98 Z1742 98),Z2779,Z3964⟩,⟨Z1048,(R u40 (R u8 Z2021 8) 40),(R u63 (R u59 Z3030 59) 63),Z4041⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),(R Z2328 u125 125),Z3615⟩,⟨Z634,Z1532,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R u127 Z2834 127),Z3983⟩,⟨(R u18 Z1081 18),(R Z2116 u107 107),Z3177,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4064,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1109 82),(R u34 Z2134 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,Z2333,Z3632⟩,⟨Z651,Z1538,(R u115 Z2624 115),Z3875⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R u127 Z2846 127),Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4082 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1177 u95 95),Z2185,Z3327⟩,⟨⟨Z513,Z4164,Z513,Z513⟩,Z1400,Z2362,Z3719⟩,⟨(R Z694 u16 16),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2690,Z3931⟩,⟨Z934,Z1905,Z2946,Z4013⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,Z2265,Z3465⟩,⟨(R Z562 u107 107),Z1479,(R u127 Z2411 127),Z3765⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u34 Z1715 34),Z2739,(R Z3950 u107 107)⟩,⟨(R u18 Z985 18),Z1997,Z2998,Z4030⟩⟩,⟨⟨⟨Z345,(R Z4122 u107 107),Z345,Z345⟩,Z1283,Z2307,Z3553⟩,⟨Z619,Z1512,(R (R Z2486 u104 104) u128 128),Z3823⟩,⟨Z813,Z1779,Z2788,Z3969⟩,⟨Z1058,Z2064,(R u59 Z3074 59),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4068 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3223⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u59 Z1351 59),Z2339,Z3639⟩,⟨Z656,Z1542,(R (R u115 Z2641 115) u123 123),Z3918⟩,⟨(R u82 Z901 82),Z1886,(R u127 Z2852 127),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4086,(R Z139 u68 68),(R Z139 u68 68)⟩,Z1210,Z2223,Z3337⟩,⟨Z522,Z1407,Z2367,Z3735⟩,⟨Z713,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2699,Z3937⟩,⟨Z951,(R u40 (R u34 Z1916 34) 40),(R (R Z2959 u123 123) u125 125),Z4017⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,Z2269,Z3491⟩,⟨Z575,(R (R Z1496 u95 95) u125 125),(R u127 Z2424 127),Z3793⟩,⟨Z763,(R u98 Z1731 98),(R Z2750 u125 125),Z3956⟩,⟨(R (R Z1021 u68 68) u92 92),(R Z2007 u104 104),Z3013,Z4034⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4126,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u18 Z1290 18),Z2317,Z3591⟩,⟨Z624,Z1516,(R u115 Z2525 115),Z3830⟩,⟨Z822,(R u98 Z1827 98),Z2795,Z3974⟩,⟨Z1065,Z2083,Z3111,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2158 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,Z1381,Z2344,Z3670⟩,⟨Z663,Z1548,(R (R u115 Z2646 115) u123 123),Z3923⟩,⟨(R u82 Z907 82),Z1893,(R (R Z2906 u104 104) u128 128),Z3999⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4095,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1217,Z2230,Z3434⟩,⟨Z530,Z1418,Z2371,Z3745⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3942⟩,⟨(R u115 Z961 115),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z4021⟩⟩,⟨⟨⟨Z293,Z4113,Z293,Z293⟩,Z1267,Z2294,Z3498⟩,⟨Z598,Z1501,(R u40 Z2446 40),Z3803⟩,⟨(R Z774 u95 95),(R u98 Z1737 98),Z2755,Z3960⟩,⟨Z1032,(R u40 Z2014 40),(R u63 (R u59 Z3019 59) 63),Z4038⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),(R Z2325 u125 125),Z3602⟩,⟨Z631,Z1528,(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R Z828 u72 72),Z1852,Z2802,Z3979⟩,⟨Z1074,Z2109,(R (R Z3121 u92 92) u123 123),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,(R u59 Z2173 59),Z3317⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2357,Z3688⟩,⟨Z668,(R (R (R Z1627 u16 16) u24 24) u31 31),(R u115 Z2679 115),Z3927⟩,⟨(R u82 Z914 82),Z1900,(R (R Z2911 u104 104) u128 128),Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1231 u72 72),Z2242,Z3460⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),Z2377,Z3761⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 (R u65 Z1689 65) 98),Z2730,Z3946⟩,⟨Z970,(R Z1955 u104 104),Z2992,Z4025⟩⟩,⟨⟨⟨Z341,(R Z4117 u107 107),Z341,Z341⟩,Z1274,(R (R Z2302 u47 47) u61 61),Z3538⟩,⟨(R (R Z615 u68 68) u92 92),Z1506,Z2468,Z3809⟩,⟨Z806,(R u98 (R Z1745 u66 66) 98),Z2781,Z3965⟩,⟨Z1051,(R u40 Z2025 40),(R u63 (R u59 Z3031 59) 63),Z4042⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1331 82),Z2329,Z3617⟩,⟨Z646,Z1533,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R u127 (R u115 Z2837 115) 127),Z3984⟩,⟨(R u18 Z1083 18),Z2117,Z3197,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4065,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),(R u34 Z2137 34),Z3220⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u59 Z1345 59),Z2335,Z3633⟩,⟨Z652,Z1539,(R u115 Z2627 115),Z3878⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R u127 Z2847 127),Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1179 u95 95),(R u59 Z2186 59),Z3328⟩,⟨⟨Z517,Z4165,Z517,Z517⟩,Z1401,Z2363,Z3724⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R Z1632 u16 16) u24 24) u64 64),Z2691,Z3933⟩,⟨(R Z941 u51 51),(R u40 (R u34 Z1906 34) 40),Z2947,Z4014⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,Z2266,Z3467⟩,⟨(R Z564 u107 107),Z1490,(R u127 Z2416 127),Z3771⟩,⟨Z754,(R u34 Z1716 34),Z2745,Z3951⟩,⟨(R u82 Z997 82),Z2002,Z3001,Z4031⟩⟩,⟨⟨⟨Z346,(R Z4123 u107 107),Z346,Z346⟩,Z1285,Z2311,Z3561⟩,⟨Z620,Z1513,(R (R Z2487 u104 104) u128 128),Z3826⟩,⟨Z815,(R u115 Z1782 115),Z2789,(R Z3970 u107 107)⟩,⟨Z1059,Z2065,(R u59 Z3075 59),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4069,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z460,Z4148,Z460,Z460⟩,(R u59 Z1356 59),Z2341,Z3641⟩,⟨Z658,Z1545,(R (R u115 Z2642 115) u123 123),Z3919⟩,⟨(R u82 Z902 82),Z1887,Z2859,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4090,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,Z1212,Z2224,Z3339⟩,⟨Z524,Z1411,Z2368,Z3738⟩,⟨Z718,(R (R Z1656 u95 95) u128 128),Z2700,Z3938⟩,⟨(R u115 Z952 115),(R u40 (R u34 Z1917 34) 40),(R (R Z2960 u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨Z244,Z4110,Z244,Z244⟩,Z1262,(R Z2271 u107 107),Z3493⟩,⟨(R Z588 u16 16),(R (R Z1497 u95 95) u125 125),(R u127 Z2428 127),Z3794⟩,⟨Z768,(R u98 Z1732 98),(R Z2751 u125 125),Z3957⟩,⟨Z1023,(R Z2008 u104 104),Z3015,Z4035⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4128,(R Z350 u72 72),(R Z350 u72 72)⟩,(R u18 Z1297 18),Z2320,Z3594⟩,⟨Z626,Z1525,Z2539,Z3832⟩,⟨(R Z824 u72 72),(R u98 Z1828 98),Z2799,Z3976⟩,⟨Z1069,Z2088,(R (R Z3118 u123 123) u128 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4075,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2345,Z3680⟩,⟨Z664,Z1551,Z2647,Z3924⟩,⟨(R u82 Z909 82),Z1894,(R Z2907 u128 128),Z4000⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4096,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1223,Z2233,Z3451⟩,⟨Z531,Z1447,Z2374,Z3756⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨(R u115 Z962 115),(R u98 Z1948 98),Z2965,Z4022⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z4114 u107 107),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,Z1268,(R (R Z2297 u47 47) u61 61),Z3500⟩,⟨Z604,Z1502,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3805⟩,⟨(R Z775 u95 95),(R u98 Z1739 98),Z2757,Z3962⟩,⟨Z1038,(R u40 Z2019 40),(R u63 (R u59 Z3024 59) 63),(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4132,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),(R Z2326 u125 125),Z3613⟩,⟨Z632,Z1529,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R Z829 u72 72),Z1854,Z2804,Z3980⟩,⟨Z1075,(R Z2112 u107 107),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1158,(R u59 Z2178 59),Z3318⟩,⟨⟨(R Z509 u66 66),Z4161,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1393 u95 95) u123 123),Z2358,Z3697⟩,⟨Z669,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u115 Z2680 115),Z3928⟩,⟨(R u82 (R Z916 u66 66) 82),Z1901,Z2912,Z4010⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4101,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1232 u72 72),(R Z2247 u36 36),Z3462⟩,⟨Z550,(R (R Z1471 u31 31) u61 61),Z2378,Z3762⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 (R u65 Z1692 65) 98),Z2732,Z3947⟩,⟨(R u18 Z972 18),Z1958,Z2994,Z4026⟩⟩,⟨⟨⟨Z342,(R Z4119 u107 107),Z342,Z342⟩,Z1277,Z2303,Z3540⟩,⟨(R (R Z616 u68 68) u92 92),Z1507,Z2474,Z3814⟩,⟨Z807,Z1746,Z2782,Z3966⟩,⟨Z1052,(R u40 (R u8 Z2026 8) 40),(R u63 (R u59 Z3037 59) 63),Z4043⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4137,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),Z2330,Z3618⟩,⟨Z647,Z1534,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,(R u127 Z2840 127),Z3985⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),(R (R Z3198 u61 61) u64 64),Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
