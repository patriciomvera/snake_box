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
private def s2576518 : Store4 := (node (node (node (node (node (lf 548871) (lf 1080969475564880044) (lf 999920078253801626) (lf 3457359)) (node (lf 954862087250813074) (lf 1414163272303001626) (lf 958565) (lf 119856968712216)) (node (lf 6936696433977169445004) (lf 1679561) (lf 16175194287) (lf 16643981347)) (node (lf 11342766215) (lf 63228026216531) (lf 139104127525053) (lf 14631329882))) (node (node (lf 11208351879) (lf 6863008549520194945170) (lf 68725987057693) (lf 3440993)) (node (lf 711652314142883974) (lf 68723570860085) (lf 1621361843598295080) (lf 113260167282716)) (node (lf 122606218076311) (lf 127557845983430) (lf 7852679267) (lf 133052584837166)) (node (lf 58827831894059) (lf 14832804051) (lf 3547567) (lf 13825253454))) (node (node (lf 13624500363) (lf 1499191) (lf 139103322218653) (lf 3260781)) (node (lf 32437539397643) (lf 139101174472885) (lf 131407546245323) (lf 10603749406)) (node (lf 123708011454617) (lf 129207314768011) (lf 139104664576213) (lf 136351656640566)) (node (lf 7315234859) (lf 53332287348821) (lf 3309863) (lf 123159932829786))) (node (node (lf 1204243) (lf 16711606425) (lf 193520556802136) (lf 3375485)) (node (lf 120407194820755) (lf 12953559201) (lf 132507057873101) (lf 12215148598)) (node (lf 1482915) (lf 999912930287337614) (lf 2039929) (lf 13087801408)) (node (lf 20267261990) (lf 50033349713947) (lf 3408193) (lf 16242221170)))) (node (node (node (lf 1335431) (lf 32439284441139) (lf 53332555817045) (lf 3277139)) (node (lf 17044108140551) (lf 103916399648923) (lf 2007269) (lf 131951596797976)) (node (lf 8117414157133615890572) (lf 1876173) (lf 1958095) (lf 102266258800686)) (node (lf 12282290311) (lf 133605361361107) (lf 139104060407996) (lf 15704342595))) (node (node (lf 13356032135) (lf 8929061901273685835922) (lf 123709890977997) (lf 3539297)) (node (lf 48929945346069) (lf 68723839311917) (lf 16712016073) (lf 10469810204)) (node (lf 999887088878043278) (lf 50033081278475) (lf 134706483585203) (lf 105565330604086)) (node (lf 129204361732267) (lf 16443449557) (lf 3391773) (lf 133054732320846))) (node (node (lf 96217938911371) (lf 12282388647) (lf 9298167940976811344028) (lf 3457393)) (node (lf 50029859659787) (lf 139100905971869) (lf 130307900137643) (lf 119857371365406)) (node (lf 1008911880453079192) (lf 630859) (lf 139104933028021) (lf 13087752250)) (node (lf 15906218155) (lf 66526426882073) (lf 3506479) (lf 131956025983066))) (node (node (lf 10403094675) (lf 12953395353) (lf 123709890961569) (lf 3383707)) (node (lf 120409073868939) (lf 614467) (lf 130307900154029) (lf 1597603)) (node (lf 1482925) (lf 8781650092016033906830) (lf 16712114409) (lf 123158187999296)) (node (lf 1071953480082866342) (lf 1558295504352788506) (lf 3522881) (lf 131957099724906)))) (node (node (node (lf 1597579) (lf 102816619602099) (lf 68725718605909) (lf 3391835)) (node (lf 47830836371475) (lf 103366643761306) (lf 16040878279) (lf 86871887822876)) (node (lf 157232243359766) (lf 13893181639) (lf 202317723697256) (lf 113261375242286)) (node (lf 11879653543) (lf 1089987672217763986) (lf 3162371) (lf 16241942642))) (node (node (lf 9597722763) (lf 1482931) (lf 121510733455517) (lf 3178857)) (node (lf 10805780629) (lf 106115557187741) (lf 132506789159081) (lf 133051376877596)) (node (lf 106113677910173) (lf 120410416455883) (lf 134156727763122) (lf 12214517814)) (node (lf 102816082649227) (lf 5973401671) (lf 3473695) (lf 15033172054))) (node (node (lf 113810124955783) (lf 12953510069) (lf 15101321423) (lf 3309941)) (node (lf 102815008792731) (lf 1581121) (lf 1071986469458493610) (lf 128653464518686)) (node (lf 811043) (lf 15906480331) (lf 9298276040562678857908) (lf 123157785346106)) (node (lf 12684992653) (lf 123709622493337) (lf 3359035) (lf 15369764960))) (node (node (lf 12013723795) (lf 864791196094234776) (lf 123709823844512) (lf 95667712540696)) (node (lf 8043618172539944263818) (lf 1663171) (lf 139104127393965) (lf 1335382)) (node (lf 1368103) (lf 925775) (lf 2072701) (lf 133053792796736)) (node (lf 106114751783085) (lf 121510733439131) (lf 3227973) (lf 136355548954736)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 68725987057749) (lf 3244381)) (node (lf 100615985504407) (lf 35738222026797) (lf 127558517047462) (lf 102265050841116)) (node (lf 88521357615247) (lf 927851487757353094) (lf 132507124990128) (lf 11677769774)) (node (lf 15637815465) (lf 7852466261) (lf 3350935) (lf 16913031292))) (node (node (lf 11476787339) (lf 1548469) (lf 139103322218709) (lf 3391851)) (node (lf 17044376608779) (lf 103916399599773) (lf 1630362445917470794) (lf 95668115193886)) (node (lf 123708011454623) (lf 129206375243915) (lf 112434528969722038816768052) (lf 15369420854)) (node (lf 6862972516324592599178) (lf 5839151127) (lf 3260709) (lf 16107044950))) (node (node (lf 927828394254614662) (lf 12953510041) (lf 14966972575) (lf 3424633)) (node (lf 102814874558603) (lf 21475369020) (lf 68727060930667) (lf 138549069316126)) (node (lf 1859747) (lf 1695823) (lf 942167) (lf 133053390143546)) (node (lf 1433647) (lf 136904298930329) (lf 3522875) (lf 136354475212896))) (node (node (lf 14161436819) (lf 1116998272919339160) (lf 8929278099347788546210) (lf 10201096216)) (node (lf 10478164998020038606868) (lf 696387) (lf 9298240007367613317292) (lf 1876131)) (node (lf 100617059377319) (lf 925793) (lf 1711436585126035516) (lf 13826023502)) (node (lf 132504104607919) (lf 120410684874907) (lf 3162443) (lf 138555109113976))))) (node (node (node (node (lf 9518817198302440800262) (lf 1080969475564880040) (lf 990912328639266970) (lf 3490127)) (node (lf 954862087519248530) (lf 1414163272302936090) (lf 1876195) (lf 123155503644696)) (node (lf 8117414157133615939732) (lf 1745097) (lf 1958123) (lf 16644333688)) (node (lf 100617059360903) (lf 50033618214931) (lf 139104597410012) (lf 15033172035))) (node (node (lf 13355835527) (lf 8929061901273753084066) (lf 68725718556701) (lf 3473761)) (node (lf 819738705199775878) (lf 68723570860077) (lf 16712081641) (lf 10469687324)) (node (lf 122606218076303) (lf 1663051) (lf 64329148424243) (lf 136351119769646)) (node (lf 58827026554891) (lf 16443416787) (lf 3383707) (lf 15369617486))) (node (node (lf 7453250302387237781643) (lf 3691405351) (lf 139103053717661) (lf 3309933)) (node (lf 50031738724379) (lf 106115557073053) (lf 131407546245291) (lf 13087522846)) (node (lf 864779649745649816) (lf 8043708269824413548682) (lf 139104664576181) (lf 138550679928886)) (node (lf 11879686315) (lf 48934106603545) (lf 3359023) (lf 14630559834))) (node (node (lf 1812127763) (lf 12953493657) (lf 123710025212121) (lf 3391869)) (node (lf 102815008776331) (lf 106115489988768) (lf 132507057873069) (lf 12483584058)) (node (lf 1417385) (lf 1071970524325265550) (lf 8121131097) (lf 113262583201856)) (node (lf 166029410254886) (lf 1558296054712647754) (lf 3440961) (lf 16643981413)))) (node (node (node (lf 1597575) (lf 32439284424723) (lf 53332555817037) (lf 3342675)) (node (lf 30238650343447) (lf 102816351084699) (lf 16040927459) (lf 133051108442136)) (node (lf 1302559) (lf 1876181) (lf 1958063) (lf 105564793733166)) (node (lf 6715398561535624495238) (lf 133604958691475) (lf 1139544861982818492) (lf 15705071722))) (node (node (lf 891803995751956615) (lf 1482805) (lf 139103322218715) (lf 3162467)) (node (lf 1261056275853262868) (lf 68723839311901) (lf 16712016041) (lf 15369207836)) (node (lf 999887088878010510) (lf 99739700883462732043010058) (lf 133605898215603) (lf 12214362166)) (node (lf 102815948431499) (lf 16443482325) (lf 3490077) (lf 136353267253326))) (node (node (lf 113810124955787) (lf 12282388631) (lf 9298167940976811278492) (lf 3482023)) (node (lf 50031738740763) (lf 139100905906333) (lf 131407411962027) (lf 123155906297886)) (node (lf 1008911880453062808) (lf 6241755211) (lf 9298276040563618513076) (lf 113262180548666)) (node (lf 12685025453) (lf 53332287332377) (lf 3522863) (lf 133055537627226))) (node (node (lf 12013707411) (lf 16711688361) (lf 123709958095064) (lf 85772107743256)) (node (lf 6862900449933387776138) (lf 680003) (lf 139104396091597) (lf 13825064995)) (node (lf 1876141) (lf 7583948877) (lf 16712114393) (lf 15369502784)) (node (lf 1071953480082866318) (lf 122610379350227) (lf 3547567) (lf 136355146301546)))) (node (node (node (lf 1335443) (lf 133602945179827) (lf 51133398294557) (lf 3473755)) (node (lf 47830836371463) (lf 102816283967642) (lf 16040878247) (lf 10469269532)) (node (lf 19193389082) (lf 113812943986823) (lf 132507057856689) (lf 11677646894)) (node (lf 1384615) (lf 1744981) (lf 3187075) (lf 16643981379))) (node (node (lf 10403029131) (lf 12685058227) (lf 139103053766861) (lf 3211625)) (node (lf 972865490711134356) (lf 139101174472891) (lf 9150666052578913616040) (lf 136349911810076)) (node (lf 123705863954589) (lf 129206509478091) (lf 133605831098546) (lf 119858981978166)) (node (lf 129205167055019) (lf 5973401623) (lf 3490079) (lf 827478))) (node (node (lf 113811198697607) (lf 12282405017) (lf 15101321375) (lf 3342709)) (node (lf 120407194837147) (lf 21475369020) (lf 1062978719843958954) (lf 131951999451166)) (node (lf 1368227) (lf 13758980237) (lf 991347) (lf 15369453626)) (node (lf 15906349229) (lf 136903762026649) (lf 3391803) (lf 128657893703776))) (node (node (lf 14161207443) (lf 1116998272919437480) (lf 1859683) (lf 100065759117336)) (node (lf 8043618171440365453450) (lf 1728707) (lf 9298240007368016167116) (lf 14630469667)) (node (lf 30239724216359) (lf 7584096333) (lf 1711436585663037532) (lf 136352327729216)) (node (lf 132503030849709) (lf 121510733373595) (lf 3260741) (lf 138554572243056)))) (node (node (node (lf 2617434119) (lf 133603213631667) (lf 53332555767837) (lf 3318163)) (node (lf 100615582834823) (lf 35738222026781) (lf 130857454583974) (lf 105563585773596)) (node (lf 122606352326811) (lf 14564270279) (lf 132507124957360) (lf 15369355310)) (node (lf 1908905) (lf 7852499029) (lf 3416479) (lf 13825130574))) (node (node (lf 13624270987) (lf 1482901) (lf 123709890928797) (lf 3457387)) (node (lf 32437673631771) (lf 139100906021037) (lf 1630362445917470762) (lf 100066161770526)) (node (lf 106113677893785) (lf 129207314800843) (lf 139104933028083) (lf 128655075131446)) (node (lf 8633859947400709554314) (lf 5839052823) (lf 3309861) (lf 16241279062))) (node (node (lf 927837190347636870) (lf 16711688375) (lf 1008928926708908190) (lf 3449251)) (node (lf 120407060603019) (lf 2621505) (lf 110016382146554406048989228) (lf 11677319203)) (node (lf 10773348927599370633250) (lf 183623744045126) (lf 942135) (lf 136351925076026)) (node (lf 166029410254886) (lf 136903761928345) (lf 3277117) (lf 138553498501216))) (node (node (lf 29139004497941) (lf 1116998272785121432) (lf 827491) (lf 13087473688)) (node (lf 1279072875734867994) (lf 1459221260487196738) (lf 16175194347) (lf 16107044899)) (node (lf 11745435815) (lf 1728595) (lf 139104664527069) (lf 704579)) (node (lf 132504104607917) (lf 999920078253867210) (lf 3244363) (lf 132504104607917))))) (node (node (node (node (lf 1138823) (lf 1080969475564863656) (lf 999919527894007962) (lf 3539279)) (node (lf 1237015) (lf 1414162721943142426) (lf 1908965) (lf 15369175064)) (node (lf 8117414157133615939724) (lf 1876169) (lf 16040943823) (lf 16912769148)) (node (lf 12282355879) (lf 63228026183699) (lf 139104597409980) (lf 15033983072))) (node (node (lf 11208417415) (lf 8929043885775664726162) (lf 105181121531399715324264476) (lf 3490145)) (node (lf 819742003734659206) (lf 68723570860061) (lf 16175145161) (lf 119857237147676)) (node (lf 720663361889681550) (lf 50033081294923) (lf 7718330451) (lf 138550143057966)) (node (lf 102816082665643) (lf 14295916693) (lf 3424537) (lf 128656685744206))) (node (node (lf 112711552966797) (lf 3691405335) (lf 139103053652125) (lf 3285391)) (node (lf 32437673615379) (lf 139101174472877) (lf 130307900334283) (lf 113260301500446)) (node (lf 1008894837821505688) (lf 8634004080183119200394) (lf 134706483601589) (lf 105565599039546)) (node (lf 12684992683) (lf 66526963769431) (lf 3408175) (lf 15369715802))) (node (node (lf 5570453523) (lf 16711688373) (lf 123710025212065) (lf 3416479)) (node (lf 120409073901723) (lf 1597507) (lf 139104127639757) (lf 12886237248)) (node (lf 1482921) (lf 1071978770998050958) (lf 1693419988130267224) (lf 12885606464)) (node (lf 97318524510375) (lf 1558296054712647706) (lf 3473729) (lf 16644874360)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 68725987057755) (lf 3539287)) (node (lf 47830836387863) (lf 103366643826858) (lf 15638225063) (lf 136349643374616)) (node (lf 157232243359766) (lf 1026937276964864194) (lf 16040714415) (lf 11677491246)) (node (lf 1384489) (lf 133605361344659) (lf 1958111) (lf 16107044931))) (node (node (lf 5033385995) (lf 7852171315) (lf 123709890977949) (lf 3260771)) (node (lf 10268893333) (lf 95509714830349899516968988) (lf 136905372803273) (lf 128653330300956)) (node (lf 999886538786652302) (lf 99740291179273090748661770) (lf 134156727894226) (lf 13087719478)) (node (lf 129205167038635) (lf 16443416725) (lf 3359007) (lf 138552290541646))) (node (node (lf 113811198697611) (lf 12282290327) (lf 9298154428528259072156) (lf 3539313)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 1071986469458690250) (lf 10604027934)) (node (lf 319523) (lf 893005) (lf 9150688575524852891828) (lf 12482953274)) (node (lf 11879686285) (lf 66526963769369) (lf 3277107) (lf 136354072559706))) (node (node (lf 14161191059) (lf 16711688345) (lf 123709958095008) (lf 86871619387416)) (node (lf 8043492070650799079562) (lf 811075) (lf 139104396091565) (lf 13825761358)) (node (lf 1876149) (lf 7584096335) (lf 16712016089) (lf 128655746220096)) (node (lf 1071953480082833550) (lf 122610379350171) (lf 3178821) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 133603213615283) (lf 51133398229021) (lf 3490139)) (node (lf 47832447049751) (lf 1548349) (lf 130857454813382) (lf 95667980976156)) (node (lf 19193389078) (lf 13490512007) (lf 132507124990184) (lf 119858445107246)) (node (lf 15637749927) (lf 5973385299) (lf 3293443) (lf 16644595832))) (node (node (lf 13624254603) (lf 12148170901) (lf 121510733389981) (lf 3342697)) (node (lf 1269787) (lf 103916399665309) (lf 1925227) (lf 138548935098396)) (node (lf 106113677910169) (lf 129207314784459) (lf 2007157) (lf 123157516910646)) (node (lf 129204361715851) (lf 5839151175) (lf 3522847) (lf 1876054))) (node (node (lf 113811198828687) (lf 16711606453) (lf 14967070927) (lf 3252619)) (node (lf 102814874558611) (lf 21475369020) (lf 1071985919098699946) (lf 133051511095326)) (node (lf 1400995) (lf 15906611405) (lf 991319) (lf 128655343566906)) (node (lf 15906218125) (lf 136904298930377) (lf 3473723) (lf 131956428636256))) (node (node (lf 12013756563) (lf 1116998272919437464) (lf 13060808269526108487714) (lf 102264782405656)) (node (lf 8043618172539877081226) (lf 1859779) (lf 8855504637150434525356) (lf 14631067738)) (node (lf 30239724199943) (lf 794701) (lf 1711436585663037500) (lf 138551351017536)) (node (lf 106114751783081) (lf 122610245066955) (lf 3293509) (lf 136355683172466)))) (node (node (node (lf 4764917767) (lf 133602945163411) (lf 68725987057741) (lf 3375457)) (node (lf 100615985488019) (lf 68723839311931) (lf 130857051930790) (lf 10469531676)) (node (lf 122606352326807) (lf 15638012103) (lf 132506990739632) (lf 128654538260526)) (node (lf 1400875) (lf 7852433429) (lf 3482023) (lf 119860592590926))) (node (node (lf 11476885643) (lf 2007221) (lf 139103322218701) (lf 3506539)) (node (lf 50029859676187) (lf 139100906021021) (lf 1630362445917274154) (lf 102265185058846)) (node (lf 123705863938201) (lf 120410416439435) (lf 136905641320661) (lf 131953610063926)) (node (lf 8633913990596238000266) (lf 12617969311018801217558) (lf 3326245) (lf 16643981398))) (node (node (lf 927837191354310794) (lf 12282306713) (lf 1843297) (lf 3187075)) (node (lf 120409073885339) (lf 21475369020) (lf 110016824881924623227781164) (lf 11678277678)) (node (lf 1384611) (lf 122609439695047) (lf 712759) (lf 138550948364346)) (node (lf 166029410254886) (lf 1008925627771322520) (lf 3350935) (lf 15705350250))) (node (node (lf 99516339658901) (lf 1531963) (lf 860261) (lf 113259898847256)) (node (lf 121506840682651) (lf 1679555) (lf 1974511) (lf 16107462768)) (node (lf 100616656707719) (lf 50033618231379) (lf 139104664527037) (lf 1597526)) (node (lf 132504104607913) (lf 8191345281055680184474) (lf 3342667) (lf 132504104607913))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 1810525) (lf 3162451)) (node (lf 17044108140563) (lf 103916399648939) (lf 1941733) (lf 128653061865496)) (node (lf 8117414155484147122316) (lf 1745101) (lf 16040943791) (lf 100067235512366)) (node (lf 11745419399) (lf 102158438002440724053245970) (lf 139104597278908) (lf 1876163))) (node (node (lf 13355901063) (lf 8929061900174174208146) (lf 123709890978005) (lf 3514795)) (node (lf 1253401) (lf 68723839311925) (lf 16175145129) (lf 123155772080156)) (node (lf 999887088878043286) (lf 58829979639883) (lf 134706483716275) (lf 102266795671606)) (node (lf 96218878664843) (lf 14832836821) (lf 3375389) (lf 131955220676686))) (node (node (lf 112161729912970) (lf 3691307031) (lf 8265136760400524181660) (lf 3375473)) (node (lf 32437673615371) (lf 139101174472861) (lf 130307900334251) (lf 10603905054)) (node (lf 1008911880453079196) (lf 8634058123378647646346) (lf 139104933028053) (lf 12482797626)) (node (lf 11611234445) (lf 53332287348761) (lf 3457327) (lf 128657491050586))) (node (node (lf 10134659219) (lf 16711590041) (lf 123710025179297) (lf 3539325)) (node (lf 120409073868947) (lf 581699) (lf 139104127639725) (lf 1335363)) (node (lf 1876137) (lf 1071978770998018190) (lf 136905641238745) (lf 119859653066816)) (node (lf 97318524477583) (lf 1558296054712582170) (lf 3506497) (lf 16913309820)))) (node (node (node (lf 1335435) (lf 92487031301390908245950482) (lf 53332555816989) (lf 3359067)) (node (lf 47832447000599) (lf 103366643826842) (lf 15637995687) (lf 138548666662936)) (node (lf 157232243359766) (lf 1630279) (lf 1974385) (lf 13087653934)) (node (lf 7046766631) (lf 981901281160872082) (lf 1949918) (lf 16107724912))) (node (node (lf 5033517067) (lf 7852236853) (lf 139103053766869) (lf 3309923)) (node (lf 119307280507029) (lf 106115557187757) (lf 136905372803241) (lf 131951865233436)) (node (lf 88521357631641) (lf 99740291233316286277107722) (lf 134156727894194) (lf 113261912113206)) (node (lf 129204227498123) (lf 5973401683) (lf 3408159) (lf 14630469718))) (node (node (lf 96217938911367) (lf 100617260679318) (lf 15101321435) (lf 3277173)) (node (lf 87421711769739) (lf 9298023808193998979228) (lf 1071986469458690218) (lf 15369224222)) (node (lf 417827) (lf 14832738507) (lf 9298262528114529304756) (lf 119859250413626)) (node (lf 15906250925) (lf 136904298930389) (lf 3326259) (lf 138553095848026))) (node (node (lf 10403111059) (lf 16711491737) (lf 123709958062240) (lf 10939990040)) (node (lf 8043618172539944263826) (lf 1630403) (lf 132507057627309) (lf 704547)) (node (lf 1026919682631073954) (lf 794703) (lf 136905574121688) (lf 131954281152576)) (node (lf 1071952929991475342) (lf 121510733439179) (lf 3195205) (lf 133057014022256)))) (node (node (node (lf 873787397950750854) (lf 133602810945683) (lf 68725718605853) (lf 3539291)) (node (lf 100615582834835) (lf 35738222026805) (lf 130857454813350) (lf 100066027552796)) (node (lf 88521357615255) (lf 13893165191) (lf 1085498367919587504) (lf 123156980039726)) (node (lf 1450153) (lf 7852433491) (lf 3326211) (lf 16912449603))) (node (node (lf 10403045515) (lf 16443154611) (lf 139103053766813) (lf 3359083)) (node (lf 17044376608787) (lf 139100906021045) (lf 59930564976683) (lf 10940039198)) (node (lf 123705863954585) (lf 120410282221707) (lf 68727329415253) (lf 12214640694)) (node (lf 129205167022219) (lf 47834326425623) (lf 3178789) (lf 15704342614))) (node (node (lf 783713206178758790) (lf 12953510057) (lf 14967070879) (lf 3277175)) (node (lf 120407060603027) (lf 21475369020) (lf 1941613) (lf 136350046027806)) (node (lf 1466531) (lf 15906480269) (lf 991287) (lf 131953878499386)) (node (lf 8707709976289488486540) (lf 123709622395033) (lf 3506491) (lf 133055940280416))) (node (node (lf 14161240211) (lf 1116992775226982552) (lf 16309379299) (lf 105563317338136)) (node (lf 1286173) (lf 630851) (lf 9298226494919463764140) (lf 15033720928)) (node (lf 10846928731713944436742) (lf 925773) (lf 1711436585662906428) (lf 13825065027)) (node (lf 132503030849705) (lf 122610245066907) (lf 3342661) (lf 138554706460786)))) (node (node (node (lf 10134610055) (lf 133603213598867) (lf 53332555702301) (lf 3408225)) (node (lf 100615985488007) (lf 33539064504349) (lf 1908841) (lf 13087506460)) (node (lf 122606352326799) (lf 15638143177) (lf 1990771) (lf 131953073193006)) (node (lf 32438747504683) (lf 14564368595) (lf 3514795) (lf 123159127523406))) (node (node (lf 13624369291) (lf 16443220149) (lf 123709890863261) (lf 3539307)) (node (lf 32437539397651) (lf 106115557138589) (lf 1630361895557480490) (lf 105563719991326)) (node (lf 123708011454621) (lf 129206509461643) (lf 136905641320629) (lf 133053121708086)) (node (lf 1417261) (lf 1777753) (lf 3162407) (lf 16912449622))) (node (node (lf 927837191354310790) (lf 16711606441) (lf 6510321753) (lf 3219847)) (node (lf 102815008776339) (lf 12953559217) (lf 139104396091627) (lf 12214255651)) (node (lf 1417379) (lf 1071978770998051014) (lf 1684412238985347126) (lf 12885450816)) (node (lf 20267261994) (lf 1794139) (lf 3375425) (lf 16108003440))) (node (node (lf 117108525703317) (lf 1414163272303001642) (lf 893029) (lf 10201251864)) (node (lf 121508719763613) (lf 1745091) (lf 16175194319) (lf 16241680498)) (node (lf 12282306727) (lf 63228026200147) (lf 139104664395965) (lf 14630469699)) (node (lf 864788446912544936) (lf 999920078253867162) (lf 3359055) (lf 864788446912544936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16b23fdc36d0f55 0x1ffe2ef87fd8cd2 0xe41b248018222 0x201633485de9007) (w 0x1a22403c7ff05b1 0x20263f887d5079a 0x1d6c405c0cb0221 0x17a2406c7cd0dae)) (q (w 0x203e16d85e98b42 0x16cc16d859f0bcd 0x204e05a828e9023 0x125232cc65b0cb1) (w 0x19a42e1481588ee 0x20663fe861c902f 0x19a42e8481b822a 0x20761bc86d28ba3))) (q (q (w 0x170a40fc193049d 0xcec1fd4805900a 0xbc417a84cc9043 0x20960ca84b29047) (w 0xd92413c6690c8d 0x16842da4829806e 0x20b60d981ee9057 0x2d4417c19d0521)) (q (w 0x16b42e1811303be 0x205c32345ad8b46 0x20ce05a82909063 0x20d63e4840f0d5d) (w 0x20de2e3864b0b61 0x44a41cc29b0d5d 0x1554389483b8196 0x15743a0483d8e46)))) (q (q (q (w 0x155c398483f8aaa 0x77a420c83f0f7a 0x1ae435e88438342 0x55c10f8016908b) (w 0x212614e82d4908f 0x204a425c23d0aa1 0xb5c0898813852a 0x168c2ce85df0b62)) (q (w 0x4522e1c5c30b8e 0x8c4110484d8116 0x7140e48584909f 0x214e2e885de90a3) (w 0x215614e82d704fe 0x215e22981390255 0x11b242cc4df0a29 0x61424b485b889e))) (q (q (w 0x217e29d853090bb 0xb64430c7ff0229 0x1dd4158875c90c7 0x219e1eb846e90cb) (w 0x219416382bd0e89 0x198c332861e90cb 0x21ae02a812890d3 0x21b63be86f1002d)) (q (w 0x179c312c6270c49 0x1806325860090df 0x1782301c6270c05 0xb64438c6630cca) (w 0x35c06d801690e7 0x21de334860e90eb 0x167c2eb48798c3a 0x21f633285d290f7))))) (q (q (q (q (w 0x21ec30a487f8b5e 0x1b8c43a874e90f7 0x1bd400b48758e92 0x35406c86f58f02) (w 0x198243ac87501ba 0x1e6400b488190ee 0x1b9400b48838e0a 0x1e1400b46e58ec2)) (q (w 0x1b8c00b46f78dee 0x16642fb46e38e92 0xc32442c5bd05f6 0xb8a443c43d0872) (w 0x22261628589039e 0x171a445c18503d1 0x17940f085c78b3a 0x3c400680ee911b))) (q (q (w 0x4400a80ea81df 0x3c637c801681d7 0xbcc1fd46f9861a 0x81c140488f85e2) (w 0x121c24485829123 0x1efc2aa87f89127 0x1d942ae8728912b 0x1aec2ae86c6912f)) (q (w 0x1cb437080169133 0x172e2d085ca8dc3 0xb1444dc1f105c5 0x227e2ae8742913b) (w 0xc32450c185049d 0x199433144338866 0x167e2cf85b29147 0x1ec42d9c5550fb1)))) (q (q (q (w 0x1ed4378816e914b 0x229e2f682fa8de3 0x22a624384890b09 0x1c163f3870502dd) (w 0x1d6a455c4530b1d 0x1b5a456c74d0aaa 0x1b5a457c6c70aaa 0x16f2458c6bb0aae)) (q (w 0x7ba2ccc15b0b32 0x92400b85bd806e 0x694148828d00ea 0x22d6244852e9167) (w 0xf414648b78906 0x21bc16c48b9851e 0x15422c812c90df 0x1d942ac87709177))) (q (q (w 0x22fe29d852e917b 0xb62460c477099d 0x11442c748c3911a 0x17fe33485fe918b) (w 0x432463c6650c21 0x14ec2b748c99056 0x233630085b09197 0xb8a467c4a30f71)) (q (w 0x15543da48d183f6 0xcf41fd48d38fca 0x614285849a91ab 0x23660c281ee91af) (w 0x236e14e829b0d69 0x2376358829b0eb1 0x237e17782f50939 0xa42470c8110229)))))) (q (q (q (q (q (w 0x16f62c681b10b7a 0x238e36e870f002d 0x1bb63bc86ed002d 0x14b2472c2350105) (w 0x452473c4830912 0x1452474c1e1106e 0xc7c28d48eb89de 0x23be2ce864891db)) (q (w 0x23c638983c50e45 0x1a9c3ed84170f81 0x19a6334863691e7 0xa0a47ac31706cd) (w 0x9d247bc2a50342 0x9da13ac27902ca 0xb6a13cc16302d2 0x20c4288488d911a))) (q (q (w 0x144441386369063 0x66c28d46378976 0x58c0b48272904f 0x23ee0cb81fe91f3) (w 0x23f617782f106bd 0x1ee247fc6690cc1 0x121c27b490186f2 0x8c411c828e9207)) (q (w 0x241e2ef82d6920b 0x1642484c8530501 0x6840f1490b8cba 0x4362cf810c921b) (w 0xb62487c2ab05b1 0xa488c1df100a 0x24022c8c5930b22 0x14d42ba459383f2)))) (q (q (q (w 0x24560e181bc9227 0xb5a48bc6650b89 0x3fc0a54919852a 0x214e42982829237) (w 0x24763ad81a10e45 0x176248fc295105d 0x174433045a18b42 0xf401f84d48bb3)) (q (w 0x248e1b887d49243 0x249601c803b09a9 0x1792493c3790f4d 0x10ca2cec6490b3a) (w 0x249c3cf442f885e 0x192641881de8867 0xa42494c3a90a99 0x192c31d492b87e2))) (q (q (w 0x7140e581ea925b 0x24c61068280925f 0x18e2499c1a10979 0x245c31c49358cca) (w 0x245e1d585888c73 0x24de17882f30809 0x181e2f6865d0c0d 0x166e2cd85c503bd)) (q (w 0x17b42fcc65d0bf1 0x49a195c2fb0656 0x15447149398272 0xacc2c3493b80a2) (w 0x24fe28d86d2927b 0x11aa4a0c4d90af1 0x1dba4a1c39f0742 0x20c40f0494586e2))))) (q (q (q (q (w 0x251e28683649063 0x1a6a4a4c4290619 0x1544a3494b854a 0x25360b48204928f) (w 0x163a4a7c1cb0599 0x4cc236495189fe 0x25561ea830c92a7 0x9ea2cdc59b0ba5)) (q (w 0x8f42a745d382c6 0x109c4a4454f8ade 0x80c0b182009293 0x80e0da81ee8403) (w 0xda24abc5c703bd 0x5a1b4c50d00aa 0xb8a337c67b0cde 0x19842bc467b8472))) (q (q (w 0x242c2f645a38b46 0x1132485c2fb0006 0x5a226c2b30562 0x65c13b415d82ba) (w 0xdc43e4495985c6 0x4a4037885692b7 0x257e10d829292bb 0x56a4b0c2af0521)) (q (w 0x140c3db4885910a 0x25961b887b892c7 0x1a8a2cdc59b0505 0x11824b3c7af0186) (w 0xc1c225486f90de 0x86c12744498892 0x6b40c9816e8897 0xa3c149824f0472)))) (q (q (q (w 0xdc438f49698436 0xeac296496b8e22 0x25be1c483ff12db 0x15ba484c90905b1) (w 0x140c46049718336 0x25ce40c84609183 0xd3c1ff49758222 0x2340884977880a)) (q (w 0x25ee10d853292f3 0x44a4bec6650b5d 0x2606140897f90fe 0xca44854983853a) (w 0x11dc2964985864a 0x21fe43f8282930f 0xd124c4c1d30b05 0x262e1ff83fb007e))) (q (q (w 0x160c11c81d302dd 0xd5427b498d92e2 0x263e072828e89ef 0x168e1f185a30c1d) (w 0x146a307c4d90971 0x264e2c689918946 0x18424cac3b308c1 0xf9c405897d92fa)) (q (w 0xdf448549978196 0xf4418643838706 0xf3c4aa43d187ae 0xc9c05e83e687af) (w 0x14540e784f69217 0x192c30944f78a36 0x12fc1f1863b8c76 0x2ec088464b864e))))))) (q (q (q (q (q (q (w 0x266620683e692ab 0x1182414c03f1051 0x266e1f2887990f2 0xcb42cb85dd0bf9) (w 0x86c29745fd8006 0x267e0698128933b 0xa4428d857d09f1 0x62c11081630322)) (q (w 0x15422bec2370b1a 0x9242be49a189ce 0xe3c24b852d0a66 0x133c18c8303063a) (w 0x12ca2bec4770b1a 0x151429e816f09c6 0x268c124852e9347 0xe3a4d2c195061a))) (q (q (w 0x26840b749a78e1e 0x269c2968533046e 0x62c4d283030952 0x1b7424a849d032a) (w 0x11dc2c6870f0e36 0xd0419c803f0afa 0x1b7426a84cf067e 0x11dc2c6870f0e36)) (q (w 0x15141104339801a 0xce42968533036e 0x15f600686dd08ee 0xa424d0c36f0e2d) (w 0x6dc4af49a5852a 0x26a62538496934f 0x5bc27c89ab82fe 0x14b40d785450a82)))) (q (q (q (w 0x1c6c36e84770672 0xbea19cc58d060e 0xce42be45f78bee 0xd8e2c683628673) (w 0x198c332861f08c1 0x211c0e481b88afb 0x11dc2c6853309aa 0x198e36e870f0672)) (q (w 0x5c10e85570e0d 0x14cc29e87230dba 0x198c38784c50a5a 0xaf434a43398672) (w 0x13e40c089a88cc7 0xa424b418182de 0x58c4d184950e47 0x14b42a285410302))) (q (q (w 0x163419c830708ee 0x163a0c0c71b0dba 0x21c42bc43398a0a 0xa74438c2d70a8b) (w 0x15ca4d4c7091347 0xde438f486990d2 0x26be0db8846935b 0x26c6110800d0371)) (q (w 0x243a4d9c8190221 0xd7a4dac6290bd2 0xa024dbc3650046 0xa2c0dc49b9854a) (w 0xa9414687088517 0x6042c749bb852a 0xdc438841818a06 0xa2e01e828a937b))))) (q (q (q (q (w 0xa40bf89af1361 0x15442558495092e 0x14cc26a823702de 0x13a423b85030a5a) (w 0x604186835109ca 0x606387871b0dba 0x1c5a4d8c2610ce1 0x4424dfc71f06f2)) (q (w 0x19742f649c1812a 0xdac2f6c2fb0c56 0x1274013824e8c57 0x2716281858e9387) (w 0x12ac4e3c193092d 0x340dc84d49393 0xc341c7835109d2 0x1cc03b89689397))) (q (q (w 0x140c23b838f1396 0x86c4d4870a92d3 0x25a41d1852f04b6 0x1034389855d0e0e) (w 0x1c3c38d86dd07be 0x26a623b818109ae 0x12ac4e6c17f092d 0x14fc109852e939f)) (q (w 0x1c1c4e7816f13a3 0x1c4c186855d09d2 0x1c3c38d86dd0712 0x274e28184770302) (w 0xe7c1d0898d0b0d 0x2636272853b061a 0x12741a180050631 0x14bc0e4824909aa)))) (q (q (q (w 0x25a418383a309f2 0x1144389855d0e0e 0x26344e9850308ee 0x1b7438d870f0302) (w 0xf1c4d8870692d3 0x26a438b49b18aba 0x1c544c6872512d2 0x1c6c36e89c513a6)) (q (w 0x10024b4c1810e1e 0xd5427484d50516 0x11dc1c4830d06a2 0x17c417d428b8a06) (w 0x17cc1b982fa8be3 0x8bc29c864f0c8a 0x21e41f1464f8ae6 0x125c014831890f3))) (q (q (w 0xc5c24e498d892a 0x1254412849c9353 0x154411f828e904b 0x139403b80790a5e) (w 0x1b74186838f1396 0x140c1ef81810e1e 0x250c4b4871b08ee 0x250e4d687170302)) (q (w 0x11444c6819b0965 0x140c4b4870f1286 0x26b438b871b08ee 0x5c25987229287) (w 0x10042a8803d02ca 0x13941aa852f09aa 0x113c186828b06a2 0x250c38a8389071a)))))) (q (q (q (q (q (w 0x25a441289ad0e2e 0x604387871b0dba 0x15ba145c50308ee 0xe8c41e89438946) (w 0xa2c270830d073e 0x6060c0870f0e36 0xfea145c53b0b05 0x452214c3350852)) (q (w 0xf9a2dac5eb0b6a 0x17d417d45eb8196 0x14cc11b85508beb 0x13ec2c749698a5a) (w 0x2f43318708935b 0x181c17d46638196 0x185631386148c0f 0xd0a4dac9b508c1))) (q (q (w 0x272e26784cd0082 0x274e14381c50371 0x11aa4eac44f08d5 0x15a44c649d788a2) (w 0x20f24ecc58912d2 0x276e23b852d0a7a 0x14b24eec5d90aed 0x14cc02089d313b2)) (q (w 0xccc1a786dd1182 0x1c6c38789db061a 0x140c0c08477099a 0x274e25185148dbb) (w 0x184433285af0225 0x239603588e48c23 0x62a113c157044d 0xbcc1c7418b82a6)))) (q (q (q (w 0x1536244854c871f 0xc6223cc15908f1 0x55c112431985de 0x6e60aa81b8844b) (w 0x6ea0dec1550379 0xbc41a141bb82aa 0xe4617983908687 0x152a114c1570451)) (q (w 0x55c111454b8912 0x8860ab82208447 0x1542425c4891095 0xbc41a345518912) (w 0x13d624384f4868f 0x12ca1a2c2f10689 0x121c27c44b3890a 0x13ce24384f289f3))) (q (q (w 0x251a427c157109d 0x12c49d494788b2 0x24a624489288097 0xda248ac1551229) (w 0xba4197436988b2 0xcb6174832c865f 0x14e2250c47d0941 0x53c10745398902)) (q (w 0x83e23f84dc829f 0xe1a26dc47f09b5 0x5340bb438785d6 0x5460a88474829b) (w 0x80a0bbc45511a9 0x11444db42038092 0x137622a882088eb 0x17f2410c45108dd))))) (q (q (q (q (w 0xba44c245fd85d2 0xe0e175838291ab 0xa459c15f1165 0x165c00145958b2a) (w 0x165e2db815a8007 0x56a2dbc5b902b5 0x17bc17d415b8b76 0xbee2f982fa8b73)) (q (w 0x16a22afc6570abd 0x196c2d245a98cca 0x16ae31385aa8b4b 0x16e22ddc65d0b7d) (w 0x19542f845b98cbe 0x17be322862c8b7f 0x16da2f8c6450c81 0x191417d45b78c8a))) (q (q (w 0x165630d859485f7 0x173a2f9c61b0be9 0x177400145cf8bba 0x54e0a980168007) (w 0x5a0b0c161002d 0x55400b415982b2 0x55e0ab801682ab 0x5a0afc15f002d)) (q (w 0x1adc00b45dd8dce 0x186e37f80168beb 0x5a313c6fd002d 0x240b740178e06) (w 0x3e007816e8013 0x5ba009c01302dd 0xbb40a8416f8dd2 0x1e1c078415188f6)))) (q (q (q (w 0x11e6241847881e3 0x17720acc2f502b1 0x1e1c0b7447b85ca 0x80e283820282df) (w 0x17d223ac4ff08e9 0x1e4430d45dd8d86 0x186e3c786268beb 0xb6200bc795002d)) (q (w 0x62411046278bd2 0x190603c838e8c5b 0x8f42c481c50025 0x12740ca85691096) (w 0x1c03c83190a5e 0xd0c183834f071e 0x2714228844f131a 0x230428184cd0082))) (q (q (w 0x1c3c0c086dd08ee 0x21f414046458e36 0x195e06189b88cab 0x144232dc24b109d) (w 0x240ab465d91de 0x32c4bc465f801e 0x1ade203846c8ccb 0x6ea373c29b05ad)) (q (w 0x7140dd46e9807a 0x1dc37ec293051e 0x23408a46ff801a 0x195632a85ae8e07) (w 0x14ca3c3c3a112d9 0x44a49dc52f0746 0x163a4b6c35b119a 0x122e41e856f0916)))))))) (q (q (q (q (q (q (q (w 0xd1a4c2c1130d71 0xd1e1b3835f0076 0x1e1a1afc5090b1d 0x122e1d383ab0916) (w 0x11ac4dcc3d71079 0xc34245871b0e1e 0x240a245c70f0e36 0x240e28a851b039e)) (q (w 0x27662c381d309e9 0xa3a47fc8ff0c1d 0x24400149db81a2 0x16624efc1150126) (w 0x24c1c142a98552 0x1666187835a8707 0x30c2bc888107cd 0x250a4f0c2a5082e))) (q (q (w 0x2740ac49e38a7a 0x278c41e49e5813e 0x122c228896a93cf 0x27a620b890a8917) (w 0x1c6c18689e70915 0x1c6c38789b90e1e 0x142427e896a8917 0x189c30b496b8b1e)) (q (w 0x279e22889bc9373 0x674383821b1375 0x1c2425e855d0af2 0x21dc4f0892d0cc2) (w 0xc9c20b890b0c26 0x27ae4f3896a9377 0x13dc4f6c4a31079 0x14524f7c58d0e36)))) (q (q (q (w 0x1c4c4dd84d713da 0x14540e788fa9377 0x4fc41e84a31326 0x27bc23889bb0d2a) (w 0x1c4435c89eb0e3e 0x25ac2c6845108a6 0x23ee2b886450e3a 0x1c7c2c785091379)) (q (w 0x6ea4ddc71f13ce 0x1ff408949bd8072 0xb5c4f5c5df13cf 0x18ee31d83e893db) (w 0x163a4f7c5df1091 0x2447149f189fa 0x14c24f9c00f0026 0x16d431f49f586f6))) (q (q (w 0x135c239808d0972 0xf6428a898d0ce2 0x1c4c387883d0946 0x23ec2288711064e) (w 0x13f44b584530d72 0x16d6322871d1376 0x25e2079c00701e5 0x13ac4dd4645817a)) (q (w 0x122c21e883d0516 0x13da245c5b50e4a 0x135c43845b58946 0x25aa438c4a30a2a) (w 0x25447048fb889e 0x122c47d871492d7 0x23ee27e85148917 0x168a1c2c38511a9))))) (q (q (q (q (w 0x1c4a2d1c4d9064e 0xf9246ac7210ab2 0x72427c49bb92fa 0x54a4fcc4d513ef) (w 0x17cc32149fb8042 0x26dc47144db89b6 0x44a1fcc3f91052 0xabc17149fd8176)) (q (w 0x114419c49ff83f6 0x139c11c89f28673 0x151c4b885830b0e 0x27642c14a018e36) (w 0x105c1f249d98a8e 0x7041074a03817a 0x1c6c4f94a058972 0x181e303838693e7))) (q (q (w 0x281e22184450619 0xdec266832307c5 0x282636e84770a06 0x282e31e862508c1) (w 0xf92506c4d90ae5 0xb6c3854a0f86f6 0x205628188149423 0x1c22509c47712d1)) (q (w 0x11dc266482f905e 0x54250bc503142b 0xcd426645ed8bda 0x13ec42c4a1989c2) (w 0x286e2be857690b3 0x13e250ec189049d 0x13540c081c90602 0x287e2818477142a)))) (q (q (q (w 0x238c0c483150939 0x140c23b821d1443 0x127418e84969447 0x289e1598290944b) (w 0xa3a514c81b08c1 0x21ba515c5310afe 0x10842304a2d8536 0x28541a789ca945f)) (q (w 0x36414849cb88ee 0xe3a519c1b71463 0x1bfa51ac343001a 0x6b427c46ff80f2) (w 0xa4251bc4d5099a 0x12944814a39835a 0x216251dc30109fa 0x26ec0884a3d894a))) (q (q (w 0x10d4218830c9377 0x13541aa89f68863 0x137c4e94435899a 0xa40c549f78a06) (w 0x89a51fc497092a 0x16d2520c24f0462 0x138426645b589fa 0x2916256830c9487)) (q (w 0x2632523c4a90929 0xc32524c4950636 0x153a1e9c3db07a6 0xf6e25189430756) (w 0x153e18184ad0a9d 0xffa525c4e10a29 0xaec2c44a4d81ae 0xadc2c34a4f89ce)))))) (q (q (q (q (q (w 0x1d41124a518a92 0x218a112c28d0522 0x65c28d4a53852a 0x145427189f314ab) (w 0xad4108828e94af 0x296e165858894b3 0x65c28b4a5d89ce 0x297e26f84fb095e)) (q (w 0x146a530c40708d5 0xb2c4f94a6389fa 0xdfc1c24a658592 0xe16439857686ff) (w 0x299e10d81ad0519 0xe1414a829d0e12 0x96c12f870b13e6 0x29ae4e48a3e94d3))) (q (q (w 0x14fc53484770a06 0x14ca534c56f0a6a 0xc7c40a4a6d871a 0xa744384a6f8636) (w 0x161c532869494e3 0x18a2532c407081e 0x86c1474a73901e 0x14fc10a853094eb)) (q (w 0x295e27d8a5694ef 0x161253cc56f0a7e 0x19042974a7b89da 0x295c51d46418a5a) (w 0x1c7c256856f0a7e 0x235424583d506e2 0x15ba52bc83d1342 0x29fe29d8a7d8952)))) (q (q (q (w 0x268424583d514ae 0xcaa245c83d11aa 0x12c4c2402f805e 0xcae0e481b88097) (w 0x28424c2c3a11401 0x139c2c249a184da 0x27664ec830c9403 0x277e08980b913bd)) (q (w 0x141419f880309a9 0x14141998a429007 0x100403b83f89423 0xfe619d850509ba) (w 0x14ca0c0c1811411 0xf8c1bd86dd1446 0xc8c19d833f0e2a 0x15743838477143e))) (q (q (w 0x28261c5830c89bb 0xc5c18888e30dba 0x14e2511c71b0e1e 0x15e2521c5f30ca2) (w 0x137438e84d90c9e 0x122c388870d0e32 0x21dc392871f0a3e 0x137630f88a30c3a)) (q (w 0x238c2ae81890e0d 0x12a436e830d0716 0xcfc5118815093a 0x1c3c23b8a1f0666) (w 0x290a327c5090e36 0x14b2117c22f0732 0x8bc2b947198a7a 0xd4428a422f8af2))))) (q (q (q (q (w 0x122c4a88710943f 0x288e438870a92a3 0x240a4a8c951137d 0x26fe27f830d095a) (w 0x27ca52bc9731075 0x95453489bf11d6 0x1c1c25189e304be 0x13fc38d870f0aba)) (q (w 0x287c48144ff8e4a 0x26fe09882e291d7 0x17f24f1c21f0525 0x24c04880c90692) (w 0x21dc08a811307c6 0x193c38840918ffa 0x12ea2fec7130916 0x11cc05a80cb105e))) (q (q (w 0xe4c1cb86411336 0x15cc14a853509ba 0x187c33488a30af2 0x1c5438984610c3a) (w 0x26c4392871f09b2 0x1c4c2b085fd0e3a 0x1c4422a84590d72 0x6021c9c83d0916)) (q (w 0x122c38884ff14de 0x606230861d10ee 0xdec04885df1341 0x19c453c84ad0dba) (w 0x12d40c083bf078e 0x12fa048c48b0db6 0x25ec1498473033a 0x1c2405a83e10436)))) (q (q (q (w 0xdec1dc880b0222 0x187433486291056 0x288a0c0c55d0e0e 0x86c14782950562) (w 0x2d406586950e12 0x1c1c0c0899b1406 0x118430e88770aba 0xe4c048871d0e4a)) (q (w 0x1ae422a871511aa 0x122c388871308b2 0x24638b89510b1a 0x1c4c04883bf09fd) (w 0x23541c9848b0e22 0x24641e871712a2 0x14b4320839f1309 0x235441e853b08ee))) (q (q (w 0x244245871108aa 0x29d438442b192a2 0x1c1c05a86630196 0x11840c0855d1336) (w 0x6044d888f08303 0x1ae438982b10e3a 0x1c4422a871508b2 0x254404888d50916)) (q (w 0x101c1fc40918e2e 0x122c38884550122 0x244392840d0e2a 0x288418641818e2e) (w 0x25bc19e8331071a 0x1c6c387840107fe 0x26a2158c50908aa 0x35c47183938312))))))) (q (q (q (q (q (q (w 0xac628482b101b6 0xc4c1f0c1890935 0xe3418688e30952 0xffc19e83310712) (w 0x115438d870f0802 0x12c1b343138a12 0x122c388863f1056 0x183c19189b68097)) (q (w 0x35c47183170096 0x11cc18980b501b6 0x157438385090562 0x108434a8407107a) (w 0x1c94206871508aa 0x122c38887170122 0x1c7438f871311aa 0xe34526404b8302))) (q (q (w 0x62418b849a8303 0xc4c06d88e30563 0x157402584a30e0e 0x11540c08713107a) (w 0x103438a84210d2a 0x24420387170e4a 0x235424587110a12 0xc4e25483208097)) (q (w 0xc862848311148d 0x62a1b3c45506bd 0x11542c743f98322 0x1c1c12f8a6489bb) (w 0x1c4c41e855d0a76 0x1c5c048804b11aa 0xc1c27a404b8e2a 0x142426e804a8123)))) (q (q (q (w 0x49a025c48b0e22 0x21ec14144ff813a 0x122c46287108bfb 0x122c38885090096) (w 0x122e2a185868097 0x13ac2c185670a29 0x198e0e785848c9f 0xf92338c60306b5)) (q (w 0x149c26946958186 0x1b7623b88248db7 0x28b2383c36f0e5d 0x6c41484709881e) (w 0x1c461b8873c8e1f 0x1cba38ac19d03bd 0x10844da471786e2 0x1c7e1b6873c8e37))) (q (q (w 0x15e2392c47709a9 0x6dc149482f854a 0x20f61e6886e836f 0xa402c80503bd) (w 0x212243dc0c5018e 0xc3246ac29d10a6 0x11ac21dc43f0876 0x83e1a6820e91c7)) (q (w 0xa4a478c29705ad 0x241a4a8c2910466 0x3c370496f8536 0xfe2370c7390026) (w 0x266a0f3c02103ce 0x2437043f9881e 0xea41cf852c8dc3 0x26160d982908753))))) (q (q (q (q (w 0x7aa4d0c4770751 0xe7c1c749a983e6 0x26d611985869363 0x287e0f6891503dd) (w 0x125a510ca4b07ad 0xd441a14a2382f6 0x1b82516c4d5099e 0x87c14746e18e72)) (q (w 0x4140348108948f 0x72c0e7858880d3 0x285423b89f89497 0x85429f852e93f3) (w 0x29960bd81e8949b 0x29a614880750519 0x44a53cc0c311ed 0x4342eb4a81817a))) (q (q (w 0x1b4c1bc86ca821b 0x23dc2ec89409507 0x20a41fe45d9854a 0x20a60f9851887fb) (w 0xb3a429c85305b1 0x882542c1cb0466 0x2a1e299852d046e 0x2a260f7803d143d)) (q (w 0x2a2e0aa815303dd 0xda617782f106d1 0x125424e81950315 0x23d628488f48317) (w 0x1332546c1d5008d 0x12f2195c4d50656 0xc7c24d4a8f8c72 0x175c2d580fa9523)))) (q (q (q (w 0x8c24e4a938502 0x201416d4a958042 0x2a5e2518496900b 0x11ba54cc17103b9) (w 0x14447a4a9b87b2 0x2a7e2788588953b 0x4a2550c311110d 0x14ec4ce40cf819e)) (q (w 0x2a9625685149547 0x16141f7828709a5 0x160449544d38b06 0x13542c684008b03) (w 0x13041fa858e9257 0x161c144892a8983 0xfac2c342898b02 0xa2426182870b1e))) (q (q (w 0x190442784d30982 0x14ec297852d00f2 0xaec2c242878752 0x8c4242865f09ce) (w 0xa1c4b8856f109e 0x14bc29682f300f2 0xd4426a42878a76 0xdc43a54289899e)) (q (w 0x1e9c1b787d48987 0x160615586a689a7 0x1cd2495c36d0f61 0x2a9e397873d06da) (w 0x1a8232ec65d0c45 0x2aa63a586c50176 0x1d5c36980bb0d5d 0x2ab62ae87b09557)))))) (q (q (q (q (q (w 0x1eb4350865d145d 0x1574467465d86da 0x127c556865d155f 0x8cc11a8107154e) (w 0xd5c27484ab0cbe 0x27e4524848709ae 0xfac2278455142e 0x140c32083f507ee)) (q (w 0x1e41798287138a 0xea41df852f0a5a 0xc340cb88ec846b 0x29340d684870cbe) (w 0xfd442784cd09aa 0x26b427d86411432 0x1e417983a9046a 0x133a11ac52f0a5a))) (q (q (w 0x1eba32ec4fb09c6 0x1cd2476c7330aba 0x2a9e1bc8a19955a 0xce45538aaf0e79) (w 0x1354148803f0686 0xe2432e84cf03a6 0x197c0d68289061a 0x1e442789710462)) (q (w 0x15bc24282f30a5e 0x1902553c52d046a 0x1da2260c52d0982 0xc0c2604aaf86f2) (w 0x6b426a84cf154e 0x25c4118865f109e 0x1e411a856f090a 0x8d6297852d05e6)))) (q (q (q (w 0x1306369836d0d89 0x2a9e3dc836d0f35 0x1afc558c90f0d21 0x2ad628182349567) (w 0x100427c83070c81 0x10401e8435099a 0x3c00485f4886b 0x7c40044ab78fc2)) (q (w 0x7c432f4ab983ea 0x243714abb83ea 0xa4a371c753001e 0x142c0f54abd81ca) (w 0x5540a981e8957f 0x2b060b7800f0012 0x27ea561c36d0fbd 0x27ee0f581e9006e))) (q (q (w 0x1b8a562c71f0e5d 0x29a44fd46e38026 0x2b060098ac093f7 0x6944fdc9fb0521) (w 0x1b0c3678ac1158f 0x2b2e1b886c49593 0x1b3c004800f0bb9 0x1b4a566c6cf0026)) (q (w 0x4c3724acf9596 0x6940d8800915a3 0xdc43b14ad38ed6 0x240078ad095ab) (w 0x26c1274ad18ed6 0x14044144ad78306 0x14bc49d884a95b3 0x2b7628081e895b7))))) (q (q (q (q (w 0x146256fc36f0ed1 0x13c0aa4ae18392 0x2b7428081ed034e 0xdbc3b14add83e6) (w 0xa3a572c76915c7 0xc62573c293038a 0x11dc24e4ae9944a 0x2bb611c828c95d7)) (q (w 0x892577c19714c9 0xe841c74af18576 0x245e48b854c95e7 0x2bd60f781a9143d) (w 0x1eb257bc3790fbd 0xdbc3d44af986de 0x2bf62768ad895f7 0x6a457fc4e7099d))) (q (q (w 0x11643834b018a0e 0x2c161ab80469607 0x152a576c23115d9 0xdbc493454b922e) (w 0x249e1bc86ae922f 0x2c1e206840f0d69 0x1d4407180df0ded 0x114c09b812a9613)) (q (w 0x1e741b687c89617 0x2c3e26f8516961b 0x2c4620289770689 0x248a589caf90fb5) (w 0x28b2219c433122e 0x15a428e49238a0e 0x2c561b6867c8a3b 0xdbc3d54b17879a)))) (q (q (q (w 0x1f3a58bcb171633 0x2c5c4044b1b8842 0x2c1c58d86a4962f 0x2c6e1bc87f0960f) (w 0x1a0a58ec53b0b09 0xd5427a4b1f86f2 0x2c8e1b7867c9643 0x6cc4914b258d06)) (q (w 0x2c9e22c89169247 0x1352416c5071059 0x14d44fa4b298366 0x2cae1b887e893eb) (w 0x23ca596c36f0f35 0x11cc25d48f3960e 0x291c03b8530960f 0x2cbe26c86d0948f))) (q (q (w 0x2c862c28b210b0d 0xe3a598c3f115e5 0x940f64b33889e 0x7245664b35803e) (w 0x58c0b48ac8966f 0x2b260e981cf0a0e 0x7a259cc1a90cb9 0x2cee2c681c9039e)) (q (w 0x22bc2ae82610d75 0xe40de4b3d8d8e 0x58c59fcaef03da 0x145a5a0c1970326) (w 0x14625a1c4a309fa 0xadc2c24b4589fa 0x65c5314b478a92 0xdbc3624b49895e))))))))) (q (q (q (q (q (q (q (q (w 0x2d362ac86c69697 0x16a407d4b4f8daa 0x157435d4b518bc2 0x2d5619386c896a7) (w 0x161a5abc32707cd 0xc7c2594b598592 0x244218fc56d0336 0x68425d456d8342)) (q (w 0x884006832a96b7 0x26bc566817f02f6 0x1b0c29685330a7e 0x10d25aec4770a06) (w 0x14a44d885dd08aa 0x5fc5a9443580f2 0x10d4297853f159a 0x11dc281828916ba))) (q (q (w 0x285c27284e90d8e 0x1b3c4d0830d0666 0x10d42974b5f8d86 0x2d7c24b44358a5a) (w 0x285c27284350ace 0x26841868a110666 0x11dc28186cf0d86 0x2b3221ac311062e)) (q (w 0x140c29f8a119392 0x11544014b5f88ee 0x200e23b83070c82 0xa1c10989cf1599) (w 0x177419f880313f2 0x2d7c297894300f2 0xc5c23b8503086a 0x17741998a08886b)))) (q (q (q (w 0x10d40e481af142a 0xc5c28186cf0d86 0xe2c2ee44358622 0x1354144833f061a) (w 0x140c36786c3086a 0x10d6188831708ee 0x2b34401c4ab092d 0xccc50b84e916ba)) (q (w 0x14f429f830d0512 0x1b3c36184350a5a 0xc4418b84770a06 0x74c0838690886b) (w 0x135c27c89e103aa 0x10d445744e98db2 0xc64003838e886b 0x285618683351413))) (q (q (w 0x28d41c683410bb9 0xd0c0028318946b 0x2d7e1b886d296bb 0x284249fc371127d) (w 0x28d450b84d50392 0x11dc2818301062a 0x22bc29f853d086a 0x285c2558b369423)) (q (w 0xc3450a898d0512 0x140c36786c31422 0x14fc29e843508ee 0x26bc0dc4a11915e) (w 0x12ac24b802902f6 0x11dc28186c3159a 0x8742ee4b37915e 0x15a424b8a3f0052))))) (q (q (q (q (w 0xa2459b81630352 0x140c36786c3061a 0x14cc457853f0a7a 0x8745a94b3788ee) (w 0x2cdc18a86c70bba 0x284623b8a110a66 0x14bc28182130469 0xd0a5b0c477166f)) (q (w 0xcac50a83f5060e 0x14b42818af5138a 0x86c55a43f588ee 0x12ac5b08acd07ea) (w 0xc5454a8029131a 0x14b429780790bba 0x140c36786c31422 0xc56457843508ee))) (q (q (w 0x2b3427388511181 0xa1c2978213139e 0xfd623b85030a76 0x26c42b784a90631) (w 0xd0400680050a5a 0xc540d7850309aa 0x284621a8477115e 0xc3450ac2491449)) (q (w 0x6bc1448a110a7a 0x1b0c10989cf159a 0x140c45783150d9e 0x2b245664a1188ee) (w 0xc3425489c914d6 0x8844d784cf0512 0x1b3c361853d0a7e 0x3400284770a06)))) (q (q (q (w 0x8d450888af062a 0x22bc23b85031422 0x2b340c8893e935f 0x28d249fc6c50392) (w 0x10d428184d50512 0x24ec2998315000a 0x24fa508c477135e 0x125c0208a17086a)) (q (w 0x28440d78acd0956 0x26bc297853f062a 0xc562818477115e 0x10d627084a50619) (w 0x10d4259830113f1 0x14bc49d853f0a86 0x285c0c58acd0426 0x1402081b5035e))) (q (q (w 0x12740ca86cf0d86 0xc5440a84770a06 0x17740c381b8894b 0x14b42978079042a) (w 0x11dc24e8169047a 0x138628184a5062a 0x13841d185690aa1 0x17721d1c315102a)) (q (w 0x24fe03c862d8c5a 0x129449f83a30a5d 0x13845668571035a 0x11dc281849d032a) (w 0x62a1d1c315102a 0x12743168007043a 0x1b6429d88ae8c5b 0x18b4299852f0746)))))) (q (q (q (q (q (w 0x2b340d684a50352 0x140c24e819509c2 0xe8e18a881508ee 0x14bc252c2131161) (w 0xfd42738acd0a86 0xc5440a849d032a 0x140c23b83a3099e 0x614564822087eb)) (q (w 0x127c41844e182d2 0xc5424e8171102a 0x11dc1d184cf09ae 0x14bc27086b90a06) (w 0x65425983030aa2 0x1b4c18a8815093a 0xfd414484f902d2 0x140c23b83a3099e))) (q (q (w 0xc3429e82348d73 0xa2418a88150952 0x1b3c23b85030746 0xfc27442358d86) (w 0x8d410d86bd0c5a 0x13841c483a50d92 0x14f43c3893b0a5a 0x5a435c84a9061a)) (q (w 0x205436786c309f2 0xa242678315093a 0x140c1d184d50646 0x24ea11ac3f508ee) (w 0x197421a8acd094a 0x1b3c36182350946 0xc5440a849d032a 0x140c23b83a3099e)))) (q (q (q (w 0x2b3410b893a846b 0x1b3c361865d086a 0xc5440a849d032a 0x140c23b83a3099e) (w 0x14f436e43f5846a 0xc32252c5030606 0x139c25289690952 0x1e410b852d159a)) (q (w 0x12740ca86cf0d86 0xa242678315102a 0x8d423b85030746 0x139c2a8423587ea) (w 0x150c27c44a5959a 0xc3425484a502d2 0xfd411a852f1276 0x6541d184cf0512))) (q (q (w 0x11dc18a8815093a 0x8d636786c30a06 0xd8218ac03f01e9 0xb2c2c5436186c6) (w 0xf2433a4363940e 0x114c23743a38eb6 0x12960e9851887eb 0x13861e283c90d05)) (q (w 0x138434683c70fb1 0x1ec41e6867e89d3 0x14a403c82268c5b 0x18b43de4227846e) (w 0xc9c3f644e989d2 0x19f41e3879a8d73 0x20c41b684d29063 0x22c628588d889a7))))) (q (q (q (q (w 0x23663e983c70d0d 0x24fe34583c70fad 0x1b4a4d7c03903d1 0x26bc0f64a1186da) (w 0x16240198b04935f 0x11ba51ac1030212 0x8d436a4ac987a2 0x120c0bd8ac096c3)) (q (w 0x12141ee856e96c7 0x2d9618284890616 0x5325b3c50b0b1d 0x18cc2dd85b90002) (w 0x11f40c784a10c62 0x7f40fd86e08003 0x16ee216885a8b73 0x40c0848033008d))) (q (q (w 0xc0418383dc808f 0x11e617a84788c63 0x2a72319c4fd13a5 0x138431649d388b2) (w 0x18b622b899e89c3 0x299232fc0130cbd 0x13ec587499f8a16 0x153e182854e94cb)) (q (w 0x262a21ac4870869 0x239c4b4498b911e 0x181e175860691cf 0x2882240c4811485) (w 0x5ac1b1496989f6 0x2886280858e86c7 0x17a438c4fd10e1 0xd0a02ec05d000a)))) (q (q (q (w 0x17e26684cf0082 0x197a214c44f0851 0x87c523465f82de 0x27e628189f89487) (w 0x1b724e5c5031395 0x72427a46dd8a06 0x1b8e3a986e2948f 0x2a7649d85510a5d)) (q (w 0x4aa587c2ab0709 0x114c4ae4b69804a 0x11dc391831892bb 0x140794723902a) (w 0x2dae1b786a081e7 0x1045b6c1c90379 0x1544a381eb0992 0x7a44d78b6c96df))) (q (q (w 0x2dc61288ac096db 0x2dce184848700bd 0x9444f94b758906 0x121c28b4b7784ae) (w 0x2db428c4b79890a 0x2df6280851896f7 0x93a066c0cd09fd 0x12ea27fc09d043a)) (q (w 0x28942594b7f89b2 0x114c49c44b3892e 0x2e0622b858e9273 0x6e25c1c7870c81) (w 0x2e1626784cd0082 0x285c02081c30371 0xeb40404b879182 0x133c14484f88103))))))) (q (q (q (q (q (q (w 0x3c0098a8a875b 0x7c40fa816f1572 0x3c00980169573 0x127200bc7e50012) (w 0x15643d84ae995d2 0x2e2e19383e89713 0x14625c6c327097d 0x113c5b34b8f89da)) (q (w 0x2e4e03780ec9723 0x2e5650188810aed 0x5125cbc44f0801 0x1bc1474b9981fa) (w 0x1ba6374828e9737 0x2b6a5cec4fb0a31 0x13b42c44b9f8436 0x12c6258851a9743))) (q (q (w 0x2e8e276854b14f5 0x1ea25d2c1c90519 0x5625d3c7ef06e2 0x120c004800f0026) (w 0x2eae0ce828c9753 0x54a5d6c2110cbd 0x5bc0078baf8026 0xa4401f80ec9763)) (q (w 0x1434462403f94d2 0xbc417e8a369767 0x2dc00142fd85ea 0x22400140b78172) (w 0x28de22883648173 0xa4c14882b91759 0x2ede28184d0976b 0x1b2a5dcc21b0519)))) (q (q (q (w 0x152c2c24bbb86de 0x2efe14a828c977b 0x2f0611c82bb1599 0x15325e1c44101d9) (w 0x2465908bbd0122 0x26ba1f9c3f3007d 0x141c26a4bc58396 0x20b42838924978f)) (q (w 0x2440e78bbc9793 0xeb40e784ce9797 0xf944fa8576979b 0x2f3e30a866113eb) (w 0x1b545e8c2350da1 0x2f5628488c497a7 0x2f5e5768aef1751 0x2f6613582651751))) (q (q (w 0x2f6e12a825f1751 0xc625eec2b7051d 0x4c3374bdf97aa 0x1a140048685001e) (w 0x1a1637f85308cdf 0x29a24c4c9890b0d 0x240aa4be1834a 0x2ea454e4be38026)) (q (w 0x2f9e12d825717cb 0x4c00780090dd9 0x172c42146ed8f46 0x2fae05d86a497d3) (w 0x2d6a5f6c1131076 0x210a31cc1dd0c72 0x28fa547c1a1151e 0x121c28a4bef8946))))) (q (q (q (q (w 0xc9c3e04bf1890a 0x32c5f54bf38f3e 0x96c2ad86e097d7 0x3c00980090bea) (w 0x2ea4243865f117e 0x17d6135826509da 0x28fa4cbc327132d 0xacc1464bf589fa)) (q (w 0x7642518bf497ef 0x9941358ba904b6 0x14045bc8ac097f3 0x9945fc89f303f2) (w 0x19fa5fcc26b13e7 0x16125fdc0950116 0x2fe416281fb0a3a 0x68439d451d8bea))) (q (q (w 0x2437b45f58e4e 0x1a4237bc00f0026 0x1a625fcc0c30196 0x2343a64bfd817a) (w 0x1cc25ffc6750d7a 0x2fee5fd8673011a 0x20de0ef88371075 0x1f5a37bc7d10ded)) (q (w 0x2ada600c7d90aa6 0x68441b4ab78026 0x4400a80f4906f 0x2bfe0d68afe9807) (w 0x1282602c01f024d 0x255c2d844a1831e 0x14e42e7865292af 0x161a2e7c22d029e)))) (q (q (q (w 0x1efc3d786a3086e 0x156c2ae87ba8ca7 0x4dc1ec83f4980f 0x1224242856e826f) (w 0x15162a2884887eb 0x882604c4d916b5 0x9240f44c0b801a 0xbfc4734c0d851a)) (q (w 0x2e52473c2f505e6 0x14c25cac2ab082e 0x132c0dd4c0f8436 0x5a42e944cb8a16) (w 0x17f62fe83e68ba7 0x1eba608c29d10c5 0x30560658c138aaa 0x4440428891049d))) (q (q (w 0x177c0c987fd0ba2 0x8ac14b88f104f6 0x8ae16880a704ea 0x8f413d818d1109) (w 0x101c20584090b0e 0x15842f3862508c2 0xa643df82db05a2 0x1dec0538295053a)) (q (w 0x1ebc4f686ef0f66 0x8ac05384e10f62 0x25e2053c561182a 0x3054053822b9022) (w 0x9d60c28b3a814f 0xa5e22981390251 0x1e6a14cc3790f61 0xa9c154433b8676)))))) (q (q (q (q (q (w 0x107420c85f6854f 0x106429085ec8553 0x228c4a08575083a 0x102626c82d90bc2) (w 0x1ee219dc36d0675 0x354436440b8532 0x17b6512830c8a43 0x2442442c477180d)) (q (w 0x21cc2ba4891833a 0x305608986c691e3 0x10843d781810d45 0x2ba260bc407081a) (w 0x26dc4364c19952a 0x307621086a29837 0x307e3d780cb0d8d 0x36e20080db1835))) (q (q (w 0xe161c2856310dd 0x1edc39888850a5d 0x164606385908ac7 0x1eec10688550ec9) (w 0x5ec4014c1b8e62 0x1bc4401c50708ee 0x10d428c4c218a7e 0x158c6108840886b)) (q (w 0x67460d87b70352 0x306e05d86a28ac7 0x30863dc88cf0a35 0xe7c1ee82670de1) (w 0x250c0fb81f31476 0x18fa611c7b91842 0x136425d8c258c4e 0x15c422e8c23184f)))) (q (q (q (w 0x126a611c4b5033a 0x24540f2800517be 0x1ee44678c211476 0x210461187b1184e) (w 0x14bc298850b08e6 0x6743b2829d0ae2 0x24563a68563096a 0x2f7e0fb81f30de1)) (q (w 0x308628587b91842 0x15d433385e91091 0x210429f8c2109b2 0x1d9414e89150a6a) (w 0x1cc4603874d0ac6 0x101c60b80da8ac7 0x151206dc40d0f5e 0x1516268840709ae))) (q (q (w 0x133c29a84d711e1 0x1cc44208885156a 0x1edc2838765053a 0x305e6038730922b) (w 0x135c3194915922a 0x18cc1a889029843 0x1a8c251857101b6 0x10343d784550842)) (q (w 0x103401740db90e2 0x183c613841d0832 0xd6406d87b91282 0xbe25a87b30ef6) (w 0x14ba1a8c36d0f71 0x1ee423984d91226 0xdbc3cd80db005e 0x177c2f086691146))))) (q (q (q (q (w 0x12d43d882d71082 0x14d4478402f8a16 0xa04122880a81b7 0x241c06587fd0ba2) (w 0xf645fd48f1853a 0x14fc3fe8943022a 0x7cc42486f10bbe 0x142c251851b03ee)) (q (w 0xf645fd81109207 0x101c5cb846b016a 0x228c30789410646 0x177c2f087fd0cd2) (w 0x1cc447887af05ae 0x12e2478c841053a 0x1ebc06583270c76 0x11cc1bd88f1089e))) (q (q (w 0x36c26c852f0a62 0x1e6c48187b909b2 0xa74017884117aa 0x301c48a87650d8e) (w 0xbe3a687310ac6 0x36e48387fd1075 0x167c41d4563853a 0x18ee06582810bae)) (q (w 0x21041b688710f71 0x14cc49d838e91e3 0x1e6c14e88f09207 0x114c3d8840d08b2) (w 0x142c5c087af16ce 0x1d3401788f18eca 0x1e6c1b787b0805f 0x2fec1368ada922b)))) (q (q (q (w 0xf9430b882b1016 0x32c2b8853306f6 0x309e246851a9847 0x8241a483950901) (w 0x26641f2857708c2 0x231c451861d0502 0x10342d787fd10fa 0x175c2e88bce8413)) (q (w 0x82440582450502 0x32c28f840d0aae 0x2f3e0fc89648413 0x27d645188c713e9) (w 0x19ec614c2c30de1 0x105c351813f05c6 0x6745e7899f13ea 0x1e6c2d7887d0506))) (q (q (w 0x1ec441d80cb1766 0x8263bd87310412 0x181c25b820b0509 0x22141ca822f0f6e) (w 0x308c1f284610692 0x1ecc3bd840d1332 0x1cc42ab80cb0a3e 0x1e6c5e782e28693)) (q (w 0xd243d88bb3027e 0x16bc45188c710fa 0x1a8c41d87fd0c3a 0x1ebc1048295054a) (w 0x9a437842098d8e 0x4ec13182e30586 0x12de426867e8693 0x1a8c216813f10b5)))))))) (q (q (q (q (q (q (q (w 0xe74240485b8176 0x15e407c8577069a 0x115448a434d8842 0xbc1048b67089e) (w 0x20ac089402f8e9a 0x19ec1358c288413 0x994420439d85c6 0x164e2c987b08cf7)) (q (w 0x98c0fa81f10de1 0xafc61443498692 0x1cc40178c06857f 0x2f3e0868282805f) (w 0x216e065885b0f5d 0x2cb2611c3710f35 0x30ae2c78c2988b2 0xbc2c784530f62))) (q (q (w 0x2dbc28c402f8a16 0xdbc3dc879b0a02 0x2dbe09c87b10532 0x2422616c4551659) (w 0x163a484c6a30176 0x32c3d787b1185a 0x245a617c2071306 0x1ec461785010a1a)) (q (w 0x30be3a6802f027a 0xa74618cbfb10c5 0x30cc61789089867 0x1d9414e802f040e) (w 0x1372484c74d0d8e 0x1ebc1b7879b0a16 0x177c2e882810196 0xbc103829d05b2)))) (q (q (q (w 0x16ec3d844dd8e9a 0x2ec3d786a309ba 0x177c2e882810196 0xa74017820705b2) (w 0x1d9436389090e9a 0x1374478874c89bb 0x2ec2108a9289bb 0x7e44c948f1854a)) (q (w 0x21045b383790f72 0x1954088490989ba 0x8c4378465590b6 0x216e17181f503e2) (w 0x2fec42d82950ca9 0x81c3a68349027e 0x1ec436384dd005e 0x2ec4c043499212))) (q (q (w 0xd2435182a50d8e 0xd2601782070e9a 0x1d449c88bb1229 0xd3232ac22100e2) (w 0x16ac33080f900f6 0x2dba1a6c5d70ba2 0xd2426e81390b26 0x216c11986548b27)) (q (w 0xd2426e802f0b26 0xb2416586f0805f 0x137616c87648693 0x1efc1a481f71201) (w 0x16ae2ab87bc8b27 0x161c32ac53b1081 0x22ee507853090b7 0x1efc1a4826f1081))))) (q (q (q (q (w 0xf442384909805e 0xbc42d87be9273 0x1cc458e85aa9303 0x16bc46388ba941f) (w 0x15ec065883b1177 0x101c21b87af141e 0x1efc3a689091302 0x3ea484c6c7005e)) (q (w 0x283e2f085a90176 0xb642ef87fd1829 0x1a8c05d87650536 0x24263a686c71212) (w 0x2a4e05d829b13d9 0x14c25b7c97d1215 0x164c3d84c2f87d6 0x161c29d85aa8b27))) (q (q (w 0x200416945938b26 0x16ae529876485a7 0x1ebc06588bb1015 0x19542c38407086e) (w 0xbc3df874d0b56 0x2d8c5b645ab97f6 0x24242d586c69177 0xa6c05d82d28b57)) (q (w 0x24245fd85ab0d46 0x16ae36387650e9a 0x1eda258c4b10619 0x11cc19184c50972) (w 0x10043d744c589ae 0x160a484c0b50196 0x1a52262c52f098a 0xf642384583881e)))) (q (q (q (w 0x30ce2d58c1694a7 0xa0261ac4ed0de1 0x9bc1a44c378176 0x305c420853b0b0e) (w 0x1d9261cc02f0f7e 0x30e435180bb13da 0x162a61cc74d0d8e 0x5a411b8107160a)) (q (w 0x88c006807500d6 0x75458242238452 0x3403a806b020e 0x16242938227150e) (w 0x1a8c111806b8b0e 0x30cc61c82950536 0x1d9401787bf0e9a 0x8342d587ba8447))) (q (q (w 0x89e398874d040e 0x16aa114cc310d8d 0x1a8c14a87bf00d6 0x88c3b282290536) (w 0x1cc4603874d005e 0x10dc31d87ae80d7 0x12b428d42238d8e 0x1a8c50784dc8453)) (q (w 0x88e20386c70446 0x137616d80cb13d5 0xa6c35184370f5e 0x1ac36387650446) (w 0xbc3df874d044e 0x88e01d886c80d7 0x254a113c5930f7d 0x22ea113c22708a6)))))) (q (q (q (q (q (w 0x142c44282c90596 0x14ec45f828b0b0e 0xbc3df87311082 0x81c10687bb044e) (w 0x1ac01787310e9a 0x1ac01782268b27 0x89e3988c070e62 0x6742c3899f0691)) (q (w 0x1d34420827f0a76 0x89c603802f0f7e 0x164c16b85df0ba2 0x301a113c7650e62) (w 0x89c14a87311302 0x82c1928606844f 0x24c414083e7072a 0x1ec420787090b06))) (q (q (w 0x114c3cd87af12ce 0x21dc5b3845908ae 0x1ecc16c85df0ba2 0x1a8c14d806b0e62) (w 0x82e3b2874d044e 0x161a113c1c50599 0x288420543498a76 0xbc3df8441072b)) (q (w 0x2d4437345838416 0x1efc1ca842b12ce 0xa6c1058407005e 0x1d943a685830d46) (w 0x114c61487b08417 0x1ae035820b072b 0x66c2808a651681 0x305a2c1cc350417)))) (q (q (q (w 0x11643cd45938692 0x1ec428e89008b57 0xbc3df806b1082 0x18ee13586f08c0f) (w 0x2104384c2c1058a 0x164c035802f0f7e 0x164e01787bf1082 0x2d9a45dc2c50de1)) (q (w 0x1bc40f882e308ca 0x181c384826b04ca 0x2104035802f0f7e 0x1024604402f8b26) (w 0x90c13f406b853a 0x298a2c9c1dd0813 0x244a303c7b9119e 0x1c264608ab509ae))) (q (q (w 0x6740d087b7110a 0x205c2e888a30b26 0x301c42485df0bc2 0x21043b2829d0e62) (w 0xbc3a687130f7e 0x205c2e885929227 0x1c2623b87088b27 0x167c13f82450229)) (q (w 0x77c2e285c910fa 0x1cc401787130e9a 0x3160628590848b 0x165c062810d0509) (w 0x5d4123824302e6 0x2134136867e821b 0x4340f185c90b3e 0x1c4c37787b30ef6))))) (q (q (q (q (w 0x91415082a30e62 0x244c3a687bf005e 0xc342548a6a821b 0x2ad4281853d0512) (w 0x6740d087b7110a 0x1d343be87b5021a 0x301c01787130e62 0x43636387311082)) (q (w 0x8c09880270249 0x127422c89670632 0x11dc4e28b81144a 0x1bc2122c0b50a06) (w 0xe740fe81fb04ca 0x259c20689410f72 0x142448b42a38f5e 0x259c22b8b8113e2))) (q (q (w 0x79c09245918262 0x259c03981e7873a 0x14cc49d8457071e 0x1cc41228885138a) (w 0x164c330439d816a 0x142455342a38546 0x115c5c089f10b2f 0x1cc42c887b70546)) (q (w 0x259c03881e68547 0x2ad422b82370442 0x91444289c5073a 0x1cc4489810d0e9a) (w 0x7ec48041e7816a 0xb8c132826b0de2 0x6841518245852a 0x1d342c881e70f6e)))) (q (q (q (w 0x244c086802f0e26 0x79e42087bf0f62 0x30aa151c4210699 0xa8c47b87b70a06) (w 0x4d4351867f054a 0xa8e28f877b0262 0x7f40fd8bd917e9 0x135c3dc88cf1686)) (q (w 0x1c4a1a6c5791282 0x21dc4cc439d8b36 0x115c33083230f5e 0x2714281870909aa) (w 0x6740d087b7110a 0x9143988713073a 0x1c4c3a681e70546 0x244c08687bf005e))) (q (q (w 0x301c42085610f62 0xf5c23741e78e62 0x24343db4245887e 0x79c22989c50547) (w 0xbc389874d021a 0xd3635b834c873b 0xd3221fc5d10cc2 0x90c1ce85c51146)) (q (w 0x4e43df843f04fe 0x21044e287b70342 0x79c22989130e62 0xbc389874d021a) (w 0x916122846c869b 0x21041a682a50d46 0x1d343df877d0f6a 0x79c22989130272))))))) (q (q (q (q (q (q (w 0x164c483410d821a 0xa1a0f3c7b70342 0x79c1a6c731110a 0x1c4c398874d03cf) (w 0x1cc4603810d005e 0xa1e23b8286873b 0xe763b2839d1081 0xefc3db8a0b16b5)) (q (w 0x19042b7847308ee 0x110c50384370952 0x2c741a484d7080e 0x1ec43be87b50a76) (w 0x1a8c14a8c07087f 0x1d941ce88410536 0xbc38987310e9a 0xb0445d439d821a))) (q (q (w 0x164e1628bd88b23 0x164c58e84d70c71 0x1edc0d088bf08e6 0x2d6c26b8b1c8b37) (w 0x213a2c9c4730b26 0x24b42c9852d00f2 0x14ec103827f0baa 0x43414387b70342)) (q (w 0x175601787130e9a 0x164c31f85a10811 0x6842ea88bf0b36 0xe7439882870f6e) (w 0x1d340178713021a 0x10263988c071082 0x5a42eac0790441 0x18e627a88bf0a5a)))) (q (q (q (w 0x18e235bc5410b0d 0xd243db83550b26 0x1d34143853b163a 0x102414a802f0e26) (w 0x21041ce810d0a3a 0x81c121859a8b27 0xd34151459b980e 0x301c2c9863f0b96)) (q (w 0x1c4c420810d0e62 0x1652151c74d005e 0x176c15680c1017e 0x1b1a05fc15b0b6e) (w 0x1a8c32980cb137e 0x5d40b980bf053e 0x73c2cd82850546 0x68427a85a1037e))) (q (q (w 0x164c3db83550c7e 0xd3429d8b1d0692 0x1dec420851d180e 0x1cc43a686ef0f66) (w 0x4342b8802f0e26 0x102414a839d05a2 0x30626f8b9c817f 0x140c23b85410bd9)) (q (w 0x5ce5fd86c682b7 0xa6c1a484410d45 0x79c3984175852a 0x2fc086874d02ea) (w 0xbc38987651082 0x29f2017c731180e 0xd24278888707ae 0x9ac2c886f1163a))))) (q (q (q (q (w 0x14ec3be87b504ca 0xbc42080bf021a 0x2352017c731180e 0x6445880c5033a) (w 0x1bbc3bd8ae9152a 0x142c01781850e9a 0x101c1118402817f 0x2d443d88b10032)) (q (w 0x14ac42a8281033a 0x2141278207043a 0xaa445380bf022a 0x10643d78b6708aa) (w 0xe140c2840d083a 0xb5c2ef87fd0ba2 0x1ec437787b30ef6 0xbc3de874d053a))) (q (q (w 0x1ebc20683848033 0x1ec42858b81017f 0x1b1c3de874d053a 0x115c05f40198032) (w 0x1edc03587b8817f 0x1ecc3bd89c513e2 0x15b43db406b8e9a 0x640358712818b)) (q (w 0xa7416b85df0cd2 0x1ae3d8874d0f7e 0x78c1ad81a1065d 0x21ec2fc801b003a) (w 0x45415488a7018e 0x1ebc22a879b0226 0xe14206841d0832 0x1ff440b85ff00d6)))) (q (q (q (w 0x1ecc3bd82d70bbe 0x1d3414e87b10dde 0x1efc00c87130f7a 0xa744e280c4803b) (w 0x2fc00c87130e9a 0xa743d8801d0d8e 0x663de874d0f7e 0x6400ec5530f75)) (q (w 0x11dc57440198f7a 0x1eec2a987bc80d7 0x95412f86f0817f 0x31e14e856c818b) (w 0x44c0ce85451211 0xb642ef87fd1222 0x13bc522410d853a 0x1eda0bac5190a36))) (q (q (w 0x68413f41bf818e 0x79e22c858e83c7 0xbc00c81f30189 0x88c28786068447) (w 0x88e20587130032 0x29c214fc08510c5 0x2ec3518105080e 0x7340a48113016a)) (q (w 0xbc13080c50396 0x177c3fe86c70032 0x1d343df829d05b2 0x6430387b90eca) (w 0x115408642a38eca 0x1ebc19d836d0f36 0x88c3a687bf0ac6 0x1b1c3b282a30f62)))))) (q (q (q (q (q (w 0x88c3df874d037e 0x29c4480410d8eca 0x1ec45c087af081a 0x4343a680190f7e) (w 0x31c4b140198eca 0x1d3400c850b0e26 0x20a200cc7650f7e 0x1612063c6f109da)) (q (w 0x6fe2a1810d8472 0x432105c1f70415 0x2b64378810d847a 0xfac053422389be) (w 0x94c29885870cfe 0x1d3411e82310472 0x1ef42c780c7005e 0x1b1c3de801d0416))) (q (q (w 0x13144a340a78f72 0x154c203879b0f76 0x19a4312846106de 0x94c2ef85e709d2) (w 0x2f7c16d823d0462 0x31e01787bd0f62 0x6fe0df818516d9 0x6fc151c5830a31)) (q (w 0x74017820b0446 0x1d9405387bd018e 0xa8a053c7b90032 0x1ee4017825517be) (w 0x1c4c14c8019014e 0x1bc40e58ba2814f 0x6fe0cd89cc818f 0x5940b481ff0a31)))) (q (q (q (w 0x29c00c84df03b2 0x137c5c380c08417 0xa8e25388588447 0x3040ec8223018e) (w 0x102c00c80a70416 0x31e272815a8183 0x20120adc5df05b5 0x1edc3a6820b8342)) (q (w 0x30605387650182 0x88e3db856d0e99 0x1bc4156c4ed0c65 0x1a8c21f8479139e) (w 0x27dc11182950536 0x102c017874d04aa 0x29c3b280190182 0x29c27e8596814f))) (q (q (w 0x113c60f40a78f62 0x1ff44f740c188a6 0xcbe27186328447 0x27ba07dc41701f5) (w 0xc9c499433b93ce 0xe7651e8886869b 0x1ff42ef82db0ec9 0x30422986c70226)) (q (w 0x29e2c7874d014e 0x308a060c92908d5 0x2fa431f44098a0a 0x102410587b68833) (w 0x142c38984fd0f72 0x29e3b280a70e9a 0x2c62105c40d14ad 0x21bc3b84409878a))))) (q (q (q (q (w 0x15542ac87f4883b 0x1f32262c21b087f 0x1eaa272c7f9081a 0x13be1b787cd08aa) (w 0x77a2a0c40d12e5 0x11543834545923e 0x164e53984608b07 0x6945d6459b881a)) (q (w 0x115457145b7976a 0x17b622a8b188bb7 0x1f322fcc1b11461 0x15543d546078aaa) (w 0x194e2aa87728c73 0x93a384c36f0dd9 0x4c004800f02a6 0x1fca389cbad02de))) (q (q (w 0x71c08347f586f2 0x2d4426cbb51053 0xb6c2ef87fd0226 0x1f9436b80170572) (w 0x21323f2c1470aaa 0x15043b3484d8572 0x213405a80dd0226 0x1dd43b98ad1078a)) (q (w 0x51c3f2876b0d7e 0x102620484608a83 0x18a42f482db0ca5 0x4bc22b88f30812) (w 0x974058854108b2 0xb3a2a0c83f04a6 0x1f961478293038a 0x21360e981c90521)))) (q (q (q (w 0x245a2a0c5410b65 0xaa423045b388aa 0x20a641482908553 0x266c23083b91365) (w 0xebc1d989ba90ab 0x23b4206885990aa 0x1b82437c0b501ba 0x229e15c888584de)) (q (w 0x1b822c1c55d0b05 0x9bc05888a71052 0x157435d886f04ce 0x2be2058c12f0a82) (w 0x2c444f482988aa 0x21be20685768163 0x2c62a082610161 0x1cfa453c4770511))) (q (q (w 0x45245dc55d0ab2 0x14ac55a48d592ae 0x42c0a3452b8a52 0x115c35240b18162) (w 0x2c0c35d49078d22 0x2d0a058c0b10aba 0x2c2484c1d30396 0x2b8a058c54104c2)) (q (w 0x9842a0491388b2 0x247e02981ee8a83 0x2c4494c55d0e69 0x86c2ac87d68163) (w 0x2c62a080b09263 0x16bc1d788c71405 0x1a5c05e8a8110aa 0x23cc44f855d11da)))))))))) (w 0x4d45a9813b0b06 0x26b 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4427691501835755372583),(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1116991675178483832),(12,1135030264286101590),(14,16241336406),(23,12483739734),(31,65893947393870761792094364),(35,66498447197157976790245524),(37,1425454),(46,113261375897743),(47,71939794188743398680805580),(52,8117414157133615882380),(53,8966189605740598313094),(64,1103480874954039442),(72,626472622208523650349258932396),(83,12886425686),(88,5111721884663552672899814422421591),(91,123615100178952994481725446),(92,1012654900665982928595003260938),(95,16644980822),(96,74962440810697946293829812),(98,136901479989334),(99,626471715551038917278355177638),(102,8191178615430451536019),(103,8191075032089131860107),(109,409863304245633055),(117,878304192523108507),(119,981886983952629915),(120,125903880405126),(121,981886983818403975),(125,10478313633852252463130),(134,16980476085),(154,5111721884662556503669543644438615),(155,136904298455193),(166,1324087979945549830),(167,11289920813158069854226),(168,23757471843),(169,873790146729820294),(170,873792345753075846),(171,873796743799586950),(172,124804368777350),(173,3375169),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(185,819742003801276439),(186,616566986126428274669580058797),(187,990912328639307915),(192,8966117539901095518355),(197,8781668101465398689926),(219,1058448728715903115),(220,837765199746654346),(221,1053937981860438154),(222,1053944578930204810),(223,130857051807913),(241,11585037196439035723823),(243,15973605535),(256,131954281685166),(257,1058442130840871051),(260,29058392090),(261,4612122917624927969311),(263,1639378441600868396),(272,837769598330101906),(273,157788307726395),(274,8929070911221921120426),(275,7084401006900703223964),(276,1121528814339956912),(277,391848903789723673),(279,63140865398124028221031242144504447042),(282,133606434652190),(290,75264044999740252650471581),(314,1067475719515660461),(316,136351657074840),(323,1139547611231772854),(324,1071985919098724522),(325,1139547611231781084),(331,1013416029702013070),(332,15033311318),(335,83017490464799),(337,139104396075177),(339,123617277192009961460531234),(340,123323420671525002857349186),(342,139104932995245),(344,1071984268556034183),(351,869298643206905942),(361,292766963208503318),(381,1805998431794724930),(382,9298240007917838819515),(393,136903694819526),(394,8043694749126906568850),(396,113263121064070),(399,16108036313),(400,136904365957321),(405,71939757254709658328088714),(406,12175328513094859710474),(407,136905372819629),(412,15772426447),(413,562985691508891674),(417,981897982156300426),(418,1053955576194228362),(419,71939720343215909902057670),(420,1139547611231649980),(422,109411771653779054783848495),(424,131947905597519),(431,1818831),(432,113813011087502),(433,76473561164692741804105885),(435,1794255),(436,113812541137055),(447,284756435538809092576119111686),(449,2028466291749516060031442563031050),(450,4612231007314788229180),(451,12470512451469814947858),(455,119860996235410),(456,133055135768722),(457,1071980970021150855),(458,14966579286),(462,76473450479740095162982594),(465,9150422813659485626426),(468,133605831155925),(470,76171182144862937689718954),(488,8412728726838417309849),(489,9187505488733100589209),(491,9187505493132019597506),(493,76171514204273961640632536),(496,1071984267952054407),(505,547230857286301562250231775387),(506,16711983320),(508,3579078226249758515226),(510,589326562200383418984390279307),(516,12987624833855320195159),(517,16107962454),(524,199568541573167),(526,73147096149873059546464316),(532,1058469622188753101),(535,9335079443522806939842),(536,8412710713539151020189),(537,16107962574),(538,72846562340434513287987376),(541,8412728729037172129949),(543,16644980823),(548,1135030266232520860),(549,1094477526070509718),(550,66801195268999683409158331),(570,1085491219147604103),(572,16242262243),(573,80273610948675),(576,36272091640008665385680948),(581,1139544311153000629),(592,197920146923559),(594,1085498364765012141),(600,596759038434490535833037570217),(601,9150666055327558205606),(603,1288113062083485727),(608,1080977170870575134),(609,113262180835386),(610,1116995524207468631),(613,1076485117055426698),(617,8855446074957014769753),(621,277331515939669829996165742636),(622,50032141623327),(624,123155503849561),(626,9298276025712023183453),(628,136354475475033),(631,1117015311188238426),(633,1135039063399416012),(634,1080994218401956012),(635,76171219038350535756120285),(636,1135039063399170220),(639,1094475325906346131),(654,139104932995265),(656,6899789433930282745942),(661,9187573052623585460403),(668,13724918087124272185396),(674,1360189902138351663),(677,9150688575525389566132),(678,1117027414004367540),(679,9298280542513911234761),(680,1135043461982617780),(687,1801505829296980022),(689,562999985562935327),(694,481920898283561007),(702,209463475404888),(704,8264843975289668640829),(705,1004423125641470039),(712,1139516821281767510),(713,53332488683585),(714,14942159955973048975366),(715,131957435146326),(716,183631797149770),(717,563003285842886721),(718,3023169),(719,3514655),(720,3547451),(721,309519165923766794971811274812),(722,3449113),(724,3416349),(725,122606217510990),(726,1860090012746768415),(729,131956362403937),(730,9298280541963685757149),(731,564557181948514960797456375962),(732,8892199938323725557814),(733,123709756276893),(734,8228094636420488282251),(735,1787984033285242946),(737,1364693503376367647),(739,3481903),(741,3547439),(743,36272091640008663909163026),(744,3383611),(745,136352328163480),(746,950361788171845811),(748,309519165923766777377276010522),(749,1004423126312558656),(750,711649014735487006),(756,3547457),(757,12765561280205473407007),(758,1117015317832204385),(759,3285347),(760,3285357),(761,1824012830304206914),(762,8633913996085943459883),(763,1837523629186318402),(764,846779546028187787),(766,27808651491857247890653210),(767,3383631),(768,3481935),(769,3514703),(771,136354072313943),(775,13356005721448725102666),(776,23287029786),(778,3514715),(781,1080944184179867760),(786,3514721),(787,29058670652),(789,13097697254072893694018),(790,986376289995956366),(792,123159866613912),(793,16712081644),(795,4169450608248966889514),(796,136353266982990),(797,1121502422168338518),(800,1099011914909565140),(802,10551947485558790660121),(804,508966138500472874),(805,32342381650910976496230442),(807,76473745654672369502593229),(809,136352327458880),(810,139104664576182),(811,11585118278274758623261),(812,3449209),(813,102266595106962),(814,1085496717980573866),(815,1026919683100868776),(817,1139544858761240749),(818,10551947485560669724697),(820,3383659),(823,810742502202212376),(824,235850546364486),(829,12953501877),(834,73753441168057331587858579),(842,12765561280206010277917),(859,1139544311153205436),(860,9298212923638247186507),(877,74055672631994578025996458),(878,74962367014719950161510598),(880,819754099772031030),(881,837768498281513018),(882,864771402066083904),(883,175926223003677),(884,70729097265498520043225259),(886,927840490828922958),(888,98967590600790),(890,981864992377716826),(891,1008905284121591904),(892,64080595611984007657504902),(894,8633918497494601515146),(895,1053958323832209555),(897,157236001497113),(898,1135006073687965820),(899,113261912268854),(900,927840490828922977),(903,846779546028163211),(904,131953609793590),(905,68915671624575129729958038),(906,20268277807),(907,113261912399926),(908,1121529913046376658),(909,563003285641371677),(911,1080963972637253686),(913,8966189605742343471304),(914,1094505567106973866),(963,133605831188693),(1010,76169411027718040785748122),(1018,138554572243041),(1021,1117005965339533409),(1022,3383583),(1023,2629919),(1024,176473696845846),(1025,1121529913650045097),(1026,4362461226),(1027,19260776508),(1028,9150666047626010296409),(1029,1288079525166702614),(1030,86447346669393529881427990),(1031,3547201),(1032,2351169),(1033,102816283074587),(1034,133606435258566),(1035,3383599),(1036,2892063),(1037,23689682966),(1038,131951999328286),(1039,100617260703894),(1040,123709555335328),(1041,130857723322563),(1042,74962256325244460224544966),(1043,132507124498601),(1044,1135029716341719137),(1045,3547423),(1046,1058448728514674830),(1047,14020088505352482938909),(1048,927825092632322126),(1049,103366643761179),(1050,8855419025868775497821),(1051,481935191867514911),(1052,8855139778499468304443),(1053,157236270161951),(1054,4464548965583463874585),(1055,16644489303),(1056,2031798),(1057,166033436925999),(1058,11142671185719375781918),(1059,8965991420966902775942),(1060,175930249584699),(1061,138555110105300),(1062,130304678666394),(1063,102266796662930),(1064,139104596893867),(1065,292766965087682586),(1067,1013416029701980302),(1068,3579082731498988888090),(1069,1139544311153000630),(1070,1071984269831102639),(1071,1139547611231568050),(1072,21542199318),(1073,35738154688534),(1074,851266649557827642),(1075,1013431975439237273),(1076,1589839395724034140),(1077,8191286710067912761498),(1078,80273610948694),(1079,14020088509750865256508),(1080,9187563984943204278332),(1081,25569009724),(1082,707150362641645626),(1083,3383643),(1084,3579082731499056414794),(1085,123615100291544634567647238),(1086,3416379),(1087,1292566082363932698),(1088,3121499),(1089,1134987379708313724),(1090,9187298302807128612918),(1091,9335079445721964413122),(1092,1139531664957218976),(1093,1071957328440713386),(1094,4362461222),(1095,122060556427459),(1096,94012606742575),(1097,16980418780),(1098,16913465468),(1099,12886392896),(1100,12215107614),(1101,869298093920985248),(1102,1139516820342284448),(1103,138550679928919),(1104,100617260753046),(1105,3416445),(1106,16644833376),(1107,1094505567106998442),(1108,16980418748),(1109,15973752991),(1110,16644522042),(1111,16644292638),(1112,100617059385486),(1113,589318098538910365829125480582),(1114,133606032556210),(1115,16309330098),(1116,103366643826827),(1117,16241836119),(1118,16241918016),(1119,1139547611231699122),(1120,133606502391978),(1121,35738154819622),(1122,15973753039),(1123,3416411),(1124,238046348001302),(1125,1139547611231748312),(1126,2744607),(1127,136904834941014),(1128,1085473625686253728),(1129,2031845),(1130,25841342078998),(1131,127556637876399),(1132,8634085116382599127127),(1133,1134992872366907451),(1134,8929061886975671803965),(1135,15973507238),(1136,4362330134),(1137,68917073752784910211891357),(1138,116560246309013),(1139,138555110088899),(1140,25841073643542),(1141,9298244511517399384267),(1142,14631223386),(1143,3481969),(1144,4612122900030191558685),(1145,1135030266030686301),(1146,122059683381383),(1147,94905289007684416478355482),(1148,136352328237229),(1149,16175169768),(1150,130856783569091),(1151,14056981996249688064074),(1152,16106922070),(1153,1094498968896159890),(1154,12550840474),(1155,1004388484850630684),(1156,136905372442797),(1157,104576031414278396255133725),(1158,1360145915297783846),(1159,175930249584669),(1160,35738154819626),(1161,1004408280690991168),(1162,15034073174),(1163,16107815009),(1164,21476384833),(1165,8265136746105329164440),(1166,9150422825756194070571),(1167,8781582520427289559175),(1168,1071985919098314891),(1169,71032730812578761746538634),(1170,1071985919098216587),(1171,131951865110556),(1172,123157516910679),(1173,123152886317135),(1174,3481963),(1175,1071960626908471438),(1176,8264983618769524621399),(1178,3416427),(1179,122060489121946),(1180,68917073743771113484451993),(1181,133605831123122),(1182,1139544860908855483),(1183,8929233021562488823895),(1184,14020088508102268911676),(1185,136905574195416),(1186,131954280882240),(1188,8412728729038447247554),(1189,7084252354570109820987),(1190,1080969475833340072),(1191,7084401006900703273116),(1192,102816485294234),(1194,1288061931101593622),(1195,19260629034),(1196,74960522106096258303393944),(1197,131956025802831),(1198,8301904115868982468750),(1199,1094477526070542490),(1200,869297544030929050),(1202,16106831951),(1204,616566986015765833424005963970),(1205,47833118335007),(1206,355825057190371354),(1207,226503757881373),(1208,136905573990569),(1209,157786428899416),(1210,3579082729845963309078),(1211,999919527894032538),(1212,1288077324264357913),(1213,1094498968359362743),(1214,2842911),(1215,21139546138),(1217,4611978784842115702810),(1218,1058449279075868826),(1219,134156727967954),(1220,139104597278893),(1221,70730351792736862400528588),(1222,8781695138457936527554),(1223,986391685037965471),(1224,136905372844208),(1225,136905372721328),(1226,1585320401323089943),(1227,32342160285471893740576790),(1230,1099011914909311159),(1231,96768768688297),(1232,133606435135701),(1233,563009333223759931),(1234,102815746965565),(1235,8966176068551893532811),(1236,8892402596458196713614),(1237,1085498367248097449),(1238,16175161566),(1239,1071953480082833547),(1240,119861331779730),(1242,1139544860908757171),(1243,1071978770998050951),(1244,23287308348),(1245,3394610782210705539094),(1246,1053937981860438159),(1248,1288077325875011610),(1249,8781668093218792980615),(1250,1925342),(1251,130857454813353),(1252,136905171419305),(1253,73450951463258936370118850),(1255,1121527164267061417),(1256,1121529913046130869),(1257,13892837511),(1258,123709823869144),(1259,123709823844559),(1260,5132066196407620016681475903127746),(1261,846779546229530781),(1262,1418702609883824188),(1263,123623216985055448724135965),(1264,4612172457219889520669),(1265,1094477525197996179),(1266,1022417731398590602),(1268,104576695564619044209549341),(1269,21542199322),(1270,35738154688538),(1272,1974494),(1273,1121528811319820456),(1274,1032515441575152628765896966170),(1276,9298253519816232632522),(1277,71938244450550581296488618),(1278,157234122448925),(1279,1085473625619144864),(1280,1139544861915447469),(1281,12765709898993713274909),(1282,7383693401798483610300883088785451),(1283,9335079443521531822237),(1284,8043735295270669844679),(1286,14020088509751939129436),(1288,1080950778497720350),(1289,76171477315286115313942738),(1290,1071980969618497715),(1291,133606502392010),(1292,15033876576),(1293,4612208489316651565116),(1294,100617260548231),(1295,71939720181062681064751242),(1297,1071984269831037097),(1298,130857051955366),(1299,1139516821147566234),(1300,436899747295649814),(1301,76473524203656097062863002),(1302,71939757254718455763255434),(1303,1585335794821431325),(1305,1058449279075721355),(1306,76472675504789026187223188),(1307,1071980420265492622),(1308,1058449279075852442),(1309,138554640253129),(1310,139104396075209),(1311,8781695138456325701800),(1312,8929061901822569136274),(1313,1099011912359174291),(1315,1080994218401956011),(1316,8781695138458674774210),(1317,139102986313901),(1318,1121529913046163637),(1319,1139539913106481325),(1320,1139547609687875765),(1321,1121520017038639257),(1322,132507124957353),(1324,842273747780214938),(1325,1139540462862180509),(1326,1139539913106366621),(1327,1139547611097555113),(1328,123709958062173),(1331,8966176069101918019757),(1332,103366643761299),(1334,1094498968963268755),(1335,133606435135689),(1336,75264524673579631094800443),(1337,2891841),(1338,1094478076094898330),(1339,1121529911972421813),(1340,94905289007702009469853725),(1341,1139544862318100653),(1343,1139547611231617225),(1344,157236269932573),(1345,131956429013022),(1346,9298023808193931911324),(1347,8966135548799832473746),(1348,71939720181062681064857742),(1349,71938244391981243870298246),(1350,130305819254922),(1351,486447588594638895),(1352,1071976021816295590),(1353,35738087579677),(1354,130857051480199),(1355,1121528814340161702),(1356,166037463359530),(1357,1121520017172856985),(1358,9298276039463032750258),(1359,1139531665762648237),(1360,76472970819354332942098626),(1361,9335174031210079281335),(1362,1121528814340243657),(1363,131955220553814),(1364,7600896314770914394139),(1365,8855274911783164182555),(1366,15033172023),(1367,123158188138560),(1368,11806627861685533679646),(1369,11806780985174456770590),(1370,9187577560622870315190),(1371,8929251051358054056050),(1372,71939498851661743459262606),(1373,564559297937638673671957897362),(1374,986391134678106271),(1375,96768768688270),(1376,71939498793112749145948328),(1377,131956764057679),(1378,1080977172481187894),(1379,71938244450550581296488621),(1380,68917073752778312739192985),(1381,113260301787166),(1382,810742502202261534),(1383,131955221053470),(1384,864790096045736000),(1385,58035339234529919429312576),(1386,113262583488576),(1387,824256600088977543),(1389,1135043461848514738),(1390,72844938756707060769087634),(1391,123158187860032),(1392,1085498363892572331),(1393,113262583357504),(1394,123159128309824),(1395,102816283992218),(1396,1071980969953902726),(1397,1094505567106941094),(1398,12550840490),(1399,130853629149353),(1400,76473487157030168680571050),(1401,121510666330258),(1402,71937949244090909535092874),(1403,16108003425),(1404,138552290541665),(1405,133054732320865),(1406,139104395583661),(1407,9335124487216131694765),(1408,1139539913509036205),(1409,1004402783132852278),(1411,1630427866926506026),(1412,8264857502583775559738),(1413,1013397337601654926),(1414,1080983771161567322),(1415,563013731270271005),(1416,70730351788228314701971594),(1417,138553499172988),(1418,927825093706129432),(1419,74962256262181965846552665),(1420,136353267253345),(1421,136355548954721),(1422,1139547611231781052),(1423,123155503783960),(1424,9335151511563211866284),(1425,113259899002904),(1426,123159127982104),(1427,131956361912417),(1428,8781708649256550097071),(1429,131957099675727),(1430,13825220694),(1431,8633787863964255625246),(1432,121510196109458),(1433,1013432525933666450),(1434,1071953480082710663),(1435,9187577560622870315189),(1436,1085496717980590253),(1437,1067475718978773158),(1438,10604453918),(1439,589330187723269991831885389990),(1441,136905372827824),(1442,16175169712),(1443,1139547610761617589),(1444,16712081577),(1445,113260301656094),(1446,10604142622),(1447,16241639454),(1450,8043492043707663343646),(1451,12765628834750780792858),(1452,1139544860908757149),(1453,13355929156955920621615),(1454,8043708269824413597895),(1455,131951999180830),(1456,129203220398110),(1457,71939461899624601726845095),(1458,136904567423128),(1459,1818799),(1460,8191106557836413485191),(1461,113260167438364),(1463,86744375574962615928217629),(1464,589328374592826512667405811880),(1465,8781708650907428405454),(1466,1071985919300157646),(1467,869295345074798638),(1468,132507124932784),(1469,72846562335905072721289382),(1470,132506990280879),(1471,13356005721448725102634),(1472,15973703839),(1473,1099011914909589722),(1474,71939794188743396533059756),(1476,15033327712),(1477,12765628834200420999194),(1478,13355924648408021327914),(1479,1139543212849234093),(1480,15101288623),(1481,8043492070650799120522),(1482,37783211917454912755327005),(1483,1013430877135913114),(1484,8265136729060818509976),(1485,846779546229465235),(1487,9298276039463032807607),(1488,1139543211641372845),(1489,76473708765689468830515373),(1490,1067456478330634413),(1491,133057014775922),(1492,124806650757288),(1493,103366643826731),(1494,8412557571359201657000),(1495,564559297457987292910505246854),(1496,8412526040113757872262),(1497,15101190319),(1498,68915671624569631903293594),(1499,129758144315562),(1500,1094478076094898346),(1501,123155906158622),(1502,9335169527061367193780),(1503,102816283967549),(1504,9334903784442218922014),(1505,626465670110198494160244326538),(1506,8781501455634198216843),(1507,1058470170803429546),(1508,8670987630975357599883),(1509,626472622208523650349258932401),(1510,76171182144862937689759914),(1511,2213875024314985824278),(1512,133601266843678),(1513,86869069873182),(1514,1843407),(1515,8781672599017242329258),(1516,136904432951468),(1517,136904432869548),(1518,1139513522210095258),(1519,1085466478122491990),(1520,846779546028318867),(1521,68915929865476964667949194),(1522,76171477315255875388407976),(1523,76171292622636806326075564),(1525,981870484633411611),(1526,1288149350664855583),(1527,75264524673635162472693928),(1528,16175186149),(1529,8265123242997524987979),(1531,1139516821147631786),(1532,711654509138894875),(1533,100065758928919),(1534,6862891406993494630427),(1535,837756402310529047),(1536,136355684024416),(1537,981891933634019483),(1538,8191075032088930541703),(1539,1982519),(1541,837769598330101899),(1542,71938023085115898131243178),(1543,1099011913835569335),(1544,562985691508891670),(1545,14630723674),(1546,157240766677018),(1548,1071980969953902735),(1549,702608824829468699),(1550,702630267856855126),(1552,16712081517),(1553,13825351766),(1554,24361050172),(1555,1085498367315148967),(1556,122606217601110),(1558,122610244132950),(1559,9003105605290091569330),(1563,11584825526706189361181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576518,get4 s2576518 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576518 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150623088191501 0x2be240cc82b1501 0x21562048b6b0842 0x25d2499c5590fed) (w 0x96409a4947817a 0x96449480b1026b 0x265408a40b18162 0x77c2e385b10c46)) (q (w 0x126a311c1a50096 0x11543e649538956 0x10262308409078a 0x4be09784570891) (w 0x258e07f80fd051d 0x188c3704967828e 0x3f4148819d0aba 0x4bc203814701fe))) (q (q (w 0x20fc13782670162 0x3fe058812f167a 0x259c07f84c504c2 0x3fe09a80b1025e) (w 0x4d62ae89310e69 0x2c4097896701fe 0x4d4170828e825f 0x4bc09d844907da)) (q (w 0x1cf2058c0b101fe 0x157438340ff8aba 0x2c40a48459025f 0x2fec047866c826b) (w 0xb860468a28811f 0x1f2c20685450839 0x1c0c36a84570236 0x12c0ad87fd102e)))) (q (q (q (w 0x86c2ac87f7117a 0x7b40cb85b6883b 0x6140a4811f0236 0x156449f868b083a) (w 0x2c45b281350436 0x86c21f80b10296 0x3c5f140b1826a 0x14ec320413582de)) (q (w 0x4c00780ec883b 0x139c01f84d08893 0x116422a858d035a 0x22e415d800e898b) (w 0xaec15b86f68a8b 0xa440ce88048b6f 0x1fc426f87ea8c47 0x97412987129263))) (q (q (w 0x259e15d8ba4927f 0x251a262c2bb0989 0x167c5404947881e 0x7610d801c92eb) (w 0xa542e187150519 0x1efc206801d070a 0x26241f68290803b 0xa321c2c2bb0392)) (q (w 0xfb414746e98dd2 0x30bc14547158b12 0x1f8455b49818a76 0x2ea409a84ce932b) (w 0xaec51c49998b1a 0x26ce28c89169337 0x5d24dfc2951121 0xa4453d81c30a8e))))) (q (q (q (q (w 0x2e824e6c58d0576 0xfb61f689e78576 0x27be2c6834109a1 0xc2418584471125) (w 0x111e4a287628613 0x27de3f9840d0f91 0x7824d9c58d1365 0x23842ef8817048e)) (q (w 0xaac3f94a0b85b6 0x2f43e44a0f8d5e 0x4d41494a218d5e 0x16b42ef4a298cbe) (w 0x28c65b78a808b5b 0x112609a84490525 0x14622d6c5ad05b5 0x106c2fb4a398b1a))) (q (q (w 0x2d453a441b883e 0x29160658858883f 0x227a52bc55d0e4d 0x298e52b8a45081a) (w 0x1cea532c45511d9 0x157445d8287106e 0x29c0258a6514ae 0x295c52288ec94d7)) (q (w 0x2ade097892894fb 0x2b6622d85831251 0x2be634c80bd10b1 0x1ac2582c5e705b5) (w 0x30c3504b418ab2 0xf142cd4b518f3a 0xa7426e87ce8b37 0x21ec1e282a889bb)))) (q (q (q (w 0x1f0c379877f0f9e 0x189441d81130f9a 0x24c2ef85e70ffa 0xaa626e886305b2) (w 0x16242aa88371261 0x101c06d829506f2 0x2c621e2c607148a 0x15543f544dd8aaa)) (q (w 0x2d4e2aa86b290f7 0x201a5b5c459115d 0x25439948078536 0x2543704b6d8f5e) (w 0x9bc2d682b90de2 0x12c408811504ce 0x2db44704b6f84c2 0x5c2cd8704970f))) (q (q (w 0x97412985ad0572 0xaf42d6459b8c0e 0x12c420859b0b5b 0x1ef42d6801c8b37) (w 0x12c420859b0f5e 0x18e200ec45516de 0x116c3cd858304c2 0x2a0200ec10b003a)) (q (w 0x2542ef86970ffa 0x2c122c1c8e105b6 0x160c5c3459b92ea 0x1a8a2c1c455003a) (w 0x160c2d6c7af0b36 0x1cba2c1c01d08aa 0x160e2c1879b12d6 0x102420d881113bd)))))) (q (q (q (q (q (w 0x1bcc3bf86a50813 0x166c5a9441b8f86 0x203c31484550836 0x106e22a82610b5a) (w 0x203c31482610811 0x1bac3d086a107be 0x106c22d879b0eee 0x76085801d0b06)) (q (w 0x102614689670269 0x106e17a82ef0929 0xa4224ac1591205 0x36429045838356) (w 0x1400380ec8a43 0x21340d684ce8b5b 0x2eb45ee46078b1a 0x197c22446eb801e))) (q (q (w 0x160e15c85828893 0x211a00ec36f0039 0x28a2379c28f1466 0x197a3e1c2b70576) (w 0x298c5324975846e 0x16345d48bee93bf 0x744ef80a69453 0x28ce2ae872e93bf)) (q (w 0x277e00e80a713be 0x29c0858a6b15b1 0x2b624efc9df003a 0x29c08589df06b2) (w 0x111454f49df803a 0x9844ef44458596 0x298e2078a4493bf 0x2912532c58d171d)))) (q (q (q (w 0x1f343fc8a6b881a 0x115415488ac95b3 0x2c1648e87ea8553 0x115415483c51159) (w 0x744ef80a70096 0x7405389df09ba 0xb6016832c803b 0xaa628c884d1759)) (q (w 0x2c72196c5530f51 0x25b21e2c4e70596 0x28624efc2e705d2 0x9843ec4a19803a) (w 0x1ec42aa8a19003a 0x984452401d803a 0x44a50cc7b11252 0x66c4e34b5392ae))) (q (q (w 0x116436449c78b1a 0x115c3ce4b6f88aa 0x22625c3cb6f0d8a 0x15746144b9d803a) (w 0x3062581cb9d1606 0x295c0534ba18b1a 0x28b62c68a2c974b 0x2f7635d84570e65)) (q (w 0x16142c384c71705 0x2f8e13088ae9707 0x1ba406f818902bd 0x239c225828f1172) (w 0x10fc05f4be98436 0x10fe0c48158817f 0xa3c45c80df1206 0x2fc22b821b0896))))) (q (q (q (q (w 0x745f1809904c2 0x22b41308b0297c7 0x22b2581cb0317c6 0xdfc1f24be384c2) (w 0x13643d3437f87ce 0x15745624bef8f4a 0x227c3df4bf5954e 0x210414a8870913f)) (q (w 0x227c2068bf5113e 0x115c22c8b0311da 0x9bc3784871973a 0xadc15d88850aba) (w 0x2c0c4388ba51082 0xb2c16486e290e3 0x2d065a086a2910b 0x62406f80e302a5))) (q (q (w 0x86c473844b0fca 0x24fc0b482b9017e 0x2cf404c826111a6 0x264184893e973b) (w 0xaf415d8b3d08ae 0x21c4581801d173a 0x186a438c87117c6 0x2c0e00780090026)) (q (w 0x28a6133826f1451 0x2e3a422c8450da1 0x7145c24b9d8396 0x14ba5c2c58d099e) (w 0x29ea2eac52d0baa 0x22ec29d8a291212 0x28a622c891704c2 0x103438f858d14e1)))) (q (q (q (w 0x157444f8bdd0e5e 0x28a622c8a2904c2 0x28a42aa84591631 0x74438827d014e) (w 0x7650c801d167a 0x135c14685270b09 0x11e425f84b9033a 0x163457f487188e6)) (q (w 0xc8c20384029433 0x28a600e88968807 0x28a253dc3010db9 0x74c28b4a2984c2) (w 0x1dcc2aa87648a2f 0x7600e8a2915ff 0x4d2514c1c30269 0x2c661478293055e))) (q (q (w 0x2d2e05a81131695 0x240a40cc8190c2d 0x1b425d2c65f0026 0x1b123aac7551076) (w 0xb0400b4bdd9076 0x102438a4be3858a 0x197c48144099152 0x2fd622b8ba48e2b)) (q (w 0x8ce119823f0a5d 0x1fe43598a790f99 0x210211fc75b0fd6 0x305e00e8c0984da) (w 0x30663ab81a10fd1 0x2f925facba917e9 0x15542c84be58cbe 0x7412c8c168b23))))))) (q (q (q (q (q (q (w 0x305e23b8232803b 0x4d260fc3710fe5 0x2ea42c68a2d16e6 0x30a62ae86f096e7) (w 0x1f1a60dcc1b0e99 0x150c59047558eaa 0x22e407647c782d2 0x291457c48b9851e)) (q (w 0x155420786b295f3 0x155c3f84c2b95f2 0xb2456845578e7a 0x14ec145858703a6) (w 0x1d144328a74985f 0x216642c8a45016a 0x101c3b9825f185d 0x15c445e88590aaa))) (q (q (w 0x2341e389470d36 0x1d9c35f86770eca 0x115422e81d9003a 0x150c12b801690b3) (w 0x1fc42c4858709da 0x18a42308379080e 0x2342aa81151056 0x95c3784865858e)) (q (w 0x16242c384ed0a86 0x11841bc84070f72 0x44c20f874c985f 0x30bc314882b1076) (w 0xb1c05f88650f5e 0x11740ec801d09d2 0x4c5d48714883f 0x3c00486f48e2b)))) (q (q (q (w 0x155434646f58026 0x96c20f88658cfe 0x115422e81d9003a 0x30be12d88ae883f) (w 0x251c359441f883e 0x251c3d74c318f9a 0x30c661885550d46 0x30ce2aa808d0d19)) (q (w 0x1a8c3d7840f0a81 0x96c2748c311866 0x107c22e81d9003a 0x2c0a20fcc2f08aa) (w 0x7ec5c745418fbe 0x107e20f88589607 0x1fc242cc36d0c71 0x216642c8c318aaa))) (q (q (w 0x2f8a61acc1b0225 0x2c0c00b45918b22 0x7ec5324b038aaa 0x1634581885894cb) (w 0x2c0e10d80be90b3 0x95c42c44098812 0x1ee242cc25104b6 0x101c1b6858909da)) (q (w 0x44c3fe861d08c2 0x1e6c37884091836 0x95c274859110b2 0x7422d825104b6) (w 0x1026617845d03b2 0x164600b85550de1 0x10dc2c4891709da 0x10de163845d08b6))))) (q (q (q (q (w 0x245a37ac7c50de9 0x95c21b485994ca 0x2b8c204825104b6 0x1c0c3b24409883e) (w 0x96c42c8590883f 0x2fda21bc25108b2 0x22a45d68859826a 0x244c12b843694cb)) (q (w 0x72450b44098812 0x20ec5b544378e4a 0x10343df491397ba 0x244c3fe861d08c2) (w 0x22b2489c36f0e9a 0x2dac56cc55515b2 0xf7c22e891308b6 0x1a3c1e687f89227))) (q (q (w 0x74274891295c7 0x244e12d845d03b2 0x2f761ef845d08b5 0x20ac5b5883b0e99) (w 0x23cc2308bdd0c52 0x1a325eec3df08ba 0x20ac2aa88af0e06 0x13745964be38c52)) (q (w 0x1eba5fbc25b09bb 0x2fdc22a8b6b15b2 0x13a2489c91304b6 0x30d43634bf788ba) (w 0x307660e87be9837 0x1184314882b1835 0x2aa44bc4c1b983a 0x2344aa4c2f8cfa)))) (q (q (q (w 0x2fdc5f18c1a986b 0x2f8e22e81d9003a 0x1aba61cc7030cd5 0x27da61dc7f30842) (w 0x118448b845506f2 0x1a3c1e387be93ef 0x16345bc82a8987b 0x1c260fd87088553)) (q (w 0x116c06e828f0552 0x11744fb8b2d10aa 0x745fb825b04a2 0x96c489845d03b2) (w 0x27de60987cc8553 0x27dc609c40d1129 0xaa422a84e908c2 0x11740ec801d04b6))) (q (q (w 0x154c3f087128553 0x5c08a8b9f010a 0x1eaa389cacd1752 0x70c4d9432d865a) (w 0x1c4c5a58291109a 0x18a412d82511056 0xa3a389c9130552 0x2dac08980b51606)) (q (w 0x18a4415825b0e26 0xaa612b89130552 0x3e2389cbe308c1 0x23cc38940a98152) (w 0x3e622e86f50586 0x2f7215fcad9057d 0x3e415f88f315f2 0x164207ccb6b09d2)))))) (q (q (q (q (q (w 0x215460d42bf8586 0x76400e8bf717c6 0x3e237ac2bf08ba 0x76400e86f508aa) (w 0x154c4ca40f988ba 0x2ea400b8b9f0deb 0x94412d80f9055e 0x118207cc2570552)) (q (w 0xb8a154c45d162e 0x4c422c82bf0e12 0x95c07c825b04a2 0xafe31c879a8263) (w 0x4c607c8131164d 0x93a31cc8d317c9 0x1a8a384cadb184e 0x195c389c6b30aaa))) (q (q (w 0x2254384820713ee 0x1634171811d115a 0x2fc23086290b42 0x23cc0ec801d09d2) (w 0x115c0fd845d0262 0x29e43db465781f2 0x129432b47098d46 0x94431c81fb0b1a)) (q (w 0xa3a252c25b017e 0xabc4ff821b0236 0x2fc1288639094a 0x1c22252c0f904b6) (w 0x2254456823f0aaa 0x924259423f93ee 0x94411f8477153a 0x18a42d080bf0b1a)))) (q (q (q (w 0x4c4479825b0552 0x129407c845908ae 0x4c622e81d9003a 0x299c58c812117d1) (w 0x9445f38483055e 0x2fc098821b173e 0x95c07c81d904b6 0x4c661887b881f3)) (q (w 0x1dd42ed820b0ecd 0x1d92105c6bf0e8a 0x7433b820b078e 0x102407c845d03b2) (w 0x8fe12a87728417 0x64154cad10aaa 0x129622e840901f2 0xc8c19384370ed9))) (q (q (w 0x18e61da835a8bb7 0x17fc43b85db07c6 0x103423088bd0c3a 0x1d8c1e384a50caf) (w 0x115c22c87670032 0x19dc3ba858d0416 0x76400e840901f2 0x37452c401988ba)) (q (w 0x103421087670d36 0x1d941e382e08417 0x76400e86bf0cee 0xf3411f42e188ba) (w 0x107c3fe861d08c2 0x1afc33b87750416 0x76400e840901f2 0x71c082420b88ba))))) (q (q (q (q (w 0x1d9414782910162 0x1d9c34d82b901ba 0x1174203840d0842 0x25e2058c7750b1a) (w 0x2c4170423f816a 0x102407c820b15a2 0xaa43b240198032 0x1d8c2c686568163)) (q (w 0x1dd422b876708b2 0x1d940588677078e 0x11740ec801d0032 0x1dca00cc40901f2) (w 0x64058c55504be 0x3e43b2840901f2 0x27c448b40198812 0x3e6168801906be))) (q (q (w 0x112a105c65f117d 0x32c3e742a9803e 0x1bd400b42e18eba 0x1fc42a987ee8813) (w 0x5bc0048bae883f 0x198c59044a5801e 0x198e1628a008caf 0x1f3237ac3790a81)) (q (w 0x202c35247099856 0x15543db485592aa 0x1a241e387b89227 0x26ce46c87b692ab) (w 0x27fe33583c70d45 0x145e0fd851705c5 0x57a468c2c311a1 0x57e04e824d11be)))) (q (q (q (w 0x1c924d5c4fd1355 0x90404747258a06 0x160e06c8582811f 0x221221bc503086d) (w 0x142c42e4885857a 0x247e286891e90bb 0x2e6a391c5030e45 0x142c5eb4a0180e2)) (q (w 0x2b660b48ba294f3 0x136a56dc50b16c5 0x87c34244db88fe 0x31e24480c6843f) (w 0x57a342c16b1399 0x5ac0ba415f813e 0xfce1f9829082eb 0x2572438c4b510e1))) (q (q (w 0x13f4538495d8272 0x29c62ac86f0939b 0x2be604f809d02a9 0x2162581c1c90269) (w 0x30c1fc48598cbe 0x244e48987ea87f3 0xa0258bc1c30375 0x13643e945a18b42)) (q (w 0x2d2e07c88a4964f 0x19025b1cc230f71 0x23446a4b6b8856 0x2e7e179852c9737) (w 0x1ac21d1c3a30e99 0x1ac636a87cb1502 0x1a3c3ae86650f9d 0xdc415f4ba38db2)))))))) (q (q (q (q (q (q (q (w 0x2f5e2aa8b04975f 0x2f76098835f175d 0x2f721d6c1d30759 0x54c5744bdd93e2) (w 0x5bc004800f0026 0x1a1a5f1cba902df 0x29925f2c7b70792 0xacc5dc82e30386)) (q (w 0x2dac4494a6584a2 0x55a185c4890616 0x142c2594b6b8432 0xbf44fd44b3830a) (w 0x1aba17ec5070366 0x2f9e34486d3186a 0x10225f4c8a3105d 0x2f9c3ab440984ae))) (q (q (w 0x10342304be78f72 0xb0e161889a97ef 0x27d244dc3710f49 0xa9461b4c1b882e) (w 0x1d3c54086989847 0x25fe05d897e984f 0x11b2615c5590f71 0x30bc3624c318882)) (q (w 0x30de12b8ac0986b 0x30fe5fc8beb0d91 0xb8c5e5825714c9 0x4d2532c2510566) (w 0x7a40788bcb834a 0x3c610c8249135e 0x15f6206857d10dd 0x21be14882bb0dd5)))) (q (q (q (w 0x1baa1b4c3691515 0x552375c86f0356 0x21be148828f0432 0x2e2c3b14a8b857a) (w 0x1faa620c76d0ece 0x8745364c43906e 0x31160a4810294db 0x26d2387c70f10dd)) (q (w 0x524023486f846e 0x1d403b8532808f 0x1b445ab86c4936b 0x31263088b56988f) (w 0x30c2625c5e705ad 0x23940594c31827e 0x7bc0cb8bca91cb 0x6ec5764bcb83da))) (q (q (w 0x143402a8368989b 0x313e0d8829286d3 0x55c127809904f5 0x5760b0815d02a6) (w 0xcde19b80e90801 0x341c8833d07f9 0x142423c885d00ae 0x262c1a083fa80af)) (q (w 0x23e0478172867b 0x5ce0ce8bbf0ae9 0x1cf2189c3110625 0xaac4a043918e2e) (w 0x1a5c47b872687f7 0x128c52443fd8e76 0x257405188569317 0xbcc00a8a868147))))) (q (q (q (q (w 0x8ec041485785ea 0x137c02f495d8166 0x31460b8888c977f 0x1cec34b85d90e79) (w 0x32c1f245d98e86 0x3156405897d18a7 0x200262bc36d0fe5 0x250a045c2d70116)) (q (w 0x1c432d4c598a7e 0x25044408b5680e3 0x220659786d28cb7 0x1f52597c13f0489) (w 0x13641a64b27964e 0x3176193860e98b7 0x684061829b0bf9 0x17f63e986a717e6))) (q (q (w 0x221a2d0c5a10c51 0x16742884c5f8952 0x192a630c2db0b3b 0x15ec298464b8342) (w 0xa065fc828098c7 0x1dba2fec5fd0ed1 0x280c36248399072 0x69432f4c658d42)) (q (w 0x13f44134c67842a 0xa44633828e98d3 0xf406a815498cf 0x562635cbb914ea) (w 0x2fbc25d4c6d81aa 0x254a637c7ad0f4a 0xa324a9c50b02f6 0x31c642380d502aa)))) (q (q (q (w 0x1b4a636c0d918d9 0x31ce36c86d118ba 0x2502593cb270fb5 0x364638487390e6) (w 0x31c62c1800e9283 0x28c634d8a310ed9 0x18fa2d2c5a50bc5 0x19a443845e39056)) (q (w 0x9e459048718c3a 0x2d543684c758566 0x82e5d4820a96ab 0xf653a803d1771) (w 0x16f62c68bc50b79 0x7ac09180f10525 0x16340f4818302f2 0x48e464861681e3))) (q (q (w 0x2e7a464c3270979 0x13ac1868b9f85ea 0x2f16449828b0a76 0x23e5fd808f0d75) (w 0x31de320853f1749 0x14fc63cc1970e29 0x2a9425681cf0ade 0x221c1eb83f50452)) (q (w 0x10ac320848309fa 0x14ec5cf8439087a 0x234609f88d08453 0x2ff6088880b17f9) (w 0x2f1a63dc1b30e49 0x17da01fc1b3007e 0x8f41384bc78796 0x2634197847898fb)))))) (q (q (q (q (q (w 0xf6c11e899513ae 0x1f844a1825f0a9e 0x13f4603873f0f22 0x15c358432f8946) (w 0x7fc2cf8139027e 0x5c423681e10b92 0x11d4390845106ca 0x262c24b89ab039e)) (q (w 0x18cc2da88eb10ba 0x25a41e784790a36 0x1cfc3c887e1065e 0x15e25184fd180e) (w 0x95412f82ad1329 0x15e603873f00ae 0x2e9a07dc0bd01f5 0x234470405780ae))) (q (q (w 0x271423c849c83ff 0x15a156c189062e 0x1f5a02bc0bf17aa 0xcbe3f7805706f2) (w 0x1cfc3b8825b017d 0x13457d4365980e 0x265457e832e87b7 0x301c39f825f04aa)) (q (w 0x57c47086d488eb 0x265412780850a16 0x301c39f825f04aa 0x14344d4415f86ca) (w 0x16d61bc8afb0fde 0x26540d380570fae 0x301c39f825f04aa 0xf6e02b87d707b6)))) (q (q (q (w 0x1eea001c0870005 0x1a2c36a8115011a 0x1ff4603873f04c2 0x15457d468b8bbe) (w 0xb6c02b87d70d16 0x16d44ca468b86ca 0x15c3eb825f04aa 0x15e3458c070e7e)) (q (w 0x9fc103818502bd 0xa7442485df0ba2 0x15c0ce81a50eb2 0x265423a87f707b6) (w 0x301c39f825f04aa 0x3745da405786ca 0x15e02b80be82bf 0xd96002800d0141))) (q (q (w 0x2ae16d85a50155 0x250a1edc4fd1321 0x73c1ed44758a8e 0x9544ca85478c66) (w 0x2fc603873f04be 0x38c0db432f865e 0x16960728400836f 0xa4a2dac23d1795)) (q (w 0xfa2345c21900de 0x48c4f446b1918e 0x28ac3f24123817a 0x61424e472194ee) (w 0x6600c8768893b 0x1d6606f80e708b5 0x114c49185f9007d 0x1bca01fc451089e))))) (q (q (q (q (w 0x6244e145f99282 0x12bc52a46f38b1a 0x161a3f7c58d0fc3 0x66428c47f78472) (w 0x2e7400b85158a2a 0x248e19387ea91d7 0x25060538a510de1 0xd0a4b4c97d07d1)) (q (w 0x2a841a3497d869e 0x2bb411248fd91fa 0x128c27e841a844b 0x26ae15e83489353) (w 0x208a338c6710c79 0x2632411c78b09f6 0x270e251898d8836 0x11e2515cc390d45))) (q (q (w 0x232c27e89c914be 0x23341ad44af895e 0x25a441d48cd822a 0x29846244a558196) (w 0x12bc2a386ec94bf 0x1be2530c9430a92 0x3c00484eb0642 0x151c3198ba90026)) (q (w 0x12bc244854914c2 0x11d425184fd0836 0x38c37544759286 0x21545fe874e895f) (w 0x10e42bd86408dd7 0x11dc22784511396 0x215606a89028df3 0x3a4a1c451057d)))) (q (q (q (w 0x2f24497823302f6 0x1c94516803f0076 0x113c228858d08ee 0x834397403f8366) (w 0x1e6c2ac87a8841b 0x28ca497c4510f53 0x11444a1879b04b6 0xa541a487ac9397)) (q (w 0x19f2530c2d71092 0x27044bc872f04c2 0x1eb422086a09543 0xb5c4248a610536) (w 0x1d8c55087fd0bbe 0x32c4a1879b1396 0x1e7422986c50e96 0x272e497844f08a2))) (q (q (w 0x29862c68ab903d9 0x26c2453c58d114d 0x303c02282b900d2 0x1574350872f17b6) (w 0x1e74306882b0c8a 0x26c2022c56b0f36 0xc3c60788d7043e 0x1e6c2ae83bd0e5e)) (q (w 0x303c5194069877e 0x234022806906f6 0x15ac524867d0e46 0x118c1ec83d507ae) (w 0x1de4227858d08ce 0x1144362879b0f46 0x24bc4a189cb08a6 0xb5c4098978808b))))))) (q (q (q (q (q (q (w 0x31ba034c5e91056 0x2fbc31f866702e6 0x96c39741738f5a 0x1e6c034855d0ec6) (w 0x149c0b984530d8a 0x15bc29a847308ee 0x250c49780451196 0x28ca0b9c4511396)) (q (w 0x1e6c0b9867d04c2 0x1e6a0b9c4511286 0x1bfa1dec4510aba 0x25ec48180770c0e) (w 0xef4397821b10ba 0x14fc0b989c70dda 0x114449780450ade 0x1164e58943089e))) (q (q (w 0x1bb40b9c2bb153d 0x12a4255888713b2 0x250c22887a30ef2 0x26721dec0451396) (w 0x1574197872f08ee 0x272c228879b0ab2 0x119e02289430ad2 0x1e6a1dec3bd0f59)) (q (w 0x2eaa306c4511466 0x15c46328c6f0572 0x1a430b863f077a 0x303c10d847306f6) (w 0x19f42ac832f133a 0x96c13086ed0ec6 0x15a4233860d04aa 0x250c4e580450336)))) (q (q (q (w 0x11443ce879b0d8a 0xf92022c453089e 0xa3c2c480b5080e 0xfa2034c2bb12ce) (w 0x1fb43ba83271372 0xef614a82bb055e 0x2d403486b907d1 0x2c7443d406995ce)) (q (w 0x24b45c687b70fda 0x6740e480690c26 0x2d402283bd051a 0x1a6239821b15ce) (w 0x2e342258a990e39 0x11040ce81a51726 0x15144b38589051a 0x114229844f0576))) (q (q (w 0x172c10d8ae702d6 0xef6309892d0c2e 0xa5415782d90ee9 0x1fb45c6819d051a) (w 0x184c2f4892d077a 0x11cc10d80450c2e 0x119e1dc8110877b 0x1dd416c85df0ffa)) (q (w 0xd6a306c295055e 0x20ac3018111076e 0x6745c6863f0c7a 0x2b9c05a860d051a) (w 0x1b643df87ed064e 0xede239804508a6 0x112c0b885c303b5 0x29945c9871d0bb6))))) (q (q (q (q (w 0x6946238b5707ce 0x101c2328441033a 0x259c2c48b1d051a 0xef41db82bb0a8a) (w 0x113c228858d00d2 0x2d40b5804508a6 0x27da034c21b15ce 0x1f3c15d8967163a)) (q (w 0x240a0edc21b089e 0x2b9c0ed8069136a 0x2512034c44f0436 0x2ef412d804b111a) (w 0x11415d896717c2 0x2b9c037824f02e2 0x1efa0edc045183e 0x2f0c2c443b79266))) (q (q (w 0xedc15d854512ce 0x5ac229844f03b6 0x1eba0edcae700d2 0x22221dbc7cb0ab2) (w 0x221a1dec441027e 0xcbc2ac877d142a 0x163450a45458b1a 0x11e40b585448b87)) (q (w 0x5a42b8806903b6 0x276405f406982c6 0xaec2c4816b09e2 0x1df42ac879083b7) (w 0x30e20edc1db09e3 0x157439d45458282 0x1dc0b045db8f6e 0xaec58e460394ee)))) (q (q (q (w 0x183626b84d90f7e 0x15bc378849f18c2 0x282c398461392e2 0x188e311802e8c8b) (w 0x1c763cd89f112c9 0x163a3c8cbd508a6 0x9c22cbc9f10b2e 0x1ee411c87cb9692)) (q (w 0x7422c879b06da 0xb4442087b10b2e 0x1e4432286c703b2 0x184a3c8c6450d8e) (w 0x10f459083d702d2 0x1ed43be83490a76 0x105c43948138f72 0x176c409889f0556))) (q (q (w 0x114c4f889c50f72 0x1a8c3988c071082 0x188c07288ed01a2 0x1914363802f0f22) (w 0xdec53b87ca9027 0x1ee42ef887707ca 0x11643cd836d05b6 0x1ec42078597003a)) (q (w 0x39435188ed1026 0x1e4431180b501a2 0xbc0ec86450d8e 0xb443988c071082) (w 0x188e40786168b2f 0xf9c3db832318f5 0x2934378464596ae 0x181e23b88030c0e)))))) (q (q (q (q (q (w 0xdec53b8bdf1325 0x1e463cd832707c6 0x1e4405a86070f6d 0x181e3cd86230c8a) (w 0x103c3df89ab0d45 0xd42311c407081a 0x23b43cd86230c0e 0x142c4208b8108b2)) (q (w 0xbc2cb804b16ce 0xf6a303c731180e 0x11841df8c5917be 0x210414c87b914e6) (w 0x165c0258731180e 0x1fbc4a042998f62 0xad463343db93ce 0x146c3da8bdf03ee))) (q (q (w 0x305405a83db183a 0x128c16d85df0ffa 0x101c303850b05a2 0x2d9c42087b10532) (w 0x301c01785970096 0x11543cd83510e62 0x1ec414c86230f5e 0x165c0258b671082)) (q (w 0xa663988c07005e 0x18343df8b470de1 0x14441edc4d709b2 0x12ac467880f0c9a) (w 0x15ca303cc07093e 0x17cc29a889f0822 0x292431786131196 0xdac2398151149a)))) (q (q (q (w 0x1df43d983db0972 0xc9c285855b0ef6 0x113c4768bd50f36 0x1ed401f85db0c0e) (w 0x12c6038b670532 0xbc39888410b2e 0x26c2208c6670c7e 0x14fc62c82391486)) (q (w 0x142c28d8bdf14ee 0x10442cc89528c1b 0x2f543cd83270c0a 0x181c30687b911da) (w 0x113c3da803f0bb6 0x165c025829916ce 0xbc4208731180e 0x27ea14cc2db0bd2))) (q (q (w 0x10460d282af03e2 0x165e3be850b0c76 0x1666206886917ed 0x1262303c26b1081) (w 0x12e41ad8473061e 0x16c40b889350c02 0x23c08a88e90b5e 0x12661b687b107b2)) (q (w 0x210414c826b0ec9 0x184e2a388408c1b 0xd42311c3670e39 0x188c22787b10c26) (w 0x3172311c3670f36 0x1ee408a889f0bc6 0x118c2a3808f0692 0x21041ac845b07b2))))) (q (q (q (q (w 0x23b40858731180e 0x1ec430989008bc7 0x11cc2f1879b17aa 0x188c157858d147e) (w 0x9942cb860d0de2 0xbc42082990eca 0x1e6c19384988bc7 0x163c3dc850907b6)) (q (w 0x188c47685e313e2 0x42c01785970096 0x1d94132860d0de2 0x21043988c070532) (w 0xdb423587b08933 0x16bc4518573080e 0x14241ed879b022a 0x15ce4f8858f0f72))) (q (q (w 0x1ee449a83db0975 0x28a40888b430b5e 0xa3405a819d0392 0x28fc239852715ce) (w 0x14d404785730b1a 0x232c2b7826d113e 0x183437882af0932 0x9942cb87b50216)) (q (w 0x1cc460382990eca 0x1c7224cc02f1082 0x1b1c1ca858f0a12 0x9942cb43958932) (w 0x7425b86c68933 0x2f54284858f08b2 0x20ac24c83710f36 0x233c1ed85110c9a)))) (q (q (q (w 0x21041ca849f0956 0x1d940178731180e 0x229c18643958532 0x28fc37884a9035a) (w 0x140c4e287b50efa 0xa643b28a4d0b2e 0x11dc55a853d005e 0x1cc460383950f6e)) (q (w 0xa643b2826b1082 0x31f42b7402f9082 0xe5604788e08533 0x24ec03b83f7071d) (w 0x854119828f0a66 0x28640e782fc8467 0x114c00e43db83a6 0x73c58e82248933))) (q (q (w 0x61c48f42258386 0x5a42a48b20896f 0x15ce0b2894c8a93 0x8546338b310a61) (w 0xe3a2cbca4302ca 0xfc61d083f100ee 0x13422e6c5ef0b99 0x20bc14184d7033a)) (q (w 0x65c51445e3854a 0x11dc516460d85c6 0x139c36d86628c27 0xc4e1ea83128c47) (w 0x150231dc507099d 0x8e40f48aef0396 0x614331c50b0c8b 0xdc38746db8362))))))))) (q (q (q (q (q (q (q (q (w 0x143c7850b03de 0x1b6e0c281b10db6 0x2f742c68411186d 0x1f7c10882191576) (w 0x107a387c25b0f1e 0x22c220fc1850896 0x112c23c850b152a 0x107c12f8541034a)) (q (w 0x1b6c10c861b0422 0x27ac16d471d830a 0x261436980b50e63 0x20b4283804f0c8a) (w 0x97c2a081a50e3a 0x186c387876f083e 0x1b6c0c282190422 0x150210cc185049e))) (q (q (w 0x107e098825504be 0x107c0d286630519 0x86610c824d0496 0x1a6220fc55d0e7d) (w 0x150634886a50bd6 0x19163e480cb0ead 0x3032331c58d16e1 0x16340f881a5055e)) (q (w 0x39c37f8b108db7 0xe9408346ff801a 0x1c7615e89da8e1f 0x75c5db803512f9) (w 0x75e0d684e7149e 0x21b239fc5071651 0x279c0ed478f8ab2 0x156419741db949e)))) (q (q (q (w 0x1f2e2ac87648f23 0x2a5a0b9c43d02e5 0x25543ea47df89fa 0x204e00e80a09007) (w 0x1eba2c0c5810ed1 0x1e445a78b411502 0xb6c2ef87fd105b 0x12c00c886988aa)) (q (w 0x2d9412d825f18e2 0x1144108821b003a 0x6c402688b090db 0x121424b41b190da) (w 0x84412f8bdb0cbe 0x1634574486d8492 0x22f243dc00508f2 0x21344f748a785b6))) (q (q (w 0x1ff441681ab01d2 0x96c43d88a70bbe 0x6c443685830492 0x4920d8c58d0436) (w 0x114c5db803b0296 0x38c0d5884d0b06 0x242443987b8824b 0xa543c887bf0f6e)) (q (w 0x12640258019024a 0xa444798a8501e2 0x92c10881ab0b06 0x6c422b845301c6) (w 0x97c32f40f18436 0x9845b241258422 0x6ac4b080f08297 0x38c229814b024a))))) (q (q (q (q (w 0x3e460040f18362 0x1b6c10d825b0096 0x6ae0d9863a824b 0x494108821b0811) (w 0x7e45bc412584b6 0x2ddc57b81b18b1a 0x8460b587d101f2 0x198c09a82df0519)) (q (w 0x102612b82510db6 0x94437b80f916ed 0x82431f449984ae 0x1f5c54e84730976) (w 0x67405a8b270aa6 0x46c07c87d30d96 0x95c1288b190c1a 0x1264157828d035a))) (q (q (w 0x96c09282110812 0x16244b181448413 0x183408d82590392 0xa3412b82511632) (w 0x8442048499055e 0x14641044145824a 0x70c0e4858d028a 0x102424c82af051a)) (q (w 0x1f620a2c1250422 0x12c12d814501f2 0x3e609282110812 0x21408e8115115d) (w 0x149c2c888a1113a 0x19642b2849f092e 0x18a431081851056 0x13a429a858d08c2)))) (q (q (q (w 0x101c086854b04b2 0x43612b85850b12 0x1e1c29683eb0c81 0x163416f8ac0823b) (w 0x4940d88ac2824b 0x11543d182c50582 0xb0412b81250612 0x43608682c5058e)) (q (w 0x163456081f90de9 0x434243825704a2 0x2c6a086c10d04ea 0x1f32092c10d09da) (w 0x116422a86d70cca 0x18a441587fb028b 0x3e43ad87f108c2 0x4343de84070d1a))) (q (q (w 0xb14092858909d2 0x7c40928a3904b2 0x95c1288016824b 0x5a086c125021a) (w 0x5e12882570586 0x1ef427489730289 0x4ec346836f0f56 0x1d6c277840d002e)) (q (w 0x5e08687f901f2 0x1941cb85230b9d 0xa9420683f91436 0x49612c84e880cb) (w 0x49451780650b41 0x30c3fc82a50482 0x5c07c875b0d66 0x164200bc10d09de)))))) (q (q (q (q (q (w 0x2982032c25104ae 0x4960b58169030a 0x12c00b85550e99 0x2df448b413b81f2) (w 0x11640f882e303a6 0x51408f8124828b 0x49613a8518823f 0x2dfa0a2c1f10b1a)) (q (w 0x20245718687033a 0x10dc12c81e908e6 0xc8c1e681850966 0x24d430e85eb08c2) (w 0x20ec2d787fd118e 0x15c0f882570b1a 0x43400b81450aa6 0x47c00b85550d8e))) (q (q (w 0x19409d810d1826 0x11544fb40578096 0x5c02b8555165a 0x96c452825b03b2) (w 0x5c5a5804a802f 0x280a02bc25b002f 0x21dc3fe80bd08ce 0x43411a8880821b)) (q (w 0x177c2f088a30af2 0x1a4208fc4170f22 0x4ee335869b03fe 0xaac08f8c210af1) (w 0x43445186d70d7e 0x105c2aa85df0bc2 0x1db4506876e823f 0x14c423b8b430a6a)))) (q (q (q (w 0x26d412f8b031452 0x16b4076860300ee 0x86c5dc8a75007a 0x3ec14a82a50e8a) (w 0x1afc08685a70cc2 0x1dcc394876b0ec2 0x3dc20b811f121e 0xf7c2aa87910aba)) (q (w 0x1364319876e81ef 0xc5408340fb89ae 0x19041d2838b0742 0x2952086c477130e) (w 0x47e19186bf06f6 0x185408883b907d1 0xa142eb859f028b 0x32c08f8533040e))) (q (q (w 0x2e9408fc1ad0e8a 0x67419189cf13a2 0x140c4608a1708ee 0x1e4426b80fb0eda) (w 0x1ca42aa877307be 0x3ee35f876b0aba 0xc8c35f819d023d 0x273c3b58ba5086e)) (q (w 0x1dcc23b89d10a06 0xf7c2ae87290aaa 0xc3c4b6411f8f22 0x12a419088150ec6) (w 0x1d1429e80cb061a 0x7540e98a67021a 0xc8c08f84cf0512 0x273c4e88ba5086e))))) (q (q (q (q (w 0xf7c3c8850308ee 0x157439485550ee6 0x43635f87610ed6 0x18fc31e882b0289) (w 0x20dc025411f897a 0x1d8a0d8c50b028b 0x10408f8327146e 0x1db44588a1f033a)) (q (w 0x47e2ae8729030a 0xa840a885cd029d 0x1574141828516fe 0xc4c21d414f8ab2) (w 0x7a40e581cd020e 0x151c3b7814f033a 0x1bc12f82550026 0x18410e88a100ce))) (q (q (w 0x1e44029804d0dca 0x1d843b585550ee6 0x19e2ae8729030a 0x1d8c62083270c71) (w 0x231c49a860100ce 0x44c2d785b110fa 0x1da441b870b023e 0x9f40658a6b0362)) (q (w 0x2ee2033c76d07be 0x95438a8ad30572 0x240a08fc76b04be 0x2ee406a819d160e) (w 0x53e3c8821b14ea 0x6c637482b515a1 0x984415823f0ced 0xae453a814f0c7e)))) (q (q (q (w 0x86c08f825f0362 0x4343b680670e8a 0x1a6c39486bf01f6 0x15543c8855d0ee6) (w 0x1e9a033c0f707be 0x2dfc5c6832306c2 0x11cc5dc819d097e 0x6242258027003e)) (q (w 0xf7c10d890302b2 0x1e4401e8a7501aa 0x1b4440082da81f7 0x214407863f01f6) (w 0x2d0c0ac81890896 0x3545818a291206 0x29d401e8bb9016a 0x5a41ef82b914ce))) (q (q (w 0x1e4410d816b02c6 0x3ec130813a81f7 0x112a07dc06701ee 0x31ac0c4827b0136) (w 0x3ec35987950572 0x5a43c880f70aaa 0x151c39e40fb82c6 0x17ec016410d86f2)) (q (w 0x16fc1f183e509b2 0xdcc1e083af045e 0x18a4333846106da 0x1cac2aa85590c2e) (w 0xb6206855d0e6e 0x1cd42aa810d0e81 0x912086c55d01f6 0x176a08fc72d008a))))))) (q (q (q (q (q (q (w 0x1e441918327086e 0x203c302811f06b6 0x5ac1dd8bfb027a 0x15743a085470d76) (w 0x1a5c08688e10aaa 0x3dc2ae80fb0d76 0x99c1ca40fb80ce 0x13f4251851b18f2)) (q (w 0x15543a086bb07be 0x4362ae87910e72 0x914470813d17f5 0xb462e8735008a) (w 0x43439e880f0c7e 0x1e4423984770e76 0x1ce42aa87410d76 0xe52016c55d0e5a))) (q (q (w 0x15543a086bb04de 0xb452687150aba 0x15543a0879107be 0x157434b855d0e72) (w 0x212c12f8c76805b 0x86c4ce893b0912 0x1acc0c48c6c821b 0x15c4086855517b6)) (q (w 0x238436b413b8f22 0x4ec2258bdb010a 0x1e442b8810d0aaa 0xb5c43086d68277) (w 0x53e2258bdb010a 0x6c60c989050269 0x29d44af8295029e 0xb408684830276)))) (q (q (q (w 0xf7c2aa879101f6 0xb603380f70ae2 0x1c9c1308bff11c1 0x1af42aa875b0aba) (w 0x2bd2033c067005a 0x142c5748005152a 0x1bc09540fb830a 0x43602a845910d6)) (q (w 0x2f72095c53b0cad 0x944376413b84b6 0x30bc5f485ae829f 0x105c28c84d704b2) (w 0x114c362858d0f5a 0x1e6c227879d0e96 0x15c22888d10d42 0x4ec2c68b8f0276))) (q (q (w 0x7c412b86ec83e3 0x4ec02b845104a2 0x7ec0fe814e83e3 0x4ec02b845103e2) (w 0x53c0228056829f 0x250c07c40578276 0x15e12d80570276 0x9e01480270895)) (q (w 0x280207cc0210551 0x22d209dc68b038a 0x257c0e281b11752 0x53e11c81930436) (w 0x1b243488c1b0db1 0x177c2f087fd0226 0x44c60d85ae8363 0x1afc34d87670eea))))) (q (q (q (q (w 0x25ea0d8c1b105ae 0x7c60aa815905e6 0x25ea0fccbb91402 0x1a2c039813b0996) (w 0x53c53a413b801a 0x26d20a7c21b049e 0x4ec127814f0926 0x124c2c7413b8436)) (q (w 0x28720fec21b049e 0x2e5436242098436 0x1e743b187ad0d42 0x38c07485090576) (w 0x54c5d8803d01b2 0x163c09d80570412 0xbcc1278193029e 0x122429a897b06f6))) (q (q (w 0x86c0fe852f047a 0x1ff42ef891881b3 0x1d8c36281fd8222 0x86c15c87e5016a) (w 0x142402b81690576 0x27c24a4209810a 0x1f9410480e301ca 0x15c0b482bb0572)) (q (w 0xafa104c13b0436 0x82428486ed04be 0x8262c780d90472 0x1b1433e822b0f35) (w 0x26c04f85090ec6 0x29d401e80b503f2 0x15c2c780d90412 0x8261b7847481b3)))) (q (q (q (w 0x2bc2108c1f718d1 0x8be52384f502d2 0x204a028c0510259 0x8d65cb840108ae) (w 0x1fa211fc4871605 0x14ec296425796b6 0xa1622b85a484b3 0x1972150c45910d5)) (q (w 0xf40fc42a9835a 0x14622c805083f3 0xc2a161c50b1445 0x5dc19e42df8906) (w 0x6ae1ed81aa82ef 0x2922184cbf109ed 0x72c112430b8836 0x8be11784f2844b))) (q (q (w 0x47a187c50116f5 0x17f43e0411f8e72 0x6ae15481aa862b 0x262a19ec4fb177d) (w 0xcc45cb43619352 0xaec15b8ba88663 0xe560748c4e8717 0x2f721cbc38b0b0d)) (q (w 0x2ec43f4017802e 0x113c5ee43b993fa 0x4e445743bb802e 0x2a3c35e43cd802e) (w 0x4fc2a286a287b7 0x25ec45643f99502 0x244c05f84770bc6 0x280c1f3837b0646)))))) (q (q (q (q (q (w 0x1c4c20b80bd13d2 0x21f446388a3112a 0x15c4fb83f90b5e 0x16341e6813f0776) (w 0x48a200c01717ba 0xe0462a4123811a 0x105420985f28813 0x12e40e0820e88cf)) (q (w 0xa8c16289988383 0x26b423282510b12 0x83e3da87b909be 0xa8e05e84671891) (w 0x24c412888eb0b11 0xdc425a858d0fe2 0x100400b846500ae 0xdc402b425197ba))) (q (q (w 0x119c2aa820e88cf 0x83e200801704a2 0x24d40a881c11719 0xa8c2d7862f0c86) (w 0x1a8c3db83f9064e 0x15543bd87af0f66 0xf3409f83bb00ae 0x83c00b84010ae2)) (q (w 0x1ac20e0c50f0a3e 0x9462d7896d076a 0x1fac05e8a81064e 0xa8e35987cd0f7a) (w 0x122a1fcc3710261 0x7041fc42c18582 0x4fc1e6820f0546 0x2fc02b83bb002e)))) (q (q (q (w 0xb8c0e98b44802f 0x5e032801703f6 0x19615988a910b1 0x7065b98b75001d) (w 0x5e02b801707f1 0x1e4202bc58d0381 0x96c00b41c1963a 0x64c293824e802f)) (q (w 0x197a0dfc58d037e 0x129c16141fb90de 0x2a72107cb3900ae 0x6ac58086131816) (w 0x83c02b84b30352 0x13e402f41ab88ee 0x28b44908290841f 0xcc084425b8b1a))) (q (q (w 0x1d72019c0f501de 0x1b643f687cf106e 0xb0c0cc899e81df 0xaec4b3858881eb) (w 0xa8e0658b8a8333 0x13320d4c1a90c25 0xb0e2c6835706a6 0x7ba1a9cbed184d)) (q (w 0x29521abca1f034e 0x1f3c3ae87ed064e 0xd5a1ddc7ad0db2 0x7cc18743578b1a) (w 0x1c0068058861f 0x100605e8696879b 0x9ea233c6b90f9d 0x74c32f448b802e))))) (q (q (q (q (w 0x125645f83490516 0x12661a481d30515 0x53a259c58d0a29 0x1c9a25dc085016a) (w 0x1aec399873b106e 0x13be20687ac8997 0x58c2c68adb167d 0x290c45c41f583ea)) (q (w 0x13ce10a823d0472 0x236c34c82ab0eb9 0x13de2a18b5889eb 0x1e72019c0330205) (w 0x8fc26a410389de 0xd3c02f44d5899a 0x11bc2c68471099a 0x29c00b802e899b))) (q (q (w 0x13be29f8b36814f 0x1d442f44f989aa 0xa6c14044fb80ee 0x6ec5dc42818d22) (w 0x6745c64501807a 0x5441be862a8a1f 0x1b241938c5d07c6 0x21dc3348ab3085a)) (q (w 0x283433386610bd2 0x232c2b786d90a6a 0x147c36686c10952 0xdf600b8bd1080e) (w 0xdec05a821b0e41 0x27842d1865b0d7a 0x1a4419384d90556 0x221c21d86c90db2)))) (q (q (q (w 0x101c36186cf1292 0xdf228ac0170d7e 0xdf65e8851507aa 0x1b2436c80f70d21) (w 0xc4c4a488870876 0x22bc00b837d0d8a 0x1b0c36786c71132 0x97c566437d8da6)) (q (w 0x2d3c1be82550a8e 0x1c4228ac899115e 0x73c0e04523980e 0x8ac36441c18396) (w 0xc4c3cd422b8ece 0xc8c5db87b716ae 0xb6c2ef887707ce 0x2d401780170eca))) (q (q (w 0x29c3d788870522 0x70c0b581c10efa 0x73c0e5842b080e 0x2e0c146452f9496) (w 0x151615b82150f8e 0x24fc56c81c102e9 0x2d412e814f0f86 0x454089808516da)) (q (w 0x10e4220858d06a6 0x1f143d784530d92 0x1d9a0bac44f0f02 0x5d43fe85df05b6) (w 0x11443ce83710f92 0x8ec0594175889e 0x67463184d08383 0xa0c10383230daa)))))))) (q (q (q (q (q (q (q (w 0xf9c1bd8381188e 0x1a54061829b0502 0x101c34886bd0d7e 0x442140c8770ba2) (w 0x2fe419483250706 0x1a8434c854118a6 0x114422986a90d26 0x1ff42208407089e)) (q (w 0x23e2192c0a710ee 0x14bc0e581c31772 0xca60cb84488387 0x194a1c1ca011171) (w 0x1d942ac8771163a 0x1c603888e487cf 0x59c0b58bf10409 0x1cfc19e82008a83))) (q (q (w 0x2a4c62487490f16 0xbd417887610ef2 0x166c0ba4201817a 0x28c219ec045128a) (w 0x101c2288763147a 0x166c2a5c8870882 0x113c2288201067a 0x15040ba843d080e)) (q (w 0x2140e042018b1a 0xc9408a81c30652 0x119422787fd0f22 0x1a8c229817508c6) (w 0x56c220858d0a82 0x56e22082010d36 0x1a4435e828112dd 0x89413941c38d7e)))) (q (q (q (w 0x65c118824b159a 0x8060cb8bc10706 0x7044ae8a2914d1 0x70c0cb8bc10402) (w 0x16342a0815b0d8e 0x1104227845108a6 0x5d423184650872 0x7062298b3c82b7)) (q (w 0x9ca100c5310f21 0x114450852310be 0x64c25281c90a32 0x2b42c681ed03d6) (w 0x8ec220808300da 0x28c2056c8a90872 0x77c16d819d09a2 0x101c2c68519008a))) (q (q (w 0x15ec10042738882 0x1ff42e385df04e6 0x110422783530b62 0x89c0564201814e) (w 0x25f4100804b03d6 0x8ec041806d001a 0x110422784510b1a 0x2512041c1750872)) (q (w 0x1d843b587630a96 0x2cc04288e1015b 0x10e422880710106 0x11040ba846308ca) (w 0x2b2038c1c102b6 0x53c34b408388a2 0x21404a80b50f22 0x2a0408a81130d46))))) (q (q (q (q (w 0x20c16d85df0ffa 0x5d40e080710882 0x974469800e80e3 0x2cf2041c25304c2) (w 0x73c0e583e711c2 0xe4126808303d2 0x21400f80a500b2 0x1c402e83cd12ba)) (q (w 0x10e422084510b1a 0xe6229846308ca 0x1c605e8bf90d31 0x1104355869f110d) (w 0x2b600b8c088107 0x1c43a740398072 0x14bc4ac415b97d6 0x5c0b482c505c6))) (q (q (w 0x70600b889882eb 0x5c04784071375 0x7ae22980390382 0xbc0f58381083d) (w 0x5c33d41eb802e 0x89e00b88ec8403 0x5c16f86070e29 0x119401c81750402)) (q (w 0x1c40f5424d889e 0x5c1358959089a 0xe40e08201044e 0x110421c843d08ca) (w 0x7ae1268453089e 0x1944ca84090dc5 0x804113824d03d6 0xbc04781750382)))) (q (q (q (w 0x101c2278453002e 0xb62032c03908ca 0xf941c0877111ba 0x16bc3fe88c70bbe) (w 0x101c05380710dd6 0x113c220845300ca 0x14bc0eb806880e3 0x1bc415d80bf0a8e)) (q (w 0x11440388791005e 0x18441bf4069889e 0x1eec33f80bd0112 0x1a8c3d986ef0f36) (w 0x110401c840708a2 0x114c5a7879100d2 0x28aa034c44f076e 0x97c01740719502))) (q (q (w 0x1a60348791017e 0x21020bac4530a29 0xbd4179897b083a 0x118c53f827a8383) (w 0xe403281c1110e 0x1a416f844f0872 0x12c5eb8b528383 0x13b428c81f303af)) (q (w 0xb7c38a858d0452 0x5d40ad80a700d2 0x70422784530882 0x22b44cb87ea83d7) (w 0x29c2aa89f71866 0x14ec5cf8c5e8403 0x7ac02282011196 0xb7c01c8463080e)))))) (q (q (q (q (q (w 0x113c0ba81c100d2 0x139c23b84cc8383 0x118c23284510382 0x113c03482df0e2a) (w 0x113c10080448383 0x12c40fb81d683d7 0x7ac259857b173e 0x10f421c84070b1a)) (q (w 0x70403482df0072 0x11040ba815b014e 0x25c20bac44f08a6 0x1cc22541d78a76) (w 0x2104607817f071e 0x75c0ba8439089e 0x7ae23180690382 0x14041c18179049d))) (q (q (w 0x7ac2bf88410436 0x1104227845302ea 0x1a40e081d702c6 0x5fc46f417588c6) (w 0x704034858d0df2 0x7040eb884102ea 0x1512034c46300d2 0x208c1ce41758a86)) (q (w 0x12d4034816d09be 0x7063c8802e82f3 0x113c034817902ea 0x7de12a80be83d7) (w 0x113c0bc817503d6 0x7dc0e0417580d2 0x165c374417980d2 0x5d40bc8543042a)))) (q (q (q (w 0x1a40b68169056e 0x70c10082be82eb 0x1a020e1c0a7080e 0x70e05381c30456) (w 0x8a40e1815b115d 0x194228858d0f8e 0x5d4220803908a6 0x1a411c844f00d2)) (q (w 0x1a42a18b9f0df2 0x1963c880a68073 0x29a01cc03902f1 0x8e410540698ab2) (w 0x2c41a4849902eb 0x2c62aa88970ee6 0xd2424c825f02e9 0x1a8414d876282f3))) (q (q (w 0x7ae0d087a48387 0xb340e281d31181 0x310a0e9c065182e 0x29c4fb88ad0aaa) (w 0x7a40c2884083ef 0x12640e281f70096 0xe42c682cd129e 0x8e40e98065089e)) (q (w 0x22b437380b083a7 0xd4c3fe85df0e26 0xd240538893089e 0x74e032803903a6) (w 0x22ba100c5550f29 0x224c3c8889902f2 0x74c0bcc0a70072 0x114c0bc41d388a6))))) (q (q (q (q (w 0x74c00b865482f3 0x12c2ae84ca844f 0x113c053847703ea 0x1c5400b85d508a6) (w 0x224c22782271312 0x7d601c81d30582 0x89e05384511465 0x7d405380171175)) (q (w 0xb1c4ac41d383a6 0x1c0c05341f5802e 0xd240fa417982f2 0xe427b82c7027e) (w 0x1fac48e88c883eb 0x8a626b8a5d04ea 0x12e4582847301e9 0x1fac0de8327097a))) (q (q (w 0x5fc0df80c706ca 0x27dc3ca82290e2a 0xd2426b8841057e 0x13dc44985890b0e) (w 0x177c48c80a70aaa 0x5e42d787fd126a 0x7d4058845308a2 0x224c053806503a6)) (q (w 0x82a063c44f0072 0x19cc346825f0932 0x29c4498555018e 0x74c032803909ee) (w 0x161c2b5847080cb 0x31e01c82c7027e 0x196053855d00c9 0x4c2a6807f0065)))) (q (q (q (w 0x98c13485870e2a 0x114c1de82c7018e 0x4f401c8893089e 0x2a32009c1d300ca) (w 0x1fc0198109001a 0x28d2019c54d060e 0x74c032813d0072 0x4146018938818f)) (q (w 0x224c227844503aa 0x74c032813d08a6 0x210207ac0390b12 0x4f423880af037e) (w 0x19409e8a350b0e 0x3d438a81d30072 0x4f42c485870066 0xe444981d300ca))) (q (q (w 0x1c9a019c453089e 0x1d14431809504ba 0x218c12e8b6c815f 0x27b405840f58ece) (w 0x29c05780f50196 0x224c227804516be 0x4c03284530072 0x12cc27583d08027)) (q (w 0x4f401c889308e2 0x80400981d300ca 0xe4449844f0e2a 0xcc1658295014e) (w 0x4e053879103a6 0x5a4164807d018d 0x4a019c1d300ca 0x4f401c803314a6))))))) (q (q (w 0xa32009c1d300ca 0x11240fd8135110a 0x1c42019c27d1126 0xbc02280658aba) (w 0x2944019825f0fde 0x4c01c844f08a6 0x1df2057c0bf00fb 0x2c43b240c78402)) (q (w 0x207c04282d28163 0x21044fb821b017a 0x224c05888af0e26 0xaf414a80af00fa) (w 0x113c01c82b70066 0x3d622980130566 0x5fc09ac19b0935 0x2f3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4427691501835755372583),(1,1012654900665982928595003195398),(4,1026919682631073927),(7,1026919682631073931),(9,139103322235066),(11,1581239),(12,8265145753304180457519),(14,123160269013145),(19,1094484123408851079),(22,7084391984304594051159),(23,1491030),(25,626464158842103911938839085214),(28,139103322235101),(30,1094478076094898315),(31,73450914538247790918066351),(34,131956496654414),(35,37222846517228019213326998165016215700),(37,1425454),(40,932332544376094855),(43,71032620132114319019442344),(46,113261375897743),(47,71939794188743398680805580),(50,131953609859151),(51,7084261361771176714298),(52,1523827),(53,8966189605740598313094),(56,1288115265536221215),(62,1139547610023714988),(64,1103480874954039442),(65,1139534415615557660),(69,2398346975798534291481),(71,100066162573335),(72,626472622208523650349258932396),(81,68009198616277896521695366),(83,1523798),(84,703177750891737809656326856727),(85,396352503014408212),(86,1581209),(87,1139543761733017772),(88,9335147001365575237696),(91,123615100178952994481725446),(92,1012654900665982928595003260938),(95,2031858),(96,74962440810697946293829812),(98,136901479989334),(99,2031811),(102,8191178615430451536019),(103,8191075032089131860107),(108,1094496767792570446),(109,409863304245633055),(117,878304192523108507),(119,76170960693835118029013039),(120,76171514118675878886400139),(121,981886983818403975),(122,1139534415749685420),(123,7084261361771176714269),(124,1094477526070321287),(125,8338856165106819391661),(127,131953610063959),(129,9298140911124588765262),(134,932341340871843987),(142,1099011914909606109),(143,616566683415150830923192844342),(145,309517351944719038070713983001),(146,72846562286363827552772269),(149,76473745663680669208248497),(151,113261912268887),(152,16644964464),(154,130855172645030),(155,136904298455193),(157,1094506113641406611),(162,783685165141942303),(165,136904567423159),(166,1324087979945549830),(167,1094477526070411414),(168,23757471843),(169,873790146729820294),(170,873792345753075846),(171,873796743799586950),(172,124804368777350),(173,8043618172539943247899),(174,614076899472173896322188918918),(175,68916852234211894783967389),(176,873797843311214726),(183,71939499000294825014952104),(185,1139534414541709485),(186,76473745663674069118451880),(187,8191345281055680200843),(188,130855172759721),(192,8966117539901095518355),(197,8781668101465398689926),(204,1139531664554606765),(212,601709891712826927919658279050),(213,5030639291597327092066838312771752),(216,5111768924872855162097508347772954),(219,1058448728715944075),(220,837765199746654346),(221,1053937981860438154),(224,1982646),(225,7600923335263932358715),(235,1139547611231617193),(237,9335142493366559137965),(241,11585037196439035723823),(243,15973605535),(245,8634004010904221769771),(248,73449143448125039587704966),(251,9150639022731992358943),(252,8965964399369407094918),(254,851216065781514262),(255,47833118138393),(257,1058442130840871051),(260,1139547611097399393),(261,76473745663674068514472104),(262,7600878276727670267955),(263,5111761503278835184085114667237548),(264,16174669993),(268,1080966727188471920),(271,9003105611335123452051),(272,837769598330101906),(273,157788307726395),(274,9335174000420800831661),(275,1013432524188598350),(279,73148867591322213893497014),(281,1094498969231777973),(282,544759813427459538689281114246),(287,130304208887976),(290,75264044999740252650471581),(296,86743785256627661680402458),(299,896341132625372885811989012527),(300,1139547611231699154),(301,581900131001166710606501732522),(314,1067475719515660461),(316,136351657074840),(322,990912328102273183),(323,1139547611231772854),(324,1071985919098724522),(325,1139547611231781084),(331,1013416029702013070),(332,75264192533143952200892568),(335,83017490464799),(336,932341340871843994),(337,104576031409769848825667615),(339,123617277192009961460531234),(340,1085496717980688557),(342,8929296110446420877447),(344,1071984268556034183),(351,16644685902),(353,1058470172212961421),(361,292766963208503318),(368,9298140900131283918875),(381,1805998431794724930),(382,76171182131326297667141807),(388,9298244511517399384285),(389,1071984269831381198),(391,8892384588107135426726),(393,136904298848457),(394,38884462676264131148999612585073926191),(396,113263121064070),(399,16108036313),(400,136904365957321),(405,71939757254709658328088714),(406,136355683876942),(407,1982578),(408,8302025745497736192154),(411,8191345281055344517259),(412,15772426447),(413,562985691508891674),(417,981897982156300426),(418,1053955576194228362),(419,71939720343215909902057670),(420,1139547611231649980),(422,109411771653779054783848495),(424,131947905597519),(425,1288149352678916127),(427,70730388533078430749868174),(431,1818831),(432,9187564047074605080782),(433,76473561164692741804105885),(434,86871620378763),(435,1794255),(436,7637740263871517638790),(446,8966198607443301482526),(449,65893393987040002270527639),(450,76473561169208987493032109),(451,12470512451469814947858),(453,1139535512979595432),(455,119860996235410),(456,131955221250102),(457,1071980970021150855),(458,986391134678147211),(459,9335151504415446753448),(465,1116994972370542650),(468,133605831155925),(470,623994324130726197704858771626),(476,270248416054075421),(477,623992510003987374281667346514),(482,9335174031210683146397),(486,113260302065807),(489,9187505488733100589209),(491,9187505493132019597506),(493,56220880269655137436688414),(496,1071984267952054407),(502,76473450425691949281681563),(504,14832787611),(505,66800641758581733673123996),(506,16711983320),(508,16644964431),(509,114852565058373786924490781),(510,6369256027706776000641441565368346),(512,6715317454403549782043),(513,986403777450582091),(517,16107962454),(520,8781523983528879317165),(524,199568541573167),(525,15973810371),(526,9335174031210079535316),(532,1058469622188753101),(535,9335079443522806939842),(536,8412710713539151020189),(537,16107962574),(538,72846562340434513287987376),(539,133606435012781),(541,8412728729037172129949),(543,1022417731935420554),(547,131955221332032),(549,1094477526070509718),(563,9298212975317508284491),(570,1139547611097399374),(572,16242262243),(573,80273610948675),(576,36272091640008665385680948),(581,1116993324982796440),(586,626472924476817994562544238760),(588,1139547611231649965),(590,1071980969417171119),(592,197920146923559),(594,1026919682631073959),(599,76472970648196653763518603),(603,113811198918791),(605,1094477526069370903),(608,1080977170870575134),(609,113262180835386),(610,76473229064756467697295516),(617,8855446074957014769753),(618,8781708649256550039720),(621,33853944816845430664478764),(622,16644685921),(624,123155503849561),(626,9298276025712023183453),(628,136354475475033),(631,1121529913650462901),(632,1982659),(633,8966099507358094049436),(634,1135009371148263485),(635,1139544311152943261),(636,75264598460616408066244776),(637,1139547611231117459),(639,1094475325906346131),(640,73450877464594764998754476),(647,13356212883732445225039),(651,8892402627795620307104),(654,139104932995265),(656,842259452384034902),(661,9187573052623585460403),(668,13724918087124272185396),(675,16712081581),(676,9335174029561348718773),(679,9298280542513911234761),(680,1135043461982617780),(683,136355549462640),(687,1801505829296980022),(689,562999985562935327),(694,481920898283561007),(697,131954281717937),(702,4612208489316584456252),(704,8265006121920630620221),(712,136351522848936),(713,53332488683585),(714,14942159955973048975366),(716,4612208495364301086808),(718,176479200444520),(719,3514655),(724,3416349),(725,122606217510990),(729,131956362403937),(730,74055488128498653820403854),(731,9335061411529963667552),(732,8892199938323725557814),(733,123709756276893),(734,8228090126223656927371),(735,1787984033285242946),(737,1017936124822610099),(739,3481903),(741,3547439),(744,3383611),(745,136352328163480),(748,41875550224940676663520618621694238746),(749,15704965226),(750,711649014735487006),(756,3547457),(758,1117015317832204385),(759,3285347),(760,3285357),(761,1824012830304206914),(762,8633913996085943459883),(763,1837523629186318402),(764,73450914385105060206190726),(767,3383631),(774,8412584595705812050080),(775,13356005721448725102666),(778,3514715),(781,1080944184179867760),(785,626471110792823555704424341674),(786,3514721),(787,29058670652),(790,986376289995956366),(792,123159866613912),(795,4169450608248966889514),(800,1099011914909565140),(802,8855419042361449373723),(804,508966138500472874),(805,264948790484262719457119920175),(807,76473745654672369502593229),(809,136352327458880),(810,139104664576182),(814,1085496717980573866),(815,1026919683100868776),(820,3383659),(823,810742502202212376),(824,199566662647878),(834,626472924403008482675168485530),(859,1139544311153205436),(878,74962367014719950161510598),(880,819754099772031030),(882,864771402066083904),(883,175926223003677),(884,8633923006042299809964),(888,98967590600790),(889,1017936123614609543),(891,1008905284121591904),(894,8633918497494601515146),(895,70730351788226114403811475),(898,1135006073687965820),(899,113261912268854),(900,614084152805609036579018039327),(903,66498779342142890883367052),(906,8966144560396730990760),(907,113261912399926),(908,1121529913046376658),(909,563003285641371677),(910,1139513522008613021),(911,1080963972637253686),(913,1094503917638238408),(914,133606435012778),(920,4362330138),(938,10552591572333919191146),(940,8265145761001031032979),(963,133605831188693),(967,80273610948723),(968,1982551),(980,16242032718),(997,12885844032),(1007,136905372745894),(1008,136905372844201),(1010,76169411027718040785748122),(1015,136905372721321),(1018,138554572243041),(1019,139104597278901),(1022,3383583),(1023,2629919),(1025,1080987066072694873),(1026,4362461226),(1027,157784281145373),(1029,1288079525166702614),(1030,86447346669393529881427990),(1031,3547201),(1032,2351169),(1034,133606435258566),(1035,3383599),(1036,190771374579741),(1037,23689682966),(1038,131951999328286),(1039,100617260703894),(1040,123709555335328),(1042,74962256325244460224544966),(1043,132507124498601),(1044,1135029716341719137),(1045,3547423),(1047,14020088505352482938909),(1048,927825092632322126),(1049,103366643761179),(1050,8855419025868775497821),(1052,8855301932278463569979),(1053,157236270161951),(1054,4464548965583463874585),(1055,16644489303),(1056,2031798),(1057,166033436925999),(1058,11142887365099633491998),(1059,8965991420966902775942),(1060,175930249584699),(1063,102266796662930),(1064,139104596893867),(1065,292766965087682586),(1066,73450582451797574131359899),(1067,133603750527158),(1069,1139544311153000630),(1070,127558516924591),(1071,1139547611231568050),(1073,35738154688534),(1074,16644243480),(1075,1013431975439237273),(1076,8929228548202384556097),(1080,106697038655912803757285450),(1081,4612194984015327404092),(1082,707150362641645626),(1083,3383643),(1084,3579082731499056414794),(1086,3416379),(1087,1292566082363932698),(1088,8855491084563197567006),(1089,1134987379708313724),(1091,9335079445721964413122),(1092,1139531664957218976),(1093,1071957328440713386),(1094,4362461222),(1095,122060556427459),(1096,94012606742575),(1097,16980418780),(1098,16913465468),(1099,12886392896),(1100,12215107614),(1101,128656685801578),(1103,16912924796),(1104,100617260753046),(1105,3416445),(1106,16644833376),(1108,16980418748),(1109,15973752991),(1110,16644522042),(1111,16644292638),(1112,100617059385486),(1113,589318098538910365829125480582),(1115,16309330098),(1119,1139547611231699122),(1120,133606502391978),(1121,35738154819622),(1122,15973753039),(1123,3416411),(1125,1139547611231748312),(1126,355825057190371350),(1130,25841342078998),(1131,127556637876399),(1132,8634085116382599127127),(1135,15973507238),(1136,4362330134),(1137,68917073752784910211891357),(1139,138555110088899),(1142,14631223386),(1143,3481969),(1144,4612122900030191558685),(1145,1135030266030686301),(1146,122059683381383),(1147,94905289007684416478355482),(1149,16175169768),(1150,42041663159608489037454554040161132748),(1151,14056981996249688064074),(1153,1094498968896159890),(1154,12550840474),(1155,1004388484850630684),(1157,104576031414278396255133725),(1158,1360145915297783846),(1159,175930249584669),(1160,35738154819626),(1162,15034073174),(1163,16107815009),(1164,21476384833),(1165,8265136746105329164440),(1167,932341341542989959),(1168,1071985919098314891),(1169,9150638968849547518027),(1170,1071985919098216587),(1171,131951865110556),(1172,123157516910679),(1173,123152886317135),(1178,3416427),(1179,122060489121946),(1181,133605831123122),(1182,1139544860908855483),(1186,131954280882240),(1187,3579078226246335963158),(1188,8412728729038447247554),(1189,7084252354570109820987),(1191,7084401006900703273116),(1192,102816485294234),(1194,1080947480969617497),(1195,19260629034),(1196,74960522106096258303393944),(1197,131956025802831),(1198,65289816399338940839149714),(1199,1094477526070542490),(1200,869297544030929050),(1203,1139541010403442861),(1204,1292583126337929242),(1205,47833118335007),(1206,355825057190371354),(1208,136905573990569),(1210,1103507265045233832),(1211,999919527894032538),(1212,1288077324264357913),(1213,1094498968359362743),(1214,995415378242396298),(1215,173177041051677),(1216,76473745663678469447049394),(1217,4611978784842115702810),(1219,134156727967954),(1220,139104597278893),(1222,1071984269831291080),(1223,986391685037965471),(1224,136905372844208),(1229,1139539910891774106),(1230,1099011914909311159),(1231,96768768688297),(1232,133606435135701),(1233,563009333223759931),(1234,102815746965565),(1235,8966176068551893532811),(1236,16712081603),(1238,16175161566),(1239,1071953480082833547),(1240,119861331779730),(1241,1053965468308422745),(1242,133605830647955),(1243,1071978770998050951),(1245,3394610782210705539094),(1246,1053937981860438159),(1247,103915324973103),(1248,1288077325875011610),(1249,9187564047074604990664),(1250,1925342),(1251,15168430249),(1252,136905171419305),(1254,9187563984943204278331),(1256,1121529913046130869),(1257,13892837511),(1258,123709823869144),(1259,123709823844559),(1260,5132066196407620016681475903127746),(1262,1418702609883824188),(1263,43435205845018),(1265,1094477525197996179),(1266,1022417731398590602),(1267,1139543211641364653),(1268,104576695564619044209549341),(1270,35738154688538),(1272,1974494),(1273,1121528811319820456),(1274,1032515441575152628765896966170),(1275,16644784218),(1276,9298253519816232632522),(1278,157234122448925),(1279,702645111263797276),(1282,7383693401798483610300883088785451),(1283,9335079443521531822237),(1284,8043735295270669844679),(1285,35737819275295),(1287,9298239962829606625341),(1288,1080950778497720350),(1289,76171477315286115313942738),(1290,1071980969618497715),(1291,133606502392010),(1295,71939720181062681064751242),(1296,8855419025868774957083),(1298,130857051955366),(1299,1139516821147566234),(1300,1026919682966642856),(1302,71032730835103358228185226),(1303,1585335794821431325),(1305,113261912186958),(1309,138554640253129),(1311,8781695138456325701800),(1312,8929061901822569136274),(1314,3579082731498989117471),(1319,1139539913106481325),(1322,409872651033993247),(1323,102266795909178),(1324,842273747780214938),(1325,1139540462862180509),(1327,557140121030885110659537952794),(1329,3579078225698459213853),(1331,8966176069101918019757),(1332,103366643761299),(1333,4612122917624860860447),(1334,1094498968963309715),(1335,133606435135689),(1336,98967590600819),(1337,2891841),(1338,1094478076094898330),(1339,1121529911972421813),(1340,1022419931495760042),(1341,74962367014719950161551558),(1342,65893320177501174644793375),(1344,157236269932573),(1345,131956429013022),(1347,8966135548799832473746),(1348,71939720181062681064857742),(1349,626456299680560257235109888134),(1352,1071976021816295590),(1353,35738087579677),(1354,130857051480199),(1357,1121520017172856985),(1361,9335174031210079281335),(1362,1121528814340243657),(1363,131955220553814),(1364,7600896314770914394139),(1365,8855274911783164182555),(1366,15033172023),(1367,123158188138560),(1368,11806627861685533679646),(1370,9187577560622870315190),(1371,123159128227927),(1374,986391134678106271),(1375,96768768688270),(1378,1080977172481187894),(1379,71938244450550581296488621),(1380,68917073752778312739192985),(1381,113260301787166),(1382,810742502202261534),(1383,131955221053470),(1384,864790096045736000),(1386,113262583488576),(1387,824256600088977543),(1390,72844938756707060769087634),(1391,123158187860032),(1392,1085498363892572331),(1394,123159128309824),(1395,102816283992218),(1396,1071980969953902726),(1397,1094505567106941094),(1401,121510666330258),(1402,71937949244090909535092874),(1403,16108003425),(1404,7158160953350030549130),(1407,16644571200),(1412,8264857502583775559738),(1413,1013397337601654926),(1414,1080983771161567322),(1415,563013731270271005),(1416,70730351788228314701971594),(1417,138553499172988),(1418,927825093706129432),(1419,1053939631262097546),(1422,1139547611231781052),(1423,123155503783960),(1424,9335151511563211866284),(1425,113259899002904),(1426,123159127982104),(1429,131957099675727),(1431,75264044999740252650741917),(1433,1013432525933666450),(1434,1071953480082710663),(1437,1067475718978773158),(1440,16241623068),(1446,10604142622),(1448,8043708243427744768027),(1450,8634058098081557733406),(1451,12765628834750780792858),(1453,13355929156955920621615),(1454,8043708269824413597895),(1455,131951999180830),(1456,129203220398110),(1457,16107814998),(1459,1818799),(1460,8191106557836413485191),(1461,7158178974346951868550),(1462,981884780364947479),(1463,122609438769182),(1466,1071985919300157646),(1472,15973703839),(1474,71335294344913888814252206),(1475,122601586933790),(1476,15033327712),(1478,13355924648408021327914),(1480,15101288623),(1481,8043492070650799120522),(1483,1013430877135913114),(1484,8265136729060818509976),(1485,391839008923312153),(1487,16376553667),(1488,1017936125158015119),(1489,708177872841491411419981119575),(1492,124806650757288),(1494,8412557571359201657000),(1495,16644685937),(1497,15101190319),(1498,68915671624569631903293594),(1500,1094478076094898346),(1501,123155906158622),(1506,76473745663681218024734920),(1507,123314123386405014953541657),(1509,71939498824640145560748174),(1510,76171182144862937689759914),(1511,2213875024314985824278),(1512,133601266843678),(1513,86869069873182),(1514,1843407),(1516,136904432951468),(1517,136904432869548),(1520,846779546028318867),(1521,8781677113062565707944),(1522,1053925883809448025),(1523,86447051377357769156001904),(1529,8265123242997524987979),(1530,73450656261288018413158559),(1531,1585335794821455960),(1535,837756402310529047),(1538,8191075032088930541703),(1543,1099011913835569335),(1544,562985691508891670),(1546,157240766677018),(1548,8855491099955487432747),(1549,1032515441575152628214060523546),(1550,1134992874514653270),(1553,11585118260681968443421),(1554,24361050172),(1556,98967590600759),(1557,16107069552),(1558,122610244132950),(1560,1139534415682609309),(1562,708163969013848120577982390350),(1564,10552240255272455757852),(1565,9298239962829606887517),(1566,1134990677303369817),(1567,981871590654828571),(1570,4543804502870635771214118203359380),(1572,3948017612972643049498),(1573,28723126332),(1574,8633918499143869104266),(1576,11207712815),(1578,3394610782212584628246),(1579,1135039055814991951),(1580,1121529914053034165),(1581,896306371543924372040243961903),(1582,109412398870107956041179215),(1583,76473745618638075261067458),(1587,73450656103665879947215002),(1589,73449401725068868234485894),(1590,1022419930287661190),(1592,8412557569709195894923),(1593,7342856270845887489854323978526750),(1594,5132063721736688653471193010454680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576518 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2545b684010225 0x2c20cdc02f022a 0x2c601c80af1126 0x5c0dec07d1081) (w 0x86c1c1881e837f 0x74c4ab819a83a7 0x66e229844f17a2 0x205424b80290bf1)) (q (w 0x1634324849f0836 0x7544b5873c83ab 0x66c2638bd1005e 0x137c0ce81b30096) (w 0xcc0df80b1096a 0x161c229844f0a86 0x2bc07a858909ae 0x29d2058c0390026))) (q (q (w 0x66c058821b10aa 0x6740d984c70096 0x2bc2c385430066 0x12d4229844f0026) (w 0x2c601c80f50b12 0x66e146852704b5 0x4c22784510162 0x2bc01c80f50b0e)) (q (w 0x31ac0cb8b348163 0x86c40f850103a6 0xcc05880c7037a 0x2bc07a85870a86) (w 0x113c229858d00fa 0x76a019c0130072 0x4c01981990436 0x216c117407d8072)))) (q (q (q (w 0x162452789e702e6 0x4c01980390576 0x1f423c85c2815f 0x293c0cc80af0436) (w 0x4e01c80130066 0x5ac23584f107ad 0x4c060801302e6 0xd7a019c98902d2)) (q (w 0x4c4e240398026 0x2be2ac879a80fb 0x2d4292850f0521 0x21dc3348b5707c6) (w 0x1edc16d83270bbe 0x101c15d87910eca 0x5c01c807d0f52 0x10ac4ad832f0066))) (q (q (w 0x27c401980390f52 0x26c58540338026 0x110421585d301da 0x7c42c48b1d01f2) (w 0xf453a813b0392 0xaec019858f1772 0x19b2019c0170026 0x2ee201cc6d70792)) (q (w 0x1fda058c1d1038e 0x147c2a740c1847a 0xa4410a860c818f 0x90c39a40f5851e) (w 0x171c00b8c2303c2 0x16bc2d8876910fa 0x1a9c36589fd1526 0x28bc3f941998fb6))))) (q (q (q (q (w 0x27f43fe83790c3a 0x6f60cc8927103a 0x1e341cc837509b5 0xde44178577033e) (w 0xa9421088f70506 0x16bc451887d0176 0x249c40e87f513fa 0x5d20ccc199037a)) (q (w 0x5d61a481d707ea 0x1ada0cfc4771369 0x277414141bd8886 0x71e2a98772837f) (w 0x5d20e8c50315d5 0x29bc18641758932 0x301431641d39342 0xac20eac0d308ae))) (q (q (w 0x6402541db8a12 0xac029835f17aa 0x7d618b8189002e 0x128c3b78451155d) (w 0x5c2aa877303b6 0x1d940fa801f11ea 0xfa20fac0170dca 0x14241c941fb8196)) (q (w 0x8e418380468403 0xe3c1d083a509e6 0x2b5c5d984591796 0xd6406c821b181e) (w 0x694029850d002e 0x14342da8183123e 0x2ca023c18300a6 0x25e434340b3873e)))) (q (q (q (w 0xab210ac7b70da2 0x8a61ac80d90a12 0x62422584790401 0xa3458b8ae08457) (w 0x2f2c5738b930572 0x9412582550012 0x1634002822b003e 0x52c12f836708b2)) (q (w 0x812012c22908a2 0x60c48f81ed034a 0x422102c01700a6 0xfc41d28b930572) (w 0x2c42258ae7071e 0x11e45ed8c0f0436 0x6240ed82010ad2 0x94102801d0292))) (q (q (w 0x14003801704be 0x114422c858d06ce 0x313424540258452 0x5c18b81790ba6) (w 0x114400e858d000a 0x11e2012c0250452 0x76c1008485008e 0x961b38007004a)) (q (w 0x62418b81d1017d 0x1e4460a4047804a 0x177c5da87fd016a 0x2f6c0d682db10d2) (w 0x804242804704be 0x62418b81db03a2 0x1164002800703ea 0x22012c229004a)))))) (q (q (q (q (q (w 0x140128af50296 0x65c28680530306 0x1434029818303da 0xd3c4db404784aa) (w 0x2c625181da80a7 0x2c6058831f03b5 0x4543aa81a117fd 0x1ff440b81df108a)) (q (w 0x944e982db0bbe 0x744002800703ea 0x11c02583170312 0xd1a023c36704c2) (w 0x11c228846b00a6 0x62428481d10162 0x29c3c88367062e 0x1ffc4054047804a))) (q (q (w 0xf6c36840539092 0x2ce1d280b28163 0x240c03b8073029d 0x1a9a039c21b12f6) (w 0x133a084c6a106de 0x15740174149875a 0x2e020bcc2410297 0x2ea43ef418389fa)) (q (w 0x19a412b41db894a 0x806285849c83eb 0xbf2102c2131205 0x6cc2838149179a) (w 0x8ae227801c8453 0x113c433894908d9 0x90e11888a0845f 0x29e2001c003178d)))) (q (q (q (w 0x504564424b8396 0x7a4125828c849b 0x1da2125c50b030a 0x1c2c00b83791766) (w 0x151c0ed4257802e 0x194c12dc25504be 0x1dac3b282570ede 0x5c57f4257802e)) (q (w 0x5c3b5825b04e7 0xa062158b9684b7 0x95c3b1825b1289 0x140c0354257802e) (w 0x96e12f827280d7 0x9ce0ba8c5f1195 0x24f20e8c1d1065d 0x702147c3f10a52))) (q (q (w 0x235436441c1802e 0x214429d8278855b 0x9cc63a42b1802e 0x5c45484690caa) (w 0x4c61880ed0022 0xac44b082b314d2 0x8944ac42c18382 0x5a4159801705c6)) (q (w 0x5c1a48278858f 0xb1c16082c98566 0xfcc31142c18382 0xb2421580fd0582) (w 0xac44b0828d058e 0x93207ec1c10566 0x10ac53480ed0022 0x3d4444860d0882))))) (q (q (q (q (w 0x5a415988a90282 0x3b60b980130382 0x3b407e851d04f1 0x89442040ed802e) (w 0x5c076813905c6 0x124c01540ed8566 0x45c2c781590922 0x29a408d80e30232)) (q (w 0xa3c12c8b9912c2 0x58c0b482770692 0xa3416380ed12c2 0xacc0e080ad0562) (w 0xa1c590402b802e 0xac15980170a76 0x21040e0802b8a3a 0x4c47e40ed802e))) (q (q (w 0x12244ba40f58856 0x45e299832e81fb 0x163a08cc12b065d 0x23c46a411b8026) (w 0x58e42f832e8257 0xcba0b9c4571621 0x10f407a41c193c6 0x151c62c81da81eb)) (q (w 0x1d9c07b8774844b 0x9363b2844f0026 0x225c00cc01904ad 0x93634d824d04ef) (w 0x1e7435080f70f35 0x31243db42798f5a 0xa3e05e80f7082e 0x119c3df82511501)))) (q (q (q (w 0x4c22780bd051e 0xd4c25d811484a3 0x243c2ef87fd0226 0x93412888ed0f9e) (w 0x1144227801304f2 0x29541da896c84a3 0x1ab40338327187e 0x94435186a50d6a)) (q (w 0x4c227845104f2 0x1b2407b86d884a3 0x94413cc6910d8e 0x9e2128c013089e) (w 0x27b213cc013089e 0x56c009824d09ea 0x113c128847700e6 0x144c55f415b84f2))) (q (q (w 0x6d4492882500be 0x19040b08303060e 0x2dd40d58237042e 0x123c0bd84770b1a) (w 0x29ec107406b80d6 0x58623b858d16ea 0x8cc15484a70e29 0x3dc34b417b88ee)) (q (w 0xbc2ae889f11da 0x56e227801302b6 0x5d424a84ab0615 0x163429d811d1126) (w 0x2b1c00e82708357 0x2ea41c58585039e 0x4c01582f50b1a 0x6d62c6888a8057))))))) (q (q (q (q (q (q (w 0x114c15c82af02b5 0x113c22881ad0336 0x1a1c0ff876c8337 0x16345f141cf8da2) (w 0x1cc017420f88a2 0x11dc05f4233814e 0xa3e460832e84f3 0xcba154c47709dd)) (q (w 0x85c19742138426 0xabe29f832e842f 0xcba158c543065d 0x14c419742b38a5a) (w 0xb1e23b832e8583 0x11e2164c847065d 0x149c19742cd8a3e 0xbf629d832e85bf))) (q (q (w 0xcba185c389065d 0x86c1974317871a 0xc7e29e832e8437 0xcba10ec21d065d) (w 0x269c197432592f6 0xa2e145832e8653 0xcba19ec44b065d 0x205419743479426)) (q (w 0xdfe3c3832e86a7 0xcba1c0c93b065d 0x19041974383942e 0xe3636e832e8713) (w 0xcba1c9c3a9065d 0x147c52041818302 0xe76551832e8733 0xcba1cfcab5065d)))) (q (q (q (w 0x22fc19743a193f2 0xea6391832e874b 0xcba1d6c99d065d 0x2c7419743b79772) (w 0xf46473832e877b 0xcba048c51f0121 0x29dc19743db981e 0xf9e543832e87cb)) (q (w 0xcba1f9ca67065d 0xd24197421f843e 0xfd64e8832e8693 0xcba200c903065d) (w 0xa1c197440993ea 0x106e392832e850f 0x2fa20fc981065d 0x147c5a040bf8a3e))) (q (q (w 0x10de21b832e8843 0xcb221ccbf5065d 0x261c197432d8a3e 0x1116536832e8887) (w 0xcba224c9b5065d 0x31ac197403d807a 0x1136633832e8897 0xcba1e2c3c5065d)) (q (w 0x14ac197446390ae 0x11a64af832e88cb 0xcba238c715065d 0x964197441d883a) (w 0x11de5cf832e84b3 0xcba23cc8cb065d 0xfc197448b978a 0x123e53a832e807f))))) (q (q (q (q (w 0xcba06cc0d9065d 0x306c197411d823a 0x7c60f8832e8923 0xcba0a7c14f065d) (w 0x4ec19741f983f2 0x6c60d8832e8277 0xcba07cc0f9065d 0x9c1974495916e)) (q (w 0x127638c832e804f 0xcba1bec37d065d 0x13ec19744998932 0x6a60d4832e894f) (w 0xcba105c20b065d 0x140419744ab89ee 0x75e0eb832e8963 0xcba259c4f9065d))) (q (q (w 0x81419741bd837a 0x67e0cf832e840b 0xcba0e9c1d3065d 0x1cc197417582ea) (w 0x12d627f832e80e7 0xcba139c273065d 0x9441974225844a 0x1ae035832e84a3)) (q (w 0xcba0b0c161065d 0x56c197417b82f6 0x6ae0d5832e82b7 0xcba015c02b065d) (w 0x8cc197419b8336 0xaa6154832e8467 0xba197c8390ead 0x4cc2dd44b98ab2)))) (q (q (q (w 0x32606481128977 0x210225ec37b0565 0x1ce42298133048a 0xdc408f44c78e5a) (w 0xcc4399411f8e7a 0xd22198c0b50196 0x1d0c2ef84cb9232 0xcc4088833b0ffa)) (q (w 0xf5c0478b2f0e52 0x1aec396873907b2 0x238c22884b9098e 0x1cb439c83130876) (w 0x1cf438b84510e4e 0x23c47087288627 0x45411187428663 0xf3c047843b0916))) (q (q (w 0x1cb439c83d907aa 0x88e26384b90d76 0x128c28d81970531 0x9bc112429989fa) (w 0x1ce439482230532 0x88e18984b90e4e 0x128c28d82650b71 0xc4c111829989fa)) (q (w 0x47c42042239082 0x8a61148a3e823f 0x4c3a1829900cd 0xa66017827d08da) (w 0x1f8427182af0dc1 0x1634552856f0612 0x10ec12283d5095a 0x1ccc26382990882)))))) (q (q (q (q (q (w 0x88c39c872d0b76 0x47e420811f0972 0x47c09e813f0661 0x210208fc4c70d76) (w 0x20c2c5429987ae 0xc2618d8a908107 0xb62036c06d022d 0x2a4c39443138b3a)) (q (w 0x1ce4396822f0282 0x47c34b810b011e 0x8be1b787350e4e 0xcc618284851319) (w 0xb3219dc0170971 0x65c4e3899f0366 0x11062ac867e879f 0x2452198c4830661))) (q (q (w 0x122e22984590ab2 0x7b40d982cd1741 0x1f620d9c58d03d2 0x9540ed44ad89ca) (w 0x5ba263c4d30a8e 0xcc412f825517b6 0x270c1b080c682df 0x13d44a58774818f)) (q (w 0xa6c04187e68663 0x12241828295053a 0x5ac6144083890e 0xeb21b0c16702da) (w 0x1ce4241848914e2 0x5ac0b3816d06c2 0x5b40b38a70875b 0x78c3ee448982d6)))) (q (q (q (w 0x125c28483a90096 0xc14241824910ba 0x177c2e88207090a 0x20c1b0873905b2) (w 0x122424a8ad10ea6 0x59c1d6816d02d6 0x121c24288fa8107 0x20e04187d115ee)) (q (w 0x20c00b83610e71 0x3ac216888e8107 0x59e26b851081d7 0x5ae40580cb12d1) (w 0x5b619884f50e89 0x78e399816b0e4d 0x2bca182c45906bd 0x20c186433187de))) (q (q (w 0xd860418886861b 0xf5a1d6c083085d 0x20c1a343d78106 0x3e041800e868f) (w 0x2762004c0830011 0x20c21843ef8106 0xf4e04183d2885f 0x281a1c6c0830719)) (q (w 0x20c32f44318106 0x12160418bac8907 0x912243c0831769 0x20c21c42458106) (w 0x12260418bca8873 0x31c2226c0830899 0x20c4a444958106 0x10ee041843a892f))))) (q (q (q (q (w 0x57a238c08308e1 0x20c257415f8106 0xfe041803e895f 0x1292266c0831451) (w 0x20c10544a58106 0x74e04181d28417 0x9ca0edc08303b5 0x20c0bd42738106)) (q (w 0x83e041820e82f7 0x3d2112c0830449 0x20c14c40f58106 0x20e04184c68533) (w 0x235c025841916b5 0x11cc18d855d0e6a 0xe9c3d8841d061a 0x1f4c17e87850ade))) (q (q (w 0xd241de835509ae 0x1da414d83128637 0x1a9c26b8751002e 0x1f5421887b11252) (w 0xc6c24f84a30952 0xd241de87510f0a 0x1d7c4d282d88537 0x6740d08747144e)) (q (w 0x44c3cb80b5097e 0x24d42cf85df0c1e 0xba42e285c9102e 0x97c3c9431385da) (w 0x254415d84830aa6 0x1cac0a782910526 0x218a148c085048e 0x289c3af8291134a)))) (q (q (q (w 0x11c2a987928523 0x1dea149c77701b2 0xa4c395831b8aba 0x39c22a80e908f6) (w 0xbac17483e90efe 0x16bc46389df0eee 0x210c3a380b50226 0x1d1c0f082910626)) (q (w 0xc4c0ef819d1086 0x1cac2a9814e8523 0x21412380b50002 0x191c08a81130a22) (w 0x183c31f86691056 0x1d1c148879709b2 0xba4189884303c2 0x91e17c82f705da))) (q (q (w 0x7ee17582e903f5 0x1e0a123c2470d81 0x2954360429186da 0xc4e2aa87928527) (w 0x624512830d063e 0x110c214817708f6 0x140c3bd844f05ca 0xc6c39582c7088a)) (q (w 0xc3419a832a82ef 0x6240e88a25004e 0x111428182e508f6 0xcd618d872b058e) (w 0xcd41a08921172d 0xb1c28181770616 0x13541fa831282ef 0x289419a817f0682)))))))) (q (q (q (q (q (q (q (w 0xb1c0bb8497084e 0xc6c39582e50a06 0x39412341778ef6 0x23fc1fd417f8dfa) (w 0x1e5c51d869d0f1a 0x101c24b842b085a 0x1d7c17682e505d2 0x1e2418d872b002e)) (q (w 0x86c19b817e848f 0x1c3418d872b0f12 0x1364145879682ff 0x774000863709ae) (w 0x68425f863f0b96 0xbb4174817f0e8e 0x1c3418d82f905ee 0x76a0bfc7930f12))) (q (q (w 0x7762a3825504be 0x1e4c1eb817f0f1a 0x5dc12389d50aaa 0x113c18d872b05ca) (w 0x5de2278b670ef6 0xa420bfc3670eed 0x5de3c6817f02ee 0x5da0bfc0e5029d)) (q (w 0x27c40bb41838306 0x19e404688cc848f 0x1ddc17482e70456 0x7cc4c8422b88aa) (w 0x163422a822b02de 0x1b040bb877b048e 0x5de18d872b0306 0x1e4a0c1c5550ef5)))) (q (q (q (w 0x1e4a0bbc18302ee 0x77439541838306 0x19e20c1c1830636 0xc6c39583c704c2) (w 0x8ae1c9838883bb 0x91e0c182910f19 0xfa414a80b5091d 0x18f42f4861505aa)) (q (w 0xcc3cb860f0c7e 0x1e240398bdb048e 0x1d7c17582ed05d2 0x1e340bb877f002e) (w 0x1cac2c680d90306 0x16344e2428b8636 0xa462c7828b8516 0xb1c3c486710c1d))) (q (q (w 0x1e3417682e905ce 0x46c12342e78306 0x1cc14582e70f2e 0x46e0bb831b0e56) (w 0x21e412f8407072d 0xbac17482fd03ba 0x5dc039877b0efe 0x1143c1831b0e56)) (q (w 0x77614881830236 0x11640ee80670f2d 0x1dec148811b0eee 0x9f40bb877f002e) (w 0x1dec189831b0e56 0x11ec25a82928237 0x5dc3bf82eb05d2 0x1cac023811b0e8e))))) (q (q (q (q (w 0x69c00741dd8636 0x9540ee804d1162 0xc6c395818504be 0x7ec0f386c0801f) (w 0x68425f863d0c2a 0x46c3a382ed05d2 0x46e28481770efe 0x11ec186821d0701)) (q (w 0x97c26a833f0666 0x1e2416383f50642 0x1424007870d0236 0x1dec2aa8793008e) (w 0x1ddc18d872b05ca 0x15640c1878d06e2 0x66c110400f8ef6 0xcaa08dc23701fa))) (q (q (w 0xc1c1c6834302f6 0x100408d83890606 0xb1c28183390b1e 0x61c0c48353032a) (w 0x5de002800703a2 0xd3c235811b0801 0x12cc18f8567061a 0x140c0bb839f0952)) (q (w 0x1c1a98195058e 0x2e0e881890016 0x140c1638b670315 0x1194035411b8016) (w 0x118c16383e70802 0xe0421a816080d7 0x15c0f282170552 0x1ac00681a9145a)))) (q (q (q (w 0x1144009803f08c6 0xb1c281818b0236 0x2c0e88353032a 0x11240368106807f) (w 0x5541618b85043a 0xbc41a1897d0992 0x15e039832b145a 0x1ae59983310e1d)) (q (w 0x414083813d0101 0x10ec254855080db 0x1ac159806d06fe 0xd4020865d0292) (w 0x248410284d5094a 0x56c02b8011001a 0x140c22984510026 0x2c1a98195058e))) (q (q (w 0x74401f8185002e 0x8740a9400b938a 0xc32008c2ff0702 0xb1c2818289142a) (w 0x4c2bd846a806b 0x27241128228807f 0xd41f3803f068e 0xe240068401071e)) (q (w 0xc34188831d0686 0xa240e9841b051e 0x2c17782c70a06 0x106c4eb8b5c806b) (w 0xbbc281828903a6 0xd41bf83030016 0xccc1864035858e 0xea201fc2ef0622)))))) (q (q (q (q (q (w 0x1ae16383890ad2 0x1ae0358a09068d 0x140c01f805f0602 0xe0c03e800b058e) (w 0xdfc4eb805e807f 0x140c01f83070726 0x7b4195403f858e 0x2a54014851302f6)) (q (w 0x11ac18c83a9000a 0x275c181800b0a06 0x132403e83070742 0xe4c1bf8035007e) (w 0x1ac0054029858e 0x6e2035c02900fa 0x28fc2008073001a 0xe240c881e501fa))) (q (q (w 0x289418e83a10a36 0x2c16385030602 0xfc0e484c900fa 0x1aa005c029006a) (w 0x2e281800b118a 0xa600780870171 0x100201ac25f0011 0x86c06e80d518da)) (q (w 0x96c43188ae807f 0x240be833d010a 0xad415c803f006a 0xfe06883b7052a) (w 0x23b2035c2190ead 0x157408f406d84be 0x114c0ad825f005e 0x1fbc1f7407d84d6)))) (q (q (q (w 0x163418483dd074e 0xbf423b81d70c62 0x206137807d0326 0x202043c3930839) (w 0xbf4318847703a6 0x20603e826f03ae 0x9bc03e863103a5 0x19a05cc56b08ee)) (q (w 0x2b1426c84591346 0x176c39a873d081a 0x209c13b855d113e 0x1f4036858d0172) (w 0x65c1358081005e 0x227c5fb87348173 0x2e206ac02f0aba 0xb1c4e440b984be))) (q (q (w 0x20412f889e81fb 0x136407e85da8103 0x16642ae858d0e7a 0xbc4b88535078e) (w 0x41e2ae867281fb 0x16343f0802f01fa 0x20413780b904be 0x97c017892900da)) (q (w 0x7d430e406d80fa 0x10742308473058e 0xef40de840709ae 0x1fcc2ac81310692) (w 0xb443dc829d1072 0x19a040c29507be 0xef450787f301a2 0xedc16381bb0392))))) (q (q (q (q (w 0x1cf401e848f00e6 0xb442ac855d0262 0x1d5c14a83df0f72 0x1f5440181d90102) (w 0x19a45c6403d88ba 0x30403b8af28103 0x1de15882130582 0x2e3201ac2550069)) (q (w 0x114c49440b9984a 0xdbc49440fd805e 0x28ca08dc02f08a6 0x46e08d802f08b2) (w 0x112c15a82b908e1 0x220422c80828293 0x228c312857908c2 0x273442485e10bce))) (q (q (w 0xf7c036829d148a 0x5c22e8277081a 0x1174041846082ab 0x5c539801882c3) (w 0xf2c17d401988ba 0x13843d9855f0cfe 0x19a0bbc00f08ba 0x1164120817702aa)) (q (w 0x89440183730106 0x13a41df83df00da 0x117400b801908c2 0x2d42044019881a) (w 0x86c1f98ae7052a 0x1cd4549825682ab 0x29c00e81d90aba 0x115c36586a70ea2)))) (q (q (q (w 0x5ee1b78177889e 0x1cba0bec455057e 0x60e41589c104c2 0x8b4130820d0a71) (w 0x1944152857711e2 0x117c23a85f31626 0x1e842b083bf0782 0xf4a0c3c00f06ea)) (q (w 0x1eb420384750c9e 0x16340c38a2f08c2 0x199c21987790d42 0x1d2c55481830c52) (w 0x29c22a83df170e 0x5f40bb844f08ae 0x30e4483417782f6 0x4544fe8bfe82f7))) (q (q (w 0xf7c61a817b1776 0x113c0bb80a708aa 0x5c494417b88ae 0xdbc3a888070ed2) (w 0x5f6227817b014e 0x1eb4403851d0ec5 0x20c43a58917145e 0x113c22a817d0f3e)) (q (w 0x5ec3fe861d02ee 0x42622784550212 0x42422a84dd1149 0xd242ab4109889e) (w 0x4c42ac84a682ef 0x18742308c3b0f72 0x39c4aa8be70ffa 0x12fa0bdc0e101ae))))))) (q (q (q (q (q (q (w 0x25fc141417d9832 0x1b4c05a819f1832 0x39c19786af0eae 0x30ac02580d701c2) (w 0x1fcc25385568307 0x12c60c83b9054a 0x1b4c2ad819f1722 0x35c35780e70eae)) (q (w 0x61e00b873d01c2 0x129c5b381990095 0x1d5c2ad80170aae 0x1cf407080d701ce) (w 0x1ee206bc187002e 0x61e39e80e18aba 0x1bc06b81831142 0x9840bd406f80ea))) (q (q (w 0x1f542ae81310e7a 0x1be037844f0f72 0x306402580591161 0x1d60068007033a) (w 0x2f3c04682610d11 0xb1c3f9829d00ea 0xc5c10e844502c6 0x11543dc81310ab2)) (q (w 0x5c3b787570216 0x235c60c804a81af 0xc44254829d037e 0x14d417e830d0fe6) (w 0xb1c1a284070756 0x10141ff82c10262 0xc5c10e844512ee 0x1d5c037800d002a)))) (q (q (q (w 0x35c61580170ede 0x12a06bc0e10e7a 0x198446b866902fa 0xc8c2bb83110952) (w 0x10145888407085e 0x11cc00680150302 0x111416387e90a6a 0xb0417e87f3053a)) (q (w 0x1bc0988317043a 0x5ee3ab80170ede 0x199c25f84030aed 0x115403a86270c7e) (w 0x1fa43f9829d02f6 0x11cc163853505fa 0x11143b782c10262 0x1d5c0378017043a))) (q (q (w 0x2aac6158187062e 0x1bf206bc10b01ae 0x45c16381870432 0x1c61582c9062e) (w 0x5ee037800d002a 0x1114163836702e5 0x3418b80e10e7a 0x5ec06b86d300de)) (q (w 0x4cc219406f9856 0x61c130813081af 0x5ee0c284b482e7 0x1f54401883508c1) (w 0x35e18280d682fb 0x2fdc3f483c50fe5 0x179c40b8625121a 0x12c01e82d50bbe))))) (q (q (q (q (w 0x12d40bd816f02e2 0x4c440187d50ab2 0x3342c684530f72 0x5cc03787c901ae) (w 0x1cf400b876f060a 0x306448840cd81c2 0x15640bd800b0096 0x312c312817d0f72)) (q (w 0x5c3b7827d065e 0x61c0378173019a 0x2742ac814e819b 0x1ee4066875701be) (w 0x163a066c7b901fe 0x91409840d78276 0x2343dc40e1802a 0x238434480cd0da6))) (q (q (w 0x1dbc09e80cd0da6 0x1d5a070c0e1027e 0x1c14a829d0896 0x4ee00b876f002a) (w 0x334037802d0f91 0x1d443f402d802e 0x1d5c322800b1076 0x1fcc0c3813b005a)) (q (w 0x38422880130f72 0x334369806f0f92 0x4c2016c7b90ab2 0x9cc3f9407587b2) (w 0x5403a813101ee 0x1abc066806f0f92 0x5661587b9005a 0x3fa03ac1411535)))) (q (q (q (w 0x1ee400a80e1802e 0x38607087b8802b 0x3de1938a051719 0x20ac08880c90051) (w 0x17c40a880f70c7e 0xa6304860b0bde 0x4c439e821d02c5 0xdec01483870aba)) (q (w 0xfa43f98413082a 0x1bec03089e91216 0x1a243698a210d5e 0x1fa419380cd005a) (w 0x1bc3e48c2b0016 0x1abc3e488190f4e 0x334016806f0da6 0x3d40bb4029802a))) (q (q (w 0x1cf40458295141e 0x2c284876f1442 0x1ee404682d280c3 0xa403080d7065e) (w 0x1a24070876f02b6 0x1b4c0168a21002a 0x56615806f019a 0x16fa014c00f0b29)) (q (w 0x3c2fb402d801e 0x1be007848080c3 0xa045c00f016d 0xfc2344003801e) (w 0xfe29080a6801f 0x213a05bc45302b5 0x5c05140c9802e 0x38600b815c8147)))))) (q (q (q (q (q (w 0x3d63ba89ed0db1 0x3de35f8ab10db1 0x3fe22788290fb5 0x44623382e112d9) (w 0x3d209dc25f0e09 0x5a415c87e5016a 0xa5408580170436 0x225411c813a81eb)) (q (w 0x20143ba40f581ea 0xedc0ce804b002e 0x21445040f581ea 0x11a414a80b505a6) (w 0x97c38281a5051a 0x1dd410d889504aa 0xcf207ac0f5002e 0x38c06f8121087e))) (q (q (w 0x37c21f80728277 0x1b6419e814f01c6 0x38c3f2413f81ea 0x27c0fc88830572) (w 0x50610d8017013a 0x1c140a0817f027d 0x1b6444a825504be 0xfe402240f581ea)) (q (w 0x4fc187805c827f 0x4fe010845108a6 0x1d5c36985630f91 0x7fc36441418fe6) (w 0xdc40a041518d02 0x11402e81d904ae 0x163424d813f0946 0x4c227845108a6)))) (q (q (q (w 0x113c00580210046 0x1c00f80210732 0x17409a847080bb 0x7c12783990462) (w 0x163400380210046 0x5c3294007889e 0x114c457401f814e 0x7c44a829d01b6)) (q (w 0x113c4fb88ad0026 0x7a010c261003f 0x2204058402384aa 0x18fc1a6405d96aa) (w 0x203c26c815117fe 0x5c0e7814111c2 0x3bc02e804b014e 0x4c0058547008a))) (q (q (w 0x29c2ac802108a6 0x2bd4025844f003e 0x162c68007000a 0x14003c023041d) (w 0x113c2ac806d0312 0x1a002c01f014e 0x1db2003c01f04be 0x24d462d85590016)) (q (w 0x95c3b7810f0b5e 0x32c04680070a8e 0x1d8c35f87670cee 0x8400287750e8a) (w 0x4c00b80a7003e 0x162288453089e 0x1413e845300cd 0x1d9c3b280130eea))))) (q (q (q (q (w 0x1082003c017089e 0x67405a80bd090e 0x1ebc12f88050e62 0x113c2ac8b4d017e) (w 0x7e003800508a6 0x13340e588330e61 0x2fc1e78255006a 0x12c0c481b3169a)) (q (w 0x142288453003e 0x2d5425f401f800e 0x19a408782150d8a 0x2d416d85df0ffa) (w 0x114c2c6848914b2 0x2c07c800708a2 0x62419e809b010a 0x674227807308e6))) (q (q (w 0x7c05b8005001e 0x19c3634021802e 0x8402582ad11c2 0x2dc0078085033a) (w 0x1c00f80f5067a 0x113c00980170312 0x16002827d08a6 0xda2003c5350979)) (q (w 0x3ac49b401f96d2 0x151c2604021889e 0x6d415d894e8047 0x5c42883630b0a) (w 0xb0204dc1851676 0x1332058c23d0462 0x2f60f681ef032e 0x13a206dc255005d)))) (q (q (q (w 0x200c34183bf0412 0x3ae3418c3d163e 0xeda07cc4551649 0xf9209ac255047e) (w 0x4d4015890507e2 0x4d608e838b0b0a 0x19a078c0f116d5 0x19b4535813f802e)) (q (w 0x1a0433f81070cfe 0x2c8a075c0eb0d06 0x3ae34180eb08b2 0x3aa0a0c4551645) (w 0xfdc48240eb81f2 0x163445940f987ca 0x5463be80a7005e 0x29c4cd803f0989))) (q (q (w 0x57624a8a8a82b7 0x5c3b288e11699 0x77a0b9c02f0916 0x205c1b980030346) (w 0x5cc04482db0bbe 0x12c5a687b30dde 0x1d9405382bb02a2 0xd6423a8803002e)) (q (w 0xbc023815b1366 0x36c378848b08b6 0x3ac1e383bf09d2 0xbc01f815c8007) (w 0x30f2044c77d014e 0x2a408740038006 0x177c2f087fd0b52 0xfc4ff82ab05b2))))))))) (q (q (q (q (q (q (q (q (w 0x11c0788ae7016a 0x13a4245845b169a 0x5c3b2877d014e 0x1ebc2068571005e) (w 0x1bc400180eb078e 0x3ac1e384e901b6 0x2a61f686848007 0x97c00184550105)) (q (w 0x3ac1e3802f09d2 0xbf409a40039712 0x95437884990107 0x43e01780a704be) (w 0xaac24885e105ad 0x116c023814913fe 0x2d400b87650efa 0x97c12a86f115ce))) (q (q (w 0x30f4053802f0436 0xf1c3d784e9021e 0x2b9c039813b01d6 0x86c12f82550de2) (w 0x3ac1e380a7005e 0x14d4587413b89d2 0x3741ed89ff183a 0x43c61e813b07ee)) (q (w 0x97c3b286f115ce 0x29c00b82550436 0x3ac27483c7005e 0x21243ed410f8006) (w 0x26ec2ef840702ea 0x202c06583af0ffa 0x1d443e083bf011a 0x26c325804a8277)))) (q (q (q (w 0xebc16384a911b2 0x95408787b10f0a 0x11cc20383bf08f2 0x13a424c82fd023a) (w 0x1e7c3a887c10006 0x1bdc09d86cb08b2 0x5c3b4806d04aa 0x13a407580030f62)) (q (w 0x10dc4d9409b821e 0x17fc1ad832317e6 0x1d441d888490bbe 0x4ec36584590f3e) (w 0x1da403682550dee 0x3ac00187b1002e 0x43c04d87db09d2 0x26e08787b11252))) (q (q (w 0x4ee2db89670779 0x2c2409081890679 0x1f043d880670243 0x1f6c573801704fa) (w 0x86c12a86f70276 0x13a4001806d0136 0x20c0ba409b821e 0x1ec404d89288107)) (q (w 0x12a41d6409b821e 0x3fa09dc17508f2 0x5c3b4813b1822 0x1e1400184e9077e) (w 0x26c22b86cb011a 0x43c3a887b101d6 0x5460878aad0e6a 0x2d406e858105a5))))) (q (q (q (q (w 0x5c10d876915ce 0x24a407f84570d96 0x1b2c04680830dee 0x43c3d880eb08ae) (w 0x26c001815101f2 0x24a2001c3bf09d2 0x1ec4274800304be 0x1b9c2124003821e)) (q (w 0x177c01686191092 0x202c62a87fd0696 0x1c2016c08d02d6 0xaac16c85df0ffa) (w 0xfc00b87650d46 0x3c4378807195ce 0x1ebc36387bf04be 0x4c053877d01b6))) (q (q (w 0x1405f844f08a6 0x26e25c85590006 0x9e42ef808117c9 0x112c0ce829505ba) (w 0x11cc05b8765001e 0x8cc3cd8017000a 0xbc3de80a70f5e 0x26c1e88451089e)) (q (w 0x5aa040c0030026 0xe8c1d7800b1246 0x1eac22980390136 0xc22787cd08a2) (w 0x1fe4229813e81b7 0x113c1e487cd0026 0x23406d883f04fa 0x114c04083c90072)))) (q (q (q (w 0x52405b40398006 0x1df400b8081800a 0x36e227802f014e 0x231c03382a31655) (w 0xec41d785af0222 0xefc112800b022a 0x1f406d84530026 0x26c0018017089e)) (q (w 0x1d8c1d7802c81d7 0x117407587a10e96 0x36c04683c308a2 0x26c01c807d002e) (w 0x30443b3402d8006 0x5c01687cf0e9e 0x1f406d808d0026 0xc04d844f0072))) (q (q (w 0x176c19381e2805b 0x36c005855d075e 0x89c476844f00fa 0x1f406d808d005a) (w 0xe4001809b089e 0x1b141128b5e805b 0xb403e845308a2 0xc04d8039077e)) (q (w 0x11c46368ae6805b 0x95410d8073016e 0x113c03e8017000a 0x1cbc1128064821f) (w 0x1f406d84510aba 0xe40168065821e 0xb604d8003077e 0x3ac339403990ca)))))) (q (q (q (q (q (w 0x1a0433f855d0766 0x19f4229866d089e 0xe40018451005a 0xc1df803900ca) (w 0xaf422540038136 0x207c03b827a805b 0x1a8c4a38085029e 0x9e400c87bf005a)) (q (w 0xc22d86c7004a 0x1ebc119877d002e 0xe605f80a70436 0x20f4230829510e1) (w 0xc9c38e86a3081e 0x9e400c87b70f7e 0x5c3b287bd0006 0xe42d580a70436))) (q (q (w 0xe605f82330f5e 0x155413b88111019 0x19601c808d002e 0x251c07a802d0d65) (w 0x5c2aa89f700ce 0x9403982f504fa 0x116c457808d00ca 0xb601c80bf0006)) (q (w 0xb6016845909b9 0x30b401640398bda 0xb645280390aaa 0xb1c1d483030711) (w 0x210201cc45708b2 0x2fc005402d805a 0x2e2032c02d089e 0x112c239819d052a)))) (q (q (q (w 0x154c1198251001e 0x1edc00b80050eca 0x29c3be87af0f36 0x114c227802f0f7a) (w 0x14c033400f88a2 0x4c3fc844f0f9a 0x114c3b986d7011a 0x1de0168065001e)) (q (w 0x3c03b8017107d 0x3c2aa802d00ca 0x3e432802d00ca 0x1c6c0d6815f0841) (w 0x29c001858d02de 0xbc007845504be 0xb62ac844f0f62 0xb416680c706a1))) (q (q (w 0x196062802e805b 0x224351840f0b25 0xc3d7845b008e 0xbc12f81690216) (w 0x1de00987b1001e 0x1dc22a80a9154d 0x1df405380130f62 0x1f6007855900ca)) (q (w 0x116c00280f100e1 0x29c017810b001e 0x1c63d787bf0efa 0xfc044c71b0d45) (w 0x11c3d880f115ce 0xbc007800308a2 0xfe3df877d014e 0x1c4227802d0f61))))) (q (q (q (q (w 0x1f43df803f0f36 0x16342ac87cb00ca 0x524351402d801e 0x1ec422d8947008e) (w 0xc3d7825f01b6 0x29c017810b001e 0xd405040658efa 0xfdc18b8385029e)) (q (w 0x3c17e8163083e 0x1c601780a70436 0x1f601780c5001d 0x1f457380dd0111) (w 0x113c3d8807101ea 0x86c085800300ca 0xfa032c02f014e 0x36c085845b00ee))) (q (q (w 0xbc00780c504be 0x37404480f4807f 0x36c3d8803f00e2 0x194042814f04be) (w 0xc01780a70eca 0xfe016810b001e 0x7f2032c255001d 0x1d44163829b0196)) (q (w 0x203c31484610f82 0xbf424c8407023a 0x742038c00f0006 0xcfc1ae830d0022) (w 0x10dc19082f10666 0x2e8a008c047058e 0x1de08580191022 0x1dc3a78c110f9d)))) (q (q (q (w 0x460078011011a 0x1f043a880530fb5 0x19423880710022 0x234085827708b6) (w 0x3c016825f007e 0x14e2c6816e8023 0xed4088407188a2 0x19a03bc10b0776)) (q (w 0x1ff42ef810b1092 0x1d3a03ec08d022a 0x1ff42ef807d1092 0x1dba03ec08d022a) (w 0x1db412b874518b6 0x24d403b807d0ece 0x151c02281150b5e 0x4c228800b00e2))) (q (q (w 0x234016800f0022 0x129c4d84011807e 0x1f02022c08302c6 0x3d4479806708c2) (w 0x25e43fe861d008a 0x11c40a48ae7016a 0xc22d8065008e 0x3c12f803f0216)) (q (w 0x1cc17a821b04fa 0xbd4040802d0022 0x3c12f801100e6 0x9541054011805a) (w 0x97c0074047801e 0x924184813a80e3 0x12641f583ad02c6 0xbf423b8071008e))))))) (q (q (q (q (q (q (w 0x3a023c00f0b1a 0x3a038c45500a6 0x151c2d940778a8e 0x30443a8407d801e) (w 0x113c01f808d00fa 0x113c13b807101fe 0x11e008802d008e 0x564013856907c1)) (q (w 0xfdc074811707b6 0x86c0388ae701ce 0x3c2c68011008e 0x29143934011805a) (w 0x1ccc2558407026a 0x19a013c2af00da 0x9c2023c10b14d6 0x1a5c023889f004e))) (q (q (w 0x1ccc0018735128e 0x9e007806d0aba 0x311203ec11f016d 0x8e411d83f707d6) (w 0x9c08581090162 0xfc046855d00fa 0x3c07c8011005a 0x442ae807d004e)) (q (w 0x206016803f011a 0x16340cb88270e3d 0x1c7a044c55d0e6a 0x1b8439a809b80ee) (w 0x9c22a872f0112 0x204016807d011a 0x46008803f0aba 0xa32013c4070931)))) (q (q (q (w 0x16f40f482c90396 0x76a016c1a50b1a 0x8c007403f80ee 0x442458b4c8047) (w 0x3c12a88988103 0x11cc07d804a8113 0x19a463980a198b6 0x9f414e82d90bbe)) (q (w 0x1afc363889900ce 0x151c36986d90d8a 0x116c0098089159a 0x445b08bd30d92) (w 0x2a6007808100da 0x2b9c00c80450f7d 0x1ec4029821b058e 0xbc05387af0466))) (q (q (w 0x21e2022c00f00da 0x2c4060837b080e 0xdec05840538006 0x14c44f840d10f2) (w 0x176c39a872f064e 0x3c15480030aba 0x114c032804500a7 0x19447680810152)) (q (w 0x126420385928163 0x30600780030173 0xdb429a803d0af9 0x103443c837b0566) (w 0x151c191804b18ae 0xb1c21b807301f6 0xf6040800f0006 0xf400c807718ad))))) (q (q (q (q (w 0x1b405884390182 0x114c13b800f0102 0x6d4025403d8152 0xa6c16581cb062a) (w 0x101c09a82c70ea2 0xbf424c81ab10a2 0x15da062c00f00da 0x17a003c3e3000e)) (q (w 0xe4183849f02ce 0xe6163858d0712 0x9fc02b82070de5 0x135c147819d035e) (w 0x23cc01c85350aea 0x21dc45188ef000e 0x177c2f085e50ba2 0x1d443ea829d05b2))) (q (q (w 0x1cc07d85470646 0x1f6c2c682c7086e 0x28462e403988a6 0xa7416c85df0cd2) (w 0x48457340578ea2 0x1f5402b827d0436 0x1f6c01c87d300ee 0x2c421c803d018a)) (q (w 0x9dc007808100da 0x1e7a01cc0a908a6 0xa74003403d8182 0x21dc45183230e96) (w 0x187c163843702aa 0x1eb40b080190c3a 0xe43cf803d0206 0x20403680b10872)))) (q (q (q (w 0x2a42298277001e 0x1cd404d872e800f 0x114c022855d000e 0x20403680b10872) (w 0x2c32003c0a9001e 0x10e400387c100ee 0x1b405484530162 0x1c2003c081001e)) (q (w 0x115c22786cb0046 0x4400384571132 0x6405c86d8800f 0x2d84365800f0006) (w 0x1b404484711132 0x11545b78451001e 0x1c22c86bf0102 0x99400740078022))) (q (q (w 0xa6c53e88988023 0xa1c24c82c5080e 0x6600b802f01da 0x5c44c881b01a9) (w 0x44238801911da 0xbc047855900da 0xc0078007002e 0x4619d80068007)) (q (w 0x1c00b812f005d 0xbc494800308aa 0x1c1a001c007002e 0x151c5624019802e) (w 0x157402987350dc2 0x116400b802f11da 0x3c22b848b00da 0x1a5a001c003000e)))))) (q (q (q (q (q (w 0x176c08f872f0246 0x2264476855d113e 0x1144009800b005e 0x44003801708a6) (w 0xb8a001c003089e 0x1102003c2c50232 0xfc00740118006 0xe603281068047)) (q (w 0x1b4001867f0046 0x10e2011c00f0022 0xe433f403d8a8e 0x291433a40398006) (w 0xbf424c8407026a 0xc34086830cfe 0xfe007801100da 0x19fc01f80470d1d))) (q (q (w 0x19bc00186810d06 0x44036866d0072 0x2c52007c003001e 0x8c344800f08b2) (w 0x1a0c0a080030d06 0x5c083400f8006 0xc33f800f0023 0x19fc2b18066801f)) (q (w 0x19b4009868f0d02 0x19dc007844f08a6 0xc33f80110006 0x3e05f82610007) (w 0x12e2008c0290b81 0x844219400f801e 0x242528ae88047 0x260048ae88053)))) (q (q (q (w 0xa014c58d0051 0x298c34b403984a6 0x157447687350e4e 0x1c24452403f814e) (w 0xfc13080a70aaa 0x99c001403f8006 0x11e0f98124808b 0xc2c6825d08e2)) (q (w 0x9740014053801e 0x1d441bc806a80af 0x296a02fc003003a 0x9742c8406584ea) (w 0x291420384ad00ca 0xe42aa88a513ee 0x17c0538003003a 0xc00e803900a6))) (q (q (w 0xfe01f800304c2 0xfc029c83f014d 0x19652b80a680bf 0x1b4022854708e1) (w 0x9c3a1406b801e 0x3c2ae8a6b148a 0x114238892911da 0x17c032806d014e)) (q (w 0x22bc013c00f007e 0x1b2c035881c807f 0x11c2013c03f004e 0x15c0bd88df15ba) (w 0x3c2c681850072 0xc00e8053007f 0x9c22c8433004e 0x9c01e804500af))))) (q (q (q (q (w 0x10cc007805700da 0x7c2013c02708b2 0x2f41258097009a 0x1cc10d8025067a) (w 0xc2c681850072 0x116c4208025801e 0xf6001801d004e 0xc00e803f1081)) (q (w 0xf422c8433007a 0xfe0018267007b 0x20c17e802b010d 0x6c2015c00f00da) (w 0x2b9c14680b5052a 0x694007856f05be 0x1341df8592809b 0x93417a802d091a))) (q (q (w 0x1b423881a5096e 0xac479800f08b6 0xc00e8261007e 0x1272016c027007a) (w 0xc052895d0166 0x11240e0404d801e 0x15ac1154057801e 0x69402b8147009a)) (q (w 0x74007806d08e2 0x12dc01680270006 0x116c01f8471034a 0xc013801d04c2) (w 0x46c007803d00da 0xb6001803d04c2 0x12dc43a80671105 0x1254017827d08b6)))) (q (q (q (w 0x11340d282610056 0xc00e82b917c2 0x9c016804508e2 0x344007803d00da) (w 0x11423882b9089a 0x3c01e806d005a 0xae0138003003a 0xc00e80251251)) (q (w 0x116c01587b1004e 0xb601588a4804b 0xc016826101f9 0xf42012c02b004a) (w 0xc2c6841104da 0x11c2015c0ed001e 0x94015826904c6 0xc00e800f004e))) (q (q (w 0x9e5d48028804b 0xa6022803900a5 0xae3ad89830dad 0xc00e858d008d) (w 0x9422a80270866 0x10ca016c0530052 0x115401480270a8e 0x74011802d004a)) (q (w 0x8e01284550006 0x9e04a822f0e5d 0x7c419283f708d1 0x53a014c00f02b2) (w 0x2b5c01480970eb2 0x74007821b072a 0x7601284550006 0x11541b7872f0296)))))))) (q (q (q (q (q (q (w 0x24a4011801d004a 0x76011801d005e 0x74001825d041d 0x32c01540238072) (w 0x113c2aa89f7115a 0x81c053801d08a6 0x1fc57985510582 0x26bc0e58101020a)) (q (w 0xf3402c8031006e 0x163444a802306ae 0x2dc09e845108a6 0x4c227800b0006) (w 0x61400e8005001e 0x22bc01c81d904ae 0x4e029801d08a6 0x74227800b03ed))) (q (q (w 0x22bc009804b001e 0x1f2009c01d08a6 0x4c13080238aba 0x74001800f014e) (w 0x9605680028027 0x8c01740138026 0xbd412e81488047 0x113c001800500e6)) (q (w 0x4c011800f003a 0x94007801d016e 0x61412180bc8007 0x3e00189f0800b) (w 0x2a4c34b40138866 0x162858004803b 0xa3a011cb670289 0x11fc288402589ae)))) (q (q (q (w 0xc2c7402988fa 0x12a016c5030057 0x10450f40318402 0x142c02540379162) (w 0x12c0018b668073 0xfe0e18852807b 0x1ccc39380230e75 0x11aa011c00b02f2)) (q (w 0x5c42040458006 0x1362ae80a6808f 0xc00b80690045 0x67401285748047) (w 0x9c1cf8bcf0a6a 0x2ec1fe82a5058e 0x27f42d788a310fa 0x4aa012c7270d2e))) (q (q (w 0x9cc14383d90bea 0x157411180250e86 0x2e44010804b014e 0x8c023810b002e) (w 0x6439a402180d2 0xd7c0108179002e 0xc03a40198006 0xc24b846c8043)) (q (w 0x43400f8a888047 0xc28682a100aa 0x96001835e803f 0xe9412c80790191) (w 0x1a5c06185d8804f 0x128c28b89f280a7 0x1c5ec405784d6 0x13f402b4007804e))))) (q (q (q (q (w 0x15e00189ac804f 0x4b202cc00308dd 0xc093405f8006 0x1ae001812880cb) (w 0x33a036c0030489 0xc52f40718006 0x1de00186fe80eb 0x35a03cc00301b1)) (q (w 0xf5401140038006 0x3cc05140239042 0x13c025407d852e 0x16e0ec805a809f) (w 0x12a03fc1ed0095 0x1240254081830a 0x15602a804a8093 0x12a041c2030095))) (q (q (w 0x76410f4087935e 0x2560ec89bc8113 0x1ba204bc1d90df9 0x2284025409b83b2) (w 0x1de0ec80768143 0x12c2051c1d90469 0x2a2402540a583b2 0xde01b804a8153)) (q (w 0x12a002c0050095 0x2ea4004401f803e 0x1cd401287068013 0x13600b804d0097) (w 0x1f2056c0170295 0x4e402a801f00e2 0x5c38b401f809a 0x5e439e802b0a0a)))) (q (q (q (w 0x14a02ac057002e 0x8c00f8733082e 0x1cb4010811f0d2e 0x1c9c19d80070e86) (w 0x4e402a8047004e 0x5e400c86bb009a 0x9c39e8717002e 0x5e435d8139008e)) (q (w 0x1e00b8019009a 0x4a00cc13300d9 0x1f7a009c02b0a12 0x5d200fc15902a6) (w 0x7a011c9b115e6 0x94219401f9352 0x940f5874a804f 0x1d2c5a8803f009b))) (q (q (w 0x55a01fc025000e 0x14050804f0092 0x940038ad4800b 0x15601284c280a7) (w 0x21c03f804f0c35 0xec02d404f819a 0x18b40ea80650146 0xee099842d01a6)) (q (w 0x2eba01fc371007d 0x1aea02bc131004a 0x1ca4393811f003a 0x5b200ec179000e) (w 0x19600382950692 0x11421682610285 0x7402b800700b2 0x2e6c33e4059804e)))))) (q (q (q (q (w 0x1361b88025009a 0x9402c83d91596 0x15c01e802d014e 0xd84032406d804e) (w 0x1b12032c00702da 0x3bc130804d00ba 0xb403680a704e6 0x1a40138057003a)) (q (w 0x2b2a00ec025007a 0x741ec804d004a 0x9c01e80a7005a 0x306446a401d80ae) (w 0x29c344808d005a 0x1b4c02b802707b2 0x2a026c01d007a 0x191403a87e900d2))) (q (q (w 0x1b4c02680590f92 0x9c012801d0f4e 0x1542b6889a803b 0x5b4026c02d00a6) (w 0xf425d802504e6 0x1a400e802700ae 0x1940264055800e 0x12ec01e805507aa)) (q (w 0x740138057004a 0x6400e404d80d2 0x14c01f802700ae 0x1a4026800b007a) (w 0x2a4021400b804e 0x20c26681cd006e 0x186c12f80090092 0x14027809f0ae6)))) (q (q (w 0x9400380390102 0x1cf4013801500ae 0x1600e81790016 0x30644888019065d) (w 0x2c3b78005005a 0x9c0038057003a 0x96414e8798800b 0xb43c585590ada)) (q (w 0x1d240188057014e 0xbcc177872d0ec2 0x5e4003800505ea 0x1e13e8005801e) (w 0x4c2b70009 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4427691501835755372583),(1,102816619323506),(2,186),(3,59),(4,16980091061),(7,241),(8,1328580582980009990),(9,224),(11,1581239),(15,1121528808165425286),(16,136904298733721),(17,9335174017465176965234),(18,207),(20,24696987749),(21,238),(22,235),(23,1491030),(25,1139534413333717165),(26,136901479989383),(29,68010157955056120810848303),(30,46),(34,15101296856),(35,2031809),(37,15033876534),(40,932332544376094855),(45,927820147581829167),(47,87421510402190),(48,224307083640908),(51,7084261361771176714298),(53,87971601793166),(55,4427745561524495286324),(57,1017933375104016498),(59,8634062628076712517679),(60,102816619053134),(68,9003065053097269018671),(69,15089589791726120427526),(71,100066162573335),(72,626472622134709627167352127603),(74,1053936882281472047),(75,8633918497493259206703),(77,8633923006042299793455),(82,70729097265501268687601711),(85,396352503014408212),(86,1581111),(87,13825368142),(95,2031731),(99,76171514199768712611479667),(112,74960558977053760920043654),(122,1135009922716500082),(123,11807051219843931144222),(143,123707273224246),(152,16644964464),(155,136904298455193),(165,1490999),(166,1324087979945549830),(167,842273745968218226),(177,1139547609016713330),(190,106394327572168921727565936),(219,1058448728715944075),(227,136352327688256),(252,6936818045460558168178),(269,102816619585650),(313,9335174021313803599986),(320,1139534415481356442),(322,990912328102273183),(332,1013429226861772982),(335,83017490464799),(339,123617277192009961460531234),(358,15705333875),(382,139104933027954),(402,1017928977057505394),(404,8670811988389457387634),(406,136353267212366),(414,842273746773524594),(434,86871620378763),(446,8855450586803382140958),(456,131955221250102),(462,9335174021861613166706),(475,846779546565165170),(509,114852565058373786924490781),(517,16107962454),(543,1022417731935420554),(547,131955221332032),(564,842273747041992818),(578,842273747646120104),(583,846779546565034098),(584,1032495794575179479080858001434),(592,197920146923559),(594,98967590600871),(599,9334894775043940933771),(604,1491059),(613,11807055754783800311873),(675,16712081581),(676,9335174029561348718773),(704,8265006121920630620221),(739,3481903),(750,711649014735487006),(786,3514721),(880,819754099772031030),(967,80273610948723),(1007,136905372745894),(1022,3383583),(1031,3547201),(1032,2351169),(1056,2031798),(1064,139104596893867),(1073,35738154688534),(1081,4612194984015327404092),(1088,8855491084563197567006),(1094,4362461222),(1096,94012606742575),(1099,12886392896),(1100,12215107614),(1105,3416445),(1106,16644833376),(1109,15973752991),(1111,16644292638),(1121,35738154819622),(1159,175930249584669),(1160,35738154819626),(1165,8265136746105329164440),(1173,123152886317135),(1186,131954280882240),(1223,986391685037965471),(1247,103915324973103),(1266,1022417731398590602),(1270,35738154688538),(1285,35737819275295),(1288,1080950778497720350),(1345,131956429013022),(1371,123159128227927),(1374,986391134678106271),(1382,810742502202261534),(1383,131955221053470),(1384,864790096045736000),(1391,123158187860032),(1394,123159128309824),(1404,7158160953350030549130),(1457,16107814998),(1501,123155906158622),(1514,1843407),(1517,136904432869548),(1557,16107069552),(1576,11207712815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576518 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x12005c0e90009 0x394002401581ba 0x7607180048033 0x12013c0d10009) (w 0x86c002403181be 0xe61928004806f 0x1201fc3290009 0xe740024043867a)) (q (w 0x13624280048093 0x12027c3b70009 0x25c00240538112 0x15e234800480ab) (w 0x1202cc1b70009 0x12bc002405d850a 0x1a604d800480cb 0x12036c48f0009))) (q (q (w 0x1c033407180ee 0x19e03c8004800f 0x1203ac14f0009 0x263c002407783f2) (w 0xce019800480f3 0x1203ec0a50009 0x2af4002407380e6 0xe001800480ff)) (q (w 0x1d0a002c0f50009 0x1ca408f8697121e 0x4603180108103 0x30ac05785591255) (w 0x129414f824e80c7 0x1a414a800915a2 0x13600b8033009a 0x1a625c80171289)))) (q (q (q (w 0x18d429b82a70ae9 0xdac250818f0002 0x626c888d0a22 0xa43db87bf0dde) (w 0x1564407864d0cce 0x1342b0824100d2 0x12e4016806304be 0x71a014c0af007a)) (q (w 0x1a625c8029002e 0x1ff40a680110225 0x218c2ef81a30036 0xa5416c89111186) (w 0x1340b2818d0122 0x1c043f582410066 0x43fc40118aa6 0x1fac38087e30022))) (q (q (w 0x203c2a9864d0cce 0x12e4034832d0482 0xa4031802d007a 0x242a440019856) (w 0x2b3a004c033159a 0x6012800f0002 0x17a008c5590815 0x3c008401b80b6)) (q (w 0xa627e80c68023 0x36006809d0035 0x4032825f017d 0x1362ac8b628037) (w 0x2fc014c2cd0052 0xb425c878f0036 0x401e84b9001a 0x6e5ea8010801b))))) (q (q (q (q (w 0xb4014400d801a 0x27c02880350066 0x4400684b9017e 0x7400f400d8002) (w 0x4006804d0062 0x40c487de8003 0xb416684b9009a 0x1d2000c01b017e)) (q (w 0x4540898085016a 0x2514033400d8002 0x6e55b802e8023 0x132a00fca0b0079) (w 0x41398299087a 0x4543fe85df0102 0x23c44b88410aba 0x6e44c801b005e))) (q (q (w 0x1ff42ef82db15c9 0x19a014c01b001a 0xa4000801b1776 0xd6408800c8053) (w 0x6a026c00f1421 0x4600780010022 0xf403a836500a9 0x42028c001006e)) (q (w 0x2aa02ac01b006a 0x21403783bf00f6 0x10c21180450aea 0x624439836b1146) (w 0x3dc2ee82ab0bc2 0x1b2400a800b0d22 0x14440837d000e 0x19c369825f0012)))) (q (q (q (w 0x400185610da2 0x6c0288029001e 0x1b1c3368011005a 0xe02a88af00aa) (w 0x6403f8af900e9 0x1fa003c001006e 0x14c5ed802310a2 0xf402482fd02c6)) (q (w 0x111a004c001006e 0xc57288ab09fa 0x3c0a583908017 0x17448d806a8023) (w 0xfc0e28041012a 0x64003807f00f2 0x4401b8003007a 0xdb445240158002))) (q (q (w 0xc01680090262 0x26000801100ce 0x1a9c3e085810921 0x179c312817d06da) (w 0x2d401382db0bc2 0x14033803700ea 0x4400a80090002 0x15a002c0030016)) (q (w 0xa54004c01d1122 0x1404f807713ca 0x44005800300e6 0x1600a803d0002) (w 0x1200ac9bf00d9 0x1041404005801e 0xdc00c800700fe 0x244f240198002)))))) (q (q (q (q (w 0x6403984930086 0xcc016807d052a 0x4400580030056 0x26002803d0002) (w 0x1cc4f28c510085 0xf401b8059000e 0x8e416740078002 0x1e403881c50076)) (q (w 0xf4000803700fe 0x5402b4007800e 0x10a00ac03d0002 0x7401889e5087e) (w 0x240038073002a 0x4400580030002 0x2b4001c025000a 0xac00b84fd0722))) (q (q (w 0x111a001c0250006 0x10c14a808510c6 0x7840ce8171009e 0x342d885c703be) (w 0x225a002c06706b2 0x3c541804b003e 0x456f8066800f 0x19a004c007006a)) (q (w 0x243658001009a 0xf641394007800e 0x1c42080030002 0xddc1cd80608013) (w 0x13641fd808b0aea 0x218c4f6873d0126 0x203c15585470cce 0x1cec34b87430dc2)))) (q (q (q (w 0x157436f8737023e 0x24016802f112e 0x1c001826f04ce 0xa003c8991082) (w 0x14003400984c2 0x16007803d0002 0x140038009115d 0x4c09b8002800b)) (q (w 0x382003c841000a 0x98400e80310312 0x1c04c804300ea 0x60018001000a) (w 0x4c0018021008d 0xe17a80018002 0x1cb2002c2f30001 0x42ae85590072))) (w 0x2001c003000a 0x30efa 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2576518 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1232 u72 72),(R Z2326 u125 125),Z3684⟩,⟨(R Z509 u66 66),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨Z718,(R u98 Z1735 98),(R u127 Z2841 127),Z4013⟩,⟨(R u115 Z953 115),Z2076,Z3223,Z4084⟩⟩,⟨⟨(R u65 Z126 65),Z1282,Z2345,Z3760⟩,⟨(R Z560 u107 107),Z1507,(R (R Z2671 u36 36) u51 51),Z3949⟩,⟨Z763,(R (R Z1850 u68 68) u104 104),(R u59 Z2914 59),Z4031⟩,⟨Z1038,(R u98 Z2148 98),Z3339,Z4106⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2371,Z3814⟩,⟨Z626,Z1539,Z2729,Z3967⟩,⟨Z822,Z1898,Z2997,Z4048⟩,⟨(R u18 Z1083 18),Z2224,Z3505,Z4124⟩⟩,⟨⟨Z406,(R u92 Z1430 92),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3873⟩,⟨Z657,(R u92 Z1644 92),Z2782,Z3984⟩,⟨(R u82 Z903 82),(R Z2006 u104 104),Z3071,Z4066⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2294,Z3615,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1236,Z2330,Z3703⟩,⟨Z517,Z1479,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z723,(R u98 Z1740 98),(R u127 (R u115 Z2849 115) 127),Z4018⟩,⟨(R u115 Z963 115),Z2096,(R (R Z3227 u125 125) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z130 65),Z1287,Z2357,Z3764⟩,⟨Z569,Z1515,(R u115 Z2681 115),Z3953⟩,⟨(R Z774 u95 95),Z1867,Z2948,Z4035⟩,⟨Z1053,(R u98 Z2157 98),Z3452,Z4111⟩⟩,⟨⟨Z340,(R u92 Z1369 92),Z2378,Z3829⟩,⟨Z633,Z1545,Z2736,Z3971⟩,⟨(R Z828 u72 72),(R u40 (R u34 Z1906 34) 40),Z3004,Z4052⟩,⟨(R u82 Z1109 82),Z2233,Z3542,Z4129⟩⟩,⟨⟨(R u65 Z437 65),(R u92 Z1437 92),Z2474,Z3881⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),Z2789,Z3992⟩,⟨(R u82 Z910 82),Z2010,(R u92 Z3112 92),Z4070⟩,⟨(R Z1177 u95 95),(R (R Z2302 u47 47) u61 61),Z3619,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1262,Z2335,Z3735⟩,⟨Z525,(R (R Z1497 u95 95) u125 125),(R u115 Z2632 115),Z3940⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u115 Z1778 115),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4022⟩,⟨(R u82 Z997 82),(R Z2114 u107 107),Z3317,Z4098⟩⟩,⟨⟨(R u65 Z221 65),(R u92 (R u82 Z1316 82) 92),Z2362,Z3793⟩,⟨(R u92 Z603 92),Z1529,Z2692,Z3958⟩,⟨Z806,Z1880,(R (R Z2961 u123 123) u125 125),(R Z4039 u107 107)⟩,⟨Z1063,(R u59 Z2178 59),Z3464,(R Z4115 u107 107)⟩⟩,⟨⟨Z344,(R u92 Z1421 92),(R u127 Z2416 127),Z3848⟩,⟨Z647,Z1606,(R Z2750 u125 125),Z3976⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),Z3017,Z4056⟩,⟨(R u82 Z1119 82),Z2262,Z3589,Z4134⟩⟩,⟨⟨(R u65 Z446 65),(R u92 Z1441 92),(R (R Z2487 u104 104) u128 128),Z3922⟩,⟨Z668,(R u98 (R u65 Z1692 65) 98),Z2799,(R Z3996 u107 107)⟩,⟨Z917,(R u40 (R u8 Z2021 8) 40),Z3177,Z4076⟩,⟨Z1210,Z2309,Z3635,Z4163⟩⟩⟩,⟨⟨⟨Z88,Z1273,Z2341,Z3745⟩,⟨Z544,Z1502,(R (R u115 Z2644 115) u123 123),Z3945⟩,⟨Z752,(R Z1794 u107 107),(R (R Z2909 u104 104) u128 128),Z4026⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),Z3328,Z4102⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1325 82) 92),Z2367,Z3803⟩,⟨Z620,Z1534,(R (R Z2721 u55 55) u61 61),Z3963⟩,⟨Z813,Z1888,Z2989,Z4043⟩,⟨Z1070,(R u59 Z2186 59),Z3493,(R Z4120 u107 107)⟩⟩,⟨⟨(R Z348 u72 72),(R u92 Z1426 92),(R u127 Z2428 127),Z3860⟩,⟨Z652,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2755,Z3980⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,(R u63 (R u59 Z3030 59) 63),Z4062⟩,⟨Z1129,Z2268,Z3596,Z4139⟩⟩,⟨⟨(R u65 Z452 65),(R u92 Z1445 92),Z2539,Z3926⟩,⟨(R Z694 u16 16),(R u34 Z1716 34),Z2805,Z4004⟩,⟨Z948,(R u40 (R u8 Z2031 8) 40),(R (R Z3201 u61 61) u64 64),Z4080⟩,⟨Z1217,Z2320,Z3661,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1233 u72 72),(R Z2327 u125 125),Z3686⟩,⟨(R Z510 u66 66),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨Z720,(R u98 Z1736 98),(R u127 (R u115 Z2843 115) 127),Z4014⟩,⟨Z960,Z2077,(R (R Z3224 u125 125) u128 128),Z4085⟩⟩,⟨⟨(R u65 Z127 65),Z1283,Z2348,Z3761⟩,⟨(R Z562 u107 107),Z1509,(R u115 Z2678 115),(R Z3950 u107 107)⟩,⟨Z765,Z1852,Z2922,Z4032⟩,⟨Z1039,(R u98 Z2151 98),Z3341,Z4107⟩⟩,⟨⟨Z244,(R u59 Z1356 59),Z2374,Z3816⟩,⟨Z628,Z1540,Z2730,Z3968⟩,⟨(R Z824 u72 72),Z1900,Z2998,Z4049⟩,⟨(R u82 Z1103 82),Z2227,Z3536,Z4125⟩⟩,⟨⟨(R u1 Z417 1),(R u92 Z1432 92),Z2462,Z3874⟩,⟨Z658,(R (R Z1656 u95 95) u128 128),Z2783,Z3986⟩,⟨(R u82 Z906 82),(R Z2007 u104 104),(R u59 Z3074 59),Z4067⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3616,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1247,Z2331,Z3706⟩,⟨Z518,Z1490,(R u115 Z2621 115),Z3937⟩,⟨Z724,(R u98 Z1742 98),(R u127 (R u115 Z2850 115) 127),Z4019⟩,⟨Z964,Z2100,(R Z3229 u128 128),Z4094⟩⟩,⟨⟨(R Z139 u68 68),Z1288,Z2358,Z3765⟩,⟨(R (R Z588 u16 16) u28 28),Z1516,(R u115 Z2682 115),Z3954⟩,⟨(R Z775 u95 95),Z1874,Z2958,Z4036⟩,⟨Z1057,(R u98 Z2160 98),Z3456,Z4112⟩⟩,⟨⟨Z341,(R u92 Z1370 92),Z2379,Z3830⟩,⟨Z634,Z1546,Z2739,Z3972⟩,⟨(R Z829 u72 72),(R u34 Z1910 34),Z3013,Z4053⟩,⟨(R u82 Z1113 82),Z2236,Z3543,Z4130⟩⟩,⟨⟨(R u65 Z440 65),(R u92 Z1438 92),(R (R Z2482 u104 104) u128 128),Z3918⟩,⟨Z665,(R u34 (R u1 Z1668 1) 34),Z2793,Z3993⟩,⟨(R u82 Z912 82),(R u40 Z2014 40),(R u92 Z3113 92),Z4072⟩,⟨(R Z1179 u95 95),Z2303,Z3620,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1265,Z2336,Z3738⟩,⟨Z530,(R (R Z1499 u95 95) u125 125),(R u115 Z2633 115),Z3941⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1779,Z2898,(R Z4023 u107 107)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2117,Z3318,Z4099⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),Z2363,Z3794⟩,⟨(R Z613 u68 68),Z1530,Z2699,Z3959⟩,⟨Z807,Z1881,(R (R Z2964 u123 123) u125 125),Z4040⟩,⟨Z1064,(R u59 Z2180 59),Z3465,(R Z4116 u107 107)⟩⟩,⟨⟨Z345,(R u92 Z1423 92),(R u127 Z2418 127),Z3849⟩,⟨Z648,(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),(R Z2751 u125 125),Z3977⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1938 98),(R u63 (R u59 Z3019 59) 63),Z4058⟩,⟨(R u82 Z1120 82),Z2265,Z3591,Z4136⟩⟩,⟨⟨(R u65 Z447 65),(R u92 Z1442 92),Z2488,Z3923⟩,⟨Z669,(R u98 (R u65 Z1694 65) 98),Z2800,Z3997⟩,⟨Z922,(R u40 Z2025 40),(R (R Z3198 u61 61) u64 64),Z4077⟩,⟨Z1212,Z2311,Z3637,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1274,Z2342,Z3756⟩,⟨Z546,Z1503,(R (R u115 Z2645 115) u123 123),Z3946⟩,⟨Z754,(R u98 Z1827 98),(R (R Z2910 u104 104) u128 128),Z4027⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u34 Z2134 34),Z3331,(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u82 Z1328 82) 92),Z2368,Z3806⟩,⟨Z621,Z1535,(R (R Z2722 u55 55) u61 61),Z3964⟩,⟨Z815,Z1892,Z2992,Z4045⟩,⟨Z1072,(R u59 Z2190 59),Z3495,(R Z4121 u107 107)⟩⟩,⟨⟨(R Z349 u72 72),(R u92 Z1427 92),(R Z2430 u107 107),Z3861⟩,⟨Z653,(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),Z2776,Z3981⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z1984 u7 7) u47 47) u55 55),(R u63 (R u59 Z3031 59) 63),Z4063⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2269,Z3602,Z4140⟩⟩,⟨⟨Z471,(R u92 Z1446 92),(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨(R (R Z695 u6 6) u16 16),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u127 Z2834 127),Z4009⟩,⟨(R u115 Z950 115),Z2064,Z3220,(R Z4081 u107 107)⟩,⟨Z1223,(R Z2323 u125 125),Z3665,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1234 u72 72),(R Z2328 u125 125),Z3688⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z721,(R u98 Z1737 98),(R u127 Z2846 127),Z4016⟩,⟨(R u115 Z961 115),Z2083,(R (R Z3225 u125 125) u128 128),Z4086⟩⟩,⟨⟨(R u65 Z128 65),Z1285,Z2355,Z3762⟩,⟨(R Z564 u107 107),Z1510,(R u115 Z2679 115),Z3951⟩,⟨(R Z771 u95 95),Z1854,(R u59 Z2926 59),Z4033⟩,⟨Z1051,(R u98 Z2152 98),Z3434,Z4109⟩⟩,⟨⟨Z293,(R u59 Z1357 59),Z2375,Z3823⟩,⟨Z630,Z1541,Z2732,Z3969⟩,⟨(R Z825 u72 72),Z1901,Z3001,Z4050⟩,⟨(R u82 Z1107 82),Z2229,Z3538,Z4126⟩⟩,⟨⟨(R u1 Z426 1),(R u92 Z1433 92),Z2465,Z3875⟩,⟨Z660,Z1659,Z2787,Z3988⟩,⟨(R u82 Z907 82),(R Z2008 u104 104),(R (R Z3097 u28 28) u64 64),(R Z4068 u107 107)⟩,⟨Z1156,(R (R Z2299 u47 47) u61 61),Z3617,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,Z2332,Z3724⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),(R u115 Z2624 115),Z3938⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 (R Z1745 u66 66) 98),(R u127 Z2852 127),Z4020⟩,⟨Z970,Z2109,(R u127 Z3260 127),Z4095⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),Z2359,Z3771⟩,⟨(R u92 Z594 92),Z1526,Z2690,Z3956⟩,⟨(R Z776 u95 95),Z1875,(R (R Z2959 u123 123) u125 125),Z4037⟩,⟨Z1058,(R u98 Z2163 98),Z3460,Z4113⟩⟩,⟨⟨Z342,(R u92 Z1375 92),Z2380,Z3832⟩,⟨Z645,Z1547,(R Z2747 u125 125),Z3973⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1917 34) 40),Z3015,(R Z4054 u107 107)⟩,⟨(R u82 Z1114 82),Z2242,Z3559,Z4131⟩⟩,⟨⟨(R u65 Z441 65),(R u92 Z1439 92),(R (R Z2485 u104 104) u128 128),Z3919⟩,⟨Z666,(R u34 (R u1 Z1669 1) 34),Z2794,Z3994⟩,⟨(R u82 Z914 82),(R u40 Z2019 40),(R u92 Z3117 92),Z4074⟩,⟨(R Z1180 u95 95),Z2306,Z3632,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1268,Z2338,Z3739⟩,⟨Z531,Z1500,(R (R u115 Z2641 115) u123 123),Z3943⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u115 Z1782 115),(R (R Z2906 u104 104) u128 128),Z4024⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3325,Z4100⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),Z2364,Z3800⟩,⟨Z618,Z1532,Z2700,Z3960⟩,⟨Z809,Z1886,Z2965,Z4041⟩,⟨Z1065,(R u59 Z2184 59),Z3467,(R Z4117 u107 107)⟩⟩,⟨⟨Z346,(R u92 Z1424 92),(R u127 Z2422 127),Z3854⟩,⟨Z650,(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R Z2752 u125 125),Z3978⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),(R u63 (R u59 Z3024 59) 63),Z4060⟩,⟨(R u82 Z1121 82),Z2266,Z3594,Z4137⟩⟩,⟨⟨(R u65 Z449 65),(R u92 Z1443 92),(R Z2512 u51 51),Z3924⟩,⟨Z670,(R u98 (R u65 Z1695 65) 98),Z2802,Z3998⟩,⟨Z934,(R u40 (R u8 Z2026 8) 40),(R (R Z3199 u61 61) u64 64),Z4078⟩,⟨Z1213,Z2313,Z3639,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1277,Z2343,Z3758⟩,⟨Z550,Z1504,(R (R u115 Z2646 115) u123 123),Z3947⟩,⟨Z757,(R u98 Z1828 98),(R (R Z2911 u104 104) u128 128),Z4029⟩,⟨Z1023,(R u34 Z2137 34),Z3335,Z4104⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1329 82) 92),Z2369,Z3808⟩,⟨Z622,Z1536,(R (R Z2724 u55 55) u61 61),Z3965⟩,⟨Z816,Z1893,Z2994,Z4046⟩,⟨Z1074,(R Z2192 u47 47),Z3496,(R Z4122 u107 107)⟩⟩,⟨⟨(R Z350 u72 72),(R u92 Z1428 92),Z2435,Z3866⟩,⟨Z654,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z2779,Z3982⟩,⟨(R u82 Z901 82),Z1995,(R u63 (R u59 Z3037 59) 63),Z4064⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2271 u107 107),Z3613,Z4144⟩⟩,⟨⟨Z497,Z1447,(R u34 (R u18 Z2557 18) 34),Z3928⟩,⟨Z701,(R u98 Z1731 98),(R u127 (R u115 Z2837 115) 127),Z4010⟩,⟨Z951,Z2065,Z3221,(R Z4082 u107 107)⟩,⟨Z1226,Z2324,Z3670,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z2329,Z3697⟩,⟨Z513,Z1478,(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨Z722,(R u98 Z1739 98),(R u127 Z2847 127),Z4017⟩,⟨(R u115 Z962 115),Z2088,(R (R Z3226 u125 125) u128 128),Z4090⟩⟩,⟨⟨(R u65 Z129 65),Z1286,Z2356,Z3763⟩,⟨Z565,Z1513,(R u115 Z2680 115),Z3952⟩,⟨(R Z773 u95 95),Z1866,Z2947,Z4034⟩,⟨Z1052,(R u98 Z2154 98),Z3451,Z4110⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u59 Z1361 59),Z2377,Z3826⟩,⟨Z632,Z1542,Z2733,(R Z3970 u107 107)⟩,⟨(R Z827 u72 72),Z1903,Z3003,Z4051⟩,⟨(R u82 Z1108 82),Z2230,Z3540,Z4128⟩⟩,⟨⟨(R u65 Z434 65),(R u92 Z1436 92),Z2468,Z3879⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),Z2788,Z3991⟩,⟨(R u82 Z909 82),(R Z2009 u104 104),Z3111,Z4069⟩,⟨Z1161,(R (R Z2300 u47 47) u61 61),Z3618,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1259,Z2333,Z3733⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R u115 Z2630 115),Z3939⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z1746,Z2859,Z4021⟩,⟨(R u18 Z974 18),(R Z2112 u107 107),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4096⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1306 18),Z2361,Z3773⟩,⟨Z595,Z1528,Z2691,Z3957⟩,⟨Z804,Z1877,(R (R Z2960 u123 123) u125 125),Z4038⟩,⟨Z1059,(R u59 Z2173 59),Z3462,(R Z4114 u107 107)⟩⟩,⟨⟨Z343,(R (R Z1393 u95 95) u123 123),(R u127 Z2411 127),Z3847⟩,⟨Z646,Z1552,(R Z2748 u125 125),Z3974⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z3016,Z4055⟩,⟨(R u82 Z1115 82),Z2261,Z3561,Z4132⟩⟩,⟨⟨(R u65 Z443 65),(R u92 Z1440 92),(R (R Z2486 u104 104) u128 128),Z3921⟩,⟨Z667,(R u98 (R u65 Z1689 65) 98),Z2795,(R Z3995 u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u8 Z2020 8) 40),(R (R Z3118 u123 123) u128 128),Z4075⟩,⟨(R Z1181 u95 95),Z2307,Z3633,Z4162⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1271,Z2339,Z3741⟩,⟨Z541,Z1501,(R (R u115 Z2642 115) u123 123),Z3944⟩,⟨Z751,(R u115 Z1791 115),(R Z2907 u128 128),Z4025⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u34 Z2125 34),Z3327,Z4101⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),Z2365,Z3801⟩,⟨Z619,Z1533,Z2710,Z3962⟩,⟨Z810,Z1887,Z2971,Z4042⟩,⟨Z1069,Z2185,Z3488,(R Z4119 u107 107)⟩⟩,⟨⟨(R Z347 u72 72),(R u92 Z1425 92),(R u127 Z2424 127),Z3855⟩,⟨Z651,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2753,Z3979⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),(R u63 (R u59 Z3025 59) 63),Z4061⟩,⟨Z1126,Z2267,Z3595,Z4138⟩⟩,⟨⟨(R u65 Z450 65),(R u92 Z1444 92),(R u115 Z2525 115),Z3925⟩,⟨Z671,(R u34 Z1715 34),Z2804,Z4000⟩,⟨(R Z941 u51 51),(R u40 (R u8 Z2027 8) 40),(R (R Z3200 u61 61) u64 64),Z4079⟩,⟨Z1215,Z2315,Z3641,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1280,Z2344,Z3759⟩,⟨Z555,Z1506,Z2647,Z3948⟩,⟨Z759,(R u98 Z1839 98),Z2912,Z4030⟩,⟨Z1025,(R u98 Z2145 98),Z3337,Z4105⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2370,Z3809⟩,⟨Z624,Z1538,(R (R Z2726 u55 55) u61 61),Z3966⟩,⟨Z819,Z1894,Z2995,Z4047⟩,⟨Z1076,Z2223,Z3498,(R Z4123 u107 107)⟩⟩,⟨⟨(R Z351 u72 72),(R u92 Z1429 92),(R u40 Z2446 40),Z3868⟩,⟨Z656,(R u92 Z1643 92),Z2781,Z3983⟩,⟨(R u82 Z902 82),(R Z2005 u104 104),(R u59 (R Z3042 u51 51) 59),Z4065⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2276,Z3614,Z4146⟩⟩,⟨⟨Z498,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),(R Z3929 u107 107)⟩,⟨Z713,(R u98 Z1732 98),(R u127 Z2840 127),Z4012⟩,⟨(R u115 Z952 115),Z2070,Z3222,Z4083⟩,⟨(R Z1229 u72 72),(R Z2325 u125 125),Z3680,(R Z1229 u72 72)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
