import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2576697 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1884195) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 8043708269824413548682) (lf 134156727894194)) (node (node (lf 114910844559501) (lf 138551351017536) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446957) (lf 118211795902611) (lf 3522847)) (node (node (lf 102814874558611) (lf 1982694) (lf 102814874558611) (lf 102814874558611)) (lf 4362543129) (lf 68725718605853) (lf 3309923)) (node (lf 53330676293649) (lf 869298094524989600) (lf 7584161833) (lf 14362542104))) (node (node (node (lf 13355786375) (lf 119858445107246) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 15906513101) (lf 860217)) (node (node (lf 5570453523) (lf 16107724912) (lf 5570453523) (lf 5570453523)) (lf 132503030800529) (lf 16443416787) (lf 3522863)) (node (lf 8043618171440365453450) (lf 11584825526706189451290) (lf 123709890928797) (lf 3539313)) (node (lf 106113677861009) (lf 1876169) (lf 129207851638955) (lf 105563585773596))) (node (node (node (lf 10403029131) (lf 15033876576) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 62128917192783) (lf 139104664395965)) (node (node (lf 17044108140563) (lf 15034138720) (lf 17044108140563) (lf 17044108140563)) (lf 8929061900174174208146) (lf 6510288981) (lf 3178821)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 1585320401323098144) (lf 85771570872336)) (node (lf 10773348927599370633250) (lf 127008023044231) (lf 132507057873069) (lf 12215107614))) (node (node (node (lf 918828892453707914) (lf 15436562490) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417126) (lf 132506252353741) (lf 3350935)) (node (node (lf 972878685320454280) (lf 15369764960) (lf 972878685320454280) (lf 972878685320454280)) (lf 12685058197) (lf 1558295504352788506) (lf 3359067)) (node (lf 35736342749213) (lf 9298023808194401697964) (lf 1876069) (lf 15436218384)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 1657386792259289136) (lf 11677319203)))) (node (node (node (node (lf 1597575) (lf 16107044899) (lf 1597575) (lf 1597575)) (lf 15637749897) (lf 1679437) (lf 8389566549)) (node (node (lf 936836693155217544) (lf 1753283) (lf 936836693155217544) (lf 936836693155217544)) (lf 62126769446929) (lf 120410953375891) (lf 3309861)) (node (node (lf 120409073885339) (lf 138554169589866) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 53332555702301) (lf 3457387)) (node (lf 123705863954589) (lf 680003) (lf 128108608430249) (lf 15369175064))) (node (node (node (lf 92918464454791) (lf 15436464174) (lf 92918464454791) (lf 92918464454791)) (lf 129205167055019) (lf 15906480269) (lf 1693417238545760312)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 1378130076700524562) (lf 14564368533) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 139103053717661) (lf 3424633)) (node (lf 8265006124671490523280) (lf 1026937276964864194) (lf 129207784521898) (lf 14362574876))) (node (node (node (lf 13624369291) (lf 15704965226) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 62128917192777) (lf 2072769)) (node (node (lf 48932092846101) (lf 15705227370) (lf 48932092846101) (lf 48932092846101)) (lf 4094107701) (lf 119311441764505) (lf 3342661)) (node (lf 1302559) (lf 106115557187765) (lf 15101305041) (lf 95667175669776)) (node (lf 1417385) (lf 1646665) (lf 139104396091597) (lf 13087522846))) (node (node (node (lf 5301854225) (lf 138550948364346) (lf 5301854225) (lf 5301854225)) (lf 11812593834) (lf 123709085524113) (lf 3383707)) (node (node (lf 50029859676187) (lf 16242180192) (lf 50029859676187) (lf 50029859676187)) (lf 101717107957927) (lf 120410684874907) (lf 3539291)) (node (lf 53328528793625) (lf 35738222010417) (lf 1876195) (lf 138548129792016)) (node (lf 127005875364007) (lf 58829174300683) (lf 16175177905) (lf 12483584058)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 5436448781) (lf 139104664576181)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 8929206032956583854226) (lf 3326247)) (node (lf 120407194820747) (lf 864792845495992488) (lf 139103322218715) (lf 3309933)) (node (lf 106113677910161) (lf 1728707) (lf 1925227) (lf 16241590296))) (node (node (node (lf 110511187435657) (lf 138550143057966) (lf 110511187435657) (lf 110511187435657)) (lf 8633859947400709554314) (lf 114363102478534) (lf 1711436585662906428)) (node (node (lf 15944596496403) (lf 13825253454) (lf 15944596496403) (lf 15944596496403)) (lf 102816485367955) (lf 9003002018649834406036) (lf 3522875)) (node (lf 121506572230797) (lf 102816283967642) (lf 9298167940976811344028) (lf 3375485)) (node (lf 811043) (lf 127007486189767) (lf 68726792478765) (lf 15436316700))) (node (node (node (lf 86321394720907) (lf 105565599039546) (lf 86321394720907) (lf 86321394720907)) (lf 11879686285) (lf 132505178595533) (lf 138554573062336)) (node (node (lf 119309428007061) (lf 123159932829786) (lf 119309428007061) (lf 119309428007061)) (lf 93091568025198314593337364) (lf 123709622493337) (lf 3408207)) (node (lf 10738720922) (lf 139100906021045) (lf 1013430876934635680) (lf 9664225296)) (node (lf 1876141) (lf 15638012103) (lf 9298240007367613317292) (lf 123155906297886))) (node (node (node (lf 5301854215) (lf 14362869824) (lf 5301854215) (lf 5301854215)) (lf 35737416622125) (lf 8855378520966094717072) (lf 3277079)) (node (node (lf 50031738740763) (lf 15705350250) (lf 50031738740763) (lf 50031738740763)) (lf 101167352135846) (lf 120960977551514) (lf 3440993)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 128108608413863) (lf 10939990040)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 132506789224625) (lf 13825064995)))) (node (node (node (node (lf 188423) (lf 11677491246) (lf 188423) (lf 188423)) (lf 90068884478223274941366282) (lf 14832738507) (lf 958569)) (node (node (lf 3422740499) (lf 1884355) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 5973385237) (lf 3359023)) (node (lf 6862900449933387776138) (lf 33539064422427) (lf 139103053766861) (lf 3408241)) (node (lf 106113677893785) (lf 1646787) (lf 1630362445917274154) (lf 10940022812))) (node (node (node (lf 1138699) (lf 1597622) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 13893189830) (lf 16980549821)) (node (node (lf 99516339658901) (lf 131955220676686) (lf 99516339658901) (lf 99516339658901)) (lf 133603213631667) (lf 118761685926086) (lf 3473729)) (node (lf 121506572181645) (lf 35738222026781) (lf 1843297) (lf 3506557)) (node (lf 1859747) (lf 127007083520135) (lf 110016824868412175078228012) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 14362820666) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 114912858284177) (lf 3227907)) (node (node (lf 828750302635262088) (lf 128657491050586) (lf 828750302635262088) (lf 828750302635262088)) (lf 16443154611) (lf 1794139) (lf 3162451)) (node (lf 1302682) (lf 106115557138589) (lf 133606435250403) (lf 119856431841296)) (node (lf 1324080283297005574) (lf 14027399305) (lf 62129454063665) (lf 128653464518686))) (node (node (node (lf 1187857) (lf 15436611648) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 1728595) (lf 3522845)) (node (node (lf 87421711769747) (lf 1982693) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542169) (lf 53332555817037) (lf 3539297)) (node (lf 53330676293661) (lf 12953559217) (lf 127558852591782) (lf 105563317338136)) (node (lf 12416524455) (lf 120410416439435) (lf 134706483716275) (lf 14630469667))))) (node (node (node (node (node (lf 1138823) (lf 1884323) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 8634004080183119200394) (lf 134156727763122)) (node (node (lf 114910844559497) (lf 13825065027) (lf 114910844559497) (lf 114910844559497)) (lf 62125695672337) (lf 133605361361107) (lf 3178789)) (node (node (lf 120407060603027) (lf 16913318012) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 68725987057749) (lf 3342691)) (node (lf 88521357631641) (lf 1597507) (lf 62129453998121) (lf 119856968712216))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 14027432077) (lf 729145)) (node (node (lf 10403094675) (lf 1982531) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320616) (lf 14295916693) (lf 3162419)) (node (lf 8043618172539877081226) (lf 1414162721943142426) (lf 139103322218701) (lf 3178869)) (node (lf 123705863905425) (lf 1745101) (lf 129758144512202) (lf 10469531676))) (node (node (node (lf 11476770955) (lf 1491045) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 53331750412305) (lf 1139544861982818492)) (node (node (lf 17044108140551) (lf 1753189) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 6510288969) (lf 3195205)) (node (lf 8117414157133615939724) (lf 68723839311925) (lf 1585320401323032608) (lf 86871082516496)) (node (lf 1384611) (lf 7896134315035445444742) (lf 139104127639757) (lf 102265185058846))) (node (node (node (lf 5301739531) (lf 128655343566906) (lf 5301739531) (lf 5301739531)) (lf 97318524510375) (lf 123709085556881) (lf 3482023)) (node (node (lf 7969822190145161560200) (lf 15436873824) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16443220149) (lf 121510733439179) (lf 3391835)) (node (lf 53328528793629) (lf 9298010295745849426076) (lf 827491) (lf 128652524994576)) (node (lf 127005875314855) (lf 1663051) (lf 16175177961) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 6241755211) (lf 8389566517)) (node (node (lf 936845489248239752) (lf 14630469699) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751783085) (lf 133605092909203) (lf 3326245)) (node (node (lf 102815008776339) (lf 16242311280) (lf 102815008776339) (lf 102815008776339)) (lf 101717107875993) (lf 68725987057693) (lf 3506539)) (node (lf 88521357598865) (lf 811075) (lf 8855486620552901755048) (lf 15436283928))) (node (node (node (lf 110510650499207) (lf 128654538260526) (lf 110510650499207) (lf 110510650499207)) (lf 129204361715851) (lf 8707854109071898132620) (lf 2072701)) (node (node (lf 14161240211) (lf 14362984526) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 16443482325) (lf 3391803)) (node (lf 121506840682651) (lf 103366643826858) (lf 139103053652125) (lf 3449251)) (node (lf 319523) (lf 1630279) (lf 1941613) (lf 119857237147676))) (node (node (node (lf 13624500363) (lf 16107618416) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 53331750363153) (lf 1974497)) (node (node (lf 119307817394325) (lf 16107880560) (lf 119307817394325) (lf 119307817394325)) (lf 3825639445) (lf 123709622509769) (lf 3211591)) (node (lf 2080595991) (lf 106115557187757) (lf 15101304993) (lf 12214992912)) (node (lf 1482921) (lf 5973352521) (lf 139104396091565) (lf 113260301500446))) (node (node (node (lf 5301985297) (lf 12885450816) (lf 5301985297) (lf 5301985297)) (lf 11812593830) (lf 132505178546321) (lf 3162383)) (node (node (lf 50031738724379) (lf 138553498501216) (lf 50031738724379) (lf 50031738724379)) (lf 101167352135846) (lf 120960977617098) (lf 3318163)) (node (lf 35736342749201) (lf 35737953509409) (lf 1908965) (lf 85772107743256)) (node (lf 127005338427527) (lf 120410416455883) (lf 132507057660081) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 12215238702) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 7315628109) (lf 134706483601589)) (node (node (lf 1204243) (lf 1876035) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 1744981) (lf 3244331)) (node (lf 120409073901723) (lf 833265998702641304) (lf 123709890977949) (lf 3342701)) (node (lf 123705863954577) (lf 1859779) (lf 59930565173323) (lf 138548666662936))) (node (node (node (lf 110512261177481) (lf 12483739706) (lf 110512261177481) (lf 110512261177481)) (lf 8633913990596238000266) (lf 114363102478534) (lf 1711436585126035516)) (node (node (lf 10182981059645284720658) (lf 15369617486) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133603213615283) (lf 119311441748167) (lf 3350935)) (node (lf 121508719730843) (lf 1548349) (lf 9298167940976811278492) (lf 3391869)) (node (lf 1368227) (lf 113812943986823) (lf 68727060930637) (lf 128653330300956))) (node (node (node (lf 95117487743115) (lf 12482797626) (lf 95117487743115) (lf 95117487743115)) (lf 15906250925) (lf 114912858316945) (lf 3162371)) (node (node (lf 119307817394313) (lf 14630559834) (lf 119307817394313) (lf 119307817394313)) (lf 12416622771) (lf 123709622395033) (lf 3457359)) (node (lf 10738720922) (lf 103916399599773) (lf 1859683) (lf 13087408144)) (node (lf 1876149) (lf 13490512009) (lf 1974385) (lf 10604027934))) (node (node (node (lf 5301985287) (lf 119859653066816) (lf 5301985287) (lf 5301985287)) (lf 62125695688749) (lf 8855446076609906966672) (lf 3244315)) (node (node (lf 50031738707987) (lf 16107044965) (lf 50031738707987) (lf 50031738707987)) (lf 12349530278) (lf 120410617757850) (lf 3473761)) (node (lf 53328528777241) (lf 1441187618644951072) (lf 127008828350631) (lf 95667712540696)) (node (lf 1384489) (lf 120410282221707) (lf 16174948529) (lf 13825761358)))) (node (node (node (node (lf 319495) (lf 13087653934) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 15906480331) (lf 958553)) (node (node (lf 5570224147) (lf 15704342595) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 7852433429) (lf 3408175)) (node (lf 8043492070650799079562) (lf 1414163272303001642) (lf 121510733389981) (lf 3457393)) (node (lf 123705863938201) (lf 1745091) (lf 1630361895557480490) (lf 95667980976156))) (node (node (node (lf 106507) (lf 13825917006) (lf 106507) (lf 106507)) (lf 4094009387) (lf 1712209) (lf 16980484317)) (node (node (lf 117108525703317) (lf 16242032718) (lf 117108525703317) (lf 117108525703317)) (lf 133602945163411) (lf 14497276102) (lf 3506497)) (node (lf 121508719730829) (lf 68723839311931) (lf 53332555800657) (lf 3539325)) (node (lf 434211) (lf 127008023109831) (lf 110016824881924623227781164) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 119859250413626) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 132506252353743) (lf 3260675)) (node (node (lf 972865490711117960) (lf 131956025983066) (lf 972865490711117960) (lf 972865490711117960)) (lf 12685090997) (lf 1558296054712647754) (lf 3277139)) (node (lf 1318945) (lf 106115557073053) (lf 8634112179769926238370) (lf 123154966773776)) (node (lf 100617059377319) (lf 15638143177) (lf 1657386792527921232) (lf 131951999451166))) (node (node (node (lf 3288473613) (lf 128655746220096) (lf 3288473613) (lf 3288473613)) (lf 62126769446959) (lf 1522262859110170642) (lf 3359007)) (node (node (lf 87421711769739) (lf 16913309820) (lf 87421711769739) (lf 87421711769739)) (lf 4362543157) (lf 68725987057755) (lf 3162467)) (node (lf 35736342700049) (lf 12953526449) (lf 127008761233574) (lf 10201096216)) (node (lf 11342766217) (lf 129206509461643) (lf 134706483585203) (lf 14631067738))))) (node (node (node (node (node (lf 1204359) (lf 15704342563) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 8634058123378647646346) (lf 133605831098546)) (node (node (lf 114910844690577) (lf 13826023502) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446953) (lf 133604958691475) (lf 3227941)) (node (node (lf 102814874558603) (lf 131957099724906) (lf 102814874558603) (lf 102814874558603)) (lf 101717107974297) (lf 53332555767837) (lf 3359083)) (node (lf 88521357631633) (lf 581699) (lf 132506789404873) (lf 123155503644696))) (node (node (node (lf 108862792335495) (lf 11677769774) (lf 108862792335495) (lf 108862792335495)) (lf 129204227498123) (lf 15906611405) (lf 7852597337)) (node (node (lf 12013707411) (lf 1982659) (lf 12013707411) (lf 12013707411)) (lf 8855301943827363070096) (lf 14832836821) (lf 3309875)) (node (lf 1286173) (lf 103916399648939) (lf 123709890863261) (lf 3252619)) (node (lf 8265006124671624773776) (lf 1876173) (lf 129758144512170) (lf 13087506460))) (node (node (node (lf 13624254603) (lf 1876150) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 62127843434513) (lf 2072817)) (node (node (lf 1252013892092182534) (lf 1876182) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 3825639475) (lf 6510288921) (lf 3227973)) (node (lf 8117414155484147122316) (lf 68723839311917) (lf 1585320401054597152) (lf 9663963152)) (node (lf 1417379) (lf 8486430125394151096454) (lf 139104127639725) (lf 105563719991326))) (node (node (node (lf 5301739527) (lf 131953878499386) (lf 5301739527) (lf 5301739527)) (lf 96768768688294) (lf 132505178579089) (lf 3514795)) (node (node (lf 1269787) (lf 128657893703776) (lf 1269787) (lf 1269787)) (lf 16443154581) (lf 121510733439131) (lf 3473755)) (node (lf 18144022437905) (lf 9298023808193998979228) (lf 893029) (lf 131951059927056)) (node (lf 127004935774343) (lf 50033081294923) (lf 132507057856721) (lf 1490979)))) (node (node (node (node (lf 1335435) (lf 1982499) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 6241787981) (lf 13724936101521842143284)) (node (node (lf 936845490254913676) (lf 14631329882) (lf 936845490254913676) (lf 936845490254913676)) (lf 97318524526737) (lf 133605361344659) (lf 3162407)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 123709890978005) (lf 3539307)) (node (lf 106113677910169) (lf 1630403) (lf 1049465172316979368) (lf 128653061865496))) (node (node (node (lf 110511187370119) (lf 131953073193006) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 1695823) (lf 1711436585663037532)) (node (node (lf 14161436819) (lf 119860592590926) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 14832803989) (lf 3473723)) (node (lf 86322065875085) (lf 103366643826842) (lf 9298167940976811344076) (lf 3187075)) (node (lf 352291) (lf 1468213065706651654) (lf 68727060930667) (lf 123155772080156))) (node (node (node (lf 909820593553113227) (lf 1982646) (lf 909820593553113227) (lf 909820593553113227)) (lf 15906218155) (lf 62128917192721) (lf 1974465)) (node (node (lf 101715094446217) (lf 1982678) (lf 101715094446217) (lf 101715094446217)) (lf 7852204085) (lf 123709622509721) (lf 3342663)) (node (lf 1288047087694594070) (lf 106115557187741) (lf 15101272273) (lf 102264245534736)) (node (lf 1876137) (lf 14027399367) (lf 9298240007368016167116) (lf 14362591262))) (node (node (node (lf 3154370571) (lf 13087801408) (lf 3154370571) (lf 3154370571)) (lf 11745444006) (lf 132506252353681) (lf 3277077)) (node (node (lf 32437673615379) (lf 1884261) (lf 32437673615379) (lf 32437673615379)) (lf 101167352135846) (lf 990912328639266970) (lf 3375457)) (node (lf 53328528793617) (lf 1441187618913452080) (lf 1941733) (lf 86871619387416)) (node (lf 127005875298439) (lf 129206509478091) (lf 16175145169) (lf 1335363)))) (node (node (node (node (lf 873787397950750854) (lf 102266258800686) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831861259) (lf 7315496973) (lf 1103514964915290292)) (node (node (lf 1543675923) (lf 1876163) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 5973385299) (lf 3309867)) (node (lf 120409073868947) (lf 864792845361676440) (lf 139103053766869) (lf 3285391)) (node (lf 123708011454623) (lf 696393) (lf 1630362445917470794) (lf 86871887822876))) (node (node (node (lf 900812294115631238) (lf 12886392896) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913991695749628042) (lf 13960339658) (lf 16980549869)) (node (node (lf 86321931657363) (lf 15436726350) (lf 86321931657363) (lf 86321931657363)) (lf 133602810945683) (lf 118761685926086) (lf 3375425)) (node (lf 121508719763613) (lf 35738222026805) (lf 9298154428528259072156) (lf 3416479)) (node (lf 1400995) (lf 127008023060679) (lf 68727060930605) (lf 131951865233436))) (node (node (node (lf 95118293049483) (lf 13087752250) (lf 95118293049483) (lf 95118293049483)) (lf 12684992653) (lf 123709085573321) (lf 3187075)) (node (node (lf 119309428072601) (lf 15369715802) (lf 119309428072601) (lf 119309428072601)) (lf 12685058227) (lf 1008925627905638600) (lf 3490127)) (node (lf 10738720922) (lf 139100906021037) (lf 13060772240729089523746) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 14564335817) (lf 62129722695761) (lf 15369224222))) (node (node (node (lf 5301985311) (lf 123158187999296) (lf 5301985311) (lf 5301985311)) (lf 35737416622121) (lf 8855446076609906933904) (lf 3375389)) (node (node (lf 50031738707979) (lf 16108003440) (lf 50031738707979) (lf 50031738707979)) (lf 12282380454) (lf 1810525) (lf 3490145)) (node (lf 35736342732817) (lf 11806208974138999439392) (lf 127558852821190) (lf 12215058456)) (node (lf 3825606697) (lf 129206375243915) (lf 1085497268139327664) (lf 1753123)))) (node (node (node (node (lf 581639) (lf 113261375242286) (lf 581639) (lf 581639)) (lf 96218878664843) (lf 13758980237) (lf 958521)) (node (node (lf 3422773267) (lf 15705071722) (lf 3422773267) (lf 3422773267)) (lf 132503030833297) (lf 14564368595) (lf 3440943)) (node (lf 8043618172539944263826) (lf 1414163272303001626) (lf 139103053766813) (lf 3482023)) (node (lf 106113677893777) (lf 1679561) (lf 130307900334251) (lf 12215091228))) (node (node (node (lf 221195) (lf 1753270) (lf 221195) (lf 221195)) (lf 7315234859) (lf 53331750412365) (lf 16980484285)) (node (node (lf 954862087250813074) (lf 138552290541646) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213598867) (lf 14430126278) (lf 3522881)) (node (lf 6936696433977169445004) (lf 68723570860085) (lf 53332555800609) (lf 3383707)) (node (lf 434217) (lf 118211393151111) (lf 139104396091627) (lf 10940039198))) (node (node (node (lf 112711552868493) (lf 123157785346106) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 123709085573265) (lf 3293443)) (node (node (lf 972878685320454292) (lf 16242131034) (lf 972878685320454292) (lf 972878685320454292)) (lf 12416622741) (lf 1558296054712647706) (lf 3293523)) (node (lf 18144022470681) (lf 139100905971869) (lf 8929260084949279064226) (lf 9664503824)) (node (lf 96218610196615) (lf 14564270217) (lf 1657386792527921200) (lf 16241639454))) (node (node (node (lf 97316510998665) (lf 131954281152576) (lf 97316510998665) (lf 97316510998665)) (lf 62125695688721) (lf 120410953392339) (lf 3408159)) (node (node (lf 102815008792731) (lf 15705358442) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 53332555816989) (lf 3195235)) (node (lf 53328528744465) (lf 12953526433) (lf 1908841) (lf 13087473688)) (node (lf 15637749927) (lf 129207314768011) (lf 133605898215603) (lf 15033720928))))) (node (node (node (node (node (lf 1335431) (lf 15704809578) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 8634058124478159274122) (lf 2007157)) (node (node (lf 792721505079361672) (lf 1753155) (lf 792721505079361672) (lf 792721505079361672)) (lf 62125695639569) (lf 133605361377491) (lf 3260709)) (node (node (lf 120407060603019) (lf 16242262122) (lf 120407060603019) (lf 120407060603019)) (lf 106115288719529) (lf 68725987057741) (lf 3391851)) (node (lf 106113677910173) (lf 614467) (lf 132506789404841) (lf 10201374744))) (node (node (node (lf 84122371432583) (lf 15369355310) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 14832738445) (lf 7047159865)) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 16443449557) (lf 3473717)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 139103322218653) (lf 3375481)) (node (lf 8265006124671624741008) (lf 1876181) (lf 129758144315562) (lf 113260167282716))) (node (node (node (lf 11476885643) (lf 1884342) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 62128917192781) (lf 2072801)) (node (node (lf 1253401) (lf 1884374) (lf 1253401) (lf 1253401)) (lf 3557187605) (lf 123709622509781) (lf 3293509)) (node (lf 8117414157133615890572) (lf 68723839311901) (lf 15101305049) (lf 10939924496)) (node (lf 1482915) (lf 8486466154191170060422) (lf 130307900154029) (lf 10603749406))) (node (node (node (lf 3154370577) (lf 16241868858) (lf 3154370577) (lf 3154370577)) (lf 96768768688294) (lf 132506252353737) (lf 3547567)) (node (node (lf 32437673631771) (lf 131956428636256) (lf 32437673631771) (lf 32437673631771)) (lf 9002857885867424759956) (lf 121510733373595) (lf 3490139)) (node (lf 35736342749209) (lf 1581121) (lf 958565) (lf 16241524752)) (node (lf 100617059360903) (lf 58829979639883) (lf 16175177937) (lf 1491107)))) (node (node (node (node (lf 1597579) (lf 1982627) (lf 1597579) (lf 1597579)) (lf 32438747504683) (lf 7315529805) (lf 139104664576213)) (node (node (lf 936845490254913672) (lf 15033172035) (lf 936845490254913672) (lf 936845490254913672)) (lf 132503030849709) (lf 8043744303020015894674) (lf 3309863)) (node (node (lf 102815008776331) (lf 16913416316) (lf 102815008776331) (lf 102815008776331)) (lf 106115288604825) (lf 123709890977997) (lf 3244397)) (node (lf 123705863954585) (lf 1663171) (lf 1080992018976014504) (lf 131951596797976))) (node (node (node (lf 92919001391241) (lf 16241770542) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 1504246261309063238) (lf 1711436585663037500)) (node (node (lf 945853788618653843) (lf 123159127523406) (lf 945853788618653843) (lf 945853788618653843)) (lf 133602945179827) (lf 16443416725) (lf 3506491)) (node (lf 103914386186389) (lf 103366643761306) (lf 8265136760400524181660) (lf 3219847)) (node (lf 417827) (lf 118211393167559) (lf 62129722712109) (lf 15369207836))) (node (node (node (lf 15944059559947) (lf 16912924796) (lf 15944059559947) (lf 15944059559947)) (lf 12685025453) (lf 123709085573325) (lf 1843393)) (node (node (lf 119307280490633) (lf 16913186940) (lf 119307280490633) (lf 119307280490633)) (lf 7852171285) (lf 119311441666201) (lf 3359055)) (node (lf 10738720922) (lf 103916399665309) (lf 15101272225) (lf 105562780467216)) (node (lf 1482925) (lf 14564270279) (lf 9298240007368016167084) (lf 119857371365406))) (node (node (node (lf 5301854219) (lf 113262583201856) (lf 5301854219) (lf 5301854219)) (lf 1450033) (lf 8855446076609906966728) (lf 3211543)) (node (node (lf 32437673615371) (lf 1884389) (lf 32437673615371) (lf 32437673615371)) (lf 12349530290) (lf 120960977617050) (lf 3408225)) (node (lf 53330676293663) (lf 1441187618913452064) (lf 2007269) (lf 10200834072)) (node (lf 6715398561535624495238) (lf 113813212455051) (lf 16175145137) (lf 1597603)))) (node (node (node (node (lf 1105927) (lf 105564793733166) (lf 1105927) (lf 1105927)) (lf 90067113590792198824411146) (lf 14027432139) (lf 1135041811574325428)) (node (node (lf 5570207763) (lf 1884227) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 7852433491) (lf 3326251)) (node (lf 120409073868939) (lf 1531963) (lf 121510733455517) (lf 3375473)) (node (lf 88521223381137) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 10469269532))) (node (node (node (lf 900812294652502150) (lf 1491011) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 13960339654) (lf 16980549853)) (node (node (lf 99516071190675) (lf 128656685744206) (lf 99516071190675) (lf 99516071190675)) (lf 102816619585683) (lf 14497276114) (lf 3408193)) (node (lf 103914386137229) (lf 35738222026797) (lf 9298167940976408625308) (lf 3473789)) (node (lf 1466531) (lf 118210990497927) (lf 110016382146554406048989228) (lf 16241623068))) (node (node (node (lf 112710479093899) (lf 113262180548666) (lf 112710479093899) (lf 112710479093899)) (lf 15906349229) (lf 132505178595529) (lf 3195139)) (node (node (lf 119309428007049) (lf 15436824666) (lf 119309428007049) (lf 119309428007049)) (lf 12148170901) (lf 1008925627771322520) (lf 3539279)) (node (lf 1310879) (lf 139100906021021) (lf 1594329250314862626) (lf 14362476560)) (node (lf 1368103) (lf 15638077641) (lf 62129722695729) (lf 15436333086))) (node (node (node (lf 9961593105863934033926) (lf 15369502784) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 62125695688745) (lf 8855446076609772716176) (lf 3490077)) (node (node (lf 85231410240267290920763402) (lf 1982565) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1515577) (lf 53332555817045) (lf 3514795)) (node (lf 53328528777233) (lf 12953559225) (lf 127558852821158) (lf 102264782405656)) (node (lf 11879653543) (lf 129207314800843) (lf 134706483716307) (lf 1753251)))) (node (node (node (node (lf 11208302727) (lf 14362722350) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 14832771277) (lf 860249)) (node (node (lf 5570256915) (lf 16107044931) (lf 5570256915) (lf 5570256915)) (lf 106114751733905) (lf 14832804051) (lf 3506479)) (node (lf 8043618172539944263818) (lf 1414163272302936090) (lf 139103322218709) (lf 3506545)) (node (lf 123705863938193) (lf 1745097) (lf 130307900137643) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 14631223386) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 53331750412361) (lf 16980353213)) (node (node (lf 954862087519248530) (lf 14631485530) (lf 954862087519248530) (lf 954862087519248530)) (lf 6863008549520194945170) (lf 1777753) (lf 3547567)) (node (lf 8117288054694580748428) (lf 68723570860077) (lf 1585320401323098192) (lf 83572547584016)) (node (lf 434221) (lf 127007486173319) (lf 132507057873101) (lf 95668115193886))) (node (node (node (lf 774704907479523466) (lf 15369453626) (lf 774704907479523466) (lf 774704907479523466)) (lf 3288719403) (lf 132505178595473) (lf 3326211)) (node (node (lf 972878684850651272) (lf 138553095848026) (lf 972878684850651272) (lf 972878684850651272)) (lf 16443187381) (lf 1558296054712582170) (lf 3342675)) (node (lf 18144022470673) (lf 139100905906333) (lf 8929278099347788546210) (lf 15369109520)) (node (lf 127005338443943) (lf 15638012041) (lf 1657386792527724592) (lf 138549069316126))) (node (node (node (lf 114908697043081) (lf 16241918016) (lf 114908697043081) (lf 114908697043081)) (lf 35737416605713) (lf 133605092925651) (lf 3490079)) (node (node (lf 120407194837147) (lf 16108011632) (lf 120407194837147) (lf 120407194837147)) (lf 4362543145) (lf 68725718605909) (lf 3228003)) (node (lf 53330676293657) (lf 12953460897) (lf 7584161865) (lf 113259898847256)) (node (lf 12416589993) (lf 8634058124478226456770) (lf 134156727894226) (lf 1876003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e2488c4870969 0xa2440b45b98aca 0x9ec3a7491384fa 0x10ba489c9130e92) (w 0xf541d449158882 0x10e421b83ed122f 0x10e41e684349233 0x24761d784ba9237)) (q (w 0x19ea48fc0670ec1 0x248635a867b8e7a 0x13143c54923829a 0x249e39e86b4924b) (w 0x24a647384c50f1d 0x10d2495c0f10299 0x199c35e492d88a6 0x238a497c3730d7b))) (q (q (w 0x1cac3944925924a 0x1cae1ea84d68e53 0x10da498c5590ae9 0x246425d493387ae) (w 0xea248cc56f0c1e 0x1cf434c4935899e 0x24e60b78544926f 0x24ee46b80f110c1)) (q (w 0x1aa249ec67b0dd9 0x2506376893f8e7a 0x250e47f844d0ec1 0x70436386eb0d11) (w 0x211a4a3c397128b 0x87c0f849498776 0xbd417781f903aa 0x169c1de83bb1292)))) (q (q (q (w 0xebc1d483ed0c6a 0xfb42d185f90ade 0x15bc48c83af0752 0x17e6308860f0c6a) (w 0x24660da81b90b49 0x231c1d889330ae9 0xfb41d489190bf2 0x15bc30786350b46)) (q (w 0x1a6649386989297 0x231a4a6c3f709d5 0x17e44a5894f8ab2 0x168a2fcc6351232) (w 0x18d42fc838f0726 0x246617b82ee8bf3 0x10c40f183d70b1d 0x23f41dd857b0aea))) (q (q (w 0x163a4a5c6450ade 0xef421c495183fa 0x23244a5884892a7 0x121c275494b8bf2) (w 0x255e20b891692ab 0x256e25a8959886e 0x15bc4ad83bb11f9 0x17e4464889d0c1e)) (q (w 0xfbc00a495d9296 0x257e1d783bd0752 0x1c5a4b0c417086d 0x15d447e49638e7a) (w 0x25841d4843707ae 0x252c4ae848b12be 0x2274403860f0ade 0x10e24a5c5f91192))))) (q (q (q (q (w 0x156c2fb83bb12b6 0x201c44e88c91296 0x17e6307856f0bf2 0x252e22984590751) (w 0xbd24adc2bb05dd 0x257615d86050ae6 0x9b2340c6670d01 0x834197495f8452)) (q (w 0x259e15c82ee92cb 0xcaa4b4c43b086d 0x9ec1b9496b8572 0x1efc11487c292db) (w 0x25c64a5843092df 0xbb24acc9590871 0x25ce0f18579040e 0x25d60b7816b0eb5))) (q (q (w 0xdcc2a286270bc1 0x189e35a86ed0e2e 0x524bbc1eb0af1 0x10da4bcc1b7057a) (w 0x64c0ab497b88ba 0x23742ac88d692fb 0x1a8e39686a292ff 0x26060e082a90d06)) (q (w 0x260e25b84a70bfd 0x15c42c6498588fe 0xcec1b6458d87a2 0x262616f8616930f) (w 0x262e305833d0c5d 0x263613b85810bb9 0x12ea4c7c01f006d 0x9a24c8c3cd07aa)))) (q (q (q (w 0x265610f8993851e 0x1ad24cbc2d3057d 0xdbc18d8999927e 0x55a4cdc16f0676) (w 0x7a42bb499d86fa 0x268618681d4933f 0x268e39987350ddd 0x524d2c3570659)) (q (w 0x1bd24d3c8890fee 0x26ae35d89a98dee 0x1c7436949ad8a86 0x1b5637b86d48da7) (w 0x1ada4d7c93d0a85 0x1b824d8c7330e6a 0x26d637689b38e7a 0x1aaa4dbc6650d5d))) (q (q (w 0x26dc37346ab8e6a 0x22343fd8014936f 0x22364d987308ff7 0x524dcc9ad06e1) (w 0x524ddc8111152 0x523f5c86d0fd6 0x523fec7fd1122 0x1a1a3f4c8550fd2)) (q (w 0x2cc0e0866d0e2a 0x19b61dd84308167 0x147e291851f0751 0x13c242ac30f1341) (w 0x24d24d0c51907d6 0x2c08e49358992 0x113c1d4411d823e 0x3c0098118823f)))))) (q (q (q (q (q (w 0xe3c1c884ea937b 0x2706153831c937f 0x1f9e41c87e70029 0x9a2350c6670d41) (w 0x7a417a49c3843a 0x271e28c83a8938b 0x19fa4e4c7350e65 0x191c42746658cca)) (q (w 0x23143fb81d48cff 0x272e36083968fef 0x204647d881103a9 0x1a2a4e6c4cd1079) (w 0x2512330c1c10cc2 0x13c2345c3970596 0x15bc300494587f2 0xcaa4e8c569139f))) (q (q (w 0x275619689d3808e 0x12da4ebc9ab06e1 0x6dc17a49d98912 0x8a413349db8366) (w 0x277e087815893bb 0x27861c683910979 0x16924f1c2290b4d 0x4340a949e58ab2)) (q (w 0x27a60f4826a93cf 0x1bb44f5c73d0d9d 0x1b8e39a86e293db 0x10da4f7c5590c09) (w 0xebc21b49f18776 0x77c2c3857893e7 0x27de1c683c693eb 0x15e24fcc3f909d5)))) (q (q (q (w 0x7a413649fb83d2 0x10d41e3804b13fb 0xce43dc43c7886e 0xce43d849ff8676) (w 0x20c2501c8611403 0x15ea502c79b068e 0x52503c38d0726 0x52504c7e31036)) (q (w 0x282e4f089db93b6 0x1fce44287f30029 0x17fa506c2d7017d 0x9a2507c5690ade) (w 0x120425b4a11844e 0x7c250ac4c91427 0x39c3d841f18366 0xcaa50bc8610fae))) (q (q (w 0xbba50cc3490556 0x198c38d4a1b856e 0x1242d3855e943b 0x14044684a1f801e) (w 0x169a510c7ad11d6 0x1742511c24904ae 0x11da512c56d0842 0x1c12513c39f0746)) (q (w 0xefc21b4a298e7a 0xd04109831e9457 0x28be137826a945b 0x1c12518c043010d) (w 0x28ce2cb85dd12c6 0x54a51ac3bd086d 0x249c3824a378306 0x7240e783108e0b))))) (q (q (q (q (w 0x28e64d8836e924f 0xf8251dca290e61 0xb6c1964a3d840e 0x86c1344a3f85a6) (w 0xdbc4cc831c9483 0x291639686529487 0x2523c3dd0069 0x27da329c6550ca6)) (q (w 0x61c0aa4655879a 0x292e4e487189493 0x10d2526c10d0ff9 0x8ca32ac4390caa) (w 0x266418f4a4f848e 0x294602583309333 0x1ac2529c4570751 0x15a42ae46678cce))) (q (q (w 0x24fc398455d8372 0x29561fd84388d63 0x295e02380490b51 0x296610685ab0b49) (w 0x1b3a52dc5bd0b49 0x198c35c496392c6 0x2976106826c8cc7 0x1c6a52fc22904d1)) (q (w 0x177c1b986638cc6 0x298613e82608e37 0x1d6a4e3c515138d 0x29963e88a6380ce) (w 0x1c22533c11509dd 0x29ae3568a698e3a 0x924536c24f04d1 0x29c60fb826894df)))) (q (q (q (w 0xc7a539c2130b31 0x1c1a535c59914d6 0xa7c04347078e6a 0x29de22b843694eb) (w 0x29e61c7839109e5 0x1b66360872d0db1 0x1d9253dc3f709e5 0x97413d882d04f2)) (q (w 0x29fe2d6863294fb 0x12dc1d784c70751 0x132c48e4a81897a 0x2a0e24384f2923b) (w 0x10e2542c5ad0bbd 0x143c2784a878776 0x2a2e28783a89513 0x1e82546c50f09d5))) (q (q (w 0x8c25e4a8f8682 0x2a4e25283a89523 0x2a5620f8991096e 0x9a254bc0230865) (w 0x8c25d4a99808e 0x2a762a581549537 0xa9254fc10d02b1 0x131c25d4aa1839e)) (q (w 0x2a96035886e9547 0x2a9e26384cb0751 0x54a554c3bd0979 0x72418a41538a9e) (w 0x2ab624f83a89557 0x10d2557c50d1515 0x8ac1364ab18092 0x2a7654e84ee9567))))))) (q (q (q (q (q (q (w 0x47a55ac1ef0aed 0xe3421c411f88aa 0x2ae60fc81f0956f 0x2af617a8abb85de) (w 0x1dc63be87710029 0x18ca55bc38f156d 0x1b02334c6690e62 0x1b061cb8001148a)) (q (w 0x190632082e30c2d 0xea20e1c1c30029 0xae417a446788ce 0x2afe15c8330948b) (w 0x15022adc5690ab5 0xe8c29949d793ae 0x11342a245318a62 0x2b0637b871e8a67))) (q (q (w 0x12ea561c487096d 0x12ac2ff4ac5926a 0x2b263238830958f 0x2b2e25e83cf096d) (w 0x126c20a8245128d 0x18c431982fb05fe 0x1cc41b781270252 0x13ba20ac6b50cea)) (q (w 0x1812566c4f30832 0x15cc2ae4acf8572 0x2b4e15682ee95a3 0x2b561eb83cd0af1) (w 0x13bc27580490805 0x2b661a3836e95af 0x17ee16c85fb0c29 0x136c30ac6690dc1)))) (q (q (q (w 0x1b862d685948cd3 0x2b6e01083d3006d 0x13441d44add840a 0x118423344d189a6) (w 0xf9c07484de88cf 0xcbc025840289a7 0x2b7e0848acd09e6 0x1c26384871d0dc9)) (q (w 0xf9c38ec59b09b6 0x5410e81d495c3 0xcaa10ec1eb03be 0x1512571c2d905c6) (w 0xeec25e493d927a 0x2b9e27d84de95cb 0x9b2574c5f90c05 0x191c1b24a7194e2))) (q (q (w 0xf8c21a4aeb8c9e 0x2bbe4da854095db 0x62c0ab4af189ba 0x2b0656086f495e7) (w 0x180257ac2850bb9 0x3f40aa4af78572 0x2bd62c08af495f3 0x10ba57dc0ff02a9)) (q (w 0x1e6a4f6c54513da 0x24f40a64afd89fa 0x2bfe22085da927b 0x15da580c22d157d) (w 0x2c160f18b038b0e 0xbca583c43f0a89 0x2c2e0f08b098616 0x2c0a364c6c9072d))))) (q (q (q (q (w 0x7960ea85d103ca 0x18ca581c0230aed 0x268c3164b0d9362 0x2c461168978961f) (w 0x2c4e37c86bd15b1 0x150258ac15b02a9 0xd0418e4b139626 0x2c6621a881c962f)) (q (w 0x2c6e2ed8ac10a7d 0x8ba58cc4411631 0x258c2ed4b1d8652 0x2c7e25384b692c7) (w 0x207c41485591305 0x2c8601182f29307 0x185a58ec0471639 0x2c8e2ff860505b2))) (q (q (w 0x170c4148b258ab2 0x206c41389830752 0x2ca64da8542964f 0xbca595c4210869) (w 0xc1c1764b2d83fe 0x5bc0ab87be965f 0x8bc2d44b3182b6 0x106c2e3800b1667)) (q (w 0x13c259ac3a9091e 0x10942e385a9163a 0x156424183a90836 0x1b163628396963b) (w 0x1cd43778b190a7d 0x13ec303862d0e66 0x18643164b199062 0x1bd437b8739166f)))) (q (q (q (w 0x20742208b1b0a7e 0x1804056848f0cda 0x156426c881b1632 0x37237ac83109f6) (w 0x1cd4377854302b6 0x185c172862d0e66 0x18b2399c6071312 0x187c30d85db1496)) (q (w 0xabc1e081ee8e6b 0x163c0ea85750aee 0x2ce658882be9633 0x15d42bb83c103c6) (w 0x2ce259dc1cb0ab2 0x7f42bd83c105e6 0x72c32888551676 0x110439986011632))) (q (q (w 0x122c3368773103a 0x1bd425f881f098a 0x171c2d4883109f6 0xea420d85c30842) (w 0x16ac40d88270fc6 0x20b44148559164e 0xfec1e146f58a72 0x15d42bb8023002a)) (q (w 0x724126858f0b52 0x2156376853e8e67 0x15d42bb80230785 0x2ce61df857a9633) (w 0x1bd459dc47f103d 0x25442bd46f5964e 0x15f42ed49518aea 0x2084243881e967b)))))) (q (q (q (q (q (w 0x18ba37acb270dea 0x1cc41b78b3f8c3a 0xc7c354873d0d6a 0x205c3df833b01e2) (w 0x193c0ad881502b2 0x1544106822d008e 0x109421085a91062 0xea400a841b0b86)) (q (w 0x11fc24584b30782 0x16ac40d88270fc6 0xcb2354c559164e 0x180430b8b4185c6) (w 0x2cd42e180ab015a 0x206c3f183a9091e 0x208c35484d9164e 0x209c2ac89510dea))) (q (q (w 0x191c2e84b359052 0x2cd41d184850e66 0x1aa4593881b0fc6 0x15644a886f51046) (w 0x2c0a354c829104e 0x11c0e580150b1e 0x18042d484f10c2e 0x2c7420d85c3084a)) (q (w 0x2084241848d0752 0x209c3f189510d52 0x20a42ac8b271036 0x1bd61fd84348d53) (w 0x2cca399ca2b002a 0x7bc2bd4b1d8802 0xacc58e80030786 0x2c642c381d5055e)))) (q (q (q (w 0x179c3994b1d8ab2 0x180458e881b0fc6 0x1214241847f0942 0x1aa42e085bf0752) (w 0x2c9c40d88270fc6 0x150a2f3c8290ab2 0x3c419146a98dda 0x2a361f88a8c8e67)) (q (w 0x137a2c5c1fd0b15 0x1b1c1cb4b1d81e2 0x2c9e2a985fe8d8f 0x12da599c649102d) (w 0x19144184b35897e 0x1b6636c83969687 0x13ca373c6f70dcd 0x25a429f4b45822e))) (q (q (w 0x12c605d84b0968f 0x10025a4c4c7096d 0x2d2e2d285a30096 0x2c625a6c0e502b1) (w 0x8bc25b81c90b1e 0x12c20084ef0652 0x7242c78ab4969f 0x25e400a822f0576)) (q (w 0x12ac4a88b4f077e 0x18142ff83a3094e 0x9241174ab58096 0x192c55a4b4f864a) (w 0x2ad640d88270fc6 0x209c55a86471645 0x20a44f285590b46 0x12dc40f4ab58bce))))) (q (q (q (q (w 0x2d4e1dd84b496a3 0x29429f814515f9 0xf0400a8b350152 0x1b3c39e86ed103e) (w 0x1f8c4a883ab122a 0x20b4220881b104e 0x1f8c3028b4f103a 0x1cf635886308d9f)) (q (w 0x208436786451645 0xfc420c83ed083a 0x2ad441189830752 0x12c1f1881b104e) (w 0x20a44f285590b46 0xe4c2ae46cf8bce 0x1f8e0fd898e8abb 0x2b424c7c0a51419))) (q (q (w 0x6e42ad4a0d871a 0xb060db82c08ab7 0x123a0f7c1b303dd 0x6e42af448f8722) (w 0xf0e1c683c28abf 0x8ba248c3910921 0x6d4119422f836a 0x8c60da82308467)) (q (w 0x1632200c38f0801 0xe341e2458d8ad6 0xafe0db82be878b 0x185a4c4c56f1311) (w 0x6d411a46178ade 0x10161c78404846b 0xffa201c38f0805 0xe3c20343ff871e)))) (q (q (q (w 0x255e1c78956880f 0x17422c7c56b0b1d 0x15b42e645d18ada 0x173e2b685ce8b9b) (w 0x293a4cbc1b7132d 0x15bc2fd4a4f836a 0x190625586408bf7 0x86255ac1b7169d)) (q (w 0x159c3064219835a 0xeb61c283ac8c1b 0x16ea154c1af0551 0x15942db45bb8aca) (w 0x11ee1c4847a8acb 0x76210bc1ad042d 0x6c42ab41d98356 0x15560d885548aaf))) (q (q (w 0x2a520d7c1af1301 0x6d410e45b793c2 0xf1e00783c6843b 0x2a024c0c1b9143d) (w 0x1c0f24a1f93c2 0x197632e800083cb 0x232fc65f0001 0x196400046578cae)) (q (w 0x632d80008cb3 0x70232dc6830381 0x1a1c0e046838d0a 0x70634481c08d0b) (w 0xe5a168c6a705a1 0x1bdc33b43978d86 0x19e635f86788cef 0x19aa343c72d0df5)))))))) (q (q (q (q (q (q (q (w 0x1cb4346466b8e5a 0x1a3639786fc8d13 0xe5a32bc72f0cad 0x1c9437f43978e5e) (w 0x196639286588d4f 0x1b12341c7250d05 0x1c5400046bf8e4a 0x1a1638a86848003)) (q (w 0x1972361c6eb0db9 0x1bac363465d8dd6 0x1a4635986908d8b 0x197a34bc6b30d2d) (w 0x6cc00a465f8d66 0x71e0e380148367 0x520dcc1b90029 0x6dc00a41b5836a))) (q (q (w 0x7160e28014836f 0x52359c7ed0029 0x200c00a46c78f7a 0x1bae40780148dbb) (w 0x5237bc80b0029 0x201c00a46fb8f32 0x563a380148dfb 0x752003c00703a9)) (q (w 0x440ea400d801a 0x7563f781d48023 0x15522abc38b0aad 0x158c2ab45558716) (w 0x15562b185548aaf 0x157a37fc3930ab5 0x7f42c6455f8ad2 0x17ee25085fa8b1b)))) (q (q (q (w 0x6e2320c56f0c81 0xe0c35941b98726 0x75644a81d48d67 0x1b72363c7c90d8d) (w 0x229437546dd9132 0x1bde45086f68dd7 0x1bf237dc7a50df5 0x1d4c00a46fd913a)) (q (w 0xf1e00183c6802b 0x79238ac0471301 0xefc4a841e58ada 0x121420081b50c96) (w 0x1c9602583a90906 0x123a396c1ed057d 0x1cbe05681b70782 0x15dc05580230365))) (q (q (w 0xb8c2c7822f065a 0x180430b81cb039e 0x191c32589510e5e 0x206c39283a307e2) (w 0x279402586cf104e 0x20a42f385590b46 0x1d1e37186d08e4b 0x6da3a9c0eb162d)) (q (w 0x10d23ccc00d000e 0xce41b747bd87de 0x1fbe18083728fdb 0x8c2401c0051579) (w 0x201e198832d0492 0x1662405c00b0156 0x198c2ef43198632 0xaa432e86a4901f))))) (q (q (q (q (w 0x227624f8ac6912b 0x229630084a10c09 0x2cec5a884c7103d 0x260640d88270752) (w 0x3ac319888d09bd 0x2542540c3410a02 0x3ec0aa4a958756 0x16042bf8946958f)) (q (w 0x2bf628084d295a3 0x254258bc479164d 0x10bc2ca83ab0aa6 0x177c38b89eb1452) (w 0x2c9e21d84631226 0x165259ac4190869 0x1cc45918a290aa6 0x2814334863308f2))) (q (q (w 0xe8c41384f50a4a 0x18542694b3b8c56 0x18ac3cd8a050a02 0xc04222871a89a7) (w 0x67c3b987491226 0x18560ad88170336 0x64c35e891306e1 0x140431987bf0e76)) (q (w 0x18543cd8a0509a6 0x2c9c59d855102b6 0x192c40b882d0b5a 0x20a441383e70c9e) (w 0x18ac392882b1302 0x113c4f8881e89a7 0x260441484d3103a 0x18560f682f289a7)))) (q (q (q (w 0xdc238dc9d50461 0x292c317480f901e 0xc040b88ad8964f 0x1af440f84cd0ee6) (w 0x14041a386330e76 0x207259dc64f102e 0x2d3e1f183e70cda 0x154c409860715ed)) (q (w 0x28a44e486e10c5e 0x16b41b786b50d6e 0x934125842a96a3 0xcac4ea8231080e) (w 0x13645a883330572 0x1bc44a4b519056 0xc744c580190182 0x19ec49f89c9029a))) (q (q (w 0xcec1b786b50d6e 0x204c5a8881501e2 0x16b43f0881902ce 0x20ac5a78301105a) (w 0x1c242704895885a 0x12f42a984790dc2 0x3e450483c112a2 0x209c0a980e501f6)) (q (w 0x20a42a68b4f105a 0x50a0a9c7251056 0x20725a8c33301ca 0x1efc44a8b5593e2) (w 0x207c266877302a6 0x151c40b8b3b0f36 0x2604414864f0a9a 0x20ac41685ad09a6)))))) (q (q (q (q (q (w 0x1c50441538e4a 0x180a269c00d0022 0x192c0a9489588f2 0x2cee002812082a7) (w 0x2b225abc26f0119 0xa9c48c415382a6 0x2d6638385949593 0x1e6c19d81091029)) (q (w 0x1efa5adcad906de 0x5c40b3879b01fe 0x12da5adc30116b6 0x2d6c3b98b5d899a) (w 0x154c2ca870d0d7a 0x2b342758b2307c6 0x20b42d6881f090e 0x191c32588171062))) (q (q (w 0x1c9441588270c9e 0x54c410850f0746 0x122c25e41539302 0x26061e084bc8e4b) (w 0xdba5adc3ab085d 0x2d643684b5f8d7a 0x16b41f3866896b3 0x2d8e12685d096c3)) (q (w 0x2d9e2d18b658b52 0x1c425b4c2a705dd 0x55a5b5c5650d8a 0x16cc4a34b6d831e) (w 0x4345044b6f8b6a 0x16b42ed4b718222 0xf8c07284f096e7 0x2d9e1fb8b6696eb)))) (q (q (q (w 0x17825bbc479096d 0x13725bcc3730cc6 0x200a5bdc0e90a02 0x28c05e4803815a) (w 0x1b125bec1470286 0xe5423d44ff89fe 0x197c36686df075a 0x137c00e803d013e)) (q (w 0x16ea5bfc91509b6 0x8f62cd8595047a 0x275a269c82709a5 0x1b6423d4b8182f2) (w 0x2e0e1f384da8db3 0x741d64b8588f2 0x14fa5c3c915075b 0x197c3664b899352))) (q (q (w 0x14ac1d44b8b803a 0xf8c26d4b8d8a52 0x1b3c2ac84790b46 0x187c4b18b86971f) (w 0x16ac2f3882b07ce 0x11fc25849638986 0x27c32f44b18c1e 0x1b3601f801d0d9a)) (q (w 0x2e1c48a84db09be 0x20ac2bf83e70b32 0x20642d585e71636 0x2d625c8c4410fc2) (w 0x1b2c3808b870aae 0x2c225acc3970d8a 0x1b2c1d64b8783c6 0x130c29d8397085e))))) (q (q (q (q (w 0x2e560bf836e9727 0x65c40b89130c4d 0x13143cd87730332 0x56c2a1854509fa) (w 0xeac23c84b4972f 0x15d25ccc91509b6 0x2d0a5cdc3b50b0a 0xed42ba4b4389f6)) (q (w 0xe745a54b9d8ab2 0x2e861f3882a973f 0xeac1da842f171e 0x20a42ed85ab0976) (w 0x27ac4d98a1d0c3e 0x2e8e25f86ed0de6 0x1cbc2d183f51695 0x12dc177855908fe))) (q (q (w 0x16b4184882b0976 0x1cd441488130b56 0x2cc440b86491062 0x20b42208ba30a86) (w 0x12fc26c842d1036 0x13143b9882f103e 0x2e962ac8b9a9747 0x2c242694ba78bce)) (q (w 0x180c25c82af0ae6 0xea4307847f0bfe 0x209c40d85c90b96 0x11ec36187008b93) (w 0x136c2ca809f0aae 0x1cc44d98a2915ce 0xc1417746c38c5a 0x12e40f185fd09a6)))) (q (q (q (w 0x16145cd83b50af2 0x1b0c41885cb0b92 0x16ac5d3882b07ce 0x15ea25cc829105e) (w 0x122c50483c103da 0x168c5a586cf07ea 0x172640d8559174a 0x85a1d6c3ad085d)) (q (w 0x155c1b7859b0676 0x1a4c38086bd14d2 0x1b1437486e50b62 0x102426d86c30d7e) (w 0x28241d483e70072 0x11e423f848b1056 0x12dc2e483c1076a 0x20a440984b90976))) (q (q (w 0x20c459886230c36 0x2e8c3268645102e 0x130c26084c50ee6 0x209c40d84bf103e) (w 0x13642168819104a 0x1b341d644b9905e 0x166426d84df122a 0x15f4498882b07ce)) (q (w 0x2e4458d83c9076a 0x11043f088190b56 0x2e7c5c745cb9052 0x1a4e26c881b0ab2) (w 0x1a4c41583e716fd 0x27ac4d98a290b96 0x14fc40f86ed1052 0x10b43f088190882))))))) (q (q (q (q (q (q (w 0x205a2e5c4b9105e 0x1b0e32686939662 0x18b22e4cba70b91 0x1b0c2a046cd8c12) (w 0x11ec1ca83ac9613 0x432b86db0d96 0x136c01e801d013e 0x27ac4d9842f09be)) (q (w 0x20521cac53f0dda 0xcec2cd833312ca 0x205c41885530c62 0x272432686451646) (w 0x2c2437686ef1452 0x11e436c8493092e 0x137c26d80e5013e 0xf9c40c8825104e))) (q (q (w 0x20bc40985c91056 0x1bb44d9842d09b2 0x10fc21e86c30a82 0x172441583e7072a) (w 0x20b440f88291026 0x1f8440c84b90b96 0xe5641784d9085a 0x20ac25cc5590b45)) (q (w 0x20a45c983e307ce 0x13dc27c8819104a 0x1f861da84ba8b97 0x1b2c29d84bf12c6) (w 0x206441284c3072e 0x258e41484f709f2 0xdbc02d8b5109c1 0x12dc40b891308f2)))) (q (q (q (w 0x209c40d83a90c92 0x13143b984b10a7a 0x20bc27a84fb1062 0x20b425f84fd0f36) (w 0x9042dc83e70fc2 0x1c5c5cb85db0bc2 0x27ac35e86e30de6 0x172c36b86d10da6)) (q (w 0x12fc27d882d12c6 0x1afc387882f0a76 0x13e440c88250986 0x8f229ec82909ee) (w 0xf9c5c986d10e0e 0x14f42e985c91056 0x187c41485571026 0x1b1438787010c46))) (q (q (w 0x209440f84c30d7e 0x20bc26c842d1032 0xe5427b84fb09f2 0x20ac5ce85e6847b) (w 0xe5c36583ad07ce 0x16ac2ed857d0afe 0x14f64148819104a 0xf8c1ce8a951229)) (q (w 0x10b42ac85a31696 0x172e32486928b93 0x14f41d685c91741 0x1364413881b1052) (w 0xe5c365882d0882 0x151229ec819104a 0x17fa349c9a90b96 0x15e235fc60f08fe))))) (q (q (q (q (w 0x2d0c1ca4963876a 0x24c438b8b3c92cb 0x2d641d6882b13d6 0x1b2c2208829105e) (w 0xe5e40c8825072e 0xabc54ac6110c01 0x17142c484d31613 0xf9c41585591262)) (q (w 0x20bc1e483b5072e 0x1c7a1cbc5ab1052 0x2d642bf85db0d26 0xe5c2f3882b07ce) (w 0x20bc40c88250b56 0x13ec41884f709f2 0x204c40f823d072a 0xe5e4b2882d0882))) (q (q (w 0x1bcc4f58a1d0a79 0xf242e585450dda 0xbca29ec82d0882 0x134c17b85e783c6) (w 0xccc1af835d06de 0x17dc25e4693902e 0x25443498643104b 0x20ac1f389ed0756)) (q (w 0x1bb435e89eb0b92 0x19242e585450df2 0x20b422083970a7a 0x207c414881312ca) (w 0x13f4418879b047a 0x13d427c84fb09ee 0x206c26c882f072a 0xff4278423d904e)))) (q (q (q (w 0x2e943674395820e 0xfc42d14397890e 0x1074044453d8b7e 0x35406b80888b93) (w 0x2b5c26b82f1083a 0xf3c2b9874912ae 0x12f403484a70ab2 0x2a43df86030c0a)) (q (w 0x12dc4c08a0916e2 0x121c27584ef0092 0x206c4148813105e 0x13d429c842d104e) (w 0x259611e8821103e 0x102e209840b0b29 0x1502598c3b50969 0x205259ec6311346))) (q (q (w 0xccc19d8a0515be 0x150437789c90c62 0x206c32686c3102e 0xe5e1cb862b090e) (w 0x28161b789ab0a81 0x150419d8b5f0df1 0x205432686c3102e 0x181c30e86030572)) (q (w 0x121c4098829072e 0x260c5924397905e 0x2cdc2ed46c3904e 0x2724361882b0b5a) (w 0x14fc37986ef143a 0x18ac1cb882d0882 0x121c4148965085a 0x8f4410881f105e)))))) (q (q (q (q (q (w 0xf8c5ad84bc872f 0xed425e46c389d6 0x1bb44f586c3138e 0x191441684410a7e) (w 0x20bc24383971062 0x209c40d881f1052 0xe5e4b2823d1042 0x20ba361c1071505)) (q (w 0xe5c25f881f1586 0x82a11ec23d1042 0x263c06f420b805e 0x7b41dc857a872f) (w 0x15ec1e88576902b 0x260e4c482ee92cb 0x185a56fc3391701 0x10645a54b3785c6))) (q (q (w 0x12ea5a1c5590972 0xedc25d4b518782 0x26be4d7814c96b3 0x2d6e30882b30c01) (w 0x8b45afc105065d 0x2dfe05a80ae96e3 0x13bc30180e51381 0xa1417f89869703)) (q (w 0x1004005848e971f 0x202e056880a9723 0x2dbc17f828506d9 0x18cc318860b0c12) (w 0xd2c111832e9727 0x16ce2d985da972f 0x54c26587e11051 0x208c5cdc81f105e)))) (q (q (q (w 0xae44ea423d847a 0x2e7e15c82ec973b 0x2e8628d85170751 0x168c2d4842516c5) (w 0x2e8e0c2815496c7 0xd042a189a30c65 0x8c0f749a38a16 0xb025d2c5770aea)) (q (w 0x2e9e17a82f305a6 0x12744ab4ba983da 0x2eb62df85a29757 0x245a5d7c5ab1345) (w 0xea248bc4a5083e 0xcec1b74bb18b86 0x2ed608184ee9767 0x15d25dbc33b06e1))) (q (q (w 0x56c0ab4bb98afa 0x2ef601780e09777 0x134a5dfc9b709b9 0x275a269c35d06be) (w 0x56c0444bc18676 0x28e651c86309787 0x2f1615c82230655 0x2e625e3c48d0c09)) (q (w 0x1bb45ccc9eb1366 0x2f2e20f83a89793 0x2dca5e6c2b90659 0x1640434bcf8882) (w 0x2f4e0a584dc97a3 0x15545eac6870cb5 0x2f661fb843497af 0x8ba5edc3bb0ae9))))) (q (q (q (q (w 0xf8c21c4bdd849a 0x25325efc47909b6 0x177a5f0c4ab0942 0x8f45aa4be39582) (w 0x2eb61f68bac96ab 0x17b45f2c3d712a1 0x2fa623c84bc97cf 0x19825f5c39f0a5d)) (q (w 0xdcc5f6c281050a 0x2fc616281ae97df 0x2c5e3708b1709b5 0x2d3a5f9c4191525) (w 0x2d525a7cb1b0876 0x209c2ac893117ca 0x2d5611e881d0776 0x181c30c8b4f162d))) (q (q (w 0x26cc51489c90c5a 0x2d1c2d686ed0dde 0x20b45aa882b0776 0x2074411882f1062) (w 0x121c572482b847a 0x20ac5a3c821162f 0x207c11e881d105e 0x2f7c572482b9052)) (q (w 0x20741dd86ed1366 0x172c2a04b4f847a 0x20ac5a38823169e 0x207c11e881d105e) (w 0x122c25b45cb9052 0x123408a84f29057 0x2d3e1dd84ba968f 0x12fc40f8b559052)))) (q (q (q (w 0x172e2e5823d103a 0x294a496c3ed1259 0x2f7e21a8a5388a2 0x2f965a985f717b5) (w 0x1b3a497c92f0df1 0x209c40d83a908fe 0x20744f888288d9f 0x2b942ad4bf5847a)) (q (w 0x1b3c23f84a70bfe 0x2fd422884570752 0x172c41788271036 0x115e40f823d103a) (w 0x2d4c4f8847f14a5 0x20a4413881b0d9f 0x115c40f823d103a 0x2ab222bc5cb105e))) (q (q (w 0xa9c30045cb8832 0x85610a859a955b 0x13bc0818aa91411 0x1e6c27a848713f2) (w 0x20bc11e881d0a16 0x115c41884fb1042 0x25a42a24a099046 0x12345da4bf59352)) (q (w 0x2826504881e97ef 0x124222cc4591225 0x2ac5724bf9893a 0x15d41ed895097f7) (w 0x2ffe21083a897fb 0x190c210841b0cd9 0x12f42fe897309a6 0x1914413839d12a2))))))))) (q (q (q (q (q (q (q (q (w 0x11642ef44d38776 0x190c23f85ab0752 0x1af450e869315ca 0x10ec2a286f90de6) (w 0x209c40d84d313e2 0x208427e879b09ea 0x20b4324882308ae 0x191411e881d105e)) (q (w 0x20944a844599412 0xf541eb8be489a7 0x209c22c84d313e2 0x282441786450776) (w 0x1166409823d103a 0x207422c84bf16a9 0x1166414881f047a 0x1afc26b83af0979))) (q (q (w 0xfac49a8ae50ab6 0x2b0c24384eb129a 0x115c27a88271036 0x207422c8a09105e) (w 0x178211ec81f047a 0x113429984579582 0x134e1dd8ac488b3 0x5bc3b98af30f7d)) (q (w 0x2824324881702fe 0x2cca349c823047a 0x282434987490302 0x231a11ec823047a) (w 0xcb2349c3b1075e 0x47c21b474992f2 0x8f65cd823c9037 0xbb240ec9b7063d)))) (q (q (q (w 0x2f8c2994823854e 0x5dc59e4825889a 0x115c2a248278a16 0xf6c101858e88af) (w 0x20b607584dc9053 0x2542504c4a3017d 0x7ac2ad4ac18ab2 0x12ea2adc22904d6)) (q (w 0xefc4234b33877a 0x9ac4094b55886e 0x213a5cdc26f04f6 0x614322879d0a16) (w 0x110c220874b1096 0x9ec134881297c7 0x17a41344be584de 0x13ec5e04c018b4e))) (q (q (w 0x25264a4883c9783 0x24be180892f0a89 0x134c4f887750876 0x211441c883d108e) (w 0x1d2c22f89f089a7 0x9e441e88471807 0x2f94134884b1026 0x12c1f784d304de)) (q (w 0x89c19744d38fce 0x301e4a48438980b 0x18842f044d389a6 0xdba605c3731813) (w 0x1dd419c8c0d8602 0x6140c588330f3a 0x204c3a58155044e 0x2f9413d8289008e))))) (q (q (q (q (w 0x1bcc35e8a1d1816 0x1f9c22085450df2 0x18c2269c4d31076 0x2724427836f0c3a) (w 0x1be437786450d7a 0xce426985411096 0x20fc27e810f1066 0x1f9c07d879d0222)) (q (w 0xb2c04b80b289a7 0x7d411f80c90932 0xdc4094812709ba 0x1af433c89b306de) (w 0x25e19c86f90dda 0x2ce4d98b7709b9 0x1914427883d082a 0x2ac441d84411096))) (q (q (w 0x25c2a1843b0796 0xce427e84d3097e 0x4443ce8833107e 0x20dc07280fb021e) (w 0x3263f388430fca 0x11e4165c4b71079 0x105625f89b309ba 0x8fc20884990d15)) (q (w 0xdc4094812703ea 0x105435a867506de 0x210c3f2883701d6 0x55c3e0423f8796) (w 0x1f9a20ac15b02de 0x169c424449981f2 0x12ea269c5ab0b5a 0x193441a4675899a)))) (q (q (q (w 0x1a2e13e82791096 0x2132589c50b1625 0x2b625bbc6070c06 0x150437c86bd0602) (w 0x1dd43ce88350a16 0x2f960c581850322 0xcc25bbcb771471 0x160c2f04c0f8452)) (q (w 0x1ec2b2865b0d92 0x49c12282cf092e 0xd044d188270252 0x1bcc50e86f90cf2) (w 0xce41b8407b8a8a 0x192442588350512 0x1c4403d884f0c8a 0x1974329865f0d7a))) (q (q (w 0x2bc437c83e707ca 0x15144f6806500c6 0x153c1d5884109fa 0x20cc25b84bd097e) (w 0x42c055879d107e 0x20dc04980f9021a 0x56c07288430fca 0xf04423406382ae)) (q (w 0x7ac423407b897a 0x12cc069802507cb 0x7fc50480de81a7 0x9ac12382a50396) (w 0x12ec011802104da 0x34e0ab807b01a6 0x324069806b1025 0x192442088350352)))))) (q (q (q (q (q (w 0x55c0ad86450c8e 0x2132069c06300f2 0x11e426e883f090e 0x11c0da42a581ca) (w 0x20e41bf826900f6 0xa54173800686ff 0xca410d83270c0e 0x209c328826d04d6)) (q (w 0x3540658a911066 0x6a40648bb7068e 0x1ac409837f106a 0x26cc15284b7097e) (w 0x150c37c86ed0d7a 0x56c42288410a16 0x1e74031807902ae 0x1f9a03cc0d3109e))) (q (q (w 0x134c02388470782 0x287421785df07c6 0xdd435a86b913d6 0x12ec1a383010756) (w 0x153c41a884b0eea 0x1e4327864b031e 0x1e74031815702b6 0x1f9a03cc0d3109e)) (q (w 0x9a4135804707ca 0x1e4137868b1026 0xf94135407980c6 0x32e137868b1026) (w 0x34e27d89ad176d 0x1dd406584c5125d 0x60c42088350fce 0x1e40c4818701f6)))) (q (q (q (w 0x18e0ab815b00c6 0x1e63ce80ff107d 0x20ea065c5590b51 0xa961f183e70872) (w 0x13f4280867f1081 0xdfe106826886eb 0x30321f2c813063e 0x62c3ba815b0d7a)) (q (w 0x6143ce88330672 0x1d2c0ab8191106a 0x209e26285448b07 0x15045f18b551075) (w 0x1dd4413843b098a 0x210408680c90316 0x64441a815b12fa 0x160c37c874b02ae))) (q (q (w 0x12744ac492f8226 0x26b655483bd0976 0x28264228839107a 0x191442784c517c9) (w 0x56c5cd884b17cb 0x62c3ba8191106a 0x1dd40ad8be49737 0x55c4be88410316)) (q (w 0xa9426f4be58e96 0x1bb411489b31092 0x1104409882704d2 0x8c5f2884b04f6) (w 0x140908a091076 0x20d40ad80e50006 0x9bc0c587750322 0x2e6c0c2879d06ea))))) (q (q (q (q (w 0x25f4420892f107e 0x1502504c74b02ae 0x42c2c186f9098a 0x20fc1ba8a090192) (w 0x25f4420815b125e 0x62c3ba8191106a 0x1d2c0ab81850f3a 0x2b7c25f82ca8b07)) (q (w 0x2ac41f883306ea 0x25f4420810d0216 0x6143ce8191106a 0xb2e2c1874b02ae) (w 0x21040c584c50ee9 0x24be3a5815712fa 0x150437c86bd0fdd 0x62c3ba8375125e))) (q (q (w 0x20d42c181850f3a 0x1d2c4be88410322 0x2b7a3f7c15702b6 0x2d5441d8be3098a) (w 0x1aec4d488270876 0x44c419833906e2 0x62c3ba87ef107e 0x3242c181850f3a)) (q (w 0x21040c888350596 0x55c0ad874b12fa 0x1a2c33383e48597 0x150456f86f904de) (w 0x25c2a143e58672 0xdd419c83e5047e 0x42c3ce883f1066 0x210c3f280f9021a)))) (q (q (q (w 0x18a04bc2cb01ca 0x20f44d6883b0886 0x32416588451072 0x13ec03c4063812e) (w 0x16045b740798a16 0x2c43ba40978afe 0x55c0e0818d0cba 0xb3c04b85e1050e)) (q (w 0x18c4122804f0936 0xd044d18129024e 0x1f9c419879d002e 0x434088811301fe) (w 0x39442187e5106e 0x1bcc50e86f90cf2 0x1e42a186ef1392 0x212c2268649109e))) (q (q (w 0xb2c03188350c9a 0x28416381ae802f 0x13e1a08321024e 0x1f9c42480230549) (w 0x13c419810b0452 0x9ac134820d008e 0x1a2c14182871026 0x199c33c884304de)) (q (w 0x20fc26e84df0df2 0x1bb44d980e5002e 0x1934425844d0a86 0x192442780790596) (w 0x2132027c063106a 0x177c2d588470972 0x28740278a851092 0x20fc26f83e30de6))))))) (q (q (q (q (q (q (w 0x1bb44d980e5002e 0x1934425844d0a86 0x192442780790596 0x55a00bc063106a) (w 0x5c3ce804f830e 0x177a00bc063106a 0x12dc22284e909a6 0x55c4d6854f1076)) (q (w 0x191c42788451072 0xb2c325884b0512 0x4343f3864f106a 0xc7c106883d0222) (w 0x1ad435c893f143a 0x20cc3ce8339176e 0x213c072811301fe 0x192c42582890c8e))) (q (q (w 0x210432788350596 0xca43014063802e 0xf8c23c860709a6 0x137c26e86310c66) (w 0x1adc42689b31392 0xa2407283710d6a 0x494090834706ea 0x192c4258647109e)) (q (w 0x210432788350596 0xc031883f002e 0x6240ab4079800a 0x210403c879d012f) (w 0x3ec24c4079802e 0x134c5868bb68163 0x43c02380491066 0xb2c325884b0512)))) (q (q (q (w 0xd1c031883f06ea 0x191c427864f106a 0x2dda064c0171082 0x2ac0c787750602) (w 0x3243f381570152 0x2c43ce8375068e 0x193c41a8647109e 0x18c41f80171082)) (q (w 0x5e0ac8bbb00f2 0x10da031c22d0661 0x198c54240799292 0x61e03a883a8193) (w 0x281211fc09d035d 0x197a122c4c50602 0xdba076c0ed01de 0x18c2077c2fb0686))) (q (q (w 0xa0e1a1836f059a 0xa1e13882750cb5 0xa9619d8999176d 0x7ac2bd85a104d9) (w 0x149429083a8858f 0xb3627e8ade8597 0xb3e19a82f906dd 0xbe613882750381)) (q (w 0xc8619782d50661 0x2114008800d0fcd 0xf9617f866086eb 0x1f0224cc109065d) (w 0x1c1ba44d380d2 0x160e2a98bb886eb 0x19e6253849d0bfd 0x134a345c0691075))))) (q (q (q (q (w 0xa6413444d3802e 0x209e2ac86788fdf 0x9a2497c49d091d 0x5c3e049ad8be6) (w 0x2a2a5aac16d1413 0x293c1364a8b894a 0xa641354a4f84d6 0x2dde0ef857696df)) (q (w 0x136a5cdc4170809 0x2f8e2a08bb9936a 0x1f9a5f2c2b30655 0x1002606c10f0216) (w 0x30462d485a50836 0xcb21bac84506e9 0x4040a04c13857a 0x80456d4c1586ae))) (q (q (w 0xdd260bc089011a 0x51a60cc35b06b2 0x2d9260dc1430146 0x2f1a5b2c4b90ab2) (w 0x307641c87e712f2 0x99a312c6250c59 0x2a41954c1f83be 0xc3c1ba4c21865e)) (q (w 0x19143ed4c23861a 0x309e0bb8794984b 0xd0451686b114fd 0x28b625989588d63) (w 0x2dca614c4a509dd 0x30a41d44b738876 0x30ae4cc83709853 0x2fe425d4c2d8672)))) (q (q (q (w 0x13c424f8bca97f3 0x10e421a83cd09e6 0x17fc16c82be9797 0x2e6c21b4c2f8c0a) (w 0x12ea618c4391737 0x10e45d5c4371756 0x18ba619c3bd1552 0xf3c1e24c358b62)) (q (w 0x122461bc4bd096e 0x30ee24386049873 0x121c2ff82d90c09 0x30f415f8604987b) (w 0x292c53f4c3f890e 0x30a65668c289497 0x32614480c9176d 0x293a620c26f04d1))) (q (q (w 0x7a41794c4383ce 0xcec1968858988b 0x6cc1364c478666 0x7f40f74c49836a) (w 0x1e0a625c5750af6 0x5d41b84c4d82fe 0x122c5bf4c4f8672 0x2aa424e84ba96ff)) (q (w 0x4445264c51877a 0x16a45ee85a2949b 0x314e1ed857897bb 0xea257dcafb0f51) (w 0xb041774c55876a 0x2e9c0f881cb03f2 0x31662d585a698af 0x23ba593cb270bb9)))))) (q (q (q (q (q (w 0x316e2b4856b17b6 0xeec5438bab15c9 0x28b624e8a2c9757 0x166a34cc69904c1) (w 0xeec2bc4c5d87c6 0xf6c1e884ba98bf 0x318e035875a98c3 0x1742632c3410f69)) (q (w 0xed46144c6784ae 0x31a64f084bd096e 0x27ca635c4bf0975 0x292c54249f39322) (w 0xc6c0eb88229497 0x208e350866704c2 0x56253bc3b314ed 0x10d2636c2ef0152))) (q (q (w 0xca417a4c6f88ba 0x106c2d44c7184da 0x1ac3b24c738b4a 0x1d43a14c759172) (w 0x19c3aa4c7780d6 0x22c63ccc770f96 0x31f603a87d098f7 0x21d43e2816d0e9d)) (q (w 0x2a261f88a8898ff 0x215c3e580e70f4d 0x320e28585409903 0x31fa642c5c10b49) (w 0x321e0ad809112ea 0xcba644cc790479 0x319e63985a518ce 0x322e43780750f89)))) (q (q (q (w 0x23e400680070dd5 0xa441458006991b 0x3400387e8991f 0x6cc1334c9190be) (w 0x340038c93836a 0x446484c9583aa 0x32560088c949923 0x124264bc7d51482)) (q (w 0x1b1a248c4e5093e 0x443ea8007001a 0x443f54c998faa 0x326e43b8007001a) (w 0x262264ec1e705e9 0x9aa64fc601114a 0x55a650c1ff03f2 0x1faa651c4b701aa))) (q (q (w 0xcba652c10b021e 0x2b42794ca794de 0x32ae4b283c29953 0x15da656c5590af5) (w 0xb6c1954caf8ab2 0x32ce05586029963 0x32d60ff81f904cd 0x36a65bc49f091d)) (q (w 0x87c527402d805a 0x17142d24cb984da 0x329e10d8ca69977 0x22e2658c2d31961) (w 0x1ee265ec443089a 0x9aa65fc4fb09fa 0x127426b4cc183ce 0x3316262876a9987))))) (q (q (q (q (w 0xbd2663c4c50f05 0x1ac42b4cc985a6 0x198438185569997 0x333e1f3842e999b) (w 0x2fe2668c48b186d 0x100a669ca910046 0xea2279c4f3159a 0x142c46f44818902)) (q (w 0x22b265fccbf0f56 0x1d8a66ac75900d6 0x108c0304cd780d6 0x209266cc087011e) (w 0xd441954cdb8b5a 0x7760ee826a99bb 0x326266fc1eb04d9 0x8a46084ce183ba))) (q (q (w 0x225630388949823 0x338e1ce839f0a69 0x304a510ccbf1441 0x16b43ec4cb39966) (w 0x13140be882499cb 0x33a60f5826a99cf 0x86c1138ce10369 0xea2670c2690f92)) (q (w 0x325a675c46308d2 0x33b612981c9039e 0x3212536ca6d0655 0x41c2784cef843e) (w 0x169402585a299e3 0x11cc1ce847499e7 0x11d6220854288e7 0x33d614e82a11931)))) (q (q (q (w 0x126267bc03101b5 0x22941d4449986ae 0x33ee024811899f3 0xea267ec3e709bd) (w 0x424277446b88d6 0x81c1ed858e99ff 0x7640de82a89a03 0x27432e868f0d4a)) (q (w 0x98418d831f0036 0xdb435a8937127e 0xf418f41bd8426 0xdb40de86b5127e) (w 0x84c2cb41bd8426 0x341627d87ce9a07 0x341e1ed83cf1261 0x77c15f800b17b9))) (q (q (w 0x32642c3857703c6 0x16a45b2824d1622 0x34262ac87c90972 0x96412b81450f29) (w 0x1f7c2d585d11502 0x34362c78ba49a17 0x1f32687c1c9043e 0xaec3e04d118776)) (q (w 0x345610382f29a27 0x344c36383c10f99 0x142474d138096 0x122c3634d178786) (w 0xfc468b4d198782 0x12343634d1b8752 0x346c1ce83b91696 0x344c30288a51a32)))))))) (q (q (q (q (q (q (q (w 0x1f543e4859f0096 0x1b1a5a5cd110ab2 0x2e465c8848d07fa 0x2c8a63bc08b18ed) (w 0xee45c885ff0c6a 0x34443ea839f076a 0x15645a58c730b4a 0x2a463483c29723)) (q (w 0x32142c74c69800a 0xf040f28b190392 0x184c3078c690d8e 0x34441fe84830bfe) (w 0x2e441d488a50b4a 0x1f243ea8b4b18e6 0xae45d241e58ab2 0x163c68587c319da))) (q (q (w 0x22742d28c99190a 0x1f5463983a9114a 0x1f02634c5590f92 0x17442c3857703c6) (w 0x184c2578c690392 0xf0c23f86bf0bfe 0x1f3c20080030092 0x31cc5c883a903ca)) (q (w 0x1f241f18b4b0b4a 0x79668885590faa 0x1afc2ff86131a11 0x15641d188a508fe) (w 0x184e64f82ee895f 0x72c2c78ba5055e 0x80c1048c769697 0x180415f81e30aee)))) (q (q (q (w 0x170c5a586171932 0x12bc1d485bf0842 0x8b402183c30f7e 0x1f24001800b0456) (w 0x93468887cb0faa 0x15640f285a90972 0x12bc5d88b229697 0x1f543e483c11a32)) (q (w 0x1f340f284b90ab2 0xed43e641e59696 0xbcc15f41e583ca 0x2d2e1d18400895f) (w 0x2e462df85850751 0x2e442c7839d16c9 0xabc30088a50c22 0x89425c8c4b1932))) (q (q (w 0x1f24001804b0456 0x15642bd81fd0faa 0x8ba5d8c1e51262 0x2b415986c703d6) (w 0x1f02634c5ff0c02 0xb6416f8c7785de 0x15642bd81cf18d2 0x1b1a634cbb103ca)) (q (w 0x3426056872d8e5a 0x342e30088a50c2d 0x18ac1118bb11a12 0x15ec0fe8c691932) (w 0x34260f289310ab2 0x1cb400282bb1895 0x191c3e8472d8af6 0x24dc38b85e1089a))))) (q (q (q (q (w 0x22c3a1827d04c2 0x1f6c2c783d707be 0x181468487df0c8a 0x87c11187bf0e5a) (w 0x31a464c82470496 0x75c2be820d1762 0x24c42ac857b03fa 0xabc3e04bb183ca)) (q (w 0x171464c86110c02 0x794498857b03fa 0x31a62ac8bb10b4a 0x73c0f48ced057d) (w 0x1cb41fd8c7a99db 0x15645d885a903ca 0xae43e0472d8f7e 0x185c3008ced0e5a))) (q (q (w 0x163c1cf83d707be 0x794498857b03fa 0x174412c8253039e 0x2ec42d28c6918e6) (w 0x79449885e30ab2 0x1cb62ac8bb10b4a 0x2e4464c82b51149 0x7f43ea87c9190a)) (q (w 0x16940f289310af6 0x1efe39685591762 0x1714591839f1581 0x1f5405682b51932) (w 0x794498857b03fa 0x1cb42ac8bb10b4a 0x171430b472d8f7e 0x18442e84c699932)))) (q (q (q (w 0x18044528c69039e 0x169463987bf0e5a 0x24c42bd81fd1762 0x48a0f2c55903ca) (w 0xa2c134472d8092 0x2ec61eb858e8f7f 0x1e02634c1e70049 0x1db2676c8c1098a)) (q (w 0xe8c2384d09898a 0xf9c4844d11873e 0x346650589a69a27 0x99268dc6ff0c09) (w 0x6340ab4d1d841a 0x347e1158268831b 0x1f5c690c1e50fb9 0x80c0fe826a9a47))) (q (q (w 0x349e0858d189a4b 0x26b2694c159021e 0x246a4d6cab1008e 0x3252695c39d080a) (w 0x34b62b486ff03be 0x34be27a84ef1441 0x38401183d30069 0x6043e84d318976)) (q (w 0x20ea4bac9750e86 0x182699c84b0882 0x1bd41174d35808a 0xa6c14f83749a6f) (w 0x1a2e345874a9a73 0x26e619c81791371 0x157a545c4cb1515 0x2ac248455f8726)))))) (q (q (q (q (q (w 0x162e2b5858a8923 0x31fa611c3091845 0xe3c5f9497592ea 0x172e1c885ca97e7) (w 0x1c523ccc0110f31 0xe4439747158ad2 0x12c626484b08e5f 0x2e4263fc18502ad)) (q (w 0x245624b918ada 0x34ee4df8ad6958b 0x1b62591ca0f1645 0x145d446d98712) (w 0x321e0a48c869753 0x30a2516c3911459 0x12c2004c2994f2 0x1e6269ec5a30b4a))) (q (q (w 0x14a4258479983aa 0x32ce15e8cb28963 0x156a122c17f0489 0x139c202455b8012) (w 0x58c3dc4d3f8092 0x217c6484d4191d6 0xc00281189923 0x156458183c29a87)) (q (w 0x90c4a34b039262 0x251e0018b3a8487 0x26a42a04b3b82b2 0x22f422187689a8b) (w 0x35261f38a809a8f 0x352e13581db1929 0x12ea6a6c56d1a79 0x272453f4d4f878a)))) (q (q (q (w 0xaec17a4d518dde 0x30c469589f69aa7 0x355e0b987a09aab 0x35662bb89650b1d) (w 0x2326adc64f0fa1 0x164046424b8496 0x168c025822e9abb 0x79c0d94d5f8b4a)) (q (w 0x11144574d6185e6 0x31cc2e84d638eb6 0x446244d658b4a 0x4436e4d67801a) (w 0xa441458c8f001a 0x32ae655857a991f 0x35a600183fb0ca9 0x31b655b8c6d1ac1))) (q (q (w 0x35ae00489e1134d 0x166a6b6c3e709c1 0x86c4c94d6f87ce 0x2dec44686309327) (w 0x9ac2c684369ae3 0xd2c1a48c948b1b 0x73c38d8a189ae7 0xae464f471b8692)) (q (w 0x1c26384859a9aeb 0x35de68581e30dfd 0x2a9a6bcc2b9173e 0x440dc4d7b8a4a) (w 0x35f62b48007001a 0x6ca6bfc2ab0f31 0x7540068d818022 0xcbc024811a9b07))))) (q (q (q (q (w 0x32a41964d859842 0x7ac2ae4ca9822a 0x361e24385fe8abb 0x1f726c4c3fb0b51) (w 0xd4c6bf4d8b8c06 0x2a4a6c6c331065e 0x12dc25e89e1079e 0x3646199832a9b1f)) (q (w 0x364e37f83c10af1 0x16926cac64b0fa1 0x35626cbcd6504a6 0x76c1354d998406) (w 0x36760f482ec9b37 0x10d26cfc1ed1ab1 0x78c6bf4da18096 0x32aa6d1c2ef05e6))) (q (q (w 0x78c3eb4cab83c6 0x36961a583491932 0x225626e88950c61 0x32641838da505d9) (w 0x1f726d2c34b0692 0x307a6d2cda50572 0x7943ec4da78522 0x36943e04da98fba)) (q (w 0x32c465a8d7c9b4b 0x15dc1038da29b57 0x2d0457b4da383c6 0x11c0258a829683) (w 0x3400887709b5b 0x36be3c480070f12 0x4400680070df9 0x86c6104db191e2)))) (q (q (q (w 0x4400381b49b67 0xc1c6be8d0a9b6b 0x3400387f29b6f 0x1eaa6dcc8b30022) (w 0x84c5354dbb81ce 0x332e665874c94d7 0x36f645783e711a1 0x36ea6dfc06b0e99)) (q (w 0x1ac45d4dbb81e2 0x84c4244dc18ece 0x1c3fe4dc39066 0x1cfa6e2c00d0022) (w 0x1e520bbc17702e6 0x37126e3c0eb01e2 0x1c36e4dc591c2 0x3726477800d0022))) (q (q (w 0x13ba646c0111919 0x372e2438acd1b1e 0x37361e883db1221 0xf561e683d51221) (w 0x29c22dcc5b90bb9 0x88c65d4dcf8452 0x374603a88ae9977 0x2622631cc63115d)) (q (w 0x31f44574dd3894e 0x375e13d83709bab 0x17d26ecc3f10b4d 0x17a46cb45f588be) (w 0x26741774ddb8b4a 0xc7401f8218933b 0x10a42e8403f8636 0x4f402d852c8853))))))) (q (q (q (q (q (q (w 0x244c43e4ddd8282 0x2c344c3491394fa 0x2c360ff82a294fb 0xafa6efc5ad1a05) (w 0x8041514de18016 0x2c8a6f1c08d0112 0xe6e1c983910736 0x37961a5822112d5)) (q (w 0x35c61a385011ae1 0x12da6f3c2b90c05 0x73c5554de9815a 0x137e40e84de9557) (w 0x37ae19a82fb0379 0x37b612c82530119 0x9840e481d71ab1 0x12c6f7c20d045e))) (q (q (w 0x9742ac84b913ca 0x37ce27a81429be3 0x16ac2c985a31191 0x17d22c9c3e30aa6) (w 0x9a421a858d0b3e 0x182c5eb458d88be 0x18c431982410beb 0x2f5e28186c48483)) (q (w 0x22fa5cac3011729 0x37de2d18df587ee 0x56c0b781570f99 0x177422382429bf3) (w 0x111c2d942438bc2 0x37ee0c881568b67 0x23042f0844d0eae 0x2bec45f4dfd8c9e)))) (q (q (q (w 0x216257dc4fb0a16 0x2be43d44dff8572 0x56c0b781790f9a 0x20f2701c3731c03) (w 0x2eda702c2f712ce 0x140c3644e079bf2 0x181c5564e098a0e 0x8dc1068d64955b)) (q (w 0x20f201fc03f0636 0x231c4c382f7188a 0x16946798dee9c17 0x10343624def8c96) (w 0x17742ef86090afe 0x37bc2d5862f0c66 0x1ae449b89c9143a 0xbb2706c6b50d6e))) (q (q (w 0xfc0f482a7193e 0x23244638553103e 0xfe2aa87030d2e 0x24fc01f825d1c19) (w 0x154c46188870d6a 0x1c04464862b118e 0x216432588cb0aaa 0x18bc411873a9c1f)) (q (w 0x207c2da820f1c23 0xbdc17d861d0cc2 0x383c4c38b8f1c16 0x1fd446188590676) (w 0x192c46585550e06 0x259a705c8cd107a 0x23347058e0f9aea 0x382e3158553107a))))) (q (q (q (q (w 0x2f5a583c4c3160d 0xabc3fb4bd78a0e 0x7a42f7826a9c27 0x194441e8e15933e) (w 0x18ac4638553103e 0x17d40f987f69c2f 0xc6c106820f190a 0x181c30082a7055e)) (q (w 0x23242a987f51186 0x159411b822e8beb 0x16ac20985a519e6 0x174c2fa862f0c62) (w 0x9744668651107a 0x1adc49f89c91c2e 0x232431585530d6a 0x21642aa86a70e1e))) (q (q (w 0xd9c42c833b1c0e 0x2332209ce0b1182 0x104c2fac83d1c1e 0xfa209c62b0aa6) (w 0x18ac70b883d0c96 0xfe46686b5127e 0x9044c585070ac9 0xa1c465864b1182)) (q (w 0xfc13d827504e2 0xd9c3fa88c30676 0x1554353870f0d0e 0xfe35b89c90826) (w 0x1f32120c9e9118d 0x2e540b7878115e6 0x1d5c077864b1182 0x9ec13c82871196)))) (q (q (q (w 0xfc41e8241103e 0x9bc2fa88590676 0x230c2aa86870826 0xfe31585530fea) (w 0x3332209c7010aad 0x7ac59c45558c16 0xbdc6ce883c8d4f 0x366259ccdf906de)) (q (w 0x2e564f4899f03d2 0x333646385531c29 0x6e130801b03b1 0xcb20ecc58716ed) (w 0x20f26ccc1010562 0x231c2a98e07972a 0xbdc30e8e109c17 0x9ec109883d037a))) (q (q (w 0x216419d8e0b103e 0x232c2d687f5110e 0x18ac2a985f5007e 0x198439d8c349c17) (w 0xbdc30e82ff1046 0x84c19d8deb037a 0x18c40ad8afa986b 0x1f3435a873106de)) (q (w 0xa9c18d899b127e 0xb0c17d860b1a16 0xcec1098c35050e 0x154c3fa88c3110e) (w 0x1c0c32588c1007e 0x333440f85570d0e 0x18ac705883d119a 0xfc7078858807f)))))) (q (q (q (q (q (w 0x154c315883d119a 0x231c2a98b94807f 0x8346c4499b8c8a 0xa9c056831b134e) (w 0x356257dc6010bfe 0x33360eb8c3583e6 0x36260f18d150aed 0x18d430082af0fee)) (q (w 0x24dc31acdf10b8a 0x9ec46688c70aa6 0x232c41e899b103e 0x382e01f88cf0c8a) (w 0x25b419b833507c9 0x6a1f2c27b06e2 0x23241098261199a 0xf9435a89371c16))) (q (q (w 0x154c3fa88c310b2 0x266c40f827b118e 0x1a4432288cb107a 0x23046fc85570e06) (w 0x333601f88cf0c8e 0x24dc00d81ed1869 0x1ad4055820d134e 0x18e4196832b13aa)) (q (w 0x2bdc56782b906e6 0x1a446fc8ccd1c0a 0x155c40f870304f6 0x232c41e899b119a) (w 0x233c32386451182 0xfe4638553007e 0x266e2bb8d251ab1 0x2f5c312c6250a7d)))) (q (q (q (w 0x22ac03a87cc986b 0x1244d34ccd82b2 0x83400d881e9c17 0x7cc1018d650482) (w 0x154c2bb8d590392 0x20f43268649118e 0x21c42ab87030d22 0x1246664e11807e)) (q (w 0x342c15d8d1907f6 0x8342d48d65039e 0x7a40f6881f04c2 0x231c2a98e1103ae) (w 0x233441e864d0c92 0x3562666c03f10e2 0x18a268ac5771a2a 0x112436284c10c12))) (q (q (w 0x18b2708c5e10b66 0x18645eb853f0baa 0x1c5c708857f0c3e 0x24dc4e487291352) (w 0x333434d869d0d3e 0x193c46088c3110e 0x19344658649119e 0xfc43885570e02)) (q (w 0x207c109801a8bab 0x81c6bc824110b2 0x35640e581f30406 0x192446385530aee) (w 0x1a44466883d0c9a 0xfc43885570e06 0x128430b46919192 0x216457b8acf1432))))) (q (q (q (w 0x207c130820d0426 0x154c34881d703d2 0x233441e8649118e 0x1286464803f10e2) (w 0x112430c8bd70c59 0x272438b8a850bba 0x16b4250869b126e 0x230446188871192)) (q (w 0x232c32488cf0c9e 0x21c42ab87010c9a 0x2c746fb44a1807e 0x16ac2c98bd71156) (w 0x177422484410f9a 0x1b8c38b85e11bfa 0x216434d89370c42 0x12842fa8ccd0baa))) (w 0x230c44385570e02 0x233c32788c10aa6 0x21c432688cb0c92 0x4a1807e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1491103),(13,11143157505202449629224),(22,7969898751338826858631),(31,14362107969),(39,12953313437),(49,1058448728715903115),(60,13960339638),(61,118211594338439),(75,15100797085),(88,819742553893200006),(89,15237983500607276408858),(100,309519165923712737481087778833),(101,1094503917571096746),(105,309514329630138468605683433504),(118,123615100291544634567647238),(119,1441220604597805088),(142,981886983952629915),(143,8412728724089973891266),(169,1094498417932353582),(187,684626314707345437),(195,113261911859231),(198,12953313433),(215,3689583029963033214994),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(222,2170381255323172849328379369218082),(224,14905419600110310195234),(225,873791246241448070),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(236,1085494518957334697),(238,96768768680071),(242,1094503917570736158),(247,819750800968704134),(248,1035923583082487942),(261,70124486732194071539032209),(266,13355924648406880313355),(267,10994520702001000833034),(268,10994736874783114616842),(270,571997214079711165617330774162),(279,837765199746654346),(280,1053937981860438154),(281,1053944578930204810),(282,1053944579064422538),(286,1425454),(287,3689583029963033215003),(288,117660026536111),(289,33615797792288566055551687413644021402669643268130),(290,436899745752383513),(293,7674638263316823408785),(321,114859759342597481028821024),(323,117269494144196338226946082),(338,37781330205425513064038426),(340,168228769128466),(351,837769598330101906),(352,1089973376486105234),(355,8671010157771131052167),(357,8412728729037172129949),(358,29319808829428677921341469),(359,11806208973589042167833),(360,128150416794022560659816468),(380,122105197422654854925770786),(396,109411771653769707727052827),(400,102816485294234),(442,100067639132328),(447,11812593707),(458,1058466873409249419),(459,65289816507437976481112200),(461,16913424579),(470,12323893258702270578760),(481,963883583378350214),(482,1035941177416278150),(483,64685206127272410331078795),(490,1094495120404390089),(498,8296297843674519892464791837753376),(511,1053962173398221003),(512,981897982156300426),(513,1053955576194228362),(514,1053962173263995018),(515,1053962173398212746),(517,1630361895557636173),(521,3309667),(522,100062068219937),(532,1135039063398908045),(555,34155991763778153507848224),(556,34155991763778151360233489),(563,8892357587952331268290),(565,72846193301957052991029393),(569,1080987069898670224),(570,12987016787981905813536),(573,185823102918674),(576,68916704768357243050016915),(583,981902380739747986),(584,133055739748507),(588,1139531114798727325),(592,14362107952),(599,6863017556719449718930),(600,9335146994218279608473),(604,1094504467595583690),(616,8412728726838417309849),(617,12214460433),(623,27808651491857247890653210),(633,8634062630277010899082),(639,1002769214442788679370135896130),(655,9335079445721964413122),(664,1135030266232520860),(665,12987016787981636993041),(670,1085496717980950733),(682,37783248851484801260388386),(683,2900067),(685,8375664079363223412871),(686,1089995916138832007),(687,16242262243),(690,13429734148749316948012),(705,127006881423459),(709,1080992019110232231),(710,8892389103251702014097),(711,131957033337000),(729,13577366650333038387277),(731,1026942225505468625),(732,7464827991973284322505618016829484),(733,13429788193594314162220),(740,7674768884197953249416),(741,1026942225236975816),(742,1135039063399416012),(743,1135039063399415980),(744,1135039063399170220),(755,127005942538409),(762,138553633456315),(764,1139545412208287850),(765,16443400371),(774,1675407238955171892),(777,1135040711928242354),(778,127005942538375),(779,138554908508340),(786,940940819941187561208723243088),(787,124523528821360612035919904),(794,3367756931113616816270256703731178274422128687),(800,16443482301),(809,14351864145614343323654),(810,1035945575932575878),(811,14499438098204019736582),(812,14647012050793696149510),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3023169),(818,3514655),(819,3547451),(820,37782916774058281973399612),(821,3186959),(822,1040449725382910154),(826,123709488152729),(827,3514653),(828,133605831155925),(829,3383583),(831,15100985468),(832,3547423),(833,14647165183078376472610),(834,14794739135668052885538),(835,3187043),(836,3186983),(837,113261912653855),(838,3219811),(841,13893181639),(843,3350827),(844,1445681871819456550),(848,3547439),(849,3186995),(851,1040455772629491847),(852,1855536378965262368),(853,3416379),(856,309519165923766777377276010522),(857,80273610948675),(862,3547457),(863,1139544311555875029),(864,2028448957264014187361744988487686),(865,8966104026352293486731),(866,14942313105852063088706),(867,711649014735487006),(868,15052993570294320398402),(870,1711436585126035541),(871,601711705396749296539289641154),(873,3481935),(874,3514703),(876,3689727162745442861074),(878,126453636219014),(880,13356005721448725102666),(881,3416411),(883,3514715),(885,133050705985670),(890,129206576603275),(891,1080944184179867760),(893,702641815480746012),(894,1053922586415644778),(895,15705358563),(898,2974017),(899,3416427),(900,1562807901146923050),(906,1090000867430719627),(909,70729281732942006387622062),(910,32342381650910976496189482),(914,133605092802707),(916,3449209),(917,1008925627771396248),(918,8043694749126906568850),(919,69823509818040105039192202),(921,11584965138294637936671),(922,4612194984565083414608),(926,1418702609883824188),(931,2842959),(932,73449401725068866288173190),(937,11585118278274758623261),(952,684627416971264024),(972,1026919683100868776),(990,114363102503051),(991,106114617548970),(1008,127008090284233),(1009,109962371203209),(1011,100065357152390),(1012,837749804301860922),(1013,864771402066083904),(1014,11806208973589243494429),(1015,132502896590993),(1017,927821796849270862),(1019,117659825176744),(1021,981864992377716826),(1022,1008886590141939808),(1025,1035943925054292115),(1027,8633918497494601515146),(1029,1053958323832209555),(1031,34156139261156903793066016),(1032,1135006073687965820),(1034,1040455772226904199),(1037,8412728724089839599810),(1038,1562782060006162458),(1041,1072111691360620170398830813226),(1042,34156139337730741036646417),(1043,1094503917571219669),(1044,131957033476273),(1045,133605160050835),(1046,12765561280206010277917),(1066,1855536378965327952),(1094,3121499),(1098,7708172377343631389729685710012442),(1102,133605831188693),(1106,133605831123122),(1160,1094495120471548102),(1161,8855301942176215605295),(1162,12322934001327489499206),(1163,1026942225639678146),(1164,12282380345),(1165,13893189833),(1166,123709488226505),(1167,126453501255711),(1168,2629919),(1169,1445673074652561430),(1170,126458870825049),(1171,105565532897453),(1172,1080987066072694873),(1173,10551947470165694996502),(1174,129206509478033),(1175,981904030141407378),(1176,1094503917638443206),(1177,128106997817542),(1178,8412692696941886718105),(1179,3383599),(1180,12986944725439260139551),(1181,1035947773545144347),(1182,29319698112917294823981078),(1183,3383611),(1184,2892091),(1185,1080990364070584401),(1186,990912328437547147),(1187,981886983818403975),(1188,13893165238),(1189,8412670175645416308881),(1190,1058466873409683663),(1191,133606435217622),(1192,8855477612254001168582),(1193,118211393175687),(1194,1094495670428688586),(1195,1026940026280878283),(1196,8412692695292820635842),(1197,133603012305043),(1198,8966158066798841749651),(1199,129205167055014),(1200,113813212455110),(1201,1044962121573015718),(1202,127008761258150),(1203,133603213639863),(1204,13893156945),(1205,1094478076094898346),(1206,11806425149669892284448),(1207,8670739917045080899614),(1208,68916594069877302637379729),(1209,1040440377856114857),(1210,1008911880251637793),(1211,1044962120431952007),(1212,8965991420966902775942),(1213,123708951281809),(1214,15100797073),(1215,129207851761754),(1216,127008023134343),(1217,1135041810500346034),(1218,133605831139541),(1219,11806479192865622130736),(1220,138554908508345),(1221,1711436585125765173),(1222,1657386792527454249),(1223,116560246309013),(1224,14430118089),(1225,132503701938349),(1226,132506923163821),(1227,837771247731761298),(1228,1445688469694529562),(1229,1080990919329964198),(1230,106115154460831),(1231,1044962122311065775),(1232,1139531116141191322),(1233,37782916796570231252451357),(1234,1139513522008596634),(1235,117657543196806),(1236,3514721),(1237,2892097),(1238,1085481321395085451),(1239,29319845686869884500394006),(1240,3121473),(1241,3383643),(1242,2892123),(1243,2842939),(1244,29319845686888028321480733),(1245,1134987379708313724),(1246,878304192523108507),(1247,14765744323),(1248,1414228693312036890),(1249,96768768712843),(1250,127005875388591),(1251,9335079443522806939842),(1252,3416445),(1253,14315123807345938333762),(1254,123709622239385),(1255,133606032556210),(1256,16309330098),(1257,846779546229497995),(1258,103366643826827),(1259,29319845722916825407553568),(1260,120411020517523),(1261,873798942822842502),(1262,1058448728581857446),(1263,12550660235),(1264,1761475),(1265,1062978718233223343),(1266,1094504467595583658),(1267,120407261962387),(1268,127005875372207),(1269,3383631),(1270,29319698112943136233275424),(1271,1094503917571162290),(1272,127008023118031),(1273,14430101705),(1274,1085494517078286505),(1275,1035945575462789254),(1276,990912328639307915),(1277,1044962120432017583),(1278,127005875364010),(1279,1134992872366907451),(1280,1035913680564756539),(1281,1035930179346112573),(1282,29319845722916825407619104),(1283,15503745190),(1284,1490974),(1285,968374534997622918),(1286,133056142303399),(1287,16309330130),(1288,102816149790859),(1289,118761685950611),(1290,118211795427475),(1291,1035930179481075739),(1293,102816686727315),(1294,3481969),(1295,8412728725739308441804),(1296,1135030266030686301),(1297,129206173802669),(1298,1135039063399211180),(1299,1080987070167130256),(1300,3383659),(1301,127007553347719),(1302,1026940026482221263),(1303,11745411121),(1304,6494024117452704669832),(1305,34156139382775536758947882),(1306,118211460325511),(1307,87421711761561),(1308,37783211921949166198521888),(1309,3121515),(1310,65289669010057027776749704),(1311,102816753819802),(1312,102816149790893),(1313,19647258443769736931311642),(1314,133603213631654),(1315,977373487780929670),(1316,106113543676058),(1317,37783101309053563100954672),(1318,8265127720761850642528),(1319,1053944579131490442),(1320,914333540640047243),(1321,8892357580805304344770),(1322,129206509420683),(1323,129207784136843),(1324,129207783759915),(1325,1139543212648317098),(1326,11745411115),(1327,129205167063215),(1328,11142342353119804178449),(1329,1008885487811026975),(1330,1008893187614048303),(1331,990912328639144083),(1332,3481963),(1333,32644945066126123295170586),(1334,842270998598623402),(1335,12685009069),(1336,11745444009),(1337,13355929156954310008879),(1338,7121204408759574691976),(1339,132505044328583),(1340,14698438810),(1341,1058466323049865370),(1342,309517654212968340240143417392),(1343,14020088508102268911676),(1344,4612172457219889520669),(1345,1094495120404332698),(1346,13577366650333239574576),(1347,127008023109834),(1348,1058469622188712090),(1349,68917073748282960992985282),(1350,1058469622188753101),(1351,7084252354570109820987),(1352,118211594215559),(1353,8412710712439907877058),(1354,1139544311555596466),(1355,936862535503896711),(1356,96768768565387),(1357,118761685573767),(1358,1013430326775767194),(1359,14698143891),(1360,8855301946026721869968),(1361,123709488275654),(1362,927847080649941009),(1363,8412728726839155589314),(1364,118211594543239),(1365,105565532823704),(1366,133605830336563),(1367,8412728729038447247554),(1368,114363102093451),(1369,129204361674891),(1370,851278747542053002),(1371,1695939),(1372,1035929630799093894),(1373,8486326530506415726726),(1374,1035928531555958918),(1375,1094477526070542490),(1376,73451099037217024275710150),(1377,133605361385687),(1378,8412683683694915035271),(1379,87971601817739),(1380,12281389107),(1381,14430126281),(1382,120410617782426),(1383,1094498968359362743),(1384,2292172282847133573443739837628450),(1385,101167352160403),(1386,127007620407462),(1387,70730278001252019864174786),(1388,11806479192865420607517),(1389,109412682498185),(1390,109413823348873),(1391,29319845722916825340444701),(1392,32342381650910976496230442),(1393,134702725243050),(1394,127008023134415),(1395,12765709902292852490266),(1396,9335146991469098057834),(1397,1013413832088191132),(1398,13960339531),(1399,1562802403186245664),(1400,29319845736440270149648410),(1401,10671562897),(1402,1657386792527601705),(1403,1099011914909311159),(1404,102815075917981),(1405,52177148344211130842547248755726843963),(1406,104576695564619044209549341),(1407,13577312604388730871887),(1408,8966176068551893532811),(1409,73450914556265487358607560),(1410,1085494518957400233),(1411,1585320400450560032),(1412,1139544311555612853),(1413,100616656593031),(1414,8855301948225745174700),(1415,1589839395724034140),(1416,73450914385104509913620614),(1417,37782510927659966457446429),(1418,10671570977),(1419,1094501717742641359),(1420,70126220951341723301773506),(1421,34156139369260889183813712),(1422,12765561280205473407007),(1423,134704604553426),(1424,109413756493959),(1425,1135040711928479954),(1426,76171292811814382176207058),(1427,37783212016548400826122288),(1428,1562802403186180128),(1429,130306021105866),(1430,100617193595046),(1431,869295345343209638),(1432,1040450275608510665),(1433,118761685901447),(1434,121509995208909),(1435,138554908508349),(1436,792351448504734321265416347708),(1437,981886984019738759),(1438,37783211944482009621430304),(1439,1711436585125773369),(1440,73450582312183786861117594),(1441,601710194387062244390360170690),(1442,986403780672577675),(1443,1094495119531794579),(1444,123709488275666),(1445,981901830581215370),(1446,1302555),(1447,127008090284239),(1448,127008090284167),(1449,1040450275608510671),(1450,100062067957777),(1451,936836693155217457),(1452,118761685852295),(1453,1139544311555645621),(1454,123709488251033),(1455,846779545692643467),(1456,309519165923766794971811274812),(1457,9298240006267967611082),(1458,76171292834334579537576138),(1459,76171182131347190535807180),(1460,12349530163),(1461,2271899778577775247328590166507564),(1462,15100797081),(1463,132502896558225),(1464,1058449279075721355),(1465,13577744959299411337320),(1466,120960976511003),(1467,1044962122311000233),(1468,34155991687204313848217632),(1469,12765709898993713274909),(1470,544757697290793403921059741836),(1471,73450176443267473141342355),(1472,777500098112323837167787278395),(1473,12765628834750780817487),(1474,12766097217358431739983),(1475,127005875314841),(1476,1932097572630626384),(1477,12064490416065755627530),(1478,9335079443521531822237),(1479,11806479219254303875113),(1480,72846525446946367144100034),(1481,517282369375238866231122870084985850134562),(1482,1080990919330029743),(1483,1058452027854921882),(1484,8377170021389043374715695199281226),(1485,8634058125027915120778),(1486,1094478076094898315),(1487,1094477526137757862),(1488,8412710713539151020189),(1489,87421711761553),(1490,8560329705972183711912),(1491,1089973376687325330),(1492,1089998115900416135),(1493,127008895590607),(1494,1085496717980852429),(1495,71633466935078354268979229),(1496,131957033410728),(1497,11806479192865622130720),(1498,990912328638898323),(1499,11806479192865622065184),(1500,1589821252104241226),(1501,1302561),(1502,7969822195093433688209),(1503,1418684466264162330),(1504,309514329630174497402702397472),(1505,936828446482432033),(1506,8966176069101918019757),(1507,1094498968963268755),(1508,7160225445169943149278860122120266),(1509,8412701699742960730266),(1510,1094478076094898330),(1511,111225787599529900205940815),(1512,6494033124652764766344),(1513,12765561280206010048535),(1514,13097638680886774136866),(1515,122408351372412926619615298),(1516,129207314809039),(1517,1044962122311327951),(1518,8670987639222433071242),(1519,8892357580805170086082),(1520,1103511116020621519),(1521,29319845736440270149992480),(1522,1094478076094881962),(1523,8597223195222067519686),(1524,14430027859),(1525,8265136760399987286172),(1526,123616834470152191827386402),(1527,8296297843674519892463142905856032),(1528,3689605547961170067474),(1529,1026942225639629000),(1530,15828238769223822409760),(1531,1094495670428213395),(1532,8929206034605851328658),(1533,1040449725315375251),(1534,8855477612254001307846),(1535,8744783628215627874498),(1536,1085496716369977514),(1537,8892371093253319475216),(1538,846779546028163211),(1539,13893189814),(1540,1657386790648487984),(1541,111232981829703800906448928),(1542,842273196547989638),(1543,1058448728716075162),(1544,71032730812578761746538634),(1545,1094478076094660755),(1546,76472675500278829288685715),(1547,7674741838960152158348),(1548,869298644146520221),(1549,8117414157133615882380),(1550,73450582456301174027010182),(1551,1040428282691272873),(1552,103366643761299),(1553,106115288629401),(1554,139098825031710),(1555,5829873742162616893457),(1556,8412701705241055789210),(1557,19647258443765338347929626),(1558,19647221500734295821754394),(1559,8966135548799832473746),(1560,1053962173465280650),(1561,125358755668103),(1562,551320579881437792454710525436746195861570),(1563,1035946125889749126),(1564,8486488680436113498246),(1565,1094498968963571890),(1566,1094498968963571893),(1567,73450582456316567458594962),(1568,11745443889),(1569,8633913996643820191879),(1570,127005942538415),(1571,7896008188952144519229),(1572,873794544776331398),(1573,8523413684433464967302),(1574,8043465016613079097377),(1575,11806208973588706598929),(1576,118211795869831),(1577,1040450824424702118),(1578,69823878766432928203858114),(1579,73148498426729119146459270),(1580,129206173646957),(1581,15369691343),(1582,1630414672719790122),(1583,1044962121573064870),(1584,15638126793),(1585,1008919575893114927),(1586,8855139785649448001595),(1587,76171182131347188388020378),(1588,891813343278465159),(1589,14430027865),(1590,7637780809464249835658),(1591,123708951314577),(1592,842273747377635483),(1593,129207784546474),(1594,1080977169931173935),(1595,101167016427550),(1596,113260302041135),(1597,62871743471239490652143663),(1598,1008893184392683567),(1599,10671595665),(1600,7600896314770914394139),(1601,12987070831177165439005),(1602,1085496717980573866),(1603,554660008826812758685718421535),(1604,113261375897744),(1605,927847086958313519),(1606,1089996466230231208),(1607,8486529200736387342511),(1608,837768498281513018),(1609,7158129430350789689478),(1610,8412526042313250930856),(1611,56523923687580202316316702),(1612,810742502202261534),(1613,864790096045736000),(1614,100617260753031),(1615,1135040711928258738),(1616,12416573609),(1617,968389381022015641),(1618,7084391984856363483200),(1619,102816082665626),(1620,986399381686542483),(1621,69823804974949733793865862),(1622,1094503917571063974),(1623,1094503917638443174),(1624,102816753819818),(1625,1099011912359174291),(1626,101716571013289),(1627,995415378779332754),(1628,837765749569536138),(1629,1139539913509134509),(1630,1080977166776803345),(1631,1135026963334570077),(1632,100617126535303),(1633,1008925627704213656),(1634,702645111263797276),(1635,981868288160776281),(1636,101717107974310),(1637,927843787483856943),(1639,12322906976431257542726),(1640,8966153565948462915718),(1641,8929206034602898112647),(1642,981897978128842799),(1643,1053921484756082735),(1644,53199082463666751790989448),(1645,309519165923789311318398599185),(1646,1139513522210095274),(1647,127005338452103),(1648,56523923687580201645129758),(1649,1135028616763613340),(1650,8633787863964255625246),(1651,4169450602747650056209),(1652,127005405601927),(1653,8412728724089973784721),(1654,123159664853081),(1655,1085496717980590253),(1656,990912328102027403),(1657,129758144512139),(1658,8892141388778314014750),(1659,7969898751338826858641),(1660,73450656274812013314064562),(1661,7490215850328657715346),(1662,12765628834750780792858),(1663,990912328639144093),(1664,131957033476281),(1665,13355929156955920621615),(1666,8043492053604476100638),(1667,1094503917571219657),(1668,711652310518538270),(1669,1135040711928217778),(1670,72544072590563283458965672),(1671,594282251772298576948570202283),(1672,1080981022584717456),(1673,9298212923638247186507),(1674,1080990919330029734),(1675,65894353330339971014918343),(1676,100615112966278),(1677,1094503367748239538),(1678,96768768655403),(1679,129204428857483),(1680,129208119705630),(1681,15771877406),(1682,15637799081),(1683,6899906529720758517894),(1684,102816619421830),(1685,1053962173465305226),(1686,70730536080009972552138919),(1687,9298167934925336166493),(1688,534855083523247080757034950800),(1689,1080977172481187921),(1690,918845935957803149),(1691,71032066680241516312887467),(1692,869294795721678993),(1693,8634067138824709456076),(1694,8707921672962785788108),(1695,1053963822531436699),(1696,9298167905236373741599),(1697,837756402579759239),(1698,1932097572630626336),(1699,9298086833846011830353),(1700,37782916841612276182507549),(1701,8412539555311223431340),(1702,8671001163217602461900),(1703,8486475169637231820934),(1704,13023964328121953124412),(1705,133602945056915),(1706,70730646931632093517660294),(1707,7084252339176946802713),(1708,1080990919329906854),(1709,106113476067358),(1710,7674638263316085186705),(1711,8707921672960638042284),(1712,7158165463547801387146),(1713,8265069165717538734161),(1714,9298240006267967209642),(1715,68915929865478614002499718),(1716,1058472370632253579),(1717,13087424650),(1718,12765628834200420999194),(1719,13355924648408021327914),(1720,37783211917454912755327005),(1721,68915893012529460567990440),(1722,9298253512116429856951),(1723,623995230677273731467394228391),(1724,623995230677291748065262600361),(1725,68917073748281861346967709),(1726,124806650757288),(1727,8412557571359201657000),(1728,564559297457987292910505246854),(1729,8412526040113757872262),(1730,65893947393870761792094364),(1731,1099011914909573335),(1732,127008761110697),(1733,1098993769745989662),(1734,68915671624569631903293594),(1735,1026942225505468620),(1736,102816283967549),(1737,8634121186418619629703),(1738,132501755133982),(1739,9298240006267967250602),(1740,846779546430840979),(1741,100617126535337),(1742,1040432681274720431),(1743,8855477611151603597447),(1744,114363102224523),(1745,69823878815958778800079017),(1746,869298644481982494),(1747,1040437628540108969),(1748,127004197077022),(1749,8375664084311025746090),(1750,1094495120404078731),(1751,810742502202212376),(1752,1053941280395296874),(1753,846779546028318867),(1754,68915929865476964667949194),(1755,623995229164649726271867469996),(1756,927840490828922958),(1757,981870484633411611),(1758,8265123242997524987979),(1759,837748700830187567),(1760,133054732566575),(1761,1053944579600277547),(1762,1008905284121591904),(1763,711654509138894875),(1764,126455918198952),(1765,1094500068475199642),(1766,1094502817254269129),(1767,129205167055017),(1768,1008919572671488031),(1769,138554908549305),(1770,1008919576832639023),(1771,11806425149670160719904),(1772,1062978719374221482),(1773,1135036313881682090),(1774,41875225666782005104206695762565955729),(1775,109412398870107956040917039),(1776,837769598330101899),(1777,594274090083935937877033230476),(1778,8965986917367544127627),(1779,1099011913835569335),(1780,118761685672083),(1781,264939118081437491310331551778),(1782,1067467472507240593),(1783,50183144071448678265491975613448585263),(1784,6125889411706154261399130761199663),(1785,6936696433977169379421),(1786,1058463574069436506),(1788,117654254264353),(1789,12953313425),(1791,1094492369477591098),(1792,963873131104575521),(1793,96721961617860342659350576),(1794,133605025603641),(1795,1080990919330283695),(1796,123315045737123898500644930),(1797,963881931090575494),(1798,2482882998388219901117649700951444745789455002526386880559),(1799,1135040711928275127),(1801,8966081490760427208872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576697,get4 s2576697 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576697 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164e0e48d9f134d 0x216419e825f0635 0xb0c68582a70572 0x207c13b82730cc2) (w 0x23342ab82410e06 0x154c3fa88c3107a 0x19344658649119e 0x1284137803f10e2)) (q (w 0x130c5eb45d5927e 0xcf42eb86310c52 0x342c15c88591316 0x9cc2aa86610586) (w 0x1c04381881f04ee 0x20f446685570482 0x154c3fa88c3110e 0x1924467864f1182))) (q (q (w 0xfc438864d1196 0x1cc439384a104de 0x33cc55a42778baa 0x68446483810b4a) (w 0x18bc3c085ab0b5a 0xb0c16482fd1a16 0x9cc13e86610eae 0x155c1208703103e)) (q (w 0x7d441e861d119a 0x1754398827705ee 0x233c46584a104de 0xfc43886490c9a) (w 0xfe2a987f51186 0x1c5c5148a5d0b2d 0x29b2120c57d0bba 0x2e544634277844e)))) (q (q (q (w 0x182456842fd8ba6 0x18bc4c585dd0422 0x272450e85970816 0x1ad435b86b91452) (w 0x16b419d898714fa 0xbf617e883c867b 0x1d40788df51155 0xa9407281590f9a)) (q (w 0x15f42bb88c68817 0x38340e044a183ae 0x1adc4e483171316 0x175635c8a1d131a) (w 0x21646338c211c15 0x359411b82570baa 0x98410685a90b4a 0x231c68a81d703da))) (q (q (w 0x174c3fa88c3110e 0x2c9a2eac62b103e 0xdb42ebc6210c3a 0x207c6f785ab0baa) (w 0x17d442c833b118e 0x24c15445d58c56 0x8344d386a30636 0x16d42d28cf30cb6)) (q (w 0x18840f685dd0b56 0xdb45c78d1505f6 0x24dc35586b50e2e 0x216419d85d50d36) (w 0x230c32888c70bea 0xbf443885d30fea 0x24e464883d0c56 0x342a2dac20d12d5))))) (q (q (q (q (w 0x83457b82b915c6 0xfc6ef859710b2 0x21622eac5ad0c56 0xcf413083330b6a) (w 0x186431084a10c5e 0x1a8438b87310bba 0x23342ea870d1452 0xfc3fa88c3110e)) (q (w 0x16b417e881f10e2 0x18d2049c83d0126 0x2334463883d0ba6 0x368c3fb45b5926e) (w 0x2d6c57b8639178a 0x1c4c2dc4635918a 0xf9422383370c42 0x1c5c313837106e6))) (q (q (w 0x18d442c85b50d6a 0x20f44638df9119a 0x21c43fa88c31192 0x191c46082fd103e) (w 0x6a1f2c093119e 0x7cc2dac65b0d12 0x9842d781d71ab2 0x174c1098d031bd6)) (q (w 0x8c22dcca29126e 0x202c19589d50b26 0x2bdc56782b90c72 0x231c46685b910b2) (w 0xfc3fa88c3110e 0x20f42c8881f0ba6 0x24c46782fd10e2 0x2bb42cd459387ca)))) (q (q (q (w 0x6c34d87070b73 0x216432d82130d12 0x23342ee8e050b5e 0x10ec22088ab0c42) (w 0x25b431382fb05fe 0xfc3fa88c31bf2 0x1c5c35a86471182 0x24c46783e50b26)) (q (w 0x24e43882fd103e 0x24e217ec1e912bd 0x4243d443e5897e 0x23322c9c347188e) (w 0x24c46485af929e 0x380c17b89668c6b 0x1a462b984368d13 0x299a34dc3f91235))) (q (q (w 0x2cfc4c3469d891a 0x1c8438c86bd1392 0x1a8e2d6833b150a 0x26a42f0861f0a89) (w 0x1c4e35c86bb143a 0xdcc310862308ad 0x191c4608df90e26 0xcf2351c6a3119e)) (q (w 0xcf619d85ad0bae 0xfc3fa88c3110e 0xec41e38a4e8baf 0x22ac21d81e912d2) (w 0x84c2dc43c78882 0x110445583c7103e 0x233c32388c1107a 0x2164351843b0bae)))))) (q (q (q (q (q (w 0xdb21e3c591007e 0x1c6435e89c9167e 0x26c41b645b98e42 0x177430c86210c5e) (w 0x20f44b583330b72 0xfc2d68597041a 0x1a222dcc5910abe 0x20f44608e010e26)) (q (w 0x1a261068c5c8baf 0x1a8e5588a510869 0x110445586911489 0x230441e85d70876) (w 0xf1c2dc88cf0c8e 0x18d42c8855f0dfe 0xf1e04988711452 0xd1445f84ff0381))) (q (q (w 0x18bc2c9840d0686 0x16042bf82b90c5a 0xcf42ee88590c32 0x230c44385ad150a) (w 0x27e219ec03f0fea 0x2fdc32181b90bee 0x13dc27a87a9117e 0x150451585ab0a0a)) (q (w 0x188c45585dd0486 0xccc16482ff0c42 0xdcc21d84490882 0x23046fc862706e2) (w 0x20f419e88cf0c8e 0x18d42c8855f0dfe 0x1ad437687170e62 0x230c4438093078e)))) (q (q (q (w 0x1ea2049c8710fea 0x13ec28588bf17ee 0x16bc5ca42c989ea 0x174c464883d118e) (w 0x21c4049827b103e 0xd0e0f589a6867b 0x9ec40f85d31c0d 0xf1e46388710126)) (q (w 0x1bfc206c9e91079 0x9ec40f826f078e 0xcf42c888710126 0xcb408087a88127) (w 0xbb219ec333068e 0xdec148828b1c26 0x231c0f488cd04d6 0x23a145c093107a))) (q (q (w 0x25440c88be707be 0x1d41d587cd0aea 0x23042e988c5122a 0x2cac2d143c78c9e) (w 0x1ea227fc3f716ce 0xccc1a68a7f0a16 0xaec0e78d0a8b03 0x279467989a7045e)) (q (w 0x106c15d8cf88b27 0x1bd41d88bdd134e 0x11042be88ab1262 0x16ac2ef85dd0876) (w 0x231468a81ed0b26 0x34da2dcc5d31112 0x34622ebcd65144a 0x2d9415d81ed07f6))))) (q (q (q (q (w 0x7242e38d0b1ab2 0xf1a2ebc5d7039e 0x1d5c2d483e31bb6 0x75c130806b041a) (w 0x37c42eb88ab1a2a 0x1c8438b86a113d6 0x193c46085d30b72 0x231c41e828b103e)) (q (w 0x19242d785f5119a 0x2f9c2ba45b98126 0x175c2c98a2b077e 0x56c04845d7918a) (w 0x17441f1825913da 0xe741e683d316ca 0x187c4988b030756 0x163c58c46358afa))) (q (q (w 0xf1c1f18b65073a 0x18d457f871713d6 0x7b40f185930b56 0x175c4558d150882) (w 0x16e4137827d0eae 0x174c44485af0bea 0x207c32788c10c92 0x2334463883d0516)) (q (w 0x25ac42c43c78126 0x984199820d0426 0x177430c84a10c5e 0x1c5c38686a10b5a) (w 0x23242ea8a290e62 0x207c466883d078e 0x24c32488cf0516 0x1b145eb86cc8943)))) (q (q (q (w 0x1c5c2ed85b30892 0x15fc61a45b38e62 0x16ce39885b30bb2 0xb0c4c58dff1a15) (w 0x128413985b30382 0x26a438b8731131a 0x221c2ea870b1452 0x193c46087f51186)) (q (w 0x233441e828b103e 0x233c1e388c90b5a 0x1a3a250c0930c92 0x1cc400d862d17ae) (w 0x84c3868a290d42 0x25aa00dc5ad1bbe 0xdf41bd8db70496 0xae43248b9f06ee))) (q (q (w 0xae438d824b8d22 0x22ac3ab801b10b2 0x1124220844d0c32 0x263454285dd0876) (w 0x230401f88c3110e 0x20f4145881f0c9e 0x23242d688cd118e 0x24c32488cf078e)) (q (w 0x16044b5401b8942 0x377c2cb8859041a 0x1c5c38c8a291392 0x16b432788c1007e) (w 0x7022c0c649119e 0x26a439885b31316 0x16b46ef870b1452 0x10ec12545b384e6))))))) (q (q (q (q (q (q (w 0x23045e785db1156 0x192446785ad0c9e 0x1c6c40f88c90b02 0x28ec316424b8572) (w 0x269c10682c90b2e 0x1fdc1a58de512d6 0x186452281ed03c6 0x216415c871b0496)) (q (w 0x6c13e87570b66 0x16b42508581131a 0x231c46683c71192 0x233c145881f107a) (w 0x24c32786491182 0xfc3fa88c3110e 0xb1c1dc83a88037 0xb2445f89a70a7a))) (q (q (w 0x1804303863109f6 0x83418d82a7114a 0x23144f285a319e6 0xcec32588c11112) (w 0x1914467864d10e2 0xd0a049c01b1196 0x18cc68f85770592 0x24c2d585e90bc6)) (q (w 0x21c419d864b1182 0x232c32288cf0c9a 0x1b6426d40938036 0x3cc20784c10986) (w 0xa940698bc109f6 0xf8c1fb820d117e 0x230c2d585a30b4a 0x1ad44d9864b1182)))) (q (q (q (w 0x21c432288cf176e 0x34e00d88cb0c9a 0x22fc2418a770751 0x181c27d85ff15f6) (w 0x1f32125c62f0c66 0x12340ac88bf01e2 0x2f7a145c0e5134e 0x272412542c78906)) (q (w 0x34c35a86b7127e 0x230444488c5176e 0x1934438833b0c96 0x232c5d68645119e) (w 0x192c4608df90036 0x6c465864d10e2 0x180c6d0828a81a7 0x18c42a186070876))) (q (q (w 0x37e432288cf0676 0x1934438864b1182 0x22fc4a289a68497 0x92c27a84fb0592) (w 0x1914467864b1182 0x7ac527424b81ca 0xa9c125428b8006 0xcec106831f0636)) (q (w 0x1914467864d10e2 0x2daa125c01b1196 0x150c304840f0896 0x1adc4e486310c66) (w 0x25321a1c6bb1352 0x13ec45f83f7058e 0x230444488c509ea 0xb1e32288cf0c96))))) (q (q (q (q (w 0x20f44ad8cc1134d 0xb1c1a1836f05ee 0x347c2c6875704fe 0x9bc46188871192) (w 0x37e432288cf0676 0x1934438864b1182 0x9a213fc01b1196 0x2724049424b8496)) (q (w 0x156435a86b7127e 0x25e419e89a68127 0x21c432288cf1112 0x186c31842c78c9a) (w 0x3214006433d93ae 0x20541068cab134e 0xa9c15783a90636 0x23145c086010906))) (q (q (w 0x231c069883d1112 0xb2427a86b5127e 0x13ec45f853d119a 0x2edc35b89c9067a) (w 0x21c46fc85f510b2 0x233c32588c10c9a 0x6c46585af0c8a 0x12e4107840a8687)) (q (w 0x181c31785ab0aca 0x141c5eb87110686 0x26a440f8b07067a 0x1aec04988ab1392) (w 0x221c5db80d30d6e 0x37e446388cf1186 0x1934438864b1182 0x16bc2fa8859119a)))) (q (q (q (w 0x6c46586451192 0x178c1fb8b1881a7 0x16942d488bf0792 0xbe410684fb17ae) (w 0x26a440f831b0a82 0x1ad435d8093127e 0x186c300836f054e 0x221c303861d0c16)) (q (w 0x233c44487f51186 0x192c4608df9118e 0x2164466864d10e2 0x191446485af0bea) (w 0x83e069801b1196 0x269c15d8c9f12b5 0x1d5c22f8a2b0dea 0x21c413f881f04f2))) (q (q (w 0x2334463883d0c9a 0x23242d785f510b2 0x34c00d88cb0c8a 0x1fdc1578b3884f3) (w 0x230467781d90126 0x20f432688710c96 0x17d442c88cd118e 0x6c46586450b5e)) (q (w 0x1ce43118d448127 0x2daa0ecc6311472 0x27244d4862f160e 0x2c6213fc6b70d76) (w 0x18541e485930bc6 0xdbc17c82f717ae 0x141c281827f01de 0x24c40f827103b2)))))) (q (q (q (q (q (w 0x34c10782791156 0x221c46485af0bea 0x233c44487f51186 0x37e4463883d0c8a) (w 0x1934438864b1182 0x24e00d88cb119a 0x17cc069c3f90869 0x231c145824b134e)) (q (w 0x164400d88cb119a 0x7a4527420f90b2 0x10ba125c83d118e 0x1d5c1f183ab0886) (w 0x17bc14c84f10af2 0x22ac125826b020e 0x231c41e81e9041e 0x233416484f50b22))) (q (q (w 0x142c3d484fb117e 0x1914467864b1182 0x8fa107c01b1196 0x16c4152831b05fe) (w 0x340c6f58213037a 0x221c42c820f103e 0x24c01f87f51186 0x1ad451489eb127e)) (q (w 0x272419e86bb1352 0x21c46fc83710d6e 0x230432288cf0c9a 0x83e00d88cb0c96) (w 0x424198868909e1 0x22fc3d4820f0572 0xcf427a84fb0a16 0x1ad435b8a291392)))) (q (q (q (w 0x1914467803f06e2 0x192c4608df9107a 0x232c466864d10e2 0x2812107c0930036) (w 0x7660ec861d0c36 0x83c137840d118d 0xc7c5ba859a847f 0x22aa125c93f1452)) (q (w 0x2c1c4d3843b01a6 0x188c5eb86150a8a 0x3bc1b781c105ee 0x84c12586b50dda) (w 0x8fc40f827504e2 0x1fd4461888710b2 0x24c463883d007e 0x233416484f5041e))) (q (q (w 0x37e40ec84fb117e 0x192c460864d10e2 0x6c4658645119e 0x8c410e826a807f) (w 0x13c4124834f0096 0xae4084832d0662 0xb2445f87a9007e 0x76427a84fb0a16)) (q (w 0x24c2c8820f04de 0x19144678889118a 0x23046fc88c7107a 0x233432688710c96) (w 0x291201fc01b1196 0x2754163809383da 0xccc19d88590572 0x20f446388cd007e))))) (q (q (q (q (w 0x191432688cf10e2 0x292200dc01b1196 0x16fc6ec403f81fa 0x3be0118c3081a7) (w 0x83e30288a5091d 0x8764e486e31129 0x1b0211fc1df04d5 0x126c04a80190796)) (q (w 0x150c31884110076 0x4a4093814d0a82 0x19dc33289a90e62 0x142c18e86af127e) (w 0x26ba01dc34101ce 0x20b2093c0f109f6 0x1d4455412989fa 0x9e603387568497))) (q (q (w 0xe0213fc0ad057d 0x11c5e5428b8342 0xf9c58e42a58b52 0xb2610f85a6858f) (w 0xc6a17cc46508d5 0x2745f8433d8426 0x55a04ec31f0636 0x18842ee43438306)) (q (w 0xb5416d82ec8773 0xf2e15d8bc6878f 0xbca205c3e714e5 0x1a4437440d83b6) (w 0xd3c1a98374881f 0x2d7a217c1df0823 0xa34520444b844e 0xcc4124836488cb)))) (q (q (q (w 0x1d43d3446b865a 0x128603488ae8937 0x24322b2c26b0479 0x10c0a24581889a) (w 0x164e27d86308b1b 0x1e522d7c5c70b4d 0x88c2d745b180ea 0x128625087d08b73)) (q (w 0x32f43aa84410ec9 0x175603488ba8b8f 0x22b22ebc0751175 0x15042a284fb0886) (w 0x17a60ff826a8bb3 0x1dd22fac1870f81 0x2a943a7460b8602 0x22f403a87de8c6b))) (q (q (w 0x19de1498d9a8ccb 0x36d2344cb2d04d5 0x46a347c1d5001a 0x1e62348c011001a) (w 0x23e2360c29d0542 0x23e464646cd941e 0x1c4e03a8db88e23 0xbb238cc0750fb5)) (q (w 0x13ec3ac47218366 0x34143ef47278ed2 0x1ed407488da8f03 0x20564d5896c8feb) (w 0x1414364481f88ea 0x19c39345058a12 0x215c03a87c28a13 0x22b407587a6912b)))))))) (q (q (q (q (q (q (q (w 0xdc412f831e9187 0x2e7a12fc6bb0d5e 0x28742ee48c583c6 0xa7614e8d5c928b) (w 0x50a4d3c05b0111 0x1408d4a0580b2 0x142c3db4a198006 0xb6616c87989473)) (q (w 0x28ee00180050245 0x222520c0f11065 0x16c09f4a498062 0x28161af8a0494a3) (w 0x29762158c1b0e59 0x145e28b80bb027d 0x1fca533c0b901b1 0x1c82536c1070206))) (q (q (w 0x7ec1794721836e 0x29de028808694e7 0x2f12552c0030789 0xc2c5de4ab586aa) (w 0x19be33780c495a3 0xc14576c2af05dd 0x41408087fc95f7 0x297652e814295ff)) (q (w 0x27c32c867301ed 0x1bfc0f681b8813f 0x196627d890281ef 0x3262339c2b30659) (w 0x22e258cc353069e 0x1da2593c8b70b5a 0x2ec0714b2b80d6 0x2d7e03587409673)))) (q (q (q (w 0x3400380110ded 0x2dae0bc87a696cf 0x23625bac4f70d91 0x4fa5dec90909f6) (w 0x2f7212ac36104aa 0x2f061c9800f071e 0x3825e3c0f50cb9 0x2f5e1858a7394e6)) (q (w 0x1e825e3c0f3178d 0x84c3994bdf82c6 0x84c3848b1c8e67 0x2f9e08287ea8e13) (w 0x31e25f8c2470d1d 0x1d43ec4c35853e 0x317603a87ce988f 0x1d82250c4a10eb5))) (q (q (w 0x311c45b475b80d6 0x317662e88ac991b 0x32ae10181f70aed 0x32f60b1816d0e81) (w 0x356238cc7191171 0x1f421541ef83de 0x35043ef4ccd8106 0x2194109890499df)) (q (w 0xe5e1cb82ee99f3 0x309e65e8c270e85 0x32f66b2856d0d1d 0x2c72682c56d1abd) (w 0x21f2284c6e70a12 0x1de269bc78f02fe 0x1db26a0c16f02d2 0x1cfa6a2c16f02fe))))) (q (q (q (q (w 0x1c3fd4d5d80ce 0x1daa3fdc011001a 0x1e526cfc16902c6 0x5ce6cf876d02e6) (w 0x1dfa5b3c8f516cd 0x23543fd4da3898a 0x110c262873e8ff7 0x36d62a085431b46)) (q (w 0x1d026dcc19d18f1 0x5de0bb876b02fa 0x3766065824d0971 0x1dda6f7c4c50f25) (w 0x142c45e4df1898a 0x13ec6a34df58f4e 0x37ba6a3c5450a82 0x351e6a38db509f6))) (q (q (w 0x24a23afc0670ebd 0x15042a18da30882 0x5f43b649298a72 0xba46ac4df782da) (w 0x22f459386329bf3 0x50c25680bc9bfb 0xa6c1c04dff827a 0x9f466d4e01833a)) (q (w 0x1c9c5de88db19b7 0x22d25dec62b09f6 0x15647074e0380ea 0x381e1a58bc49c0b) (w 0x283c2ac89851649 0x8c61b4e0b890e 0x382c706c2f3097a 0x2c8a708c01b090e)))) (q (q (q (w 0x2b0c25e85730cf2 0x2c8a709c48705e6 0x384c37f8d87163e 0x3846708801b090e) (w 0x2622709c67909ad 0x16463c4b1f963e 0x135c5d084a9028e 0x12f461b8d43076e)) (q (w 0x17fc6be8ac31b96 0x283c1cd8539163e 0x12ac69d4b1f890e 0x363a6a1c9890746) (w 0x104275825b084a 0x6dc6e58dad0092 0x17fc3018d7d0576 0x2c7c4c08e0b1a86))) (q (q (w 0xdec1bb8487141e 0xc0c1cd801b06fa 0x179a58fc0c71c22 0xc1c7068d43860e) (w 0x2c7e58f824b090e 0x2622708c1f105e5 0x16dc5584e1597c2 0x385430182bb038a)) (q (w 0xe6c70883031afa 0x254c5418e0b16c6 0x283c32683f7129a 0x26145914e11890e) (w 0x38445728e178dfe 0x2f8430b4e11890e 0x2ac451285a697c3 0x2d8c4ad81b91b5a)))))) (q (q (q (q (q (w 0xfdc4a68a8312a6 0xc1c5728e17090e 0x6c2438e110392 0x254e12e8b1f0c9a) (w 0x1a0444a892b18b9 0x14e451089290df2 0x26cc5e98c5c963f 0x288458f89290dda)) (q (w 0x36e40a34b1f8a72 0x237c66385d897a7 0x17666da8d470e4e 0x13ec07884c515e1) (w 0x5a43fd88111922 0x351e20c804c98bb 0x31e414d819d0119 0x36d65e9852d083e))) (q (q (w 0x36e618187991b6d 0x7b40d980551b69 0x317405e8d5906b6 0x14e417782af0bfa) (w 0x92c23f848b0736 0x254c3268479163e 0x14b26dac0c702d2 0x15426b8bd3073a)) (q (w 0x7b42b981b30976 0xe6c29c8c9f05ea 0x122c23f8303017a 0x2f4c2fe8df897a7) (w 0x36d4181837718ba 0x92c0638479163e 0x2f4e326816912a6 0x12f26dac35b1c01)))) (q (q (q (w 0x38461798e018ae6 0x384a70bcdb518f1 0x12f425b8e11076a 0x23c63c4e138a72) (w 0x386626b83a308de 0x12f425b83b515b6 0x2f4c709837d06f6 0x193412580c70a72)) (q (w 0x2c7c70b8c5c97a7 0x384e3268169018e 0xabc70984791c19 0x2f4c4a9824b05de) (w 0x107c6f6825a9c27 0x51c09180470a5a 0x2f463c80591bba 0x122c23f8b1f18ba))) (q (q (w 0x92c063853908f2 0xc0c326816912a6 0x384c1bb837b06fa 0x2b6c1db8e1886ef) (w 0xddc61b84bd096e 0x2f4c709837d06f6 0x92c06385390c9a 0x26443958d4e86ef)) (q (w 0x31e40ce80510122 0x11fc505864d163e 0x7ec0f081f708f2 0xbbc1798e0d0576) (w 0xddc6a183070a72 0x254c0b480c70496 0x1c9c5de85808497 0x1d8a1bbc5450a82))))) (q (q (q (q (w 0x19c3ac874d0e66 0x13141bb86f90cce 0x2ec421b437782d2 0x2b6e4a185448b03) (w 0x12ea23bc4770de9 0x316c2fe8b1f97fa 0x10da5e9cae50776 0x314425d8d438e56)) (q (w 0x19345e981f1077a 0x97400d82ef05e6 0x353e12580c70a72 0x254c30982a706ed) (w 0x11e450743778dfe 0x12ea62ec79918ba 0x2b7601b8add07ba 0x15a42ac8c331579))) (q (q (w 0xebc23b4ddd8c26 0xfec1128a550b5e 0x377415d85391416 0x377462e81d11866) (w 0x11fc26b84ba88ef 0x27cc1bb8ae50776 0xc0c063853908ee 0x92c6a7801b0c9a)) (q (w 0x21a23bc25d12a6 0x30cc5058add00a6 0x31c15d8c5d03a2 0x15a45d586fe8b5f) (w 0x11dc2d786131bba 0xc0c00d837d06f6 0x92c4a9825d1a9e 0x288450b89ae88ef)))) (q (q (q (w 0x17f425b45af8a72 0x289426b8d5f142f 0xe8c26b4add944e 0xebc56e86f498bb) (w 0xc8c4304a5594aa 0x151437c86670296 0x12dc0ce84bf0b5e 0x169c23f820d1462)) (q (w 0x246c21d8a250752 0xfec52a86f5125a 0x7ec0f081f70366 0xbcc5e982a70576) (w 0x31c29c825d05de 0x724125895302d2 0x193423b8307039a 0x2cba0a5c39b0036))) (q (q (w 0x1ef20fdc1cb1aee 0xddc4c283a908a6 0x27cc0f081b30dfe 0x7ec15d82f317a6) (w 0x193400d839b0296 0x92c23b81cd060e 0x92e1818db68297 0xdde15c8e0705de)) (q (w 0x7b425e848b1a31 0x35f46f28a450ae6 0x1c6c00d8d0b0dfe 0x35e223bc2b906ee) (w 0xddc38d8477060e 0x9740a583778572 0x142c07386b08297 0x1bdc37e86fb0b5f))))))) (q (q (q (q (q (q (w 0x243a37ec7e91376 0x1bb456d47bd9472 0x19c3b349538cf6 0x15142208df493e7) (w 0x316c58f4a258a82 0x84c4844a398776 0x7b468c4a5590d2 0x52c2eb4adb974e)) (q (w 0x12ec24e8d4295bb 0x14e456e8ae50776 0x240256ec01b018e 0x2fa20a5cadd0296) (w 0x35f46334add8756 0x2fe47084b1f972e 0x45c02485a9141a 0x6cc155822d163e))) (q (q (w 0xadc17981ed13c2 0x15ac2ba4a0d85de 0x142c6a88540963f 0x2e5e11685a8965f) (w 0x340ea80071b01 0x12f41e784d697d3 0xe3c4ac4bf9896e 0x350e1dd8a8712b3)) (q (w 0x2f520a5c6490295 0x262c4c6855704e6 0x1f642d68ddf150a 0x28a450e89c91a46) (w 0x151437686f30dde 0x1eec32687db0882 0x1f2c3e187df0fa6 0x2bb464c42738296)))) (q (q (q (w 0x2f3c30c862e97ab 0x1ab449f8a1d0e62 0xe041538333067a 0x16b45ea829f03f6) (w 0x1f6c3ef81e50fb2 0x1f0c3eb8db50c9a 0x37e464f4bd58296 0x2a144c685b29a9f)) (q (w 0x154c6818a290e2e 0x16b45ea83071a9e 0x1eec3e381e50fb2 0x1f6c3eb84410fa6) (w 0x52c3ef87c30c9a 0x5cc6fb87430fba 0x1f2c063827302b6 0x1552139c4c50296))) (q (q (w 0x263453f862d067e 0x28a450e89c91bbe 0x150437686f30dde 0x2f4c1774bd58b5a) (w 0x182430c82429aa3 0x18b44c584490b66 0x1cc429f898d14fe 0x1c2c51489a90e2e)) (q (w 0x28e2121c5ad1a06 0x2c5c3c082430aa6 0x1f4c3dd87c70f9a 0x7943ec87db0fbe) (w 0x9cc32684c50fba 0x52c3eb814b0f86 0x259c3ee42438c92 0x18260a5824304e7))))) (q (q (q (q (w 0x11043c08b170f95 0x26a42a285410f9a 0x8342d685970e16 0x38144b585530fb2) (w 0x19343ed87dd1aea 0xc1c1818c990696 0x1f7c30484c50486 0x24c3634b178296)) (q (w 0xae46f2832d0202 0x31c58b81730fba 0xc1c1818c990696 0x2c5e0a586090486) (w 0x35de5e286ff1ae9 0x32641a58b170fba 0x52c3048303060e 0x36ba0a5c6490486))) (q (q (w 0xa9c01d424395da 0x36d4685876b0c13 0x19c39f8243039e 0x1dec3b787870ab2) (w 0x90a576c7930eee 0x16bc39f876b1b6a 0x1ddc576878d00ce 0x52c326878f0f26)) (q (w 0x52c1214aed8bce 0x1cfc2f381731b6a 0x2bb60a58aed02da 0x2c5e2b68afb0019) (w 0xfec63c829b0515 0x33cc58b82571bb2 0x19342ac8d590366 0xa2e30a895b0736)))) (q (q (q (w 0x35f4685875f0f31 0x2ef408381428ebf 0x1d143b28bd509ea 0x1d8c3b4874d0eba) (w 0x6641ad805500ce 0xec3da40558c9a 0x1d1644f880911e6 0x1da43a685af0ec9)) (q (w 0x15403387630e82 0xe6c57d875f038a 0xa2c326861512b6 0xfe41e1405595da) (w 0x23540838d8709e2 0x15d45ea84f509f6 0x15bc2b0856b0ffe 0x342c0d987990742))) (q (q (w 0x32444088db11ab2 0xe6c57d8d7d16ce 0x16bc3d745618c9a 0x32444088db1001a) (w 0x158437e8afb16ce 0xa2c30a895b0c9a 0xcf4646456195da 0x1d1451286f90cce)) (q (w 0x6c1778d51054e 0xccc6da828b0c9a 0x6842b0829b0702 0x1e7a37ecaed00aa) (w 0x1bf44328863165e 0xccc6da828b0c9a 0x6842b0829b0702 0x289237ecaed00aa)))))) (q (q (q (q (q (w 0x6c3578d511352 0x1ee410980e7063e 0x1bf44348909121a 0x36d414d83810666) (w 0xa2c02a81a10ac2 0xe0202acaed0c9a 0x33cc58b825704a6 0x19342ac8d590366)) (q (w 0x158630a895b0736 0x6c1778bd318f1 0x354438946fd8c9a 0x1934389c01b15f6) (w 0x354424d47459b6a 0x58c37e87450036 0x156576864d00aa 0x1521b1c3630701))) (q (q (w 0x256421c40558bce 0x219c30487b68937 0xbbc451880d11ee 0x2d8c2488e108c13) (w 0x1f41fa813d028e 0x37406c86eb126a 0x23e438882d7055a 0x36d446689e105de)) (q (w 0x19342f3838113e6 0x357a248c1990c2a 0xd641ad8d7d197a 0x1e4412e85e70922) (w 0x12460a580550c9a 0x1eda304c609121d 0x124402a860902c6 0x1bf651c85d68923)))) (q (q (q (w 0x1934248855f119a 0xf8c284405580aa 0x382c38f8dd90f06 0x9f42f385df0486) (w 0x1e3c3bb873f089a 0x1dc467985ab0c9a 0x33b45a8814b1056 0x156402a84bf0a72)) (q (w 0x36d42f382428923 0x52c3c8814b0922 0x1dac5b4803a8487 0x1ddc3c982431b3e) (w 0x52c3c3876f0ef6 0x90e2f385608077 0x3746f480b90581 0x90c248c8cd05de))) (q (q (w 0xa2a121c4bf0332 0x37a145c03b0bce 0xed4160803505ae 0x1822160c4bb1bd2) (w 0x15401d8243184e 0x128c4c742d78516 0x142617784b701ba 0xa2c16b81a1119a)) (q (w 0x15425f803b0486 0x66401a83968077 0x11fc0f18d31076a 0x2d4425b82f30976) (w 0x90e25f8d5d04f2 0x29d2145cdb50e25 0x1c84028828b005e 0x6844ad86150736))))) (q (q (q (q (w 0x233c2d788588517 0x142446488cb0f52 0x2bb40d0828b05af 0x15425f814b0486) (w 0xb02121c03b0c9a 0x357413c82ef16a2 0x124213cc5e7097e 0x68416b81a1097e)) (q (w 0xec12182790f22 0x52c02a84bf0c9a 0xbcc1de81f08077 0x17f44638e0d097a) (w 0x90e01d891e80ab 0x1e2a13cc3f717b9 0x1e62145c03b0296 0xbbc1578d7d1a0a))) (q (q (w 0xa7c53b87208583 0x256c1608b0b005e 0xe6c12e8db50342 0x95c02a85a485af) (w 0xb0414d83810492 0xec12181a105de 0xd8a02ac28b04ba 0x1540e581c9053e)) (q (w 0x90c14581a105ae 0x1e6202ac03b1202 0x90e17782af11de 0xbc14f8a770385) (w 0x256c1cd82431616 0xec0cc891f1b6a 0x16bc3d842438516 0x23fc430890311fa)))) (q (q (q (w 0x15401d82430c9a 0x90e2d6890680ab 0xee02a803b1201 0x1f5463c8bab0f99) (w 0xbcc0f1879880ab 0x1546da82ef15f6 0xec0a5876d0faa 0x199c5b4833c80ab)) (q (w 0x19343ed8a7f0e76 0x1543ca850b0682 0x1f0c3ef81e50fb2 0xec3ee40558076) (w 0xee01d87d700aa 0x26344c585b30b69 0x28a435087170e62 0x84c2d68ddf0e1a))) (q (q (w 0x353c2a985590f1a 0x8dc3bd876f0f0e 0x1e4c18383031b5e 0xc24326878f0eee) (w 0xc243c5814b0076 0xc243c8814b0076 0xee324814b0076 0x156480830912cd)) (q (w 0x9743c888c508ed 0x52c3c5814b0076 0xec12e847683cb 0x52c3c881e5060e) (w 0x342c6f28d7c83cb 0xe6c0fd871b0366 0x7ee15c8e05173e 0x8de0f182030aed))))))))) (q (q (q (q (q (q (q (q (w 0x78c506855f0df9 0x7ec32688cd05e6 0x9741848a1b0c2a 0xe020fdc1e50076) (w 0x792145c34d0332 0x19240fd803b00aa 0x1db4184827280ab 0xee02a803b0296)) (q (w 0x339a02ac0030241 0x2a14632414b8b5a 0x1ed20f2c2131046 0x236a0fdc741089a) (w 0x16b44d1427394fe 0x250c47e88ff0f62 0x218c66d88648583 0x33b446782c10e9a))) (q (q (w 0x792160c1770a72 0x1d043d987b504fa 0xd0419e88fc83cb 0x1bcc3338a1d03ca) (w 0xb5e4a185450df2 0x218c432827d0295 0x1d4a0a5c7770e9a 0xc0e6638129136e)) (q (w 0x18ca0f2c1fb03c9 0x27240f283410486 0x1be437986ef143a 0x52c48587bd0a82) (w 0xea0fdc90f02ee 0x1246ec404f809e 0x33cc2b681590f32 0xabc0f681e30e42)))) (q (q (q (w 0x15644ad82ef05e6 0x1c82121c39b0076 0x2fe45548a270dea 0x296413043639c1a) (w 0x1d621cbc27d104a 0xe5c3a68741105a 0x1be437686a11366 0x121c2fe8a210a82)) (q (w 0xbcc0eb836308f2 0x14e446388ff05de 0x13c0bb839b12b6 0xc0a23bc64d0486) (w 0xbbc5618479054e 0x33146f88ced06c6 0x90c23b84bf1bde 0xe6c4ad864d0a72))) (q (q (w 0x23c46e54243809e 0xc7419e88d901ca 0x52c0f283410ea6 0x79633382ef054e) (w 0x1da452a8a611219 0x1bcc3508a1d03ca 0x75c2e385450df2 0x6c17782f317a6)) (q (w 0x1934121804f02ee 0x17644a0875283cb 0x2b0c1538bd3198e 0x33146f88ced05de) (w 0x14e40f284bf1bde 0x79602781770c9a 0x331c3a989b71059 0x28840a582d7198a))))) (q (q (q (q (w 0xa9c23c84871206 0x1bfc4c282ef1646 0x5dc12181e50582 0x52e3268539009e) (w 0x20942d5871502b1 0x2b6a0f2c39704fa 0xe5c0f28e11015a 0x1be40eb86a10ece)) (q (w 0x1ef42a082ef05e6 0x193401d890b119a 0x33cc2e38bae83cb 0x37a42b983bb1416) (w 0x33b417782f30976 0x12fc6f78cc51be2 0x2ea4326853903ca 0x5de02781770296))) (q (q (w 0x28e46d1806b0ecd 0x5dc2af81fb19da 0x52c3268539009e 0x37b2027c14b1202) (w 0x52e2e785cd0842 0x13e0278dfb0075 0x5de0708a730069 0x13e01d818d009d)) (q (w 0x372a0f2c5591a9d 0x7ee2438111141e 0x13a121c12102b1 0x55c01d404f86fa) (w 0xf6401b404f809e 0x34fa13ec087011a 0x96421442c18832 0xb5e12e891284b3)))) (q (q (q (w 0x270a181c34f1b31 0x3c6b54363851a 0xf664778c8e872f 0x2d020c2c185158d) (w 0x6c42aa44298556 0x6ee0dd8dea88ef 0x17fa248c1cb1af1 0x4c1cb45558ab2)) (q (w 0x11de2b38476872f 0x2c4a2b0c33b14f9 0xae44ce45af82f2 0x16ce027803b119a) (w 0x5640898cd31a51 0xdf417982ef056e 0x55c2d9804f0076 0x7b4693437d8076))) (q (q (w 0xd2c6f28d77065a 0xae452282ef0496 0xee01d804f06fa 0x1d5a027c24d0d1d) (w 0x8c2125c8ab00d6 0x192401d424d848e 0x16ce59d8c3686fb 0x23020cec19d14c5)) (q (w 0x33ea2dac64f06fa 0x181427784eb0576 0x176607587b88b9b 0x179e1be864f11d1) (w 0x18263d880eb11ad 0x356230ac1db13b9 0x76c13246a183d2 0x2a3455384b684cb)))))) (q (q (q (q (q (w 0x2eac63146fd890e 0x6460ca819111c2 0x13d451083e312a9 0x39c2d686b114d6) (w 0x21743e888e50682 0x65647588e70f5a 0x1422389cb310751 0x22745914715899a)) (q (w 0x173624385cd0e37 0x33f238fc2a70e65 0x13f423a8745936a 0x270c6e4475781d6) (w 0x371c6dd87ce8ebb 0x1dbe0758cfc8ebf 0x238a2f3c5e70479 0xddc2f3477b86fa))) (q (q (w 0x1dec11e43778c92 0x28e46e8477b8c9e 0x19343c3c1950ab2 0x1dec0c887d10c92) (w 0xdf432785b50bce 0x1f440ce8377047a 0x8f41be85b50322 0x1f420c8c77b0c9e)) (q (w 0x179c0c881570f0e 0x19242da864d0ef6 0xddc11e837d0c9e 0x1e646da8c62833b) (w 0xbbc0f18bd3055e 0x674470823d05e6 0x16d4326877b0bce 0x67611e837d0c9e)))) (q (q (q (w 0xf043c3cd010af1 0x16413e8b5103da 0x36e40f2819514c6 0x6741bd8309060e) (w 0x1dec0c881570fa2 0xdf42da88e10bce 0x19343248377047a 0x86c34741918c9e)) (q (w 0xbbc15783d8832b 0x1d720cec1911202 0x6dc157826b03b6 0x24041cd8cc10576) (w 0xbbc0c8819d0c92 0x6746228190833b 0x327c68f86fe833b 0x79668c826b05d2))) (q (q (w 0x79213ec1b51ac9 0x6741bd81910c92 0x129c5fc41e59202 0x122c41582bb0c06) (w 0x231c48081e505d3 0x33040ce83090c9e 0x27a40ce837b0322 0x6460ce837b0322)) (q (w 0x6766a08d450f89 0x796428817f0eed 0x1bfc183c4291a15 0x2912184c2b91602) (w 0x7c21bbc2b91576 0x38545f082f10396 0xdee15b8abc83e3 0xe6c0dc8d750e41))))) (q (q (q (q (w 0xbd40568ba686fb 0x10a62208cce87b3 0x16d629c81910ca1 0x2e7a2f3cab71891) (w 0x45c34881db196a 0x25ac198835106aa 0x2f9a390c2b9044e 0x1f140b187a10202)) (q (w 0x64443c475d994a 0x1ef61bb89008ef7 0x20261d789a10751 0xcbc19682b70369) (w 0x1a6634c8370901b 0xc04495892112d9 0x21843eb878b11ae 0x209635e896c9047))) (q (q (w 0x150432f844916e9 0x228e26280c10a8a 0x1aec4d48939088e 0x235c18080c312da) (w 0x23b4492878b0fae 0x14e44118801112e 0x2812411c039047a 0x2246f18031171a)) (q (w 0x10ec4a1819700a2 0x2092462c8ef001e 0x151422b86f90c42 0x1ec4462845784f6) (w 0x209611e827b059a 0x280c12fc6e704bd 0x218429d88c509ba 0x1784331896c918b)))) (q (q (q (w 0x232613d861f0c46 0x6c25b8479118a 0x235c0788825097e 0x21e441188610fae) (w 0x1ef40ac823d0322 0x280c4eb48258b6a 0x380a462c4f50a3a 0x9ec46284f107f2)) (q (w 0x22d422088c891e7 0x12dc25d847d1012 0x1f5c47984bf0036 0x564412887911de) (w 0x1ef411e85b50322 0x5543eb4809801e 0x56c43c882582de 0x2dfa404c1911012))) (q (q (w 0x231c48082e90576 0x12fc41548f38a72 0x1ec416688c71202 0x218413d88d711e6) (w 0x13bc246890091e7 0x6a47bc27b118a 0x23cc47b84bf13b2 0x20243de85b50dba)) (q (w 0x42404c23d0ef6 0x2e34502814106ba 0x23ce05a802f0062 0x1dec404815b1049) (w 0x202625b801a8ef7 0x2f7c3e24825897e 0xea41298ccc91ef 0x2340448de3171a))))))) (q (q (q (q (q (q (w 0x22d40cb8433075e 0x12c421d84411286 0x208c463890108ae 0x235c16687b101f6) (w 0x104024800f04f6 0x1dec43c886111de 0x1ef42da823d0322 0x231c24389008867)) (q (w 0x9ec21988c509d6 0x1ef43bd88790092 0x10ce2da823d0322 0x361c1918bbf11ad) (w 0x315c10982a70bf6 0x1bd437f88fd157a 0x14ec25b88b508f2 0x232400d843b0882))) (q (q (w 0x8f44308433097e 0x1ef43bd887901ca 0x2af2219c00b0322 0x1dec36e84b18152) (w 0x43450544338866 0x56c0ab87d68ef7 0x64443c843302de 0xae4480443391fe)) (q (w 0x272a411c2270662 0x31c5fc48c58cd6 0x19c423d80c50926 0x26c32f80010dbe) (w 0x11e4340892b0032 0x14e42a08af10df2 0xb3c5f7449381e2 0x19ec22486b50d92)))) (q (q (q (w 0x18a236fc14d127a 0x1ca42bf82cf0c1a 0x1bc439189cb0d7a 0x30c45186530df2) (w 0x3c418086df0182 0xb3e017800c8187 0x1440cb8a050112 0x53449e89530876)) (q (w 0x37240cb8a04829b 0xbcc22c81db0ec2 0x2bec1b982f70c42 0xb3c04344599202) (w 0x1d840288197140a 0xb3e477826f0512 0x110422488c500ed 0x1aec4d485450a66))) (q (q (w 0x97400c82cf08b2 0x2bec47688970072 0x1e2c57d814d1202 0x13f427b87b10186) (w 0x3c424984f509f2 0x231c01c862b11ae 0x23b444b88011202 0x23bc6e540c391de)) (q (w 0x1dc335865a829b 0xa1414083350032 0xdbc49584750512 0x1af434086ed06e6) (w 0x3c426e86e91366 0x1ec41678b7880ef 0x1dc27a853b09fa 0x249457d882508f2))))) (q (q (q (q (w 0x235c061861f0c46 0x1f5c40088ed029a 0x21e4463890110c2 0xe412e85390322) (w 0x10cc2da81591046 0x110455888b48187 0x3104605414d8876 0x1be437986bd143a)) (q (w 0x31045bc42858a8a 0x534142861f0c46 0x11c219819110f2 0x34405740c38186) (w 0x122c415895b05d2 0x14e446389010576 0x1bfa0a6c0c30dba 0x24043028ae90b22))) (q (q (w 0x2a405588c7186e 0x53406185b50dba 0x5e40b787948187 0x5bc3e5414d91ee) (w 0x1474277428590de 0x21e40b787d6859f 0x10ce1ab880c85d3 0x36222ccbbb05d1)) (q (w 0x30a299c0dd148e 0x1b1a29dc19108b2 0x1d74080857f82de 0x15fc3f545b5829a) (w 0x14ee29d88fe8aff 0x76c16e80d10629 0x256c41582f5015e 0x333a306c2bb0916)))) (q (q (q (w 0x191448746218e8e 0x196e147800c8c53 0x14ec48086450611 0x1b7e1bd8a0a8cd7) (w 0x8a437f8645060d 0x231a183c2b90662 0x14ec48083070dbe 0xcec0ec43078cd6)) (q (w 0x14ea378c4fb0cd7 0x1bc448187238c8a 0x1ca60c8886110f2 0x17ac2d34307860e) (w 0x8ac1fd8d1f086a 0x1d1e14a8d9a8bd7 0x1d761158ddb1a3d 0x71c0db8a5b1a15))) (q (q (w 0x282a411c1b9036a 0xa54132460d8c1a 0xc1e18388d684cb 0xdf2406cc051019) (w 0x121c46343098612 0x228e183890109de 0xcb424686411bcd 0x240a462c2b90612)) (q (w 0x218447bc8790cd6 0x228c27a88c5120f 0x191418389010322 0x4443bd43078a76) (w 0x2b8c3228d0a8ef7 0x2ac2478a0b008e 0xae45678af7114a 0x1bfc48083070a76)))))) (q (q (q (q (q (w 0x228c39488d69147 0x241c32c88d68e53 0x2a405586048cb3 0x41c32285cc9147) (w 0x30ec3bd8acf036e 0x14ec46389e1090e 0x240437f87291146 0x32c44b345cd860e)) (q (w 0x4144ea8a2306ca 0x19141be8049008e 0x23161bd87298572 0x11c2d385bd0cb1) (w 0x23144f088230092 0xc1c48085cd118e 0xc1c25881910a76 0x1240238c008963))) (q (q (w 0x76c4ca8d7c918b 0xbbc17a860305be 0x208c05480ab1146 0x12c4322839b118a) (w 0x24042e6853b060e 0x14dc25284b68963 0x16fc463848709d6 0x11c08385a70b7a)) (q (w 0x1ca45e088230092 0x14ec18385390322 0x14de25889010b9a 0x7c42decc37118d) (w 0x2a405586030c8a 0x1734183853b0a6e 0x16f20f8c4b11202 0x2ac30182ef1c2a)))) (q (q (q (w 0x23141cd88230152 0x173425881f10c8a 0x7c629d83071202 0xc1e3ec8cfd0f95) (w 0x12c60a681050b69 0x14b229bc1790df5 0x64422c45b5913a 0x5bc43b41f183e2)) (q (w 0x2b2418e45bd8faa 0x173635d86af06de 0x1f7a19ec2a70679 0xae44b947298c8e) (w 0x9b40ff8194920f 0x4440ac419584d6 0x247e11383309227 0x113c08f847f143d))) (q (q (w 0xaec2458604889f 0x4c2408a1e9243 0xfcc2754481923a 0x250625180da9273) (w 0x10c61c6838f0861 0x250e1c8838d0969 0x5624a9c1050099 0x2ac0ac49598ef6)) (q (w 0x263658f8bfc9317 0x263e259855f12a1 0x18ba49cc9391a75 0x350a4cec20d1b22) (w 0x172c5b149a1898e 0x3224d1c89d1646 0x1ac442d40c9888a 0x120c69d46b191b2))))) (q (q (q (q (w 0x71413e44838746 0x6cc0e18d5884fb 0x9f60dc827c8387 0x29fa4dbc25100c1) (w 0x250c62a49d7868e 0x275c43449119222 0x27663cf886310ca 0x2776085810f0ded)) (q (w 0x10e24f9c3470ed5 0x22841d44a0d880a 0x198c1b64a1b91ea 0xe440098c2e8cc7) (w 0xb7405f4a1f8726 0x8f205fc0db01c2 0x188467e4a2393fa 0x17662ec88de8c43))) (q (q (w 0x1a12139c27311b1 0x8e42b386db03ea 0x125c23d8bb70506 0x352211cc36f0c62) (w 0x21bc440847b8b5a 0x21f43d0887310f6 0x1e5423d87da892f 0x11ee3e787cb0fb2)) (q (w 0x159e0b581610e81 0x1582342c0f109b9 0x21bc3bf82890602 0x158659388b90eaa) (w 0x1d943a7833b14fd 0x26cc39880690ec6 0x1b6e25b84790d0a 0x1f143b6833b0489)))) (q (q (q (w 0xa144574a258fa2 0x23940b7887a850b 0x291e0b78872944f 0x6ba310c0f10c41) (w 0x7d414082c50132 0x2edc1b7892b063a 0x1cec35e86810cce 0x21bc078833b1bfa)) (q (w 0x1f2c45888b9115a 0x2c744468a7e83eb 0x23946de87d10676 0xb1643a88e711a2) (w 0x1f3a52cc6e70b99 0x289c3ec4a47948e 0x298e44a823c94c3 0x26cc3988a7f1095))) (q (q (w 0xf9c6e384de94e7 0x1de40ae87c494eb 0x59c3b5415d8f42 0x3ac1a084de94ef) (w 0x31344394a7d87ce 0x21cc19d8272951b 0x1ce65c487389577 0x2b2646d8abb0882)) (q (w 0x7d645e828503e9 0xf9c58e86f10f89 0x2bb62a086ed1366 0xcec18f809b0471) (w 0x21ec078892b0d0a 0x272457687d9100a 0x1af434086671366 0x150437c86ed0dde)))))))) (q (q (q (q (q (q (w 0x110439c8a7e8473 0x1a0619d816f0fb6 0x110458e89b50a7d 0xf9c340887d0f8a) (w 0x14e4564823914c2 0x236c16387da8473 0xf9c18c8cfc8d03 0x1d3218cca291366)) (q (w 0x59c43646ef95e6 0x109444e85348e73 0x29f24dacb430ab2 0x84c53a4ac98426) (w 0x353253ac33b188e 0x1a43a74aed8ad2 0x2c5e4e0821c9627 0x2c7e1ce839f0a59))) (q (q (w 0x55c597c12b02b1 0x2cee32585311663 0x1de45058183158d 0x2f8c32c84c516a2) (w 0xc5c41a84b708f2 0x2eec43983e710ea 0x2d060ec88ae958f 0x8f45b4c29913d1)) (q (w 0x3c412f868496eb 0x2dfe52388d084bf 0x2d0c2ac84250b69 0x27064e086028b6b) (w 0x1ad435b893f162d 0x2e2637887d0962f 0x210452cca5919f9 0x7645d7c0f111ca)))) (q (q (q (w 0x2e2619d8b891682 0x14b420f829d1931 0x2bec25b8ad1093e 0x56c2988a250f82) (w 0xa7627a8b8912ea 0x21041098b7511c5 0x3c40b783e709be 0x25d4142829d144e)) (q (w 0xa7627a833b1712 0x1a403a8b750e9d 0x21bc3e2883510f2 0x2074342429d853a) (w 0xcec3eb881d81e2 0x10642d3820d10f2 0x11e424f852d084a 0x13d414e85b5096e))) (q (q (w 0x19aa14ec64b1676 0xa744688873148e 0xa7659d864b09ea 0xa7238dc5530e35) (w 0x27a432c429d8c9a 0x1d411e8299109e 0x5bc0348769062e 0x23ac45e87df1102)) (q (w 0x193414e8b3b0c96 0x21bc19d8dfc853b 0x63c0c98560944b 0x55a0c7c7cb02ae) (w 0x29cc67e45618a96 0x1c4e5078712944f 0x12d4290852518a9 0x2a0423c879d141e))))) (q (q (q (q (w 0x21241f385ad16c2 0x13d441a884b0676 0x2d8423c87129677 0x1f6429085250676) (w 0x158423d87db0f8a 0x63e14e84f5031e 0x6bc25582c30c2d 0xa9c05084790c06)) (q (w 0xc7c18e86850422 0x1af433389b3171e 0x289419d873b0e62 0x22c445c88b710de) (w 0x1b6a050c0f109ea 0x305a0d7c29d09ea 0x35f402189fb15f6 0xd8c14989fd0b1e))) (q (q (w 0x15242a581b904d6 0x29d411e8b9503d2 0x288a108c4f519c6 0x11e440e820d00ea) (w 0x84429085250e26 0xa7427a833b035e 0x6be4158b510292 0x11dc11e81f30d41)) (q (w 0x102c316833f0aa6 0x29a43988b610b2a 0x1c4c37289b308f2 0x14941f385ad19fa) (w 0x125c43e887b0a42 0x3c40508b3b035e 0x28614e84f5031e 0x338c0ac80550789)))) (q (q (q (w 0x18c202ac0970976 0x21e20c7c31d155a 0x199c398818f0676 0x3c434286e91366) (w 0x11e424580550fae 0x28437f889d1646 0x3672050c31709ea 0x2b64153823d05ee)) (q (w 0x1eac18e86b102c2 0x63e19d83171b76 0x63c0d7c7e10595 0x20fc46b85610f9e) (w 0x2aec39d86bd0cce 0x28446a88db10e6 0x2d02050c29d09ea 0x63e19d81f51776))) (q (q (w 0x12d44f583ab199d 0x2d8453f84790e62 0x210442588490882 0x212453982c683e7) (w 0x110439a41f58f82 0x8463ec87db0b5a 0x8e4108816f03b1 0xcec0c78b31058a)) (q (w 0x2b1a0c7c4f50a62 0x1cd411c42119056 0x21ec22085ad0422 0x63c437887510fa) (w 0xa74050853109ea 0x20ea0c7c64f0143 0x18942ed42118322 0xc6437687170e62)))))) (q (q (q (w 0x212c42484410b5a 0x8440c881f31082 0x28414e84f5031e 0x63c0c8883e831f) (w 0xf8c33440a18142 0x18745d9418f88f2 0x348c35e81611ae2 0x122c41680550dd2)) (q (w 0x12dc3d8887908f2 0x28418b84f5136a 0x2d942d5818e83e7 0xcec5a18b25031f) (w 0x13d447a887d11fe 0x2d0c0c787128473 0x2cc398418f89ea 0x200444b88ed1726))) (q (q (w 0x3c458b887901e2 0xb2c02a83c91a46 0x13d40c788ef1056 0x14842928239062e) (w 0x2ce14e80a103e6 0xcec43b81af10f1 0x1962059c1f30166 0x16d418b88e308b2)) (w 0x59c0a10166 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1491103),(13,214),(22,7969898751338826858631),(29,1135013221251162159),(31,106115422740637),(39,1067478468093370536),(42,343042845725274183715844703038156982968466),(49,1058448728715903115),(59,84565774196361418540225061021830925669907941208350730),(60,13960339638),(61,118211594338439),(73,1094501715594895495),(75,15100797085),(78,777456570030584210928213245992),(79,1683603422718953213516427619811334),(80,343045005903309020637003205540155736694843),(88,819742553893200006),(89,2810224686199851151726968290613135101592821819),(95,65289816399338940839116936),(97,72544035503384063548071968),(100,309519165923708233881460408337),(101,1094503917571096746),(105,1085496717511073962),(118,123615100291544634567647238),(119,8634058125025498710151),(123,8634098644228005576842),(142,981886983952629915),(143,8412728724089973891266),(147,309514329630138465305336471574),(148,12765583798204147130397),(165,9298240007368015610001),(166,864778000343506977),(169,1094498417932353582),(174,7084261378817700397089),(185,711654513232846881),(187,534850550051491076043279827078),(194,87421711687819),(195,113261911859231),(198,12953313433),(200,1581239),(202,8412557572458780418214),(206,864778000075071521),(215,571997215223593968314986545309),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,32341200937675475013468207),(222,2170381255323172849328379369218082),(224,14905419600110310195234),(225,72544072590559982507868294),(226,873793445264703622),(227,873797843311214726),(234,107214464712872),(236,4612122918173140287520),(238,96768768680071),(242,7084387477404552478753),(247,72544072590553387317395590),(248,126456119214177),(250,39881586408052662159847013007080521787),(253,1094495120403980427),(261,70124486732194071539032209),(263,8966135553199758000274),(264,13826007118),(266,13355924648406880313355),(267,10994520702001000833034),(268,10994736874783114616842),(270,1032515441575152628765896966170),(279,837765199746654346),(280,1053937981860438154),(281,1053944578930204810),(282,1053944579064422538),(283,1040455771018895529),(286,1425454),(287,127005405601961),(288,576932954936423346739658637360),(289,8043618173089700003978),(290,436899745752383513),(293,117661569777711),(294,1053939631262097546),(298,41875144472763757057525538908229812372),(300,138554573168781),(303,1866207013408481267291075471736863),(306,1085468127255675049),(313,940906974040123966614305194044),(315,842270998598623371),(316,71032730817082911062605962),(318,76171182131329593450250374),(319,950361788171845811),(321,114859759342597481028821024),(322,8265069192108837552161),(323,117269494144196338226946082),(325,7121285486749087408281),(334,41875611089512437483223254212376281147),(338,581900735574761486513669161099),(340,168228769128466),(351,837769598330101906),(352,128657693171867),(356,1062978718233125037),(357,8412728729037172129949),(358,29319808829428677921341469),(359,1139531116342124698),(360,128150416794022560659816468),(363,1080969473349263407),(364,1103507265045233832),(372,1035933478015475745),(380,8892357580805304238225),(382,1058472918575931567),(385,102816485187731),(387,856725236946700783730016108570),(388,623995230529717794923883937926),(396,1022571117394871315027036971067),(400,102816485294234),(414,11585361481450796834863),(417,10671595673),(433,96218878451851),(442,100067639132328),(443,8966153550553756844166),(445,8486344547653704114310),(446,76171292595615206279823494),(447,11812593707),(458,1058466873409249419),(459,195),(461,16913424579),(470,12323893258702270578760),(476,1657386792527536176),(481,963883583378350214),(482,1035941177416278150),(483,103916131229862),(485,1094498968963309715),(490,1094495120404390089),(492,1089987120784138406),(498,12987485162342346924063),(511,1053962173398221003),(512,981897982156300426),(513,1053955576194228362),(514,1053962173263995018),(515,1053962173398212746),(517,109411771653779054783848495),(518,101167352111273),(519,927847080649809937),(520,851283146125410461),(521,3309667),(522,100062068219937),(532,100949475383920686996774982),(535,69822439794277894671622301),(536,13960339651),(537,626456299680560257235109888134),(549,846779546028187787),(551,73450656270314461604733122),(555,34155733468824325874638880),(562,102816082665617),(563,8892357587952331268290),(565,76169411027718040785748122),(569,1080987069898670224),(570,12987016787981905813536),(571,563014281495674920),(576,8412728725739107090579),(577,8966171583096624423118),(583,981902380739747986),(584,76171292807286590339997865),(585,292658954307662985905368006735748684570634),(588,1139531114798727325),(589,1026940026280861894),(592,1008919576833032288),(599,6863017556719449718930),(600,58035339135439730027274273),(604,1094504467595583690),(616,8412728726838417309849),(617,12214460433),(623,27808651491857247890653210),(633,8634062630277010899082),(639,9298240006267967594703),(642,123314123386407213708361757),(644,65289927187904618030137497),(651,66196547657538609962229900),(655,9335079445721964413122),(664,1135030266232520860),(665,55616786528941771397922950),(667,47153494035810483368894497),(669,1080990366688133217),(670,1085496717980950733),(682,1099011915513651410),(683,2900067),(685,8375664079363223412871),(686,1089995916138832007),(687,16242262243),(690,11812519982),(691,702640711069343775),(703,58034269170230913495998497),(704,1080992017566711976),(705,127006881423459),(709,1080992019110232231),(710,66497856824778177679360139),(711,131957033337000),(713,14020088509750865256508),(727,4612122915974116999197),(728,711654508333490204),(729,569518312461489744622654840988),(730,5111768930012228948697653322563778),(731,1026942225505468625),(732,1058458625931436205),(733,13429788193594314162220),(734,1031429878388105249),(739,1080977169931051089),(740,7674768884197953249416),(741,1026942225236975816),(742,129361814499863264477052954),(743,1135039063399415980),(744,1135039063399170220),(746,133054731640849),(747,133054731771935),(748,9298140883638609731611),(755,932341339932147846),(756,101716571005094),(757,1085496716705521803),(762,113261912768559),(764,1139545412208287850),(765,16443400371),(772,1035947771532107803),(773,100065759207481),(774,601703845939873079172994777222),(777,1135040711928242354),(778,8670811988390934077609),(779,138554908508340),(784,264946977058590268120166260767),(786,940940819941187561208723243088),(787,124523528821360612035919904),(788,16242319484),(794,927847086018789423),(800,16443482301),(809,14351864145614343323654),(810,1035945575932575878),(811,14499438098204019736582),(813,72846193157824270782759051),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,1661864000654606384),(818,1135020366399242287),(819,3547451),(820,37782916774058281973399612),(821,4612122918173140279328),(822,1040449725382910154),(823,1765424249612419078),(825,1094478076094881946),(826,123709488152729),(827,100617059377297),(828,133605831155925),(829,3383583),(831,15100985468),(832,7018307999974621793804271076630587),(833,14647165183078376472610),(834,12765561280206010277919),(835,3187043),(836,100617059377318),(837,113261912653855),(838,3219811),(839,1026919682631098536),(840,564566551012904980684949651611),(841,13893181639),(843,3350827),(844,19647258394225192691089440),(845,120410416423051),(846,1094495670428459155),(848,8855477611151603654824),(849,936862534497353867),(851,1040455772629491847),(852,1855536378965262368),(853,3416379),(857,80273610948675),(862,3547457),(863,1139544311555875029),(864,8892357563211104788625),(865,8966104026352293486731),(866,14942313105852063088706),(867,711649014735487006),(868,15052993570294320398402),(870,1876178),(871,601711705396749296539289641154),(873,3481935),(874,3514703),(876,3689727162745442861074),(878,126453636219014),(879,69521167570066619963097222),(880,13356005721448725102666),(881,3416411),(883,3514715),(885,133050705985670),(887,837756952133451792),(888,4612122917623384465440),(890,129206576603275),(891,1080944184179867760),(893,702641815480746012),(894,73450914538247790649860290),(895,15705358563),(898,2974017),(899,3416427),(900,264948790484262715057731133471),(904,133052987965608),(905,601708682528739388760551686338),(906,68010010282037533673226393),(908,1080977170870698031),(909,1135040711592919139),(910,32342381650910976496189482),(911,94907281256061970101428255),(912,5132051337498636936644635561001099),(913,1139537161843949665),(914,133605092802707),(915,9298140877039728304144),(916,123705662341150),(917,1008925627771396248),(918,8043694749126906568850),(919,69823509818040105039192202),(921,94904624852840169098043423),(924,878307482668359705),(926,1418702609883824188),(930,13023883251782714515482),(931,132503433502889),(932,73449401725068866288173190),(937,11585118278274758623261),(939,279806791223248854758038175773),(941,126453501517871),(942,1135036313881665675),(943,981871590654828571),(951,104576031414278396255363101),(952,684627416971264024),(957,8080642278820653785222),(960,9298140884736309698590),(963,8855477606204808044710),(972,1026919683100868776),(990,1035930730914758790),(991,106114617548970),(1008,127008090284233),(1009,109962371203209),(1011,100065357152390),(1012,837749804301860922),(1013,864771402066083904),(1014,11806208973589243494429),(1015,132502896590993),(1017,927821796849270862),(1018,8855419025868774957083),(1019,117659825176744),(1021,981883686357368922),(1022,1008886590141939808),(1025,1035943925054292115),(1027,8633918497494601515146),(1028,1769682),(1029,1053958323832209555),(1030,58639839069354977142194310),(1031,34156139261156903793066016),(1032,1135006073687965820),(1034,13023910258534722691104),(1037,8412728724089839599810),(1039,279803768724178326555694850080),(1041,73451135930684825226264710),(1042,1720409),(1043,1094503917571219669),(1044,131957033476273),(1045,133605160050835),(1046,12765561280206010277917),(1066,1855536378965327952),(1094,3121499),(1098,927843788423381039),(1102,133605831188693),(1105,133605830647955),(1106,133605831123122),(1121,8043708243427744768027),(1122,1085496714557874315),(1124,4169365025010022211616),(1145,42041460236456695129922967692427534473),(1147,76170813002740005343813664),(1155,8966158060200966676649),(1160,601708682971479263127449272524),(1161,14698143883),(1162,12322934001327489499206),(1163,1026942225639678146),(1164,12282380345),(1165,13893189833),(1166,123709488226505),(1167,842270998598467723),(1168,1094498968694874259),(1169,1445673074652561430),(1170,126458870825049),(1171,105565532897453),(1172,106394327491067840591265824),(1173,10551947470165694996502),(1174,129206509478033),(1175,981904030141407378),(1176,1094503917638443206),(1177,128106997817542),(1178,8412692696941886718105),(1179,3383599),(1180,8634067138824709456011),(1181,1035947773545144347),(1182,29319698112917294823981078),(1183,3383611),(1184,7969952822572371615880),(1185,14497276099),(1186,1914091971288039472),(1187,981886983818403975),(1188,13893165238),(1189,8412670175645416308881),(1190,1058466873409683663),(1191,133606435217622),(1192,8855477612254001168582),(1193,7453326872378002735243),(1194,1094495670428688586),(1195,1026940026280878283),(1196,986406528176349318),(1197,133603012305043),(1198,8966158066798841749651),(1199,129205167055014),(1200,113813212455110),(1201,1044962121573015718),(1202,127008761258150),(1203,133603213639863),(1204,13893156945),(1205,1094478076094898346),(1206,11806425149669892284448),(1207,8670739917045080899614),(1208,68916594069877302637379729),(1209,1040440377856114857),(1210,1008911880251637793),(1211,1044962120431952007),(1212,8965991420966902775942),(1213,123708951281809),(1214,15100797073),(1215,129207851761754),(1216,127008023134343),(1217,1135041810500346034),(1218,133605831139541),(1219,11806479192865622130736),(1220,138554908508345),(1221,14161272979),(1222,1080990919330308294),(1223,4908937406033245095285073406222536),(1224,14430118089),(1225,132503701938349),(1226,132506923163821),(1227,837771247731761298),(1228,1445688469694529562),(1229,1080990919329964198),(1230,114854852747382799903588395),(1231,1044962122311065775),(1232,8523422706478475829455),(1233,623995230898868873924032831688),(1234,1139513522008596634),(1235,7674768860558251925640),(1236,3514721),(1237,2892097),(1238,1085481321395085451),(1239,29319845686869884500394006),(1240,3121473),(1241,3383643),(1242,5111768930012228935185204367605916),(1243,918831641232777354),(1244,29319845686888028321480733),(1245,1134987379708313724),(1246,878304192523108507),(1247,14765744323),(1248,94909679945346522674585626),(1249,96768768712843),(1250,127005875388591),(1251,9335079443522806939842),(1252,3416445),(1253,14315123807345938333762),(1254,123709622239385),(1255,133606032556210),(1256,16309330098),(1257,846779546229497995),(1258,103366643826827),(1259,114852565058373786924490781),(1260,7707939643711617683618049972248634),(1261,873798942822842502),(1262,8855279415932480438384),(1263,12550660235),(1264,1761475),(1265,1062978718233223343),(1266,1094504467595583658),(1267,120407261962387),(1268,127005875372207),(1269,3383631),(1270,29319698112943136233275424),(1271,1094503917571162290),(1272,127008023118031),(1273,5756068766864579731480),(1274,1085494517078286505),(1275,1035945575462789254),(1276,990912328639307915),(1277,1044962120432017583),(1278,127005875364010),(1279,1134992872366907451),(1280,1035913680564756539),(1281,1035930179346112573),(1282,76472675437228434505547921),(1283,15503745190),(1284,1490974),(1285,968374534997622918),(1286,8634058125027982229642),(1287,16309330130),(1288,102816149790859),(1289,118761685950611),(1290,118211795427475),(1291,1094499518518059187),(1292,981871590655615111),(1293,1080980472493310064),(1294,3481969),(1295,133603750527158),(1296,1135030266030686301),(1299,4868228952833580660737537942716442),(1300,3383659),(1301,127007553347719),(1302,1026940026482221263),(1303,11745411121),(1304,6494024117452704669832),(1305,34156139382775536758947882),(1306,118211460325511),(1307,87421711761561),(1308,1080990919330291919),(1309,981886983952621703),(1310,65289669010057027776749704),(1311,102816753819802),(1312,837769592356200475),(1313,19647258443769736931311642),(1314,133603213631654),(1315,8043645194133748531233),(1316,7674750846159474008204),(1317,37783101309053563100954672),(1318,8265127720761850642528),(1319,1053944579131490442),(1320,66498483964537087903039633),(1321,8892357580805304344770),(1322,9298212957725321977899),(1323,129207784136843),(1324,30408260849216014527194482866160664602),(1325,1139543212648317098),(1326,321263112565330333312722423503567937839244),(1327,129205167063215),(1328,8634085138376321482785),(1329,927843789497942074),(1330,1008893187614048303),(1331,6789217058629136621704),(1332,3481963),(1333,32644945066126123295170586),(1334,8080601732130087682126),(1335,12685009069),(1336,11745444009),(1339,5756068733877083168796),(1340,14698438810),(1341,1058466323049865370),(1342,309517351981630540618521722909),(1343,14020088508102268911676),(1344,4612172457219889520669),(1345,1094495120404332698),(1346,13577366650333239574576),(1347,127008023109834),(1348,1058469622188712090),(1349,68917073748282960992985282),(1350,8043645190835213647905),(1351,7084252354570109820987),(1352,118211594215559),(1353,8412710712439907877058),(1354,1139544311555596466),(1355,936862535503896711),(1356,96768768565387),(1357,118761685573767),(1358,1013430326775767194),(1359,14698143891),(1360,8855301946026721869968),(1361,123709488275654),(1362,1035941177416278155),(1363,8412728726839155589314),(1364,118211594543239),(1365,105565532823704),(1366,133605830336563),(1367,8412728729038447247554),(1368,114363102093451),(1369,129204361674891),(1370,9335147005211651268781),(1371,1695939),(1372,1035929630799093894),(1374,1035928531555958918),(1375,1094477526070542490),(1376,73451099037217024275710150),(1377,133605361385687),(1378,8412683683694915035271),(1380,309517351981630540618521763869),(1381,14430126281),(1382,120410617782426),(1383,1094498968359362743),(1384,7969817691493806317713),(1385,101167352160403),(1386,127007620407462),(1387,70730278001252019864174786),(1388,11806479192865420607517),(1389,8929264565456209068170),(1390,14429085767),(1391,29319845722916825340444701),(1392,32342381650910976496230442),(1393,134702725243050),(1394,127008023134415),(1395,12765709902292852490266),(1396,9335146991469098057834),(1397,1013413832088191132),(1398,1058471821144867020),(1399,1562802403186245664),(1400,29319845736440270149648410),(1401,10671562897),(1402,1657386792527601705),(1403,1099011914909311159),(1404,102815075917981),(1405,133602945179801),(1406,104576695564619044209549341),(1407,8264983604474263158880),(1408,8966176068551893532811),(1409,73450914556265487358607560),(1410,1085494518957400233),(1411,1585320400450560032),(1412,1139544311555612853),(1413,100616656593031),(1414,8855301948225745174700),(1415,1589839395724034140),(1416,73450914385104509913620614),(1417,864770298594459679),(1418,10671570977),(1420,6973711525362110013470),(1421,34156139369260889183813712),(1422,12765561280205473407007),(1423,1135030266232520905),(1424,109413756493959),(1425,1135040711928479954),(1426,76171292811814382176207058),(1427,8855491110951476633678),(1428,1562802403186180128),(1429,1134986279256711215),(1430,100617193595046),(1431,121506840699037),(1432,14832361629),(1433,118761685901447),(1434,121509995208909),(1435,138554908508349),(1436,65289853400915678606860424),(1438,37783211944482009621430304),(1439,1711436585125773369),(1441,601710194387062244390360170690),(1442,986403780672577675),(1443,1094495119531794579),(1444,123709488275666),(1445,981901830581215370),(1446,1302555),(1447,127008090284239),(1448,127008090284167),(1449,1040450275608510671),(1450,100062067957777),(1451,936836693155217457),(1452,118761685852295),(1453,1139544311555645621),(1454,123709488251033),(1455,702640712008982556),(1456,309519165923766794971811274812),(1457,9298240006267967611082),(1458,76171292834334579537576138),(1459,1080962878159519856),(1460,1085494516071653521),(1461,7600761173241754034209),(1462,15100797081),(1463,132502896558225),(1464,1058449279075721355),(1465,13577744959299411337320),(1467,1044962122311000233),(1468,34155991687204313848217632),(1469,12765709898993713274909),(1470,544757697290793403921059741836),(1471,8265123235304366096417),(1472,777500098112323837167787278395),(1473,12765628834750780817487),(1474,12766097217358431739983),(1475,127005875314841),(1477,12064490416065755627530),(1478,9335079443521531822237),(1480,72846525446946367144100034),(1482,1080990919330029743),(1483,1058470170803527819),(1484,8377170021389043374715695199281226),(1485,8634058125027915120778),(1486,1094478076094898315),(1487,1094477526137757862),(1488,8412710713539151020189),(1489,87421711761553),(1490,8560329705972183711912),(1491,1089973376687325330),(1492,1089998115900416135),(1493,127008895590607),(1494,1085496717980852429),(1495,318541515769219509869926084386765379207199),(1496,131957033410728),(1497,11806479192865622130720),(1498,990912328638898323),(1499,11806479192865622065184),(1500,1589821252104241226),(1501,1302561),(1505,936828446482432033),(1506,8966176069101918019757),(1507,122407096840672632358789126),(1508,7160225445169943149278860122120266),(1509,8412701699742960730266),(1510,1094478076094898330),(1511,111225787599529900205940815),(1512,6494033124652764766344),(1515,972878136168677529),(1516,129207314809039),(1517,1044962122311327951),(1518,8670987639222433071242),(1521,29319845736440270149992480),(1522,1094478076094881962),(1524,1026919682631073959),(1525,8265136760399987286172),(1526,123616834470152191827386402),(1528,1026919682966642856),(1529,1026942225639629000),(1530,15828238769223822409760),(1531,1094495670428213395),(1532,1008924528259776664),(1533,1040449725315375251),(1535,8744783628215627874498),(1537,8892371093253319475216),(1539,13893189814),(1540,1657386790648487984),(1541,111232981829703800906448928),(1542,842273196547989638),(1543,1058448728716075162),(1544,71032730812578761746538634),(1545,1094478076094660755),(1546,76472675500278829288685715),(1547,7674741838960152158348),(1548,869298644146520221),(1549,8117414157133615882380),(1550,73450582456301174027010182),(1551,1040428282691272873),(1552,103366643761299),(1553,106115288629401),(1554,139098825031710),(1555,711654512695975969),(1556,8412701705241055789210),(1557,19647258443765338347929626),(1558,19647221500734295821754394),(1559,8966135548799832473746),(1560,1053962173465280650),(1561,125358755668103),(1562,7600927850414539522095),(1563,1035946125889749126),(1564,8486488680436113498246),(1565,1094498968963571890),(1566,1094498968963571893),(1567,73450582456316567458594962),(1569,8633913996643820191879),(1570,127005942538415),(1572,873794544776331398),(1573,8523413684433464967302),(1575,11806208973588706598929),(1576,118211795869831),(1577,1040450824424702118),(1580,129206173646957),(1581,15369691343),(1582,1008925627301560472),(1583,1044962121573064870),(1584,15638126793),(1585,1008919575893114927),(1587,76171182131347188388020378),(1588,891813343278465159),(1589,14430027865),(1590,7637780809464249835658),(1591,123708951314577),(1592,842273747377635483),(1593,129207784546474),(1594,1080977169931173935),(1595,101167016427550),(1596,113260302041135),(1597,62871743471239490652143663),(1598,1008893184392683567),(1599,10671595665),(1600,7600896314770914394139),(1601,12987070831177165439005),(1602,1085496717980573866),(1603,554660008826812758685718421535),(1604,113261375897744),(1605,927847086958313519),(1609,7158129430350789689478),(1610,8412526042313250930856),(1611,56523923687580202316316702),(1612,810742502202261534),(1613,864790096045736000),(1614,100617260753031),(1615,1135040711928258738),(1616,12416573609),(1617,968389381022015641),(1618,7084391984856363483200),(1619,102816082665626),(1620,986399381686542483),(1621,127008761061545),(1622,1094503917571063974),(1623,1094503917638443174),(1624,102816753819818),(1625,1099011912359174291),(1626,101716571013289),(1627,995415378779332754),(1628,837765749569536138),(1629,1139539913509134509),(1631,1135026963334570077),(1632,100617126535303),(1633,1008925627704213656),(1636,101717107974310),(1637,927843787483856943),(1639,12322906976431257542726),(1640,8966153565948462915718),(1642,981897978128842799),(1643,1053921484756082735),(1644,53199082463666751790989448),(1646,1139513522210095274),(1647,127005338452103),(1648,56523923687580201645129758),(1649,1135028616763613340),(1650,8633787863964255625246),(1652,127005405601927),(1653,8412728724089973784721),(1654,123159664853081),(1655,9298167906338033598497),(1656,990912328102027403),(1657,129758144512139),(1658,8892141388778314014750),(1659,7969898751338826858641),(1660,8855491099955487432747),(1661,7490215850328657715346),(1662,12765628834750780792858),(1663,990912328639144093),(1665,13355929156955920621615),(1667,1094503917571219657),(1668,711652310518538270),(1669,1135040711928217778),(1670,72544072590563283458965672),(1671,594282251772298576948570202283),(1672,1080981022584717456),(1673,9298212923638247186507),(1674,1080990919330029734),(1675,65894353330339971014918343),(1676,100615112966278),(1677,1094503367748239538),(1678,96768768655403),(1680,129208119705630),(1681,15771877406),(1682,15637799081),(1684,102816619421830),(1685,1053962173465305226),(1686,70730536080009972552138919),(1687,9298167934925336166493),(1689,1080977172481187921),(1690,918845935957803149),(1691,8855301930079440609313),(1692,869294795721678993),(1694,8707921672962785788108),(1696,864774697848676383),(1697,8523422702080295076047),(1698,711652310518341665),(1699,8154384211972057038987),(1701,8412539555311223431340),(1705,133602945056915),(1706,70730646931632093517660294),(1707,7084252339176946802713),(1708,1080990919329906854),(1709,106113476067358),(1711,8707921672960638042284),(1712,7158165463547801387146),(1713,8265069165717538734161),(1714,9298240006267967209642),(1715,68915929865478614002499718),(1716,1058472370632253579),(1718,12765628834200420999194),(1719,13355924648408021327914),(1721,68915893012529460567990440),(1722,9298253512116429856951),(1725,68917073748281861346967709),(1726,124806650757288),(1727,8412557571359201657000),(1729,8412526040113757872262),(1730,65893947393870761792094364),(1731,1099011914909573335),(1732,127008761110697),(1733,1098993769745989662),(1734,68915671624569631903293594),(1735,1026942225505468620),(1737,8634121186418619629703),(1738,132501755133982),(1739,9298240006267967250602),(1742,1040432681274720431),(1744,114363102224523),(1746,869298644481982494),(1747,1040437628540108969),(1748,127004197077022),(1749,8375664084311025746090),(1750,1094495120404078731),(1753,846779546028318867),(1757,981870484633411611),(1758,8265123242997524987979),(1759,837748700830187567),(1760,133054732566575),(1761,1053944579600277547),(1762,1008905284121591904),(1763,711654509138894875),(1765,1094500068475199642),(1766,1094502817254269129),(1767,129205167055017),(1769,138554908549305),(1770,1008919576832639023),(1771,11806425149670160719904),(1772,1094503917571096749),(1776,837769598330101899),(1777,594274090083935937877033230476),(1779,1099011913835569335),(1785,6936696433977169379421),(1790,940910601039015841510602686524),(1791,465519862336850895076083253388),(1792,1040456322922463399),(1793,126457662005279),(1794,9298253517067184988343),(1796,123315045737123898500644930),(1798,8486470663288825249975),(1799,1135040711928275127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576697 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63e0e985691a15 0x211a0f9c64f0165 0x7cc11cc5b50322 0x3352059c0a10166) (w 0xf5c11e82530116 0x7a42e8893107be 0x25942128259076a 0x20fc46b8b431346)) (q (w 0x28405988d512fe 0xeac2c140a1853a 0x28746678595179e 0x1cc439b89eb1452) (w 0xf9c53f85ad0882 0x29fc4468cfc8167 0x199c38f860083e7 0x33f438486e90aa6))) (q (q (w 0x1f6a12cc0f107ce 0x27f442742c399ca 0x137c1068a55047a 0x17644ff890907ce) (w 0x237c18b84f5136a 0x23ec0d780a1117a 0x2ca458e42c58142 0x3ec0ac42c782de)) (q (w 0xf9c16387df067f 0x23ac45e84411212 0x20ac5a889bb11be 0x13d416285310b6a) (w 0xa74050890d1102 0xb1632780a11206 0x1da41a1817d0f25 0x20ac5a889bb030a)))) (q (q (q (w 0x18841d584ba82fb 0x1bb423a817d0fbe 0x110448483e71732 0xb1429888eb0b6a) (w 0xa7448688df09ea 0x28448180a1117a 0x5f60b08a768143 0x76214ec5470141)) (q (w 0xcec4578343050a 0x17f417a42c590de 0x7645d787d087af 0x105442043df8676) (w 0x7a414c8d1c882b 0x9641f3823d09be 0x11663e888e501e2 0x11640b78cf50119))) (q (q (w 0x25d420a8afb0c2e 0x194419d83df02b6 0xa6406b8c8687bf 0x1bb411e8541188a) (w 0x185c4d9874f04b2 0xf9c57d8b1d00d2 0x21d443d87c5106a 0xd0c32884bf07be)) (q (w 0x107c29884f5058a 0x135c2da852d084e 0x28414e8b1f094a 0xd0c52381d884b3) (w 0x96443988d10676 0x2c7c29884f509ae 0x96614e80a1094a 0xb16252834309ad))))) (q (q (q (q (w 0xb1447182e911ed 0x28458f853109ea 0x1f6212cc259053a 0x64442042c59706) (w 0x846108825887bf 0x215220ac64d04b1 0x7d42d684410632 0x84420a884b1092)) (q (w 0x129426b818d0322 0xa7412c83df163e 0x20fc27a80a1097e 0x102a0fac2590322) (w 0x110446d42118b5a 0x8e40fa4319915a 0x24120fac29d04b2 0xf9c37042398d02))) (q (q (w 0x5bc5778b1c84b3 0x102c1a187de8817 0x220445e890907ce 0x240a1a1c8df11d6) (w 0x13d426b83430b6a 0x129458f8531097e 0x28614e81f50142 0x2840fa8191109d)) (q (w 0xc5c50185cc8143 0x7d626e86e7108e 0x21bc3e5816b0ea9 0xd0e1db8ac4853b) (w 0x4a2205c6470141 0xc7c23c86af0dce 0x22dc19c8213096e 0x22b443788c30f4e)))) (q (q (q (w 0x1dbc4244129915e 0x10564d9883f0f3a 0x210441a81790f39 0x48455284ba88b3) (w 0x15ac5d2447b82b2 0x28224bc569039a 0x11c4fe45618c8a 0x1fcc11e883b02b2)) (q (w 0x2102094cb510252 0x212c3ce88490eae 0x7a41eb8b948b07 0x1eb419c85cc8bb3) (w 0x1b9c376892910ea 0x56407284dd1366 0x176e2c184b708f2 0x1886075833909bd))) (q (q (w 0x23943d68dbd0426 0x196646484568c63 0x18c42e389b90f6a 0x1e843ab887c8d03) (w 0x1a0443a86b190f6 0x8f40ab818b05ae 0x176c25b85830bb2 0x8f20c5c82b0252)) (q (w 0x9ec41f84b70bb2 0x234446d84411372 0x4a40c588730f56 0x11ea094cbbb1056) (w 0x1bfc35f852f073a 0xc5c05084f50252 0x4a62b0882b0816 0x22cc0c5c7e11719)))))) (q (q (q (q (q (w 0xf9c5e4847485af 0x160e42588491082 0x1da094cb310251 0x11e4249825f0c46) (w 0x20ac3f984b70072 0x22e419c88b516a2 0x21bc3d387cb050a 0x22bc45888830fe2)) (q (w 0x1f4419c8bae80ef 0xdba12fc8750f5a 0x11d43da83390c46 0x1ba44d986bd0dda) (w 0x12dc23c84dd15e2 0x97e6e3825f0d62 0x21d43d681610fa1 0x97c03b45db829a))) (q (q (w 0x173441f40778bb6 0xce46dd84751352 0x1eac46887cf11b6 0x176c03b88ad10e6) (w 0x4a420584f50ac2 0x97e470818a80ef 0x286a162c6850589 0x26cc37684750fc2)) (q (w 0x11e412f82d7058a 0x28429585290e26 0x245447f42d789ea 0x12ec36983ab11c6) (w 0x3c41f38cfd0dca 0xb5c45a87d711fa 0x16f40c542d789ea 0x5bc471418b84be)))) (q (q (q (w 0x62c12fc7d710f2 0x4a420580a105ae 0x8f203bc56100ee 0x9bc13d818b93d2) (w 0x287446b8c0b05af 0x1be4379883f0d7a 0x236c523844108ea 0x1dc456887311a2)) (q (w 0x13d420581290ac2 0x1f0419c8a5880ef 0x371c3ca87c50fb2 0x102e05a80da8253) (w 0x7d2294c63b1685 0x21e425b84790c12 0x1dc05084f50a52 0x1dc29488e28c13))) (q (q (w 0x182630480a10a4e 0x156421286bf0a5d 0x191c46846819686 0x2faa304c0a10c12) (w 0x20ac23d46b1873a 0x1a04358831708f7 0x182429c80a100ee 0x371c0fa88788db7)) (q (w 0x12dc23c86db11ae 0x1dc05084f50d02 0x2820fac6090a72 0x11043ed46db8a52) (w 0x2d6439147098f96 0x1b6c42388ef171a 0x182403b80a103ea 0x182632388e283eb))))) (q (q (q (q (w 0x1b6e03b80a10a52 0x53429486b108f5 0xc5c050807703ea 0xba459886db0a72) (w 0x1dc0fa86db0a52 0x84c19140778142 0x7d61098ae0829b 0x3d40798b8b0759)) (q (w 0x1f6418383e7199e 0x110416283890f76 0x2843248076858b 0xba6318887480ef) (w 0x1bb2183cb6b10dd 0x116441d8541082a 0x1af4137836c882b 0x1ba410682f704ce))) (q (q (w 0x33f426f8c4503d2 0x3ac19c823d11c6 0x1eb417488411b7a 0x13d447288af10ea) (w 0x1732174c0770a8e 0xc1c19c85411352 0xc1e43788c30f4e 0x11ee47e8b850b65)) (q (w 0x11ec62285d91945 0x171c29f86ed1366 0x124a23dc4bf15e6 0x26cc67e806f100a) (w 0x2bc409486ed0712 0x11ec2ed8dc70a82 0x12fc20a8307062e 0x11ee5a68cfc8253)))) (q (q (q (w 0x1ecc482827b0599 0x26cc23d42cd90f6 0x11ee5dd85410dda 0x176c6e387450a81) (w 0x4a411e82cd08f6 0x13d41748415060e 0x1ac426b8561097e 0x4a603b8547094a)) (q (w 0x2c2c2d3821f0f31 0xdb210fcc9d15f6 0x87c11e827b1812 0x1be437986bd143a) (w 0x280429d84410a7e 0x211c43c88ff116a 0x13d4094868111c6 0x1ac426b8561097e))) (q (q (w 0x14bc20c8425074a 0x1dc25280a10a8e 0xbcc0f380c28253 0xdbc17b883f188a) (w 0x9ec37c823d0d7a 0x5e419c8adf0a82 0x21cc46887ab11b6 0x12fc27a85470252)) (q (w 0x31f2061c56100ee 0x238c4fd823d1662 0xf6c1e788af1082 0x149c03b88e1171a) (w 0x166a094c0a10186 0x1a3432b8557035a 0x7436580f501e6 0x24541d68cfd070a))))))) (q (q (q (q (q (q (w 0x1bb44f589b31452 0x212c1f384410a7e 0x8f200ec8491076 0xc044fd8541102a) (w 0x22e43bf88b502fe 0x31a429d40f390de 0xb1411c40f593f6 0x1bb44f589b300ea)) (q (w 0x13d45988d450a82 0x6b45988c8a835b 0x7407980f5047a 0xf241ed83dd079e) (w 0x129425f84f509ae 0x23bc259898c803b 0x7449a8569141e 0x14ac293856100ee))) (q (q (w 0x7609480a10186 0x26cc3428b310fad 0x14fc6c786ed08f2 0x341c47f88b50882) (w 0x12fc27a84d70742 0x2d0c47740f3894a 0x7407989350ada 0x149c2b080770252)) (q (w 0x7605080c30a56 0x235c11e89fb107d 0x2a343c18301103e 0x2e3449a83db079e) (w 0x22b443988d111b6 0x149c295801d11aa 0x28427a85610186 0x27ec11e401d80ee)))) (q (q (q (w 0x284324801c80ef 0x17fc31b839a803b 0x74050c3930722 0x2bdc15c8982803b) (w 0x3ce665823c8187 0x96207ac64b0a61 0x28a459181298aa6 0x2d843988479035b)) (q (w 0x2144432834713b2 0x215c43188690f3e 0x212c4eb879c843f 0x1adc4e4884f1092) (w 0x8e641a860b06de 0xc0456c821d0d6d 0x1ed43c787db0fea 0x18cc03a82c2858b))) (q (q (w 0xdc435b89c91bfa 0x7ca162c2c504f6 0x21ec3d087c501d2 0x1994162886f10fa) (w 0x1db40b88794858b 0x213a0aec15d02fa 0x8e40bec79d068e 0x2baa11cc4f5106a)) (q (w 0x27540f48277078e 0xb341628152859b 0xae41be89d50666 0x55c11c882b16a2) (w 0x7407a821f19c6 0x14c42a3854b09ea 0x1bfc7078238858b 0x7407a821f058a))))) (q (q (q (q (w 0x55c0ae423989ea 0x8e6298854b0472 0x2122162c54b0a61 0xb3641d884f144e) (w 0x1f0416680e90f39 0x3a627a883502fa 0xbd425d85730c25 0x2db426680e90572)) (q (w 0x35d428440e98a62 0xb1407486ff108e 0x7410f8239099a 0x3a627a853101ea) (w 0xe9c1d1849f1b1d 0x2d22074c0e902fb 0x74430421f893e 0xdda11cc0e9136a))) (q (q (w 0x31e2166ca451536 0x107c32585b91bc6 0x278c1628153084e 0x14d421284190472) (w 0x3a46718531043e 0x2202074c2c502ae 0x27a210fc7b902c2 0x54c1b8883f04de)) (q (w 0x1af42988ce31bae 0x1eac1a382730e76 0x236c27a887311be 0x1f3c5b6878282a7) (w 0x235a11cc16102e2 0x14c407a823902a6 0x3d607488730f56 0x3a407a89b511ad)))) (q (q (q (w 0x135a074c5310c9e 0x3a207acb1f094a 0x86c3cc4153965e 0x2d444bc42398566) (w 0x196a139c44b065a 0x18344f4874715f6 0x9cc42f883316a2 0x112c3a441a7834e)) (q (w 0x9cc4f4883284e7 0x740d3829916a2 0x3a4325812b026a 0x27d400341a782a6) (w 0x9cc10d82b30782 0x3222162c32f065a 0xa0c14342e982a6 0x1a1c35e873106e6))) (q (q (w 0x158c2ab86e91366 0xf9c57084db0362 0x20ec23c860b1092 0x83415c84b7106a) (w 0x65c44a832f065a 0x56c00e84f505d2 0x8f4074812b026a 0x20fa0d3c1a702a6)) (q (w 0x740d3885b179a 0x69e074812b026a 0x4d400e82c51065 0x35462283a50256) (w 0x192c252852d01ea 0x65c64481a701d2 0x3a432581a701ea 0x27d440840f582a6)))))) (q (q (q (q (q (w 0xcb41e0821b0566 0x20c20d3c273065e 0x21a43ef81a700ea 0x4ac0a980f5117a) (w 0x3d6074801d026a 0x33f401e8065013d 0x150c37689b309b6 0x20ca01ec3e70886)) (q (w 0x196034874d16d2 0x1f0a04fc1570f86 0x7940b781810dde 0x3d404f8856826b) (w 0xf43a1409f803a 0xf63ec87c70f76 0x20ec01e80690e95 0x8e4196403d8942))) (q (q (w 0x13d401e4153865e 0x3d404f8af9024a 0xf600e80e90c96 0xf4092c2b91389) (w 0x404649403d813e 0x7646e241a7820a 0x13d411f88111936 0x9cc1a9834f0666)) (q (w 0xf414c8ce9034e 0xf6074809f0c96 0x8fc64a85bd1b89 0x69c139834f06a6) (w 0xf44ba829919d2 0x192c07a809f15f2 0x49441f403d81d2 0xf400e885b013f)))) (q (q (q (w 0x3cc57c8c88807b 0xf407a80e9003a 0x3d40ab889481e7 0x49600e803d047a) (w 0x8c20d3c979100d 0x8f20d8c05100b2 0x49407a8af90bea 0x6d201ec0e9007a)) (q (w 0x25ac5e680470202 0xa84102808683cb 0xd4c198868f0922 0x794099834f0276) (w 0xf415c818f0126 0x49407980f501d2 0x79419981d8807b 0x3ce42d883f0126))) (q (q (w 0x3d6428813510b9 0x2184707803d108d 0xf601e86ff003a 0x28da092c0071acd) (w 0x193401e413581fa 0x18b457a8476807b 0x2874534873104b2 0x136c1a286e51366)) (q (w 0x4ee2d683e716c2 0x14842928d7b0e25 0x1cc43128bce8473 0x1c2c51489a90e2e) (w 0x962141c4410b5a 0x8e442e82830e36 0x2144432813b08f2 0x217c42b886310d2))))) (q (q (q (q (w 0x29a412c423989ea 0x151c0d742c58dca 0x21dc09d88f4835f 0x20ec42781af11e2) (w 0xba62b481ae8277 0x2c8c23c84f50275 0x79209dc52105d2 0x4ec0498af70c82)) (q (w 0x34942c7413b85d2 0xc1e08081b885d3 0xf411c813b0ca1 0x25da09dc01d01d2) (w 0x2c9c2cb42398782 0x15ea1a2c8bd116e 0xcaa1d3c3c103d6 0xeb64bc8101036a))) (q (q (w 0xc1a139c44b04e6 0x4141d64307820a 0x20fa0d3c1a7075b 0xcc1f043c983ca) (w 0x10ec22285890eb2 0xd3c1a98a4b0ff6 0x9ec5ac83c90666 0xb2c1da809f1042)) (q (w 0x237c46a84f51af6 0xce46d88d910e6 0x24c0798d29148d 0x13d401988d1107e) (w 0x22b4439885b11be 0xf4074801d0276 0x1fa401c82168067 0xe9c381848b0d2e)))) (q (q (q (w 0x155c11d889d1646 0xa0c37085990aa6 0x21741f385ad0166 0x215c431886910ca) (w 0x15e201cc25d09ea 0x9cc1e081eb05d2 0xe63278039069a 0x217411e803b1065)) (q (w 0xc3c61a828a813f 0x17f425b84a509ae 0x2ce11e834d065a 0xa2a079c15b0b05) (w 0x304c6ff830f1956 0xacc0d3832f0086 0x4ee1a683ad065a 0x4ec0cc84d701e5))) (q (q (w 0x13d4059889d1076 0xd340f2803f075a 0xcbc11081e506ea 0xeb419682b3034e) (w 0x2c7c01c809f069a 0xcc00e803d0c9e 0x24c2fa40b381d2 0xfc00e809f047a)) (q (w 0x193c58f8039013e 0x7401e803301d2 0xa441bf40398166 0x364c2a9858f0b2e) (w 0xd3413981eb074e 0x208401d883e807f 0x2c7c4688283007e 0x236446d85ad0c9e)))))))) (q (q (q (q (q (q (q (w 0xe445688df10b6 0xf4074801d09ea 0x383c42340338066 0x7401986ff10c2) (w 0xe611381b48067 0xcc01dc5b510c1 0x192c01d403d803a 0x218201fc01d0066)) (q (w 0x20ac13e875d0ab2 0x3a46bd82cb16b2 0x7401f803310be 0x15444a403d807a) (w 0x35ec165882b0fc2 0x7411e885f01d2 0x74019803b007a 0x12dc2fe8c108077))) (q (q (w 0xf6114844b0656 0x4cc6338a170661 0x192c5768aa7007a 0xcc11480e90a4a) (w 0x109420c89e2807b 0x1560b78474807f 0xf401f817d0a59 0x1f8201ec03b0066)) (q (w 0x156424b89a31af6 0x1d840b587d6813f 0x192c04f88468167 0x27e0748033007a) (w 0x20ac5ac83070611 0x63c0618d7b0596 0x148404f82b91c0a 0x27e01d803301d2)))) (q (q (q (w 0xcc04f85b5108d 0x210402a87c081d3 0x35f202ac83b1096 0x291426b81e115f6) (w 0x169c11686df059a 0x30c21284190b72 0x16d458f817d0a5a 0x12ac6f340338066)) (q (w 0xcc07440c3893e 0xce01d803d013e 0x74419403b8c8e 0x27e2948032807b) (w 0x2f8a074c6450065 0x110425f89ed15ba 0x212c22c858307ce 0x20ec41f88411092))) (q (q (w 0x3a6074803b09ea 0x26cc6678add09b5 0x110423a86ed13d6 0x191c34040f387ce) (w 0x5d43a141338066 0x5e4473413b8f2a 0x4cc423417d8f6a 0x5bc3e040e981d2)) (q (w 0xf6c5a841339082 0x115a0ccc2730472 0x6645cc823d097e 0xf9c5c684410dda) (w 0x212400b884b00aa 0x20fc41d88451082 0xf41ab84f51686 0x18ec32280e90a4e))))) (q (q (q (q (w 0x4ca02ac8470066 0x15401e815b15f2 0xf601980e90a4e 0x112c31d840113c5) (w 0x20d202ac3570a56 0xf60198649007a 0x5e432280f310c9 0x13d43cf864710ba)) (q (w 0x216c42b88510066 0x7c2074c01d10c6 0x2182079cb590fc2 0x1ddc180881f00ee) (w 0x3cc26783db079e 0x217432280f510ca 0x21440748527171a 0x7427a885f10ae))) (q (q (w 0x346203bc03d0066 0x379c37f848b0126 0x18fc31b89d515ee 0xf401980770572) (w 0x1dc04f886080ef 0x135c166401d803a 0xc2c0038376813f 0xfc04f8afb05de)) (q (w 0x1ac4340852f074a 0x2ad406182b90076 0xf400e80770066 0x7c0438c788077) (w 0x259c11e8a45161a 0x79407e812b0262 0xec1ab8055179a 0x1dc00e8ab50c8a)))) (q (q (q (w 0xca00ec033007a 0x76050801d0c92 0x290a019c5670275 0xee17a82f7054e) (w 0x20ba01ec1e9188a 0x7fc388403f80ce 0x1de6e0882e80ab 0x8f204fc2690479)) (q (w 0x26f453c40a180ea 0x11842f28d3c8187 0x3ce028813e81d3 0x62a07ac9ab0a89) (w 0x4ae1b88dd704de 0x1de42681e900ed 0x233448088f91755 0x1dc4ef83d88277))) (q (q (w 0x2d4425b898b0dd6 0x24044be81570a9e 0x1de09d88cd109a 0x240433a83bb0ba9) (w 0x62e03b87dd119a 0xbd416985e90629 0x240401f81e9188a 0x21340c880770fba)) (q (w 0xfe3b3818b0ece 0x1dc3ee83bb0bad 0x24040f4882f119a 0x2eac45d418b909a) (w 0x1d44bd88ba8333 0x7a4417818b034f 0x1dc3ee803f1202 0xeec45d418b909a)))))) (q (q (q (q (q (w 0xbd20d3c075034e 0x257c1158adb055a 0xa346ac87110abe 0x19dc4fe826b0532) (w 0x21340c581a7047a 0x1dc3ee88cd1202 0x125436c403f807e 0x21340c8887e80ef)) (q (w 0x69e0848d8c8317 0x240210bc1ff0819 0x15211dc84d13fa 0xbd4169826b048e) (w 0x213448081e905e6 0x4ec2eb40558476 0x4ee3ee8055105e 0x78c2c3830b0415))) (q (q (w 0x1edc07e81588417 0x144018c368477 0x1bc44ac88dc8507 0x2ea40c5803f11d2) (w 0x219c09d8901109a 0x142c0ec428b8c52 0x62c01f88e9068e 0xa2c322890f0476)) (q (w 0x66209dc8cd0276 0x23e422b88cd0882 0x242c0c5803f11d2 0x66602a882f0276) (w 0x23342208b4f1175 0x62c01f88e91192 0x4ec4858055105e 0x1564808199097e)))) (q (q (q (w 0x1f743c88af30ecd 0x1540b7817f0302 0xfe01f88e90316 0x4fc02ac91701c5) (w 0x36c48b80908277 0x66603080888317 0x222031c10f00c5 0x3d211dc147019e)) (q (w 0x10dc20040f58882 0xa460e5858e8517 0x1f12166c4fb09b5 0xb1457e42e980d2) (w 0x79c15b81b2858b 0x15ea15bc2f305de 0x2654092430983d2 0x2ac46d0804c86ff))) (q (q (w 0x182c41a404d87f2 0x10c025842a874b 0xf264a18888875b 0xd121ecc2890bbd) (w 0x2c9c386873b133a 0xacc2ae4345917a 0x297c11e43db92be 0x1056137827b081b)) (q (w 0x2942212c027011d 0x9c5e144278a4a 0x116627d854088af 0x11860e581cf0545) (w 0x297a23ac21b0f7d 0x11042a2447784a6 0x124e013802488f7 0x127c27280ab091d))))) (q (q (q (q (w 0x10dc1e78bf2892b 0x33ec2774497886a 0x5843f644a189d6 0x2d9c16d82ee894b) (w 0x29bc0ed88f51afe 0x79c450880c89bf 0x25ac48544e589be 0x242a275c21b09be)) (q (w 0x1bdc15b82df1966 0x13ac6bf8b6713a6 0x137c0ed88f51142 0xbcc15bc1e709ca) (w 0xaac15b819489bf 0xadc17a88f509be 0xaae491836e832b 0x338c01883f90331))) (q (q (w 0xb4c05741998832 0x10dc01081c701ba 0x3741828948856f 0x71c56989cc89bf) (w 0x1396044802101ae 0x13441f7841d024a 0x134465880dc89d7 0x2732284c92d0452)) (q (w 0x154426689f7138a 0x28c28482c11a56 0x286408e86910152 0x2ac421b8c6f0236) (w 0x13442a842c188ba 0x134402d84e48a13 0x139622e8ab1086e 0x15440988a490595)))) (q (q (q (w 0x1174160812509ca 0x10dc2758c6e8263 0x12b426f42c188ba 0x11404480310752) (w 0x154420c8437080a 0xb040928c6f08ba 0x22226fc293051a 0x34d42e584ad056e)) (q (w 0xade20c81990a6a 0x1bd415b86930595 0xb042a8812509be 0x10dc63786470262) (w 0x4c6149828d08ba 0x15442898199155d 0x191c22e83eb09a2 0x6640ab81308333))) (q (q (w 0x2332098cc6f051a 0x71406b89cd12b6 0x10dc6f180890042 0x193c20e84cd08ba) (w 0x35e09884d10c96 0xecc12882cb00c1 0x117401384370112 0x27dc2aa88cc80c3)) (q (w 0x172c1d484ab142a 0x6662a88419080a 0x22407182511619 0x6646718031016a) (w 0x18413e864f0262 0x154420c84050c96 0x10dc323845d01ae 0x172c404406188ba))))))) (q (q (q (q (q (q (w 0x22426880310aa2 0x1174030804507de 0x2abc4db8a4880c3 0xfe426885510a26) (w 0x31bc22e806107d6 0x35e6a0887480c3 0x307a098c27b04c1 0xcd45f64199852a)) (q (w 0x9861fb82a4838b 0x33da152c4170b91 0xf7454942b7832e 0x4f2160c0d901ba) (w 0xac04443b38202 0x9bc13d856489bf 0x13ae147879889cb 0x1e143e8816701ad))) (q (q (w 0x26c42c940d7833a 0x107469a419d86e2 0x1486136823c8a17 0x1f42104c20918f5) (w 0x9ec0ce45298f02 0x22f4457886f115a 0x239a0cec0751172 0x2882295c5c71ac6)) (q (w 0x1692296c117020a 0x2b243d6452f8452 0x234447288eb115e 0x1d3a298ca2110ba) (w 0xa3411e440f881e 0x7e451f868e8a6b 0x14fe05481b48a73 0x21654c80851561)))) (q (q (q (w 0xea42a5c9610871 0x15762b8858a8aab 0x35f43d3835303c9 0x21bc17b830b0b5e) (w 0x24c45a45618322 0x22b42438cfe8ac7 0xccc12284f509f6 0xc042d787a703ca)) (q (w 0x159e0c8886f098a 0xbd42b0857318d5 0x1dfc57d82ef1a16 0x22ac2b181f10ace) (w 0x192c15c88af117a 0x6a2b0c6450736 0x15c60258567950e 0x15c419880490acd))) (q (q (w 0xeec39245718572 0x15c41be801b0b07 0x23022b8c1f10c8a 0x16261be88e30b06) (w 0x1b3c23f84a71bcd 0x1a8c52988e31182 0xe6c15c818f0b12 0x14e417a45898c8a)) (q (w 0x2afc12482b912b6 0x162e6f380ab179a 0x231a2b8c5710b11 0x63e15c818f1866) (w 0xefc2bc85ed1455 0x55c4ba458983da 0x165e0118a448b27 0x15c43228589031d))))) (q (q (q (q (w 0x163a0c7c64b0ac2 0x15864b9857915aa 0x35d427486391799 0x101437f8acf0c02) (w 0x13a64b380030572 0x32c46be8ab50ca1 0xbd40f089670b42 0x17e46ba45718572)) (q (w 0x13a42c885710c02 0xbd40f6854b0872 0x15c62cb89670572 0x253c27481ed0ac1) (w 0x152c21c854d1666 0x35d42cb82b9086e 0x158c4b385710c8e 0x22aa274c18f0322))) (q (q (w 0xc541aa86510cea 0x1fcc5ce82db1b06 0x379c2ac85731016 0x27140fc88b315ee) (w 0xd122b0c1910572 0xdb46ba86bd0aa6 0xccc31c825713ca 0x21bc15c8b9d0442)) (q (w 0xd1630382f70322 0x202c4ae84bd1155 0x13a43f982b9138a 0x2f1412b89e48ac7) (w 0x360c1a285630446 0x8f413d856105be 0xae40fc88b5138a 0x63c45c88b309d2)))) (q (q (q (w 0xae4177819110de 0x35f44e7418f948a 0xae455f82490a72 0x35d2111c2db03f2) (w 0x92615c86010c72 0x15cc6be82771571 0x88c02484390492 0xbd417781f905b6)) (q (w 0x283212bc2b9173a 0x29bc1bb89ef0ae6 0x7e416f8d7d0bee 0xe8c17a8223022a) (w 0x6e42c586391312 0x95c15c82ef0ad2 0xddc2b98c3084ef 0x2f346d98bc5022a))) (q (q (w 0x162c16f8d7d04ee 0x7e412b85690372 0x9de15c82f505de 0xe445e688a30365) (w 0xbbc13b8acf0492 0x92612b82b905ea 0x6d40dc8391159d 0x13a4124818e84af)) (q (w 0xbd41118bcc831f 0x8fa111c2b905de 0x11f456b423f852a 0x13a124cceb08ba) (w 0x380437f404f8ada 0x176a13bcc3b090e 0xc3c1c04345859e 0x57c3a74377853e)))))) (q (q (q (q (q (w 0xce01987a10f8a 0x2e8a0afc1a106ed 0x1461c40f981f2 0x82e150820a86ef) (w 0xdea1c8c19f084d 0x27e449c437b800a 0x13a60018d28884f 0xd0a2b0c50114f9)) (q (w 0x68c0304343873a 0x68e23b852e80c3 0xd0a092c1d50249 0x3c13041d58742) (w 0x3a622d80e884c3 0x1a1a1c4cd1585 0x11ea22dc30f061a 0xd446be44779352))) (q (q (w 0x45c48f452f86aa 0x33a410185808ac7 0x12ea2b8c3bf12ee 0x10d22bcc3bb1a86) (w 0x1eb22c0c91b17fe 0x3946f9458981d6 0x15722c5c4e109b6 0x105c1ff43d187a2)) (q (w 0x474020814687ff 0x9540a0411d8246 0x3740d0803484ab 0x80c60f40df81be) (w 0x119411e41a196ee 0x22b407888568abb 0x3c46b6459b8f96 0x16966f0822e8b43)))) (q (q (q (w 0x169e24582bd0c09 0x237a2d9c1f71659 0x1b8c2d045b59a26 0x56c0a185da8b73) (w 0x171e25386168b7b 0x1f143ed82890e85 0x175649a840a8b93 0x76c30a81ff173d)) (q (w 0x176627d88bc8baf 0x21a22f2c47916f5 0x17a64ff879f068e 0x22b208ec11d0281) (w 0xa5427545d98bb2 0x168c02785a8852b 0x44408687ea809f 0x168e13d823c89d7))) (q (q (w 0x125a2fcc3fd0d85 0x10fc704460b922e 0x1db221fc5410a8a 0x8c44b545458602) (w 0xa4c64c4231973a 0x191c06b460d851a 0x32d406c46158c92 0x23a052c0a5064a)) (q (w 0x2d460a80db122e 0x176c67087c90faa 0x1854323802f0c1a 0x57a30ac64902b6) (w 0x342c3ee415f9b4a 0x18340e4826b1a5a 0x18346708101181e 0xbc30a8ce1014a))))) (q (q (q (q (w 0x56c306815f0bb6 0x7e402a8140814b 0x33841358101016a 0xbc04787c90faa) (w 0x176c05280558c1a 0x3362052c15b02be 0x2c01781c900aa 0x102a02ac60d19c2)) (q (w 0x40405a839109a2 0x7243e487d506ca 0x1834670815f005e 0x18540ad80a500aa) (w 0x29613987dc80ab 0x143e4864f02ba 0x183402a8ce10c2b 0x5cc0ee80a48c2f))) (q (q (w 0x18343e486170fa2 0xd340b940a580aa 0x1f020eec7d101ae 0x18341358b1903b6) (w 0x774327815d069e 0x2960e580a483bb 0x6441c083030625 0x2844363861501ae)) (q (w 0x2940ad87d719d2 0xacc3ee40a583ba 0xc4e052860d0607 0xcac13182f50f81) (w 0x2960ee80a50626 0x356a0eec3030655 0x296052815d02e6 0x5ce1c0830d192d)))) (q (q (q (w 0x5cc1a4834b1931 0x32620afc29702be 0x11e46c5417388ca 0x1f32189c50116c2) (w 0x2321a5c551099a 0xb6c63b434d8a16 0xd320b9c17305aa 0xd3622e8c6f08ca)) (q (w 0x142c02e80530805 0x118c508840280a7 0x297c1a68053011a 0x2abc12487cc80a7) (w 0x118c3e487d508d2 0x3940a987dc80bb 0x1f3c280846583e6 0x191c3ef834700ba))) (q (q (w 0x1f143ea846d0fb6 0x297c3ec87cb02be 0x11963ea84648a17 0x1404232864b0fb5) (w 0x297c3e787d9068e 0x1f2c0af87c50e52 0x32a450886c68c2b 0x14c28584250c2a)) (q (w 0x176c1a6879502e6 0x14e0ad80a502be 0x15605281cb00a9 0xdb20b9c50108c9) (w 0x1cdc35e8a1d0772 0x13d41a5434d8e76 0x57c3e2834d0c66 0x5cc3e7805d0fbe))))))))) (q (q (q (q (q (q (q (q (w 0x1f2c3ed87d90586 0x57c3e287df068e 0x1744b781dc80bb 0x9bc323831704ba) (w 0x1f24030860d0532 0xf1c3e0405d8faa 0x337c37f417384c6 0x4543ee86c70c02)) (q (w 0x1f7c18987cf022e 0x1f6c0b983310fb2 0x1f543e480610f96 0xd4417182d50666) (w 0x17469182990c1a 0x57c3ca85db00a6 0x14e02a815b014a 0xcac36383db1b2d))) (q (q (w 0x2dc461082990c1a 0xc5c12e896f14be 0x1b1c64e87c080bb 0x112c181832d0202) (w 0x18602980551632 0x16412d89930295 0x1843068c990436 0x15458c805d02b6)) (q (w 0x2d41d9405d80a6 0xb9c30887dc80c3 0x57c18287c082bf 0x57e58c80b90606) (w 0x1b1c0b9c02717a1 0x57c3068c991b66 0x14c58c805d0896 0x14e0ad80a500aa)))) (q (q (q (w 0xaec24585831a35 0x2d4c24f881a80ab 0x172c5a9405d8776 0x2a1c21b8455122e) (w 0x1f243ea87d70776 0x132c48887d6814b 0x74557850f0a1a 0x1f343e487d5014a)) (q (w 0x36a0afc7dd014b 0x147a0eec0e105ba 0x96e29387af0f4a 0xb763d3833910dd) (w 0x21b2173c213116d 0x1d2a181c7a502c2 0x1d62189c83502d6 0x20fa1a5c87302d6))) (q (q (w 0x198c2ef43b39482 0xf1e22283d88773 0xf663ce81910f41 0x2a0c00e43db8602) (w 0x112e0028cd0884b 0x1d2a1edc3db0ed5 0x1d4c1538761138a 0x33f411e86e90cce)) (q (w 0x14042b080eb0426 0x119615d89c488ab 0x228a285c2af1389 0x2664252451f8ab2) (w 0x132425b44a58672 0x341c25d452788fe 0x2f1c20945df876a 0x28a418f8d6f00e6))))) (q (q (q (q (w 0x1eb2039c213127e 0x1cf418f441382e2 0x184655881588c1b 0x2f9230ac3490ce5) (w 0x5ac3ed43498692 0x1f0230bc87d0eca 0x341c1d443138626 0xb840a14625904e)) (q (w 0x2c02880bd05c3 0x18a607884e0817b 0x35fa1a5c34b0f9d 0x15ac17982f5040e) (w 0xc161828a668c5b 0x88a318c0031885 0xae4567820f0156 0x1f540b087ae8c67))) (q (q (w 0x149c01f463790ee 0x11a423183a90a4f 0x5742ed803313c2 0x72234c1910c6e) (w 0x2abc2e5803f086a 0x12dc4f085510c6e 0x56c0ae84cd08d2 0x2fa2e5c1910bb6)) (q (w 0xf4c67183b506ee 0x191c24f85cb075e 0x19d42668551096e 0x5742ed815b08d2) (w 0x172e3d4849f8322 0x18de65f84871a5d 0x18ee137827b013d 0x1ec40ac849f0255)))) (q (q (q (w 0x18fe35b879d0f52 0x27f411e81590b61 0x1ec2320c04b0092 0x1ec232dc79d13fa) (w 0x962320c79d0c82 0x172c3d9812b0e0a 0x2e543d585530ab2 0x1edc3d88a8302b2)) (q (w 0x1e743dc85d30f52 0x5646e345cb8c82 0x1ecc065820d063e 0x1e8c3cb893f00e6) (w 0xf6a039ca830f56 0xdb40ad82f70e2a 0x1ec403986b51bae 0x174c32887a90f6e))) (q (q (w 0x9ec320879d06ce 0x2cfa039c5cb047a 0x1ecc2d681bd069a 0x8f43db87b10196) (w 0x1cc023863b0cb6 0x19043dc87a30f2e 0x1e7427485b080e7 0x196a1edc0730f3e)) (q (w 0x1e7c1ed823d044e 0x72c550407380e6 0x1e744fe81f087b7 0x1cc32387ad0006) (w 0x1eac54187a88b63 0x2e542a9855f1ade 0x1e7431f81f10e0e 0x11c025822b0f66)))))) (q (q (q (q (q (w 0x1eb42e98003041a 0x16c62d880730c8e 0x32c31e8049065d 0x55c2ed45cb93ca) (w 0xd9c32c863d82b6 0x16c411e863f8f5a 0x1cc32387ad0882 0x17a45ce87b680e7)) (q (w 0x18f2320c3330b63 0x191c31f463d86ce 0x18fe039879d0c82 0x11043d686470b61) (w 0x1e7403983330c7e 0x1aec30f84768c7f 0xdce220837316f2 0x9bc1b982f71889))) (q (q (w 0x18f40f881e904d6 0x1e6c00186470f5a 0x1e742d8879d0c7e 0x1ce1ec80730666) (w 0x1e9c3d88bab0f51 0x17a2039c7af00e6 0x25521b9c333173a 0x13d465f86370092)) (q (w 0x1edc31e837303b2 0x192c3d6879d0f52 0x19343d086450f72 0x15da039c0730f6a) (w 0xdce0f5826b0bde 0x1e721ecc48b0f51 0xf661ec86050576 0x1ea223bc1ed0f39)))) (q (q (q (w 0x1bec23b857b0782 0xf663d8807307b2 0x345223bc1eb1335 0x81c6ac457b83da) (w 0x257425e42078aee 0x1e1c17945b18916 0x1bec07b8b510782 0x1ea43d885590b62)) (q (w 0xf6403985d30f3a 0x26040f683d68c6f 0xf5e1ec87a90f62 0x1bec0f885b10f51) (w 0x1ed432587ad07ae 0x1ce3ce80730c6e 0x29c2358a3f01b9 0x2dc23543d78156))) (q (q (w 0x56205bc3d7015e 0x25b21ecc1e718e2 0x1cc3db40f581ea 0x68e0d18d6480e7) (w 0x8f2235c5ad1501 0x316c2aa4637949e 0x11543a045558776 0xd6c00844558eb2)) (q (w 0xb4c5f8401186b2 0xd6e6b082f50b66 0x83a2d9c6e709b5 0x98c1ad463d855e) (w 0x147c52b812084c7 0xd5c4b5435b8ab2 0x68e11481a28c7f 0x272130c26104f1))))) (q (q (q (q (w 0x4e4071409d86d2 0xda616989c484f3 0x10e621c804b1861 0x19060f381e903e1) (w 0x42467f8a89131d 0x644645465b8996 0x64465281588cc7 0x326c12989e48ccb)) (q (w 0xabc4f4820317e2 0x7a40c88877195e 0xab45d34673938a 0x21dc10b89fd17e2) (w 0x271417e81e90322 0x64440b89e90ce6 0x21bc0ac82e8842f 0xa642f8874f086a))) (q (q (w 0x293c023804b1ab2 0x267c0f48d8904d6 0x64440b82170abe 0xab410d862c855b) (w 0x85c2af899f03d2 0x205c4fe8191102e 0xabc14a42178322 0x1a2214acd9d13d2)) (q (w 0x142c64d42ad83d2 0x27f41358247055a 0x85c0c8881703d2 0x131c6a1878a842f) (w 0x2c92123c7890efe 0x18ac3c88ac10966 0x1e2c26384cb0f12 0x191c3c942ad8c96)))) (q (q (q (w 0x2e02156c2ad05d3 0x2cfc1dc42fd890e 0x16b42228289069a 0x1af41b5812a888b) (w 0x1874317873b069a 0x1ae430c894486d7 0xd344c3850b8c5e 0x16b43ba836b16ae)) (q (w 0x157e3bb833b0f1a 0x1dac222873f00b6 0x16b43bb833b1502 0x241a222c78d07ce) (w 0x2bdc3018d7d0966 0x79459b8353069e 0xfc3ba80930572 0x6b401f45f18efa))) (q (q (w 0x275c5b0873108f2 0x1daa0d6c501068e 0x2a9c22281ad0be2 0x91c26387890efa) (w 0x193c3bc854f0a9a 0x191c3c9864b0f1e 0x196a0d6c2ad0f1a 0x18da222ccff090e)) (q (w 0x1dc40728a9114d6 0x2fdc1f183f31852 0x1e343c48955090e 0x1ddc19d803f0eee) (w 0x1df455384cb088a 0x193c3bc85470f12 0x1e4c325878f0b5a 0x1e0c156878d0c8e))))))) (q (q (q (q (q (q (w 0x379c2af4445835a 0x18bc303873f0eea 0x28a438b8731078e 0x107459185530b2a) (w 0xfc4aa848707c6 0x1e0c2228073068e 0x1e4c3c785ad035a 0x192c2a3854f0ef2)) (q (w 0x2a9c32786470a9a 0x1e3426387890efa 0x6b63c58247055a 0x91e3ba83d91a51) (w 0x12ec1de806b0efd 0x1dc41238773035a 0x1cfa123c1590216 0x1dd2123c24712fa))) (q (q (w 0x91e12380031a52 0x17400e850d1221 0x20b428082e880bb 0xa2462786b51366) (w 0x1cfc23c87830ed6 0x25f425b811101f6 0x91c3bb877902b2 0x91e0d6864b0f1e)) (q (w 0x1dc4156cb510f15 0x6b412384b70156 0x11fc4e0424782b2 0x15443c18ceb01e2) (w 0x18bc27a860705fa 0x192c3c785ad14fe 0x1e243be815b0f22 0x1cfc32387930676)))) (q (q (q (w 0x91c0d6876d02d6 0xc7217ec7790eee 0x16ac078862f155a 0x15642fc8cf30f06) (w 0x1e4c19d82fd0f1a 0x2d443b887770c8e 0x1de43b6882b0f16 0x1e440d6824702ba)) (q (w 0x9ec1b5836c85fb 0x2e5467987730b56 0x1e2c3bc878f0ab2 0x2dcc2a8436d8eea) (w 0x29fc31784f50c32 0x1ad41b6878d0b5a 0xbf4356893f143a 0x1e4c19d864b0f1e))) (q (q (w 0x2d443b887770c8e 0x56c3bc882b0f16 0xd3217ec791035a 0xdb43c685ad05ae) (w 0x1dc417e873b0d7a 0x1e2c3ba882b16a2 0xcec3c8864b0f1e 0x1ddc0d686470f26)) (q (w 0x15643c642d78ef2 0x80c2ee86a10b5a 0x1ae41358a1d04de 0xcec3ba812b03d2) (w 0x80e2be878f0ef2 0x1e4416b864b05d2 0x25543c142e98eee 0x1dfc370825907c6))))) (q (q (q (q (w 0x317c2a98a290f1a 0x7a44cf86b5195e 0x1e4c19d87750256 0x1ddc3bc82e90c8e) (w 0x192c3c7879105ae 0xed4557801c85d3 0x1dd40f489fb18be 0x192c3be87890406)) (q (w 0xba43bb879105ae 0x1e4c291805c8407 0x1df43c482e90406 0x1dfa02ec1ad0f22) (w 0x1743b98075169e 0x1e2c0d682470eda 0x80e0d68ac280bb 0x74216818f0ee9))) (q (q (w 0x80e3c8805d0406 0x284c3b881e709c9 0x28443ba827b047a 0xb5e137827b047a) (w 0x28a411e81291729 0x1c5c03a87750f16 0x9243c182d7150a 0x117467584630efe)) (q (w 0x1db43bc877d0f12 0x6b4101805d048e 0x1e4c325878f0b22 0x32743b841298c8e) (w 0x20ac15c82d79422 0x9bc13d803f047a 0x1dac1a3880f0eea 0x4a42a8815b033e)))) (q (q (q (w 0x1e3c02e87790b5a 0x80c32387930c96 0x8b412b4129835a 0x1e2c4f2882b16a2) (w 0x105440785ab007e 0x67c3b583470eea 0x1e3c02e877902b6 0x6b432387930c96)) (q (w 0x12da094c1290f1a 0x33ac174c03f08fe 0x1df43c481290aa2 0x1e0a094c203035a) (w 0xae456189ef0bca 0x1ad401f878b1366 0xd1c3c7841506e2 0xd3428542fd8f26))) (q (q (w 0xb5c11e434d86e2 0xae41a6826f04f6 0x1e342d6803f1056 0x1dac1a3877505fa) (w 0x10ec2a8815b033e 0x91c3b687790252 0x1e4c325878f00ba 0x4a60d682030c8e)) (q (w 0x2d442ac8cf30ee1 0xfc3c5878d1056 0x80e1a685ab0b5a 0x1df43c882ad03c9) (w 0x5ac10183330eea 0x80c4f9878f0512 0x4a439f828902d6 0x1db402e86470f26)))))) (q (q (q (q (q (w 0x1e3c0d68779048e 0x4a6327805d8c96 0x35120d6ccad007d 0x80e3c2815b02ae) (w 0x152c123c05b182d 0x30ec01f42ad88a6 0xbf63128ac285af 0x13ba16cc56f05b1)) (q (w 0x181401f436d8a22 0x746e68aae878f 0x11165a1803e882b 0xfa285c4a7166d) (w 0x18e459b444b8896 0x228c30088a51826 0x127c00d42bd857a 0x11a42a8449f906a))) (q (q (w 0x1f343e080a5099a 0x58403940a582b6 0x176c0ae80a508d3 0x80c3bc40a5893e) (w 0x9441278b7c8407 0x1d0c0b3873e8a47 0x5ec0b5876c8a97 0xcec18e417b8a96)) (q (w 0xcec18f454b81e2 0x157e4f2803e8a9f 0xfa243c487007d 0xacc01f42af855e) (w 0xad615a803e8567 0xfa2cac601007d 0x180c01f45dd8bfe 0x15662ac803e8bcb)))) (q (q (q (w 0xfa2f8c979007d 0x17dc01f45f98bfa 0x17f6307803e8bef 0xfa23fc47f007d) (w 0x123401f4485890a 0x122e245803e891b 0xfa15cc2b9007d 0x261401f42bb8576)) (q (w 0x1806541803e8bff 0xfa301cb23007d 0x2c0401f46059622 0x1876522803e8c1f) (w 0xfa316cae9007d 0x1afc01f462f964a 0x19ce498803e8cb7 0xfa33bc95b007d))) (q (q (w 0x229401f4681913a 0x12e625c803e8d0b 0xfa344c82b007d 0x2b0401f468d968e) (w 0x19e633c803e8d27 0xfa34bc827007d 0x30fc01f46a397ee 0x1ae661e803e8d63)) (q (w 0xfa35fcb65007d 0x304c01f46c3983a 0x1b3e659803e8d97 0xfa36ccc9f007d) (w 0x342c01f46db9aea 0x1bae581803e8dbf 0xfa377cac3007d 0x259c01f46f79b0e))))) (q (q (q (q (w 0x1c3657b803e8e07 0xfa388c96b007d 0x2a5401f44918922 0xe6e1cd803e8e27) (w 0xfa38acde7007d 0x36b401f471b985e 0xf561ea803e8e3f 0xfa391cdcb007d)) (q (w 0x2c2401f472596b6 0x83e107803e8e63 0xfa10ec21d007d 0x184c01f40cb8196) (w 0x1a7634e803e8c27 0xfa39acafb007d 0x1bf401f47379bb2 0x7ee0fd803e8dfb))) (q (q (w 0xfa39dc921007d 0x208c01f43cb8796 0x113e227803e8e7b 0xfa39fce0f007d) (w 0x1c8401f437d86fa 0x1d06451803e8e43 0xfa00ec01d007d 0x9cc01f40938126)) (q (w 0x120e241803e84e7 0xfa3a2c955007d 0x79401f4749973a 0x54e0a9803e83cb) (w 0xfa3a9cab5007d 0x287c01f47559222 0x1d9655f803e8eb3 0xfa3b3ccaf007d)))) (q (q (q (w 0x95c01f418f831e 0x88e111803e84af 0xfa13bc277007d 0x160c01f476b93a2) (w 0x165e2cb803e8b07 0xfa212c425007d 0x15401f42318462 0x169e2d3803e80ab)) (q (w 0xfa2ebc5d7007d 0x18fc01f45cb8b96 0x177e2ef803e8c7f 0xfa30ac615007d) (w 0x18f401f43498692 0x147e28f803e8c7b 0xfa2d8c5b1007d 0xd6c01f46258c4a))) (q (q (w 0xd0e1a1803e86b7 0xfa232c465007d 0x354c01f46338c66 0xa5614a803e8edf) (w 0xfa17ec2fd007d 0xaf401f4415882a 0xfe052803e857b 0x135c25983dd0049)) (q (w 0x18e42ca40a597f2 0xf6400b43dd8a5e 0x1b2c01c832e87b3 0xf646948c0c865f) (w 0x13ce24384f287b3 0x562365ca0b0fcd 0xa3400643d987b2 0x11c2c6428d8526)))))))) (q (q (q (q (q (q (w 0x21bc2b087a08b1b 0x11e42d0456190f6 0x1dce22089ec8ee3 0x31723bbc64f1069) (w 0x5a45044783873a 0x131c322846e8f0f 0xf5420b83a90dde 0x2d5442043d58e8a)) (q (w 0x21040b187c088df 0x1e263ce864f002e 0x12b61d184ad0581 0x1e2441a81611411) (w 0x9e42a847898f3a 0x56c06c427989a2 0x54409988348f17 0x2e40968d3902a3))) (q (q (w 0x23c02d82790f16 0x56c41c88450112 0xe040a842798f12 0x1e240ad8137025a) (w 0x38c49a883c826f 0x56c41c8845026e 0x33aa040c0810846 0x108c04084d11672)) (q (w 0x1e240ad8839108a 0x33ac2a68b388103 0x4de579813281c7 0x1e2c05c8d39106a) (w 0x9e4040808701c6 0x1e240ad8839108a 0x30640c581468103 0x2114186830f1a72)))) (q (q (q (w 0x3443c4815b1072 0x54605485e481c7 0x51c0ff82db06e9 0x33ac29289270122) (w 0x1e240ad8839108a 0x20406881370746 0x55c099418b906a 0x21140c584d104f3)) (q (w 0x62e41a815b1072 0x62c02d84d1026d 0x1e2441c8845106a 0x308c02c80e2826f) (w 0x38e0408789026e 0x56c06d812d029d 0x1542096c78901c6 0x2ec09c813799d6))) (q (q (w 0x20d4096813301b6 0x20e442280591846 0x38c040878902b6 0x4b612783608103) (w 0x9e20a7cd39010d 0x20e4422808919d6 0x56c06d80bb0102 0x20d20c5c78901c6)) (q (w 0x2040ee818b029e 0xc42040c15b01c6 0x153406e40e385b6 0x24ba0a7c15b011a) (w 0x179405587e7020e 0xdd426682e305aa 0x53c041824f0aa2 0xbc013812f01c6))))) (q (q (q (q (w 0x20401882cb02b6 0x21143c488390c9e 0x2ec06781368107 0x1422071c0310596) (w 0xc4165805b00fe 0x51c041813e80ff 0x211416580e300fe 0xc43c4815b1072)) (q (w 0x2c40aa40838102 0x306441a81330163 0xbc013878902b6 0x2c2071c0830102) (w 0x204013878902b6 0xc1c05489968163 0xea425586810bca 0x308c14d808d083e))) (q (q (w 0x1e240ad8839108a 0x37c25684d4825f 0x20e44228495025e 0x37e0ad8789027a) (w 0x149c1d4894b1669 0xbc01380df003a 0x2c4099883501c6 0x21143c48ba10106)) (q (w 0x37e41c80810062 0x16c02c8c230581 0x56c41c884501be 0x2c409988350f12) (w 0x34e41c040df8106 0x1e240ad80b9019a 0x1f46118380819b 0x33406f814700b2)))) (q (q (q (w 0x38c0588133106a 0x1e240ad80810106 0x1d2c327846e80fb 0x5c189408180fa) (w 0x1dda03ec07d0102 0x1dd400b87c102ce 0xa9c2f2408180fa 0x2043c388408107)) (q (w 0x2eca03ec07d0eea 0x20603e8835074a 0x12d421b847f023d 0x204a058c9491342) (w 0x7441e40cd80ce 0x211c058883c81bf 0x18ea058c839108a 0x6fc10c40e3841a))) (q (q (w 0x152c18f82590552 0x20435a893f1452 0x19c42ab80c5018e 0x438086950d4a) (w 0xcec41b87e50cba 0x4da000c0f1106a 0x3043ba89cd0a4e 0x212c06f883d0002)) (q (w 0x1bc038819f0c96 0x136403a892b0d16 0x1f0403e8839108a 0x2c441d8833002e) (w 0x15341238aa68003 0x1bbc1a1819f097a 0x6c24380690e96 0x5c3e08839108a)))))) (q (q (q (q (q (w 0x2c441d8001107e 0xa04071809c8003 0x2edc17f864b1096 0x19ec35586b51766) (w 0x210c41a80010cfa 0x19fc327883300fa 0x2062ac81a28003 0x20442485ad0699)) (q (w 0x20e42b882730666 0x4323884f00fa 0x212c32788350512 0x334269883b0c96) (w 0x27600b87c1108e 0x1a4a03cc45d00f1 0xaf42ef87e70782 0x16b4424855919e6))) (q (q (w 0x2c642588450b56 0x1d2c00b80790be9 0x10bc1394079813a 0x441c83a71336) (w 0x77c272409d8c96 0x1f41998411069a 0x212c3278835109e 0x30600086470c96)) (q (w 0xf044bb826f0481 0x3041398ce903d6 0x212c41c809d0aa6 0x2124427883d0162) (w 0x4323864b0102 0x642380791026 0x234203cc25b0c85 0x15fc448409d8b12)))) (q (q (q (w 0x1752058c009001e 0xf3c62940c18026 0x3360bf8412818b 0x80c0668d5710e9) (w 0x37e1b68344819b 0x38e35887410e45 0x212c3a586c10115 0x4be42284410886)) (q (w 0x19e424386470c05 0x4de24384bc8267 0x53e34084870c05 0x121c0a785191b1d) (w 0x4bc4f6414f908a 0xea441d8841083a 0x12fc33c813312ae 0x1bbc1db83bd0042))) (q (q (w 0xf8c08b83ab0d86 0x53c3a284ef026e 0x1f416b86b901c6 0x4be24388451072) (w 0x204a03dc48700f5 0xfc413b85f5149e 0xf3c25383a907d6 0x2a425e86ef0bca)) (q (w 0x1ec3f3869d021a 0x20e43a284ef0092 0x20a03dc487108a 0xd0459e831d0c0e) (w 0x20e427807d1066 0xf04409895f0dfd 0x6e454884bd0bea 0x20c34681170226))))) (q (q (q (q (w 0x2fcc3ce842501ca 0x4bc2438ba1138e 0x11ec37c866709ea 0x211403d8a8b1082) (w 0x1f425f883b1072 0x2a41ce8d8e8153 0x211403d84871096 0x1464041879c8153)) (q (w 0x121c0728d8f0a36 0x21042a086f90cce 0x1f441c88451516 0x1c8c03d84f5097e) (w 0x139c3914083908a 0x204a086c07b108a 0x2a443a585f516de 0x1a345a281b900d2))) (q (q (w 0x20c00b87c1021a 0x4bc243883b0152 0x20e4422860a8107 0x1ee377808300f6) (w 0x1faa041cd250249 0x2a3c44040a98a6e 0x15bc386410d8bd2 0x1e447d412f8ad2)) (q (w 0xe84199833b0672 0x6f203cc56d0ade 0x204447885ad06d6 0x267c11e86471abe) (w 0x1ffc2b6856b0ad2 0x326c42f80791126 0x4bc0e881d3039a 0x1a842d1864b11ea)))) (q (q (w 0x15a432588f511de 0x7440e981cd1936 0x1c344224079908a 0x7c2099c56f0ad2) (w 0x16cc35741378c62 0x22cc18d84fb07ce 0x316c153847911aa 0x1fdc3b586cd0dee)) (q (w 0x8f46af88f10426 0x1e4470856d0ade 0x326c099885f0676 0x74c0e881cd1022) (w 0x1338ad2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15100985501),(3,1026919682631073927),(6,1026919682631073931),(8,8412584596254762442899),(10,657604719695413264),(11,1491103),(13,214),(14,121510666363086),(22,7969898751338826858631),(25,864778000343892001),(28,7158178969948368552070),(29,458093129016449870434077507610),(30,571983612962746249051568865306),(31,105563720744993),(38,986402681496109195),(39,1058470170803470504),(41,6899870500373311791134),(42,1053960524197716115),(46,1013428126544494616),(48,56826413324833400894414988),(49,1058448728715944075),(50,72846303865309204849311775),(57,1277980),(59,3689749680743579713554),(60,15369773248),(61,14698602678),(62,1490977),(63,4624946521289065194346043797512329),(64,9298240006268302876847),(65,1049464069583921324),(66,7637740264971633303691),(73,127006143864967),(75,15100797085),(78,8265123215508995792923),(79,11812552750),(80,11677589535),(82,67707852753737702987464839),(84,58034195383254618657792033),(88,8265019652512937033761),(89,1035914785378017313),(91,41875063343124737692696056433512489107),(94,4462655047742850250367179798225035),(95,65289816399338940839116936),(96,564565645203929936007949082760),(97,986395533261389980),(98,127008157278374),(100,309519165923708233881460408337),(101,129208120066218),(102,1008911880117485601),(105,1085496717511073962),(107,1008911880251703329),(111,76472638710391065552306209),(113,8412733231538294440118),(116,72846451650959024357851345),(118,123615100291544634567647238),(119,8634058125025498710151),(121,66496823744058005491163275),(122,279803768576604373966018437152),(123,8634098644228005576842),(124,87421711704209),(134,9298023806543120015419),(142,4462669911486872350414054800654482),(143,8412728724089973891266),(146,1026919682832433320),(147,309514329630138465305336471574),(148,123709487775768),(149,96722588789153246367678496),(150,9298023808194401697969),(151,15369461943),(152,11142342363015744405542),(153,138553834602670),(154,102815008792729),(155,8634112156677229109345),(157,310372248648528833011484091986929035346056),(165,9298240007368015610001),(166,11585037195888675905562),(168,134154512720019),(169,8412562077157583814810),(174,864778000343957537),(175,123709890478110),(185,53199119357155449502834823),(187,534850550051491076043279827078),(189,711652313672458273),(190,8855446047466539458593),(194,87421711687819),(195,113261911859231),(198,12953313433),(199,12550856782),(200,1581239),(202,1080966727188471920),(204,1085494515534741673),(206,343044507239979073989135101595323317092383),(208,1040455770481967273),(211,68916852234211894783967389),(214,129208120033446),(215,69823878811473873018044573),(216,8633859946850014077069),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(221,32341200937675475013468207),(222,2170381255323172849328379369218082),(224,14905419600110310195234),(225,72544072590559982507868294),(226,1012669107979486760398422941730),(227,873797843311214726),(234,118210990121095),(236,4612122918173140287520),(238,972877036053012616),(242,7158183480145871085702),(247,72544072590553387317395590),(248,126456119214177),(249,309519165923766794971609792538),(250,264948790484262719457119920175),(253,120410952949899),(259,1080990919330046118),(260,576942930050458453642165977135),(261,8892371075658583056529),(263,1017933376915914898),(264,896306371543924372040243961903),(266,13355924648406880313355),(267,127005874454574),(270,126037084298715869127082010),(271,9298023790048297885727),(273,12550856858),(279,837765199746654346),(280,8633923006042635354284),(281,1053944578930204810),(282,1053944579064422538),(283,1040455771018895529),(284,1044962121572802695),(285,4462667441651496664702395689869452),(286,1425454),(287,132506654728361),(289,8043618173089700003978),(290,436899745752383513),(292,38884543823237938542435237913033195665),(293,117661569777711),(294,1053939631262097546),(298,5111711971772808855189187672096916),(299,6899906536317224304774),(303,1035951072483721249),(304,71032804635591001771557038),(305,564559297568690279199458607242),(306,1085468127255675049),(313,7158183480145334214790),(315,1053962723757801639),(318,76171182131329593450250374),(319,950361788171845811),(321,8486470661088258408595),(322,8265069192108837552161),(323,117269494144196338226946082),(325,8043717277023668322442),(326,8412526042863006523531),(328,131957033337013),(330,8892371100398601560239),(334,7600923336367873310753),(338,923349534779777160),(340,168228769128466),(341,19647258430245742634549270),(342,7637875372410832879761),(343,12282405043),(345,12550840499),(346,12148170899),(347,7969898749689559416977),(348,12550856883),(349,12282388627),(350,15168135315),(351,837769598330101906),(353,8855491084563197567006),(354,309519165923793816569373777949),(355,240188176272882659873069162527),(356,1062978718233125037),(357,8412728729037172129949),(358,12765709902292852555850),(359,1139531116342124698),(360,128150416794022560659816468),(363,124259512541362),(364,134702188298408),(366,7600923335263932358715),(368,66497598520821549844570252),(371,8634004010904221769771),(372,14497276117),(380,8892357580805304238225),(382,71032915325062643820626114),(385,878307490922766367),(386,6752323570481717518472),(388,1040455772025577647),(396,8855419053355559501905),(400,102816485294234),(407,7158183480145334190214),(414,11585361481450796834863),(415,10671595659),(417,123709756727449),(420,106115422920874),(421,8043645194136902647841),(422,37783101313542317979074592),(429,8671010166016662798491),(433,96218878451851),(436,1040433231030558895),(441,1085494518957334663),(443,1035948325248549011),(445,1035930730914758803),(446,9298001286895045263494),(447,72846451628423431014703272),(456,8301958157414907936913),(458,1058466873409249419),(459,195),(461,2064579),(466,105565331324985),(470,8707854109071897878667),(473,981886985562218523),(476,34156139261156903793131568),(481,963883583378350214),(482,1035941177416278150),(483,15168323762),(484,1769667),(485,124259512279187),(488,131957033328807),(490,626466576767674251924039385282),(491,41875063390167970674937485485369663635),(492,12550791327),(493,1080969475833340048),(494,1139514622124376232),(495,15033966688),(498,12987485162342346924063),(511,1053962173599563979),(512,981897982156300426),(513,1053955576194228362),(514,1053962173263995018),(515,1053962173398212746),(517,7969714102104837218440),(518,129205167063086),(519,927847086018789407),(522,70428341721281187605496002),(530,995413728974946458),(531,1053963273782313099),(532,100949475383920686996774982),(536,13960339651),(537,626456299680560257235109888134),(540,1053962173465280683),(543,8276094665860160089353458796740640),(546,71335294367430789385797826),(549,126458267287699),(551,8412728725739241332930),(554,539789010548616072404778049552),(555,7674534665130150518817),(556,12987070831177367224352),(557,8412584594056007590023),(560,1080969475833340078),(562,127005875363987),(563,8892357587952331268290),(564,85766269313055),(565,37783101309053012942479389),(569,1080987069898670224),(570,106115422871725),(571,1080990919329964167),(573,12987016787981637378080),(575,14430150867),(576,8412728725739107090579),(577,1053963273782337742),(578,14295916691),(579,14698602707),(581,14430134419),(582,14698569875),(583,981902380739747986),(584,9298212958279105437865),(585,891803995953307783),(587,1026942225639669967),(588,1139531114798727325),(589,1026940026280861894),(591,864778000343236641),(592,66499000698567076326113426),(594,19647221536763092773609498),(599,6863017556719449718930),(600,58035339135439730027274273),(604,129758144553162),(623,7674750846158937096327),(626,91267048939569),(628,102816619421835),(629,8080538682834816122944),(633,8634062633025789968522),(639,9298240006267967594703),(642,123314123386407213708361757),(645,138554908549309),(651,66196547657538609962229900),(655,129208119681171),(656,11409866798),(657,544757696995631995089851752600),(659,14430150809),(660,9298167939323516395550),(661,1080987069696835665),(662,9298167922280885215325),(663,1139535512979595432),(664,5111746643766496111482519551737903),(665,55616786528941771397922950),(666,97318390079534),(668,68915671633577930871070874),(669,1080990366688133217),(670,1085496717980950733),(671,7158142938951252525190),(674,711652308370792478),(679,11585118263981107396634),(682,8523364152535823220930),(683,2900067),(684,15772475619),(685,8375664079363223412871),(686,102815948218414),(687,129758144553130),(688,4746593936584871744530098501935146),(689,986391134678147211),(690,11812519982),(691,15503843530),(696,1080990918054895751),(700,1040456872678293711),(701,1080990919330029703),(703,58034269170230913495998497),(704,8744783628215493673154),(705,127008023109779),(709,856711332602670283501880361034),(710,8117414163180929843339),(711,131957033337000),(713,1008911880385855521),(714,16376414386),(715,109413957820551),(717,8043708259925788049435),(720,104576031409769848825667615),(722,56221766037669437796352171),(723,124259243876499),(727,4612122915974116999197),(728,127008022913171),(730,9298212975317508284491),(731,1026942225505468625),(732,126034464707929516676702239),(733,13429788193594314162220),(734,554663635604325655665584472097),(739,138554908549300),(740,8855301933380122583070),(741,9335110974215608942731),(742,129361814499863264477052954),(743,1135039063399415980),(744,1135039063399170220),(747,1058448729051619497),(748,9298140911124588765262),(749,1008911880251736097),(750,16376414418),(751,129208120172745),(754,16376283314),(755,932341339932147846),(756,1135009371148263485),(757,1085496716705521803),(760,873801144060690566),(763,16443531475),(764,15235440819),(765,16443400371),(766,16980549845),(767,15168364757),(768,120410953302170),(769,138553633439954),(770,8670843515787550220422),(772,16980426848),(774,37783211921946417352228890),(775,1058448729051447435),(776,114363102126219),(777,138553633202354),(778,106115422920858),(779,8855301933380123099169),(782,12550856870),(784,27808651491859996669722653),(786,8671010171516301705410),(787,124523528821360612035919904),(788,12765556771658043711519),(790,1139526168338645098),(791,9298217486070941647058),(792,1053944579668435079),(793,1017933376915988663),(794,927847086018789423),(795,1053944578527281198),(797,93466072195121),(798,8338910223695510675602),(799,1139513522344247453),(800,100617059360865),(809,14351864145614343323654),(810,1035945575932575878),(811,14499438098204019736582),(812,4169401053807041175584),(813,139103389278421),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,927842139155988527),(818,842273746303631424),(819,3547451),(820,37782916774058281973399612),(821,4612122918173140279328),(822,1040449725382910154),(823,1765424249612419078),(825,129208187412678),(826,123709488152729),(827,12349530259),(828,15168381141),(829,3383583),(832,15168413909),(833,14647165183078376472610),(834,15168348338),(835,3187043),(836,14497276051),(839,1026919682631098536),(840,564566551012904980684949651611),(841,8855495628301912309958),(843,129208120189141),(844,19647258394225192691089440),(845,120410416423051),(849,120960977182867),(851,1040455772629491847),(852,1855536378965262368),(853,3416379),(857,80273610948675),(860,124259512541365),(862,3547457),(863,9298240006268303016138),(864,8892357563211104788625),(866,14942313105852063088706),(867,711649014735487006),(868,15052993570294320398402),(869,118207299010694),(870,1876178),(871,134153036587155),(873,3481935),(874,3514703),(876,138553633218738),(877,1135031363462176951),(878,126453636219014),(879,138553633177778),(880,13356005721448725102666),(881,3416411),(883,3514715),(885,8671014676764995207368),(887,14698610903),(888,4612122917623384465440),(890,129206576603275),(891,134155586986199),(893,702641815480746012),(894,8670996659068286460098),(895,15705358563),(897,12550865079),(898,2974017),(899,3416427),(900,8855364983771751915550),(902,134155586724023),(904,103366643867818),(905,139103388999858),(906,134154512982199),(908,1080977170870698031),(909,1017928976990388370),(910,32342381650910976496189482),(911,120410953048203),(912,626466575550026991478968123531),(913,125359024169114),(914,139103389049013),(915,9298140877039728304144),(916,123705662341150),(917,1008925627771396248),(918,8043694749126906568850),(919,69823509818040105039192202),(920,139103389016245),(921,94904624852840169098043423),(922,12282405017),(923,129208120066221),(924,878307482668359705),(925,124259243843731),(926,8892389096102862864518),(927,138553633235127),(928,15167873171),(930,120960977658058),(931,132503433502889),(932,103366643867787),(937,1139539910891856045),(938,69823878784449526474899660),(939,279806791223248854758038175773),(940,13087752374),(941,126453501517871),(942,1135036313881665675),(943,981871590654828571),(946,102816619511962),(947,129208187412646),(949,1876146),(951,12282282131),(952,104579868404599722252656671),(953,34155733468823776722993184),(957,8080642278820653785222),(960,9298140884736309698590),(961,123159866613912),(972,1026919683100868776),(990,1035930730914758790),(1008,127008090284233),(1009,109962371203209),(1011,100065357152390),(1013,864771402066083904),(1015,132502896590993),(1017,927821796849270862),(1019,117659825176744),(1022,1008886590141939808),(1027,8633918497494601515146),(1032,1135006073687965820),(1042,1720409),(1044,131957033476273),(1098,927843788423381039),(1121,8043708243427744768027),(1122,1085496714557874315),(1145,42041460236456695129922967692427534473),(1161,14698143883),(1162,12322934001327489499206),(1163,1026942225639678146),(1164,12282380345),(1166,123709488226505),(1170,126458870825049),(1173,10551947470165694996502),(1177,128106997817542),(1178,8412692696941886718105),(1179,3383599),(1181,1035947773545144347),(1182,29319698112917294823981078),(1183,3383611),(1184,7969952822572371615880),(1185,14497276099),(1187,981886983818403975),(1189,8412670175645416308881),(1190,1058466873409683663),(1192,8855477612254001168582),(1193,7453326872378002735243),(1199,129205167055014),(1201,1044962121573015718),(1202,127008761258150),(1204,13893156945),(1206,11806425149669892284448),(1208,68916594069877302637379729),(1209,1040440377856114857),(1210,1008911880251637793),(1213,123708951281809),(1214,15100797073),(1216,127008023134343),(1219,11806479192865622130736),(1220,138554908508345),(1222,1080990919330308294),(1224,14430118089),(1229,1080990919329964198),(1231,1044962122311065775),(1234,1139513522008596634),(1235,7674768860558251925640),(1236,3514721),(1238,1085481321395085451),(1239,29319845686869884500394006),(1241,3383643),(1245,1134987379708313724),(1246,878304192523108507),(1247,14765744323),(1249,96768768712843),(1250,127005875388591),(1251,9335079443522806939842),(1253,14315123807345938333762),(1261,873798942822842502),(1262,8855279415932480438384),(1264,1761475),(1267,120407261962387),(1269,3383631),(1272,127008023118031),(1276,990912328639307915),(1278,127005875364010),(1280,1035913680564756539),(1282,76472675437228434505547921),(1283,15503745190),(1284,1490974),(1285,968374534997622918),(1290,118211795427475),(1292,981871590655615111),(1294,3481969),(1296,1135030266030686301),(1300,3383659),(1301,127007553347719),(1302,1026940026482221263),(1303,11745411121),(1304,6494024117452704669832),(1305,34156139382775536758947882),(1306,118211460325511),(1308,1080990919330291919),(1309,981886983952621703),(1310,65289669010057027776749704),(1316,7674750846159474008204),(1317,37783101309053563100954672),(1318,8265127720761850642528),(1319,1053944579131490442),(1320,66498483964537087903039633),(1321,8892357580805304344770),(1322,9298212957725321977899),(1323,129207784136843),(1325,1139543212648317098),(1326,321263112565330333312722423503567937839244),(1328,8634085138376321482785),(1329,927843789497942074),(1330,1008893187614048303),(1331,6789217058629136621704),(1332,3481963),(1333,32644945066126123295170586),(1334,8080601732130087682126),(1335,12685009069),(1336,11745444009),(1340,14698438810),(1341,1058466323049865370),(1347,127008023109834),(1349,68917073748282960992985282),(1352,118211594215559),(1355,936862535503896711),(1358,1013430326775767194),(1359,14698143891),(1361,123709488275654),(1363,8412728726839155589314),(1364,118211594543239),(1365,105565532823704),(1368,114363102093451),(1369,129204361674891),(1371,1695939),(1374,1035928531555958918),(1381,14430126281),(1382,120410617782426),(1384,7969817691493806317713),(1388,11806479192865420607517),(1392,32342381650910976496230442),(1393,134702725243050),(1394,127008023134415),(1395,12765709902292852490266),(1397,1013413832088191132),(1401,10671562897),(1404,102815075917981),(1406,104576695564619044209549341),(1407,8264983604474263158880),(1410,1085494518957400233),(1411,1585320400450560032),(1415,1589839395724034140),(1417,864770298594459679),(1418,10671570977),(1420,6973711525362110013470),(1421,34156139369260889183813712),(1424,109413756493959),(1429,1134986279256711215),(1433,118761685901447),(1435,138554908508349),(1445,981901830581215370),(1446,1302555),(1447,127008090284239),(1448,127008090284167),(1454,123709488251033),(1455,702640712008982556),(1457,9298240006267967611082),(1462,15100797081),(1463,132502896558225),(1467,1044962122311000233),(1468,34155991687204313848217632),(1470,544757697290793403921059741836),(1471,8265123235304366096417),(1475,127005875314841),(1480,72846525446946367144100034),(1482,1080990919330029743),(1483,1058470170803527819),(1485,8634058125027915120778),(1488,8412710713539151020189),(1490,8560329705972183711912),(1493,127008895590607),(1494,1085496717980852429),(1496,131957033410728),(1497,11806479192865622130720),(1498,990912328638898323),(1499,11806479192865622065184),(1500,1589821252104241226),(1501,1302561),(1509,8412701699742960730266),(1512,6494033124652764766344),(1515,972878136168677529),(1516,129207314809039),(1517,1044962122311327951),(1518,8670987639222433071242),(1521,29319845736440270149992480),(1524,1026919682631073959),(1526,123616834470152191827386402),(1528,1026919682966642856),(1529,1026942225639629000),(1530,15828238769223822409760),(1533,1040449725315375251),(1537,8892371093253319475216),(1539,13893189814),(1541,111232981829703800906448928),(1543,1058448728716075162),(1544,71032730812578761746538634),(1549,8117414157133615882380),(1554,139098825031710),(1555,711654512695975969),(1557,19647258443765338347929626),(1558,19647221500734295821754394),(1561,125358755668103),(1563,1035946125889749126),(1570,127005942538415),(1572,873794544776331398),(1573,8523413684433464967302),(1575,11806208973588706598929),(1576,118211795869831),(1580,129206173646957),(1584,15638126793),(1585,1008919575893114927),(1587,76171182131347188388020378),(1590,7637780809464249835658),(1591,123708951314577),(1593,129207784546474),(1594,1080977169931173935),(1596,113260302041135),(1599,10671595665),(1600,7600896314770914394139),(1601,12987070831177165439005),(1602,1085496717980573866),(1604,113261375897744),(1605,927847086958313519),(1612,810742502202261534),(1613,864790096045736000),(1614,100617260753031),(1616,12416573609),(1619,102816082665626),(1624,102816753819818),(1626,101716571013289),(1627,995415378779332754),(1628,837765749569536138),(1629,1139539913509134509),(1632,100617126535303),(1633,1008925627704213656),(1636,101717107974310),(1637,927843787483856943),(1639,12322906976431257542726),(1643,1053921484756082735),(1646,1139513522210095274),(1647,127005338452103),(1652,127005405601927),(1653,8412728724089973784721),(1654,123159664853081),(1655,9298167906338033598497),(1656,990912328102027403),(1658,8892141388778314014750),(1660,8855491099955487432747),(1663,990912328639144093),(1665,13355929156955920621615),(1668,711652310518538270),(1670,72544072590563283458965672),(1671,594282251772298576948570202283),(1672,1080981022584717456),(1675,65894353330339971014918343),(1680,129208119705630),(1681,15771877406),(1684,102816619421830),(1686,70730536080009972552138919),(1689,1080977172481187921),(1691,8855301930079440609313),(1694,8707921672962785788108),(1699,8154384211972057038987),(1701,8412539555311223431340),(1706,70730646931632093517660294),(1708,1080990919329906854),(1711,8707921672960638042284),(1716,1058472370632253579),(1719,13355924648408021327914),(1721,68915893012529460567990440),(1725,68917073748281861346967709),(1726,124806650757288),(1727,8412557571359201657000),(1730,65893947393870761792094364),(1735,1026942225505468620),(1738,132501755133982),(1739,9298240006267967250602),(1747,1040437628540108969),(1748,127004197077022),(1749,8375664084311025746090),(1759,837748700830187567),(1761,1053944579600277547),(1767,129205167055017),(1769,138554908549305),(1770,1008919576832639023),(1771,11806425149670160719904),(1777,594274090083935937877033230476),(1793,126457662005279),(1796,123315045737123898500644930),(1798,8486470663288825249975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576697 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74c3b5827f0d99 0x4cc4cf8844829f 0x19142b5856911de 0x22cc21488d48267) (w 0x1fdc36a8bdb0dee 0x75c1d581310d3e 0x15bc2b485770aea 0x326c03c88e10ad6)) (q (w 0x23d40e881d3039a 0x23c410988ef0266 0x217c2b685691abe 0x23ba03cc1d1047a) (w 0x15a40a78079133e 0x1e6422812f0ad6 0x1e603c81911089 0x4be4de8513137d))) (q (q (w 0x30aa099c57f0ff9 0x2ee42a1414f81ca 0x114024813e82ab 0x62e03c897082ff) (w 0x2142079c19701e5 0x176a086c10d0bd2 0xea20bfc15b02fe 0x62c1f780451492)) (q (w 0x9f20c5c0791296 0x213a0d1c6470c96 0x210441f8833024e 0x1792093c7c100fa) (w 0x351c0a141bf966e 0x1e41d4405780ae 0x74603c8934839b 0x271a0e9c0790b6d)))) (q (q (q (w 0x1e408f420380f2 0x86603c8aa6823f 0x119a120c07912a1 0x1e424d424780f2) (w 0x96e03c862e84b3 0x1a006c0790019 0x1e448b400780f2 0x9fe03c8ba084f3)) (q (w 0x30ca140c0790d25 0x1e45d542c180f2 0xc3e03c8bca860f 0x28b2188c0790f31) (w 0x1e4675431380f2 0xd0603c8a528637 0x35fa1a2c07917e5 0x1e46b9436180f2))) (q (q (w 0xdb603c8d8e86d7 0x1a421bac0790e45 0x1e4347438180f2 0xe9e03c86fc8743) (w 0x12021d4c079089d 0x1e40a943bd80f2 0xf3e03c86c082a7 0x35ea1f7c0790ea9)) (q (w 0x1e4165441180f2 0xdfe03c837e8597 0x49217cc07905f1 0x1e409d412580f2) (w 0x69e03c81a68277 0x2fc2209c079092d 0x1e44a5442980f2 0x92603c8248885f))))) (q (q (q (q (w 0x2fa2221c0791a95 0x1e429c444f80f2 0x11be03c857888cf 0x116a240c0790b01) (w 0x1e4312445b80f2 0x4603c8010892b 0x982131c07904c5 0x1e420a426180f2)) (q (w 0xbf603c82fc882b 0x1c820d7c079035d 0x1e414a449780f2 0xa3603c828c852b) (w 0xf5224dc07911e5 0x1e403f43d580f2 0x30603c80c080ff 0x2a2a071c07901c5))) (q (q (w 0x1e404144ab80f2 0x20e32288a680f3 0x12b667485f31455 0x13462ac8bad0929) (w 0x18a2269c0751105 0xbf226ac389070e 0x223a17ec5590a7a 0xb3226cc64b09f6)) (q (w 0x13fa166c389070e 0x19e423744e78ab2 0x1aa2237c559169e 0x2454220817913d6) (w 0x144428e888f0f46 0x5e61c3838509ea 0x32ec0d0844f1ab1 0x156404082290e4a)))) (q (q (q (w 0x147c2468a7a8103 0x109c23286b28343 0x2e542ac86ef0a8e 0x20dc24389810c96) (w 0xfac26987c6891b 0x12ac56687450ef6 0x206424383830432 0x260424686ef106e)) (q (w 0xfae44b8887090e 0x1acc3e383e50d11 0x5e427784270ef6 0x21ac44d86e1114e) (w 0x1b4438384410322 0x225c4c089eb0dda 0xe1c1f5888f122a 0x20dc1c5889f070a))) (q (q (w 0x32a0bcc887090e 0xf2c359871f07fa 0x225c4c081790ab2 0x5e64438487106e) (w 0x121c4a681d317b1 0xf960bc8883110e 0x180402081d30099 0x1acc1fc84270083)) (q (w 0x220c1f280551552 0x20dc443848702f2 0xfe402089f8809b 0x1fbc40c4041890e) (w 0x134034875100ea 0x104441871f0f8e 0xbf444b404183f6 0x22a0bcc04d0706)))))) (q (q (q (q (q (w 0x105c20e8751079e 0xb5c35c80690042 0x1bfc25e88830806 0x1f1c02089811552) (w 0x5e42438745009a 0x1542d883768117 0x5e404586b306ef 0x20da045c041106e)) (q (w 0x146c08c417986ee 0x2a441ba861d06da 0x10424388370d66 0x183445340418116) (w 0x34c28c8339041a 0x39442987a30c0e 0x40c0bc85e506da 0x10415d8375022a))) (q (q (w 0x644435808b09ea 0x106243804d106e 0x1e8c17b85af0105 0x1dec07f84bf1642) (w 0x1041ba86ef097a 0x20dc0c8886b090e 0x221c02683eb111e 0x1362e082c88083)) (q (w 0x1342d482651af9 0xe241c38154809b 0x22c27d80828117 0xbe444787510302) (w 0x6444358383048e 0x10ec020888b106e 0x22e325888e8107 0x5bc069c4fb03b1)))) (q (q (q (w 0x1d243e3888f0666 0x229c3598d290c96 0x21ac322868916a2 0x20dc020888b0322) (w 0x2d442474119910e 0x8941d186b304b6 0xc442e08c851a7a 0x2c1402082af0576)) (q (w 0x19a20aac8370ab2 0x73c6af85ab09b2 0x55436c86df052a 0xe241c388a70676) (w 0x222c41b819110d6 0x156408c88530082 0x27f440c41558c8a 0x13ec38e81f5041a))) (q (q (w 0x222c1c4838b070e 0x229c04588370082 0x214c0aa889b0c8a 0x221a08cc8830232) (w 0x184a08cc119169e 0x7b40d64155855e 0x1b7c15d872f0d66 0x11141d6825b02aa)) (q (w 0x1a5c2df8c730106 0xe0c2ac849509a2 0x20e08c8041106e 0xe2c1c384d90e39) (w 0x10444588a70712 0x83408cc0831136 0x5e66d586da82ab 0x1ad44d982cd0115))))) (q (q (q (q (w 0xa3c0bc8853130e 0xa5413382f704de 0x20dc0c8886b03d2 0x22e45380411116) (w 0x63c03a8d290f8d 0x46410988530126 0x20dc0aa808b1032 0x225c32280831136)) (q (w 0x225c2ac889a8107 0x13843728a690dc2 0xe1c111861301ca 0x20c44f83890716) (w 0x222c45388370572 0x16c407b408b8082 0x7e42ac852f0e92 0x46630e82b905de))) (q (q (w 0x1acc22783550e91 0x7b408c85a70e62 0xae417781f90116 0x221c44b88370c3a) (w 0x4662ac8b948117 0x221c4418307112d 0x229c106854e82ab 0x644435864713fa)) (q (w 0x223c374866701e2 0x2064041889f122a 0x135437286d300ea 0x22c42980411116) (w 0x20dc1c3838502aa 0x1af46274179912e 0x1e8c3a886e90512 0x3940c4819309c2)))) (q (q (q (w 0xe241c3815902ae 0x20c44f819110d6 0x104445808b10a6 0x22e0bc87c7106e) (w 0x1b443718b4d09c1 0xe1c1c2888f122a 0x554020888b0712 0x5e43e38083113e)) (q (w 0x9e433640418116 0x131c12c4083969e 0x96a045c3bb169e 0xa0425d839f091e) (w 0x142ac864b131a 0xa2c35f41558c8e 0x1d742c78bb1073a 0x19cc0fe864b0c8e))) (q (q (w 0x5542ac8c4b035a 0x10dc0748bb082ab 0x96a074c1fd0802 0x32142e28281073e) (w 0x15642ee83c705b2 0x157c0d6867303fa 0x113c642828082f3 0x15641cf847f0c7a)) (q (w 0x5e40d6867303fa 0x12ec247418182aa 0x31cc24a81790302 0x5e6005800f0ab2) (w 0x2e442c7839d0d7d 0x13c15787310d0a 0x3c0bc804b0972 0x6b433981fd0ab2))))))) (q (q (q (q (q (q (w 0x3a45ee417982aa 0x163c25d839d0c66 0x19cc0fe8559131a 0x5e40d6815503d2) (w 0x191c12d40e98c96 0xed4200800b091e 0x31cc06581cd0762 0x556074838d0ab2)) (q (w 0x8c0d983fb0dd5 0x17440e48d590b1e 0x192c0bcc38d0ab2 0x32c2af848508fe) (w 0x5541cf80e918e6 0x12dc0bc41818ab2 0x1254065855f0c96 0xe7c074838d18e6))) (q (q (w 0x6060c0855902aa 0x365c13481c91a19 0x60415d864b0ba2 0x1a141cf8c730abe) (w 0x556323855902aa 0xe341d883ed0399 0xf0424581c68303 0x96c3978d170dbe)) (q (w 0x15640c08d3d073a 0x12c32380e9071a 0x2dda0c0c1550972 0x343c2d283a100f2) (w 0x18140d182bb056a 0x1a1469e864b077e 0x12c0c0839f0746 0x3a41c685590972)))) (q (q (q (w 0x192c35f407982aa 0x167c32383a30303 0x2e920c9c15500f2 0x7d62ac81cb055e) (w 0x7d402781e3057d 0x12ba027c5590ece 0xf442c782070396 0x34320f1c559009e)) (q (w 0x78c36f86130396 0x122c0da875d045a 0x16fc12d8d170782 0x3a41c68559039a) (w 0x55403c859f0c8e 0xe740c041e38326 0x55403c859f0c8e 0x60424081e28303))) (q (q (w 0x55403c859f0326 0x18d203cc0e9071a 0x1d43e280e998fe 0x10b42c882130ac2) (w 0x1d5c5dd866282ab 0x1914323887d10ea 0x84c2b088810f42 0x60641a842d0b22)) (q (w 0x64e046824f0545 0x9740c981c91bc5 0x64e325819f00b6 0x64c5be84610119) (w 0xe8c12e819f0c96 0x78430e419380b6 0x4041be41e3800e 0xd3c1a981e3020a))))) (q (q (q (q (w 0x15420f1c7110c7e 0xc6c2a841f58a26 0x91e327888083fb 0x12f441283ab0ee5) (w 0x1b1c62480a084b3 0xc8409242678fe6 0xa2e1148dcf194e 0x1de43a781650f89)) (q (w 0x2f41c8416582f6 0x1f2439c877c82f7 0x2c600980b08593 0xb3627d8b0f08b1) (w 0x59c123c24711d5 0x1f8216cc7df02d2 0xd564f081cd092a 0x20fc5f184fb109d))) (q (q (w 0xa942c943779082 0xf8c326837702b6 0x1e414085bf0972 0x11e424382810c8a) (w 0x6b425e81ed003e 0xf042ef84bf092a 0xe8200fc9e116a2 0x19146878d5f03be)) (q (w 0xe743228d0e86ef 0xe842c3899a8707 0xddc3b383831abe 0x169c39d83c7056a) (w 0x12e41fa81b50916 0xd541ce8c730b86 0x7c2ac89e10cb6 0x122c2ff825a856b)))) (q (q (q (w 0xa44027425b8ab2 0x72c0f74291857e 0x106c11582910dbe 0x11fc1aa839d18e6) (w 0x96c13e85590e36 0xd520f7c01f13c2 0xa464f0849505d2 0x9f420d8b9703dd)) (q (w 0xa442ac89e10b7e 0x8220f7c01f04b6 0x1b7c006804f046e 0x672027c23d0ab2) (w 0xb942de858d021a 0xabc2ca8607166e 0x6440ac8d21009e 0x109411e85bf03de))) (q (q (w 0x12e421086f50086 0x12c1158225045a 0x278412d81b5008e 0xa4463983a3003e) (w 0x10e15a80790ab2 0x1c7c1ba853f05ad 0xa44639804313c2 0x12f200fc559003e)) (q (w 0x2d441e0898d0bf2 0x1c1b08cdc8087 0x6766308962809f 0x2a1a0f7c9dd0e31) (w 0x24c42542099736 0x102c10280dc844b 0x66e05a84cd0336 0x32c2ac804918cd)))))) (q (q (q (q (q (w 0x97455e4205845a 0x16443168dd2846f 0x19dc15d80550bca 0xc5212dc48b0d12) (w 0x40421942918e26 0xad60058013000a 0x66c01a83d30ce9 0xf5c25b40358816)) (q (w 0xafe24580ae8337 0x197a172c0410cb9 0x10436243558082 0xe0e02089ca86ef) (w 0x194a1c2c0410d91 0x10432b43878082 0x3b602080ec8713 0x6ea0dec0410379))) (q (q (w 0x10470441bb8082 0xe7e02085048717 0x63a020c041087d 0x78c3b243ad8142) (w 0xec6517823c83c7 0x34dc0b781350fb5 0x4d6473887d02fa 0x8f20bec22511fd)) (q (w 0x212c0ca822303de 0x63c425417d82fa 0x32da0bec17d085a 0x8b42e54195803a) (w 0x73e0e7852283df 0xc3a112c4870035 0x2ac2116c3f9001e 0x244c00584a1083e)))) (q (q (q (w 0x41c216818f044a 0xdb46b4430f845a 0xc3c0e686810dfe 0x2c08384a10d36) (w 0x10b40c7822d044a 0xfe42b3800f1226 0x89403d8d68844b 0xc0718654861f)) (q (w 0x8b408b822507f2 0x20f2116c30f0dfe 0x8b41fc8225150e 0x8b624384ee844b) (w 0x299a152c0270549 0xa7c14d881108b6 0x2204013805b010e 0x33bc0b6816f0ed2))) (q (q (w 0xc3e3ef815b11d6 0x5ac16581fd0ed1 0x13343278881043e 0x56c45482d90f26) (w 0x7f61d1839d0fbe 0x26ec01780111835 0x22040ad830f010e 0x16c0b4879302de)) (q (w 0x1f7c475816d0ed2 0x56c046841f19de 0x23ac0b6876900b6 0x7f4008ccef0fbe) (w 0xc3c14b80a0861f 0x22040b68769117a 0x1f7c0fe88eb02de 0x3742098146861f))))) (q (q (q (q (w 0x20441ac830d0172 0x22040ad829f0536 0xe8c454842f0022 0x1e4c677816f00b6) (w 0x23ac0b6876902d2 0x4618787df03fa 0x29c0e683b71375 0x26ea0b4c8a90176)) (q (w 0x36c0e68021142a 0x5a625b8169056e 0x7440ad8cef0976 0xa6e32788a90022) (w 0x5bc47581690ce9 0x56c14d8881043e 0xb643c981d10fbe 0x91a008c8a90022))) (q (q (w 0x443b4816b02da 0x156448140118fbe 0x34a20b4c8690db6 0x5b636d86ff0126) (w 0xeb437f82b91389 0x21a436d816d0fbe 0x5a618b870302d2 0x213c02389fd1205)) (q (w 0x87e12d844a82db 0x85a123ccc10479 0x1d410b429b9916 0xbcc0ff8124853f) (w 0xc65c8cc904d6 0x79c4af82f303ce 0x8561f4821485b3 0x9061cc838d0481)))) (q (q (q (w 0xc36428816f0f85 0xc3e3ef816f1101 0x8ba18bc7590369 0xc5c18482350e6e) (w 0x6d41c7838d0372 0x2212117c7e704ae 0x1b720dac1b5156e 0x4bc53c422f845e)) (q (w 0x26fc28e80c2825f 0x95e1b48c44846b 0x24ac03883890cdd 0x375411e431780de) (w 0xda601381dc86b3 0xb4e16f82d30bc9 0x1e121b6c5710479 0x64403e43898252))) (q (q (w 0x2fc4a084b68733 0xb6267802c817f 0x1b7a0a8c48b02a1 0x21a1cec1b9036e) (w 0x18da1d1c08f0846 0x8641d381650326 0x1bbc0048003099a 0xe6401f8cff1522)) (q (w 0x7420c9c4871776 0x64c06b8975054a 0x241cc815b0e8a 0x35a0c9c6ef1776) (w 0x64c208827f099e 0x241cc803f0dde 0x269c10c41939776 0xe42152c1650012)))))))) (q (q (q (q (q (q (q (w 0x28f2170c05b05c2 0x1640e68007076e 0xb2a02cc00900b6 0x115c4ba855103aa) (w 0x2eec004839902b6 0x154426f82ca83ab 0x56c0ea80d702ca 0x7565dd80090732)) (q (w 0xac1f08a350829 0x5942a882cb076e 0x241cc815b01ae 0x4e4016402b9776) (w 0xb600485510596 0x38406d80bb00b1 0xb44ba802706d2 0xe640ad81d50056))) (q (q (w 0x9c05f402b9776 0x56c015815d0066 0xae5dd80050732 0x269a016c30d10b9) (w 0x7442ed8975004e 0x241cc815b099a 0xaa02cc02b1776 0x5740ad80d7054a)) (q (w 0x4e65dd839900b2 0x257c203814b0855 0xa8c00382e11476 0xa43f1808d039e) (w 0x16c3258a350272 0x131c26582190822 0x35c0ae81650c8e 0x56c0c9802b00b2)))) (q (q (q (w 0x2eec00480030732 0x59433a89748053 0xae0108bbb0732 0x9c06b8aa30635) (w 0x241cc80210056 0xba2010c0291776 0xe640b2831b098e 0xae0148bbb0012)) (q (w 0x9ac13681ff0851 0x19d40118c8900b3 0xc6c08f81dd01c2 0x56c26680db0176) (w 0xac00480290042 0xac26680bf1776 0x8e010800502b6 0x2eec0118b5104bd))) (q (q (w 0xf54091402b8732 0x34409f814706ae 0x176c002800302b6 0x744211842f04f2) (w 0x25d426482f90ca2 0x35c01580290012 0x2fe1cc80231776 0x47e4ba815b0745)) (q (w 0x1c08f81f70049 0x25d417c865106be 0x56c06c80b90012 0x97a003c0d70bb6) (w 0x1c32185f7131a 0x9e401084b3017e 0xbe432881d10842 0xa400489750992))))) (q (q (q (q (w 0x8c5dd80d70056 0xf0412f40078732 0x2eec0118007097a 0x40c27640078732) (w 0x33c409940218912 0xe642ed80070042 0x89408384248043 0xe642ed80070266)) (q (w 0x74415b40238042 0x8c00980b504fe 0x176c06b80210a36 0x42010c39912ea) (w 0x2c244810301be 0x23aa008c3990bb6 0x7fc0704023861e 0x340188087004b))) (q (q (w 0x2ec50281d1039a 0x5fc08383f30172 0x8c099851d00a2 0x35c003815b0022) (w 0xe3c1cc89750bb6 0x2e409640118042 0xa602880f30286 0xf3401484e30969)) (q (w 0x7340188089010e 0x1441f9851703a2 0x25d42ed80d702b6 0xa6315838f0732) (w 0x146c13f80310181 0x50416a82548057 0x2d424480af0056 0x1c0ad80290266)))) (q (q (q (w 0xe644ba85db01ae 0x4ca014c62b071e 0x4401481070206 0x1c1cc85db0042) (w 0x4bc13e82488023 0x191c2a8846308da 0x59c00a805d099a 0x56c3f586c702d6)) (q (w 0x8628980070732 0x105c18d899108e1 0x154421384f108fa 0x3c3258107099a) (w 0x894289839502b6 0x109a014c0110042 0x14409f80bd0946 0x41c1ca802902ca))) (q (q (w 0xe640ad85130042 0xe6401f40218022 0x2d740ae40218042 0x2ed2014c4890732) (w 0x8424480290a26 0x2bcc02e40118022 0x1bec0ba8171002a 0x2a7408880ff09d6)) (q (w 0x56c4f380070732 0x2c540084021890e 0x3fc0548a4c8053 0x279c01080290222) (w 0x1c1cc815b0022 0x23410080368023 0x2b2c0e640218112 0xba418d402993c2)))))) (q (q (q (q (q (w 0xae23189e10432 0x1b1c00a816b0fd5 0x85c0aa887a802b 0x16e42e4403790a2) (w 0x16b466783b90da2 0x5ac3b140a98676 0x5ac3e140af9b52 0xdc05780a90e9a)) (q (w 0x191c0bb81fd05ee 0xeac1e2847900f2 0x264425d84b708e2 0x1334325861700fa) (w 0xac0b2834b053a 0x44003839902b6 0x136a015c43b1776 0x1b4437185a10a52))) (q (q (w 0x298201bcccf07ce 0x18ac01b80a9803e 0x445bf802d0876 0x1c1e283ab050a) (w 0xe645dd802b079a 0x2ac24d403788f2 0xd7400640af8816 0x1b8c2c580bf86be)) (q (w 0x298466783e70da2 0x2bc0998051003e 0x12cc56880370046 0x176c21d815b08f2) (w 0xa140088b7f12ea 0x1c1e2838d0756 0x2eec01580d7079a 0x53411e40378732)))) (q (q (q (w 0x34417789fd054e 0x16f408e80e5008e 0x440ad8b87017e 0x744211802d0bb6) (w 0x1c5dd813301ae 0x199c32885b10732 0x2dfc21d8ccf0dae 0x74c1d582850022)) (q (w 0xe344ba84c905f2 0x1c1e28037096e 0xe6401580d7079a 0xe6401580a91776) (w 0xf3400383c51776 0xe64328403780fa 0x25cc05f8642808f 0x2a64c685f90bee))) (q (q (w 0x2a4057c39904bd 0x122c099804700fa 0x9e42ed8007097a 0x1084264897505f2) (w 0xdc1cc80d703a2 0x8f2023cbbb0056 0x11c25d40a996de 0xe645dd802b0162)) (q (w 0x2d3c12f402b806e 0x35c4ba845303a2 0xe645dd802b0162 0x2d3c0b58760806f) (w 0x2eec1cc8165099a 0x1f5c01b802b08ba 0x11740b284cd169e 0xdc0158bbb0732))))) (q (q (q (q (w 0x5942668b4f10f2 0xe64015803708ba 0x2474165402b9776 0x13342a883c9006f) (w 0x56c0b289750066 0x11a424f40478732 0x24740af82cb01a3 0xac1cc815b0aa2)) (q (w 0xe645dd825f1776 0x97a06cc02b0862 0x2eec1cc80d9099a 0x86401b855081b3) (w 0x35c164815d055a 0xe640ad804701b2 0x8201bc02b1776 0x132c10c802180b6))) (q (q (w 0x1c00e8551008f 0x5740ad802b0022 0xdc06b82c902ca 0x4fa06cc3991776) (w 0x2eec05740bd817a 0x2bc2668550815f 0x56c01b80d9003a 0x294201bc02b0022)) (q (w 0x285425b81cd0156 0x4b404640af816a 0x20e041801c81b3 0x4c00881cd0832) (w 0xada06fc037142a 0x119403e40e1899e 0x10ac2d58a6b047a 0x147c530840707ce)))) (q (q (q (w 0xa145bf80e50016 0x13345fd8333005a 0x16c057813f028e 0x56c07081cd01be) (w 0xac5dd80110732 0x2d401b8a150026 0x25d42668034815f 0x1c1cc815b015e)) (q (w 0x5840af40af9776 0x127c26680730aa2 0xe640ad80af0bb6 0x57a057c02b1776) (w 0x56c2a881af01a2 0xf240158bbb0732 0x2d3c00e40d1806e 0x8f206fc0370022))) (q (q (w 0x40e53580e18532 0x93c00682db01b9 0x474044808d005e 0x144008802b02b6) (w 0x176c00380af0266 0xe645dd80d112ea 0x9404840dd81be 0x2fc06c4025805e)) (q (w 0x144015815b004a 0x25d400380af0266 0x3442ed80dd0172 0x2972012cbbb0732) (w 0xc400681cd04a6 0x94044808d005e 0x37c06e80b90176 0x176c4ba813300a2))))))) (q (q (q (q (q (q (w 0xe640ad83c901a2 0xac5dd8011000e 0x56c11d4025815e 0x20a048c9750bb6) (w 0xdc0158091068a 0x1440588011099e 0x176c00380af0266 0x2eec01284cd12ea)) (q (w 0x40c2e740838732 0x39421583e70b56 0x7c079817f14c2 0x176c0288b7f003a) (w 0x2fc1cc828512ea 0x23401780cf049e 0x20c19985550112 0x2c409981cd00a2))) (q (q (w 0x133c2ed8975005a 0x2bc01284cd0992 0x44003839902b6 0x4601b802b1776) (w 0x5740b2804701a1 0xac00880d70592 0x1c1cc815b1776 0x176c08483748023)) (q (w 0xafa012c0110732 0x4cc2f88101016a 0x176c06b8011000e 0x1f2015c3990162) (w 0x176c01581050c1e 0x42016c0110732 0x176c015805112a6 0x4f201bc39912ea)))) (q (q (q (w 0x8a023c0b9069e 0xccc1ab85291496 0xa1400e85bd00ea 0x4d409d80bb085e) (w 0x9bc15081ff0876 0x340178a310112 0x2c41108227047a 0x11c0168a61004a)) (q (w 0xac082897500a2 0x441cc80d70bb6 0x2ec09d402382b6 0x21c1ff81ff085e) (w 0x732017c02f0112 0x2ec0c58083875e 0x50c09e8057003a 0xdc017800d06a6))) (q (q (w 0x14401680470046 0x56c012802b020a 0x25d42ed80d70022 0x1fa011c3990162) (w 0x71a012c4cd1286 0x16c01280c113c2 0x96011800702b6 0x940308943038d)) (q (w 0x44003815b069e 0x1f22012c023099a 0xac40cd402b8606 0x940158647038e) (w 0x44003839902b6 0xb2a012c023099a 0x154406d80b70062 0xc6c05580ad014e))))) (q (q (q (q (w 0xe640ad8a15096e 0x13341e486470022 0x1c1e48647073a 0x960128023099a) (w 0x9401980350029 0x1c1cc815b099a 0x59c3f540158046 0x153401040258d8e)) (q (w 0x9434484cb0432 0xb240ae81650252 0x1c1cc815b002a 0x104405e40078046) (w 0x56028800f098e 0x154409f84a30635 0x144c48e81948043 0x5425b80210596))) (q (q (w 0x594082801580a2 0x440ad80c702ba 0x1c005800f0046 0x2ec18d40218732) (w 0x9600780f30aa2 0x942a48a490595 0x440ad810500a2 0x8c2668007001e)) (q (w 0x8402e803f004b 0xa72015c0230732 0xe6401587c51626 0xac5a788788057) (w 0xe64010805d099a 0x117405940218046 0x3c0ad82cb0aa2 0xe645a7891d007e)))) (q (q (q (w 0x860118021000e 0x8640ae817b02c9 0x8426684c70a8e 0x3c011839902b6) (w 0x11740194021800e 0xe6401081051562 0x8600380230022 0x59426683cd0975)) (q (w 0x1f2015c0230732 0x50c1a9800d17ae 0xac0e68423008e 0x3c0ad85491a22) (w 0x44082864b0042 0xe640b284cd000e 0x742a8402b8046 0x594266802b03ea))) (q (q (w 0x8c010839902b6 0x8401280148043 0x3c008815b020a 0xfc01180070016) (w 0xe72003cbbb0732 0xc4c25e400b838e 0x64442440118976 0x86147823c802b)) (q (w 0x8f2011c4750479 0x329c11e40258436 0xb623b823c8057 0x8f2017c28b0479) (w 0x12740e640318102 0x311412b80588067 0x694299403583d2 0x7c1b983c2806f)))))) (q (q (q (q (q (w 0x15640f4830912ca 0xcec0698840808f 0x19401a8835109e 0x6a028c0a10c8a) (w 0x1460288057800e 0xe1c18e80990555 0x155c10a807101da 0x2c1c1c1838b0d0e)) (q (w 0x1aec49f8a291352 0xbdc46c836f0d6a 0x1fe42168295008e 0x140c42d833b11a6) (w 0x76405088df0a0e 0x20fc32288df0676 0x23445bf887310b6 0x146325814900a2))) (q (q (w 0x16e078833b0079 0x76202ec01f0035 0x22ba030c8bd0bb2 0x22f419d80610c96) (w 0x1914028885710de 0x19621c89fc80a3 0x27c41a0847f15c9 0x14455b801b00a2)) (q (w 0x1961dd806480a3 0x282028c05700a1 0x191c45e4071806a 0x206045801a80ff) (w 0x212a043c0350479 0x22602888b900e2 0x81c2fc83e704b1 0x7c62289c510c6)))) (q (q (q (w 0x110432c823d03d2 0x23642b885d10b2 0x15040e084f706ed 0x111c224862305fe) (w 0xd411e865912da 0x1bb40958337066a 0x2463f888b10d6a 0x26415482e50d49)) (q (w 0x9ec03687330376 0x7c45b8035047a 0x19ec49f892b0032 0x1c43f888af0122) (w 0xe12036c08d0036 0x130c31382ab038a 0x19ec27b84f90c46 0x3c449589af127a))) (q (q (w 0x2c1c04d8076811b 0x1b8c37685a108f6 0xb4203bc67d0cf6 0x2fb448a83350da6) (w 0xe141d58099012a 0x130c25d8b79062e 0x187c30d8623098a 0x13e427b808d097e)) (q (w 0x12f2048c441058e 0x1bb41d589b30ee2 0x1dc048847b0ee6 0x21241f382c709f2) (w 0x210c3f2808d003e 0x20ec41e88330882 0x21a036c06d1082 0x234441f83190cb2))))) (q (q (q (q (w 0x46411e406d80da 0x1b2046c07500ef 0xc52036c08900a2 0x81c65085f916ba) (w 0x7a46228257138a 0x52442c8a630123 0x233a04ac06d00a2 0x14402d86470122)) (q (w 0x16e050809500da 0x8f203fc33b00fd 0x24fc18f82130122 0x22dc03f812b0d6a) (w 0x16c42b859b1156 0x1e404480510292 0x9bc1a6405b80da 0x237c19d85ad04d6))) (q (q (w 0x236442d81e90c8e 0x16c45680a100f2 0x213a02dc06d0112 0x43ce864708d6) (w 0x20fc41d883307ce 0x1b403c805b1092 0xc1c465405b8112 0x8f44b4865880db)) (q (w 0x26342ac806500ff 0x217442c8b4f0776 0x156451c801a8113 0x1eb2048c05b00a2) (w 0xce43968045028a 0x30ac54382090666 0x239421782130952 0x9ec32c827914ca)))) (q (q (q (w 0x263411e843b0726 0xeec2c1806513e2 0x3c4048801b169e 0x1440a4806d0112) (w 0x11602d808100b6 0x19403f808b11a1 0x2d3c1dd898d0ab2 0x14402288db117e)) (q (w 0xc1c41e404580b6 0x20d2022c04500b6 0x116022886f053e 0x114028c3070035) (w 0x141c2a1404580ae 0x11c0504057887a 0x19141cd82fd107a 0x20f2023c08d008a))) (q (q (w 0x1564022804701c6 0x11c00f88aa808f 0x1a9c0d081b4808f 0x8942ac80cb04c2) (w 0x114023842d07ee 0x16e0a4829a808f 0x357a036c03d0141 0x25946ac81790392)) (q (w 0x9f41f881ed035a 0x15641e5801f17ba 0x1304020407f8232 0x10602b8b07070a) (w 0x293a02bc48715c9 0x8f40f489fd0e3e 0x11c42c8149112a 0x4340364081808a))))))))) (q (q (q (q (q (q (q (q (w 0xdd407280810c8a 0x16ec681406d808a 0x1c3c64185570812 0x29a44d4868703a2) (w 0x9c4143877f0d06 0xc0417d86ad0d5e 0x129418f8c2b05fe 0xb7401e823d0426)) (q (w 0x22c43f888b70f4e 0xdd441280e500da 0x11c0a480c30dde 0x11424385d30102) (w 0xe74083837480db 0x19141698a070b62 0x121c4c0829503d2 0x109c0dc86028113))) (q (q (w 0x22f2046c4830d46 0x8b416784f50cd6 0x22411e807514da 0x121c4c0808100da) (w 0xf41ac406d808a 0xcec0a487ad01ce 0xf40448358807b 0x524036864511d6)) (q (w 0xf600d8081008a 0x80c28a80c507dd 0x26040dc84270a32 0x2e5400d84870b62) (w 0x1b60a4823503d2 0x22e4109827b1855 0x1d445b8c8105ba 0x6e416b40898292)))) (q (q (q (w 0x14743518427036e 0x121c4c08089090e 0x8f400d8149046a 0x1944023804500da) (w 0xd6201ec03d0102 0x52401e816f006a 0x11403d883d006b 0x1ec41e4035806a)) (q (w 0x1b611a839a807b 0xd402bc0570035 0x15c02d8035808a 0xd601a8835008a) (w 0x12ac1f7405b8c8e 0xbc2040c50d0a1e 0xaec0a882771312 0x120c116808d0942))) (q (q (w 0x1b424389810102 0x20403888aa8103 0x11401a804700b6 0x191c04040358292) (w 0x11402b8034808f 0x188201ac045007a 0xb040f8404589fa 0x1c609b823c80b7)) (q (w 0x235a040c03510c1 0xabc02c408981e2 0x2de202ccc9d05e6 0x162048c44d0512) (w 0x25611e805983ce 0x191c471805903e1 0xd445a8075047a 0x231a04dc035108e))))) (q (q (q (q (w 0xd430480a780b6 0x240c01a88470136 0x6dc16b409b806a 0xf2c11284871552) (w 0x2be318823c815b 0xfec1f683bd04f9 0x34c47140b1886a 0x192c46b80b38676)) (q (w 0x31641a640b590c2 0x8ac270863b07c6 0x30dc0d186e708f2 0xe6c47f844b0b9a) (w 0x235c16c833b0c56 0x2d403a823d0ca2 0x24ec315842d10c2 0x22b205ac0350136))) (q (q (w 0x16e05988d100b6 0x2c205bc8610c96 0xe6c45a83a90582 0x218405b805b0c56) (w 0x211c04d8035016a 0x16e01a88c7006a 0x17fc37387710c05 0x235c19d862b0b9a)) (q (w 0x9a40258c488163 0x1d8411e863118de 0xd34137828904f6 0x15432588ff0b5a) (w 0x235c05980b1116a 0xcec37f88fd1132 0x26c01a80810112 0x211c01a88c700b6)))) (q (q (q (w 0x3941ba404b806a 0x16e0258035118e 0x1bfa02cc0590141 0xc7415382d7074e) (w 0x16445a40898d56 0x16624381f11552 0x2ecc18083430711 0x16447180890d6e)) (q (w 0x231c19d814900da 0x26c01a808100b6 0x12e01a88470096 0x4600885270105) (w 0xc4202cc2d3089d 0xbbc17982af03b6 0xfec1de81a280b7 0xb041d4843507da))) (q (q (w 0xd4025887880db 0x1c01a88c68097 0x1c46340358096 0xa341b184428097) (w 0x20e5b184f08103 0x2104093864d1a65 0x2260a486490322 0x8341aa80990645)) (q (w 0x199c37682690082 0x1ba44d98019052e 0x1a4573806f0e96 0xf9c11e8649109e) (w 0x20f400f884900ea 0x20fc32788410112 0x20cc42183b31076 0x64401e81910fca)))))) (q (q (q (q (q (w 0xc1c0c8883c8033 0xe4c12040198032 0x64403e8018807b 0x282200cc191108e) (w 0x16a200cc0190322 0x3c117838f0726 0x2492007c0130012 0x4e67684bf169e)) (q (w 0x8f2020c1b90385 0x8ac11e406983b6 0x226114823c80df 0x8f204cc1e70479) (w 0x89c11e409b83d6 0x2c60f4823c8143 0x8f2059c1df0479 0x29bc11e40b58526))) (q (q (w 0x2e6559823c816f 0x8f205dca710479 0x312411e40bd8ab6 0x30665a823c817f) (w 0x8f2061cc110479 0x327411e40c792be 0x33e636823c8197 0x8f2068c9ad0479)) (q (w 0x34b411e40d386d6 0x36e6d5823c81b3 0x8f206ec25d0f79 0x9741bd40df84ca) (w 0x39e462823c81c7 0x8f2076c5eb0479 0x1d7411e40f18e8e 0x40e139823c81e7)))) (q (q (q (w 0x201a083c1530479 0x9740d8411984ba 0x47e11c823c823b 0xa0a091c37f0479) (w 0x49411e412784ba 0x4a6607823c824b 0x932095c23f0479 0x66411e412d84ba)) (q (w 0x4ce66f823c825f 0x8f209ac5630479 0x110c11e4085810a 0x14e029823c826f) (w 0x8f209cc25d0461 0x98c11e413b8bae 0x4fe1b9823c827b 0x8f20a0c4970479))) (q (q (w 0xe411e41438c82 0x5164e1823c8073 0x8f20a3c32f0479 0xf6411e41498bce) (w 0x536256823c8297 0x8f2026c04d0479 0x5b411e415188ca 0x5566d3823c82a7)) (q (w 0x8f20aec2d90479 0x19411e405b80b6 0x206040823c80cb 0x15920afc50103e5) (w 0x58604d811f1052 0x20e1fe81110105 0x1f42088c0190069 0x6401a87c100e2))))) (q (q (q (q (w 0x6401a87d680e3 0x91c09e852082cb 0xc09ec0050132 0x5ae29d88e282cf) (w 0x3c0b2801702ce 0x5c057816a82db 0x5a038c16d00e2 0x5c690416b810e)) (q (w 0x89431b407780ee 0x1f320b6c7c10162 0x1dc3e0816d00ca 0x5c00c803500e2) (w 0x2fa032c071010e 0x1c655b8225153e 0x282203bc145026d 0x7e402c41378222))) (q (q (w 0x33c3b780ab1556 0x1b43238d690016 0x59455b815916da 0x19400c813702ba) (w 0x5241d4861080b3 0x5944638ab704b6 0x1640328137015e 0xd3202cc137010e)) (q (w 0x1f7c161833b0762 0xd43e040658c8e 0x29c09b41458032 0x16400c80351b2a) (w 0x340108076814f 0x2fa006c05901e2 0x15655b8d5500aa 0x1dbc16980690245)))) (q (q (q (w 0x59c39e80cf0156 0x1de55b80ed02b2 0x55c19f80850351 0x15400681590e6a) (w 0x1dc057864b00e2 0x4dc05380590032 0x340438136801b 0x56463f8946801b)) (q (w 0x16600c887880ab 0x8da036c00f00d9 0x1b46b489db0576 0x4dc006853b11c6) (w 0xb04463400f801e 0x30aa007c00f00db 0x56407280fb1402 0x9ec109825b0d96))) (q (q (w 0x59447f8861118e 0x3c423805911fa 0x101454b400d801a 0x6243c1872b014a) (w 0x314405681210306 0x5640ab88c71666 0x3400180050012 0x211c00786ff02ca)) (q (w 0x5c0b240038096 0x114400881a88013 0x3ec325815708be 0x278436581590c22) (w 0xc00c88c704b6 0xe03681650012 0xa006c0070f99 0x110432c400380a2))))))) (q (q (q (q (q (q (w 0x1f2c3ed87d1001f 0x10404087428023 0x34245a880910e6a 0x1f1425f86230c3e) (w 0x1f5c2d887c90032 0x302a025c7db0036 0x1bcc35e8a1d09ca 0x1f14025847b0df2)) (q (w 0x1f4422081430032 0xc0a287cb0fb6 0x443e2404b8222 0xc00c804b0222) (w 0x215a025c0170023 0x30aa028c00305ce 0x215c461805105ba 0x302036c0030032))) (q (q (w 0x1c655583150466 0x12c04380950a75 0x12e043804a80ef 0x1dc02c800f1169) (w 0x26043bd40598006 0x21cc040c48706ea 0x1ac3a78c7f0302 0x21bc41a801f10f6)) (q (w 0x216001801910a2 0x1b416e814f06e9 0x14432c852b18fe 0x9ec001801910ae) (w 0x4403b8085003e 0x44042800f00b2 0x602007c05900ee 0xc437885101d2)))) (q (q (q (w 0x3c00d40518032 0x31d202cc8ff001f 0xf9c02287b518fe 0x7c46d890519f2) (w 0x6443e884b0102 0x232c00188b910ca 0x1dc008800f00b2 0x12c02cc8e3001f)) (q (w 0x1eb404e8c2c8097 0x23941098c6318fe 0x239c13d8081003e 0x21d402c804b1182) (w 0x3c420885d0032 0x842007c0030022 0x4613d8bb70e0a 0x75c49f833d05d9))) (q (q (w 0x6f434c86b505ee 0x12e109827b1bae 0xe9c0fd82d300e1 0x121c1cb8b5d1c1a) (w 0x231c001801900f6 0xc5202cc165001e 0x1a404f82ef07b6 0x1bc07985f916da)) (q (w 0x68c3238c370172 0x87c001801902ba 0x1152034c97d072e 0x191c0a9406f8192) (w 0x23f4121815900de 0x87c4be809700d2 0x231c43c88ff10c2 0xc00c8009116a))))) (q (q (q (q (w 0x2602c8165001e 0x2d7a02cc0031995 0x6431a40698672 0x25f43ad406f8006) (w 0xc00788b500e3 0x1fa004c1650012 0x156403c86470106 0x19203bc009001e)) (q (w 0x1f0c3e28d230162 0xd400787c10fb6 0x22032c0090032 0x1ca2032c06502d6) (w 0x11c6d487cf0022 0x1f0c3e287cb1a46 0xc3e687c10fb6 0x6401a8009001e))) (q (q (w 0x3ac615401180ca 0x7c19c883f1b86 0x20f413d879d00f6 0x6441a88330002) (w 0x1e4028887a808f 0x6400d808110e6 0x240328011008e 0x25f402c4051801e)) (q (w 0x4403b804680b3 0x1de007800900ca 0x1e6007897d0021 0x9ec02581ab0d31) (w 0x1b466b80690426 0x3c040809704f6 0x1dc03c824b0012 0xc023805100b2)))) (q (q (q (w 0x440328009001e 0x11c4be8c74808f 0x3c00180650022 0x34004c009007a) (w 0x276a007c019006a 0x3a008c0f9030a 0x6a004c0091776 0x23c00482f90a4e)) (q (w 0x7c4013830519ea 0x1f04004864b0fa2 0x22007c019006a 0x121c046403d8c8a) (w 0x1f340ec84f50a52 0x1f143e187df0676 0xc00c80350fa2 0x192c690803d008f))) (q (q (w 0x2400c8035001e 0x33d45e88c988097 0x82c0258027060a 0xd43e08009001e) (w 0x1914023400f8032 0x2432580279a46 0xca023c019006a 0x26040f68783018a)) (q (w 0x1f34325804716a2 0x1f04004800f02ca 0x22007c019006a 0xd4007819f004e) (w 0x67466140278032 0x9c0f68b511302 0x65c0cf81650f9a 0x6401a87c1001e)))))) (q (q (q (q (q (w 0xd404387c0801f 0x31e4013c1650032 0x1d7a007c003001e 0xe7a019c0e506ea) (w 0x188c17d85410cc2 0x26a435a8b0706de 0x1abc49f827104ea 0x1f44019831f1856)) (q (w 0x1f346d482130c96 0x1f2c3e987bb0012 0x1f143ca83390006 0x59400c80350f86) (w 0xd4006800f004e 0x7c43fe400d8032 0x9e00b800c801f 0x231a019cbbb0019))) (q (q (w 0xd600680ff06ea 0x30dc54880e50075 0x280424383751c1a 0xd443c8861118e) (w 0xd601380030032 0x4600680550021 0x3419f809513b5 0x240c37888d68077)) (q (w 0x21e443088e3007a 0x243258019006a 0x341ad8158806b 0xd4040801a807b) (w 0xea006c00d004e 0xee013803502a2 0x9c006801100dd 0xcec03040478076)))) (q (q (q (w 0x12e0018857117a 0xcec0ec806b0e4d 0x318c0258dbf1656 0xc008803b008e) (w 0x3401380090c8a 0x60402e887a8023 0x64428886f10e6 0x764434403b8006)) (q (w 0x16d452a8044808f 0x11c0ec87b911be 0xec01e85310096 0x440868a21010e) (w 0x640138645001a 0x192c00480350006 0xe1cb80330012 0x64443a8143018d))) (q (q (w 0x1942004c003108e 0x1c4409d82b907ba 0x2240048367108e 0xbc00140098006) (w 0x309c0b18052801b 0xacc00140118006 0x9e1a880028033 0xa017c34f0005)) (q (w 0x17c400140338112 0xee08b8002806b 0xa01ec1150005 0x44c00140458212) (w 0x12e0878002808f 0xa028c3290005 0x3f40014053820a 0x166085800280ab))))) (q (q (q (q (w 0xa030c1010005 0xcb400140658656 0x1ae1ab800280d3 0xa036c3310005) (w 0x94001406f8572 0x1de0508002804b 0xa03cc3250005 0x1874001407b864e)) (q (w 0x206571800280ff 0xa041c0bd0005 0x1b3c00140858186 0xae01580028113) (w 0xa046c4990005 0x1b6c001408f9962 0x2561b080028123 0xa04bc70d0005))) (q (q (w 0x1c44001409d9b0a 0x29624880028143 0xa053c0d30005 0x36c00140ad8e2a) (w 0x2c62ae8002815f 0xa05ccaff0005 0x37400140bd9632 0x30e07180028183)) (q (w 0xa062c73f0005 0x12c400140c786fa 0x24e04980028193 0xa067c1030005) (w 0x79400140d38e92 0x376083800281b7 0xa071caf90005 0x1d9400140e98232)))) (q (q (q (w 0x18e031800281d7 0xa076c1290005 0x103400140f1834e 0x8e011800281e7) (w 0xa07cc18f0005 0x14bc00140fb826a 0x3fe233800281fb 0xa080c2230005)) (q (w 0x165c00141038a5a 0x41e09c8002820b 0xa084c13b0005 0x1854001410b83de) (w 0x43e1a48002821b 0xa088c6330005 0x1994001411389d2 0x45e15e8002822b))) (q (q (w 0xa08cc3210005 0x50400141218ea6 0xe601c80028247 0xa094c1470005) (w 0xc400141358296 0x4de0f180028063 0xa027c04f0005 0xad40014139840a)) (q (w 0x5060b480028277 0xa0a1c17d0005 0x2ec0924003934a 0xae08c802b0177) (w 0x1bfc03782d7118d 0x296a004c009108e 0xcc075411981fa 0x71c04c82ea828b)))))))) (q (q (q (q (q (q (w 0x19408c8365011e 0xf404f8021012a 0x37c07881450076 0x19da047c1910066) (w 0x31204ac76f01fe 0x211c04786ff0c8a 0x3bc29040098012 0x212047c065006a)) (q (w 0x2d2c026408594ae 0xbbc05682db1312 0x1944073873d0156 0x10b450c808501fa) (w 0x3ac08480a1026e 0x2401980f900de 0x2cda026c8470322 0xe406981370246))) (q (q (w 0x1a14065844b001e 0x1bc0888097085a 0x2402686ff01f2 0x263238135108e) (w 0x1e744278afd1075 0x641f80011092 0x3e423842d01f1 0x57401e803b04cd)) (q (w 0x136006800f108e 0x3cc12780af00b5 0x211c02680850142 0x36006800f0066) (w 0xe2007c13d108d 0x1dc012800f012a 0x2640d9400f908e 0x211c00780ea809b)))) (q (q (q (w 0x211c00480c4801f 0xbd2004c00d0dfe 0x12c02c804d00a2 0x14844238009001e) (w 0x3c0258059009a 0x1592004c009108e 0x4341bc800d81b2 0x3e08b806901da)) (q (w 0x18e42f2848b1079 0x3e034800f0ca2 0x2d3c24584c7037d 0xe40078647107a) (w 0x94004806906da 0xde400686de801f 0x1a40768649021a 0x20fc27e8ae0801b))) (q (q (w 0x2104424883b09e6 0x165423c8553107a 0xc31c80730bca 0x1a403b80ed0ca2) (w 0x834012800f001a 0x1c2c37380008007 0x16b441f83e70b32 0x213c424883b09e6)) (q (w 0xc323883d1096 0x3c07680770f82 0x20f2000c06d041a 0x2403b80350086) (w 0x29a000c02b0002 0xe82001c15506f2 0x142c2f2400d8256 0x191441e848b169e))))) (q (q (q (q (w 0x53401c8129006a 0x3e03b80010012 0x3c03b84f31079 0x10ac0e640438066) (w 0x16142f185ed00be 0xe404d811f0152 0xb8c2f2848b08fe 0x1dc0128009005e)) (q (w 0x4004801d001a 0x1dc2038069004a 0x3c021883d0066 0x1e409580dc801b) (w 0xac000800d0012 0xe45fd883c8003 0x36004800106da 0xe4007cbfb0035))) (q (q (w 0x24000800d029a 0x6e0b086ee801b 0x401e8039107a 0x13942f040258012) (w 0x11046b78a290e2e 0x2104424883b107e 0x47c2a9857d106a 0x1dca015c09b005a)) (q (w 0x212441d883f07ce 0x12f425f83ab1082 0xac01c80ab096e 0xcc000820d0286) (w 0x243238649001a 0xe2012c83d004a 0x6e004803d0036 0x16b4519826f0105)))) (q (q (q (w 0x154c2be884f1092 0xcc106802d023e 0x20ec162883e8057 0x1f04016c84f1092) (w 0x33c3a080730aa6 0x50c00d802b0072 0x24019800100f6 0x3641e8025001a)) (q (w 0x4fc08f85ef0105 0xf401c883d0037 0x96004800d0002 0x403d801b019d) (w 0xda00dc009001a 0x262426b81cb0152 0x12f425385c70ae6 0x28c0448acb096e))) (q (q (w 0x286408d87410156 0x403d80770036 0x34322864b0c9a 0x3641e80250012) (w 0x1cc327801107bd 0x1f40064011807e 0x1840298040801b 0x3404f401b8012)) (q (w 0xae06480b8804b 0x8c001831100c9 0xe0048155021e 0x9c2b9897b0ca1) (w 0x6404080650b2a 0x8e05885210176 0x2401e803b0081 0xce0248c06805f)))))) (q (q (q (q (q (w 0x23c05586390bc9 0xbc01980350082 0x24018800d0266 0x93c57540378002) (w 0x941ed8033011e 0x8c01780370ca2 0xc00081330036 0x8e0048031001a)) (q (w 0x9c2a9802d1095 0x6404080650b2a 0x1cc05a85350702 0x3401287c10036) (w 0xc4000802f0046 0x17f401440278012 0x7421586430bf6 0x944323883d08e6))) (q (q (w 0x2dc04e806504a6 0xf6c29080b3089e 0x8c0138003004a 0x4004802f0036) (w 0xd1c0af401d801a 0x212441d883f106a 0x1cc00e884b109e 0x4072801b005e)) (q (w 0x24018800d0006 0x2400681330046 0x344007800a8037 0x2400d86450266) (w 0x20fa005c001001a 0xdc435a89b309ba 0x2fc07d8103081e 0x179419984790156)))) (q (q (q (w 0x6404087c100ca 0x9bc0708021024a 0x4bc00180e5004a 0x2400d86450c96) (w 0x2e0058001001a 0x42007c1330011 0x192c007800b0056 0x400680030036)) (q (w 0x609a8009010e 0x1d400040039916 0x20f400f88468013 0x45c2bd80408017) (w 0x3632285590216 0x3e3e88d0901e9 0x4600080f900ea 0x400880750a89))) (q (q (w 0x35c43c871901f2 0x2407c40118002 0x3432380108033 0x1f02005c00b0c8a) (w 0x46000805d1c06 0x1f5c00dc5590189 0x2c008801d8032 0x26004883a8017)) (q (w 0x3c61240118f82 0x1f1407c806f1232 0x4406b80010032 0x8600c8010801f) (w 0x1c7c19985290489 0x1e54063813701b6 0x342404985af0b62 0x50403789190fae))))) (w 0x1f143e687d10eda 0x3e008800f0042 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,927848188752412736),(3,1761313),(4,113262718271519),(5,8670897562832241672344),(6,1139539913844736183),(7,8265069193210631536792),(8,113262718271646),(9,123159195091033),(10,15705055338),(11,1491103),(12,13020618783),(13,138554237575351),(14,1135036311734247582),(15,15772475607),(16,113262718074911),(26,106664641511558),(31,105563720744993),(34,14698127515),(35,14698143899),(37,10671579275),(39,9334876754598251790471),(42,10671595675),(43,15503941839),(44,10671579283),(49,129204562944139),(53,16980091037),(55,1499315),(56,1035951620024295471),(57,1277980),(62,1490977),(63,1499302),(69,127008694264015),(70,139102919147677),(72,138553633218743),(73,15503646855),(82,1135035761307345065),(94,851272699154243614),(96,126456119214127),(97,126456119320623),(102,1008911880117485601),(105,12617965707),(109,873801694085095558),(113,10738720925),(116,1053940179675463727),(123,8634098644228005576842),(124,1499214),(126,139103456174248),(128,1499290),(130,13356163207),(131,1053945679180038191),(136,124259445424311),(137,12282224779),(138,100615985348672),(139,1851539),(142,8633846428353745231919),(144,139103992996013),(147,8486470661088258187311),(150,1053939631060500527),(152,11142342363015744405542),(155,12282314909),(156,1135039063265173643),(157,139100503122067),(160,16912932988),(161,1966192),(185,53199119357155449502834823),(195,113261911859231),(198,12953313433),(200,1581239),(236,4612122918173140287520),(263,1017933376915914898),(270,126037084298715869127082010),(315,1053962723757801639),(320,1080993118688968902),(328,76472896883739457244954776),(358,37783211994024354503131168),(361,14094377141),(387,15503909071),(422,37783101313542317979074592),(459,195),(466,105565331324985),(567,129208120172751),(585,891803995953307783),(627,9298240006268303139023),(669,1080990366688133217),(684,15772475619),(727,4612122915974116999197),(734,554663635604325655665584472097),(777,138553633202354),(812,4169401053807041175584),(825,129208187412678),(876,138553633218738),(895,15705358563),(900,8855364983771751915550),(960,9298140884736309698590),(1164,12282380345),(1177,128106997817542),(1179,3383599),(1206,11806425149669892284448),(1210,1008911880251637793),(1261,873798942822842502),(1272,127008023118031),(1285,968374534997622918),(1296,1135030266030686301),(1388,11806479192865420607517),(1421,34156139369260889183813712),(1447,127008090284239),(1501,1302561),(1530,15828238769223822409760),(1537,8892371093253319475216),(1627,995415378779332754),(1680,129208119705630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576697 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xd1c04980db0f29 0xd343eb80238666 0x1f6432381410b5a 0x50c001827b0032) (w 0x4400080070c96 0x1f32001c00f0016 0x332001c0030042 0x402005c15b01c6)) (q (w 0x7c43c400f808e 0xa4436c401f90e2 0xbbc00281e101ee 0x1bc089811500fe) (w 0x1641a8003003e 0xa00fc0170005 0x4c2010c01f001e 0x1ad40278937041a))) (q (q (w 0x1fc4b681d703c2 0x246409381431416 0x48403780630002 0x32dc3214025801a) (w 0x3f416f82d30b3a 0x30c0f08315009e 0x238c29d807f05de 0x48400680250222)) (q (w 0x1bc00280030002 0xa42010c021003e 0xbbc02c80f703f2 0x408980e900fe) (w 0x8400f806f0006 0x2e001800b0ca2 0x1adc2d7821d11a1 0x12ec56c8347097e)))) (q (q (q (w 0x1540828a2100e6 0x246408080c101ca 0x3c0a0806f0002 0x1b62007c01b118e) (w 0x1fc177805901ee 0x1bc000811301d2 0x14001800f0043 0x2eec00f800b0c8a)) (q (w 0x2e32380058006 0x6c07c80710001 0x7c001800b0042 0x3e441a4003800a) (w 0x2fd435d4005885a 0x50c002896d1082 0x2d3c25f83bb0002 0xc21680f9074a))) (q (q (w 0x19c60180030116 0x10b407c883d0002 0x10b407c87c10006 0x10b407c88470006) (w 0x10b407c807d0006 0x3e400b40058006 0xe0028003085a 0x1f0400181910011)) (q (w 0xa02002c0030322 0xd41df86731266 0x139c09c8117041e 0x1934324846f0ab2) (w 0x186421d8b1a8017 0x20fc27d82cd13e2 0x21042d6883d00ae 0x2c00a884f1096))))) (q (q (q (q (w 0x1924326864f0026 0x211c00280030322 0x64400b80030322 0xc0c8807d0006) (w 0x20f423781868007 0x1642380011a42 0x1400680190fad 0x20ea002c005003a)) (q (w 0x441e8075060e 0x1fa005c7c1108e 0x2a006c06f04ee 0x343e6400f8032) (w 0x1f6c3848658801b 0x407c842d0c8a 0x1f5c01181d88027 0x3400981410f02))) (q (q (w 0x2c00787c50fa2 0x474046400b800a 0x4035851d0b7a 0xfc0228975000a) (w 0x1f4005400d8016 0x3dc0828492801f 0x3406980db041e 0x14001806b0276)) (q (w 0x3c0378975000e 0x292003c00b007e 0x5ca006c0030616 0x34c08380db025a) (w 0x4e09b80030002 0x1c002800d001d 0x1d405e8012800f 0x25d400780f9000e)))) (q (q (q (w 0x4005815b007e 0x2d3c0044001800a 0x20f40008003099a 0x64003c7c1108e) (w 0x1fc2b980908013 0x133417786470976 0x1c3e6806f0006 0x184a004c0090002)) (q (w 0x1bc00486ff0c8e 0x60028001000e 0x12ec4634005802e 0x4140f6815701aa) (w 0xbbc025805913b6 0x14037807f0202 0x42000c0030002 0xa002c0010322))) (q (w 0xc1c0008005031a 0x211c0008191107a 0x1cb80010322 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h7 h59 h60 h75 h95 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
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
  have good : Claims4 f s2576697 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4005 u51 51),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),Z1900,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z395,Z4078,Z395,Z395⟩,Z1197,Z2094,Z3467⟩,⟨⟨Z650,(R (R Z4155 u51 51) u57 57),Z650,Z650⟩,(R u60 Z1413 60),Z2339,Z3773⟩,⟨Z797,(R Z1653 u95 95),(R u60 Z2665 60),(R Z3929 u43 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,(R u98 Z1943 98),(R u60 (R u59 Z3080 59) 60)⟩,⟨⟨(R u1 Z426 1),Z4096,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1227,(R u98 Z2151 98),Z3543⟩,⟨Z669,(R Z1472 u61 61),Z2368,Z3832⟩,⟨Z820,(R u98 Z1737 98),Z2745,Z3946⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4041 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2019,Z3222⟩,⟨⟨Z513,(R Z4115 u43 43),Z513,Z513⟩,Z1286,(R u60 Z2235 60),Z3632⟩,⟨Z720,Z1510,(R (R Z2458 u47 47) u64 64),Z3896⟩,⟨(R u18 (R Z900 u2 2) 18),Z1792,Z2783,(R Z3964 u27 27)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4059 u51 51),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2051,Z3328⟩,⟨⟨(R Z616 u75 75),Z4134,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u82 Z1331 82),(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z780,Z1548,Z2541,(R Z3912 u51 51)⟩,⟨Z951,Z1850,(R (R Z2884 u55 55) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4009,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1012 82),Z1905,(R u60 Z2977 60)⟩,⟨⟨(R Z401 u71 71),(R Z4082 u43 43),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1202,Z2103,Z3495⟩,⟨⟨Z654,Z4161,Z654,Z654⟩,Z1426,Z2344,Z3806⟩,⟨Z807,(R u34 (R u1 Z1668 1) 34),Z2683,Z3933⟩⟩,⟨⟨⟨Z173,(R Z4028 u51 51),Z173,Z173⟩,Z1064,(R u98 Z1950 98),(R (R u60 Z3097 60) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4102,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1259 u27 27) u57 57),(R u98 Z2158 98),Z3589⟩,⟨Z695,Z1490,Z2374,Z3860⟩,⟨Z829,(R u98 (R Z1745 u66 66) 98),(R (R Z2752 u119 119) u125 125),(R Z3950 u43 43)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4045 u27 27),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z2028,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z581,(R Z4119 u43 43),Z581,Z581⟩,(R u18 Z1299 18),Z2253,Z3641⟩,⟨Z724,Z1527,(R u128 Z2475 128),Z3900⟩,⟨(R u82 Z906 82),Z1799,Z2793,Z3968⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4064,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2055,Z3341⟩,⟨⟨Z622,(R Z4138 u57 57),Z622,Z622⟩,Z1369,Z2320,Z3741⟩,⟨Z784,Z1617,(R u98 (R u82 Z2577 82) 98),Z3917⟩,⟨Z961,Z1868,(R u128 Z2900 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u34 Z1918 34),Z2998⟩,⟨⟨Z405,Z4086,Z405,Z405⟩,Z1213,Z2115,Z3506⟩,⟨Z659,(R Z1442 u124 124),Z2358,Z3816⟩,⟨Z811,(R u98 (R u65 Z1694 65) 98),Z2700,(R Z3937 u57 57)⟩⟩,⟨⟨⟨Z185,Z4033,Z185,Z185⟩,Z1072,(R (R Z2005 u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z460,Z4106,Z460,Z460⟩,Z1267,Z2166,Z3596⟩,⟨Z706,(R (R Z1499 u95 95) u125 125),Z2378,Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,Z2762,(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z275,Z4050,Z275,Z275⟩,(R u82 Z1114 82),Z2040,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z607,Z4124,Z607,Z607⟩,Z1311,Z2262,Z3682⟩,⟨(R (R (R Z772 u71 71) u75 75) u111 111),Z1533,(R Z2483 u111 111),Z3904⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),Z2805,Z3972⟩⟩,⟨⟨⟨(R u7 Z318 7),(R Z4068 u43 43),(R u7 Z318 7),(R u7 Z318 7)⟩,Z1184,Z2060,Z3427⟩,⟨⟨Z634,Z4144,Z634,Z634⟩,(R (R Z1391 u75 75) u123 123),(R (R Z2326 u111 111) u125 125),Z3760⟩,⟨Z789,(R (R Z1630 u31 31) u64 64),Z2630,Z3921⟩,⟨Z966,Z1886,Z2904,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1046,(R u98 Z1936 98),(R u60 (R u59 Z3073 59) 60)⟩,⟨⟨(R u1 Z420 1),(R Z4092 u51 51),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,(R u34 Z2132 34),Z3536⟩,⟨Z665,Z1455,Z2363,Z3827⟩,⟨Z815,(R u98 Z1730 98),(R (R Z2724 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨Z194,(R Z4037 u27 27),Z194,Z194⟩,(R u18 Z1077 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u128 Z3216 128)⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,Z1274,(R (R Z2220 u75 75) u123 123),Z3617⟩,⟨Z715,Z1503,Z2435,Z3878⟩,⟨(R u82 (R u65 Z866 65) 82),Z1782,Z2778,Z3960⟩⟩,⟨⟨⟨Z287,(R Z4054 u43 43),Z287,Z287⟩,(R u82 Z1121 82),Z2044,Z3321⟩,⟨⟨(R Z612 u75 75),Z4128,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u82 Z1323 82),Z2276,Z3697⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),Z1538,Z2525,Z3908⟩,⟨(R (R Z941 u27 27) u51 51),(R u98 Z1838 98),Z2878,Z3976⟩⟩,⟨⟨⟨Z353,(R Z4073 u51 51),Z353,Z353⟩,Z1190,Z2064,Z3458⟩,⟨⟨Z645,(R Z4148 u57 57),Z645,Z645⟩,Z1406,Z2331,Z3764⟩,⟨Z793,(R u128 Z1647 128),(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨(R u82 Z998 82),Z1893,Z2947,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4006 u51 51),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),Z1901,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z398,Z4079,Z398,Z398⟩,Z1198,Z2096,Z3488⟩,⟨⟨Z651,(R Z4157 u51 51),Z651,Z651⟩,Z1421,Z2341,Z3774⟩,⟨Z804,Z1659,Z2666,Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,(R u98 Z1944 98),(R u60 (R u59 Z3081 59) 60)⟩,⟨⟨(R u65 Z437 65),(R Z4097 u57 57),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1230,(R u98 Z2152 98),Z3553⟩,⟨Z670,(R (R Z1473 u31 31) u61 61),Z2369,Z3842⟩,⟨Z821,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3947⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4042 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z2020,(R Z3228 u125 125)⟩,⟨⟨Z517,(R Z4116 u43 43),Z517,Z517⟩,Z1288,(R u60 Z2240 60),Z3633⟩,⟨Z721,Z1513,(R (R Z2459 u47 47) u64 64),Z3897⟩,⟨(R u82 Z901 82),Z1794,Z2787,Z3965⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4060,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1156,Z2052,Z3335⟩,⟨⟨Z617,(R Z4135 u51 51),Z617,Z617⟩,(R u82 Z1332 82),Z2307,Z3735⟩,⟨Z781,Z1551,(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨Z952,Z1852,(R u128 Z2896 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4010,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R u34 Z1910 34),(R u60 Z2978 60)⟩,⟨⟨(R Z402 u71 71),Z4083,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1210,Z2106,Z3496⟩,⟨⟨Z656,(R Z4162 u57 57),Z656,Z656⟩,Z1428,Z2345,Z3808⟩,⟨Z808,(R u34 (R u1 Z1669 1) 34),Z2696,(R Z3934 u51 51)⟩⟩,⟨⟨⟨Z174,Z4029,Z174,Z174⟩,Z1065,Z1955,Z3177⟩,⟨⟨(R u65 Z450 65),(R Z4103 u43 43),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R u98 Z2160 98),Z3591⟩,⟨Z701,(R (R Z1495 u95 95) u125 125),Z2375,Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z2753,Z3951⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4046 u27 27),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),Z2029,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z604,(R Z4120 u43 43),Z604,Z604⟩,(R u18 Z1302 18),Z2254,Z3644⟩,⟨(R u7 Z735 7),Z1528,(R u128 Z2477 128),(R Z3901 u27 27)⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2794,Z3969⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4065,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2056,Z3382⟩,⟨⟨Z628,Z4140,Z628,Z628⟩,(R (R Z1388 u75 75) u95 95),(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨Z785,Z1623,(R u98 (R u82 Z2583 82) 98),Z3918⟩,⟨Z962,Z1880,Z2901,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4017 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u34 Z1922 34),Z3001⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,Z1214,Z2117,Z3521⟩,⟨Z660,(R Z1444 u124 124),Z2359,Z3817⟩,⟨Z812,(R u98 (R u65 Z1695 65) 98),Z2706,Z3939⟩⟩,⟨⟨⟨Z186,(R Z4034 u27 27),Z186,Z186⟩,Z1074,(R (R Z2006 u71 71) u111 111),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4107,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1268,Z2198,Z3613⟩,⟨Z707,Z1500,Z2379,Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),Z1779,Z2767,Z3956⟩⟩,⟨⟨⟨Z276,Z4051,Z276,Z276⟩,(R u82 Z1115 82),Z2041,Z3317⟩,⟨⟨Z609,Z4125,Z609,Z609⟩,(R u82 Z1316 82),Z2267,Z3684⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1534,Z2488,Z3905⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z2859,Z3973⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4069,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1186,Z2061,Z3445⟩,⟨⟨Z637,Z4145,Z637,Z637⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3761⟩,⟨Z790,(R (R Z1631 u31 31) u64 64),Z2636,Z3922⟩,⟨Z970,Z1887,(R u128 Z2905 128),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4021,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1051,(R u98 Z1937 98),(R u60 (R u59 Z3074 59) 60)⟩,⟨⟨(R u1 Z421 1),Z4093,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1222,(R u34 Z2137 34),Z3538⟩,⟨Z666,(R (R Z1469 u31 31) u61 61),Z2364,Z3829⟩,⟨Z816,(R u98 Z1732 98),(R (R Z2726 u55 55) u61 61),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4038 u27 27),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u18 Z1081 18),Z2011,(R u128 Z3217 128)⟩,⟨⟨Z498,(R Z4111 u57 57),Z498,Z498⟩,Z1277,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3618⟩,⟨Z717,Z1504,Z2446,Z3879⟩,⟨(R u18 Z887 18),Z1789,Z2779,Z3961⟩⟩,⟨⟨⟨Z288,Z4055,Z288,Z288⟩,Z1126,Z2045,Z3323⟩,⟨⟨(R Z613 u75 75),Z4129,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3703⟩,⟨Z777,Z1540,Z2537,Z3909⟩,⟨Z948,(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u7 Z356 7),Z4074,(R u7 Z356 7),(R u7 Z356 7)⟩,Z1191,(R (R Z2088 u43 43) u57 57),Z3460⟩,⟨⟨Z646,Z4152,Z646,Z646⟩,(R u60 Z1407 60),Z2332,Z3765⟩,⟨Z794,(R u128 Z1650 128),(R (R Z2646 u119 119) u123 123),Z3926⟩,⟨(R u82 Z999 82),Z1894,Z2948,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z1903,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z399,Z4080,Z399,Z399⟩,Z1200,Z2100,Z3491⟩,⟨⟨Z652,Z4158,Z652,Z652⟩,Z1423,Z2342,Z3801⟩,⟨Z805,(R u34 (R u1 Z1663 1) 34),Z2679,Z3931⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z4026,(R (R Z139 u71 71) u75 75),(R (R Z139 u71 71) u75 75)⟩,Z1059,(R u98 Z1948 98),(R u60 Z3085 60)⟩,⟨⟨(R u65 Z440 65),(R Z4098 u57 57),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1234,(R u98 Z2154 98),Z3560⟩,⟨Z671,Z1478,Z2370,Z3854⟩,⟨Z827,(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z3948⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4043 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),Z2021,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R (R Z536 u27 27) u43 43),(R Z4117 u43 43),(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R u18 Z1290 18),(R u60 Z2242 60),Z3635⟩,⟨Z722,Z1515,(R (R Z2460 u47 47) u64 64),Z3898⟩,⟨(R u82 Z902 82),Z1795,Z2788,Z3966⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4061,(R u7 Z307 7),(R u7 Z307 7)⟩,(R (R Z1176 u71 71) u95 95),Z2053,Z3337⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,(R u82 Z1334 82),Z2309,Z3738⟩,⟨Z782,Z1552,(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨Z953,Z1854,Z2897,(R Z3983 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4011 u57 57),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u34 Z1916 34),(R Z2990 u57 57)⟩,⟨⟨(R Z403 u71 71),Z4084,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1211,Z2109,Z3498⟩,⟨⟨Z657,Z4164,Z657,Z657⟩,Z1432,Z2356,Z3809⟩,⟨Z809,(R u98 (R u65 Z1689 65) 98),(R Z2697 u124 124),Z3935⟩⟩,⟨⟨⟨Z176,Z4030,Z176,Z176⟩,Z1069,Z1958,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4104,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,(R u98 Z2161 98),Z3594⟩,⟨Z702,(R (R Z1496 u95 95) u125 125),Z2376,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1770 u43 43) u51 51),Z2755,Z3952⟩⟩,⟨⟨⟨(R Z244 u71 71),(R (R Z4047 u27 27) u57 57),(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1109 82),Z2031,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z605,(R (R Z4121 u43 43) u57 57),Z605,Z605⟩,(R u18 Z1303 18),Z2256,Z3651⟩,⟨(R (R Z747 u31 31) u47 47),Z1529,(R u128 Z2478 128),Z3902⟩,⟨(R u82 Z909 82),(R u98 Z1826 98),Z2800,(R Z3970 u43 43)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4066,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2057,Z3417⟩,⟨⟨Z630,(R Z4141 u51 51),Z630,Z630⟩,(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3758⟩,⟨Z786,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3919⟩,⟨Z963,Z1881,(R u128 Z2902 128),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4018,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1043,(R u34 Z1924 34),(R Z3015 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4090,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,(R u34 Z2119 34),Z3524⟩,⟨Z663,(R Z1446 u124 124),Z2361,Z3823⟩,⟨Z813,(R u34 Z1720 34),(R (R Z2721 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4035 u27 27),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1075,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u128 Z3214 128)⟩,⟨⟨Z486,(R Z4108 u51 51),Z486,Z486⟩,Z1271,(R (R Z2217 u111 111) u123 123),Z3614⟩,⟨Z713,Z1501,Z2380,Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),Z1780,Z2768,Z3957⟩⟩,⟨⟨⟨Z281,Z4052,Z281,Z281⟩,(R u82 Z1119 82),Z2042,Z3318⟩,⟨⟨Z610,Z4126,Z610,Z610⟩,(R u82 Z1319 82),(R Z2270 u124 124),Z3686⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1535,(R Z2511 u51 51),Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1836 98),Z2871,Z3974⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4070,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1187,Z2062,Z3451⟩,⟨⟨Z638,Z4146,Z638,Z638⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2329,Z3762⟩,⟨Z791,(R Z1632 u64 64),(R (R Z2641 u119 119) u123 123),(R Z3923 u27 27)⟩,⟨(R u18 Z981 18),Z1888,(R Z2908 u119 119),(R Z3995 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1052,(R u98 Z1938 98),(R u60 (R u59 Z3075 59) 60)⟩,⟨⟨(R u1 Z423 1),Z4094,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1224,(R u98 Z2145 98),Z3539⟩,⟨Z667,(R (R Z1470 u31 31) u61 61),Z2365,Z3830⟩,⟨Z817,(R u98 Z1735 98),Z2733,(R Z3944 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4039 u27 27) u43 43),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1083 18),Z2013,(R u128 Z3218 128)⟩,⟨⟨(R Z509 u66 66),Z4113,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1280,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3619⟩,⟨Z718,Z1507,Z2448,Z3881⟩,⟨(R u18 Z891 18),Z1790,Z2781,Z3962⟩⟩,⟨⟨⟨Z289,Z4056,Z289,Z289⟩,Z1129,Z2046,Z3325⟩,⟨⟨(R Z614 u75 75),(R Z4130 u57 57),(R Z614 u75 75),(R Z614 u75 75)⟩,(R u82 Z1328 82),(R (R Z2299 u47 47) u61 61),Z3704⟩,⟨Z778,Z1545,Z2538,Z3910⟩,⟨Z949,(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64),(R Z3978 u57 57)⟩⟩,⟨⟨⟨Z391,Z4075,Z391,Z391⟩,Z1192,Z2091,Z3462⟩,⟨⟨Z647,(R Z4153 u51 51),Z647,Z647⟩,(R u60 Z1410 60),Z2333,Z3767⟩,⟨Z795,(R u128 Z1651 128),Z2647,Z3927⟩,⟨(R u82 Z1000 82),Z1898,Z2958,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),Z1904,Z2965⟩,⟨⟨(R Z400 u71 71),(R Z4081 u43 43),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1201,Z2102,Z3493⟩,⟨⟨Z653,(R Z4159 u57 57),Z653,Z653⟩,Z1425,Z2343,Z3803⟩,⟨Z806,(R u34 (R u1 Z1666 1) 34),Z2680,Z3932⟩⟩,⟨⟨⟨Z172,Z4027,Z172,Z172⟩,Z1063,(R u98 Z1949 98),(R u60 Z3091 60)⟩,⟨⟨(R u65 Z441 65),Z4101,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,(R u98 Z2157 98),Z3568⟩,⟨Z694,Z1481,Z2371,Z3858⟩,⟨Z828,(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3949⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4044 u27 27) u51 51),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z2025,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z565,(R (R Z4118 u43 43) u51 51),Z565,Z565⟩,(R u18 Z1296 18),Z2250,Z3639⟩,⟨Z723,Z1516,(R u128 Z2473 128),Z3899⟩,⟨(R u82 Z903 82),Z1796,Z2789,Z3967⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4062 u57 57),(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R Z1177 u95 95) u119 119),Z2054,Z3339⟩,⟨⟨Z621,Z4137,Z621,Z621⟩,Z1337,Z2311,Z3739⟩,⟨Z783,Z1606,(R u34 (R u18 Z2561 18) 34),(R Z3915 u57 57)⟩,⟨Z960,Z1866,(R u128 Z2899 128),(R Z3984 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4012 u57 57),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1025,(R u34 Z1917 34),Z2997⟩,⟨⟨(R Z404 u71 71),Z4085,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1212,Z2112,Z3505⟩,⟨⟨Z658,(R Z4166 u57 57),Z658,Z658⟩,Z1437,Z2357,Z3813⟩,⟨Z810,(R u98 (R u65 Z1692 65) 98),(R Z2699 u124 124),Z3936⟩⟩,⟨⟨⟨Z184,(R Z4031 u57 57),Z184,Z184⟩,Z1070,(R (R Z1979 u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z455 u75 75),Z4105,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1265,(R u98 Z2163 98),Z3595⟩,⟨Z703,(R (R Z1497 u95 95) u125 125),Z2377,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,Z2757,Z3954⟩⟩,⟨⟨⟨Z249,(R Z4049 u27 27),Z249,Z249⟩,(R u82 Z1113 82),Z2039,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z606,(R Z4123 u43 43),Z606,Z606⟩,(R u18 Z1308 18),Z2258,Z3680⟩,⟨(R (R (R Z771 u71 71) u75 75) u95 95),Z1532,(R u128 Z2480 128),Z3903⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z2801,Z3971⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4067,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,Z2058,Z3424⟩,⟨⟨Z632,(R Z4142 u51 51),Z632,Z632⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3759⟩,⟨Z787,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3920⟩,⟨Z964,Z1882,(R u128 Z2903 128),Z3992⟩⟩⟩,⟨⟨⟨⟨Z88,Z4019,Z88,Z88⟩,Z1044,(R u98 Z1932 98),(R Z3017 u124 124)⟩,⟨⟨(R u1 Z415 1),(R Z4091 u51 51),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,(R u34 Z2125 34),Z3525⟩,⟨Z664,Z1447,Z2362,Z3826⟩,⟨Z814,(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3941⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4036 u27 27),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u128 Z3215 128)⟩,⟨⟨Z488,Z4109,Z488,Z488⟩,Z1273,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3615⟩,⟨Z714,Z1502,Z2381,Z3877⟩,⟨(R u82 (R u65 Z864 65) 82),Z1781,Z2776,(R Z3958 u57 57)⟩⟩,⟨⟨⟨Z282,Z4053,Z282,Z282⟩,(R u82 Z1120 82),Z2043,Z3319⟩,⟨⟨Z611,(R Z4127 u51 51),Z611,Z611⟩,(R u82 Z1322 82),(R Z2275 u124 124),Z3688⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),Z1536,(R (R Z2512 u51 51) u57 57),(R Z3907 u43 43)⟩,⟨Z917,(R u98 Z1837 98),Z2872,(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4072,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1189,Z2063,Z3456⟩,⟨⟨Z639,(R Z4147 u57 57),Z639,Z639⟩,Z1394,Z2330,Z3763⟩,⟨Z792,(R u128 Z1645 128),(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨(R u82 Z997 82),Z1892,Z2946,(R Z3996 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4023 u43 43),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,(R u98 Z1942 98),(R u60 (R u59 Z3079 59) 60)⟩,⟨⟨(R u1 Z424 1),Z4095,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1225,(R u98 Z2148 98),Z3542⟩,⟨Z668,(R (R Z1471 u31 31) u61 61),Z2367,Z3831⟩,⟨Z818,(R u98 Z1736 98),Z2736,Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4040 u27 27),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z2016,(R u128 Z3219 128)⟩,⟨⟨(R Z510 u66 66),(R Z4114 u43 43),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1282,Z2223,Z3620⟩,⟨Z719,Z1509,(R (R Z2456 u47 47) u64 64),Z3895⟩,⟨(R u18 Z894 18),Z1791,Z2782,Z3963⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4058,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u7 Z1132 7),Z2047,Z3327⟩,⟨⟨(R Z615 u75 75),Z4132,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3706⟩,⟨Z779,Z1546,Z2539,Z3911⟩,⟨Z950,(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),Z3980⟩⟩,⟨⟨⟨Z392,(R Z4076 u57 57),Z392,Z392⟩,Z1196,Z2093,Z3465⟩,⟨⟨Z648,(R Z4154 u51 51),Z648,Z648⟩,(R u60 Z1412 60),Z2335,Z3769⟩,⟨Z796,(R u128 Z1652 128),(R u60 Z2664 60),Z3928⟩,⟨(R u82 Z1007 82),Z1899,(R (R Z2959 u123 123) u125 125),Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
