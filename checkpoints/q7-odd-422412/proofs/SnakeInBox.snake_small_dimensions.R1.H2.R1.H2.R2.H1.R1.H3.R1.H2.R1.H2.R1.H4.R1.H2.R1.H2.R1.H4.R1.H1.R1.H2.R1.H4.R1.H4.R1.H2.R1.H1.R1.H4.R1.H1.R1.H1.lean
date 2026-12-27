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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8707709976289488486540) (lf 1744981) (lf 3227973)) (node (lf 5570256915) (lf 9002857885867424759956) (lf 121510733389981) (lf 113259898847256)) (node (lf 6862900449933387776138) (lf 9298010295745849426076) (lf 68727060930605) (lf 131956428636256)) (node (lf 106113677861009) (lf 1053962173263995018) (lf 2072817) (lf 106113677861009))) (node (node (lf 110511187435657) (lf 62126769446957) (lf 5973401623) (lf 3539291)) (node (lf 954862087519248530) (lf 35737953542169) (lf 1585320401323032608) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 1745101) (lf 16175177905) (lf 6936696433977169445004)) (node (lf 127005875314855) (lf 1504246261309063238) (lf 3547567) (lf 127005875314855))) (node (node (lf 95118293049483) (lf 8855301943827363070096) (lf 119311441666201) (lf 3285391)) (node (lf 119309428007061) (lf 103916399648939) (lf 6913024039) (lf 113262180548666)) (node (lf 35736342749213) (lf 1035945575462789254) (lf 134156727894194) (lf 35736342749213)) (node (lf 15637749927) (lf 123709085573325) (lf 3522847) (lf 15637749927))) (node (node (lf 82209907429036952849055752) (lf 1482805) (lf 1810525) (lf 85771570872336)) (node (lf 87421711769747) (lf 68723839311925) (lf 131957033337000) (lf 123159127523406)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 843831) (lf 53330676293649)) (node (lf 129205167055019) (lf 8855446076609906966672) (lf 3326259) (lf 129205167055019)))) (node (node (node (lf 9799024774) (lf 97318524510375) (lf 7852433429) (lf 3162443)) (node (lf 14161191059) (lf 3825655831) (lf 139103322218653) (lf 1245208)) (node (lf 8043618171440365453450) (lf 1441187618913452064) (lf 139104127639725) (lf 131956831289446)) (node (lf 8265006124671490523280) (lf 7315628109) (lf 1974465) (lf 8265006124671490523280))) (node (node (lf 106507) (lf 97318524526737) (lf 118761685926086) (lf 3473761)) (node (lf 47830836387863) (lf 106115288719529) (lf 15101305041) (lf 119857371365406)) (node (lf 8117414155484147122316) (lf 118211393167559) (lf 132506789224625) (lf 8117414155484147122316)) (node (lf 127005875298439) (lf 13960339658) (lf 3457297) (lf 127005875298439))) (node (node (lf 774704907479523466) (lf 100617462112403) (lf 1794139) (lf 3506545)) (node (lf 972865490711117960) (lf 103366643826858) (lf 127558852821190) (lf 131953878499386)) (node (lf 53328528793625) (lf 7047094345) (lf 2007157) (lf 53328528793625)) (node (lf 12416524425) (lf 132505178595529) (lf 3309861) (lf 12416524425))) (node (node (lf 114910844690577) (lf 3825639445) (lf 53332555816989) (lf 113259361976336)) (node (lf 102814874558611) (lf 106115557187741) (lf 1630362445917274154) (lf 1687630)) (node (lf 123705863954589) (lf 120410416455883) (lf 1711436585663037532) (lf 123705863954589)) (node (lf 1053937981860438154) (lf 12470512451469814947858) (lf 3473723) (lf 1053937981860438154)))) (node (node (node (lf 13355786375) (lf 11812593830) (lf 14295916693) (lf 3162451)) (node (lf 945853788618653843) (lf 101167352135846) (lf 8265136760400524181660) (lf 105563585773596)) (node (lf 85837127663781805736280076) (lf 12953559225) (lf 1080994218401956012) (lf 138554169589866)) (node (lf 1482921) (lf 13758980237) (lf 3187075) (lf 1482921))) (node (node (lf 13624254603) (lf 132503030849705) (lf 1777753) (lf 3162467)) (node (lf 47832447049751) (lf 106115288604825) (lf 1013430876934635680) (lf 131951999451166)) (node (lf 1288047087694594070) (lf 118210990497927) (lf 7852679251) (lf 1288047087694594070)) (node (lf 7046766631) (lf 53331750412365) (lf 3244315) (lf 7046766631))) (node (node (lf 5301854225) (lf 133602810945683) (lf 1558295504352788506) (lf 3187075)) (node (lf 1269787) (lf 1548349) (lf 1908841) (lf 123158187999296)) (node (lf 35736342732825) (lf 15638012103) (lf 134706483601589) (lf 35736342732825)) (node (lf 58827831894059) (lf 132505178595473) (lf 3326247) (lf 58827831894059))) (node (node (lf 936845490254913676) (lf 12148170901) (lf 68725987057741) (lf 126453501706256)) (node (lf 120409073885339) (lf 139100906021037) (lf 129207851638955) (lf 1753174)) (node (lf 106113677910161) (lf 120410282221707) (lf 16980549869) (lf 106113677910161)) (node (lf 11879686315) (lf 133605361361107) (lf 3375425) (lf 11879686315)))) (node (node (node (lf 92918464454791) (lf 35737416622121) (lf 16443482325) (lf 3359067)) (node (lf 99516071190675) (lf 12282380454) (lf 9298167940976408625308) (lf 126454307012636)) (node (lf 121508719763613) (lf 869298094524989600) (lf 1657386792527724592) (lf 2064508)) (node (lf 10847144912192706764806) (lf 14832738445) (lf 3326211) (lf 10847144912192706764806))) (node (node (lf 909820593553113227) (lf 106114751766673) (lf 123709622509781) (lf 3359083)) (node (lf 48932092846101) (lf 1414163272303001642) (lf 15705358563) (lf 138550143057966)) (node (lf 1302682) (lf 127007486173319) (lf 134706483716275) (lf 1302682)) (node (lf 7046766601) (lf 62127843434513) (lf 3359007) (lf 7046766601))) (node (node (lf 3154370567) (lf 133603213598867) (lf 990912328639266970) (lf 3416479)) (node (lf 32437673615379) (lf 68723839311931) (lf 1621353597059530792) (lf 1572928)) (node (lf 53330676293661) (lf 14027399305) (lf 942183) (lf 53330676293661)) (node (lf 102815948431499) (lf 132506252353681) (lf 3522863) (lf 102815948431499))) (node (node (lf 5570207763) (lf 16443187381) (lf 123709890977949) (lf 85772107743256)) (node (lf 120407194820747) (lf 139100905906333) (lf 129207784521898) (lf 1785946)) (node (lf 106113677893785) (lf 129206509461643) (lf 16980484285) (lf 106113677893785)) (node (lf 11879686285) (lf 133605092909203) (lf 3522881) (lf 11879686285))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 5973385299) (lf 3293509)) (node (lf 5570453523) (lf 1499191) (lf 139103053766813) (lf 123155503644696)) (node (lf 8043492070650799079562) (lf 9298023808193998979228) (lf 132507057873101) (lf 1835104)) (node (lf 123705863905425) (lf 1053962173398212746) (lf 2072801) (lf 123705863905425))) (node (node (lf 900812294115631238) (lf 62126769446953) (lf 5839151127) (lf 3318163)) (node (lf 17044108140563) (lf 11511025036863824265240) (lf 1585320401054597152) (lf 102265185058846)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 132507057660081) (lf 8117288054694580748428)) (node (lf 100617059360903) (lf 114912858300615) (lf 3383707) (lf 100617059360903))) (node (node (lf 112710479093899) (lf 1466419) (lf 123709622493337) (lf 3375473)) (node (lf 119309428072601) (lf 103916399583387) (lf 128108608643271) (lf 123157785346106)) (node (lf 53328528793629) (lf 1646665) (lf 134156727763122) (lf 53328528793629)) (node (lf 12416589993) (lf 132505178595533) (lf 3178789) (lf 12416589993))) (node (node (lf 97316510998665) (lf 3825639475) (lf 53332555817045) (lf 86871082516496)) (node (lf 87421711769739) (lf 68723839311901) (lf 1925227) (lf 126457662455886)) (node (lf 88521357631641) (lf 1663051) (lf 712759) (lf 88521357631641)) (node (lf 129204361715851) (lf 8855446076609906933904) (lf 3211577) (lf 129204361715851)))) (node (node (node (lf 188423) (lf 96768768688294) (lf 14564368595) (lf 3359055)) (node (lf 12013756563) (lf 3691405351) (lf 139103053717661) (lf 138548666662936)) (node (lf 8043618172539877081226) (lf 1441187618913386528) (lf 130307900154029) (lf 1884262)) (node (lf 434217) (lf 14027432139) (lf 1843393) (lf 434217))) (node (node (lf 221195) (lf 132503030849709) (lf 14497276114) (lf 3490145)) (node (lf 30238650327059) (lf 106115288719513) (lf 15101304993) (lf 123155906297886)) (node (lf 8117414157133615890572) (lf 127007486189767) (lf 16174948529) (lf 8117414157133615890572)) (node (lf 819750800968704134) (lf 13960339654) (lf 3277077) (lf 819750800968704134))) (node (node (lf 918828892453707914) (lf 133602945179827) (lf 1558296054712647754) (lf 3342709)) (node (lf 972878685320454292) (lf 103366643826842) (lf 127558852821158) (lf 1523770)) (node (lf 35736342749201) (lf 7047159881) (lf 1675403390463148084) (lf 35736342749201)) (node (lf 15637881001) (lf 114912858284177) (lf 3326245) (lf 15637881001))) (node (node (lf 792721505079361672) (lf 7852204085) (lf 68725718605909) (lf 117657408552976)) (node (lf 120407060603027) (lf 103916399665309) (lf 1630361895557480490) (lf 138552290541646)) (node (lf 88521357598865) (lf 129206509478091) (lf 1711436585663037500) (lf 88521357598865)) (node (lf 1053944578930204810) (lf 120410953392339) (lf 3506491) (lf 1053944578930204810)))) (node (node (node (lf 13356032135) (lf 11745444006) (lf 14832836821) (lf 3342675)) (node (lf 1220629) (lf 101167352135846) (lf 9298167940976811344028) (lf 117658213859356)) (node (lf 121506840682651) (lf 12953559217) (lf 1135039063399170220) (lf 1966192)) (node (lf 1482925) (lf 14832771277) (lf 3227907) (lf 1482925))) (node (node (lf 11476885643) (lf 106114751783057) (lf 53332287348761) (lf 3342691)) (node (lf 84023517546404981246148614) (lf 864792845361676440) (lf 1859683) (lf 1294366)) (node (lf 10738720922) (lf 127007083520135) (lf 7852679219) (lf 10738720922)) (node (lf 3825606697) (lf 53331750412361) (lf 3375389) (lf 3825606697))) (node (node (lf 5301985297) (lf 102816619585683) (lf 121510733373595) (lf 3219847)) (node (lf 32437673631771) (lf 35738222026805) (lf 62129454243913) (lf 126456722931776)) (node (lf 53328528777241) (lf 13490512009) (lf 138554908754132) (lf 53328528777241)) (node (lf 102816082665643) (lf 132506252353741) (lf 3359023) (lf 102816082665643))) (node (node (lf 936845490254913672) (lf 16443154611) (lf 68725987057693) (lf 131951059927056)) (node (lf 102815008776339) (lf 139100906021021) (lf 129758144512202) (lf 138552827412566)) (node (lf 123705863954577) (lf 129206375243915) (lf 16980549853) (lf 123705863954577)) (node (lf 12684992683) (lf 133604958691475) (lf 3408193) (lf 12684992683)))) (node (node (node (lf 110510650499207) (lf 35737416622097) (lf 14832803989) (lf 3391835)) (node (lf 99516339658901) (lf 1515577) (lf 1843297) (lf 128653330300956)) (node (lf 103914386137229) (lf 178126521466952) (lf 1657386792259289136) (lf 103914386137229)) (node (lf 100617059377319) (lf 15906480269) (lf 3350935) (lf 100617059377319))) (node (node (lf 9887797121271134789642) (lf 106114751733905) (lf 119311441764505) (lf 3457387)) (node (lf 84628054252200188107210772) (lf 1414163272303001626) (lf 16242229475) (lf 105565330604086)) (node (lf 1318945) (lf 127008023044231) (lf 134706483585203) (lf 1318945)) (node (lf 11879653543) (lf 62128917192781) (lf 3408159) (lf 11879653543))) (node (node (lf 5301854215) (lf 837769598330101906) (lf 120960977617050) (lf 3539325)) (node (lf 32437673615371) (lf 68723570860085) (lf 132506789404873) (lf 138551351017536)) (node (lf 35736342700049) (lf 15638143177) (lf 942167) (lf 35736342700049)) (node (lf 129205167038635) (lf 8855446076609906966728) (lf 3162419) (lf 129205167038635))) (node (node (lf 3422740499) (lf 12685058197) (lf 139103053766869) (lf 86871619387416)) (node (lf 120409073901723) (lf 9298023808194401697964) (lf 1941613) (lf 138553095848026)) (node (lf 123705863938201) (lf 129207314768011) (lf 16980353213) (lf 123705863938201)) (node (lf 15906250925) (lf 133605361344659) (lf 3547567) (lf 15906250925))))) (node (node (node (node (lf 1204359) (lf 3288719403) (lf 6241853525) (lf 3342661)) (node (lf 10403094675) (lf 3825655859) (lf 123709890928797) (lf 128653061865496)) (node (lf 8043618172539944263826) (lf 1581121) (lf 132507057873069) (lf 138553498501216)) (node (lf 8265006124671624773784) (lf 6241755211) (lf 2072769) (lf 8265006124671624773784))) (node (node (lf 900812294652502150) (lf 62126769446929) (lf 12617969311018801217558) (lf 3375457)) (node (lf 17044108140551) (lf 106115288719541) (lf 12986944727638820388896) (lf 105563719991326)) (node (lf 8117414157133615939732) (lf 1630279) (lf 16175145169) (lf 8117414157133615939732)) (node (lf 127005875364007) (lf 114363102478534) (lf 3244301) (lf 127005875364007))) (node (node (lf 95118293082253) (lf 11289920813158069854226) (lf 123709622395033) (lf 3457393)) (node (lf 119309428007049) (lf 102816351084699) (lf 128108608413863) (lf 126456320278586)) (node (lf 18144022437905) (lf 5973286983) (lf 1099011914909499570) (lf 18144022437905)) (node (lf 11879653513) (lf 114912858316945) (lf 3195173) (lf 11879653513))) (node (node (lf 114908697043081) (lf 7852171315) (lf 53332555817037) (lf 102264245534736)) (node (lf 102815008792731) (lf 106115557187765) (lf 1630362445917470794) (lf 128656685744206)) (node (lf 88521357631633) (lf 58829979639883) (lf 1684408939645157430) (lf 88521357631633)) (node (lf 129205167022219) (lf 8855446076609772716176) (lf 3359035) (lf 129205167022219)))) (node (node (node (lf 319495) (lf 96768768688294) (lf 14832804051) (lf 3408207)) (node (lf 14161240211) (lf 3691405335) (lf 139103053652125) (lf 86871887822876)) (node (lf 1286173) (lf 1441187618644951072) (lf 1135039063399416012) (lf 138553901154406)) (node (lf 160532187676712) (lf 14832738507) (lf 138554573062336) (lf 160532187676712))) (node (node (lf 10403029131) (lf 106114751783081) (lf 14497276102) (lf 3514795)) (node (lf 47830836371475) (lf 101717107875993) (lf 15101272273) (lf 126454441230366)) (node (lf 1302559) (lf 113812943986823) (lf 1085497268139327664) (lf 1302559)) (node (lf 1035923583082487942) (lf 13893189830) (lf 3277079) (lf 1035923583082487942))) (node (node (lf 5301739527) (lf 102816485367955) (lf 1558296054712647706) (lf 3252619)) (node (lf 972878685320454280) (lf 103366643761306) (lf 127558852591782) (lf 138550948364346)) (node (lf 53328528793617) (lf 14027399367) (lf 139104664576213) (lf 53328528793617)) (node (lf 15637749897) (lf 132506252353743) (lf 3162407) (lf 15637749897))) (node (node (lf 936836693155217544) (lf 12416622771) (lf 68725718605853) (lf 119856431841296)) (node (lf 102814874558603) (lf 139100906021045) (lf 130307900334251) (lf 128657222615126)) (node (lf 106113677910169) (lf 113813212455051) (lf 1711436585662906428) (lf 106113677910169)) (node (lf 3288702989) (lf 133605092925651) (lf 3522875) (lf 3288702989)))) (node (node (node (lf 108862792335495) (lf 1450033) (lf 16443449557) (lf 3359063)) (node (lf 10182981059645284720658) (lf 12349530290) (lf 9298167940976811278492) (lf 119857237147676)) (node (lf 121506572230797) (lf 12953526449) (lf 1657386792527921232) (lf 138554572243056)) (node (lf 12081004712) (lf 15906513101) (lf 3260675) (lf 12081004712))) (node (node (lf 13624369291) (lf 132504104607919) (lf 53332287234073) (lf 3211625)) (node (lf 1253401) (lf 1531963) (lf 194621209362531) (lf 138549069316126)) (node (lf 10738720922) (lf 127008023109831) (lf 7718199347) (lf 10738720922)) (node (lf 7046832169) (lf 62128917192783) (lf 3490077) (lf 7046832169))) (node (node (lf 3154370571) (lf 133603213631667) (lf 120410684874907) (lf 3375485)) (node (lf 50029859676187) (lf 35738222026797) (lf 62129454243881) (lf 128655746220096)) (node (lf 35736342732817) (lf 14564335817) (lf 134706416484532) (lf 35736342732817)) (node (lf 96218878664843) (lf 123709085556881) (lf 3408175) (lf 96218878664843))) (node (node (lf 7674638256168252833928) (lf 12685090997) (lf 123709890978005) (lf 1179664)) (node (lf 120407194820755) (lf 106115557138589) (lf 129758144512170) (lf 123159932829786)) (node (lf 123708011454623) (lf 129207314800843) (lf 16980549821) (lf 123708011454623)) (node (lf 15906218155) (lf 133605361377491) (lf 3473729) (lf 15906218155)))) (node (node (node (lf 110511187370119) (lf 62126769446959) (lf 1761367) (lf 3473755)) (node (lf 117108525703317) (lf 35737953558581) (lf 1585320401323098192) (lf 131951865233436)) (node (lf 121506572181645) (lf 1679561) (lf 16175177961) (lf 121506572181645)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 3482023) (lf 127005338443943))) (node (node (lf 86321394720907) (lf 132504104607889) (lf 123709622509769) (lf 3506539)) (node (lf 119307817394325) (lf 1414163272302936090) (lf 16242262243) (lf 1490998)) (node (lf 18144022470681) (lf 963883583378350214) (lf 133605898215603) (lf 18144022470681)) (node (lf 12416524455) (lf 62128917192777) (lf 3473695) (lf 12416524455))) (node (node (lf 5301985311) (lf 1089973376486105234) (lf 120960977551514) (lf 3383707)) (node (lf 50031738740763) (lf 68723570860077) (lf 132506789404841) (lf 117661569302606)) (node (lf 53328528744465) (lf 14564270217) (lf 942135) (lf 53328528744465)) (node (lf 129204227498123) (lf 8265082710607389065360) (lf 3277107) (lf 129204227498123))) (node (node (lf 5570224147) (lf 16443220149) (lf 121510733455517) (lf 102264782405656)) (node (lf 120409073868947) (lf 9298023808194401697948) (lf 68727060930667) (lf 126458870415456)) (node (lf 106113677893777) (lf 981897982156300426) (lf 139104664395965) (lf 106113677893777)) (node (lf 15906349229) (lf 981902380739747986) (lf 3178821) (lf 15906349229))))) (node (node (node (node (lf 1204363) (lf 1360113478899417126) (lf 5973385237) (lf 3211591)) (node (lf 12013707411) (lf 3825655847) (lf 123709890863261) (lf 131951596797976)) (node (lf 8043618172539944263818) (lf 1441187618913452080) (lf 139104127639757) (lf 128658296356966)) (node (lf 8265006124671624773776) (lf 5436448781) (lf 1974497) (lf 8265006124671624773776))) (node (node (lf 1138699) (lf 106114751783085) (lf 119311441748167) (lf 3408225)) (node (lf 30238650343447) (lf 101717107974297) (lf 15101305049) (lf 113260301500446)) (node (lf 8117414157133615939724) (lf 12027736546106405347334) (lf 16175145137) (lf 8117414157133615939724)) (node (lf 127005338427527) (lf 114363102478534) (lf 3162383) (lf 127005338427527))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 1008925627771322520) (lf 3482023)) (node (lf 828750302635262088) (lf 846779546229620890) (lf 127008828350631) (lf 128655343566906)) (node (lf 35736342749209) (lf 5973352521) (lf 133605831098546) (lf 35736342749209)) (node (lf 15637815465) (lf 123709085573321) (lf 3260709) (lf 15637815465))) (node (node (lf 114910844559497) (lf 4094107701) (lf 68725987057755) (lf 105562780467216)) (node (lf 120407194837147) (lf 106115557187757) (lf 1630362445917470762) (lf 131955220676686)) (node (lf 106113677910173) (lf 12175256455500821782538) (lf 2072701) (lf 106113677910173)) (node (lf 837765199746654346) (lf 1728595) (lf 3391803) (lf 837765199746654346)))) (node (node (node (lf 11208302727) (lf 11812593834) (lf 16443416787) (lf 3457359)) (node (lf 14161436819) (lf 101717107957927) (lf 9298167940976811344076) (lf 102265050841116)) (node (lf 85837127663781805736280084) (lf 11806208974138999439392) (lf 1135039063399415980) (lf 1917034)) (node (lf 1417385) (lf 15906480331) (lf 3162371) (lf 1417385))) (node (node (lf 11476770955) (lf 97318524493969) (lf 14430126278) (lf 3539297)) (node (lf 30238650327047) (lf 106115288703129) (lf 15101272225) (lf 128653464518686)) (node (lf 2080595991) (lf 127008023060679) (lf 1990771) (lf 2080595991)) (node (lf 3825541159) (lf 1712209) (lf 3522841) (lf 3825541159))) (node (node (lf 3154370577) (lf 133603213615283) (lf 1558296054712582170) (lf 3342711)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 127008761233574) (lf 113262583201856)) (node (lf 53330676293663) (lf 14564270279) (lf 139104664576181) (lf 53330676293663)) (node (lf 1400875) (lf 123709085573265) (lf 3309863) (lf 1400875))) (node (node (lf 936845489248239752) (lf 12685058227) (lf 68725987057749) (lf 123154966773776)) (node (lf 120407060603019) (lf 103916399599773) (lf 130307900137643) (lf 131955757547606)) (node (lf 123705863954585) (lf 129207314784459) (lf 1711436585126035516) (lf 123705863954585)) (node (lf 7315234829) (lf 118211795902611) (lf 3350935) (lf 7315234829)))) (node (node (node (lf 84122371432583) (lf 35737416622125) (lf 14564368533) (lf 3211609)) (node (lf 86321931657363) (lf 12349530278) (lf 9298154428528259072156) (lf 123155772080156)) (node (lf 121508719730843) (lf 12953526433) (lf 1657386792527921200) (lf 1982578)) (node (lf 1368103) (lf 15906611405) (lf 3293443) (lf 1368103))) (node (node (lf 13624500363) (lf 132503030849681) (lf 12691760790363645214744) (lf 3342697)) (node (lf 31337759301653) (lf 33539064422427) (lf 133606435250403) (lf 1425454)) (node (lf 1310879) (lf 118211393151111) (lf 134706483716307) (lf 1310879)) (node (lf 7046897705) (lf 53331750412305) (lf 3522845) (lf 7046897705))) (node (node (lf 5301854219) (lf 133602945163411) (lf 120960977617098) (lf 3391869)) (node (lf 50031738724379) (lf 35738222026781) (lf 62129453998121) (lf 131954281152576)) (node (lf 53328528777233) (lf 15638077641) (lf 138554908508340) (lf 53328528777233)) (node (lf 129204361732267) (lf 123709085524113) (lf 3457327) (lf 129204361732267))) (node (node (lf 1543675923) (lf 12416622741) (lf 123709890977997) (lf 138548129792016)) (node (lf 102815008776331) (lf 106115557073053) (lf 129758144315562) (lf 128657491050586)) (node (lf 88521223381137) (lf 120410416439435) (lf 16980484317) (lf 88521223381137)) (node (lf 12685025453) (lf 120410953375891) (lf 3506497) (lf 12685025453)))) (node (node (node (lf 92919001391241) (lf 62125695688721) (lf 5973401683) (lf 3490139)) (node (lf 954862087250813074) (lf 35737953558553) (lf 1585320401323098144) (lf 1277980)) (node (lf 121508719730837) (lf 1745097) (lf 132507057856721) (lf 121508719730837)) (node (lf 100616656707719) (lf 1695823) (lf 3514795) (lf 100616656707719))) (node (node (lf 95117487743115) (lf 8855301943827497320616) (lf 123709622509721) (lf 3539307)) (node (lf 101715094446217) (lf 1414162721943142426) (lf 1892455) (lf 105565599039546)) (node (lf 18144022470673) (lf 1035941177416278150) (lf 134156727894226) (lf 18144022470673)) (node (lf 11342766217) (lf 62128917192721) (lf 3490079) (lf 11342766217))) (node (node (lf 9961593105863934033926) (lf 1089973376620322962) (lf 120410617757850) (lf 83572547584016)) (node (lf 85231410240267290920763402) (lf 68723570860061) (lf 1080992019110232232) (lf 119860592590926)) (node (lf 53330676293657) (lf 15638012041) (lf 843863) (lf 53330676293657)) (node (lf 102816082649227) (lf 8855378520966094717072) (lf 3309875) (lf 102816082649227))) (node (node (lf 3422773267) (lf 16443154581) (lf 139103053766861) (lf 105563317338136)) (node (lf 120409073868939) (lf 9298023808194401632412) (lf 62129722712109) (lf 128657893703776)) (node (lf 123705863938193) (lf 1053955576194228362) (lf 1139544861982818492) (lf 123705863938193)) (node (lf 15906218125) (lf 1089990970819895442) (lf 3195205) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe8238dc3f50851 0x1c0c374871d876a 0x14ec215471f8e26 0xd541914721852a) (w 0xeb41d5836b0e47 0xeb41a683a88e4b 0x1ca62af86f08e4f 0x1af2395c3290859)) (q (w 0x19742dc472d8ac2 0x1cbe32e85f08b73 0x53c398c0dd0261 0x1cce37c86b30d96) (w 0x17e239ac3c50751 0x34416545f98b42 0x1ce61aa84468e6f 0xeaa39dc4b70991))) (q (q (w 0x1c94216473d86ae 0x110419147258a9a 0x1d0632e85d28e7f 0x17923a1c5b90c49) (w 0x1d1631285e58cba 0x1d1e38483bf0ce1 0x63430186230b91 0x1cb438545c98636)) (q (w 0x6b2396c3350c07 0xa540de819503ae 0xcdc19a872d0532 0xc8c1b5857109ee) (w 0xdac27985390652 0x15c439283290646 0x132229cc54f0a9a 0x174a392c32b0e7a)))) (q (q (q (w 0xdd422b45d38e5e 0x14e629c86f08e93 0x13823a5c29b0529 0xcdc1d6474d8382) (w 0x1d461fa84568e9f 0xeac3a9c38b0e45 0x1d5e1c583aa8eab 0x1c3a3acc65d0c85)) (q (w 0xf2c19145398a72 0x95c14a475b878a 0x17062d085c08ebb 0xa523afc1e10425) (w 0xebc1d5476184aa 0x1d9612a82c88ec7 0xc8a3b3c21d0619 0x12dc279836b0e4a))) (q (q (w 0x157c38585710a9a 0x1c2a29cc70f0a72 0x3d422d47258e52 0x1da62b186bc8e53) (w 0x1d541d6476b8de2 0x13340e582928eab 0x52c337476d8342 0x69c266476f829e)) (q (w 0x1dce12c80088ee3 0x4da3bac3cf0755 0x19442ed477782e6 0x176e0c682450b86) (w 0xfb421584150a7d 0x1dee16c83068ef3 0x1dea3bec2790aad 0x174e10e82070ba6))))) (q (q (q (q (w 0x10b23bfc00f0049 0x83a3c0c34d06aa 0x17c23c1c1d70456 0xc5c09b47858bca) (w 0x1e260d284ca8f0f 0x1e2e32b86590c4d 0x18aa3c6c2f30595 0x1e462fb878f8c5a)) (q (w 0x191c30747938942 0x1e563a184a08c1f 0x1e5e32b86590be5 0x18943ccc65d0c31) (w 0x1e762cf85ea8f37 0x187a3cfc6590bcd 0x1e6432a479d8f3a 0x1e8e3c9830a8f43))) (q (q (w 0x6342d586410b8d 0xf1c1914095812a 0x10ec39f45ab88ee 0x175e2ce85d68b8f) (w 0x41239fc7410ca9 0xc8a082c107000e 0x90c15d41078782 0x185632e86148f4b)) (q (w 0x83a2ecc5a10bb1 0x69414c47a783aa 0x11fe23f83228f53 0x16fa32bc6590cad) (w 0x194c2e2459f8b3e 0xc6a2dfc18d0bc6 0x10fc3b545c58bfa 0x6342cd85ca8bc7)))) (q (q (q (w 0xb2414782128b37 0xcc16445cb83a6 0x1e4418547ab8596 0x1ebe0f0820c8f5b) (w 0x13da3d8c0f70271 0x1e2c25247b383c2 0x1ed625b84f4894b 0x182a3dbc1a50421)) (q (w 0x1ee6312860b8cba 0x151a3ddc6590c35 0xcd41d547bd896e 0x1f0619483aa8f7f) (w 0x1f0e0ce84dd0999 0x9ec20d811f0141 0x1f161bb8456823f 0x1a823e3c1a50425))) (q (q (w 0x1a623e4c2d905ae 0xa8a3e5c6c505ae 0x9c405042a38b7e 0x1f360ef820e8b7f) (w 0x10ec3e7c3ef0855 0xb9412382c88fa3 0x1f5612982948fa7 0xeb41aa838b07c9)) (q (w 0x167432243558756 0xd427b84bc8faf 0x1c1423686f48fb3 0xe5428947db8d2e) (w 0xc7c19083e48fbb 0x197632e863887cb 0xaf23efc3390755 0x1aa3f0c2df03a2)))))) (q (q (q (q (q (w 0x1d6431c47e3805e 0xeaa31cc4e70a2e 0x58c0994759866e 0x1f9e3cb83088fcb) (w 0xb2a3f4c1cb06c1 0x83a3f5c26d04ea 0x1e1415d47ed83a6 0x163a3f8c3090fdf)) (q (w 0xd7401147f38ca2 0x16442c780008feb 0x16461a683408b1f 0x223fbc1670269) (w 0x16441d447f981ea 0x7c40f54591875a 0x179c32c85d48ff7 0x126620684988bab))) (q (q (w 0xaf22f3c29f0d11 0x74435b47fd8f0a 0xdc16747ff8d96 0x200e1e483229003) (w 0x19522d0c5a10bd9 0xde41d645ed8bca 0xcc01a84f8900b 0x73c27d84f4900f)) (q (w 0x16762ce85f49013 0x1912405c1e1041d 0x87c103459d8b3a 0x115c23d847e8c8b) (w 0x11fe07e845a88f7 0x17a4406c6470c75 0x20460fb820e901f 0x6ec107481383e6)))) (q (q (q (w 0x13a440782bc902b 0x205e11d806a901f 0x14421e4c3c90755 0x194430845118a46) (w 0x194430446118bfa 0xd9e18d83670bfa 0x117a2d5c4750b55 0x13f42b7460986ea)) (q (w 0x206e19583aa9033 0x10ac19484390645 0x10f4395481d885e 0x207e13c82b28e57) (w 0x1462410c3f508bd 0xcd41d6482389fa 0x209e23b8322904b 0x115a414c47508ad))) (q (q (w 0xb7c348482b88ee 0x20be009842e905b 0x10ac418c4130645 0xe9a419c3930f02) (w 0xcc10748358026 0x20e6009842c906f 0x90241dc0f50271 0x10e421642418326)) (q (w 0x20fe02986ce907b 0x210621c843d0645 0xaca421c337085d 0x10341914845831e) (w 0x212623a8826908f 0x84a425c0350751 0xf1c083484d83c6 0xf1e0de81ac820f))))) (q (q (q (q (w 0x214614c884f852a 0x168e2d186550add 0xc6c00087f30bf9 0x1fce13e85568bfb) (w 0x95414c457d8afa 0x215612a82ce90a7 0x127a42bc2e70599 0xc8424a47ad8f5a)) (q (w 0xefc25144938926 0x19263168648892b 0x10b242cc3f50855 0x106429f485b8b8e) (w 0x217e1f8845b10bb 0x10aa430c3750749 0x127a431c42f069e 0x116a432c1310e86))) (q (q (w 0x4c2433c45f071a 0x9542a348698152 0x21b626384ba90d7 0x16ea437c2490529) (w 0xd3426646598cb2 0xd41bf487186ae 0xc22439c45b08ae 0x14ec2aa487585c6)) (q (w 0x168c30c453b84e6 0x13f427245558896 0x441a980248b47 0x186a43cc1c910ef) (w 0x113c398861b8cb2 0x110c191465981ba 0x3542274443888a 0x191c30e444586ca)))) (q (q (q (w 0x13ac225863b8c76 0x9f4164487b86ca 0x1d0c251487d84e6 0x2206069813090ff) (w 0x150a441c335085d 0x205410948858a72 0x162c2c18302902b 0x22261b183a8910f)) (q (w 0x222e226879b093d 0x18aa446c16b026d 0x9542a0462b8c92 0x223e07281348c93) (w 0x1ee625187b90741 0x4c2448c5c110d1 0x79442a487f90fe 0x68426e84ca9127))) (q (q (w 0x225e313849e912b 0x22660cf82ad052d 0x31a302c6050635 0xebc250489b802e) (w 0x15a244ec3a90c4a 0x7943b9489f8f16 0x1d0e3a181309143 0x228e31785f910e9)) (q (w 0x127a452c13b0269 0xb7c15d48a39146 0x22a620a842a914f 0x14fc2a382730aad) (w 0x1282456c4b71157 0xe541d448af8f36 0x22ce05881309163 0xa4a45ac1c3052d))))))) (q (q (q (q (q (q (w 0x68426548b78552 0x1806300831a9173 0xcf245dc6250939 0x133a45ec4cb0026) (w 0x1d3426748bf8672 0x9f4165474d8992 0x230e1bc83a89183 0xd8c27b48c58012)) (q (w 0x37415f48c7839e 0x20ae1b7882a9193 0x113a26fc1c109bd 0x10c421548cb81ba) (w 0x1846308831a919b 0x117a30fc62d0c3d 0x1cbc30c48cf81fe 0x1cbe21c842a8c33))) (q (q (w 0x13d4279803706f9 0x234e19a842891a3 0xc3246ac5ed0ad9 0x6fc3bf429f853e) (w 0x21e04385be8eff 0x22bec4190af9 0x166400045978b2e 0x164e2c980008b33)) (q (w 0x632000c5950001 0x17fc18d418d8b86 0x159632785648637 0x16d22cac6470b51) (w 0x17ec2d745a98c5a 0x16d62fd85b68b5f 0x169a2dbc6510c61 0x19442e645a78ca2)))) (q (q (q (w 0xc6e329831a8b7f 0x18022c9c64d0b25 0x190400045c38c9a 0x165e31185968003) (w 0x17822e6c5ef0ba1 0x17bc2cc45d18bde 0x14ee207853a8b33 0x20a2288c3950a21)) (q (w 0xcc3ec45e187d6 0x17ee3dd860c8bdf 0xea22ffc0d7114d 0xb5c184460186da) (w 0x188e01981e88c1b 0x7a2316c00510a1 0x18c616782cb03e6 0x13a2320c007011a))) (q (q (w 0x167428c42b7856e 0x1936206885c8c8f 0x193e2a0840f0a8d 0x35c2b787a1089d) (w 0x4d2328c2df08da 0x11b4222465381c6 0x1f6604783fc888b 0x7a2414c1a9052d)) (q (w 0x191c18541e98f56 0x21761f385428c8f 0x1408448a78486 0x2366121874a91af) (w 0x10ba46dc43f0855 0xcec21748dd87f2 0x23862fc830891bf 0x1552471c7a10899))))) (q (q (q (q (w 0x1132472c4fd06ca 0x238c2b648e78c36 0xc3a471c2df01ae 0x144a187c65b0bf2) (w 0x23ae27c88e983ea 0x90c14a48ed89e6 0x5be0b7813691df 0x17fa471c46d11c5)) (q (w 0x11b429a853111aa 0xd8c068845c8a63 0x23561ba88ec8a6b 0x146a476c3e70855) (w 0x1132478c30d0b3a 0x18b2479c0d508da 0x21404f462d811e 0x1eb247ac12b024e))) (q (q (w 0x18441f448f782b2 0x122c24683228c23 0x23e60af83088917 0x23ee19283e70851) (w 0x132238ec71d0896 0x113247ec32f09b6 0x12dc27948ff87ce 0x240e197842c9203)) (q (w 0x24162a683ed0a7d 0x92c483c54f0a81 0x242e0d082969213 0x2436077837b08b9) (w 0xdbe281836f09e5 0x1b2487c2f50329 0xe1427249118722 0x166c31b43858712)))) (q (q (q (w 0x18de19784288713 0x15b4489c78b093d 0xb64470862e922b 0x6a419984ce922f) (w 0x133c1a884ca8667 0x246e16b88f69233 0x12dc480838d11a1 0x247e19d842c923b)) (q (w 0x4c2490c3310859 0x93c2a047958f2a 0x3b4166454f8a9e 0x249606887a49247) (w 0xb32320c08f0c81 0x1eaa493c2e703b6 0x954149492984aa 0x239e47381309257))) (q (q (w 0xc22496c59b0c95 0x11f4191492f8536 0x23a2240c48108fb 0x23a627984f9072e) (w 0x15ba498c1650269 0x11cc16f84a10f16 0x132400981aa8f17 0x9b412e49338996)) (q (w 0x6a449ac299052e 0x24e62058752926f 0x1e2a49dc50309e5 0xe4c391493d89f6) (w 0xb6418447238826 0x2506075845a927f 0x4da4a1c2d90615 0x7c06649458276)))))) (q (q (q (q (q (w 0x1eb616c87ac928f 0x15b24a4c13b00d9 0x76c16447e78fce 0xfec2a3494b84aa) (w 0x182c3cc871c929b 0xe3c22b471d8c4a 0xe4c191494f872e 0x254e12a82ca92a3)) (q (w 0x15024aac04500d5 0x11323ecc53f0fb2 0xcd42644957825e 0x256e0fa81e692b3) (w 0x103e20c840f0e91 0x24ea4aec62b0a31 0xf9c217493b86d6 0x258618f849092bf))) (q (q (w 0x166e11082230b35 0x20c2131c2630bb5 0x24b42a54963871a 0x25961fc842a925b) (w 0x259e1fd80fd08bd 0x1cd24b4c3350859 0xdac1d2473586d6 0x200e1e1880292d7)) (q (w 0x25b646987bf07da 0xc8a4b7c259059d 0x211a4b8c4b9120a 0x90c2a04847871a) (w 0x25d6421800892e7 0x128a4bbc1a9117d 0x25023b1c78f0ec6 0xce4266497987f6)))) (q (q (q (w 0x102c1ff497b8352 0x25fe046888292fb 0x2606264835b0e99 0x146a4c1c3950645) (w 0xca439249858c56 0x1dcc16549878656 0x262e3ce82bc9313 0x12524c6c2430525)) (q (w 0x128a4aec3bf12ba 0x71c2704985930a 0x35c226498f86b6 0x1d3625b874c9323) (w 0x78410881a70971 0x265619b842c9327 0x265e27b8521041d 0x1daa3d6c4670f59))) (q (q (w 0xf443df472d8e5a 0x266e39683ac9333 0x101c13480790129 0x11340d981ed0172) (w 0xc241858111021e 0x18942fc85b50f32 0x113204ac2d70c5e 0x2205cc79911da)) (q (w 0x10fc21641ed81c2 0x101e23988a284d3 0x250a451c1e1059d 0x13e2476c4670f26) (w 0xf141c0499d896e 0xb7c2b7499f875a 0x10b420587549343 0x4da4d1c843066e))))) (q (q (q (q (w 0x5a409b49a582ce 0x7b607181ec934f 0x208a4d4c1e5059d 0x36c2cc459d8b3a) (w 0x9ac2b640d981b2 0x63206dc2e10612 0x250a10cc2170432 0xc8a135c2d90ffa)) (q (w 0x246a170c487090a 0xa84184491b88d2 0x9bc16742a185a6 0x11a444549ab859a) (w 0x1054205853e935b 0x26c60f18038935f 0x23b24d9c237041d 0x26ba476c1610436))) (q (q (w 0x14ac10749b5896e 0x209e2098826936f 0x1fee10887fb0425 0x132a4dcc2370421) (w 0xe2c1c049bb833a 0x127c3cd844a937b 0x270612782c8937f 0x3dc4e1c0f30011)) (q (w 0x13d41c7837c938b 0x96416549c789f2 0x1c40e288769393 0xbdc48749cb80da) (w 0x49c042812a921f 0x240425b88ea939b 0x273e0ce820c91d7 0x2746166808b0591)))) (q (q (q (w 0x6524e9c0d70fc1 0xc8a4eac2af0562 0xe5c27b49d78656 0x276e0ab868c93b3) (w 0xb7c3f085ed1031 0xefc25288188bdb 0x1f8617187e6894b 0x116a3f3c4270ea9)) (q (w 0xc2a4eec3230826 0x25f421649df8ffa 0x1174206895093c3 0xeb41d4834d08be) (w 0x14fc139825a92a3 0x26f41d549e38a8e 0x24e421649bd875a 0xd3c19f49398756))) (q (q (w 0x151a4f2c42f0856 0x9cc2a349e787ea 0x151a4f4c3f50a7e 0x27ae1fa89e904b6) (w 0x27724f6c0c3088d 0x16744a149dd90ce 0x854107459d844a 0x27c60d187fa93df)) (q (w 0x25424f9c1a5052d 0x7040d549f586ee 0xc2a264c4c9099e 0x10b24fbc2d702aa) (w 0x27e619b88430816 0xae23fcc0f90ff1 0x256c27945d58baa 0xd6c266495b89f2)))))))) (q (q (q (q (q (q (q (w 0x27f6197832293f7 0x230a4ffc4730bd9 0x17641034a01875e 0x281610f88229407) (w 0x220a14fc21d053d 0x24e619a88251272 0x13aa3f3c40b0fcd 0x14c3374a0786c6)) (q (w 0x282e16f869c9413 0x2772506c1fd0a25 0x2776217842b065e 0x250a3e0c7810f81) (w 0x65c4c64a0f8436 0x17642d082070572 0x27ee19589fa931b 0xa54508c08b0271))) (q (q (w 0x28561e783a89427 0x285e10982c50531 0x286627a838f09f1 0x286e029805d0cc5) (w 0x286c353804f0cd1 0x1d250ec06f1437 0x5343334a1f808e 0x127a510c6d10d4a)) (q (w 0x141427a4a2388e6 0x289e50d86b6944b 0x286427a8a0d0599 0x8b41138194941b) (w 0x11b418788189453 0xa62187c2e302aa 0x193c3be4a2b8346 0x161c3684a2d8a82)))) (q (q (q (w 0x28c60458298945f 0xb32519c22b0421 0x246419e4a359026 0x28e625b84ce946f) (w 0xb2251dc4b70995 0x2342a14a3d84ea 0x70c0de820c947f 0x290e20683fc9483)) (q (w 0x1fea00ec01d0191 0x13d2522c21303ae 0x74c51a4a478a12 0x28f61368a3c946b) (w 0x29261db83bf0dcd 0x1a8623384690d41 0x842361c9c50d85 0x9b414c4a4b8346))) (q (q (w 0xe861b283a0949b 0x2792527c0e10265 0x4c4f04a5187f2 0x219c1bf4a53905e) (w 0x119c445437f88be 0x295e1f7832294ab 0x1a8434a84730df5 0x1bee02986748d43)) (q (w 0xb2252cc4fd12b9 0x69c1094a5b85da 0x271e0f089c694bb 0x125a42ec54910b9) (w 0x1f6a52fc31d063e 0x28fc4e446a18d42 0x28fe27e86ae8fb7 0xc8a530c1a70421))))) (q (q (q (q (w 0xb22531c3d507ae 0x75c51248119022 0x13d401b84f294cb 0xf8418e83e294cf) (w 0xf7619083dc87c3 0x3221f1c3b50941 0x29ae0c08a698042 0x113a536c0350201)) (q (w 0x3c422d4a6f86ca 0x6640c5824494e3 0x1fc2cb85cf0bbe 0x81c15c82bd001a) (w 0xc1c2f887410bca 0xac15e418b83a2 0x62c2f885978bca 0x165a0c5c1d1060e))) (q (q (w 0x744273430783a2 0xd6c1a7873a89cf 0x173e27089328b2f 0xa5a2efc18f03ae) (w 0x141fe4a738396 0xfe40044a75867a 0x29e6516829494ef 0xdf253dc29704b5)) (q (w 0x136c1914a7d8642 0x193c2ab4a7f8a06 0x64c17f4a818a82 0x89c10742fd85fa) (w 0xbfe1ab84e0844f 0xd5e34484330e05 0x1bc2518ca310265 0x12e42a3435786ae)))) (q (q (q (w 0x5b60b681369507 0x842542c1e3041d 0x4e2543c1c70382 0xcc4db4a89938a) (w 0xe0439349b79096 0x6740ca4a8b863a 0x1aaa547c4b9151b 0x1dbe3b7866302c2)) (q (w 0x33a548c0310095 0x5643d14a938136 0x10f441347a385ae 0x14460fd8510904f) (w 0x4da3b7c76f1441 0x1449b4a2182ca 0x1f6e12c87da926f 0xc3a298c2df0a61))) (q (q (w 0x35c04a430f844a 0xd42298380812b 0x2a5e0d18934952b 0x40600180050201) (w 0x22f639d84b71179 0x254246bc00311ad 0x1e3c24f4a9986ea 0x2a760cd81949537)) (q (w 0xcfc2164a9f8422 0x2a8e32b88189543 0x95c14c4aa58c4e 0x26f45458340954f) (w 0x2aae0a986909553 0x2ab6265891909c1 0x13d4279803703cd 0xe261c484d8955f)))))) (q (q (q (q (q (w 0x2ac614b81a30011 0x2ace27a8a190a25 0x164251bca37099d 0x2ac255ac00306f2) (w 0xd942284a139426 0x2ae61b284ea956f 0x8322a2c5510a89 0x7a43e9455183ae)) (q (w 0x28b20f4c2e50326 0x18ec27547d384aa 0x2a040d084b88c77 0x2af612a892b1577) (w 0x65255fc4871081 0x11b437c4ac1848e 0xd40814ac38d3e 0x14fa562c9d1059a))) (q (q (w 0x2942cc4ac787ea 0xbbc56040a58c0a 0xb1a564c2cf059a 0x1812163c2e901d2) (w 0xd3c4184acb8b36 0x2b12418c42b085e 0x7ec27a445388a6 0x71c5564acd9566)) (q (w 0x2b460cd8210959f 0x2b02569c0370751 0x2b5614a82970342 0x2176226885d0ad9) (w 0x652116c22d139d 0x192256bca3d1482 0xdc41048c19182 0x19042a14ad98066)))) (q (q (q (w 0x27460e989d08c83 0x203a56dc2a90329 0xd9437a480f83a2 0x14c3324add8dc2) (w 0x19661b2865895bf 0x2b860ab81530cbd 0x2b8e06b80dd0d19 0x116a572c04f0d65)) (q (w 0x2b9e1fa88671062 0x2ba61a8835b0e35 0x115a575c21b0615 0x2b641bd84f70aee) (w 0x78440a4aed87ea 0x291e0ed8a4695df 0xfec16784f110d5 0x1b824b3c0fd12ce))) (q (q (w 0x10543be4a099412 0x2bce10e830a95e3 0x148627a85211599 0x144a3c3c7870529) (w 0x10542a9439b8736 0x484023848e8aa7 0x17443254af5824a 0x174613282450a96)) (q (w 0x96a57bc1c3047d 0x71411f4af9800e 0x1d9257dc07100da 0x150a57ec2e703b2) (w 0x23c2154aff84aa 0x21160c988449603 0x1c2581c98b089d 0x4da582c1ff03f6))))) (q (q (q (q (w 0x166c3254b0782e2 0x192e2a489728b37 0x1d824b9c37b09f1 0x17541034b098fa6) (w 0x22fe0d388be8bab 0x1edc3c481a5159d 0x81c00681988f13 0x3a412682ca801b)) (q (w 0x14541a584a28333 0x2a1c5564acf877a 0x29cc5564b0b8996 0xd9a586c4cb14e7) (w 0x119c238846f076a 0x20460ef881086cf 0x20644118acf06cd 0x17dc32b87d70f1e))) (q (q (w 0x13f418585f30bea 0x6342df800c86cf 0x2b3e25b87248b7f 0x11fa587c3770e4d) (w 0x20041d4447f87f6 0xf44d848019096 0x2c4623384a09363 0xdd446a88b109e5)) (q (w 0x2c4e1bb83a89163 0x197415e853509d5 0x6a442944eb8bca 0x1fde07287f68a6b) (w 0x2c56281836b09ed 0xff258bc0131379 0x217258cc5470c9e 0x84242ec6570f76)))) (q (q (q (w 0xefc5884b1b833a 0x2c76057858e9623 0x1dc00583470bf9 0x15b41c380290812) (w 0x43c098849f0942 0x167c3c786550222 0xaec2f585e50b52 0xa616f80d308e6)) (q (w 0xaea03bc4691321 0xae21a3c309050a 0x1b72145c2070516 0x13ec273438780ba) (w 0x1d042f2828a89cf 0xa1414385d48517 0xb6414585f10ef6 0xa1e0558b1c850b))) (q (q (w 0x2172145c1810631 0x28da2cfc46701ba 0xcc4a845d5896e 0x1e942cf45fd89f2) (w 0xd94465459f81ba 0x1dee0eb84f68dbb 0x2c7618d8617086d 0x2c7e0f881fb09ed)) (q (w 0x13f4183836709d1 0xc2c2f8865d03a2 0x1742183c2d9043a 0x74415c40838106) (w 0xae403f826286cf 0x23bc15d407f857a 0x37418585f10bca 0xae60e588b884c7))))))) (q (q (q (q (q (q (w 0x4da2e8c4b71211 0x9d414948b982c6 0x95c4a6426f84de 0x253644484e891df) (w 0x1c5a549c2a71525 0x119c37c4b218ab6 0x1443674b238e32 0x2c9e02886e8964b)) (q (w 0x1fb2491c1df1245 0x7cc18147ed8452 0x1b82594c2cb059e 0x84435b4b2b80a2) (w 0x127c2118742965b 0x108447347439116 0x4a23a1c743083e 0x119c2b648e7805e))) (q (q (w 0x142e28584f6965f 0x1b92598c229041d 0x76c2854b3380ba 0x142e59586aa83b7) (w 0x292433483b50ce5 0x219606a88649493 0x19d2595c05d0dd1 0x179c35e4b35809e)) (q (w 0x179e2f386d8966f 0x1ad241fc83f0ccd 0x2b4259cc6eb00ba 0x22d41084b3b845e) (w 0x13c3334b3d8336 0xbb40ca4b3f8d4a 0x11a44324b4185e2 0x2d0e02e86b290cb)))) (q (q (q (w 0x2d161f187910ecd 0x23b25a3c0dd0e85 0x17435148ed876e 0xa6c14b46a38d82) (w 0xc2c10282bc9693 0x24aa102c5f70bd6 0x11c0364b4b8342 0x2d3e0228126969b)) (q (w 0x2d4600180050205 0x42a139c2730329 0x1b25a9c003000a 0x11c0914b558042) (w 0x2d3e17c8b4e96af 0x31a5acc09d0245 0x119c5a34b5b8136 0x2d7e37c871916bb))) (q (q (w 0x1c3a5b0c03d00d5 0xc19f4b638ffe 0x2d9e178894a96cb 0xd1a4a3c2ad128d) (w 0x16ec2dc879f0be2 0x2da61258294868f 0x26c0654b6b854e 0x2db64a38195054e)) (q (w 0x3b45b7c0e90011 0x164c2d880de96e3 0x58433040818102 0x2c8437840df82b2) (w 0x16c60d480088b27 0x93c1654b738972 0x1b9427e86e696eb 0x2de61f1871296ef))))) (q (q (q (q (w 0x23225bdc1430d21 0x18ec46548c983a2 0x7c40ca463b83a2 0x2df602e86ae83e3) (w 0x19ba354c05d0d51 0x2df4372450b8a16 0x1aa635486de8dcb 0x2df636581d10e1d)) (q (w 0x2dfe0a1814d0cc1 0x1be20d5c1ab1559 0x1c3c38c869f13a6 0x276c33149d38d96) (w 0x50c44049db96fe 0x2e0602786aa96ff 0x2e0e0a781490cfd 0x2e160a7815f0cf5))) (q (q (w 0x2e1e37c88650d3d 0x19e25c4c0a90d11 0x1a325c5c1490286 0x2e2e5c5867b02a6) (w 0x2e3637c80dd0d95 0x128437483b70ce9 0x2e460be8a1a971f 0x2b8433c815d0cc1)) (q (w 0x26740fa890082bb 0x2e4e5af86ca95c3 0x2e5638c84730d3d 0x2e3c5cbc4670e31) (w 0x164c5a587249733 0x1ba41da87129697 0x12943874b9b8942 0x1c325cec6750e26)))) (q (q (q (w 0x2ab2379c6f30abe 0x2ddc2b74b9f851e 0x224c25c4b778dd6 0x2d0e5a186e89743) (w 0x2e8e0be82390631 0xbdc38983bf0cea 0x164c14a824b032a 0x2e962c48b95083a)) (q (w 0xd0c193831b0c0d 0xf9c1f884250646 0xe7c22e845b06d2 0x34402c85930abe) (w 0x1acc20e80a910d2 0x18bc31285c10c2a 0x11bc2308ba50946 0x22193cb4308e2))) (q (q (w 0x1f7c09384259096 0xebc1df8675008a 0x49404980ba88df 0x21fc31780d10b5e) (w 0xc5c389846f0946 0x6544bc82f70b12 0x164c3598b89172a 0x118405a841d0e4a)) (q (w 0xc9c049c2a50536 0x52435940bb9686 0x1c3a05dc0bb064f 0xd8c1ba84b50b46) (w 0x1c4c06c89510c66 0x157c2c480d10d96 0x170443480590ab6 0x127c312865d0c5e)))))) (q (q (q (q (q (w 0xc9c3598b430176 0x1660a48b930e32 0x1c9205dc21f14b1 0x164154841d1216) (w 0x1c6202cc4330ace 0x224202cc0590b0a 0x127c165862f01a2 0x5243b080930622)) (q (w 0x10742c982550866 0xba439b87428127 0x24c37c8b8708ce 0x5242c9871904aa) (w 0x1640548433083a 0x2d2a049c5851686 0x107402c80930552 0x24e25b8b0880b3))) (q (q (w 0x22b2054c2e71295 0x3661fa84b70ef2 0xa5c217801313c9 0x1bc41fa80d9064f) (w 0x26bc455443380b2 0xa5c42c842f098e 0x22a4455446f87ea 0xfd423784b9158e)) (q (w 0x10ce02c84330de2 0x286a237c9af088d 0x120420b812b008a 0x27940808331088e) (w 0x65442c8ae7085e 0x21ca080c3f50936 0x11c63be83210832 0x115c10083971061)))) (q (q (q (w 0x2b9c56c8035005a 0x150c0ca82570012 0x40446f80d908e2 0xc5c18a831107ea) (w 0x2d421982a50de2 0x1641c3410180b2 0x11c6154890a8867 0x10cc1fa82a9064e)) (q (w 0x6b414b41018202 0x16be207877c8867 0x95c00488331095 0x36421985af0a86) (w 0xdd43a4874f1042 0x1de445540d987ea 0x36444184338972 0x1f7427b40d987ea))) (q (q (w 0x1d740048ad91096 0x10cc1ba88210e9e 0x3640c782a91106 0x4042c486f107ea) (w 0x1aa206cc0590406 0x18bc2e086a30e62 0x40624d86a11736 0x18943cc89570d51)) (q (w 0x126c35081011736 0x10ce5c8812a8203 0x1c22d7cb990df1 0xe4c50d823902fa) (w 0x2b6a303c433091e 0x1043034615854a 0x2ab417b81a90012 0x92c29e8195013e))))) (q (q (q (q (w 0xfb41fc849b052a 0xf9c0808059070e 0x2d40a480d90b12 0x10cc18e848e8c0f) (w 0x242168041088e 0x28b414c81a9098e 0xfb4152809f0936 0x14f45cf404187f2)) (q (w 0xa9418881950082 0x2d41f381010c0e 0x52402c80d9070e 0xbdc5d140418b12) (w 0xa5c263842e85ef 0x181e17b8a1a8867 0x10ac219832f08dd 0x286a237c49b085e))) (q (q (w 0x111c19083db00e6 0x10ac197887707b7 0x11bc18b8315085e 0xe1c05a849b0082) (w 0x652020c58900b2 0x16240a481010c0e 0x11bc1f3832688df 0x3641c382950496)) (q (w 0x802237c04100b2 0xcc2478393160a 0x11457a812b0216 0x4040ca809f1436) (w 0x126c1f383f907da 0x16406c8387016a 0xc5c15285890292 0x181e2378311062a)))) (q (q (q (w 0x10ac43b833107b5 0xc5430389e5085e 0x1624020846f062e 0x1641c380b50936) (w 0x1e0439c8aa08083 0x286c0be803d00ea 0xfb400485890202 0x6fc0cf81bb07ce)) (q (w 0xa5414b832704ae 0x10423882a90936 0x1640a480b5070e 0x2dfc34f404181b2) (w 0xbfc1d541018d96 0xf6e4c0842c870f 0x11be44183350a7a 0x27e421687390755))) (q (q (w 0x162423781ad066e 0x80c3788295052e 0x10402c80b50936 0x21e41ae842c88e3) (w 0x268c4284607804a 0x1aa319ca79096e 0x268c0048607007e 0xfe05a8257032a)) (q (w 0x29e431989390971 0xc5c18a8b35007e 0x80c23882a50de2 0x40201fc04100b2) (w 0x1a84250862f0b82 0x14f421541018936 0x1f742238aaf054b 0xc84223447187ca))))))))) (q (q (q (q (q (q (q (q (w 0xca423888c28c0f 0xafc3654471900a 0x128c31785a1025e 0x10ac0be84310202) (w 0x13dc1f681cf0fc6 0x1c9c1d787dd0646 0xde423888c30e6a 0x6fc0cf81bb0012)) (q (w 0xa5414b824304ae 0x52405a849b0406 0xaa40c7804101b2 0x1643788589007e) (w 0x64455d88b681b3 0xc8c1e286008203 0x2425c8b350ef2 0xa5c23787c1033e))) (q (q (w 0x1bc406c810104ae 0x10401f82a90b12 0x185414a403f80b2 0x10ba020c2550152) (w 0x214c26381a914ee 0x2a0425c819515fa 0x95402081e90de2 0x2a41548abc8153)) (q (w 0xfc12a804103d2 0x17b201fc0590406 0x2092020c47301a6 0x3bc22c40a986ee) (w 0x1c64014869e81b3 0xcd41ed41018d96 0x1b340e88710825f 0x2e5448686f882fb)))) (q (q (q (w 0x7a638c846108ce 0x1c5c1edc5590e15 0x1be406e8a5488b3 0x10b4205873910c2) (w 0x1ba4441833507ce 0x52405a849b00ba 0x10b419a8b2a88e3 0x1b2c38c84710862)) (q (w 0x16c62d8893488e3 0x11c602c84710de1 0x12f4319c12f1655 0x162401f84710d53) (w 0x1162238c0590de2 0x11c62388711807e 0x65239bc32512bd 0x27842194743924e))) (q (q (w 0x3fc01a84f910da 0x2412381e50e86 0xa5412982970352 0x2b1416383fe8e87) (w 0xe94430828f09e2 0x111c39c831113f6 0x10b425e840b0e86 0x1bc419a812f1106)) (q (w 0x16405a849b1656 0x1c442c48471007e 0x11cc552849e80b3 0xaa40c78ad4858f) (w 0x11c401f805908b2 0x1660f284f8807f 0x10ac217834f088d 0xc4619a87548553))))) (q (q (q (q (w 0xfa1d2ca9b0bd5 0x80201fc6b30b0a 0x12e43e9447189ce 0x2da40ca44e79296) (w 0x19e412180288e23 0x1c440c982f71502 0x19f425b804f0cbe 0xbdc388474f8d16)) (q (w 0x10432f86790f83 0x19f43a78685009e 0xfc2c486870d16 0x1f045c5467d9216) (w 0x19f40a6865f1216 0x243c18c467d807e 0x2dac0ca468582f2 0x286c11c828a8d0f))) (q (q (w 0x1a1c0fe8ae106f2 0x1d7425b800914ce 0x10434f428b9052 0x19f2020c7130e1e) (w 0x1624020468b8d0e 0x2cd434582f70516 0xb1c347474f8cfa 0x16243a786c90d8e)) (q (w 0xc6416882f70516 0x2cd40c0868b0472 0xc62163c7190cfa 0x299c34381fd03f6) (w 0x20a43ae84b70012 0x81c39f85688d17 0x4ac0cb854908c2 0xf410a82930502)))) (q (q (q (w 0x13f4125809b05ea 0x1c3c0ca80090d0a 0xbdc1018b630e26 0x1a7c17b86868527) (w 0x19f41638143166a 0xc061808318858f 0x2762163c90b058d 0x48409583730066)) (q (w 0x9242e380630b62 0x164c14a8b6d018e 0x92648581950136 0x9222b4c0eb0011) (w 0x5e418c8b3505ee 0xb1c344890b121e 0x50c34f4249807e 0xa5412181008e7f))) (q (q (w 0x926124873f0e9f 0x92425e86330b25 0x1a22124c2c70b12 0x242c34542c7807e) (w 0x2c0404d825c8c67 0x9762c982950196 0x18ce21881790c66 0xa2e163890b0515)) (q (w 0xb1c31989db0e9d 0x1044043468b8492 0x164c14a842b0196 0x18cc145868b0302) (w 0x21e1248431058e 0x1d740c082930e31 0x7c40b428b9052 0x20a4004803d0516)))))) (q (q (q (q (q (w 0x1b2a145c1810eba 0xa2c020c7190082 0x21c2c48b350cfa 0x604218825c8517) (w 0xa2c59a86890082 0xfc1248589010e 0xa5c19b81ac810f 0x14f43928327085e)) (q (w 0x9261ba895a835b 0x7c11d8b610011 0x9763ae87111132 0x13d2145c2f70302) (w 0xc640f981fd035a 0x60414a87110472 0xb1c1018087166a 0x63c11d8300835b))) (q (q (w 0x60414581ad0322 0x21c22c8b35058e 0x2cd417b825c835b 0x10212ec2c702f2) (w 0x1060d6825d0b12 0x1acc020808708b1 0x10415586888083 0x19d201fc585007e)) (q (w 0x21e374804180a2 0x6b644087310d29 0x2b540c787430d51 0xb1c15585890ec2) (w 0xfc3b08593007e 0x1d8212ec2c70556 0xb1c12e84590556 0x3b442b403f807e)))) (q (q (q (w 0x71c265425d83b2 0x5e418c428b8342 0xfc359429385d2 0x274c1ab83a4807f) (w 0x1bb2163c49b0d42 0x42217bc7070abe 0xddc00443018006 0x208c50543a58752)) (q (w 0x1a72319c1d1131a 0x1bba33ec661077e 0x1a4a345c7090abe 0x19aa349c6990abe) (w 0xbdc345855f094a 0x1d1c33e847305be 0x129627e878a88e7 0x11cc17b868b0d26))) (q (q (w 0x1b1c05d86c885ef 0xd5c37982f70cca 0x2e7205dc15d0936 0x87c31942f785be) (w 0x11ce330869b0d3a 0x1be403b879d0bfd 0x11ce33e84728c67 0x18bc31487d705ee)) (q (w 0x5743658b95093e 0x1f5c50242f78e32 0x18a433a87130e1e 0xfa335c4a30e32) (w 0xd4570467d934a 0x6840048139032a 0xa5414b824b0352 0x2312345c03f0eba))))) (q (q (q (q (w 0xc9c154884307ca 0x2574404820687cb 0x26443364695843e 0x1e6434a86650cc2) (w 0x127c31786250bb2 0xf9c1fa853d0d42 0xa5414b819707ca 0x1d7424d87250e26)) (q (w 0x1624345867d02ba 0xf9c12186328ccb 0xd5c1f2829510b2 0x10c438c869f0d96) (w 0x162424d868b0cca 0xe921f2c67d0eba 0x19ac1d78a490fbe 0xb1e2c4815d058e))) (q (q (w 0xd9c37b80d115cd 0x11cc16f85ff0576 0x168414a82430d96 0x5f4322871485bf) (w 0x17643eb82df0cee 0x2924251862f0c52 0xa5414b846f032e 0x19f40ae875d058e)) (q (w 0x17fa0bec58907ca 0x11bc37c85af0e8a 0xd5c14a88590486 0x10c438c869f0d96) (w 0x5742c4849b02fa 0x1e744c8417d8cfa 0x1a7c37c82c78bfe 0xfd438c86a10d96)))) (q (q (q (w 0xa54455824307ce 0x5f405d84b90ef2 0x162424d867d07ca 0x13ec2f781388177) (w 0x5f634a821f12ba 0x5f4219808f0b61 0x65c2ec86750d2a 0x127c14a82970c5e)) (q (w 0xfc3898593172a 0x292449e417d8b12 0x131c19a800914ce 0xa5414b842d1602) (w 0x1c6434f86cb06ae 0x162424d817d0862 0x19f40ae80bb126e 0x5f637d86e882bb))) (q (q (w 0x12f417b8357025e 0x162424d867d02ba 0x2ee05d84590176 0x2c120aec8290011) (w 0xb7e287850d072a 0x2ee05d8b07007d 0x2ea17bc55b0de1 0x164205dc03f02da)) (q (w 0x3e457343a5806a 0x2ee18b80ba87cb 0x2ee05d8137007d 0x1ac03883590049) (w 0x10ce1c68a9486b3 0x6620ffc1ff0735 0x8a43d3419985d6 0x11be0b286528737))))))) (q (q (q (q (q (q (w 0x259a239c2471181 0x964320450d84b2 0xa60a180288a1f 0x14fa229c4530599) (w 0x50c43245b1896e 0x101e0ac84068bdf 0x1e1a1eec31f07b9 0x2ec01f859304aa)) (q (w 0x3ec5298a888bff 0xa5c14a82530272 0x17fc05d803f062e 0x270a18bc03f026e) (w 0x2bf427382cb0352 0x214c14a861505ce 0xfc05d831704aa 0x2ee0fa8194807f))) (q (q (w 0xfa0fac0d71359 0xfe2c587030b0a 0x29b2173cb350d65 0x151c22d845704ae) (w 0x139e2c58702862f 0x222ffc19b0f5d 0x87c338461584a6 0x66c10546338e12)) (q (w 0x135426985c88417 0x406080870289ab 0x1e6415d88a71321 0x210421545c98bca) (w 0xc8a320c3f51056 0x17435b46378c6e 0x22aa329c6e90c8b 0x19961fa83170c9a)))) (q (q (q (w 0x29ba335c4690df1 0x19b623483e30f36 0x35c537467781ae 0xfe01f86b68cfb) (w 0x28a2345c1d30329 0xfc22c82950496 0x66c3d381948d2b 0x95c12580090422)) (q (w 0x116434a803f1496 0x2b641074695852a 0x1a544f9803e8d37 0x28b454284b88d2b) (w 0x16140048211051e 0x116434a8315007e 0x150c20a82a8851f 0xa3c1fc896504ae))) (q (q (w 0xaac2c5872508b2 0xc5401f8a4b0d2a 0xc5401f87b70d2a 0x2e14352403f8d2a) (w 0x11cc540428f9706 0x95444984b90557 0x9544278852862b 0x1a56129885088e7)) (q (w 0x13dc1d481fb0fb9 0x1a760f18379041e 0x1aa62338913165d 0x1bb614c808f1269) (w 0x6540cd8a411255 0x77c3b282ed05e2 0x1bbe239845885e3 0x1bce0cb8b490ecd))))) (q (q (q (q (w 0x2bec010848b169d 0x2d6419146f780da 0x1bdc1e583c50916 0x5dc06346f7807a) (w 0x2dec3524711812e 0x1bde0bb86f68e2b 0x77c167825508b1 0x100405a82a88e87)) (q (w 0x184c2d683e90166 0x2c03e85990002 0x18bc1f385c10e62 0x37424d849f1116) (w 0x17c2d3818c8803 0x88c11082d30016 0xc2439883e3044a 0x17e42e08625061a))) (q (q (w 0x37422686210f32 0x8860f1897280bf 0x48204ac0950941 0x94c167422382ee) (w 0x53c346425383c2 0x1a9a2d3c71502b2 0x116a38ac6cf029e 0x53c35647458906)) (q (w 0x1fd406347478da6 0x2dbc2d3474f8196 0x128450086e88f0f 0x1c3c3c781e907c6) (w 0x1c644a183070bee 0x2d8c15e41e9843a 0x1ba42f288c30f17 0xc2c1d783b50be2)))) (q (q (q (w 0xb5c23480d70f46 0x1e6e36586b7043a 0x113c2608a030c41 0xf2c1d383630c76) (w 0x4a4230848b0652 0x19d401e86f7013e 0x2d8c4828909009e 0x87438584b90e1e)) (q (w 0x1c36c87130d6e 0x1b2c06e84590e4a 0x15fc2768904874f 0xe4393848b0646) (w 0x14e459a803d0e6a 0x11641d384e306f2 0x1e6c34f81390d66 0x1b6436581e90e4a))) (q (q (w 0x7a638986b7007e 0x179415d824310a1 0x7a4168830b0be2 0x1acc06e805d0dd2) (w 0x1adc365821d0272 0xfc36c86ef0df2 0x1c9422c8ae70e26 0x116412b885083d3)) (q (w 0x7a60f48009074f 0x74c54e43cb8e86 0x1f544b788530fd6 0x7a41e5800908b2) (w 0x100c03e86108797 0xef42dc805f0e66 0x1e8c2f8829b0776 0x1acc185891b04c6)))))) (q (q (q (q (q (w 0x1be423486cb05ae 0x2dac0c2835880bf 0x66c0ea802f032a 0x894108820f0cea) (w 0x126c34f805f042a 0x17e01382030db2 0x1acc37c84010d95 0x1e641b6889c80fb)) (q (w 0xfb4194844d0646 0x10c4215842d07ce 0x1acc06e802700fa 0x135203ec6f90d96) (w 0xc2c28d82d505a6 0x18a42fc81858fae 0x25c21acc4a30c5e 0xea4461832906da))) (q (q (w 0x2cf40ca43bb8756 0x7540f184b91212 0xe8c19180430072 0x1e04215842d07da) (w 0x1b641ac84310776 0xebc365870b007e 0x24240ca40438776 0x2a140cd81d50972)) (q (w 0x10c10a8211041e 0x119c23284630e32 0xa0c09c805f00fa 0xf2c0f4803f0e26) (w 0x15642af84590e4a 0x2792021c6f90e16 0xf8c312879911fe 0xe40f1870e80bf)))) (q (q (q (w 0xf9c228836306ca 0x19d43cc89e5007a 0x1ba425180510c4a 0x17c40c285bc8073) (w 0xa8456541858b72 0xd3419f43a3886a 0x1a240bb842d00e2 0x89433a803d0746)) (q (w 0x16e42f88185042a 0x10c437483b50e16 0x16640518436830b 0xd0c18d86050c2e) (w 0x1ccc02d842d067e 0x1b6401c8431030a 0x1c2c2af8027007e 0x1a7c2318465076a))) (q (q (w 0x1ba406e805f08d2 0x7a409c86b30086 0x1c4c1e586cb0e4a 0x1c9422c8ae70df2) (w 0x9dc06082b28073 0x259414c80910336 0x116412b83f90eba 0x7a401c80090e4a)) (q (w 0x17e45794039807e 0x113417886210d6e 0x21ac43e83e71502 0x1d9416882550c92) (w 0x13dc2bc858c8087 0x17e02f86e880b7 0x1d94021805b0971 0x1a7c37c846908b2))))) (q (q (q (q (w 0x1b6424d80ed01fe 0xd40688713007e 0x1e8a021c0390066 0xea41d7820f042a) (w 0x1a7c3cd86770dd2 0xd401f86d901c6 0x1f202dc6cb0066 0x16c02fc05f083a)) (q (w 0x1be42ac84590e1e 0x34402182830e4a 0x16e38587130072 0x15c418585c90be1) (w 0x83c27b858d042a 0x38c34f82d70f36 0xfc36c87130936 0x1b2c019803501a2))) (q (q (w 0x11642ac805b00be 0x10c39280d10e16 0x1be414187130072 0x17c4379820680b7) (w 0x23242f485e50bae 0x2d8c10e88510486 0x38c35986cb0d6e 0x16c38784690d3e)) (q (w 0x1b6401c80430df2 0x2c7202fc713007e 0x211447880b509a6 0xd6421887210536) (w 0x14441d782f90afe 0x83c4258195042a 0xcc01f86d9102a 0xe820f4c41d0d96)))) (q (q (q (w 0xf9c19284510bf6 0xd64218842b085a 0x1be41b283b50d96 0x1ccc0c2887e85f3) (w 0x1ba41da86b30d96 0x1ba44f782f8830b 0x1c3c484805f03d2 0xcc068870b0972)) (q (w 0xfc36c80430e4a 0x119423184610e26 0x116401c84690d3e 0x1be402d84670e32) (w 0xd641f688cc80bf 0x1c9c28383af0646 0xcc01a84f71096 0x87459581e98d96))) (q (q (w 0x28c05242f98d66 0xed43448359086a 0x654374818516d6 0x85458f819b03d2) (w 0xbe435b820f0426 0x38c359845900be 0x1194233869f0e32 0x1be402d846308d2)) (q (w 0xd401380d10e16 0x10c39286cb0066 0x1c4c01f86d90072 0x19942b9831680b7) (w 0x12e422c83f5158e 0x12ec576858c80bf 0x3e4077805f09f2 0xcc021872500b6)))))))) (q (q (q (q (q (q (q (w 0xe401f849b006a 0x138c442858c8087 0x279422c85470972 0x22c01f849b0e4a) (w 0xe40218009011a 0x10e23780088073 0x1a7c33a86b3149e 0x4ec0ac8161029e)) (q (w 0xe601f86d90072 0xffc18f840b1541 0x17e115819480b7 0x22051c6950011) (w 0x160415540a584a6 0x95416781e10972 0x16e02d89e482c3 0x13da0c2c5810071))) (q (q (w 0xde454283a90a46 0x8c456841e983c6 0x78c2908a848557 0xc5e497875c85f3) (w 0xa52105c2310415 0xb5c15e4343811e 0xc5618a8008869b 0x1d742a184190ef9)) (q (w 0x2342a3435984ae 0xcc4cb43a38116 0x3b43c343bb806a 0xf4442543cb8b4e) (w 0x10de1e888c28803 0x199a237c64d091d 0x37e06f869102ae 0x2c4a0abc5810e31)))) (q (q (q (w 0x160418a44c187a2 0xc8c482871889a7 0x12e41b6832908ce 0x10dc1d483ab00fa) (w 0x53c572867507a2 0x10de37c852f0d66 0x13563cf82d90b3d 0x157c26984371655)) (q (w 0x1c2c01c82830e4a 0xfc36c81390d66 0x10de22c86b70012 0x10dc35b89f51655) (w 0x10de00481390d66 0x14bc359814f00f9 0x1444d9867480fb 0x3741b28b03039e))) (q (q (w 0x26cc31385ae89a7 0x134c38781e309aa 0x2d7c392807d0dd2 0x53c14186f908ce) (w 0x160438c82d90d66 0xe401f86d90d96 0x12e44f4819480fb 0x208434d837b0456)) (q (w 0x11640b0807d0e4a 0xe400484370556 0xe9e1d3807d8272 0x17ac18488d90575) (w 0x17cc18b44378bee 0x1b2c38c82d909aa 0x1be422c81610b02 0x1b6409c86b3029e))))) (q (q (q (q (w 0xe41d3807d007e 0x7443fe89f680fb 0x84c0e1868a82c3 0x1f241b343178422) (w 0x1c643658a0f0f0a 0x3e409c43678cea 0x134e0ef82ce874f 0x2072288c24b0a89)) (q (w 0x148e1e0810707da 0x151612b83f90a8d 0x20722b8c8070271 0x115a2d7c72b14ae) (w 0x1044064437186e2 0x17ee3fc81388b93 0x234a1b8c37110e5 0xda4420460587da))) (q (q (w 0x22ac42388e88c2f 0xee42ce46298c9a 0xc841f888728773 0x18ee1fd87288b3b) (w 0x2062332c1f90095 0x27f438d46ef85c6 0x1b2437786cc8de7 0xeb237bc68f0d8e)) (q (w 0x9dc05047218702 0x1ada050c0c9019a 0x179c35d47298f8e 0x1c4c2f6869e8d77) (w 0x19822f6c70f0e32 0x1132330c14b0282 0x1c54370474381ba 0x176e03d85da8e2b)))) (q (q (q (w 0xb6446587a11031 0x1bd437f8add0d56 0x29ba37fc6d10e02 0x206438946198c32) (w 0x1a92380c7990caa 0x4f6348867f027a 0x29ba33cc1470cf1 0x19743cc8365056e)) (q (w 0xe5c3268496856f 0x199a3c2c91d096e 0x1e6e352878780a2 0x123a3d2c7a510b9) (w 0x4e23d7c31d063e 0x1f5609b87c18226 0x2c0a3eec5870926 0x1f8e3878b6306ca))) (q (q (w 0x11ba3fac2370f6d 0x11be48e84b7072e 0x17c42f985e50f49 0x187c21b86bc8f4b) (w 0x1964537893f0512 0x1c0c26a870f0be6 0xb6435980dd0dd2 0x1ff60a787028cb3)) (q (w 0x118432c88058d66 0x262c3a146598db2 0xb64359880981ba 0xe3427b81cf0db2) (w 0xf9c206848f072e 0x1f7423086590856 0x1c642c486f90b0e 0x1f763808a6e8cb3)))))) (q (q (q (q (q (w 0x10a4242848713f9 0x239432883e70d3e 0xb64387836509fa 0x1ba423086d90e26) (w 0xc0419f46518cb2 0x269c2168a5f0272 0xaec325856c8603 0x192c16c86d88c97)) (q (w 0x18843cc85a10caa 0xc0435980dd0e86 0x193445583e707f2 0xad423086510972) (w 0x193648182e08c97 0xe82325c64b0df1 0x1954214860b064a 0xed4472881907ce))) (q (q (w 0x10a638187130e1e 0x1acc38787010db9 0x53c3138b788c17 0x1f5437f86b309aa) (w 0x1b6423084930dd2 0x192e32c864b0df2 0x6d41c446518b16 0x127428a88230696)) (q (w 0x13f415b86250c86 0xb6c16e83b5097e 0x1c0c30187130e1e 0x1944374803f0852) (w 0x1be4325865908c2 0xf9c1b18554836b 0x247431b88eb09f6 0x2e432a42db88c2)))) (q (q (q (w 0x6cc05b82a28173 0x43c4a180db0a02 0x5044d081ad127e 0x1acc2e085b50caa) (w 0x264418086210f32 0xf9c1fc82830f4a 0x1a7c215860301ae 0x6d415a84610f0a)) (q (w 0x1b6416c86590e26 0x1cc40d985da816f 0x8020d6c93f1286 0x214408f811d0452) (w 0x3245498331032a 0x1a240108269128e 0x4ec0a581470cea 0xaec1218265035a))) (q (q (w 0x18840e785c10b42 0x10ac1f387431012 0x259414182e10a5e 0x118416c80dd0f4a) (w 0xaf4463844e823f 0x196c32a85a10f32 0x13ec280811f0ada 0x47e06e82d908c2)) (q (w 0x37408f80b90add 0x180c4b283010d66 0x2dc242848705b6 0x118438986d905b2) (w 0x2de0da8659056a 0x13540a7862707c5 0x1c4c36c87d50d66 0x2dc24987030dd2))))) (q (q (q (q (w 0x162c05bc65908c2 0x11bc01f86028173 0x6d405b80b9023f 0x1e8453740b78df2) (w 0x1e7c2cf40b99032 0x6d651f86b0835b 0x232a05bc0b70e31 0x4e2100c14f115e)) (q (w 0x50433c426581c6 0xb6e25380b68547 0x1acc26a814f112d 0x10c445c86d90e06) (w 0x104c223849308c2 0x1be405b82db0f5e 0x22ea180c58905bb 0x182c27e83b5056e))) (q (q (w 0x1ba418087130e1e 0x1ebc209844702da 0x10c416d82dd0e06 0x47c37c8461016e) (w 0x168a05bc2db05ba 0x2dc38c411f86ca 0x5b616b869e816f 0x113430f8603086e)) (q (w 0x1a9c0a58668856f 0xcc442d42db8d9e 0xc062c180b685bb 0x1be434f867d0e1d) (w 0x56434f44298f32 0x10b20acc7030db2 0x135609c810916ca 0x1c0a280c581016d)))) (q (q (q (w 0x1c4c34f870f0cee 0x15563d1869e8a2b 0x251437c85150dd1 0xf8a28ac5010602) (w 0x1c3c38183650e3a 0x1f5428a459f8e26 0x1a5c0a086aa8a2b 0x1c7a2dac5a70da2)) (q (w 0x1874216860f064a 0x1c3c06e836514de 0x170623086e90d66 0x176e35987fd0db1) (w 0x140428a83010b81 0x14563db86b68603 0x322180c3010df1 0x15dc48e45c1812e))) (q (q (w 0xadc06b869e8c17 0x182c36c842b07ce 0x18de18080b708c2 0x2dc325c4890e05) (w 0x241424846378c6e 0x194648e84b7072e 0x2dc31b85830de9 0x196618e89608c6f)) (q (w 0xad426ac96509a9 0x2dc18086510cb2 0x1b6232dc6370936 0x196c37c8ae3056e) (w 0x1184328842b07ce 0x18dc24d8301016e 0x196e30580b6856f 0x180c24589210309))))))) (q (q (q (q (q (q (w 0xc0405b82b70cb6 0x160c38141858c6e 0x135231bc0b7056f 0x6142d3860b0cb2) (w 0x126c15a80b70602 0x1aca180c7d50c6e 0x18dc18086d9029e 0x61605b8585030a)) (q (w 0x1ba424f84290c49 0x10c4230863702b2 0x652180c185094e 0x2dac44c84f703ae) (w 0x1adc10e85548853 0x1ba401c83b50852 0x1c0c30186d90e26 0x140423083010ca2))) (q (q (w 0xe341cb8659088e 0x104c05b84a70922 0x2dc3258301830a 0x1d0c3ea86b28853) (w 0x20c431283e70f32 0x1c4c37483b5093a 0x614214843108c2 0x2dc180848d0a02)) (q (w 0x2cdc18641858df2 0x2dc2c281848603 0x6162c38492816f 0x197445584b3023d) (w 0x1bdc472865507ce 0x1a3c35f86c905c6 0x10a636086c70d9a 0x1c3c38986ef0d3d)))) (q (q (q (w 0xc242f986570e32 0x17ca24ec6d9166e 0x1740da44d590ba 0x17cc32b8b770ade) (w 0x6d6389821d0616 0x1a4435280d50171 0x6d436786d70daa 0x54434641b59672)) (q (w 0x4f609e82a30cf6 0xa8e34f82e30e31 0x127623086d9093a 0x694408826f110d) (w 0x6d435b45018f56 0x243d582d10a02 0x12744b2891f04aa 0x2dc0c28429026e))) (q (q (w 0x124c25384ab08c2 0x12e4584849c836b 0x2dc0c28429036a 0x4dc09e41b588c2) (w 0x6d624984ab036a 0x1c3a214c4ab0925 0x127637487190fba 0x1acc24e80d50d3d)) (q (w 0x5bc23086d90546 0x6160c281b50926 0x6d6190840d1061 0x10343974185830a) (w 0x127605b86ca8547 0x12ae429883908e5 0x161c0ed8afb1435 0x10a435b83990726))))) (q (q (q (q (w 0xe5c1c6849d0f66 0x61424982a3092e 0x162c37c8429026e 0x104c22341858926) (w 0x1f040c242a38f5e 0x104e127868a8733 0x248c165891f0ee5 0x248c4c444298d96)) (q (w 0x46405b84288927 0x652214c1850226 0x74c127833b0f86 0x140616682cb0926) (w 0x8622aac399144d 0x17e432a830d01b6 0x12d431087990b6e 0x1c3c1b2887b0896))) (q (q (w 0x1b6437483e7166e 0xb2c0e782550856 0x15540bb86a3059a 0x12fc05b852f08c2) (w 0x61408981190276 0x1be421483990d6e 0x2dc28086ca8853 0x289c0c281130232)) (q (w 0x161c21482a302ee 0x1ae2151c399030a 0x1b3435a850100ba 0x44c1cc82a30dd6) (w 0x4660c280b70232 0x29bc015804d0101 0x128431287990896 0x1abc3318365076e)))) (q (q (q (w 0xae28586e90082 0x10616684130595 0x223c08684610055 0x6142c38119093a) (w 0x2c6c0ca402b816e 0x2dc424982ef05d6 0xac026c23714c2 0x1dba015c185093a)) (q (w 0x1274447802b009a 0x1be40c285870232 0x46409b86a28057 0x13605b802b0d6e) (w 0x223c040cb430d6d 0x614015804d0232 0x254c0198b6e8057 0xac301404d8eca))) (q (q (w 0x12e405b86cb1612 0x3943f2402b8056 0xae2c4802a821b 0x46630e880d023d) (w 0x1382151c4a70c99 0xa8c2c64399950e 0x1dc2209c1850056 0x2dbc24944298676)) (q (w 0x1e4c14f444b9246 0x594340813b1492 0x1b9c072810d026a 0x69c1cc84cc826b) (w 0x1b2c174844b0676 0x1b2c3fb8080853f 0x6142c587af053e 0xae05b802b0826)))))) (q (q (q (q (q (w 0x12e43658b090c05 0x22015c0b70056 0x14f44e3408183be 0x78449182c90856) (w 0x283415282ce816f 0x161c42080b7022e 0xac0f08185090e 0xe5c1c687b2816f)) (q (w 0x45c0da848e822f 0x2de24e802b016e 0x12dc3148abf1205 0x61401585870c06) (w 0x24845b88314853f 0x24c55f82e112ca 0x12740158185053e 0x24c23786028127))) (q (q (w 0x67c34341858056 0x28c2558853088e 0xe340ed84f703ca 0x1ebc0da848f072e) (w 0x2bfa015c02b08de 0x612051c40d0832 0x127405b80930056 0xaa049c5830057)) (q (w 0x1cdc4df40b78b02 0xd941da84310f72 0x1c3c38981590b3e 0x118437486f90e06) (w 0x194205bc0b70126 0x198a0acc02b0b06 0x180a0c2c68d02aa 0x247a05bc0b702b2)))) (q (q (q (w 0x566225842906b6 0x4d42f38b450e25 0x1adc3818b43021a 0xbcc230848b02b2) (w 0x1af401585810912 0x43630180b7093a 0x127409d888f1009 0xac05b8489021a)) (q (w 0x15dc1be87b2816f 0x436179848d1246 0xac2c280b70db1 0xfe429a8008816f) (w 0x1eac3248aff0972 0x127412a857b0ae6 0x12aa09ac0b70056 0xab40ca4159888e))) (q (q (w 0x45c0ac8b6b052a 0x24c32c86510922 0xac5b380a304aa 0x24e05b849d026a) (w 0x2bdc007806b1435 0x4543b086b710a6 0x254c02680e50226 0x160404982f3021a)) (q (w 0x2dc09a849d16ce 0x161401540938056 0x19840c2402b8126 0x1af42ae87168127) (w 0x2de08086b28147 0xa6414d82430fe1 0x4360d289f30203 0x2342089c20f0d6d))))) (q (q (q (q (w 0x15b208bc3d30a3e 0xa243f8413585c6 0xf40914159851a 0x6d63c884a2830b) (w 0xc2c57982150a29 0x100c20f861083b7 0xec423284a0853f 0xbce0788ac8854b)) (q (w 0x220a0d7c1af040d 0x18b44f2431587ee 0xa6c203435b800a 0x6de0db8388872f) (w 0x1d21c4c1af0b7d 0x1b21ccc0c90e46 0x3dc4d443b18096 0x7fc0fe812a87a7))) (q (q (w 0xed40da41ff8a26 0x100e1d5837c836b 0x27a209c19109c1 0x49c20b8271017a) (w 0xb34165802f0252 0x189a05ec0ed000e 0x464222412990ba 0x105e0d284ce8233)) (q (w 0x652222c61b08a1 0x2cdc35d446f8f06 0x123e10e88f08913 0x2cc2248c0e91631) (w 0x108c09841d783ae 0x124e4f986b68847 0x2d5a24ec80b0d6d 0x5c4a44487890e)))) (q (q (q (w 0x12ae233849e894f 0x14060c88193047d 0x202a113c1d3044d 0xda44eb450b83f6) (w 0x14563ad83a90756 0x128a28fc3bf0941 0x11a42274555876a 0xb2c31182c8889f)) (q (w 0x113e06b844e8adb 0xea41d5834f12c5 0x115c536845a869f 0x841bb83b08ae7) (w 0x2421d8c38d14be 0x4400480cb04da 0xa9c39645778756 0x21bc2f1457b8196))) (q (q (w 0x1b400880c50012 0xdb41c881950b3f 0x28f406545a78886 0x16fe39a81e10886) (w 0x10fc1a087a90bc5 0x16fc2198a8b0962 0x4140ca808b010a 0xeac50a810316a2)) (q (w 0x12c2219c3cf1096 0x11c2cf45bf8886 0xf3c42583ab0886 0x182e5aa82e08b3f) (w 0x6542cf84b1022a 0x285208ac3cf0866 0x10ce1e783ab0b4e 0x84191841b0af5)))))))))) (q (q (q (q (w 0xeac1c0803100da 0x28541e784b1071a 0x8bc1148433032a 0x106c2bb806c8af7) (w 0xec424b8a91108e 0x261c170441b871a 0x6542bd88c30836 0x160c08a84330962)) (q (w 0x8a41e783ab142a 0xec44244115845e 0xda422184b108f2 0x4521d8c583079e) (w 0x285411483b1026e 0x178c3ae8592822b 0x1b40088009018a 0xe4421f83cf0756))) (q (q (w 0xb8402543918886 0xeac036832d03f2 0x164a025c3cf002e 0x10643e883410b62) (w 0xe341c088470646 0x7e457b432d8962 0x8404b806d019e 0x162c08a832d14be)) (q (w 0xe342c3804b0012 0x160c1e783910962 0x17b2025c3cf0756 0x114c37c86cb15c6) (w 0x118435b8afb03ee 0x161c25882e10b16 0xde403684430042 0x12c01b803106da)))) (w 0x4542c183cf026e 0x97 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,747804643539490373091471999016),(14,7969898751338826858631),(20,4612122900030191558685),(21,1094496220117393614),(28,1080990366688133217),(31,1581239),(32,8965964399368870363290),(33,716158662213771398),(37,557138911773456495552255697041),(38,8965964399369407144070),(44,1058470170803527819),(45,73148498570861901555843206),(47,1085466478122492072),(59,12765583798204147130397),(62,8486484159240810315873),(63,6368958884011645846577117779017768),(64,842269349062525062),(65,4317051569790614159411),(67,13825605663),(73,711654512695713825),(74,1967621540027786818095107115581469),(80,65289816399338940839116936),(81,1982646),(82,71031291808897980798419078),(84,1040451924875927691),(91,76170591614823062464512032),(92,309519165923766794971609792538),(93,130304208887976),(94,8117544776917985763467),(108,8117553796212875042955),(109,114859759342597481028821024),(111,864776900026572833),(128,458093129016449870434077507610),(130,981886983952629915),(131,123709286916303),(134,571983612962746249051568865306),(137,11812552750),(139,596758131924656327539518218446),(140,309519165923793816569373777949),(143,109412398870107956041179215),(148,874059116546623953578809065498),(151,1080990919330291919),(154,14020088509750529499165),(158,864778000343957537),(171,1974396),(172,19647258443769185967489047),(174,1040432681274458250),(176,2170378777931900061016850704842769),(182,85766269542459),(183,15100797081),(190,13825605679),(194,66496823744058005491163275),(197,18943669410322057190275958781503733807),(198,213308745809960),(204,102816485187731),(213,72544072590553387317395590),(214,1032515439619671655611281924127),(215,11142090152090762821673),(218,11843318655411645177888),(219,3874275662227241861164),(235,129204361732241),(237,96722588789153246367678496),(244,1085496716705521803),(246,87421711769734),(248,98967926169768),(250,29319808829438023770046493),(255,623994324093756131316914692244),(256,240188176272882659873069162527),(258,129357461045743320324898842),(261,1085468127255675049),(268,1747432393037717551),(272,1058470171944280203),(273,56825306493165181198278796),(275,106115422871725),(278,1040437628540108969),(288,8855301946026721869968),(292,71032730817082911062605962),(297,8670811988390866796691),(302,869297544030822539),(305,3732416480631746550397719739105311),(306,10671595659),(308,123709488152729),(309,37781330205425513064038426),(311,103916131229862),(313,134702188298408),(322,37781330205429361757511722),(323,1751930493697449994),(325,1040455771018895529),(327,864778000075071521),(329,7121285486749087408281),(335,4206258514807447158802),(336,11806208973589042167833),(337,1040455223813529757),(338,12986944727088460570656),(340,1008924528259776664),(341,132503433502889),(347,2072672),(348,1040455771153162409),(355,37782326473739374294351901),(365,7600923336367873310753),(366,968386083560824967),(367,9298240007368015610001),(368,123709890822301),(371,10604380207),(376,9335146978823103701131),(377,8080516178031825715357),(379,1753203),(380,1135036313881665675),(382,1135012671898730652),(383,131957033410728),(384,11806735945873540644896),(387,309519165923789298674753200160),(391,309519165923762277076787503121),(392,1040450825364340943),(394,1040451924875927699),(395,842274847224881318),(397,216059672625224),(403,8486470663288825249975),(409,1040455772226904199),(417,116010826260627),(419,86742825904327642453377050),(422,11584848044703789326362),(423,121510599196879),(426,8855446081008020537488),(427,123159664853081),(428,9298253509369194274963),(429,8486470661088258408595),(435,5111627780968255217481633575067680),(439,1085496717980950733),(440,8634067138824709456011),(447,8634062630277010899082),(450,1630361895557636173),(451,1080992017566711976),(452,6125540257300004097690147737665578),(459,6825858310558175469597),(460,547222696003848360892736569480),(461,96218878451851),(464,12322906976431257542726),(465,133605830647955),(466,8486466158036507517062),(467,14698143883),(476,309519165923708233881460408337),(477,1085496714557874315),(483,1035929630799093894),(484,132505044328646),(485,58035339135439730027274273),(489,1058448728715944075),(493,1884275),(494,1008923428546789520),(496,1080987069898670224),(497,12987016787981905813536),(498,1094495120403980427),(512,1085481320052826251),(513,8043717277023668322442),(515,4612122915974116999197),(519,1103511116020621519),(521,131957033337013),(523,1040455772025577647),(529,10551929468961325047834),(530,936862532349608070),(532,1044962121572802695),(539,129361814499863264477052954),(545,123709622419609),(546,1292583126337929242),(549,8965964399368870273158),(551,12765583798203610259485),(556,1982694),(567,1085496714893582504),(568,60151380338080115905612708876753788975),(569,8966153550553756844166),(573,1139531116342493384),(574,995415927863967901),(575,1094495670428459155),(576,121510733349021),(579,68009641239055374371422353),(580,105565331324985),(581,139103053611165),(583,34155991687204313848209440),(584,601707171445247329423250923675),(585,127005942538286),(586,12987016787981636993041),(588,9298167940976341516444),(590,129205167063086),(594,309519165923789306921090285597),(595,7674534665130150518817),(597,12987070831177367224352),(608,1085487920612253835),(612,8523413684433464967302),(617,842270998598467723),(618,794830954032359615985265115162),(623,1080992019110232231),(627,1581152),(629,1022604971449958754996294475818),(640,1080969475833340078),(645,1067482316853862573),(646,8966176086144348250259),(647,9003105611335123452051),(648,8966135550450710536373),(650,1040451924674601105),(655,12987016787981905428497),(656,1135036313881682090),(657,1094498418939273423),(664,4612203982417885093917),(666,1094501715594895495),(668,1139545412208287850),(669,16443400371),(674,1094498968694874259),(679,1139544311555645621),(680,1058442681200779430),(681,138554908754137),(682,12987016787981637378080),(690,1837531326975754294),(692,986374640459923590),(694,8633923006042299809964),(696,129207784169611),(697,66499000698567076326113426),(702,16443482301),(711,213856219643910),(712,1035945575932575878),(713,1982678),(714,3481873),(715,1094503917571219657),(716,224851335921670),(717,1679904787778666545),(718,8966171583096624423118),(720,3547451),(721,13356005721448725102666),(724,3514653),(725,1013431426891784399),(727,1013428127551553683),(728,1099011915513651410),(730,1008911880251736097),(731,3187043),(732,3383583),(735,8302025739450220544153),(736,7969714102104837218440),(737,218258695880776),(738,213310893555784),(739,119311441690777),(740,7969952822572371615880),(741,6936818046562217615533),(742,3350823),(743,72544072590563283458965672),(744,9335147005214604058805),(745,309519164374091654748703113254),(746,73450914551752541345202310),(747,3481903),(748,3547439),(749,123158188507169),(751,594282251772298576948570202283),(752,1013430327111753930),(753,123709622239385),(754,3383611),(755,105563317280823),(759,3579078226246335963158),(764,3547457),(765,14698143878),(766,8670987648569691422859),(767,8670811988390934077609),(768,114363102503051),(769,1884342),(770,8966158070098450620623),(771,1008925627301560472),(772,1058466323049865370),(773,557139818504521028891992793228),(774,11806208973589243494429),(775,3481935),(778,842273747645841542),(779,8302021240799134081227),(780,11843291631065303212058),(783,3514715),(789,3023201),(792,8633918497494601515146),(793,8855473062466562695215),(796,34156139382775536758947882),(797,1094495670428229779),(800,1094503917168582871),(802,11677589535),(803,34156139261156903793066016),(804,1099011914909311159),(807,133605831123122),(809,13825851423),(814,3383659),(818,918831641232777354),(821,119853277749277),(822,279806791223248854756226211866),(827,279806791223248854758038175773),(834,7121271971551621914777),(841,126458199769116),(842,8486344547653704114310),(845,8966104026350548803723),(846,9298240006266692165771),(848,1135030266030686301),(849,927843788423381039),(852,37783211944481459865616416),(865,8264857502583775559738),(882,1053955573106425903),(886,1089987120784138406),(889,73450766923757856256327884),(893,9664323631),(904,6789108968389117878408),(906,8265069192108837552161),(909,1094495120471548102),(912,8634058125027982229642),(913,14832836817),(914,1884374),(915,13893189833),(916,127005875322926),(917,123709488226505),(920,10551947470165694996502),(921,86446239720618521975595030),(922,129206509478033),(924,1008925627771396248),(925,1094503917638443206),(926,128106997817542),(927,85768416796703),(928,3383599),(930,1139531116342124698),(931,8486367051903113371681),(932,1058466873409683663),(933,12282380345),(934,8966198612941531054278),(935,55616786528941771397922950),(936,1094495670428688586),(937,119311240405195),(938,119311240388806),(939,113813212455110),(940,118211460325511),(941,116562259992721),(942,133603012305043),(943,129205167055014),(944,133603213639863),(945,15828238769223822409760),(946,1094478076094898346),(947,11806425149669892284448),(948,1491031),(949,1753270),(950,1040440377856114857),(951,1008911880251637793),(952,1044962120431952007),(953,1094477525801844870),(954,123708951281809),(955,15100797073),(956,133605831139541),(957,1062978718233125037),(958,138554908508345),(959,109962371203209),(960,14430118089),(963,864770298594459679),(964,1080990919330029743),(965,94909310753740078514135066),(966,1139513522008596634),(967,3514721),(970,29319845686869884500394006),(971,3121473),(972,3383643),(973,864777999538053184),(974,2842939),(975,3416379),(977,29319845686888028321480733),(979,96768768712843),(980,127005875388591),(981,103366643826827),(982,309514329630174497402702397472),(984,12550660235),(986,1094504467595583658),(987,127005875372207),(988,29319698112943136233275424),(989,3416411),(990,1094503917571162290),(991,127008023118031),(993,1085494517078286505),(994,990912328639307915),(995,127005875364010),(996,1134992872366907451),(997,8486340029205837258813),(998,102816149790859),(999,118761685950611),(1000,118211795427475),(1001,9298253512116429856951),(1003,3481969),(1004,9003105606939157643476),(1005,1099011912359174291),(1007,127007553347719),(1008,37783211921949165929889821),(1009,4746544413540772804682851759382554),(1010,87421711761561),(1011,119311441748175),(1012,65289669010057027776749704),(1013,102816753819802),(1014,102816082665617),(1015,1445688469694595098),(1017,138554908508349),(1018,1085494516071653521),(1020,120407194820742),(1021,1053944579131490442),(1022,123149664657439),(1023,102266259202091),(1024,936862534497353867),(1025,132505379938511),(1027,129207784136843),(1030,3481963),(1031,32644945066126123295170586),(1032,842270998598623371),(1033,12685009069),(1034,11745444009),(1036,14020088508102268911676),(1037,127007553347785),(1039,1103487474238554264),(1040,1094495120404332698),(1041,13577366650333239574576),(1042,127008023109834),(1043,1013431426891849943),(1046,7084252354570109820987),(1047,118211594215559),(1050,936862535503896711),(1051,96768768565387),(1053,14698143891),(1054,123709488275654),(1055,927847086018789423),(1056,123709622509772),(1057,118211594543239),(1058,105565532823704),(1060,123709890977992),(1061,114363102093451),(1062,129204361674891),(1064,1035928531555958918),(1065,133603213631654),(1066,1094477526070542490),(1068,133605361385687),(1070,1032515441575152628765896966170),(1071,1094498968963555482),(1073,14430126281),(1075,120410617782426),(1076,10551929440923711389721),(1077,1094498968359362743),(1080,127007620407462),(1081,8634067138824709456076),(1082,11806479192865420607517),(1083,109412682498185),(1085,32342381650910976496230442),(1086,134702725243050),(1087,29319698112917294823981078),(1089,127008023134415),(1090,9335146991469098057834),(1091,1013413832088191132),(1092,13960339531),(1093,29319845736440270149648410),(1094,10671562897),(1095,102815075917981),(1098,1085494518957400233),(1101,6789122479188067098759),(1103,1589839395724034140),(1104,8966176068551625236614),(1105,1058448728716075162),(1106,10671570977),(1109,1135040711928479954),(1110,9298253517067185193170),(1112,9298240006267967594703),(1113,10551929453568162258970),(1114,100617193595046),(1116,10671595673),(1118,73450914556265487358607560),(1119,1040455772629491847),(1121,129206576603275),(1127,986403780672577675),(1128,8707921672962785788108),(1130,76171182131347190535807180),(1131,981886983818403975),(1133,123709488251033),(1134,133605092802707),(1135,127008023134343),(1136,1950094376806318112),(1137,4612208486017445355549),(1139,66497856824778177679360139),(1141,76171292834334579537576138),(1142,309514329630133965006056054801),(1143,1094498968963309715),(1144,34155991687204313848217632),(1145,12765709898993713274909),(1146,544757697290793403921059741836),(1147,29319845722916825407553565),(1148,11806353092076122865689),(1149,118761684885575),(1150,1085494518957662409),(1152,1094504467595583690),(1153,127008090284233),(1154,1139544311555875029),(1155,1139544311555596466),(1156,1139544311555612853),(1158,1058466873409249419),(1159,106115557032093),(1160,7674768884197953249416),(1162,37783211944482009621430304),(1163,13023964301730452537376),(1164,127008761258150),(1165,29319808829428677921341469),(1167,127008090284167),(1170,1414228699687387195),(1172,1094478076094898315),(1173,1094477526137757862),(1174,4317051569788533702696),(1176,87421711761553),(1177,8560329705972183711912),(1178,1089973376687325330),(1179,1089998115900416135),(1180,15503909071),(1181,1085496717980852429),(1183,11806479192865622130720),(1184,990912328638898323),(1185,11806479192865622065184),(1186,1302561),(1187,7969817691493806317713),(1189,8966176069101918019757),(1190,13356379571894910541866),(1191,130306826453197),(1192,120410416431258),(1193,1094478076094898330),(1194,6494033124652764766344),(1196,1044962122311327951),(1197,8670987639222433071242),(1198,34156139337730741036646417),(1202,133605160050835),(1204,127008090284239),(1205,1058460275534569670),(1206,8966203114341128659151),(1210,968389382498304138),(1211,1040455772629557383),(1212,1094495670428213395),(1213,1044962121035997319),(1214,1089990971155439762),(1215,1040449725315375251),(1216,1080990919330308294),(1217,130306356682952),(1218,34155991763778153507848224),(1223,131957033476273),(1225,8375664079363223412871),(1226,118761685901447),(1228,1085494518219399313),(1229,13893189814),(1230,1094503917571096746),(1231,70730204169238078947467402),(1233,14430101639),(1237,102816485294234),(1239,133605831155925),(1240,71031845175181499461410955),(1242,1094503917571219669),(1243,1085481321395085451),(1244,132502896558225),(1245,1044962122311000233),(1246,1053962173465280650),(1247,29319845736440270149992480),(1248,1094478076094881962),(1250,102815008776326),(1251,71032730812578761746538634),(1252,1094478076094660755),(1253,7674741838960152158348),(1254,8117414157133615882380),(1255,1040428282691272873),(1256,846779546028318867),(1257,94909975052723711884099631),(1258,106115288629401),(1262,1040451924875952282),(1263,19647258443765338347929626),(1265,8966135548799832473746),(1266,1035946125889749126),(1267,1094498968963571890),(1269,73450582456316567458594962),(1270,8265118742702674354337),(1271,11745443889),(1272,8633913996643820191879),(1273,127005942538415),(1274,120410416038027),(1275,11806208973588706598929),(1276,118211795869831),(1279,309519165923789295375412863002),(1283,1630414672719790122),(1284,1008919575893114927),(1286,76171182131347188388020378),(1287,96718677547955175890878481),(1288,12013789331),(1289,828762948495466634),(1290,123708951314577),(1291,842273747377635483),(1292,129207784546474),(1294,62871743471239490652143663),(1295,62871706577752443885592712),(1296,10671595665),(1297,12987070831177165439005),(1298,1085496717980573866),(1299,113261375897744),(1301,100617260753031),(1302,1135040711928258738),(1303,132504036835392),(1304,824250002012627091),(1305,132502896615590),(1306,102816082665626),(1307,8523413693231168536710),(1308,1094503917571063974),(1309,1094503917638443174),(1310,102816753819818),(1312,101716571013289),(1313,995415378779332754),(1314,837765749569536138),(1315,1139539913509134509),(1317,100617126535303),(1318,101717107974310),(1320,8966153565948462915718),(1325,1139513522210095274),(1326,127005338452103),(1328,127005405601927),(1329,123709286916241),(1330,1085496717980590253),(1332,7969898751338826858641),(1333,7969898769480768716945),(1335,12765628834750780792858),(1336,990912328639144093),(1337,8855486621102523211942),(1338,65894353330339971014918343),(1340,1135040711928242354),(1341,6863017556719449718930),(1342,981901830581215370),(1343,8892398125847945208020),(1344,1135040711928217778),(1345,1094503367748239538),(1346,129204428857483),(1347,15637799081),(1350,1040430481714544807),(1351,8634098642579275219111),(1355,8929061901823173083271),(1356,129207314800794),(1358,824257699600760999),(1359,824257699667894444),(1361,15385147569556775731260),(1363,133602945056915),(1364,70730646931632093517660294),(1365,7084252339176946802713),(1366,1080990919329906854),(1367,8707921672960638042284),(1368,828762948495360138),(1369,9298240006267967209642),(1370,1058472370632253579),(1371,12765628834200420999194),(1372,13355924648408021327914),(1375,1013431426757615773),(1376,842273747646120104),(1377,119857237434461),(1378,65893947393870761792094364),(1382,9298240006267967250602),(1383,133606435217622),(1385,114363102224523),(1387,842274846889312426),(1388,1094495120404078731),(1391,837748700830187567),(1392,1094503917571096749),(1395,133605361377434),(1396,1094502817254269129),(1397,11806208974138395328529),(1399,129205167055017),(1400,138554908549305),(1401,11806425149670160719904),(1404,837769598330101899),(1405,594274090083935937877033230476),(1407,1099011913835569335),(1412,1135040711928275127),(1413,1080990919329964198),(1414,1080990919330029734),(1415,120410416423051),(1416,106390084321065885076029457),(1418,1085496716705767594),(1419,8634058125025498710151),(1420,8966135553199758000274),(1421,127005405601961),(1424,1982551),(1425,138553095626845),(1426,927847080649809937),(1427,13824679953),(1428,76169411027718040785748122),(1429,13824811039),(1430,11812519982),(1431,14020088509750865256508),(1433,1053955569616281631),(1434,9664061471),(1437,100617059377297),(1439,864777999537930287),(1440,139100906021032),(1443,29319845736439718850330655),(1446,7674768860558251925640),(1447,76472675437228434505547921),(1448,981871590655615111),(1449,981886983952621703),(1450,7674750846159474008204),(1452,66498779112442267255906444),(1453,6789217058629136621704),(1454,37782510941182860168790047),(1457,128655344123947),(1459,9335147005211651268781),(1461,133602945179801),(1464,102814874558598),(1465,8634098644228005576842),(1466,1094478076094881946),(1470,128655343083563),(1472,1008893184392421393),(1473,864774697848676383),(1474,711652310518341665),(1476,83568722436119),(1478,119859249930267),(1479,12987435648586110173216),(1482,138548934877277),(1483,138544975421531),(1485,12987588805058301231136),(1488,73450730066282560789627019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e4424866516a9 0xda41bb84430962 0x12e50a83cf0096 0x33e36c81410d3d) (w 0x81a08acb830da1 0x8c44e74141843a 0xde40f184f8840f 0xd061ba85fc865b)) (q (w 0x29a21b4c38b1221 0x3a4090436d82ee 0xe4600d806c871b 0xec615382470529) (w 0x106e10a821d1659 0x10ce22e849908bd 0x91c105805f0419 0x1aac0a38114841b))) (q (q (w 0x2cba08ac28f0d06 0x1ada123c30b0f2e 0x73450e428f8426 0x1b7c10e82468887) (w 0x1b9c37586e10d9e 0x3b4350424780ba 0x78427a445381fe 0x35421188f288bf)) (q (w 0x1acc211c7990b72 0x102449644978be2 0x4d406d82170813 0x16cc32a86b7021e) (w 0x1af406a84230f6e 0x11b42ad85630d66 0xb8c18581b3042a 0x7bc204449990ea)))) (q (q (q (w 0x43c09a80db0ade 0x108c2d986550222 0x6cc24c86ad01aa 0x156c17188750616) (w 0x125c36c846d0abe 0x36e592866681ab 0x252c4a984b90921 0x95420e869305de)) (q (w 0x14d402641119642 0x1124088869f05de 0x1ada088cb2101aa 0xd240db41358452) (w 0x158c08886bc83df 0x3442dc88688223 0x1acc3f586890be2 0xc5c1538215061a))) (q (q (w 0x69449582110536 0x1df41a142298972 0x19244358b190c9e 0x68c5b8431784aa) (w 0x12dc3af88a30d26 0x2c8412a841d0452 0x2c8420e8ace8453 0x654175869e8693)) (q (w 0x9542b688530342 0x8a41a484b91642 0x6f43f581948453 0x1da411483168693) (w 0x1124590841d0222 0x35636c80d50ace 0x44632e83630b45 0x2206ac0d50d95))))) (q (q (q (q (w 0x1f1c1d242298116 0x1a442543178066 0x1d5c1d64069906e 0x108e26284de8813) (w 0xab40ca881110a1 0x25b43448b6b052a 0x112612a89650012 0x215403e803712a1)) (q (w 0x135418443a5874a 0x27141e586f9172a 0x143417782d101a2 0x12e40ca85cb04a6) (w 0x1f4c15382ad08e6 0xe94004875d0536 0x94e38c86d904aa 0x15245ca87e10d3d))) (q (q (w 0x143c4e28b710796 0x1f4c3d484b70c62 0x954004875d0536 0x1282153c7190db2) (w 0xf2c1d786f90252 0x212c07b845301fe 0x1a22094c71901a2 0x24ac1378195055a)) (q (w 0x200c1d6864f098e 0x95456981f3006e 0x4a4167426f9252 0x95449482d104de) (w 0xcd446e426f8b02 0x160413782a6874b 0x12e40f08b1484df 0x2dac2e38a8110a2)))) (q (q (q (w 0x9bc34482530892 0x172a129c58104aa 0xec40de81951026 0x95414c829508e6) (w 0x2e02137c2530d06 0xf44167866f01ee 0x76612a880103b2 0x1a5c2da86a10fc1)) (q (w 0x2dc436180fd0a92 0x76400486310a1e 0x12dc0d081950536 0xa6414a83b10d6e) (w 0x1a0c13787a914f2 0xad412986d10e0a 0x2bfa0ecc2550b02 0x25b440184150816))) (q (q (w 0x9541d280091002 0x1d741a4829884a7 0x254c42a81f304aa 0x1aa423f86f884df) (w 0x2baa1d8c5490afa 0x1f3431786b70bf2 0xf4429584a30cea 0x24a440082d1075e)) (q (w 0x160412a815f054e 0x2d412983570db2 0xec2129c70303b2 0x23413742a785a2) (w 0xa521d8caff04df 0xa9c026869f072e 0x25941ab404d84aa 0x241d8804d0862)))))) (q (q (q (q (q (w 0x2e84327404d8e32 0x200416888030252 0x1b640af804d1252 0x76405a870304a6) (w 0x1c92026c58104aa 0x14943ef41299346 0x7660d48339099a 0x214a129c1370edd)) (q (w 0x76409442a78026 0xfc2c386e9009a 0x133443884e0809b 0x15d44a943978eda) (w 0x21ac2a087d308aa 0xc12a83810972 0x2d9c2c643cb8ec2 0x1d842788a3d032a))) (q (q (w 0x102e12a8299033e 0x102c2a085390fa5 0x10241d683cb09c6 0x1d8412a82990352) (w 0x6a41cb440b854e 0x12b44ca8acf0796 0x9541d58409075a 0x102c2c187d3054e)) (q (w 0x13401f86e90ec2 0xe5e06786b2809b 0xd2642a81f30691 0x9542a085750fa5) (w 0x65440883c68797 0xd41d683cb098e 0xa540de82750692 0xeb612a89290532)))) (q (q (q (w 0x11cc3de84c70e41 0x9e40ca85371026 0xa641a480fd037a 0xec42ba877d0642) (w 0xeb412a82950012 0x11cc26389bc878f 0x254c4e8894b01fa 0xec413c8195078e)) (q (w 0xa540de83ad0012 0x221d8c2550532 0xec41e589530746 0x1ba41d68255052a) (w 0xd244a9404d809a 0xd2612a82950532 0xc621d6c2311635 0x199a1d8c23b0562))) (q (q (w 0x24c34886a5027e 0x4fe0c083b08127 0x121a0c0c0e11261 0x1434a43b182fe) (w 0xdc63e28370878f 0x12a16ec31d05b9 0x142c22f404b8306 0xc5e00183168797)) (q (w 0x1f9208bc3cd022d 0x3fc26943cd81ce 0x29840e383868817 0x221c3c3390ee2) (w 0x2b9c21780f50676 0x26021f2c3f507ca 0x1d62224c91f0676 0xc4421644558eb6))))) (q (q (q (q (w 0x260c1d44311866a 0xd44211447f8e4e 0x414016812a86a3 0x71c4e741058216) (w 0x1fb435b41c79376 0x121e06e8ab68847 0x42a0f3caf903cd 0x9642a34491900e)) (q (w 0x6ec45a449787f2 0x4ec09385b48377 0x12b620a85568933 0x1ba4387836509c9) (w 0x70c49544c58df2 0x1b62266c19b0bfe 0x134e31785f9061a 0x1284312865d0989))) (q (q (w 0x1a3c17186cc898b 0x41409244d58f92 0x17e118805e820b 0x2ee27980bb09f1) (w 0x1c4037817710ed 0x1b440aa866e80df 0x2ae206fc0df0d2e 0x25c1c64155839e)) (q (w 0x2400b8954871b 0xfe41d28a8289bf 0x9dc06443a584ae 0x225439244e5819a) (w 0x208401544f18ed6 0x13d60028a5089e7 0x13e634f81650ce9 0x1ea2285c2570f51)))) (q (q (q (w 0x84411881950496 0x1dac0d285931466 0x12dc1d142318e4a 0x17c44a2860c8a1b) (w 0x2d8c29ac2bd0bca 0x1a7c14d82d70a1a 0x164c39280e10eba 0xfc36c86cb01a2)) (q (w 0xb5c29a45378ed6 0x2414d80e30d3e 0x1c9414c82950352 0xfc36c86cb01a2) (w 0x14d65b185370ed6 0x6840ca84b508e1 0xa5c2db8033005a 0x85414d821902ba))) (q (q (w 0x544135860d0542 0x1c9425f869f05fa 0x1b2c06885930a5e 0x1adc3b5803f0db2) (w 0x62a016c7190a6e 0x288414d86750436 0xb6401680e302ba 0x12fc14185810e32)) (q (w 0x1c9401f86d90a5e 0x92c38785370d6e 0x17a440685930ed6 0x90c15f85e50be2) (w 0x8c45b180d10a6a 0x37c1b3402d8d96 0x22e436c8587111a 0x90c2c0802d0d12))))))) (q (q (q (q (q (q (w 0x1dac01f870f0a6a 0x1bea016c2310d6e 0xce415986e9111a 0x6a414c84cf0496) (w 0x201c278800902ba 0x1adc29b802d096e 0xfc2c987250462 0xae4556402d8ed6)) (q (w 0x1c943b5802d02ba 0x6a45398a3a805b 0x12dc40380090ed6 0x37e39285930a1a) (w 0x14440ca8a650c89 0x13c41b7832307e2 0xb4359849101be 0x133c15383390dd2))) (q (q (w 0x143400481a91232 0x1c943b584b7100e 0x10ec215402d8b26 0x165c21640df87da) (w 0x179c47c415d865e 0xa120c5c6890db2 0x54434b421983a2 0x9d40fe819482a3)) (q (w 0x8c642581388437 0x270215cc2e516e9 0x165c19142bf85ca 0xe8c09c42e5936a) (w 0x9ee13d812685fb 0x27e003803d013e 0x164a1b3c03f0db1 0x2b0221dc39f009a)))) (q (q (q (w 0x11c614b82990396 0x12d634481470d65 0x27c2267c005152d 0x8744c244f18006) (w 0x21ac1378b188a23 0xfc067426f84aa 0x85410e81128a6b 0x9060c882408a6f)) (q (w 0x26742bc80350599 0x149c26545578f6a 0x2c2a2adc1a70422 0x6a4586456d834e) (w 0x132c0e58aac8adf 0xd7c0e684e08397 0xd7e350888a839b 0x32a2bbc7ef127d))) (q (q (w 0x2340448b290fd6 0x24404c8b288af3 0x285c09c40918af2 0x6d43b340998346) (w 0xf2e1e58ab2836b 0x15e637889390c05 0x1af41a381590261 0xf94301415985b2)) (q (w 0x158c378855d0e2e 0x1f8c36543e58506 0x58c223891e8af7 0x4240ae800902d2) (w 0xbf409b8139100e 0xf944f183ed096e 0x1c5c30184b705fa 0xa0c2b186f10aba))))) (q (q (q (q (w 0x1c0c1f3835e85fb 0x10c4257842f0b02 0x39448f833b0892 0x4e409d80d1138a) (w 0x1bc425b82fd026e 0x180c2ae87170ac6 0xbf614183e50df2 0x12bc38c8a230e05)) (q (w 0x4ec07285810d3e 0x58c223435f8862 0x18941af810902d2 0xf9c1f684510f32) (w 0xcec224842f11fa 0x1bc40018005123e 0x180c2ae87170ac6 0x34414183e50df2))) (q (q (w 0x1b6416b818a8893 0xedc33a817102d6 0x1e642fc86250942 0x4ec234844f0c42) (w 0x1be417e870f06ca 0x1864306416b87ca 0x1c6436c84891586 0x1c0c2c1817502de)) (q (w 0x1b2c0f6869f02d6 0x4dc09d8449138a 0x1ba41b2813901a2 0x180c2b186f11272) (w 0xf9437c82fd0e1e 0x245c5c7418b8506 0x58c0b286d90912 0x1ba40b5869f02ce)))) (q (q (q (w 0x1c6449c813b0506 0x180c2c08b23026e 0xf9414185630de2 0xa0c2b1857882cb) (w 0x1e64312835e82cf 0x3444e28a6f123e 0x1b2c0b386e90272 0xf9437c8b2302ca)) (q (w 0x180c2c082fd0e1e 0x4dc14185630de2 0x59e2c3870282cb 0x160c38c416582ca) (w 0x1a7c33a830f02d7 0x5a40b986d90912 0xf9437c817502de 0x1c4c17e870f0506))) (q (q (w 0x55429b417382ca 0x2e6c31284d30cba 0x122436c87130dd2 0x1bc423489390506) (w 0xf9437c86030ac6 0x62c25982fd0e1e 0x5cc381813b02ca 0x6e403041558506)) (q (w 0x169401384d90076 0x170c27f80090c6a 0x146448f89650636 0x10c42028435070a) (w 0x147c32e87d70b2a 0x134c2f885f50946 0xefc11288f10602 0x1a24244815509f2)))))) (q (q (q (q (q (w 0x1c5c2b186f10ac2 0xbf438786030aba 0x594389818b0966 0xa0c0b987030276) (w 0x344336403b8db2 0x24e409c869f0dd2 0x180c2b186f102c6 0xbf438783e50df2)) (q (w 0x1c0c09d81650e26 0xea030c28302e6 0x20920aac0610b0a 0x2c4426286250222) (w 0x180c2b186f1077e 0x1c3c27e82830df2 0x19d40b8803a8223 0x55438c8b230222))) (q (q (w 0x4ec0b9870300c2 0x62c25982fd07ca 0xee09b81650e26 0x127c38140618d66) (w 0x219c22d884108c2 0x34406e878f0df2 0x1bc44a181590bee 0x52c21882830ac6)) (q (w 0x8d433a86d902ae 0x85401d86b3046e 0x1b6411e8b348223 0x1c640b2c21902ab) (w 0x85401d86b30b02 0x1c5c25b86b70e1e 0x5640ab41718aba 0xfd40a586f901ba)))) (q (q (q (w 0x8d408886750db2 0x158c3788171046e 0x1c5c01d86b30506 0xcbc23e41118aba) (w 0xfd438d886708b6 0x34c06e869f0df2 0x1b640a5815901a2 0x1bc411b82350cea)) (q (w 0x1c5c01d86b30ac6 0x160438c81110aba 0x59435b41118506 0x1c3c2c087190222) (w 0x1acc2ae8717096e 0x2d8a088c2150076 0x5520acc1cf0a42 0x160438c8159050a))) (q (q (w 0x85401d86b3056a 0xeaa0aac6b70222 0x2c9c19a89590a52 0x4440aa82370cea) (w 0xec35985630de2 0x55616c83468223 0x1cc414682890aed 0x162436c82d902aa)) (q (w 0xec35986f901ba 0x16242ed41598e32 0x16040ac41658b0e 0x5c601d815982ca) (w 0xfd44f583a308b5 0xa0c2b186f102e2 0x5c615a855d0e2e 0x130c3a9894f0a59))))) (q (q (q (q (w 0x2164217859d10e6 0x115c22d84b712fe 0x237c004417387ea 0x1bc41fa837102e6) (w 0x157438b84b70ac6 0xec088817102b2 0x5663df802a8223 0x56440187230c09)) (q (w 0x249457341598056 0x18bc2a485a10a86 0x1c6416c849f122a 0x161c2c086d90e06) (w 0xfd423084310b12 0x158c378811102b2 0x56442c855d0e2e 0x1c5c2b186f10222))) (q (q (w 0x180c01d81650aba 0x29c39841118506 0x5963fd86b682b3 0x69451b8099126d) (w 0x6ec13681f082e3 0x2c620b9cab10532 0x8240b941758496 0x1434403810882e7)) (q (w 0x214c3fd418b896e 0x1ffa0dcc0030346 0xaf418581cf13de 0x16ec2dc879f0be2) (w 0xad401f86d90e1e 0xfd424386f88377 0x10dc4f2861f07ce 0x1ba402e86b70372)))) (q (q (q (w 0x1c3c01f86b30db2 0xb9c20087128413 0xcc10786b715e6 0xfc36c830b042a) (w 0x148c3008840844b 0x17c4112807d0e06 0x8d621582bb0bca 0x8d611a82430a8d)) (q (w 0x1ffc40a82b30529 0x17c42f282bd039e 0x91405a82610542 0x42d685dd0166) (w 0xa0c20e824300f6 0x9c15a803f0db2 0x114429188888003 0x8d403e83e70e06))) (q (q (w 0x17c41128ae70df2 0xaec2f585e50c3e 0x2c29780090002 0x4c410483a51346) (w 0x1c3c35984b90376 0xe4381400188b2 0x1c642c18581004f 0x1ee01f86d905b2)) (q (w 0xfd442f87451155 0x34c06e869f0df2 0x6e403d40b381a2 0x1acc25c80b30002) (w 0x1ee0f083ca8003 0x1ea2059c3410491 0xf044b541b984da 0x82640f85428377)))))))) (q (q (q (q (q (q (q (w 0x10aa112c3ff0855 0x1c5a11ac71707da 0x11942e2423d9472 0x4dc5c2424588c6) (w 0x272a124c6830276 0x9861e28409008e 0x2162142c9e70e2d 0x6b438b428d85ca)) (q (w 0x19d40a68702835b 0x29c344414d8d66 0xbf62a38716856b 0xc060158ae91091) (w 0x1fca187c9390ed5 0x13d438b431b882a 0x27242ba87f28683 0x9641d185410c9e))) (q (q (w 0x926124867e84b3 0xc4531803516b1 0x23d2018c3d506fa 0x197a1a3c1f903ee) (w 0x19ea0a3c663028e 0x51e0a3815b0296 0x56e06e82d90575 0x1a721afc22b0aa1)) (q (w 0xc2c883eb08f6 0x12921c2c3770e4e 0x120406c43b78286 0x223435640d986ee) (w 0x12940a983b70d12 0xe1438380d90d32 0x233c23d86c50e1a 0x1c9c1d7875b07d6)))) (q (q (q (w 0x285437e85910752 0x130438483770006 0x1ab4121802881b3 0x103c07c84bb0a86) (w 0x27fc3838a9911aa 0x233c36283210e12 0xc7c1f5847b0e1a 0x178437e402986ee)) (q (w 0x164426083770052 0x36435b83770006 0xa43ad83a88053 0xa637183770d32) (w 0x1c5a06cc7b50e2d 0x92c38b40f987ea 0x92e127871682a7 0x1c5a127c2510e2d))) (q (q (w 0x14fc38b42518a82 0xf062a18716870b 0x1c5a1e5c4b70e2d 0x14bc25e43e58ee6) (w 0x100629e871687eb 0x1c5a1ffc52f07fd 0x14e438b44058a9a 0xfb61f687168813)) (q (w 0x1c5a1f8c3f10e2d 0xfec38b43f387e6 0xfe61fc871687f7 0x1c5a12fc52f04bd) (w 0x95c38b425584aa 0x103e3bc871684af 0x12ea21ac8210e2d 0x217c38b44498a5e))))) (q (q (q (q (w 0x11464508716889f 0x1c5a22bc8530e2d 0x22b438b4459910a 0x11f6482871688cb) (w 0x1c5a24fc73b0e2d 0x193c38b44a38eba 0x12be4808716894b 0x1c5a25bc52f126d)) (q (w 0x259438b44bb8fb2 0x13063a68716897b 0x1c5a261c9af0e2d 0x27ac38b44c592f2) (w 0x1366297893489a7 0x1c5a27ac8eb0e2d 0x1f6c38b451f9392 0x14a651687168a43))) (q (q (w 0x1c5a29cca810e2d 0x216438b453d917a 0x150632487168a7f 0x1c5a2a1c7650e2d) (w 0x2bfc38b4547920e 0x15464f187168a9b 0x1c5a2b0cad90e2d 0x153c38b457795ce)) (q (w 0x143e28787168a9f 0x1c5a2bcc5d10e2d 0x2c6438b457d9212 0x164e42e87168b23) (w 0x1c5a2cac99d0e2d 0x2dac38b459794f2 0x167e57087168b3b 0x1c5a2d1c5b10e2d)))) (q (q (q (w 0xd6438b45a58c82 0x11ce239871686b3 0x1c5a2a2c5450e2d 0x14bc37645a791de) (w 0x148e29187168b5b 0x1c5a02dc52f00b5 0xbc438b45b19612 0x16ce34d871685e3)) (q (w 0x28a1d1c3a30e2d 0xac38b40a38a5e 0x112e22587168057 0x1c5a2dbc7510e2d) (w 0x10438b45c39252 0x17165b387168083 0x1c5a2e5c6f30e2d 0x215438b45d18c76))) (q (q (w 0x178651d87168bbb 0x154a026c04d0e2d 0xd2438b45538a5e 0x179e297897c8693) (w 0x1c5a153c2a70e2d 0xe9438b44f389e6 0x125e24b8716874b 0x1c5a266c4cd0e2d)) (q (w 0x57438b45578aae 0xae615c871682bb 0x1c5a15fc2bf0e2d 0x143438b417582ea) (w 0xb9617287168a1b 0x1c5a0c5c18b0e2d 0x14bc26740018002 0x5c62978170899f)))))) (q (q (q (q (q (w 0x1c5a06fc0df0e2d 0x9bc38b450b8a16 0x17ae553871684df 0x1c5a2eac5d50e2d) (w 0x14bc11242098412 0xa361468716844b 0x1c5a180c3010e2d 0xd7400a425984b2)) (q (w 0xd761548447084e 0x1af2213c66b0e05 0x17b6096852f80c2 0x20416640998132) (w 0x2644e242cd8a3e 0xdfe07c837e8133 0x277204cc0990271 0x239a07ac0f507ee))) (q (q (w 0x2540fa451f8066 0x1c0c36c869f08d2 0x42c09340958d96 0x1dc34f410b939a) (w 0x7bc28b41f58e06 0x284426c41ef8a32 0xed43dc42998532 0x146618e86068a2f)) (q (w 0xf0208dc11b00d5 0x298c25845f58116 0x11c03285be8bfb 0xc62032c02105c2) (w 0x28c01545bf93aa 0xf2c03d45ff8ed6 0x44608886ca8c03 0x35e34f80d70df1)))) (q (q (q (w 0x1b420a8c15f02a1 0x54612481511556 0x57e26983a30aed 0x1c0a124ca870329) (w 0x20b436d44d39646 0x374222460589aa 0x5dc0c244458e62 0x181e3c586ca830b)) (q (w 0x135630284d50d7d 0x1bc2302c7330db1 0x18ac58845638ac6 0x1a12306c3bf1046) (w 0x8cc108806b037e 0x7544ea802f02f2 0x7563f983c0837f 0x1f7a1ffc3ff0055))) (q (q (w 0x492295ca610a56 0xa32075c48101d6 0x22c2092c3cb06de 0xf2c059428d8796) (w 0x25a426183108c23 0x71c0ca43118796 0x18040f0854f148e 0xfec30441c78796)) (q (w 0x6ec42044c38a1a 0xf2c0e3815e8377 0x1416282877a8a1b 0x1416282820b0329) (w 0x4e22a7c3cb0f11 0x10e43aa40e181c2 0x22300c33512d2 0x68c11080a501fa))))) (q (q (q (q (w 0xc7c1fe8464814b 0x161c4c084c1085a 0x8862c180050796 0xbfc18e840309e9) (w 0x161c2c182f909c2 0x132411e849f0382 0xbfa110c2210796 0x7041be83ab022e)) (q (w 0x130418f8464822f 0xbf41398a250a12 0x127c0e083cb070a 0x1302139c0d9047a) (w 0xfb40ba8195144a 0x127c0e083cb063e 0xbfe1108273047a 0x9cc17f842d07f9))) (q (q (w 0x1c1e58a1905ca 0x138418e84f484e7 0x54c2be84a514fe 0x9cc01b84af0176) (w 0x8f424f81c10796 0x45c4ad42738442 0x1384216831d04de 0x127c0e083cb1302)) (q (w 0x9cc11e8221034a 0x160c23241178b0e 0xcbc1be800707fa 0x28642ca83230656) (w 0x14f20e0c1170796 0x1384009800906f2 0xf2c289818f155a 0xfcc1f685870443)))) (q (q (q (w 0x45c50c859501b2 0x9ce1e581c1063e 0x3642c3842b0441 0x45c50c82e50b2a) (w 0x9cc1e581c1063e 0x83c0c785ce8443 0x95c2c38513159a 0xc7c50c80d90442)) (q (w 0x160c1e581c1094a 0xcac1b583228383 0xcec1fc80088443 0x234418e846514ea) (w 0x160c08b83cb0442 0x8860e084af006e 0x79c0ca82491375 0x2412b824f0bbe))) (q (q (w 0x23442c3833908a2 0x88418f8321094a 0x45c1e584af006e 0x161c27a41e78382) (w 0x13bc2c183210443 0x24ca124c1c103ce 0x9ce1e5819102a6 0x9cc05d81a104b5)) (q (w 0x29ea05dc3cb0bc2 0xd4427081cb0322 0x173a0e5c3cb0176 0x72c29c85970322) (w 0xfe400482f903ca 0x140c2328a750676 0x160c08b83cb0646 0x9240e081e709de))))))) (q (q (q (q (q (q (w 0x160c18e8220822f 0x72e0e081e709de 0x9240e5847f022d 0x45e0e081e709de) (w 0x70603881f7047d 0x80c0e0818f15f5 0x63e2c3817f008e 0x63c47a850100e1)) (q (w 0xc84101817f0b0e 0x67c22b418f808e 0xbac1778b71032a 0x73400a41c18a86) (w 0x28d44d58194802b 0x10d20e5c1e115de 0xf443ac41cd86ea 0x199c0a286a483cf))) (q (q (w 0x12aa0a2c1470cfe 0x240a0a3c467113e 0x26fa110c32305ca 0x92638186f9172e) (w 0x92409d836904a5 0x140c25783630b12 0x13042c081170982 0x10bc00783e701f2)) (q (w 0x57421882e5047a 0x2aba007c91f0676 0x5762c085df151a 0x8f618e85810bbd) (w 0x2abc0ca84dd1615 0x93c0ae85e1047a 0xfe424b854505fa 0x141c25783730012)))) (q (q (q (w 0x11f4110831d1432 0x11920aec00f0796 0x8f61e583f9081e 0x92612d84130175) (w 0x92429c81910355 0xc7450c838f03c6 0xf2c2a883ed0442 0x6ae007823d0012)) (q (w 0x88617282350441 0x241c780590355 0x8f411083cb0a06 0xa2c2214059801e) (w 0xf2c29c81950176 0x135412340bb8d6e 0x1fcc13f84990a3e 0x2ec0a982510a92))) (q (q (w 0x16401f81390d66 0xbc27986b70a06 0x79425783951186 0xcc01b81e303ba) (w 0xc84007823d0012 0x45c1e582211432 0x8a4142402f82ba 0x286401785610aee)) (q (w 0xbe1e5800f0442 0xcec4c08401085d 0x2b0452d4037923e 0x7240654059832a) (w 0x25c21f817b0b82 0xf2c01a8a0c8177 0x21420aec1e50b2a 0x6cc03f417b8406))))) (q (q (q (q (w 0x17e42d0830b0612 0x138c22c8af080ff 0x128c12b83a50782 0xaca0d5c3f9097a) (w 0x19403841c98a8e 0x12e1e7804b00e6 0x2ec011835304d1 0x53c5ae40238b82)) (q (w 0x2ee0e085dc80cb 0x155a0e0c3ff1485 0x64c1a341dd83ca 0x25a42f388828327) (w 0xce400a897a83cb 0x19cc3ad884a802b 0xc5c35b86b1009e 0x19c40b087068443))) (q (q (w 0xa455a86330f96 0xe7c36286d30d32 0x1adc07780d1007e 0x17943034029862e) (w 0x58635b8af30be2 0x58434f82d70d95 0xa42ca8515167e 0x34437883770abe)) (q (w 0xfc1cb82210066 0x1341d383f101de 0x3e418b86b7073e 0xa440183a88053) (w 0x2da014c3f106ee 0xc8c20c83c10486 0x11ec42483a90726 0xa42b98397161e)))) (q (q (q (w 0x1341d389f501de 0xfc1bb8007073e 0xa405482f68053 0x2a41ed80288153) (w 0x1daa054c6030053 0x2a41bb8029104a 0x2a607c845a8053 0xd0205bc01706d1)) (q (w 0x292c35b41618356 0xa5c0e181948443 0xc5228a4d0422 0x68c3af82970346) (w 0x99c1a581b68453 0x1894185830d0aaa 0x6e44f941b78be2 0x8d600b84e48373))) (q (q (w 0x52601f81490a5d 0x1a2211ec03f0145 0x9b41e041498292 0xe1c35b424784f2) (w 0x162c0a487028493 0x48413887aa8293 0x31a127c2f5007a 0x4fc00f82b10236)) (q (w 0x7e09d81490476 0x1cc02387810645 0x41404e80bf00d6 0x7c487406b8632) (w 0x52409d85bf00e7 0x2fc3c08074818f 0x3bc09381210902 0x524063804509be)))))) (q (q (q (q (q (w 0x31e09d80730632 0x25c075844114d5 0x4ec0a48073018e 0x234062842a80e7) (w 0x11408582230732 0x25e0038097032a 0xc8c3ad804700dd 0x10b41b6840d0382)) (q (w 0x287a037c1050856 0x1bc2e380c50e46 0x1d6c03a406f820a 0x10ac035811d0382) (w 0x1bc04e80c1017e 0x1ae18c82af012e 0x1cc00f813b0292 0x137a037c01f121e))) (q (q (w 0x654022838d04ba 0x1bc14982e9055e 0x1be00f813b0292 0x93a039c2390329) (w 0x26c44d800901da 0x7c09d8073055e 0x652039c14900de 0x8e400f80730332)) (q (w 0xd3c015407380de 0x123404582810aa6 0x171c07589cd0242 0x32c010806300ce) (w 0xaa031c09b0e22 0xa0203ac7231096 0x122c03a825f0aa6 0x484095844101de)))) (q (q (q (w 0x18c004803d0196 0xfc157809b1136 0x4ec0a48073032a 0x243c0378239003e) (w 0x1724215401f803e 0xfc29740638142 0x7c39f84e680df 0x7e2c5814d00de)) (q (w 0x17d200ec4410039 0x4dc00f406f87f2 0x179c217401f8276 0x63c0b24073885a) (w 0x10fc42085a5028a 0x29c4417853f0006 0x3e44a2801f072e 0x1dbc05b85c680eb))) (q (q (w 0x4ec2db8075022a 0x1d629f8945003e 0x2afc24084410229 0x7c1cb853f00ea) (w 0xb742404075928a 0x251400f81150b6a 0x4f419882688117 0x7c04584791092)) (q (w 0x2d34420408b928a 0x10fc09e8097828a 0x7c09d808b0962 0x9ec1d8409b928a) (w 0x16b405140a1808e 0x2840788877085e 0x1dfc0388193032a 0x514023809b0032))))) (q (q (q (q (w 0x10e421e8841027a 0x7c09d84b1087e 0x1d60458075128a 0x16d409d8b4d0b8d) (w 0x1d408a876f002e 0x1fa2045c01f128a 0x11419181950662 0x2740368045808e)) (q (w 0x22c11a80c9019a 0x4542da876f002e 0x251400f813b00ea 0x12c416e82e080eb) (w 0x7c09d84a70ede 0xe44170408b928a 0x22c08a81450962 0x22e4a2801f0276))) (q (q (w 0xd843ac82250601 0x121417083310036 0x4ec08a81450962 0x1d44a28005003e) (w 0xb8408e801c8037 0x274022401d8962 0x5c11a80cd0192 0x22c00d801d0ede)) (q (w 0x6e4a2801f0276 0x4f4049801700c5 0x1400f813b0036 0x1d1c37e401b928a) (w 0x1dbc00b8b4c803b 0x4ec21f85c70b6a 0x11600d8945003e 0x4ec08a80970035)))) (q (q (q (w 0x251400f8045027a 0xe0c16f839c8117 0x6540508b530ebe 0x1dfc0388193047e) (w 0x161c3ac808b0032 0x10f44208abf008e 0x4f40a285830872 0x1d400d8045022a)) (q (w 0x2514001801f0276 0x514134876e8033 0x6e0088945003e 0x5c08a883d14c5) (w 0x251400f80110036 0x247c1ed40118032 0x298c21c842b07da 0x644a2801f028a))) (q (q (w 0x84c0e181f0802f 0x4c513801b8422 0x41c27280cd04d2 0x10fc064809d14c6) (w 0x5c00c80110276 0x5c21f8063128a 0x176c00880050276 0x176a008c01f128a)) (q (w 0x440044013803e 0x298c3c083de802f 0xdc422e83eb0716 0x161c077843f0962) (w 0xa423c890d0276 0xdc200cc013002e 0xf4091809f0822 0x3bc4868019028a))))))))) (q (q (q (q (q (q (q (q (w 0x7c09d8479002e 0x7c1cb40178026 0x236c09e4017802e 0x250200cc3f7003e) (w 0x5c1fb801908f2 0x1fe445280178026 0x9200bc011002e 0x660368071038a)) (q (w 0x1b62012c8630645 0x18e00f8045896a 0x174c389406d928a 0x1adc37286a303a2) (w 0x136414d87c7032e 0x1c64065833f0db2 0x4400f842d01be 0x1c64a2813b013a))) (q (q (w 0x1b2c10c85370e25 0x1af44a286b31666 0x19c13a8b5a80eb 0x160c1cd883705f6) (w 0x298c242809d030a 0x1c6403a86d880cf 0x13dc03880670d6e 0x4140c281ff0066)) (q (w 0x4ec242809d0062 0xf644a28017003e 0x2104531800707ae 0xe5c036858307aa) (w 0x22018c945003e 0x4453188410f9e 0x19d2018c03107aa 0x1acc01880338296)))) (q (q (q (w 0xc416d879b128a 0x25142ed801f128a 0x26e435b4031803e 0x45406f875a80cf) (w 0x7c01889450ede 0x171c4b4801d0ab2 0xc408a876f078a 0x37a00ec01f128a)) (q (w 0x52c338806d8ab2 0x514083843f12d2 0xc41e78945003e 0x1b644a286b3003a) (w 0x1cac170401d803e 0x24c21f80318962 0x7c09d81450ede 0x1acc17080ce80e3))) (q (q (w 0x7c09d84b10e56 0x25142ed8945003a 0x10fc2ed4075803e 0x251400f80750117) (w 0x984420803080eb 0x1c403a8115027a 0x744a2801f0276 0x210402380188063)) (q (w 0xac2588019887a 0x7400b801107b6 0x4540a2813d0276 0x11e00f89450062) (w 0x4a03ac09f0245 0x10fc2584097928a 0x11c1ed802b012e 0x7400b813b0062))))) (q (q (q (q (w 0x12c41518396802f 0x744a2801f0276 0x7c2ed8017802e 0x8dc35b4031928a) (w 0x7c0458030808f 0x6400b4031928a 0xc408a813d028a 0x7c09d8945003a)) (q (w 0xca419140178022 0x24401082e08033 0x23c04484b10192 0x1f442158a63011a) (w 0x160c00b801f0276 0x4c0088009087e 0x24c0118008803b 0x7c09d843f003a))) (q (q (w 0x4603180130022 0xf421c8abf00e9 0x48c2088a62803b 0x1cac0e040218962) (w 0x841708479090a 0x7601e801d0856 0x2d409e814501da 0x1c00980170276)) (q (w 0x298a010c01f0022 0x8e0c284b1013a 0xf401184a90c15 0x4400b813b01da) (w 0xe5c011c013087e 0xc600f80210d12 0xc4352878705b5 0x1b4369403d803e)))) (q (q (q (w 0xf40388969020e 0x84344843f0062 0x1aca010c013003e 0x72010c0210066) (w 0x4ec07680210046 0x4c0088007002e 0x464a2801f072e 0x4e21687e7085d)) (q (w 0x267a00bc43b09e1 0x7600187df0672 0x1ada00fc1b3035d 0x8ac35b402195de) (w 0xc611386b68047 0x1ada019c1d30d6d 0xb54185403d946a 0x1b62b686b680c7))) (q (q (w 0x1ada038c1cb0d6d 0x2d7406a4075838e 0x6e400d4089825a 0x2d1a045c1a513e6) (w 0x1b2c37c869f08d2 0x1d3a047c6f10e06 0x85c03f4091830e 0xbc2ad833c80ff)) (q (w 0xf2c0d284171232 0x44404586bc8127 0xb6408640978c8a 0xbc378409b81ba) (w 0x25c374409d8162 0x12ac3c78204812f 0x26c16c84310d6e 0x1b2c38c896901ba)))))) (q (q (q (q (q (w 0x25c17b86d90e06 0x27e05185870b02 0xde40ba859f0329 0x127a003c3cb000e) (w 0x1294191832b09b6 0x25a4003800904ae 0x22544bb893b05ca 0xfb444140078796)) (q (w 0x27c04b87bf1006 0x1c640328166812f 0x1b6c5ae8a2e80cb 0x1b2c04b86f100ca) (w 0x59a032c6f90b02 0x19636c8065029e 0x25e35e80110ac5 0x1ba404fc08b0c89))) (q (q (w 0xbda058c0a30143 0x2de05880b59272 0x2fe4b483350375 0x1c4a060c08b0d6d) (w 0x6dc28d40c580ca 0xd8c4d840c7876a 0xfe422280090922 0xf2c007842b07ce)) (q (w 0x23ec1d0400f825a 0x1a7c007870f090e 0x11a421887bb0c1e 0x1e5443f85bb0b7a) (w 0x3743b587030e62 0xd142aa400f8d96 0x1e6430786250742 0x184c1f484870c3a)))) (q (q (q (w 0x15c1438599048a 0x1c3c1b2820108c6 0x3c04e80af0156 0x1af4043805d0d6e) (w 0x1ba438183b50ed2 0x3e37c80a10d96 0x15e02e854f0d6d 0x3e06280b7001d)) (q (w 0x1b2c007809b02d5 0x26e37c86e90c8a 0x2ae35e815502d5 0x178c0c180df0bf9) (w 0x21c05581590d12 0x1b2c06e876b0d7a 0x3c04d86f90bfe 0x13ec06c400f816e))) (q (q (w 0xb4c1c481ef039e 0x17c40ed876705aa 0x16f42dc87d70bae 0x26e10e8283097e) (w 0x15e45a789470329 0x2e2438c846102ee 0xb41728089168e 0xbc39a86f1011e)) (q (w 0x26c302804f0cea 0x1b2c381854f0d6e 0x19405b800f0e26 0xe243b34089825a) (w 0x22c35b8b63043a 0x17c40ed82d505a6 0x12fc2de85b90bae 0x135c288408f8506))))) (q (q (q (q (w 0xb4c122818d077a 0x1544ef858f05aa 0x10845a380ad043a 0x22c37886b716c6) (w 0x23c302800b1272 0x1c4c36580dd0e06 0x2240968065001e 0x15616c816a8017)) (q (w 0x179415e808b16c5 0x154044c1db0be2 0x45c38986cb01ba 0x1be405b80650016) (w 0x2c187800e8017 0x191438a400b8db2 0x3e09681170a9e 0x56c24380830ad5))) (q (q (w 0x19742d0861f0caa 0x12cc08f863f0c7a 0x203c23586b70f12 0x1c6416c84fd0172) (w 0x1c4c387858306ca 0xa0c0a786e90e06 0x194365800f01ba 0x1b7a007c00b016e)) (q (w 0x443b5800f013e 0x142406c400f8016 0x6840a08195039e 0x2a02ac579032e) (w 0x12c02240658ffa 0x1940a5813b0cea 0x4b4005800f072e 0x1fd4322400b8db2)))) (q (q (q (w 0x3e05180870dd2 0x1912022c643018d 0x4943b580b10126 0x15a025c0b10016) (w 0x112025c04b0162 0x1daa022c5f100c6 0xf2c005804b02be 0x2d4025c6e90162)) (q (w 0x22fc261800880af 0xa402b83cb0166 0x116a025c00b0096 0x22202bc8df0ad2) (w 0x18e36580d305ae 0x12c1fa87890ca5 0x432007c0a3001e 0xbda032c2d901a6))) (q (q (w 0xfd44bb8009062a 0x28c025800b0052 0xa418a80088107 0x20c007408992ee) (w 0x3e41b88056801f 0x22e07c888280af 0xf441d4880d140d 0xb5c30382e70bd2)) (q (w 0x1b2c096869f01a6 0x1945b186b70e1e 0x22032c6cb0d3e 0x23e01484f10a16) (w 0x1f7a049c32b0791 0x17c4507867507a2 0x120426284eb0012 0x1c6416c80650126))))))) (q (q (q (q (q (q (w 0xa438786cb0b02 0x23c35b8b630966 0x22032c04b0016 0x24e01485a712ee) (w 0x26e0048b730029 0xc1c38c8483098a 0x18c34f808f0d6e 0xa404980650e26)) (q (w 0x176c007800b0142 0x1c3c38186cb025a 0x44435e40658096 0xa24470408f80ca) (w 0x10c42aa887f0c5e 0x1a7c06982d70a7e 0x1dac1da86bd0d96 0x189c16c8aa2813f))) (q (q (w 0x118424183e30e32 0x1b2c3b5809f00ae 0x1c4c374870f0e06 0x176c007800b011e) (w 0x15e032804b025a 0x15c047c08b0ed5 0x1b64005800f00ca 0x15a032c58700af)) (q (w 0x209c2e5409f8b06 0x282056c47508ee 0x18c34f40838106 0x206c42440638e26) (w 0x2c05080570b56 0x13ac00b8b62815f 0x131425985f10012 0x1c3c04982d903b6)))) (q (q (q (w 0x1c64365871300c6 0x194057808b0052 0x2c02580a10106 0x1f7a00bc6d9013e) (w 0x131433a8009079e 0xd9c0a5802908f2 0x28404180170a6a 0x14fa00bc0570016)) (q (w 0x2ac09882b50bc6 0x1af405680a901a2 0x5c02b876b0d96 0x2e36c800b001e) (w 0x1ada007c6170b6d 0x25c005404b9616 0x5e1ed800b802e 0x6a02bc0dd0df1))) (q (q (w 0x68c515829702a6 0x2cac031c6b70037 0x20e15b80658072 0xfb419b845506a9) (w 0x126c01c8843132a 0x1c942c08083056e 0x5c00587190c06 0xa407c89748107)) (q (w 0x194381408b8b4e 0x27e27886b680cb 0xa6c2518a850011 0x1adc11b893f0036) (w 0x6b402e80870be6 0xb6437c85870e06 0x5fc08240a1873e 0x98c34f827504ee))))) (q (q (q (q (w 0x6541f3853711e6 0x2cec4f2861f03c6 0x8a40eb84370012 0x19d41a0805d0d6e) (w 0x284389806500a2 0x20c16c800b025a 0xac36586f901ba 0x1092032c017073e)) (q (w 0x128421883af097a 0x6b403e86270956 0x1be42b3870309a6 0xdac2d780088143) (w 0x2a629183a906f2 0x19437489a30142 0x1b2c16c8603002e 0x2c392800b0106))) (q (q (w 0x161c03e870280cb 0xf440f380091096 0x1c4c02e86e9074a 0x9ac027821d0cea) (w 0x4b400087ff0d6e 0x2c36580570e1e 0x1c9400b80650106 0x600586030016)) (q (w 0x2c39280d10aed 0x191202bc001002e 0x3e41cf89e50036 0x10c42a489148037) (w 0x1d2429f806f08c2 0x210c25c8009039a 0x6c37480290116 0x12e200dc0f905b2)))) (q (q (q (w 0xaec12182850b4a 0xe7c19340658f3e 0x1bc00786e880df 0x24fc14d853f104e) (w 0x6c38180650be6 0x15c39280f905b2 0x20c00b800b0d96 0x600586030002)) (q (w 0x3e00980df0031 0x2a72009c2470329 0x5e14a829702a6 0x1b6200cc9a30151) (w 0x2c39240018002 0x1c92000c0010022 0x14cc163400b8022 0x134a008c8e308da))) (q (q (w 0x1c0c1da87950b0a 0x7ac0f9806a8037 0x844107819d037e 0x1740bc86b70466) (w 0x19dc028869f0cea 0x274053870f0d12 0x1be43898b8d0036 0x444374876b0d96)) (q (w 0x162c096803f0e06 0x6c01f86bc8037 0x15a41bf401b847a 0xedc2d98a610d3e) (w 0xed4043870f0466 0x1dac38987190a1a 0x1c0c2c48585007e 0x1914365858b0036)))))) (q (q (q (q (q (w 0xfc35e86e90aba 0x24e401f876a8037 0x180c01f80970036 0x87c306401b807e) (w 0x1af400d806080a3 0x25a4385401b807e 0x1ada02bc3570862 0x78c35b40658336)) (q (w 0x1be0f086b680d7 0x1ada03ec1a30d6d 0x77c35b4083834e 0x2760d286b6810f) (w 0x1ada050c19d0d6d 0x204c35b40a9845e 0x2b642686b68157 0x1ada057c8150d6d))) (q (q (w 0x264c35b40b18f86 0x2de52086b68167 0x1ada062c9c70d6d 0x28ac35b40c78ebe) (w 0x32e50986b68193 0x1ada066c9b70d6d 0x2b5c35b40cf951e 0x356101850e81a7)) (q (w 0x1ada06cc20308e5 0x80c1e340dd8416 0x3ae1dd86b681bf 0x1ada076c1e90d6d) (w 0xbe435b40ef8556 0x41622586b681e3 0x18c2020c0410d6d 0x10a435b41078406)))) (q (q (q (w 0x43623786b68217 0x1ada088c20306b5 0x117c35b41159146 0x4761d686b68237) (w 0x1ada08fc32d0d6d 0x297435b4121840e 0x49620586b68247 0x1ada034c0690d6d)) (q (w 0x83435b4127953e 0x17e02f86b68257 0x15ea098c4cd0d6d 0x5cc35b413d8406) (w 0x5160b886b6827f 0x1ada03dc07b0d6d 0xbc435b41498ab6 0x5361af86b68297))) (q (q (w 0x1ada040c0810d6d 0xb3435b414f8f4e 0x26604c86b682a7 0x1ada0aac52b0d6d) (w 0x29435b41598a0a 0x56e28586b6814b 0x1ada0afc22d0d6d 0x8a435b41658372)) (q (w 0x5c6101861082cf 0x1ada00bc0170d6d 0x11b405c4173899e 0x4629880108173) (w 0x20c085898f1659 0x6c000806082eb 0x6c00086b280c3 0x88409f828e8003))))) (q (q (q (q (w 0x4fe001800500fa 0x9e03086bd004e 0x3040bbc0610d79 0x22013c02702f3) (w 0x49a0bfc0291076 0x6f40094127829e 0x32c2f5808d108a 0xf6c00c8ab50012)) (q (w 0x59c000813902de 0x4e013801b02ee 0x6ac00485230461 0x27c1ed80010e4a) (w 0x304009802702ee 0x8c093401382ee 0x3be00980ef032a 0x49e55483a50011))) (q (q (w 0x17ac12380650219 0x4fc00480cb011a 0x622065c0ed0272 0x167409b826500d2) (w 0x5fc09380ef0272 0x6c065809f0b0e 0x5dc1ed80010026 0x288446b401382f2)) (q (w 0x6c36c40698272 0x2412b817a813f 0xe43818019156a 0x4a41ed81770026) (w 0x38c0b689de8033 0x6ac004813901a2 0x1b2c392821d03a2 0x1c3c1ed80010e26)))) (q (q (q (w 0x4c00c8603013e 0xd741c088348197 0x58c0b485190e72 0x26544fc808b0212) (w 0x1409c81370e4a 0x41ed80cb0006 0x2c30180190972 0xf0c00781888007)) (q (w 0x38c2c3813707a2 0x6ac00481390462 0xc00d83db0e4a 0xe094800102ee) (w 0xc05183110ed5 0xfcc2b88008800b 0x4bc20485a30976 0xf2c0b8858d12ee))) (q (q (w 0xc27180130036 0xc00280b50002 0x2e49c8002800b 0x1a007c1ed0fc9) (w 0x1e001801302e2 0x5dc003800b05ed 0x27b40994005800a 0x7941a183ef011a)) (q (w 0x4bc47e8089085e 0xfd417b833512d2 0x40bb8003000a 0xfec1ac85d0800f) (w 0x2c0ec80088017 0x13aa00cc0290b02 0x27dc3d185f108c2 0x1a7c33a82d7077e)))))))) (q (q (q (q (q (q (q (w 0x822044c3cd111a 0x128c1fd85eb0342 0x12cc044809b04ae 0x1c3c36c80290126) (w 0x22e404a40298e26 0x15c4468675077e 0xa437c84bf083e 0x2df436c8713043a)) (q (w 0x1c0c36586f10026 0x5dc00389390036 0x2260018001000a 0x17643b382a10711) (w 0x257431784ff0bf2 0x24c43448675092a 0x3e10e81ed001e 0x1a7c00781a90029))) (q (q (w 0xa437c80891236 0x12fc0308713043a 0x6c36c86cb0e06 0x1c387801316fa) (w 0x14001800102ee 0x274c3ce81f4801f 0x4c20f80571172 0x560008003097e)) (q (w 0x1eb4014c07f0c5d 0x1be416c80150956 0x3c2c080190e32 0x1c0c36586d916fa) (w 0x5dc00389390de2 0x4c030801b000a 0x45a002c0010006 0x4c05f82f702e2)))) (q (q (q (w 0x2532001c0050006 0x191c2f883af0cba 0x1c6416c84fd1286 0x1c3c389821d0b06) (w 0x1b640018b7d0b0e 0x4c00d80050d96 0x4ec09b80008007 0x16a001c003000b)) (q (w 0x5cc26c809d0bf6 0x131c2b840078006 0x17ec26c800900e6 0x109c3d1400f896e) (w 0x17ec00780e10d3e 0x40bb84b70d96 0x5040cb8298801f 0x1143a0800f16fa))) (q (q (w 0x15641da86cb043a 0x6c37486d907b6 0x5dc0008003004e 0x3e381871305ee) (w 0x5dc06080630071 0x6d43744013801e 0x14fc19384310536 0x1a40be401581f2)) (q (w 0x180c01c809f002a 0xc0098001001e 0x237c3fc40158e4a 0x1ba200cc0f90aee) (w 0x6c424740278006 0x1d040068141003e 0x15945be80450b9a 0xbc01383b50d96))))) (q (q (q (q (w 0x3c030809f043a 0x107400a84bf0026 0x13e4068834c801b 0x179402981370272) (w 0x7e10e8b7d008a 0x16342b780550ba9 0x7c001801b0796 0x3c36580450e82)) (q (w 0x9c000821d097e 0x54006809f02ee 0x3638187130026 0x44c14a82410565) (w 0x3c4200816f00ca 0x160c4f280ad00d6 0xc00d81670012 0x19d2007c77702c2))) (q (q (w 0x3c387816b0772 0x1b6438986cb0eee 0x6c0bb86e90e4a 0x41ed800d0006) (w 0xc00d883e801f 0x563bb86fa8027 0xc006801f8dd2 0x3e0bc8001001e)) (q (w 0x3c0008003003d 0x604021400d801a 0x36002800c801f 0x30c159401f8b02) (w 0x19c04e86bc805f 0xcf2021c00d00c2 0x14b41ee88710552 0x1374156889509da)))) (q (q (q (w 0x65402f80dd0162 0x53424981650b5a 0x27425b800d0006 0x5940178a30808b) (w 0x1c24985ad0856 0x1141fa8895028a 0x6c0218177013a 0x341ed80010006)) (q (w 0x3d41d38008800f 0x5dc1ed84b705ee 0xc0be402f8002 0x1a7c00881568087) (w 0xbc00686cb0df2 0xf6c0bb84b7001e 0x10c00340118002 0x1e00685870022))) (q (q (w 0x1c07385770e49 0x34408040118002 0x15dc19389e5105e 0x1b2c392816d01f2) (w 0xc00d80110db2 0x3a008c177000e 0x22007c00100d2 0x4003826500c6)) (q (w 0x1c6447686f8805f 0x1ba400f80438cea 0x1b2c00d86d90006 0x1c940b0802f1442) (w 0x5dc00380010022 0x1e41d9829e808b 0x1dc15284a10956 0x16a430f878f021e)))))) (q (q (q (q (q (w 0x1a7c37c80d7086e 0x5b400f86a10e32 0x1b643658703008a 0xc00d80110dd2) (w 0x342c38177000e 0x201c1bd84328023 0x1c0c58138803f 0x30400840458002)) (q (w 0x154510817c80ab 0x15600081770006 0x7c19183330011 0xf2c016836f089e) (w 0x2e2c0800b0032 0xd5c511802911ed 0x2df40298675111a 0x30434f8b950016))) (q (q (w 0x1b2c36c82d900aa 0x6438186e90e32 0x160400180610036 0x5dc0068011000e) (w 0x56c01740018002 0x1e0bb8011000e 0x1c000800f0025 0x9c0218ade8017)) (q (w 0x3c003800b1412 0x400685810006 0x1be406b813c8007 0x30402280270d96) (w 0x400184d50d42 0x4400d81770b02 0x140068587001a 0xe1b386028003)))) (q (q (q (w 0x180c22480a5018d 0x2d042c640058002 0x180c00285430262 0x40378003060a) (w 0x1603880008007 0x2003c1430d65 0x92c000400b849a 0x3e1768000801b)) (q (w 0x2008c2eb0001 0xf94000401380de 0x6e07f80008033 0x200fc0fd0001) (w 0x3dc000402781f6 0xb616280008053 0x2017c0e50001 0xba4000404381e6))) (q (q (w 0x14e0748000808b 0x202ac2c90001 0xb3c000405b8596 0x18612a800080bf) (w 0x2019c0330001 0xb040004063810e 0x1ae161800080d3 0x2037c4570001)) (q (w 0x2cc000407190fa 0x1e6062800080ef 0x203fc5210001 0x28f4000403d807a) (w 0x2265608000810f 0x2045c5410001 0x150c0004093958a 0x26e2a68000812b))))) (q (q (q (q (w 0x204fc0d30001 0x2d0400040ad81aa 0x2ce21180008163 0x205fcb710001) (w 0x37c00040c181b2 0x31e2d88000818b 0x2065c1050001 0x10400040d38b86)) (q (w 0x35644780008083 0x206bc1070001 0xf4c00040d98bba 0x38608a800081bf) (w 0x205ec0bd0001 0x46c00040e385e6 0x39e24e800081cb 0x2010c0210001))) (q (q (w 0x13400040318062 0x3a60928000809b 0x2076c12b0001 0x114c00040ef8692) (w 0x3ce153800081e3 0x207ac1310001 0xae400040f783ba 0x3ee15f800081f3)) (q (w 0x207ec4710001 0x9bc000407b80f6 0x40621d800081ff 0x2082c7b10001) (w 0x26ac000410784b2 0x4362e280008213 0x2087c14b0001 0x54c00040818102)))) (q (q (q (w 0x26604c8000822b 0x203ac0750001 0x185400040a5814a 0x2ee05d8000822f) (w 0x202cc0590001 0x1e34000411b82ba 0x2be05781948003 0x40201ec109007a)) (q (w 0xa1439241019346 0x180c25c83db00c2 0x112405240038006 0x4c07080d901da) (w 0x2403e8290814b 0x1540588303010e 0x7c08980230112 0x37407180a50036))) (q (q (w 0x31a03ec03f0026 0x1f425c83db0b02 0xa3a001c0030c06 0x1f602a8019162e) (w 0x2c203cc80700f1 0x86224807b0042 0x8406e821b0529 0x40408f811700aa)) (q (w 0x112407280130c06 0x8403c80048043 0x562010c0030892 0x26c13a877d14fa) (w 0x3ac004808d052a 0xe7c5a880b10b1a 0x36407a80950176 0x4c010804d00c2))))))) (q (w 0x86301803f0006 0x24069810f0fe5 0xe7c25280c90682 0x13403080ff0116) (w 0xc01084b907b6 0x160c001c0990c06 0x43 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139100167577754),(1,15436873774),(2,15771844654),(3,86867928424477),(5,12148170899),(6,12148170866),(7,16980091061),(8,12685058205),(9,15771983918),(10,123705729081391),(11,828762948293771310),(12,98415552807026),(13,14698111115),(14,8634116677870652891271),(15,14698111123),(16,16980426798),(17,132503030833198),(18,118211728785612),(19,14698143899),(20,10671579275),(21,995415378846400626),(22,12013887643),(23,10671595675),(24,12953428014),(25,11611234350),(27,8855477605104020938866),(28,1080990366688133217),(29,1302583),(30,11409768494),(31,1581239),(32,846769099258085422),(33,10671579283),(34,12953559197),(35,132503030603822),(37,1080990919329890350),(38,12281856078),(40,309519165923789312967598931985),(41,10537361555),(42,12617924778),(43,1008920126185848921),(44,1139511322582794408),(45,12617924762),(47,11946770586),(48,12282388594),(49,11476754478),(50,100616656707630),(51,132502292406318),(52,12685041835),(53,12684976283),(54,1080990919329636398),(55,12282282098),(56,16443154602),(57,981902929555505267),(58,1080993118688264238),(59,1022413883913068590),(60,8670987648019868114990),(61,1135039063265132590),(62,579421832480525782656261963822),(63,134153036259442),(64,94018043166766),(65,127004801294382),(71,1040451924338851954),(72,37222278560234260733345524104972861574),(73,8043694750227223527580),(74,103366375325810),(75,1490977),(76,1302574),(78,127005875298350),(79,101716369686574),(80,127004935774254),(81,1491059),(84,97318121644078),(85,12684992558),(86,1099006961804787759),(87,98967590617134),(88,16980091048),(89,11611021358),(90,15503843443),(91,101716235460654),(92,309519165923762284773637333018),(94,990911227650875531),(95,10537361542),(96,1035928528602677295),(98,126456119320623),(99,138553633202290),(101,846763050601955374),(102,1085481320052777006),(103,8634098642579073851438),(106,10738720925),(107,1053940179675463727),(109,927847086018789407),(111,129204562944139),(112,129204562903086),(114,129758144512046),(115,15772024878),(116,120408469757998),(119,12282183794),(120,1135030261802688605),(121,109413688991858),(123,1139539913844285554),(124,106115020046450),(125,106115020177522),(126,128105386967206),(127,1017933376915955826),(130,1302667),(131,15167807602),(133,1044962121572474926),(134,1139539910623338610),(136,8486470661088258187311),(137,11812552750),(138,846761401334513710),(139,100617327558790),(140,309519165923793816569373777949),(141,9298240006268302483570),(142,132506654679086),(143,1058470171138678830),(144,1085494515199189038),(145,127005002620974),(154,97318390079534),(160,11142342363015744405542),(163,37783211994024354503131168),(164,1085494518957006894),(168,1008911880117485601),(170,1085494517681938478),(175,1040437628204556334),(179,129204898291758),(186,8855477606205948485678),(228,626465971271593633750669525106),(234,9298113891732022509682),(288,1080969475833340048),(291,115461137539186),(292,1080990918054567982),(296,134155586650226),(326,76171182131349939314876530),(327,11409866798),(379,1753203),(392,1058472920455176306),(397,138554908549309),(447,70730241089747271422132338),(459,105563720744993),(465,124255217016946),(480,134154512908402),(485,129208120270962),(493,1884275),(496,1080987069898670224),(502,118211795902578),(506,15705333875),(508,118211661160562),(514,139104664330354),(515,4612122915974116999197),(525,91267048939569),(548,15436898419),(580,105565331324985),(591,1058473471284658290),(598,138554908549300),(608,8855495628300033245298),(651,34155733468823776722993184),(660,1135031363327901810),(663,1490974),(668,1135031362992357490),(669,16443400371),(671,120411020517490),(695,1080990919330029703),(712,8338910223695174844530),(713,1032495794575179479632694444058),(717,1679904787778666545),(758,1491103),(759,3579078226246335963158),(764,3547457),(768,127008694264015),(769,1884342),(796,34156139382775536758947882),(814,3383659),(848,1135030266030686301),(913,14832836817),(914,1884374),(916,127005875322926),(926,128106997817542),(928,3383599),(933,12282380345),(945,15828238769223822409760),(947,11806425149669892284448),(949,1753270),(954,123708951281809),(958,138554908508345),(972,3383643),(991,127008023118031),(1036,14020088508102268911676),(1073,14430126281),(1082,11806479192865420607517),(1085,32342381650910976496230442),(1091,1013413832088191132),(1113,10551929453568162258970),(1180,15503909071),(1186,1302561),(1204,127008090284239),(1215,1040449725315375251),(1228,1085494518219399313),(1229,13893189814),(1313,995415378779332754),(1372,13355924648408021327914),(1430,11812519982),(1448,981871590655615111),(1465,8634098644228005576842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x65403280b70521 0x1960098055001e 0x7f4032858700f5 0x39408f811700aa) (w 0x59c1cf804d0892 0xe00986030006 0x19600f801b0011 0x1ee002860302ce)) (q (w 0x39c0fb809f002d 0x1ec03c8449012a 0x1400180130c06 0x841ed80c68007) (w 0xe00184b90c06 0x160ca80a10095 0xc4c00bc0cf1659 0x41c02d80e101f2))) (q (q (w 0xf041fc876a8043 0x16c010858d0aea 0xfe421c81d48043 0x842c1876b12d2) (w 0x28c02d82490102 0x202010c0330006 0x12e1fa800300da 0x3e418980170a71)) (q (w 0x5e02d80e10b0a 0xdfc37c846910f5 0x1dac381870f0dd2 0xf0412883e70966) (w 0x163400085750d3e 0x5c02d806301c2 0x73c01980210146 0x11ac2cd854a8003)))) (q (q (q (w 0x1af440c856b053a 0x17e432a83090616 0xd94274863f0cba 0x1ba41bf84fd0df2) (w 0x1b6438987190e1e 0x18c00085830ed6 0x5c02d82d101c2 0x73c01980210146)) (q (w 0x12a000c05f012e 0x2c00240178026 0xfd40198003002e 0x1daa002c0010026) (w 0x18c0028019006e 0x601e80010006 0xf02002c11d0329 0x1dac1fc89690636))) (q (q (w 0x20408a80190b02 0x400180a302aa 0xdfc3b5400b80c6 0x28c009800b00c6) (w 0x1241ce8322802f 0x19c26d851d0a4a 0xfb404080830216 0x4413e83c107f2)) (q (w 0x1403180330006 0xcc00080030056 0x18c1c180a300b6 0x2c00b876b0026) (w 0x1a408e8040800b 0x405180050006 0x25fc3b54001807a 0xc00082490102))))) (q (q (q (q (w 0x1be41718592800b 0x22cc2dd86d90e32 0x1a8437886bd0d66 0x7c4bf800b8d3e) (w 0x16040aa80810196 0x34400285890b0e 0x28c000802d00d6 0x5d429f40058006)) (q (w 0x7c040876b0023 0x5e05180030002 0x1974321841b0a35 0x1ba437c83b51572) (w 0x134436c87030e1e 0x20c036810b0966 0x1be41b285168043 0xc94381870f0dd2))) (q (q (w 0x234215842f0862 0x73c38980210102 0x161400280130002 0x1dac00b80030b06) (w 0x7c0088080802f 0x85403b40118006 0x1c6438784fd0c72 0x1b408584b309a2)) (q (w 0x1be2010c013039e 0x1c6438786e90232 0x1a7c25986b3005b 0x8404080cb0746) (w 0x403587130022 0x28c00280030026 0x1da002c76b002e 0x460a4810b0a4e)))) (q (q (q (w 0x400f80810ed6 0x32a00bc003000a 0x14000806b0022 0x242008c0030146) (w 0x1df4223819100ce 0x10bc20a84ad098e 0x21403f88630856 0x2d4408183a3011a)) (q (w 0x403580630022 0x142c085870b12 0x1dac00b80030146 0x162c0038702800b) (w 0x12003c3970d3e 0x48c0044005812e 0x46001801f0036 0x65200bc0050225))) (q (q (w 0xc0af80fb0062 0x131c3ba858c8037 0x1c402a8251001e 0x2cc14780af001a) (w 0x8601a899a803f 0x1f404685750781 0x19401080190012 0x28c03a80050246)) (q (w 0x221a018c0010006 0x904010807d03ee 0x194018858d002e 0x409180bf003e) (w 0x28c03a80050036 0xb4389401f8006 0x154128800f0966 0x4d40ca800d00e2)))))) (q (q (q (q (q (w 0x1acc05f869f0152 0x19400f8005002e 0xc05180750002 0x14ec2028024801f) (w 0xf84015839d0afe 0x7ec0fc85830ed6 0x654055809300aa 0x5c120828f0142)) (q (w 0x2fc00f800f0036 0x28c000800300ca 0xb8c05c400f800a 0x1c3c37486f90db2) (w 0x1a7c00787130e32 0x406880bf00ca 0xc03a80050036 0x1409180a3003e))) (q (q (w 0x14c005400f8006 0x4400c800912fe 0x6c0688123019a 0xc00785810b0e) (w 0x2e00080050146 0x17c43cc844d0df1 0x3a407880db0616 0xb441f3808d0012)) (q (w 0x1c435980550782 0x11c0118195001a 0x6c0688017042a 0x3c2c085870242) (w 0x400280a30006 0x48c001400b8016 0x2c05f8006801b 0x60008005001a)))) (q (q (q (w 0xcc1fa80fd0995 0xc000809d0026 0x1bc00180010e52 0x2640018001013a) (w 0x1ba4001c05d0003 0xf6c05a80058d66 0x2e19d8072800f 0xf6a006c139000d)) (q (w 0xbdc01380430016 0x3401480430012 0x15bc0044007800e 0x16041e580f7020e) (w 0xc026400b800e 0xf2c0634003800e 0x3540a8400d800e 0x9c077400f8276))) (q (q (w 0xec0024011800e 0x4400240138d7a 0x73c0a040178026 0x67c2f880590e82) (w 0x240378767032e 0x43a581110e26 0x1c086806101be 0x290c2bf401b8016)) (q (w 0x2c413c824709da 0x3140cf82b300b2 0x1c0c01c806f052a 0x434005801b01fe) (w 0x18436c80050002 0x2e00b80070026 0x10c5b981bd0391 0x41406b806f052a))))) (q (q (q (q (w 0x4c03080050002 0x3c2c6800b000e 0x164c37a400b800a 0xb8c21885f3080e) (w 0x1a8434f842d10ea 0x304068802f01e6 0x184000874b01de 0x1c9400880070e32)) (q (w 0x2dcc294400d801a 0x35c03782950086 0x1c0308001020a 0x160436c8005001a) (w 0x144a280130016 0x13400a80008017 0x2c0098005000e 0x1c0c3b185f68017))) (q (q (w 0x438986d90ece 0x12244b48431066a 0x1c005839f009a 0x134047400d8c02) (w 0x2a007c007073e 0x266433a400d801a 0x1dac000804f001a 0x2c003839f009a)) (q (w 0xe7c02686030d66 0x13404b80070016 0x36003800b073e 0x2c1cf804d0a5d) (w 0x2e006812d000e 0xce424f873d0981 0x46c08385910032 0x161418883cb051a)))) (q (q (q (w 0x2f2006c0070b12 0x2b434f8009008a 0x15242f78723003a 0x51c05387bf0cea) (w 0x1be434484fd00a2 0x1c64007871312d2 0xfc00087030ed6 0x12fc02b85890b0a)) (q (w 0x142c5800d0e1e 0x1af4359800b000e 0xfc301800b007e 0xfc35e803b0016) (w 0x2c01f80970016 0x17449c86e8800b 0x1acc30180010ed6 0x17b4000c6b30006))) (q (w 0x30c21687248007 0x2407981a9026e 0x3bc14a80290086 0x4001806100de) (w 0x5000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h60 h75 h95 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1126,Z2117,Z3635⟩,⟨(R u1 Z424 1),Z1337,Z2364,Z3928⟩,⟨Z665,Z1551,Z2768,Z4137⟩,⟨Z820,(R Z1903 u97 97),(R u128 (R u127 Z3292 127) 128),Z820⟩⟩,⟨⟨Z185,Z1197,(R u59 Z2180 59),Z3741⟩,⟨(R Z510 u66 66),Z1406,(R (R Z2459 u47 47) u64 64),Z3960⟩,⟨Z718,(R u98 Z1739 98),(R u128 Z2900 128),Z718⟩,⟨Z952,(R (R Z1979 u47 47) u55 55),Z3339,Z952⟩⟩,⟨⟨Z281,Z1234,Z2258,Z3823⟩,⟨Z607,Z1478,(R u59 Z2609 59),Z4053⟩,⟨Z780,(R Z1796 u97 97),(R (R Z2960 u123 123) u125 125),Z780⟩,⟨(R u82 Z1000 82),Z2039,Z3467,(R u82 Z1000 82)⟩⟩,⟨⟨Z379,Z1288,Z2329,Z3896⟩,⟨Z645,Z1513,(R (R Z2699 u114 114) u124 124),Z4105⟩,⟨Z797,Z1850,(R u63 (R u59 Z3036 59) 63),Z797⟩,⟨Z1064,Z2061,Z3561,Z1064⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1156,(R u34 Z2137 34),Z3661⟩,⟨(R u65 Z441 65),(R u59 Z1351 59),Z2371,(R (R Z3938 u60 60) u124 124)⟩,⟨Z669,(R (R Z1629 u31 31) u64 64),Z2788,Z4154⟩,⟨Z829,(R u34 Z1922 34),(R u128 (R u127 Z3299 127) 128),Z829⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1211,(R (R Z2217 u111 111) u123 123),Z3761⟩,⟨Z519,Z1425,(R u128 Z2475 128),Z3971⟩,⟨Z722,Z1777,Z2904,Z722⟩,⟨Z963,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3395,Z963⟩⟩,⟨⟨(R Z294 u66 66),Z1264,Z2276,Z3831⟩,⟨(R Z613 u75 75),(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z4061⟩,⟨Z784,(R u34 Z1811 34),Z2965,Z784⟩,⟨(R u82 Z1010 82),Z2043,Z3495,(R u82 Z1010 82)⟩⟩,⟨⟨Z399,(R u18 Z1302 18),Z2333,Z3906⟩,⟨Z650,Z1529,(R (R Z2724 u55 55) u61 61),(R (R Z4112 u60 60) u124 124)⟩,⟨Z807,Z1880,(R (R Z3198 u61 61) u64 64),Z807⟩,⟨(R Z1072 u81 81),(R Z2088 u33 33),Z3594,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2152 98),Z3697⟩,⟨(R Z455 u75 75),(R (R Z1388 u75 75) u95 95),Z2377,Z3946⟩,⟨Z695,(R u128 Z1645 128),(R Z2802 u114 114),Z4161⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3318,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1215,Z2223,Z3765⟩,⟨Z531,Z1437,(R Z2483 u111 111),Z3977⟩,⟨(R (R Z747 u31 31) u47 47),Z1781,(R u59 Z2915 59),(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z974 18),Z2013,Z3445,(R u18 Z974 18)⟩⟩,⟨⟨(R u7 Z309 7),Z1271,(R (R Z2302 u47 47) u61 61),Z3866⟩,⟨Z618,Z1500,Z2647,Z4070⟩,⟨Z789,(R u98 Z1828 98),Z3001,Z789⟩,⟨Z1038,Z2047,Z3506,Z1038⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1322 82),Z2343,Z3912⟩,⟨Z654,Z1535,Z2745,(R (R Z4122 u60 60) u124 124)⟩,⟨Z811,Z1887,(R u128 Z3214 128),Z811⟩,⟨(R u82 Z1103 82),Z2096,Z3614,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z173,Z1187,(R u98 Z2160 98),Z3733⟩,⟨Z488,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2381,Z3955⟩,⟨Z713,(R Z1653 u95 95),(R (R Z2883 u55 55) u64 64),(R (R Z4167 u60 60) u124 124)⟩,⟨(R Z941 u17 17),(R u98 Z1949 98),Z3327,(R Z941 u17 17)⟩⟩,⟨⟨(R Z244 u71 71),Z1222,Z2250,Z3801⟩,⟨Z581,(R (R Z1469 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4033⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),Z1791,Z2947,(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R u18 Z986 18),Z2021,Z3460,(R u18 Z986 18)⟩⟩,⟨⟨(R u7 Z317 7),Z1280,(R Z2324 u111 111),Z3875⟩,⟨Z630,Z1504,(R (R Z2671 u50 50) u60 60),(R (R Z4077 u60 60) u124 124)⟩,⟨Z793,(R u98 Z1838 98),(R u63 (R u59 Z3029 59) 63),Z793⟩,⟨Z1057,Z2057,Z3543,Z1057⟩⟩,⟨⟨(R u1 Z415 1),(R u82 Z1329 82),Z2359,Z3918⟩,⟨Z659,Z1546,(R (R Z2752 u119 119) u125 125),(R (R Z4131 u60 60) u124 124)⟩,⟨Z815,Z1894,(R u128 Z3218 128),Z815⟩,⟨(R u82 Z1114 82),Z2106,Z3619,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,(R u34 Z2119 34),Z3639⟩,⟨(R u1 Z426 1),Z1341,Z2365,Z3931⟩,⟨Z666,Z1552,Z2782,(R (R Z4139 u60 60) u124 124)⟩,⟨Z821,(R Z1904 u97 97),(R u128 (R u127 Z3293 127) 128),Z821⟩⟩,⟨⟨(R Z190 u66 66),Z1200,(R u59 Z2186 59),Z3756⟩,⟨Z513,(R Z1418 u60 60),(R (R Z2460 u47 47) u64 64),Z3965⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2901,Z719⟩,⟨Z960,Z1985,Z3341,Z960⟩⟩,⟨⟨Z282,Z1235,Z2262,Z3826⟩,⟨Z610,Z1481,Z2623,Z4056⟩,⟨Z781,Z1799,(R (R Z2961 u123 123) u125 125),Z781⟩,⟨(R u82 Z1007 82),Z2040,Z3488,(R u82 Z1007 82)⟩⟩,⟨⟨Z391,(R u18 Z1290 18),Z2330,Z3897⟩,⟨Z646,Z1516,Z2700,Z4108⟩,⟨Z804,Z1852,(R u63 (R u59 Z3037 59) 63),Z804⟩,⟨Z1065,Z2062,Z3582,Z1065⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1176 u71 71) u95 95),(R u98 Z2145 98),Z3680⟩,⟨(R u65 Z449 65),(R u59 Z1356 59),Z2374,Z3939⟩,⟨Z670,(R (R Z1630 u31 31) u64 64),Z2789,(R (R Z4156 u60 60) u124 124)⟩,⟨(R u18 Z891 18),(R u98 Z1932 98),(R u128 (R u127 Z3300 127) 128),(R u18 Z891 18)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1212,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3762⟩,⟨Z524,Z1426,(R u128 Z2477 128),Z3972⟩,⟨Z723,Z1778,(R u128 Z2905 128),Z723⟩,⟨(R Z964 u81 81),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3417,(R Z964 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1265,(R (R Z2297 u47 47) u61 61),Z3849⟩,⟨(R Z614 u75 75),(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),(R (R Z4063 u60 60) u124 124)⟩,⟨Z785,(R u34 Z1813 34),(R (R Z2989 u50 50) u60 60),Z785⟩,⟨(R u82 Z1011 82),Z2044,Z3496,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z400 u71 71),(R u18 Z1303 18),Z2335,Z3907⟩,⟨Z651,Z1532,(R (R Z2726 u55 55) u61 61),Z4113⟩,⟨Z808,Z1881,(R (R Z3199 u61 61) u64 64),Z808⟩,⟨(R Z1074 u81 81),Z2091,Z3595,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2154 98),Z3706⟩,⟨Z459,(R (R Z1389 u95 95) u123 123),Z2378,Z3950⟩,⟨Z701,(R u128 Z1647 128),(R Z2805 u114 114),(R (R Z4163 u60 60) u124 124)⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z3321,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1216,Z2230,Z3774⟩,⟨Z536,(R Z1446 u124 124),Z2488,(R (R Z3979 u60 60) u124 124)⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1782,(R u59 Z2916 59),(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨(R u18 Z981 18),Z2016,Z3451,(R u18 Z981 18)⟩⟩,⟨⟨(R u7 Z310 7),Z1273,Z2311,Z3868⟩,⟨Z621,Z1501,Z2653,Z4073⟩,⟨Z790,(R u98 Z1829 98),(R (R Z3012 u114 114) u124 124),Z790⟩,⟨Z1051,Z2051,Z3536,Z1051⟩⟩,⟨⟨(R Z404 u71 71),(R u82 Z1323 82),Z2345,Z3914⟩,⟨Z656,Z1536,(R (R Z2747 u119 119) u125 125),Z4123⟩,⟨Z812,Z1888,(R u128 Z3215 128),Z812⟩,⟨(R u82 Z1107 82),Z2100,Z3615,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z174,Z1190,(R u98 Z2161 98),Z3735⟩,⟨Z497,Z1394,Z2435,Z3956⟩,⟨Z714,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2884 u55 55) u64 64),Z714⟩,⟨Z948,(R u98 Z1950 98),Z3328,Z948⟩⟩,⟨⟨(R Z272 u2 2),Z1225,Z2253,Z3806⟩,⟨Z588,(R (R Z1470 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4035⟩,⟨Z777,Z1792,Z2948,Z777⟩,⟨(R u82 Z997 82),Z2025,Z3462,(R u82 Z997 82)⟩⟩,⟨⟨(R u7 Z318 7),(R Z1282 u81 81),(R (R Z2325 u111 111) u125 125),Z3879⟩,⟨Z632,Z1507,Z2679,Z4078⟩,⟨Z794,(R u98 Z1839 98),(R u63 (R u59 Z3030 59) 63),Z794⟩,⟨Z1058,Z2058,Z3553,Z1058⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1331 82),Z2361,Z3919⟩,⟨Z660,Z1548,Z2753,Z4132⟩,⟨Z816,Z1898,(R u128 Z3219 128),Z816⟩,⟨(R u82 Z1115 82),Z2109,Z3620,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u7 Z1132 7),(R u34 Z2128 34),Z3641⟩,⟨(R u65 Z437 65),(R u59 Z1345 59),Z2368,Z3935⟩,⟨Z667,Z1606,Z2783,Z4140⟩,⟨Z826,(R u34 Z1910 34),(R u128 (R u127 Z3294 127) 128),Z826⟩⟩,⟨⟨(R Z191 u66 66),Z1202,(R Z2192 u47 47),Z3758⟩,⟨Z517,Z1421,(R Z2461 u64 64),Z3966⟩,⟨Z720,Z1746,(R u128 Z2902 128),Z720⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3375,Z961⟩⟩,⟨⟨Z287,(R Z1259 u17 17),Z2267,Z3829⟩,⟨Z611,Z1490,Z2630,Z4059⟩,⟨Z782,(R u34 Z1801 34),(R Z2962 u123 123),Z782⟩,⟨(R u82 Z1008 82),Z2041,Z3489,(R u82 Z1008 82)⟩⟩,⟨⟨Z392,(R u18 Z1297 18),Z2331,Z3902⟩,⟨Z647,Z1527,(R (R Z2721 u55 55) u61 61),Z4109⟩,⟨Z805,Z1866,(R (R u59 Z3042 59) u60 60),Z805⟩,⟨Z1069,Z2063,Z3589,Z1069⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3682⟩,⟨(R u65 Z450 65),(R u59 Z1357 59),Z2375,Z3940⟩,⟨Z671,(R (R Z1631 u31 31) u64 64),(R Z2800 u114 114),Z4157⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1936 98),(R u128 (R Z3316 u124 124) 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z225 65),Z1213,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3763⟩,⟨Z525,Z1428,(R u128 Z2478 128),Z3975⟩,⟨Z724,Z1779,(R Z2908 u119 119),Z724⟩,⟨(R Z966 u81 81),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3427,(R Z966 u81 81)⟩⟩,⟨⟨(R u7 Z307 7),Z1267,(R (R Z2299 u47 47) u61 61),Z3854⟩,⟨(R Z616 u75 75),(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z4064⟩,⟨Z786,(R u98 Z1826 98),Z2997,Z786⟩,⟨(R u82 Z1012 82),Z2045,Z3498,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1316 82),Z2339,Z3908⟩,⟨Z652,Z1533,Z2733,Z4119⟩,⟨Z809,Z1882,(R (R Z3200 u61 61) u64 64),Z809⟩,⟨(R u18 Z1088 18),Z2093,Z3596,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),Z1182,(R u98 Z2157 98),Z3716⟩,⟨(R Z483 u2 2),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2379,Z3951⟩,⟨Z706,(R u128 Z1650 128),(R (R Z2880 u55 55) u64 64),Z4164⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1943 98),Z3323,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z238 65),Z1217,Z2241,Z3794⟩,⟨Z565,Z1447,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3980⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1789,(R u59 Z2928 59),(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z983 18),Z2019,Z3456,(R u18 Z983 18)⟩⟩,⟨⟨(R u7 Z314 7),Z1274,Z2320,Z3873⟩,⟨Z622,Z1502,Z2654,Z4074⟩,⟨Z791,(R u98 Z1836 98),(R (R Z3015 u114 114) u124 124),Z791⟩,⟨Z1052,Z2052,Z3538,Z1052⟩⟩,⟨⟨Z405,(R u82 Z1325 82),Z2356,(R (R Z3916 u60 60) u124 124)⟩,⟨Z657,Z1538,(R (R Z2748 u119 119) u125 125),Z4124⟩,⟨Z813,Z1892,(R u128 Z3216 128),Z813⟩,⟨(R u82 Z1109 82),Z2102,Z3617,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨Z176,Z1191,Z2170,Z3738⟩,⟨Z498,Z1395,(R (R Z2456 u47 47) u64 64),Z3957⟩,⟨Z715,(R u98 Z1735 98),(R u128 Z2896 128),Z715⟩,⟨Z950,Z1955,Z3335,Z950⟩⟩,⟨⟨Z275,Z1228,Z2254,Z3808⟩,⟨Z604,(R (R Z1471 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4048 u60 60) u124 124)⟩,⟨Z778,(R Z1794 u97 97),Z2958,Z778⟩,⟨(R u82 Z998 82),Z2028,Z3464,(R u82 Z998 82)⟩⟩,⟨⟨(R u7 Z320 7),(R Z1286 u81 81),(R (R Z2326 u111 111) u125 125),Z3881⟩,⟨Z634,Z1509,Z2680,Z4103⟩,⟨Z795,(R u98 Z1840 98),(R u63 (R u59 Z3031 59) 63),Z795⟩,⟨Z1059,Z2059,Z3559,Z1059⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1332 82),Z2362,Z3924⟩,⟨Z663,Z1549,Z2755,Z4135⟩,⟨Z817,(R Z1900 u97 97),Z3222,Z817⟩,⟨(R u82 Z1120 82),(R Z2112 u97 97),Z3632,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1151 u31 31) u55 55),(R u34 Z2132 34),Z3644⟩,⟨(R u65 Z440 65),(R u59 Z1350 59),Z2370,Z3936⟩,⟨Z668,(R (R Z1628 u31 31) u64 64),Z2787,Z4153⟩,⟨Z827,(R u34 Z1918 34),(R u128 (R u127 Z3298 127) 128),Z827⟩⟩,⟨⟨Z194,Z1210,Z2198,Z3759⟩,⟨Z518,Z1423,(R u128 Z2473 128),Z3969⟩,⟨Z721,(R Z1769 u33 33),(R u128 Z2903 128),Z721⟩,⟨Z962,(R (R Z2006 u71 71) u111 111),Z3382,Z962⟩⟩,⟨⟨Z288,Z1262,(R Z2275 u124 124),Z3830⟩,⟨(R Z612 u75 75),(R Z1494 u95 95),Z2636,Z4060⟩,⟨Z783,(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z783⟩,⟨(R u82 Z1009 82),Z2042,Z3493,(R u82 Z1009 82)⟩⟩,⟨⟨Z398,(R u18 Z1299 18),Z2332,Z3903⟩,⟨Z648,Z1528,(R (R Z2722 u55 55) u61 61),Z4110⟩,⟨Z806,(R Z1874 u33 33),Z3177,Z806⟩,⟨(R Z1070 u81 81),Z2064,Z3591,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2151 98),Z3684⟩,⟨(R u65 Z452 65),Z1369,Z2376,Z3945⟩,⟨Z694,(R Z1632 u64 64),(R Z2801 u114 114),(R (R Z4160 u60 60) u124 124)⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),Z3317,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1214,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3764⟩,⟨Z529,Z1432,(R u128 Z2480 128),Z3976⟩,⟨(R u7 Z735 7),Z1780,Z2912,(R u7 Z735 7)⟩,⟨(R u18 Z972 18),Z2011,Z3439,(R u18 Z972 18)⟩⟩,⟨⟨(R u7 Z308 7),Z1268,(R (R Z2300 u47 47) u61 61),Z3857⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z4067⟩,⟨Z787,(R u98 Z1827 98),Z2998,Z787⟩,⟨Z1023,Z2046,Z3505,Z1023⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1319 82),Z2341,Z3909⟩,⟨Z653,Z1534,Z2736,Z4120⟩,⟨Z810,Z1886,(R (R Z3201 u61 61) u64 64),Z810⟩,⟨(R u18 Z1095 18),Z2094,Z3613,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨Z172,Z1184,(R u98 Z2158 98),Z3726⟩,⟨Z486,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2380,Z3952⟩,⟨Z707,(R u128 Z1651 128),(R (R Z2881 u55 55) u64 64),(R (R Z4165 u60 60) u124 124)⟩,⟨Z917,(R u98 Z1948 98),Z3325,Z917⟩⟩,⟨⟨(R u65 Z239 65),Z1218,(R Z2247 u60 60),Z3800⟩,⟨Z568,Z1455,Z2525,(R (R Z4032 u60 60) u124 124)⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),Z1790,Z2946,(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R u18 Z985 18),Z2020,Z3458,(R u18 Z985 18)⟩⟩,⟨⟨(R u7 Z315 7),Z1277,(R (R Z2323 u111 111) u125 125),Z3874⟩,⟨Z628,Z1503,Z2666,Z4075⟩,⟨Z792,(R u98 Z1837 98),(R (R Z3017 u114 114) u124 124),Z792⟩,⟨Z1053,Z2055,Z3540,Z1053⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1328 82),Z2357,Z3917⟩,⟨Z658,Z1540,(R (R Z2750 u119 119) u125 125),Z4128⟩,⟨Z814,Z1893,(R u128 Z3217 128),Z814⟩,⟨(R u82 Z1113 82),Z2103,Z3618,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z184,Z1192,(R u59 Z2173 59),Z3739⟩,⟨(R Z509 u66 66),Z1400,(R (R Z2458 u47 47) u64 64),(R (R Z3959 u60 60) u124 124)⟩,⟨Z716,(R u98 Z1736 98),Z2897,Z716⟩,⟨Z951,Z1958,Z3337,Z951⟩⟩,⟨⟨Z276,Z1230,Z2256,Z3809⟩,⟨Z605,(R (R Z1473 u31 31) u61 61),Z2594,Z4050⟩,⟨Z779,(R Z1795 u97 97),(R (R Z2959 u123 123) u125 125),Z779⟩,⟨(R u82 Z999 82),Z2031,Z3465,(R u82 Z999 82)⟩⟩,⟨⟨(R u7 Z323 7),(R Z1287 u81 81),(R (R Z2328 u111 111) u125 125),Z3895⟩,⟨Z639,Z1510,(R Z2696 u114 114),Z4104⟩,⟨Z796,(R u98 Z1841 98),(R u63 (R u59 Z3035 59) 63),Z796⟩,⟨Z1063,Z2060,Z3560,Z1063⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1334 82),Z2363,Z3925⟩,⟨Z664,Z1550,Z2757,Z4136⟩,⟨Z818,(R Z1901 u97 97),(R Z3228 u125 125),Z818⟩,⟨(R u82 Z1121 82),(R Z2115 u97 97),Z3633,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
