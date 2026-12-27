import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2576518 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117659421818926) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 183623811153934) (lf 2072701)) (node (node (lf 96217938911367) (lf 14362280022) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446953) (lf 66526963769429) (lf 3162419)) (node (lf 102815008792731) (lf 106115288703129) (lf 12986944727638820388896) (lf 3375473)) (node (lf 106113677910173) (lf 630851) (lf 68727060930605) (lf 10940022812))) (node (node (node (lf 4764852231) (lf 123157785346106) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 123709085524113) (lf 1974497)) (node (node (lf 5570453523) (lf 15033368672) (lf 5570453523) (lf 5570453523)) (lf 8855301943827363070096) (lf 1558296054712582170) (lf 3195205)) (node (lf 8043618172539944263818) (lf 102816283967642) (lf 827491) (lf 3375485)) (node (lf 319523) (lf 127008023060679) (lf 62129454063665) (lf 10603487262))) (node (node (node (lf 1812062219) (lf 131954281152576) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 1744981) (lf 3375385)) (node (node (lf 10671562899) (lf 133056342933606) (lf 10671562899) (lf 10671562899)) (lf 7852171315) (lf 68725987057749) (lf 3359063)) (node (lf 8117414157133615890572) (lf 139100906021045) (lf 127558852591782) (lf 117657408552976)) (node (lf 1482925) (lf 15638077641) (lf 134706483716307) (lf 10604183582))) (node (node (node (lf 112710479093899) (lf 16107044931) (lf 112710479093899) (lf 112710479093899)) (lf 97318524477583) (lf 14832803989) (lf 3309861)) (node (lf 1253401) (lf 1515699) (lf 123709890863261) (lf 3228003)) (node (lf 35736342749209) (lf 12953559217) (lf 1630362445917470762) (lf 105563317338136)) (node (lf 3288670247) (lf 1053962173196812426) (lf 991347) (lf 1876131)))) (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 6510223437) (lf 1711436585126035516)) (node (node (lf 1187857) (lf 15369715802) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 66526963769369) (lf 3359035)) (node (lf 102814874558603) (lf 33539064422427) (lf 15101272273) (lf 3506545)) (node (lf 88521223381137) (lf 1646787) (lf 132507057873101) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 131953878499386) (lf 13355786375) (lf 13355786375)) (lf 8633913991695749628042) (lf 1728595) (lf 3195139)) (node (node (lf 14161191059) (lf 15704342629) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 120960977617098) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 1876195) (lf 3506557)) (node (lf 1368227) (lf 1035937878814244998) (lf 1657386792259289136) (lf 105563719991326))) (node (node (node (lf 11476770955) (lf 14362001475) (lf 11476770955) (lf 11476770955)) (lf 12684992653) (lf 7852466261) (lf 3375389)) (node (node (lf 1302681) (lf 15704457322) (lf 1302681) (lf 1302681)) (lf 4094074901) (lf 123709890978005) (lf 3473755)) (node (lf 157232310509594) (lf 106115557138589) (lf 62129454243913) (lf 126453501706256)) (node (lf 1368103) (lf 15638012041) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 1140973575) (lf 983107) (lf 1140973575) (lf 1140973575)) (lf 96768768688270) (lf 5973401671) (lf 3309863)) (node (lf 32437673631771) (lf 1515577) (lf 9298167940976811344076) (lf 3211625)) (node (lf 53330676293663) (lf 12953460897) (lf 129207851638955) (lf 119856968712216)) (node (lf 3288670217) (lf 5436448781) (lf 942167) (lf 15704809578)))) (node (node (node (node (lf 1204363) (lf 133052584837166) (lf 1204363) (lf 1204363)) (lf 96218878664843) (lf 7584096337) (lf 16980484317)) (node (node (lf 7674566190327676371080) (lf 133055537627226) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 123709622509769) (lf 3522875)) (node (lf 102815008776331) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3277175)) (node (lf 123705863938193) (lf 1745097) (lf 130307900154029) (lf 123155772080156))) (node (node (node (lf 1368199) (lf 12885450816) (lf 1368199) (lf 1368199)) (lf 4094042157) (lf 133605361361107) (lf 3326211)) (node (node (lf 12013756563) (lf 16241279077) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 120410617757850) (lf 3359055)) (node (lf 121508719730843) (lf 68723570860061) (lf 1892455) (lf 85771570872336)) (node (lf 434217) (lf 5436416009) (lf 16175145169) (lf 119857371365406))) (node (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (lf 1433647) (lf 14564368595) (lf 3440927)) (node (node (lf 1302675) (lf 138554572243056) (lf 1302675) (lf 1302675)) (lf 16443154611) (lf 139103053766869) (lf 3318163)) (node (lf 10805829787) (lf 9298023808193998979228) (lf 108807751456828358694338600) (lf 9664659472)) (node (lf 15503532199) (lf 7181279307) (lf 68727329415253) (lf 1597603))) (node (node (node (lf 2080497671) (lf 119861129461846) (lf 2080497671) (lf 2080497671)) (lf 35737416622125) (lf 14430134471) (lf 3326251)) (node (lf 32437673615379) (lf 66524816023593) (lf 9298154428528259072156) (lf 3391851)) (node (lf 35736342732817) (lf 614467) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 11342766217) (lf 15906480331) (lf 8121131097) (lf 16241680498)))) (node (node (node (node (lf 1597587) (lf 12482797626) (lf 1597587) (lf 1597587)) (lf 129204227498123) (lf 62128917192777) (lf 1139544861982818492)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 1794139) (lf 3473729)) (node (lf 120409073868939) (lf 846779546229620890) (lf 8634112179769926238370) (lf 3424633)) (node (lf 8264866511433774596240) (lf 1630279) (lf 9298240007367613317292) (lf 131951865233436))) (node (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 7315234829) (lf 133605361344659) (lf 3547567)) (node (node (lf 15944596496403) (lf 16912449637) (lf 15944596496403) (lf 15944596496403)) (lf 8929061900174174208146) (lf 68725987057755) (lf 3539279)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 128108608643271) (lf 102264245534736)) (node (lf 1482915) (lf 14564270279) (lf 7852679267) (lf 126454441230366))) (node (node (node (lf 9887797112474236461066) (lf 15435874371) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 1360113478899384334) (lf 14832836821) (lf 3178789)) (node (lf 14429708423) (lf 12685058197) (lf 139103053766813) (lf 3490145)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 1080992018976014504) (lf 10200834072)) (node (lf 127005338427527) (lf 129206375243915) (lf 139104664576213) (lf 14631067738))) (node (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 53332287348809) (lf 3440943)) (node (lf 50031738707979) (lf 12416622745) (lf 1585320401323098192) (lf 3244397)) (node (lf 53328528744465) (lf 1663171) (lf 62129722712141) (lf 10201530392)) (node (lf 15637815465) (lf 15906611405) (lf 8120901689) (lf 102266258800686))))) (node (node (node (node (node (lf 286727) (lf 119858445107246) (lf 286727) (lf 286727)) (lf 1400875) (lf 183623811121166) (lf 1711436585663037532)) (node (node (lf 711647915559436422) (lf 138552827412566) (lf 711647915559436422) (lf 711647915559436422)) (lf 62126769446929) (lf 53332287332377) (lf 3309875)) (node (lf 120407194837147) (lf 106115288604825) (lf 15101305049) (lf 3408241)) (node (lf 123705863954589) (lf 696387) (lf 110016382146554406048989228) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 15369453626) (lf 9597689991) (lf 9597689991)) (lf 6862972516324592599178) (lf 132505178546321) (lf 1974465)) (node (node (lf 1220755) (lf 138553498501216) (lf 1220755) (lf 1220755)) (lf 1466419) (lf 1558295504352788506) (lf 3227973)) (node (lf 8043618172539877081226) (lf 1548349) (lf 860261) (lf 3391869)) (node (lf 352291) (lf 127007083520135) (lf 1657386792527921232) (lf 10940039198))) (node (node (node (lf 2885902347) (lf 133053792796736) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 7852433491) (lf 3424537)) (node (node (lf 1253523) (lf 15436021862) (lf 1253523) (lf 1253523)) (lf 4094107701) (lf 68725987057741) (lf 3211609)) (node (lf 1302559) (lf 103916399599773) (lf 127008761233574) (lf 119856431841296)) (node (lf 1876141) (lf 14027399305) (lf 133605898215603) (lf 138549069316126))) (node (node (node (lf 95118293082253) (lf 16107724912) (lf 95118293082253) (lf 95118293082253)) (lf 96218744414351) (lf 16443416725) (lf 3326245)) (node (lf 10330573028833030774804) (lf 1515687) (lf 139103322218653) (lf 3309923)) (node (lf 53328528793625) (lf 12953559201) (lf 1630362445917274154) (lf 10201096216)) (node (lf 3825541159) (lf 6241755211) (lf 991335) (lf 15435874339)))) (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 7583965261) (lf 16980549869)) (node (node (lf 82209907429036952849072136) (lf 126458467762266) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783081) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 120407060603019) (lf 1414163272303001642) (lf 15101272225) (lf 3539313)) (node (lf 106113677893785) (lf 1679555) (lf 132507057873069) (lf 13087506460))) (node (node (node (lf 1171591) (lf 133053390143546) (lf 1171591) (lf 1171591)) (lf 1417261) (lf 102158438002440724053245970) (lf 3227907)) (node (node (lf 1269907) (lf 15705350250) (lf 1269907) (lf 1269907)) (lf 16308936883) (lf 120960977617050) (lf 3162439)) (node (lf 103914654638235) (lf 68723839311931) (lf 1908965) (lf 3539325)) (node (lf 1400995) (lf 1646665) (lf 16175177961) (lf 10603749406))) (node (node (node (lf 13624254603) (lf 14362894422) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 5973385237) (lf 3391773)) (node (node (lf 14429708441) (lf 138554169589866) (lf 14429708441) (lf 14429708441)) (lf 12416622771) (lf 123709890977997) (lf 3490139)) (node (lf 1288047087694594062) (lf 106115557073053) (lf 62129454243881) (lf 128652524994576)) (node (lf 10847144904496058220550) (lf 8560262142083443769480) (lf 133605831098546) (lf 12483584058))) (node (node (node (lf 25840603766799) (lf 1597560) (lf 25840603766799) (lf 25840603766799)) (lf 96768768655502) (lf 1540279456911474758) (lf 3326247)) (node (lf 50029859676187) (lf 35737953542169) (lf 8265136760400524181660) (lf 3309929)) (node (lf 18143888220177) (lf 869298094524989600) (lf 129758144512202) (lf 123155503644696)) (node (lf 7046897705) (lf 7315628109) (lf 843863) (lf 16107044899)))) (node (node (node (node (lf 1335435) (lf 11677925422) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 6510223377) (lf 16980484285)) (node (node (lf 7674638247921714299016) (lf 14630715482) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 123709622509721) (lf 3350935)) (node (lf 120407194820747) (lf 103916399648939) (lf 106994141352965631956762658) (lf 3309943)) (node (lf 123708011454621) (lf 1876169) (lf 9298240007368016167116) (lf 15369207836))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 3288702989) (lf 133605361377491) (lf 3350935)) (node (node (lf 14161240211) (lf 16242221170) (lf 14161240211) (lf 14161240211)) (lf 16308986035) (lf 1810525) (lf 3408207)) (node (lf 121508719763613) (lf 68723839311925) (lf 7047274567) (lf 86871082516496)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 16175145137) (lf 123155906297886))) (node (node (node (lf 11476885643) (lf 15033983072) (lf 11476885643) (lf 11476885643)) (lf 26941189349391) (lf 14832804051) (lf 3473695)) (node (node (lf 14429708435) (lf 16241328242) (lf 14429708435) (lf 14429708435)) (lf 12685090997) (lf 121510733455517) (lf 3375457)) (node (lf 87971601793166) (lf 1581121) (lf 132506789404873) (lf 138548129792016)) (node (lf 127004935774343) (lf 7181393995) (lf 68727597867093) (lf 14362001443))) (node (node (node (lf 3154239495) (lf 123159664394326) (lf 3154239495) (lf 3154239495)) (lf 62125695688749) (lf 118761685926086) (lf 3391789)) (node (lf 32437673615371) (lf 66524816023577) (lf 9298167940976408625308) (lf 3457387)) (node (lf 53328528777233) (lf 680003) (lf 129207784521898) (lf 128653061865496)) (node (lf 15637749927) (lf 13758980237) (lf 8121131065) (lf 983075)))) (node (node (node (node (lf 873787397950750854) (lf 13087752250) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816082649227) (lf 62128917192721) (lf 2072817)) (node (node (lf 1204243) (lf 128657893703776) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 51133398212635) (lf 3506497)) (node (lf 6862900449933387776138) (lf 103366643826858) (lf 8929260084949279064226) (lf 3449251)) (node (lf 8265006124671624773784) (lf 5839069255) (lf 1974385) (lf 133051376877596))) (node (node (node (lf 110512261177481) (lf 15369502784) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238059478307651596) (lf 8043744303020015894674) (lf 3383707)) (node (node (lf 99516339658901) (lf 16913309820) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 53332555816989) (lf 3162451)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 127008828350631) (lf 105562780467216)) (node (lf 1417385) (lf 15638012103) (lf 7852679219) (lf 128653464518686))) (node (node (node (lf 86321394720907) (lf 15436636262) (lf 86321394720907) (lf 86321394720907)) (lf 1360112928808026126) (lf 16443449557) (lf 3195173)) (node (lf 1761439) (lf 16443220149) (lf 139103322218709) (lf 3514795)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 1925227) (lf 10939990040)) (node (lf 15503515783) (lf 129207314768011) (lf 139104664576181) (lf 15033172003))) (node (node (node (lf 96216999387271) (lf 128657222615126) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446959) (lf 66526963769431) (lf 3457327)) (node (lf 85231410240267290920763402) (lf 12953526441) (lf 1585320401323098144) (lf 3309933)) (node (lf 53330676293657) (lf 1728707) (lf 62129722712109) (lf 138548666662936)) (node (lf 12416524425) (lf 15906480269) (lf 66528306077785) (lf 105564793733166))))) (node (node (node (node (node (lf 548871) (lf 123156980039726) (lf 548871) (lf 548871)) (lf 32438747504683) (lf 183623408467982) (lf 1711436585663037500)) (node (node (lf 783705509597364358) (lf 123159932829786) (lf 783705509597364358) (lf 783705509597364358)) (lf 106114751783085) (lf 66526963769417) (lf 3326259)) (node (lf 102814874558611) (lf 864792845361676440) (lf 15101305041) (lf 3457393)) (node (lf 106113677910161) (lf 696393) (lf 110016824868412175078228012) (lf 102265050841116))) (node (node (node (lf 1122439) (lf 126456320278586) (lf 1122439) (lf 1122439)) (lf 8633859947400709554314) (lf 132506252353681) (lf 1843393)) (node (node (lf 10403094675) (lf 15435874405) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 121510733439179) (lf 3260741)) (node (lf 1286173) (lf 35738222026805) (lf 893029) (lf 3416479)) (node (lf 417827) (lf 127008023044231) (lf 1657386792527921200) (lf 95668115193886))) (node (node (node (lf 9597722763) (lf 12885884992) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 5704933397) (lf 3490073)) (node (node (lf 14429659283) (lf 138553901154406) (lf 14429659283) (lf 14429659283)) (lf 3825639445) (lf 68725987057693) (lf 3359067)) (node (lf 18144022454287) (lf 139100906021037) (lf 1908841) (lf 123154966773776)) (node (lf 1876149) (lf 15638143177) (lf 134156727894226) (lf 11677319203))) (node (node (node (lf 112710479126669) (lf 16241279043) (lf 112710479126669) (lf 112710479126669)) (lf 792729753094504590) (lf 1761367) (lf 3162407)) (node (lf 10330573028833030774792) (lf 1466535) (lf 139103053717661) (lf 3342691)) (node (lf 35736342749201) (lf 12953526449) (lf 1630361895557480490) (lf 13087473688)) (node (lf 7046766631) (lf 5167996941) (lf 991319) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 128654538260526) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 6510223433) (lf 16980549853)) (node (node (lf 114910844559503) (lf 128657491050586) (lf 114910844559503) (lf 114910844559503)) (lf 97318524493969) (lf 123709622509781) (lf 3473723)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 1013430876934635680) (lf 3342709)) (node (lf 123705863938201) (lf 1745091) (lf 139104127639757) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 12483231802) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 120410953392339) (lf 3260675)) (node (node (lf 1466515) (lf 16107044965) (lf 1466515) (lf 1466515)) (lf 102816485367955) (lf 120960977551514) (lf 3211591)) (node (lf 121506840682651) (lf 68723570860085) (lf 1941733) (lf 3383707)) (node (lf 1466531) (lf 5973352521) (lf 132507057856721) (lf 13087522846))) (node (node (node (lf 10403045515) (lf 14630469699) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 6241820693) (lf 3359007)) (node (node (lf 1253511) (lf 133057014022256) (lf 1253511) (lf 1253511)) (lf 12685058227) (lf 139103322218715) (lf 3539291)) (node (lf 157232310509582) (lf 9298023808194401697964) (lf 66528037642313) (lf 131951059927056)) (node (lf 11745435815) (lf 1663051) (lf 2007157) (lf 12886237248))) (node (node (node (lf 2080514063) (lf 16912449603) (lf 2080514063) (lf 2080514063)) (lf 96218677297294) (lf 119311441748167) (lf 3162411)) (node (lf 50029725442067) (lf 66524816023605) (lf 9298167940976811344028) (lf 3342697)) (node (lf 35736342732825) (lf 1597507) (lf 129758144512170) (lf 10201374744)) (node (lf 11879653543) (lf 14027432139) (lf 1684412238985478230) (lf 16107462768)))) (node (node (node (node (lf 1597579) (lf 138550143057966) (lf 1597579) (lf 1597579)) (lf 102815948431499) (lf 7583965201) (lf 16980353213)) (node (node (lf 7674638256168252850316) (lf 138553095848026) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 119311441666201) (lf 3375425)) (node (lf 120409073901723) (lf 103916399583387) (lf 106994141370980030466244642) (lf 3342711)) (node (lf 106113677861009) (lf 1745101) (lf 9298240007368016167084) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 120410953375891) (lf 3482023)) (node (node (lf 14161436819) (lf 983141) (lf 14161436819) (lf 14161436819)) (lf 16308920467) (lf 53332555817045) (lf 3457359)) (node (lf 121508719730829) (lf 68723839311917) (lf 7047274535) (lf 10939924496)) (node (lf 1384611) (lf 5973286921) (lf 1085497268139327664) (lf 10604027934))) (node (node (node (lf 13624369291) (lf 1876035) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 16443416787) (lf 3490079)) (node (node (lf 1761427) (lf 138554706460786) (lf 1761427) (lf 1761427)) (lf 12416622741) (lf 139103053766861) (lf 3408225)) (node (lf 1318945) (lf 35737953509409) (lf 132506789404841) (lf 85772107743256)) (node (lf 11745419399) (lf 129207314784459) (lf 68727597867061) (lf 14362632278))) (node (node (node (lf 3154370575) (lf 14362124374) (lf 3154370575) (lf 3154370575)) (lf 35737416622121) (lf 1777753) (lf 3359023)) (node (lf 50031738740763) (lf 11511308765289616048152) (lf 1843297) (lf 3506539)) (node (lf 53330676293661) (lf 811075) (lf 1941613) (lf 131951596797976)) (node (lf 12416589993) (lf 14832771277) (lf 8121032793) (lf 1335416)))) (node (node (node (node (lf 1105927) (lf 117660227125306) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 123709085556881) (lf 2072801)) (node (node (lf 3422773267) (lf 131956428636256) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320616) (lf 1558296054712647754) (lf 3522881)) (node (lf 8043492070650799079562) (lf 103366643826842) (lf 8929278099347788546210) (lf 3187075)) (node (lf 8265006124671624741008) (lf 6912925767) (lf 62129722695761) (lf 10469965852))) (node (node (node (lf 900812294652502150) (lf 126456722931776) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 8929188018558074372242) (lf 3293453)) (node (node (lf 117108525703317) (lf 128658296356966) (lf 117108525703317) (lf 117108525703317)) (lf 3825639475) (lf 68725718605909) (lf 3277139)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 127558852821190) (lf 9664225296)) (node (lf 1482921) (lf 13490512009) (lf 64329148424243) (lf 131951999451166))) (node (node (node (lf 95117487743115) (lf 15704342595) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 14564368533) (lf 3227941)) (node (lf 1761415) (lf 9002857885867424759956) (lf 123709890928797) (lf 3539297)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 58830516477995) (lf 95667712540696)) (node (lf 8486285992611741450374) (lf 981896882577490058) (lf 134706483601589) (lf 15033720928))) (node (node (node (lf 96217938927759) (lf 131955757547606) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688721) (lf 53332287348761) (lf 3506479)) (node (lf 87421711769747) (lf 12953526425) (lf 1585320401323032608) (lf 3342701)) (node (lf 53330676293649) (lf 1859779) (lf 68726792478765) (lf 86871887822876)) (node (lf 15637881001) (lf 8707854109071898132620) (lf 66527500640313) (lf 11677491246))))) (node (node (node (node (node (lf 155659) (lf 11677769774) (lf 155659) (lf 155659)) (lf 58827831877675) (lf 1712209) (lf 1711436585662906428)) (node (node (lf 783713206178758790) (lf 14630559834) (lf 783713206178758790) (lf 783713206178758790)) (lf 97318524526737) (lf 53332287234073) (lf 3211577)) (node (lf 120407060603027) (lf 1531963) (lf 15101304993) (lf 3482023)) (node (lf 123705863954577) (lf 11953940565911115726914) (lf 139104396091627) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 128655343566906) (lf 11208302727) (lf 11208302727)) (lf 8633913990596238000266) (lf 1080987069898653896) (lf 138554573062336)) (node (node (lf 12013707411) (lf 15436914790) (lf 12013707411) (lf 12013707411)) (lf 11289920812058490978322) (lf 121510733439131) (lf 3293509)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 958565) (lf 3473789)) (node (lf 811043) (lf 963880284776317062) (lf 1657386792527724592) (lf 102265185058846))) (node (node (node (lf 10403029131) (lf 138551351017536) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 6241853525) (lf 3244315)) (node (node (lf 10671562887) (lf 131957099724906) (lf 10671562887) (lf 10671562887)) (lf 7852204085) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 1288047087694594062) (lf 139100906021021) (lf 66528037642343) (lf 15369109520)) (node (lf 1026919682631073954) (lf 14564270217) (lf 134156727894194) (lf 11678277678))) (node (node (node (lf 1171471) (lf 16241942642) (lf 1171471) (lf 1171471)) (lf 96768768688294) (lf 5973401683) (lf 3211559)) (node (lf 1269787) (lf 12349489318) (lf 139103053652125) (lf 3178857)) (node (lf 53328528793617) (lf 12953526433) (lf 130307900137643) (lf 117657945423896)) (node (lf 3825606697) (lf 6241787981) (lf 942183) (lf 15704342563)))) (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 7583965257) (lf 16980549821)) (node (node (lf 6493974569610265067656) (lf 131956025983066) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 119311441764505) (lf 3506491)) (node (lf 102815008776339) (lf 1414163272302936090) (lf 1859683) (lf 3252619)) (node (lf 106113677893777) (lf 1679561) (lf 139104127639725) (lf 119857237147676))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 133605092925651) (lf 3293443)) (node (node (lf 1728659) (lf 16108003440) (lf 1728659) (lf 1728659)) (lf 133603213615283) (lf 990912328639266970) (lf 3342663)) (node (lf 103914386186381) (lf 68723570860077) (lf 2007269) (lf 83572547584016)) (node (lf 1859747) (lf 7047094345) (lf 16175177905) (lf 117658348077086))) (node (node (node (lf 11476787339) (lf 14631329882) (lf 11476787339) (lf 11476787339)) (lf 8707709976289488486540) (lf 7852433429) (lf 3408159)) (node (node (lf 1761433) (lf 16107110512) (lf 1761433) (lf 1761433)) (lf 12148170901) (lf 123709890977949) (lf 3244381)) (node (lf 157232243359758) (lf 9298010295745849426076) (lf 66528037642281) (lf 133050571571216)) (node (lf 127005338443943) (lf 6107537483) (lf 68727597867123) (lf 1335363))) (node (node (node (lf 3154255887) (lf 16913031292) (lf 3154255887) (lf 3154255887)) (lf 1450033) (lf 14564384967) (lf 3244331)) (node (lf 50031738724379) (lf 66524279119897) (lf 9298167940976811278492) (lf 3359083)) (node (lf 53328528777241) (lf 581699) (lf 129758144315562) (lf 15369175064)) (node (lf 12416524455) (lf 14832738507) (lf 8121131113) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 62128917192781) (lf 139104664395965)) (node (node (lf 7674638256168252850312) (lf 15369764960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 1008925627771322520) (lf 3408193)) (node (lf 120409073868947) (lf 102816351084699) (lf 133606435250403) (lf 3375481)) (node (lf 123705863905425) (lf 1026937276964864194) (lf 8855504637150434525356) (lf 128653330300956))) (node (node (node (lf 84122371432583) (lf 119859653066816) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 133605092909203) (lf 3514795)) (node (node (lf 1220629) (lf 1876088) (lf 1220629) (lf 1220629)) (lf 133603213598867) (lf 53332555817037) (lf 3490127)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 6913024039) (lf 95667175669776)) (node (lf 1417379) (lf 14027399367) (lf 1990771) (lf 15369224222))) (node (node (node (lf 13624500363) (lf 1876163) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 14295916693) (lf 3522847)) (node (node (lf 1302663) (lf 16912449656) (lf 1302663) (lf 1302663)) (lf 16443187381) (lf 121510733389981) (lf 3473761)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 128108608430249) (lf 86871619387416)) (node (lf 15503581351) (lf 120410282221707) (lf 112434528969722038816768052) (lf 14630469667))) (node (node (node (lf 87420906365067) (lf 15369683030) (lf 87420906365067) (lf 87420906365067)) (lf 62125695688745) (lf 53332287348821) (lf 3408175)) (node (lf 50031738707987) (lf 12953526453) (lf 53332555800657) (lf 3539307)) (node (lf 35736342700049) (lf 1630403) (lf 68727060930667) (lf 133051108442136)) (node (lf 11879653513) (lf 15906513101) (lf 8121032761) (lf 16912769148)))) (node (node (node (node (lf 2617368583) (lf 119859250413626) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 132505178579089) (lf 2072769)) (node (node (lf 5570256915) (lf 133055940280416) (lf 5570256915) (lf 5570256915)) (lf 8855234388183685070992) (lf 1558296054712647706) (lf 3178821)) (node (lf 8043618172539944263826) (lf 103366643761306) (lf 1876069) (lf 3219847)) (node (lf 8265006124671490523280) (lf 98531217821732469624815622) (lf 62129722695729) (lf 138548935098396))) (node (node (node (lf 1138699) (lf 128655746220096) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 8929206032956583854226) (lf 3490065)) (node (node (lf 954862087250813074) (lf 131956831289446) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094074931) (lf 68725718605853) (lf 3342675)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 127558852821158) (lf 13087408144)) (node (lf 1876137) (lf 14564335817) (lf 7718330419) (lf 133051511095326))) (node (node (node (lf 95118293049483) (lf 15705071722) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510351) (lf 16443482325) (lf 3260709)) (node (lf 963857191877623942) (lf 12416606375) (lf 139103322218701) (lf 3162467)) (node (lf 18144022437905) (lf 12953559225) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 1384489) (lf 1053954476615417994) (lf 1135041811574325428) (lf 1876003))) (node (node (node (lf 96217938911371) (lf 133055269191766) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446957) (lf 66526426882073) (lf 3522863)) (node (lf 87421711769739) (lf 12416524441) (lf 1585320401054597152) (lf 3285391)) (node (lf 88521357631633) (lf 598083) (lf 68727060930637) (lf 10469269532)) (node (lf 15637749897) (lf 183623811153990) (lf 13872496542763149099064) (lf 13087653934))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201246cc43308e5 0x161246dc74504fa 0xa0c3fd48dd8a4a 0x9ec39d48df84fa) (w 0xffa46fc8df0e6e 0x237c2d448e18822 0x2396396864c91c7 0x23a60a488e78d2a)) (q (w 0x1a52475c4890ee1 0x239c1ad48ed8e5a 0x2274244877491df 0x3d40a448f1919e) (w 0x1f04416816911e7 0x18e434e48f59126 0x226247bc35d0d3b 0x1a6a475c8c311d6))) (q (q (w 0x23e632a835d0c6e 0x208238cc71b0e31 0xefc24b48fb81ea 0x23fe28b853c91fb) (w 0x19d2480c495072d 0x239436949038e5a 0x1a22483c14d120b 0x106c3a446898e5a)) (q (w 0x23b433a4909917e 0x242e0f985588ceb 0x195a486c72d0e01 0x1c3c37c46578c72) (w 0x16161c385850d46 0x18fe38486db0c7d 0xc7a487c21d04d9 0x240c38049118406)))) (q (q (q (w 0x245613d835c9227 0x245e33d87070ca5 0x21e248cc0ab02a5 0x220248dc5e30bca) (w 0x247648d88c30bd6 0x5a448fc0f50295 0x204c2f288009243 0x249602684ac9247)) (q (w 0x7442a081fd05cd 0x238e2a388e2924f 0x1d12494c20904ad 0x16a2495c16902ca) (w 0x1c041ae84ff0bfa 0x15022fec6950da6 0xadc00d492d83b2 0x145c445492f835a))) (q (q (w 0x22462f085e31122 0x1964340c71d0d01 0xd5a498c1b3054e 0xb5c2ef49338656) (w 0x17541968604926b 0x9dc2a785a4926f 0x9e013803c9273 0x9a449dc0510add)) (q (w 0x24fe0b1814c927b 0xc2c4a0c6890d29 0x250e0b4832b06b2 0x5324a2c1d70a7d) (w 0x25261ad894791ce 0x252e39187250da9 0x25363d280cb1001 0x253e42587d50035))))) (q (q (q (q (w 0x21bc40a807f0035 0x1b6c36c49518fee 0x13f44aac69b12a7 0x1ad24acc35b12af) (w 0x1b6c35b46b58e0e 0x13f24adc67d0d6f 0x1c9434b495d920a 0x42c00d495f8e46)) (q (w 0x1cb43624961820e 0x1a3a4b2c6d312c7 0x1c9434549678c6e 0x1b2a4b5c64f12d3) (w 0x258440f496792ce 0x6a4b0c81b0f96 0x4243ecc84f0fb2 0x213e4b0810d020a))) (q (q (w 0x6a4b0c9630e41 0x6a4b6c7f710de 0x6a3e6c8330f9a 0x6a3eec7dd10a6) (w 0x1aa23e5c81b0f96 0x25be33183870c66 0x136e26f84db072d 0xd6a247c48f1201)) (q (w 0x18d433d490192aa 0x25c634c82590cf7 0x47a4b9c9030e41 0x46a08fc1210022) (w 0x6a090c0150032 0xdec25447e18fc2 0x32c4a7497586f2 0x25e6151830c92ef)))) (q (q (q (w 0x235a360c72d0d81 0x19324bdc8830bca 0x18e433f464d921a 0x25f610882688cff) (w 0x1b4a4bfc4d5072d 0x1c9439146c18d82 0x18de31b86549303 0x6cc343871f0cb5)) (q (w 0x21cc2f288a08cab 0x21dc3ea81c68d0f 0x260e34f83868fab 0x1fde45d87f7038d) (w 0x261640e85e51059 0x1ebc4c3c5e50f81 0x6cc31986629313 0xe1c16286a90c67))) (q (q (w 0x198e03f8152858b 0x262e294852f0b8d 0x263618e80530635 0x4440a9804f0641) (w 0x96448186d2931f 0x264e10e82669323 0x210a4cac21d0add 0x210a4cbc8450bc2)) (q (w 0x6a4ccc8350bd2 0x252c280499b8162 0x267628b856c8a03 0x9aa4cfc97106b5) (w 0x1cb435849a183ae 0x1b1a4d2c6d31347 0x145c2e549a78e4a 0x26ae35a86529353)))))) (q (q (q (q (q (w 0x26b60e785550a81 0x26be45b85e510ed 0x9b24d8c1d70a81 0xca43cf49b383ae) (w 0xca43ca49b58656 0xcdc40a49b7904a 0xdf42a149b98f06 0x23e40a649bb86ee)) (q (w 0x22d432a82f4937b 0x1f1c3ff801a85eb 0x1e4407588848cab 0x14a429785c4937f) (w 0x270e10d82689383 0x271612c89170299 0x1e520eec1a903b9 0x271e41287b901d2))) (q (q (w 0x272619c82a90635 0x204a4e5c6350e09 0x22124e6c80108f6 0x273e3c888a3097e) (w 0x274611f824b0add 0x274e29683f70b31 0xc3a4eac72d0ddd 0xd724ebc3310412)) (q (w 0x244c2d249d992e2 0x124027808e93b7 0x1bbe47686ee93bb 0x1c82476c95f06b1) (w 0xb4c18e49df93aa 0x19d41ad49e18596 0x260438149e384ae 0x279e11e822693cb)))) (q (q (q (w 0x1a2c4f4c7250ced 0x27ae22984f28d17 0x204a4a0c941061d 0x1a424f6c82d0412) (w 0x15d430446398c72 0x6bc294851a8d23 0x27be34487208a37 0x27c602980550ae5)) (q (w 0x181410185750ad9 0x13c028857293e7 0x27de2c3856c93eb 0x1a62486c90d0d61) (w 0xd7431ac7050c6a 0x13c0a947058b4e 0x13444bf49f980a6 0x1bca4fdc4a912ff))) (q (q (w 0x27fe34689fd8e0e 0x280611f824504d1 0x158a501c1ed04d1 0x27fc1874a058412) (w 0x1c9437849ff8ac6 0x28264898256940f 0x12c2378c9e90de1 0x1aea4f4c37906f6)) (q (w 0x1d3234fc69f0e3a 0x9ec35dc80f04f2 0x237c35d4a0b84a2 0x28362bb86088d77) (w 0x169a507c4330961 0x276c12c4a118aee 0x284e265839693b7 0x54a50ac3310f0d))))) (q (q (q (q (w 0xe5a50bc26900a6 0xf1c1cb4a1988b2 0x12441cb4a1b88b6 0x6ec1824a1d891a) (w 0x28862298396943f 0x54a511c4c91425 0x87c1364a258a0e 0x28a650485a6944f)) (q (w 0x1d6e3b2875b0035 0x18ee31d87210c11 0x28ae30b82db0bbd 0x54a0dac1b50035) (w 0xacc1904a2d80ee 0x25be4b781b2945f 0x28c603b818702a5 0x185e30b82db06a1))) (q (q (w 0x13ea28cc5290a31 0xe5427749019202 0x106c27f44ed89da 0x28ce36d870889df) (w 0x12ac51ac45f0b89 0x241427d4a378862 0x12cc51dc1491473 0x10cc50784a901ce)) (q (w 0x12c41f784aa947b 0x290615985ca947f 0xc3a521c7250c9d 0x1541ef4a4592d6) (w 0xd62523c4ab0952 0x45418e4a49866e 0x18ee31d86c49497 0x269427c46c5893a)))) (q (q (q (w 0x157a526c4110802 0xef401e4a4f8aee 0x290c36340298052 0x3d425088f30d8f) (w 0xf4c07584a09487 0xc7c02b83de94a3 0x294e0868a3f0962 0x127437987070d91)) (q (w 0x1c1e1e986f38aca 0x73c00d8211038d 0xb6c18d4a5583b2 0x241427f4a5785a2) (w 0x52252dc14b14b3 0x8c01e4a5d81d2 0x1282011c099012a 0x280c1364a5f8972))) (q (q (w 0x189430e83509407 0x298e4b284fa94c3 0x16342b54a65893e 0x28ce51986d894cf) (w 0x171a534c2810b49 0x10442d34a6b8566 0x29a62a78a6894db 0x13f2537c10302a5)) (q (w 0x162c2ac4a718822 0xffa539c5dd038e 0x1e0a53ac4ff134a 0x29640a44a778976) (w 0x29ee20885a294f3 0x202a53ec221145d 0x155429f4a7f8bc6 0x13fa541c1d11503))))))) (q (q (q (q (q (q (w 0x122427d4a85881a 0x2a262f18812950f 0x2a02354c6a9070d 0x74e0e3859903a6) (w 0x14f4540c0350a7d 0x17640e981bb14e6 0xe5428b85c50bba 0x2a36067875c9517)) (q (w 0x202a547c95f0c11 0xea42394a899512 0x1b7434e8a488753 0x2a4e02881529523) (w 0x13ea54ac03308e5 0xcc41864a919522 0x168c51984f8952f 0x2a6e18b82229533))) (q (q (w 0x166454eca83038d 0x14fa54fc5170486 0x162c54e4aa183a2 0x1c9435988e1101e) (w 0x1f1c25c86030e46 0x14fa391c5751012 0x2a7628b8a7305ca 0x2a740dd86210b31)) (q (w 0x15cc1e68723100a 0xe542398399153e 0x17742e687c71012 0x176440a85cb08b6) (w 0x1c8e54485170b8a 0x29cc54ec3a70a79 0x2a72539c5170376 0x29cc2cc81c70aaa)))) (q (q (q (w 0xe543ff88030e46 0x17743e388091516 0x2a2428b85c50bb2 0x12a402a899a8e47) (w 0x172c22f8723146e 0x2a2428b8a8b0b8a 0x1c8e3ff88090f8e 0x29e21d4ca950751)) (q (w 0xc40ee499b81ea 0x772539c2e703bb 0x2a6a0eec2e7037a 0xb442ef4a8b80a6) (w 0x145c54dc5c50b96 0xe5c2c68a89153b 0x1c8e3ff88090e46 0x1d7254fc96509f9))) (q (q (w 0xbec1734197832e 0x4411185729547 0xe5c21d83f10b22 0x15cc54584ac954b) (w 0xe5c1f883f90b22 0xe1a545c5170862 0x17bc30146a38d46 0x1b6436d8729154f)) (q (w 0x204c2088a9909f2 0x14f236cc8150972 0x177c0de855908e2 0x2aae15581c69553) (w 0x150a556c5171541 0x2ab40f98aaf88e2 0x273455485c71556 0xe5c2c685910db2))))) (q (q (q (q (w 0x15d43ff88090f8e 0x203c54485170e46 0x14fc01a83a68db3 0x6ec2ac8aa98a7a) (w 0x2ac62178922955b 0x150a36cc7230db2 0x168a485c53d1216 0x10cc4914ab38a8a)) (q (w 0x1b6639186d91006 0x1c8a55ac5f30c09 0xb6c18e4ab788e2 0x2d42e385df1573) (w 0x10ec552858d0166 0x1c8c3ff87c7072e 0x145c4858ab70932 0x1662552ca891012))) (q (q (w 0x2a941ca8aad0c3a 0x1b644028ab70ffe 0x2a2440485171216 0x6c2ac8a808db3) (w 0x12b42ef8053037a 0x16341fc85c70ae6 0x10e41cb8a8b07e2 0x242c36c88030862)) (q (w 0x1c8c3ff88090f8e 0x2aaa36cca890a2e 0x171c28b8aa90aaa 0x16241cb842f08aa) (w 0x20243e386d90b16 0x2a2428b87230ffe 0x15c61ec85708db3 0x1c8e10183cd0add)))) (q (q (q (w 0x12a2188c0f50621 0x1282545c3d50996 0x33c24b4aa581ea 0xe1a55bc4731557) (w 0x143c2e246a78d4e 0x5b41ac4abb8b9a 0x3143ae4abd85e6 0x5a44a64abf8912)) (q (w 0x269427e494d88ca 0x1b4561c4011583 0x2b1e2098167158b 0x1b2a34fc69f070d) (w 0x46425846cb8db6 0x2b2e52487829593 0xf72566c48d0751 0x2b3e2b6856b00ae))) (q (q (w 0x2b463fd82f31519 0x2ab2569c45b0751 0xc5c00d8223152a 0x15c1ee84ab0162) (w 0x17141ca845b08be 0x8fc11143178b96 0x188418b4aad8626 0xc5e3ff88090f8e)) (q (w 0x202418b861d1535 0x2a244ce85170ad6 0x2b400d43178db2 0x1ffc3e38923152a) (w 0x172c2e2845b00ae 0x1b6428b856b133a 0x4fc53b4ad59512 0x2afc05880a709f2)))))) (q (q (q (q (q (w 0x1b4c49183a50036 0xe6447086b10e5a 0x20243e388131216 0x2ab440784110ffe) (w 0x181a053c7c70b96 0x186c54d46b193de 0xfbc1f98803014e 0x201456a839707aa)) (q (w 0xf343ff8809062e 0x267428b856b00ae 0x52a053c6d91512 0x1b439b431780da) (w 0x146e1be851a8e5b 0x1462013c1f1004d 0x6b415c4519835e 0x10ee1bd843a8573))) (q (q (w 0xe9a28ec1af0a39 0xdec21f43a786ee 0x88e0d58222887f 0x892113c1ab044d) (w 0xde41ee42258356 0x10f61bd843c87bb 0x177a3e3c52f1269 0x6ac11445df8a5e)) (q (w 0x165e29685968453 0xf821efc37907bd 0x14ac2ac43e186f2 0x166629685988ab3) (w 0x16522c9c52d0b25 0xd4c35d45958a5a 0x24d62978a1a8d77 0x28aa4f3c1ab13cd)))) (q (q (q (w 0x6b45564a1b88be 0x82e0d1820a9457 0x8321cfc36f073d 0x148c2a8420d8346) (w 0x175e29385d68aa3 0x160a153c1a5054d 0xdcc21545838a4a 0x72e0d081ca8857)) (q (w 0x1442289c1a70a25 0x69c28a4511834e 0x29de03f8a268a2b 0xbd2498c1a51261) (w 0x6ac52a42f58fe6 0x74e00781d294ab 0x22317c62f0011 0x18a400446318c62))) (q (q (w 0x18ae31580088c53 0x6ca004c62d0011 0x196c0d9462d8cb2 0x196e32e81b28cb3) (w 0x6ca32ec65f0365 0x19cc11d41b38cc2 0x197e35083868477 0x17b21c3c6a5070d)) (q (w 0x1c4c2f646618e22 0x17b638a85ec8ce7 0x8ea325c7250c95 0x1c6c321423b8e4a) (w 0x191636d86448c87 0x1aaa350c71d0dbd 0x1c7433246a58e3a 0x19b638e866c8ccb))))) (q (q (q (q (w 0x1962314c71f0c51 0x1c7c32f46598e3e 0x1aae38786e08cbf 0x196a315c70f0c55) (w 0x1c3c351465b8e1e 0x2637f80088d47 0xe1a32ec6ff0cb9 0x1b4431e43878dfe)) (q (w 0x18be368862e8c7b 0x19aa353c6d10d4d 0x1a4c338466b8d26 0x1a1634986848ce3) (w 0x6a318c6930c61 0x6e400d41a98352 0x6be0d7801a8373 0x6a0d5c1ab0035))) (q (q (w 0x6dc00d41ad835a 0x1a4e3e7801a836f 0x6a368c7a30035 0x1fc400d46db8fca) (w 0x1b863f6801a8dbf 0x6a37fc7810035 0x1fa400d470f8fea 0x6e39a801a8e23)) (q (w 0x71a007c00f038d 0x5c0e340138026 0x71e3e881c6802f 0x1442289c3750a25) (w 0xdd428a451186ea 0x144e29085128a2b 0x1452288c5210a21 0x215c3f045158a42)))) (q (q (q (w 0x14661be85188e27 0x286a28ec5290a39 0xdf40d747158a5e 0x1a4e1b68692835f) (w 0x1b420e3c857038d 0x216c36d46d18f5a 0x1b7e43386de8db7 0x1bfa370c8630dc1)) (q (w 0x21ac38746ff8f16 0x1c4642f87108e1f 0x74a00dc73f0035 0x10c41ee41d38a5a) (w 0x10ea38dc057072e 0x1c7605a81ad074a 0x14fc05980350351 0xb6c2ac8223063a))) (q (q (w 0x171c2ef81bd0382 0x1874310890b0e3a 0x1ffc38d839507aa 0x267402b80a71012) (w 0x2a2436c85170ad6 0x1c6e4b4830c806b 0x181238fc0ef152d 0x1cd6186872593de)) (q (w 0x1cfe009800f0359 0xd623c0c3d30945 0xf4c52147a38652 0x1f46179835c8f9f) (w 0x8923f0c0530449 0x1f96190831d047e 0x169a3f4c0110166 0x52a3f6c35b0c6a)))))))) (q (q (q (q (q (q (q (w 0x1cb23f8c06d0d8e 0x193a396c7830322 0x114c51a471b8e36 0x171c22a85ca8feb) (w 0x217e4d5814a90b7 0x277c5274a1b880a 0x26e428783d30c12 0x132426e87f51006)) (q (w 0x28d640a85770966 0x1cdc0b081911595 0x10543d2875d0a1a 0xffc06d80cf080e) (w 0x1bdc37a869d0d6e 0x2054310880f149e 0x2b443fd880d0c3a 0x1cd254bc8130c4a))) (q (q (w 0x1fe43d280f50656 0xa8c2e68a4101b6 0x2a5c287885b0b8a 0xf4c49184730732) (w 0x20542bb8a471006 0x1fec310880f146a 0x20241cb861d0c4a 0x1cd601a880d0ffe)) (q (w 0x2ac439a848d1245 0x1cd63ff8809072e 0xd6a51ac3350c65 0x128254bc8df1372) (w 0x12fc077860912c2 0xe644854aad8662 0x35c06881ae9563 0x153c2a6896e957f)))) (q (q (q (w 0x2b5625f8a509597 0x157c1cc850f1215 0x1c044d189d507fe 0x101c20e88df0b4e) (w 0x2754287855e95af 0x182421487211536 0x12cc27089b90d8a 0x2b6630083951012)) (q (w 0x26e425f863b14a1 0x1c1231dc6010f06 0x1cdc46f82f3082a 0x1fec0c681910eba) (w 0x237c1ad470582aa 0x1e9439581870d3a 0x26e431d84bf0c12 0x14340aa87050f06))) (q (q (w 0x204c2bb8ad715b2 0x189431087fb101e 0x1cd4544880907a6 0x18ee3008035101a) (w 0x4f405182d9017d 0x13c11240a38272 0x2a264f286048e0b 0x1d74179816d1491)) (q (w 0x1cac34e89230926 0x1fec25f83370c12 0x29aa56bc8130c4a 0x293c302850f0b9a) (w 0x1a5434b89d51302 0xff256cc57706b2 0x8941f082430482 0xc8c159831b131a))))) (q (q (q (q (w 0x2b66406849915b2 0xd6256dc8e50291 0x3d41958add91d2 0x58456c87f915bf) (w 0xf4c40982f3101e 0x18432a4ad9901a 0xe5405180d901a6 0x18624985030a16)) (q (w 0x3fc07e80d90ca9 0x2b643d2406180c2 0x248c249875d00c2 0x140c3fd8ad70f06) (w 0x18ec39a86250a12 0xd4406880f0aee 0x5c007865480c3 0x10a42e4463b8026))) (q (q (w 0x18256cc2a315af 0x10542d340618c42 0x217e42f840095c3 0x105442f4ae380da) (w 0x187440a4ae580da 0xf4c406406180c2 0xf4c3f884a095cf 0x2ba60af8ae48fe3)) (q (w 0x2bae2bb83d31559 0x1fe2576ca070abd 0xd643c1832b021a 0x40c3d24aef9492) (w 0x2bbc0b681610f06 0x1bdc34e8a8d05e6 0x2a6c1e6850f0abe 0x248c2198a3f0952)))) (q (q (q (w 0x1fec40a880f0aee 0x204c312861d0c42 0xe5401a880d1012 0x1cd403088030996) (w 0x1861cc83fe806b 0x204a39ac69d06b1 0x2bc64088aef8bc2 0x1b12576caed0d65)) (q (w 0x127a579c57707a6 0x239c1ac4af58d8e 0x2be6121859895ef 0xb40d44afb8ae6) (w 0x2bfe35386ea95fb 0x2c062c186a70df5 0x12ac05580550ca9 0x25ba581ca950952))) (q (q (w 0x1812582c5810afe 0x15dc2d14b079302 0xf3407384ac9613 0xd7431a85a89617) (w 0x3ac25f849e961b 0x237c3e8875c961f 0x5540c9818d0ff6 0x12f4353418d8322)) (q (w 0xe7c1c2842a8327 0x27c31886af0d7e 0x127425080210082 0x202431d46bf91c2) (w 0x1f460ba89008c77 0xe7a34fc69f0855 0x10044708b118042 0x18c43574b138822)))))) (q (q (q (q (q (w 0x139c1cb4b158042 0xf3424e4b1789ca 0x29c28b84290ad6 0x1abc04f86309633) (w 0x1284357c0430042 0x293458988e1093a 0x20342a683d30ac6 0x1ff42ba86d91532)) (q (w 0x2bb258dc4110f8a 0x1ab43718b130a26 0x2672576c65f0d4e 0x5ec1ac4b138406) (w 0x25364a6875c963b 0x12741cc842908e5 0x2bc21f4b1f91c2 0x154c29e4b2188e6))) (q (q (w 0x5ec4a64b238742 0x145c1d0853c929b 0x2c9e1c78ace964b 0x12243ae80cf1399) (w 0x2c8a594c813139b 0x2cb636c8b2b8a2e 0x2cbe1d281db0a85 0x29c1ec84370caa)) (q (w 0x145c595856b159e 0x2c441ff43d98ffe 0x23843578b118802 0x158c526849d0942) (w 0x151447f880d07a6 0x2c6c54c83ab0742 0x10443e287fd0aea 0x2c9c58c46af9016)))) (q (q (q (w 0x2a6624c87ff0a2e 0x20341e986bf1499 0x258c4ea86af1532 0x1794369880b1346) (w 0x104427c85e31246 0x204440987c50ffa 0x1fea357cb2915de 0x253631186bf929a)) (q (w 0x180a1eccb2d07b1 0x253427d4a998ba6 0x10ac1c28b109633 0x2431486bd0d5a) (w 0x12740208021013e 0x258c1ff84010942 0x2627c86d31346 0x159419189110ff1))) (q (q (w 0x205428786070656 0x188c30d8a9b0ff6 0x1b4c36a89d51302 0x1a7c22084431632) (w 0x1274073809f0852 0x1ff440388090942 0x20441ec880d07a6 0x13ec36989630932)) (q (w 0x242068409129a 0x202c1ec880d07a6 0x203c2f189230bca 0x1f143fe8b290d5e) (w 0x2bbc40884991026 0x8628b856a8013 0xf4c4068b250db1 0x153432f86ad1622))))) (q (q (q (q (w 0x201c2ba85a30a8a 0xe1640584650ffa 0xf341c78ab111c1 0xf6628b856b159e) (w 0x2b9a220c61f0d7d 0x202c1c28b1107b2 0x126440988090ffe 0x1ab4407841108ca)) (q (w 0xe163fe88070cbe 0x18a62ec842f0b89 0x2425c861b1029 0x23fc3808ab28d5f) (w 0x2bb4588880d1346 0x1ab4208880b1022 0x1ab63fe88070cbe 0xaac35fc5db0b8d))) (q (q (w 0x163c2ab863b0f8b 0xf4c406851711fe 0x20441d583a10d5a 0x13fa31dc5751016) (w 0x168c38489530882 0x20341e98aed0a9a 0x201c2ba863b0db2 0x12dc57788110ffa)) (q (w 0x2425c8815096a 0x179449185e31652 0x1abc40784111026 0x268c4e583848c77) (w 0x110427f86d30dae 0xe1640784110756 0x1fec1918ad106b1 0x17642e08ab68d5b)))) (q (q (q (w 0xe6448586ad0c32 0xf6440683d314ea 0x1b74369869d1346 0xe1430f844109fe) (w 0x1abc40784110c76 0x2ca42f189231016 0x12dc25c84b5102a 0x2bbc40880090966)) (q (w 0x204c40487ff0932 0x1b3c263400989ea 0x2cac05343858d46 0xf542b543d98866) (w 0xd2400944418b12 0x37406a8654898f 0x10cc25484ab00aa 0x12cc40985e11022))) (q (q (w 0x170600488031246 0x18ee1f583e30abd 0x1bb2351c4331605 0xe8423946ad8c66) (w 0x26e452987f88d5f 0x260430383230656 0x25343fd84fb0daa 0x180421987ff0c46)) (q (w 0x255427d43d987b2 0x1cd436e46cf86b2 0x25343fd84fb0656 0x172415987f90c46) (w 0x202c1ec85cd0be6 0x178440884330bc6 0x2a741c880a687b3 0x2a9c2d147359012))))))) (q (q (q (q (q (q (w 0x260439a880d0aee 0x13e436b86d51396 0x18041ec880f0822 0x10cc2f1880b0b82) (w 0x248c40985e11022 0x11ca1ecc0091006 0x29c1d088ff078a 0xf340308ab6814f)) (q (w 0x291c254838f072a 0x1fe402b8a2e80c3 0x52452e8a3d01ce 0x1d743d2865502c6) (w 0x11cc24780db01aa 0x135426c83a10f06 0x268c053806112fe 0x13e436e86d30cae))) (q (q (w 0x205430d880f0822 0x204421980dd07b2 0x248c2f185e11016 0x13d440988090ffe) (w 0x262e080091006 0x22030c10b141d 0x12b2004c813139a 0x802053c11907b6)) (q (w 0xf6c25743d98072 0xf3420044af8232 0x90c1c785988b83 0x145c01085730db2) (w 0x76c1d185428e6b 0x150c1dd853e8fff 0x177c3e381dc900f 0x202619487d083bb)))) (q (q (q (w 0x2b3a488c2db0bbd 0x253628b802107de 0xc7a4e6c95d0291 0x294e1108a3d8212) (w 0x12ac2e480e712f1 0xa041788932954f 0xf74008843a9563 0x1fa605a87e895cf)) (q (w 0x2af254bca970ff5 0x2a5a4dcc7831372 0x1cdc3c187fb02e2 0x2a5c4dc8196952f) (w 0x15dc40641978ff6 0x237c40585a711fe 0x10841e083b711c6 0xd5a471c035080e))) (q (q (w 0x174c58282f10502 0x26e630486070baa 0x65a54bc2170b31 0x2a5c2b5418d831a) (w 0x15fc2d141978ae6 0xe441d08b208aff 0xd740bb8a8c952f 0x1cdc46f8ad10d3a)) (q (w 0x1fec47184210e16 0x1cb40a64737806a 0x10a406d87a5161e 0x178c40583a108e6) (w 0x63434a88e512c6 0x203c39b850d02aa 0x204c35186211006 0x2bc401a8491102a))))) (q (q (q (q (w 0x63600488051246 0x204c46c83a114fd 0x1fe2351c0350922 0xf3402a8a4314fa) (w 0xacc4c6472d8e6a 0x1b143fc83230e6b 0x20341e985771486 0x1e9432a81610e5a)) (q (w 0x33c06d80dd0eba 0xe842398429086e 0x1a8c40185e31016 0x20544098621101e) (w 0x2bc401a84910ff6 0x12cc00488051246 0x244028625031a 0x2cc1ef84ac831b))) (q (q (w 0x10f6523843d0022 0x63232ac2b305cd 0x2600488050c3a 0x5220c6c9ab0801) (w 0x18cc38646a395ea 0x135c26983968e5b 0x15cc1fc8af88e6f 0x19bc10547f98ad6)) (q (w 0x2bfc2a8465b8cb6 0x201648685a68cdf 0x252c304480b8802 0x2036262833109fa) (w 0x203e260847709f1 0xd62471c58d072d 0x41c25549238656 0x29fe195835a9297)))) (q (q (q (w 0x181a533c3d514cd 0x10e42e548ed91da 0x2af61848564951b 0x2c7a568ca3309f9) (w 0xc72576c9a312c6 0x10445844aef8566 0x2bd61598a7295e3 0x145457cc6a10c59)) (q (w 0x2bfe12182228a2b 0x12b2581ca330b4d 0x3d40a74b058e6e 0x16c41e0890a9633) (w 0x2c6e1c884ea8b63 0x2c7e13f82810c65 0x2862590c2bd1261 0x195c4794a1987de))) (q (q (w 0x1cb639685d6964b 0x12c2594c11914f9 0x1b72596c439022e 0xadc19048f791ee) (w 0x28861f78a209663 0x252a599c2a30b8d 0xf144854b358872 0x28cc2d44b378a7a)) (q (w 0x2ce620d84ef1467 0xc3a59dc92f0639 0xa8c173496792ce 0x106c58184ee967b) (w 0x28ce51984fe9607 0x127a59fc4110b51 0x145c4854b4181de 0x177c0e085989687)))))) (q (q (q (q (q (w 0x2bc0d44b458c16 0x16bc1344b478062 0x23dc27f4b498ade 0x12cc30348f785e6) (w 0xfa422582c49697 0x4a409381e70466 0x100c23484fe8467 0xfa62628a90858b)) (q (w 0xc82042c2510109 0x14c0d5444b843a 0x12e44ab8a7e9523 0x2d3e01881aa969b) (w 0x18225a8c5170ae5 0xf4c2504b538662 0x2d5e110832096ab 0x5325acc6351421))) (q (q (w 0x1b40a64b5b80ea 0x2d7e11a860896bb 0x1b3a5b0c09d1261 0x95a5b1c48905e6) (w 0x195c0a64b658cea 0x2da6472814c96cf 0x3c607880f30c61 0x3ce176833306b1)) (q (w 0xccc1ac82c70c0d 0x9c413a862c858f 0xcac4a08a7e8c63 0x150c2b4826c9283) (w 0x13741cb4b6b83b2 0x12ec4044b6d89c2 0xc94175835896df 0x9c413a81b296e3)))) (q (q (q (w 0x2dd6166832096e7 0xbc43194b77863e 0x116c22885c496f3 0x2dee03d826a88a3) (w 0x2d325bec29304d1 0x11425a6c17d04f2 0x116450944518a2e 0x9ac4f3826c9427)) (q (w 0x2dfe149826a93cf 0x54a5c0c1cf0a7d 0x15925c1c1010306 0xfc41ee4b8587a6) (w 0x10025c3c5730ada 0xadc18e49a5934a 0x2540fb80289713 0x2940a04b8b8122))) (q (q (w 0xf2401140a5827a 0x2bea5c6c09903fe 0x180a57dc0210a2e 0x73c13345fb8bf6) (w 0xc7c058831a971f 0x2e4e07789d69723 0x1df25cac0eb0295 0x27bc5064b9782e6)) (q (w 0x28324f7c33113ae 0x11ca280c41b0a02 0xac0d64b99968e 0x8245044b9b815a) (w 0x11642554a099422 0x2b40d64b9d872e 0x2e860dd8226973f 0x2e8e136805313cd))))) (q (q (q (q (w 0x172a5d2c57d0c09 0xb442e54ba78866 0x2e725d4c4330b8a 0x2d6453f4b9d947e) (w 0xc7440e4b598506 0x9b25d5c3230656 0x1da25d6c1ab0352 0x82412a4baf82f6)) (q (w 0x15cc57f856a9763 0x2ece378856295ff 0x1d6a5dac3c50a81 0xe5a5dbc76701a6) (w 0x2a242d24bb98742 0x19b6336862c9513 0x159233ac67504a9 0x92c2cc4bbb879a))) (q (q (w 0xb40178542977b 0x2efe2a285a4805b 0x2f0608184d90959 0x2f0e06b80d1129d) (w 0x2cf25e2c0330a85 0x18e412a830b0392 0x35c5cf4b3d8cfe 0x2bc2e44bc785ce)) (q (w 0x2f2e12780129793 0x2e607680b9024d 0x3b62b683f10ae5 0xfc643e85eb117d) (w 0x2f3603780750e65 0x1d125e7c4150b51 0x269427f4bd1882a 0x59c39d49a58822)))) (q (q (q (w 0x12b25e9c8390f52 0x1e625eac3d50996 0x2f5e41487bd01d2 0x15b25ecc4c509f5) (w 0x10442004bdb8b16 0xc7a5efc6b917bb 0x2ef6076856d177a 0x23825f0c0750f51)) (q (w 0x15b41e68575100a 0x3a402c4110ae6 0x1cfa5f1c28b050a 0x1f2a5f2c28b050a) (w 0x2f9e4118013001e 0x99a5f4c1150641 0x4c00781ab0352 0x13457e4beb838e))) (q (q (w 0x2f9a57ec26904ce 0x2e4457e4be7802e 0x2fae00b8bea97db 0x1b425f6cbed063d) (w 0x5c3db800f0026 0x5c3e64bef8f6e 0x2fc641d800f0026 0x2fce2e3885b0f8d)) (q (w 0x2fd603f80810f99 0x9ac10880810355 0x1f325fbc28904ce 0xe9a5fcc10f0222) (w 0x145c2a14bfb900e 0x2ffe28b853e97fb 0x99a600c2d30635 0x10ea601c1f503de))))))))) (q (q (q (q (q (q (q (q (w 0x28fc1ef4c0588a6 0x280418f4c078962 0xb2c6004c09841e 0x7d40f782649803) (w 0x12e425d879e84cb 0x2b4656885a89817 0x1d52606c41109fd 0x1da2607c79d0912)) (q (w 0x1002608c8930912 0x1b942894c139346 0xf4c1ff4c158c66 0x30661e98400982f) (w 0x20403e807f0035 0x307620984fe9837 0x302c3c784c51129 0x54c027831e9817))) (q (q (w 0x2e6c18e4c1f8222 0x283a5cdcc1f02a6 0x8745c34c1f80a2 0x308610e8572970f) (w 0x13c256bc5cd15ad 0x273a611c38f0722 0x15dc3dd49cf9816 0x12240bc8b02984b)) (q (w 0xb40ec826a984f 0x107421083969853 0xf042d684269857 0xc413545ad87ee) (w 0x84c5ed4c2d8056 0xf6c08584ac985f 0x15b402b856a9863 0x9ac02782269867)))) (q (q (q (w 0x7bc0dd8c03186b 0x151c2d24c3783ea 0x19c1344c3984f6 0x46e02a811a9877) (w 0xe5a61ec3d30f61 0x43425544238846 0x7f41e28558987f 0x72c0d882a69883)) (q (w 0x27431786690d06 0x95c185830f003e 0x1a54481868904aa 0xc3a0d8c20906ae) (w 0x240c34482570082 0x8241ab81b10d2a 0x19a610485608363 0x23fa341c4b90f61))) (q (q (w 0x2fba621c3c50772 0x15cc57d82431506 0x1df2622c5170042 0x2ab4126824b027e) (w 0x311e3e185750b32 0xad436883a51311 0x3421d4c4980ae 0x10dc3684c4b874e)) (q (w 0xf546254c4d874a 0x10e43684c4f872e 0x313c1c783a3159e 0x31242e5885b189a) (w 0x1edc3d6856700ae 0xf6c3684acf8a2e 0x2a6a573cae70872 0xe8c57385c50c16))))) (q (q (q (q (w 0x15b43db83910742 0x2b9e28b8acf01da 0x2aa40dd8bdb0ab1 0x2b436883a503a6) (w 0x10c42e285dd0bb2 0xe5c42d856d07b6 0x1edc56780ed15ce 0x1e9a0e9c5170f5a)) (q (w 0x2fbc5ed8c470566 0xe5c42d87f50ada 0x145c3d687b701da 0x6ec5418598988f) (w 0x17142ee8463188e 0x1541d3842f0c52 0x74c3d883dd0016 0x15b40768ae7072e))) (q (q (w 0x1edc3d683cd159e 0x177462241d38a2e 0xe5421786290b8a 0x11c454d4acf8a2e) (w 0xe9c56783970b1a 0x843db87ad0016 0x2a6a573c51703a6 0x1eb46268acf11c6)) (q (w 0x74c01085170f6e 0x1eca0e9cae71312 0xe844c448e38c42 0x154c1cb41d383a6) (w 0xe3c57d4acf8b12 0x2b9e2ed8acf0ab2 0x2fbc15585c710b6 0x1eb402b82190042)))) (q (q (q (w 0x145c2a181f30f6e 0x88a622c1d311fe 0x2d415786d103b2 0x2b9a623c5c50b8e) (w 0x159c5f78c470bba 0x7cc3db87ad0486 0x74c47f85170a86 0x2d1c54d4ae7988a)) (q (w 0x70462385dd0bb6 0x145c2a187b70f5a 0x1b422edcc4503a6 0x2d605a85dd83b6) (w 0x311e2e3885b0bbd 0x176c3008c45016a 0x2d60e985170a86 0x17762a182b50bb9))) (q (q (w 0x2b9c3d68b270ab1 0x31142ee85cb0872 0x23fc28b854303e6 0x1c045e74ae783a6) (w 0x1ccc13e82551206 0xf24368802d0126 0x1ef42ac8ae70782 0x172c05a87c30c36)) (q (w 0x90410987a50bba 0x31142ed8bef047a 0x7cc0e485450406 0x74c47f85170a86) (w 0x163c3e28bee816b 0x74c47f854303e6 0x176e28b80b50ada 0x1ccc5e6827d13b5)))))) (q (q (q (q (q (w 0x15142ee89f50126 0x74c2a181c911fe 0x145c05a856d0aea 0x177c2e381d70f4a) (w 0x15641c883c10792 0x74c47f854303e6 0x93412381c10f7a 0x15b42ed80ed0b32)) (q (w 0x216a2edc517016a 0x2f6c5678bef0556 0x7cc3db87ad0bb6 0x15b40e988ff0a86) (w 0x2e7a05ac517016a 0x74e13582e700f6 0x1daa2edc3c10ab1 0x228223fc47b08fe))) (q (q (w 0x177623f877908fa 0x1e9643984890ecd 0x22024edc4890ead 0x232a573c5dd0f4a) (w 0xeec1d44b2787a6 0x13c1334c4588e6 0xb9c05682b89893 0xd2c1a48bee8573)) (q (w 0x24f610f893c989b 0x1efa624cc4904d5 0x17843dc8c4f816a 0x7cc1354c518bc6) (w 0x86c5cf4c5383f2 0x273a62ac31d063e 0x19ba62bc4b30956 0xe6e291836f0736)))) (q (q (q (w 0x199432f80050395 0x7942a886e70dd2 0x1dc4bb40058a46 0x30606081530056) (w 0x24ac399817d0f65 0x1b9e3808b3e8cdf 0x2562495c075029d 0x284a4acc32902ea)) (q (w 0xdf428e49778922 0x284e1bd8b468a3b 0x2f4a59fc0db1785 0x11fc3d2466f8cde) (w 0x1e961bc8a1888ff 0x1cfa50cc37b1441 0xdec38e473f802e 0x28862968ace8e3b))) (q (q (w 0x2a6a567c975148d 0xdcc34f4a9b9382 0xe6e1ce839a8d3f 0x2e721cec9750879) (w 0x15c1ee443d93d2 0x1cfa5a3c56b0ada 0x5ec5b1473f838e 0x165e121859696c7)) (q (w 0xe9a5cec82317cd 0x2a0647f85171502 0x1d4a5e1c95309f5 0x104c3984bd38826) (w 0xbec17b8bea97cf 0x5400c87cc98b3 0xfb61f683dc98b7 0x283262ec52d168d))))) (q (q (q (q (w 0x2fd262fc6d51302 0x8440db4bf581a2 0x316c15582b517e2 0x31860b7878698b7) (w 0x1562631c05315f9 0x26c2632c53f100e 0x235a633c5450732 0x54a634c8c50a8e)) (q (w 0x285a635c07f01fe 0xf4c3dd4a1780fe 0x15ac02b822298db 0x1ab42a84c6f8ada) (w 0x34406b8bac8d5b 0x31ce0198b9e98e3 0x31d62b680ed0b31 0x1b6a5d6c0171759))) (q (q (w 0xa145f18013002e 0x5c3874be38516 0x31de45b800f0026 0x4725fdcbfb0a85) (w 0xf4c0c64c798156 0x181a0a3c147031b 0xc7263dcb0f12c2 0x1f8418e4c7d8156)) (q (w 0x31fe19c81c11392 0x1462640c2b317e5 0x1954641cc4703a2 0x138450e4c858566) (w 0x322601980de990f 0x7b657a81ed0ca9 0x22a62cc52918b1 0x5c0d7408b8c7e)))) (q (q (q (w 0x18fe294800f0026 0x6a2645c2a90e7d 0x12fc4494c8d802e 0xe2c0cb4c8f8f3a) (w 0x17120cbc37d06f2 0x10cc54a4c918866 0x325608684ac9927 0x2842564c3db1591)) (q (w 0x322a4f2ca0d13ca 0x325e190831f0686 0xc6a64cc07b04d9 0x41418c4c9b8566) (w 0x327601886548633 0x26ca64fcb1f0d51 0x254c6064ca1809a 0xc840268a009947))) (q (q (w 0x33c3ab4a018636 0x31d4123856c994b 0x32a60fc8c64994f 0x3192655c1d705cd) (w 0x7445fd4cad83b6 0x1ee42f187c0995f 0xce45f781d11963 0x2b5c3034cb38676)) (q (w 0x178c3dc4ad7893e 0xbec65982e6996b 0x32ce19d833917de 0x1efc65bc5e10f81) (w 0x32ce65982b31973 0x1eea65dc11715f9 0x18fa65ec7bf016a 0xb9a65fcc011806))))))) (q (q (q (q (q (q (w 0x150c4dd81fd18e6 0xc72639c1d10a7e 0x2ae45354cc18682 0x14c02b8a0e9573) (w 0x119406c8bb69987 0x4c00b875a976f 0x33163b7800f0ede 0x5c009800f0e21)) (q (w 0x3c0d547119156 0x18fc6234cc7802e 0x1e3a665c2fb1993 0x52c48f8ccd81d2) (w 0x8245d98928999f 0x82407487969767 0x193c4b4830b061a 0x8244ff4cd1999e))) (q (q (w 0x333607a8ccc93ff 0x1cba3e5cc490f95 0x1dda0b9c17302de 0x17844504cd38bc2) (w 0x1df266bc89f19ab 0x224a66cc0ef01ea 0x58c3a24cdb8bc2 0x245c48f4cdd82be)) (q (w 0x178444f4cdf84ae 0x95c4ad840099c3 0x338e2f0882c92b7 0x2362672c5e10f35) (w 0x23621ddc3bb078a 0x31121dfc3b7077e 0x1e943fa88d90a72 0x27a450783bb072e)))) (q (q (q (w 0xeee21984ab147e 0x29c429cc075120d 0x311603a84048f4b 0x12a246ec8dd0b49) (w 0x330c1ed856f0c22 0xabc35f4ce78866 0xc842b48a40855f 0x15a608b8b2d0872)) (q (w 0x332c35fc2171935 0x1eca596c35f05ee 0x9ec1ad4ce980ea 0x15b42d78ca699d7) (w 0xc34021820a99db 0x2e7c5e440438616 0xfee1fd85988417 0x2f2629a81e50aa1))) (q (q (w 0x13a2677c0751389 0x33c609d813700ca 0x33ce13c806b1379 0xa9c2eb86850e19) (w 0x1145e542c18582 0x237c42045d7809e 0x2a3c49946859416 0x282e0fa829c8e1b)) (q (w 0x1ee2547c5770cd1 0x99a5e5c77102c2 0x2a6a67ac31b05be 0x33de1be837b071a) (w 0x33e619d82151935 0x31ee19b84bf18f5 0x2df267dc2b30b91 0x70450f4cfd80fa))))) (q (q (q (q (w 0x33fe4b384a0943f 0x178c19282ed0361 0x91c04a4d018bc2 0x7246324d03849a) (w 0x80c11182550376 0x844ce80571a0b 0x23da683c2510a2e 0x1d9c439888115ce)) (q (w 0x3d4035814a91ef 0x21f461c88349a13 0x21ea61cc6210c4a 0x143c101855d0ae6) (w 0x1dc59f455d879a 0x175428a4d0b94de 0x182411a85158b9e 0x130435342358c0e))) (q (q (w 0x343e1798b1c9a1b 0x253a51ac3331469 0x1f448c815301fe 0x1ebc3a0878d018e) (w 0x5540b4817d02ea 0x2e6a063c17b0ece 0x105c2bf4d118202 0x21c4685878c8aff)) (q (w 0x1e32685c4b9098a 0x5a40ba87af1a22 0xd5c1ae832302aa 0x26345094d119096) (w 0x29ac1598a410c1e 0x302689c2e90caa 0x295a060c78d0202 0x14c448e4d1580a6)))) (q (q (q (w 0x34662088a109a2f 0x13043544d1b8e02 0x17345994d1d8986 0x8ac1018c749667) (w 0x2e7a021c0430616 0xb9c0668c75043e 0x18cc0eb87670456 0x2ac417482f305da)) (q (w 0x212c3e988751266 0x21ec30088790a1e 0x21f468b85110dca 0x341268fc8810c42) (w 0x3416310856d1866 0x174c2a683e70d4d 0x181430485a50b4e 0x26044e58d050aea))) (q (q (w 0x1a5434b86991206 0x348e1ed85729a43 0xa8c692cbf305cd 0x143c400804303ae) (w 0x1b94338887b10f2 0x3482021cd170a22 0x1a54344804304a2 0x21e428788751092)) (q (w 0x1444371887b0c02 0x2204310887d1a2e 0x2cf43954671903a 0x16041028d278c0a) (w 0xbb42f986331002 0x24cc5588d1f05d2 0x21d440e832b0ce2 0x345c28886e50fa6)))))) (q (q (q (q (q (w 0x178443f862110fa 0x88452b46719102 0x290432a8c471426 0x347e6408a6b0566) (w 0x22042f0887f0ce2 0x19c643d86010a1e 0x3432542c4851509 0xaac3ea4d0d8986)) (q (w 0x34ae2ba8c329a53 0x150c135802f17f5 0x189c4a281d70b66 0x345c43c850f1002) (w 0x27cc1854d2d8c02 0x1a2428785bf0b72 0x16e634b89810d2a 0x2f6c28a81df0fa9))) (q (q (w 0xaac1858203040a 0x21d42e685c70546 0x145643d850f0fa6 0x30cc2c1822b0445) (w 0x181c2ba83eb0ada 0x189c2cd85150c0a 0x9442dc887f1102 0x1a5c34489811a5a)) (q (w 0x21ec300850f0d2a 0x345c28886ab0df2 0x3243d74515903a 0x34be0b489f38ece) (w 0x145453f8d3182f6 0x21cc1a9881d0656 0x3043a045158ce2 0x5f40ba87670f5e)))) (q (q (q (w 0x3060aa817b02d2 0x22042f08d1f10fd 0x180428785150ce3 0x2a14686451590f6) (w 0x34b431080429a67 0x21fc34a86890c02 0x160a021c87b0b72 0x220411a89370986)) (q (w 0x18c443e862110e6 0x10c13d827504e2 0xd4c3e988750656 0x144435586f90d42) (w 0x1a5c4c085151a2e 0x253c15a8d248087 0x150c624826b005e 0x345c43c850f03ae))) (q (q (w 0x21cc6878d2e846b 0x18c443e80f30c42 0x21fc11a880104f6 0xcac02188810bc2) (w 0x14541378671103a 0x21d443d85110d42 0x180468b850f0fa6 0x144637185128087)) (q (w 0x14562e785d51829 0x31941338c491741 0xd641748caa8b73 0x312463940c7818e) (w 0x253a355c1d718ca 0x1be60eb8c2d1892 0x1aac4a281d71951 0x14f41db8aa88d57))))) (q (q (q (q (w 0x95c00f81ca9743 0x15545c0401f84aa 0x31940fc85b89703 0x143c2dcc94503ae) (w 0x10c2ad8d1710f2 0xba42f98d269953 0x82444085e10362 0xcac654880104f6)) (q (w 0x345c3e98849103a 0x32a6021887d0aee 0x349634c89cb1a31 0x345c43c850f0d55) (w 0x311c16d898c8d57 0x327415987e9129e 0x349e5358a411902 0x1aac44085e110fe))) (q (q (w 0x156c300850f1952 0x16cc11a4ca98086 0x345c43c850f128a 0x18cc3958ba49a5b) (w 0xba42f982f1167a 0xcac2f08d010362 0x5546854ba58412 0x1a5439083590c0e)) (q (w 0xc2c4a186890f5e 0x17543a08c470546 0x18c413c82bb05da 0x21241958209174a) (w 0x10c28787d310ea 0x1a84372862110e6 0x34b44008d170a26 0x32a444085e110fe)))) (q (q (q (w 0x349c40e46318c02 0x178443f8d2d0c62 0x10c2ad8ca91102 0x1aaa021c50f0c02) (w 0x77c63246318c36 0x17f2355c1c90d43 0xe6440249438822 0x74400f85430406)) (q (w 0x171c15587d503be 0x240c683858f0c16 0x187443988790a1e 0x18c4400827b10fe) (w 0x1b94335861b10fa 0x220c44085e10a26 0x2de2402cd170086 0xd6c48a8327064a))) (q (q (w 0x1aac00f4b7984f6 0x201443d820904aa 0x20745bc86951206 0x21e428787d310ea) (w 0x21f4318880104f6 0x144c372866b0c36 0x22046988d170bc2 0x10c441861d10e6)) (q (w 0x7c0ed86a08d57 0x2cc101894f1206 0xc7418d898d0d2a 0x2904159835d0c1e) (w 0x34c43558d1314d6 0x2004372827b0cd6 0x1784318887f0a26 0x186c439887d1102)))))))) (q (q (q (q (q (q (q (w 0x143c02188830c3a 0x13e2021cd1710f2 0x18c668685fb8bf6 0x15145cf8d2b0b49) (w 0x150c29f82e70066 0x1aae03a87ae8d43 0x2002402c055129d 0x31d411a8203003e)) (q (w 0x31940dd81df03f2 0x187c43c850f0a7e 0x1b94335887f0c46 0x20d444085e10a26) (w 0x311a5d2cd170086 0x31d4654c1c105ca 0x75c40082550406 0x21e42878ba50392))) (q (q (w 0x21fc311861f1a2e 0x10c41a88810bc2 0x31940fe86a0974b 0x174c2ff46a18a7e) (w 0x15fc20c86a70902 0x167430144818b52 0x17d42f78d0d09f2 0x254c38084810a9a)) (q (w 0x19f448189810e32 0x21245d286770cf2 0x220c312887310ea 0x1b8c311887d0c3e) (w 0x20d444085e10a26 0x7a240cd170086 0x8d440e88010412 0x77c0fc81fd190a)))) (q (q (q (w 0x143c29f8c65037a 0x21fc311861f10f2 0x178428986e50cd6 0x345c02188351102) (w 0x11542ef459d90f6 0x20745358a411392 0x200412a82030412 0x143c2ce81c903ae)) (q (w 0x21fc30f8d1710f2 0x10c41a88810bc2 0x3434301445590f6 0x28442d284190bde) (w 0x19dc48189810e02 0x212443d857708aa 0x220c312887310ea 0x1b8c311887d0c3e))) (q (q (w 0x20d444085e10a26 0x1b9a22acd170086 0x2e9424089030bee 0x21f4312887308aa) (w 0x10c41a88810c46 0x6ec656894e88ab 0x15741298bdc8903 0xacc40e832d0616)) (q (w 0x18cc15d8c470546 0x1b94400827704e6 0x178443f8513046a 0x345c28787d310ea) (w 0x187c441862510e6 0x20d4440862310fa 0x1a2422a826f0086 0x121468642539346))))) (q (q (q (q (w 0xcb42cf86070bfe 0x311c159881d126e 0x9cc28a86330576 0x1b8c372880104ee) (w 0x178443f8513046a 0x143c3e988751092 0x220c31288731a2e 0x2204311887d0c3e)) (q (w 0x11541378043106a 0xcb612987210e2e 0x28aa242caf110e5 0x21ec1b5856d1866) (w 0x1d9c2ba8577032a 0xb0c1778c470c0a 0x9f431987410576 0x8d4372880104e6))) (q (q (w 0x17842f9887f0a26 0x1c8419682e903ce 0x220422a826f04a6 0x187c311888310fa) (w 0x1f4c43a8043106a 0x2802021cd170a1e 0xbc5cf42358436 0x7f46298c4905ce)) (q (w 0x75c2a18c6503f2 0x212c48e8253928a 0xd6a196c59b05df 0x174c56544559a4a) (w 0x181449b85a5040e 0x26044e585610c76 0x1a5434b869913aa 0x15dc19589330e1a)))) (q (q (q (w 0x278c59f86aa8abb 0x14fc43c459d8656 0x14d60e485450a6a 0x6ca224c44909f5) (w 0x260418389371a42 0x1a644e589390d2e 0x2ef45c888048b3f 0x8ac125859f103a)) (q (w 0x80c2b9856d18ea 0x1a840e481db04aa 0x1a644e58c3910f2 0x212c3e988751092) (w 0x220430088010b36 0x17dc2f98a888b3f 0x15d42cf83570ba7 0x247444088011a0a))) (q (q (w 0x1804338881d0656 0xc2c04d82a68b3f 0x18b4101894f0d02 0x15d42c0856d1866) (w 0xbb42fb81db0b4a 0x1c041ab8ab10d42 0x19dc48189690d2a 0x19c440e832b0b3e)) (q (w 0x2204313891d0bc2 0x166c42587d310ea 0x21ec300832d106a 0xa9e1018c9a8137) (w 0x29ac1598a57188d 0x2a3c2b0881d0406 0xbb62bb86010086 0x95419182a71039)))))) (q (q (q (q (q (w 0x17dc29a86050aba 0x1c0439085a50bde 0xbb437b89d50cfe 0x212444085e110fe) (w 0x20d402187d310ea 0x26c2bb832d1002 0xa9e2ba8a6c8137 0x250a176c807072d)) (q (w 0x23cc4f945359a62 0x10c41ae887105e6 0x201c38583970d3a 0xaac3ea81d10d42) (w 0x163c30585c70b8a 0x21dc40e8d070b1a 0x34c448e859b1096 0x178443f861d10e6))) (q (q (w 0x160648188e51102 0x263435f8c730fa9 0xabc53582b30c1e 0x17dc37e88dc855f) (w 0xd745bc8417064e 0x1a5438085fd06b6 0x21fc157881d0b02 0x21ec48e85e11a62)) (q (w 0x200441a87d310ea 0x220430e8873065a 0x7a157c09b1106 0x77c00fc62d0cca) (w 0x9542bd81c918ca 0x166c10486691a02 0x105e2f189d51206 0xc6c4c684810449)))) (q (q (q (w 0x2904159860f0fd2 0x21fc20b881d14d6 0x21d4424891d0bc2 0x20042cd80430fa6) (w 0xcb441a855b1102 0xabe157809b1106 0xcb630e853510e5 0x26c44182af1102)) (q (w 0x4343c6409b906a 0x2202157c3371756 0x247220bc87f0bc2 0x21ec240c4170a2e) (w 0x30c0d745358136 0xc8c174898d193a 0x22022bdc35b1a22 0x260449986050be6))) (q (q (w 0x284438587030d3a 0x13fa2c0c5770656 0x272c4a985a90bea 0x28ca2cfc6990d36) (w 0x167c1ae85f70bf2 0x187443988811a62 0x15722c0c5811106 0x157619585770ba6)) (q (w 0x1f4c43a88491102 0x104443945d38086 0x16042e988830c3a 0x2ad41ab4581903a) (w 0x1c2c381869d1302 0x18144af83568ba7 0x174c2d285ef0bee 0x80c4408c9b0646))))) (q (q (q (q (w 0x147402185770ac2 0x167c2bd45d38ab6 0x21cc060888111ee 0x80c5dd40c18566) (w 0x21cc20880c08af7 0x16042e988830c3a 0x275429a855b0a3a 0x6ca060c09b106a)) (q (w 0xccc19a88710326 0x180c30282af07ce 0x17bc2a7854d0566 0x28442ae85a5103a) (w 0x1f4c43a88490aee 0xcb444141938086 0x156c28e88810326 0x30438087210a6a))) (q (q (w 0x54a04dc8350136 0x15d458940c180fa 0x9ac03d894e8327 0xfac2c2432d9892) (w 0x14d610f826887cf 0x2cd43c6454f93ea 0x12cc25c84c510e2 0x247424082528abb)) (q (w 0x20042cd884b10f6 0x160641a809b04f6 0x253a2c2c0791385 0x17fe19685d383b2) (w 0x9ec400859b0b71 0x16042ad88350136 0x74a2dcc91d060e 0x1e44be41d39892)))) (q (q (q (w 0x18ee0618a1e8c5b 0x312419681d3044e 0xcb642581d704ce 0x1462332c1d703a5) (w 0x9bc18385b9065a 0xa0c3a0827b1002 0x16042ad88350136 0xc74082878c865b)) (q (w 0x1f1a2dcc323066e 0x249c30783a70722 0x2ac16b8305063a 0xadc332820b0186) (w 0x147428c85ff001a 0xcb440e858505de 0x20043a085810ab6 0x26c137827b0506))) (q (q (w 0x26e2cd884b106a 0x346a177c4b909f9 0x99c101856113aa 0xb9a196c5770086) (w 0xd9414582851a52 0x21fc240887b065a 0x24742f081d704a6 0x1894439859b1096)) (q (w 0x26c440861f1106 0x16066338402865b 0x1adc380841115e2 0x15dc2b086f513aa) (w 0x1204101806710f6 0x75c129826704d6 0x21cc2cd80431096 0x26c30f88830c4a))))))) (q (q (q (q (q (q (w 0xcb648e832d04de 0x6142d883c9012d 0xe643d7853d1216 0x2f74470806700ea) (w 0x1894439859b10ee 0x2834262878c8b63 0x311a2ffc323067a 0x253c11182b50382)) (q (w 0xa9c332c99d1866 0x166c42586a103b6 0x150c0198bfa854f 0xf3467685b08cd7) (w 0x1bc10187410ae6 0x19ac0e4825904aa 0x1c2c380867f1346 0x20043128873054e))) (q (q (w 0x178443f891d065a 0x187c24086711102 0x55404c42a78136 0x16641e6824d14ea) (w 0xe3c1db83bd15f6 0x17d447f8a810732 0x156455443bd8a8a 0xf3457d838f0cf3)) (q (w 0x29ec38089a30b62 0x7443328575077a 0x1d04335841103b6 0x19c4153826f04fa) (w 0x187c2cd884b0902 0xcb4400862510e6 0x22042f0887f123a 0x343454c42a78136)))) (q (q (q (w 0x168c2bf84190d4e 0x18c21dec7210e02 0x1c841de85a10a9a 0x189468c8872877b) (w 0x187c44182a710f6 0x17fc64d44198136 0x2a3c2b0881d0406 0x1c0438189d51302)) (q (w 0x15dc31288730086 0x6ca2a6c61f1106 0x254c39083bd126e 0x15dc54786f513aa) (w 0x189424243bd84e6 0x21ec2a6861f1106 0x2ac4a744859002 0xd7c019831d131a))) (q (q (w 0x15fe15986550a82 0x15742b089df0c05 0x33e464d894f0406 0x76c0e887d50676) (w 0x12142a285ef0afe 0xef440e82b318fe 0x15dc2a689390832 0x178443f82a710f6)) (q (w 0x22041968801123a 0x189430f88731106 0x1f4c43a88490136 0xe8c1cb409b8086) (w 0x253c220802d16d6 0x181c25c855d10e2 0xa8c42d85c70b9a 0x15ac61982030616))))) (q (q (q (q (w 0x21cc4258877133a 0x188c41a832b0c42 0x26c43e861b1106 0x14fc2ae85d2805b) (w 0x16bc2d586090a9e 0x1884439802d0aea 0x220c31188350656 0x260404d887d0c36)) (q (w 0x145c34a86970d12 0xa9e07f8a2c805b 0x212c49785b9129d 0x188c41a861b1106) (w 0x24042f88606865b 0x253c5ed80128747 0xc2c3ff8203195e 0x10c415182ab072e))) (q (q (w 0x212c43b8aa70b8e 0x12cc34a8689123a 0x11042f0887f0aba 0x26041d184b910e2) (w 0x19c440e8a7f0d2e 0x188c41a88811a62 0x186c441862110e6 0x106604d887d0902)) (q (w 0x160c61982050b39 0x10642e686050aea 0xe8c2618d0d0df6 0x26044a98801150a) (w 0x29fc34b869b005a 0x247444188751092 0x20d431088731a62 0x22042f0887f0c46)))) (q (q (q (w 0x21ec2408671103a 0x81604d887d0c36 0xeac20cc5ab1551 0x2dcc1018d0d0ada) (w 0x254c400830b09f6 0x1a5434d802d0d12 0x17c42e383590546 0x21242e685f30baa)) (q (w 0x220c42587d310ea 0x18844398d31123a 0x178443f8623106a 0x1204338881d1102) (w 0x26c43e861b10f6 0xaac0634485840a 0x30bc5c0802d0faa 0x188c41a862110e6))) (q (q (w 0x22042f0887f123a 0x186c2408671103a 0x2f0a016c09b10fa 0x181c47687290bf2) (w 0x18145428b00818f 0x1a5c34d898112a6 0xeac20c86648a9b 0x1d9c5b98d0d019a)) (q (w 0x13042a68d0f01e6 0x200413880c70986 0x19c41028485005a 0x21d4424887b0902) (w 0x186c441884b0fa6 0x18844398d31123a 0x178443f8623106a 0xb604d887d1102)))))) (q (q (q (q (w 0x19c3d780f10295 0x253c4f3801d0102 0x21cc69887d31092 0x207431188350c42) (w 0x26c43e891d03ae 0xe6420983fe803b 0x12b42a08741079a 0x312408585b30526)) (q (w 0x75c5428d1d003a 0x34c448e88751092 0x12cc2ad8623106a 0x22042f0887f0aba) (w 0x13143c684b910e2 0x186c441862110e6 0x2d8200ec09b10fa 0x15f44a0830b05e2))) (q (q (w 0x19a468082090362 0x212440e801d1002 0x178c02187d310ea 0x1a24472802d0bc2) (w 0x254c34a89d51346 0x1a5c4c083a30d36 0x20d44408d3106b6 0x21cc30d88830c46)) (q (w 0x7604d887d0c42 0x434190857b0959 0x21c43c6801d0566 0xe8c25984b9098a) (w 0x1a5434b89d51302 0x186c441804306b6 0x20d431088731a62 0x22042f0887f0c46)))) (w 0x76016809b10fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,1425454),(7,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,117653516025904),(15,50180425894263872336332128754988285986),(16,1094504467595583690),(17,515043509127709532471063355532),(19,109962371203209),(20,109412682498185),(22,117654858416188),(26,1094498417932353582),(33,14362107990),(48,8966104026352293486731),(66,648596970684858415),(69,111526358554691710335696904),(77,14362222678),(81,66498742218954119836795020),(82,8117414157133615882380),(83,1058466873409495179),(90,1094503917570736158),(92,703177750965524787600633831443),(96,788217906391629969),(99,309521584107469936103684276256),(118,129207784546474),(120,123615100291544634567647238),(121,11806479223652350337056),(141,7490215850328657715346),(143,981886983952629915),(144,878304192523108507),(163,32342123342418310018056206),(185,684626314707345437),(198,1292591923034980366),(201,1094503917570334763),(203,1135039063264878779),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,155186539809360769894013406616960666820642),(217,14905419600110310195234),(218,873791246241448070),(219,873793445264703622),(220,873797843311214726),(227,107214464712872),(229,1324114368224616454),(233,7158165459699510853777),(238,9298262521516385517742),(246,8966153550553823977646),(261,9003105589342206247046),(262,10994736881380184383498),(273,837765199746654346),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(281,212523165492200682788326650029407069528578917757329434),(282,842270998598623371),(285,126034501461787381667807244),(297,1080990919330119855),(306,833262149740863630),(339,720663362090967179),(343,542282421638229936092956074045),(348,1089973376754548902),(352,4427745561524495081490),(354,106397794988025603334340622),(355,114859759342597481028821024),(374,69823878815972524104892582),(375,12987070831177367158816),(378,4427475311459307946008),(392,11584965138294637936671),(395,1288047087694594065),(396,6936818042713054355603),(406,601711704769375307562052403261),(450,2515266406971510306941989988876316),(451,14794739153262386675778),(461,36271648796553706417479720),(462,73148646153823890047664332),(463,12027736550504451858438),(467,117661167575174),(468,8486475169637500256450),(477,8966167083895043580058),(478,11419330890557600452357785333550205835935274565666),(479,1094495120404390089),(492,70124486732194071539032209),(494,119860459298954),(495,128656552321162),(496,128657491845258),(499,2515288693821595332952751874785324),(500,37782510927659966457446429),(502,119860794843274),(504,131956832125040),(509,1135039063398908045),(523,16242098262),(529,72846193301957052991029393),(533,12470512451469814947858),(541,981902380739747986),(542,8412701705241055789210),(543,1089990970819895442),(544,1085496717980950733),(548,12987034802380415344672),(549,1058448728716075162),(552,1094503917571219669),(554,309519165923789298674820317216),(575,1008923974476701785),(583,8412692696941886718105),(599,8670960626972128403595),(611,68915893012521213693763723),(621,9335079445721964413122),(630,1135030266232520860),(631,12987016787981636993041),(640,2535581007247682056356711945732113),(648,222109000056931),(649,194621209362531),(650,2535600817310809674953263623241762),(652,15705358563),(653,16242229475),(654,16242262243),(666,1058442681200525451),(668,194066956681247),(680,13282196222757367775272),(684,131957033337000),(686,73450139410150141262012502),(692,8966176086144348209299),(696,8707921672961913077899),(704,12323465468966217580558),(706,842269899086766219),(713,1135039063399416012),(714,1135039063399415980),(715,1080994218401956011),(716,1135039063399170220),(719,97020761645099918557577248),(726,130307766091985),(736,183632065593358),(747,584376614251204040031361687691),(749,131957033410728),(750,123155503587415),(751,138554908508340),(758,1837534626316075094),(765,7708187196958688130282974519984208),(766,1020099166546597742856454406176),(779,9039899997201130422428),(788,1139544311555875029),(789,14647012050793696149510),(790,792729753295659147),(791,14942159955973048975366),(793,15089887040847405711394),(794,3023169),(795,3514655),(796,3547451),(797,105565532823699),(798,3318029),(799,124806650757288),(801,3449113),(802,3514649),(805,3416349),(806,3023135),(810,133603213639846),(811,3547423),(812,14499591230488700059682),(813,2150183021712667094620374800023562),(814,14794739135668052885538),(815,14499591248083033849922),(816,1801505829297111126),(817,788217906391629963),(820,13355929156955920621615),(822,11031603344631304355874),(823,1008911880251637793),(825,1819520227806593110),(826,1445681871819456550),(828,72544072590570981248483496),(829,3481903),(831,3547439),(833,8043492053604476100638),(834,8855301942176215605295),(835,15034138720),(836,3383611),(837,2580783),(840,1711498158918041660),(841,80273610948675),(846,3547457),(847,282280555275775397087943393298),(849,3394610782210772688922),(850,3187015),(851,14942313105852063088706),(852,15052993570294320398402),(854,2434149150677748454006948261855266),(855,1040450275608510665),(856,1418702609883824188),(858,3481935),(859,3514703),(861,1080959577744744497),(863,1094503914685292717),(864,2892119),(866,37782916774058281973399612),(867,2842911),(869,3514715),(871,29319845722916825407619104),(872,711649014735487006),(876,8966185102140568354862),(877,1035908187906162790),(879,1089951383434608754),(880,1080944184179867760),(887,2974017),(888,2973999),(889,32342381650910976496189482),(892,8523359629142838624342),(895,702641815480746012),(898,1053937981860438159),(899,3948044635120968810538),(903,80273610948728),(904,1053941280395296874),(905,125903880405126),(906,16443482301),(909,1292566082363998234),(910,69823509818040105039192202),(911,11585118278274758623261),(913,129758143275051),(914,1418702609883955260),(918,2434178864865468816020628893401122),(922,133603280773259),(923,8412710713539151020189),(927,1026919683100868776),(941,684627416971264024),(960,1558304301049856026),(977,11806208973589243494429),(978,4169401060402902859807),(994,139104530219189),(995,138554908508345),(997,56221544654215406439940154),(998,864771402066083904),(999,3948017612971300880415),(1000,29319845722916825407553565),(1002,963869287847886934),(1004,981864992377716826),(1006,1008886590141939808),(1008,1053937981860438171),(1010,8633918497494601515146),(1012,1053958323832209555),(1014,34156139261156903793066016),(1016,32342160285446053338234897),(1018,133605831188693),(1019,1135006073687965820),(1020,9298240006267967611082),(1023,127008761258119),(1027,127008761258150),(1028,29319845722916825340444701),(1029,4169450593403546238990),(1030,37782916796570231252451357),(1031,12987070831177098764368),(1063,707150362641645626),(1069,133605831123122),(1071,2951812335760220307470),(1096,1058470721632542810),(1132,1094495120471548102),(1133,8264925050529462878257),(1135,864786795631353905),(1136,1504264404458881094),(1137,132501755133982),(1138,3383583),(1139,2629919),(1140,176473763995674),(1141,1035951069798907993),(1143,1292568831210160160),(1144,1080987066072694873),(1145,1288079525166710815),(1146,86446239720618523519361089),(1148,1292568830941724704),(1149,8264979067335235330075),(1150,1008925627771396248),(1151,1094503917638443206),(1153,3383599),(1154,2892063),(1155,194065950040078),(1156,8855473062466563088465),(1157,8855477612254001168582),(1158,3023183),(1159,1058448728514674830),(1160,138554908508349),(1161,3023151),(1162,11806425149669892284448),(1163,2482463),(1164,87971601735822),(1165,15436791929),(1166,1884374),(1167,10551947470165694996494),(1168,86441775180659589822799886),(1169,11806479192865622130720),(1170,990912328101912715),(1172,11142315338119512449038),(1173,157233317142554),(1174,1044962120431952007),(1175,8965991420966902775942),(1176,34458075442046894512341010),(1177,11806479192865622130736),(1178,1103501219409182857),(1179,14020088512500382261301),(1180,13577348635934796931113),(1181,1062978716085379211),(1182,1062978716488294539),(1183,1288082821822488590),(1186,127558852821167),(1187,176473763995662),(1188,2398346971950310744078),(1189,990912328638898323),(1190,73450951463264434129682626),(1191,963850593868234838),(1192,76168193357941247314985006),(1193,3514721),(1194,2892097),(1195,1445708812874547232),(1196,29319845686888028321480733),(1197,2951812344557387202574),(1198,1292586425543950368),(1200,3121499),(1201,3383643),(1202,2892123),(1203,1562782060006162458),(1204,3416379),(1205,2580767),(1206,1134987379708313724),(1207,2028448957264014187371642338213922),(1208,1445681871819423758),(1209,3121455),(1210,14765744323),(1211,68917073748282960992985282),(1212,1414228693312036890),(1213,16913186940),(1215,9335079443522806939842),(1216,3416445),(1217,14315123807345938333762),(1218,14362820666),(1219,10603913246),(1220,14362591262),(1221,16309330098),(1222,103366643826827),(1223,842270997591875723),(1224,1589797059895279630),(1225,1058448728581857446),(1226,1062978718233223343),(1227,16241918016),(1228,133055269830720),(1229,29319808829436924258418719),(1230,1094504467595583658),(1231,19647258394225192422604814),(1232,127005405601934),(1233,3383631),(1234,4169401058205691543566),(1235,3416411),(1236,1094503917571162290),(1237,2744607),(1238,1085494517078286505),(1239,1876182),(1240,127558852591791),(1241,127005338452110),(1242,1134992872366907451),(1243,8486340029205837258813),(1244,4237577169922119083631047376055497164277121058),(1245,15503745190),(1246,2398328957551801262094),(1247,8265123215508995563547),(1248,16309330130),(1250,1771099121151472033806),(1251,8486340030308973068315),(1253,3481969),(1254,3579082725447983947802),(1255,1135030266030686301),(1256,129206173802669),(1257,1135039063399211180),(1258,3383659),(1259,94905289007684416478355482),(1260,19647110820272602746191886),(1261,5829855740962542395422),(1262,6494024117452704669832),(1263,3121515),(1264,102816753819802),(1265,19647258394225192691040270),(1266,37783101309053563100954672),(1267,8633913992245169733770),(1268,14698438810),(1269,9298167940976341516444),(1270,837765196256469035),(1271,309519165923766777377276010522),(1272,129207784136843),(1274,129207784038539),(1275,1139543212648317098),(1276,94018982895755),(1277,76472970792326687528386754),(1278,3481963),(1279,32644945066126123295170586),(1281,96218677321870),(1282,13355929156954310008879),(1283,3416427),(1284,309519165923712734181814820878),(1285,8855301948225745174700),(1286,14020088508102268911676),(1287,1094495120404332698),(1288,13577366650333239574576),(1289,14161338506),(1290,7084252354570109820987),(1291,792729752423358603),(1292,1026942225236975816),(1293,2730433392477196206094),(1294,8412728726839155589314),(1295,105565532823704),(1296,72846525446946367144100034),(1297,8412728729038447247554),(1298,1013431422864801934),(1299,1058442130840731787),(1300,34156139261147557071765518),(1302,720663361889640587),(1303,133603213525146),(1304,1013397337668722827),(1305,34155991763778153507848224),(1306,123617277192009961460531234),(1307,1094498968963555482),(1308,1292586425544015904),(1309,3579082729846030458906),(1310,846779545692643467),(1311,120410617782426),(1312,133605831098555),(1313,3394610777814538125343),(1314,1292566082363932698),(1315,8634067138824709439682),(1316,11806479192865420607517),(1317,986391685037965471),(1318,4169401060405654667278),(1319,13356005721448725102666),(1320,12765628834750780399645),(1321,1058449279075721355),(1322,571997214079711165617330774162),(1323,134702725243050),(1324,1292586425275514912),(1325,29319698112917294823981070),(1326,1288061931168718877),(1327,12765709902292852490266),(1328,1013413832088191132),(1329,1562802403186245664),(1330,29319845736440270149648410),(1331,1139539913509396685),(1332,13577348635934797078569),(1333,134156727894203),(1334,1657386792527863856),(1335,986376289995956366),(1336,1585329197751697440),(1337,1035929081311772840),(1338,3579064711052293357600),(1339,1058442130840871051),(1340,3579064711049474465818),(1341,1657386792527921249),(1342,1094503914617913483),(1343,11806479192865622065184),(1344,8966176093294126874824),(1345,132506655146153),(1346,1585333595798052896),(1347,12987052816778924392473),(1349,1058469622188753101),(1350,1094498968963268755),(1351,109412398870107956040917039),(1352,873792346357121158),(1353,914318695958003851),(1354,118761685926023),(1355,8929264583050610270409),(1357,1135040711928479954),(1358,76171292811814382176207058),(1359,1562802403186180128),(1360,127558852821161),(1361,106114818842790),(1362,12765561280205473407007),(1363,777500098112323837167787278395),(1365,1008925627972747464),(1366,4612172457219889520669),(1367,1040455773166657702),(1369,1657452763561164880),(1370,14020088512500382269497),(1371,8265109735504090824902),(1372,8966135536155113177242),(1373,133604756594787),(1374,109411734719749163661615131),(1375,15235014794),(1376,1508759207657734176),(1377,3579082725450802528270),(1378,29319845686892974311727121),(1379,436899746356125713),(1380,1058466323049701515),(1382,69521536631065378811347138),(1383,1053963273782313164),(1384,34155991763780352531103776),(1385,74055192922060975312011458),(1386,12765709907790410276893),(1387,7708172377343631389729685710012442),(1388,134156726722611),(1389,227051298873370),(1390,2398346976348357255194),(1391,37782289463144991978422303),(1392,1657386792527462417),(1393,2951812335760220307473),(1394,4169297444625050714129),(1395,123159664853081),(1396,4169297444074959347729),(1397,4612194984015260246045),(1398,1022603762376592208827599511626),(1399,133603280773274),(1400,13577366650333239771233),(1401,37783101309053563839332412),(1402,8966153550553823953064),(1403,1292568831210225696),(1404,13097638680886774136866),(1405,76171292834334579537576138),(1406,7158129430352400441490),(1407,8670987639222433071242),(1409,34156139337730741036646417),(1410,68916852301775236653883546),(1411,1878069771875745852),(1412,13577366650333239771216),(1413,120960976511003),(1414,34155991687204313848217632),(1415,12765709898993713274909),(1416,100957333674372041076719688),(1418,98832305488410670100766730),(1419,9335079443521531822237),(1420,1288079525166702606),(1421,8265136760399987286172),(1422,11806353092076122865689),(1423,123616834470152191827386402),(1424,34458075464564892649193490),(1425,1085494518957662409),(1426,1950108670390173727),(1427,1135035757280059467),(1428,1094503916765667467),(1429,8966203116541158547657),(1430,76171292811793488703594674),(1431,127008761372807),(1432,1094477525197996179),(1433,133605830336563),(1434,1094495670428213395),(1435,8855477612254001307846),(1436,34155991763778151360233489),(1437,73449401725068866288173190),(1438,130873008645351149733797930),(1439,10671439958),(1440,12765561280206010277917),(1441,73451099037217024275710150),(1442,1103513866007642316),(1443,1062978719844090060),(1444,8892389100502855794830),(1445,1711489362825216060),(1446,309514329630138468605683425297),(1447,873792347162427530),(1448,1094503917571096746),(1449,14020088505352482938909),(1450,1558304301117038618),(1451,1058448728715903115),(1452,309519165923712737481087778833),(1453,157233317150751),(1454,157232310509585),(1455,14020088496554242351149),(1457,4464548965583463874585),(1458,1445681871819456526),(1459,238046415151118),(1460,227051298873358),(1462,8412728729037172129949),(1463,29319808829428677921341469),(1464,11806208973589042167833),(1465,122105197422654854925770786),(1466,851283146058317978),(1467,102816485294234),(1469,792729752825897095),(1470,1085463728873414798),(1471,1085463728604979342),(1473,1013412731167154318),(1474,1630361895557619754),(1475,8670987648018593210506),(1476,1094478076094660755),(1477,62871485144761566481203340),(1478,70427603630808318149271692),(1479,1040428282691272873),(1481,94905289007702009469853725),(1482,10551947455322220896270),(1483,5829873742162616893457),(1484,7969961822627082592394),(1485,7158183480144327598234),(1486,837768498281513018),(1487,106664641511558),(1488,8560329705974331482306),(1489,8633913992245169840270),(1491,1094498968963571890),(1492,1094498968963571893),(1494,4624869764775942602002249773301894),(1495,8043465016613079097377),(1496,11142315338119512449062),(1497,32644945066125572801159182),(1498,1040450824424702118),(1499,968361341260742680),(1500,69823878766432928203858114),(1503,1657452763561164848),(1504,1139531115805270173),(1506,127008760971399),(1507,873799493921005706),(1508,1621361843598065703),(1509,8486213926217247629345),(1510,86871082655759),(1511,1657386792259026961),(1512,1008885488952279121),(1513,1134986279256858705),(1514,1058469622188712090),(1515,8855274911783164182555),(1516,12987070831177165439005),(1517,1085496717980573866),(1518,1504264404458881038),(1519,1945617167941189646),(1520,864777994169081871),(1521,69521647212432485109850214),(1522,564559297937638673671957897362),(1523,702640713217220636),(1524,986391134678106271),(1525,8412526042313250930856),(1526,7158183480145401471146),(1527,810742502202261534),(1528,864790096045736000),(1529,1135040711928258738),(1530,864787346394046528),(1531,72844938756707060769087634),(1532,7084391984856363483200),(1533,1040455773099180166),(1534,1094503917571063974),(1535,1094503917638443174),(1536,102816753819818),(1537,101716571013289),(1538,995415378779332754),(1539,1053962723422060682),(1540,842269349196808334),(1541,1135026963334570077),(1542,1585329197751664672),(1543,702645111263797276),(1544,981868288160776281),(1545,227054520451086),(1546,282281160255261575416230772770),(1547,1504261105521393734),(1548,1504261105521393678),(1549,788217355763310608),(1550,1585320401054203921),(1551,8966104026349072146571),(1552,1058470170803527855),(1553,1135028616763613340),(1554,8633787863964255625246),(1555,36574175493945280184918033),(1556,1040455770549117063),(1557,8412728724089973784721),(1558,11812593799),(1560,1058466873409249419),(1561,129758144512139),(1562,70729023428980979902275750),(1563,1053944579802652841),(1565,96768768688143),(1566,981871587366625310),(1567,990912328639144093),(1568,131957033476281),(1569,1094503917571219657),(1570,1504242962169978911),(1571,1135040711928217778),(1572,96768768655499),(1573,8043744303020015943879),(1574,7121294485151041167390),(1575,1058472916629209118),(1576,129203220455454),(1578,7158183480145334190214),(1579,9298167934925336166493),(1580,8375691105908857102508),(1581,601696894136758918143689146432),(1582,1058471821681836236),(1583,13023964328121953124412),(1584,7084252339176946802713),(1585,7158129430351393734795),(1586,1080990919329906854),(1588,1135033558256984169),(1589,788217906391654539),(1590,1053929180330811422),(1591,8707921672960638042284),(1592,873794545648779402),(1594,9298240006267967209642),(1595,98967590600824),(1596,981871590655615114),(1597,37783211917454912755327005),(1598,103366643826835),(1599,8633945524040638021806),(1600,1135040711928275129),(1601,76171292807282741646532775),(1602,76171292807286590339973289),(1603,68917073748281861346967709),(1604,963879732268695698),(1605,1026923531391565992),(1606,564559297457987292910505246854),(1607,981870489063325789),(1608,1099011914909573335),(1609,1094495120471548039),(1610,990912328102273181),(1611,8412557564211637756058),(1612,788223404419457159),(1613,133603280773290),(1614,133603213639815),(1615,18777373889419200718953653516160606242),(1616,1040427732599791755),(1617,1932106369059192864),(1618,118208103432216),(1619,9298240006267967250602),(1620,1135040711928160423),(1621,127005942497455),(1623,1040455773099204742),(1624,15436333086),(1625,869298644481982494),(1626,126454441386014),(1627,10604142622),(1628,16241639454),(1629,66195846802871445708161179),(1630,1040418382992457758),(1631,8375664084311025746090),(1632,1139513522210095258),(1633,1094495120404078731),(1634,810742502202212376),(1635,68915929865476964667949194),(1636,9298253486827058331816),(1637,76171292622637905837703340),(1638,981870484633411611),(1639,86446239585456102966550542),(1640,38884340828257813667862648739894386702),(1641,133051108499480),(1642,15033327712),(1643,16242180192),(1644,711654509138894875),(1645,14630674522),(1646,1008885483583037465),(1647,225322920576877649162462814222),(1648,133055940337760),(1649,12483190842),(1650,133051376934940),(1651,9335147005213799014539),(1652,1008893184392421391),(1653,11806425149670160719904),(1654,1135036313881682090),(1655,216198623187435551),(1656,41875225666782005104206695762565955729),(1657,2398328957002045448209),(1658,6936818046561747853482),(1659,16913424579),(1660,1094480824873885835),(1661,134156727763131),(1662,1085463728873529489),(1663,27808651491857247890653210),(1665,8744693534779314937998),(1668,86441553675605619815735313),(1670,122408351372412926619615298),(1671,11806461196059701379097),(1674,1103484725190942859),(1675,1753191),(1677,15200680128819680256048),(1678,123315045737123898500644930),(1679,1135040712532574395),(1681,1058470171944239243),(1688,963823652343128097),(1689,8215247437049979854848460468011040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576518,get4 s2576518 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576518 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c2f985f10d9d 0x9bc37c891c818f 0x34c4063855d003a 0x178443f8623106a) (w 0x21cc30d88831102 0x81604d887d0c42 0x27541878b0b0ac9 0x34cc0d942f18d12)) (q (w 0xbc434a86d301e6 0x200413a82710412 0x21d4424881d040a 0x7401680430fa6) (w 0x31c25c88710966 0x188c41a88811a62 0x186c441862110e6 0x26b2021c09b10fa))) (q (q (w 0x1f544a7826b005e 0xcfc02b822514aa 0xc7419084ad047e 0x1e3402182b3021a) (w 0x12e4262855d10e2 0x7413780c70966 0x212c43b802d0ab6 0x34c448e861b1106)) (q (w 0x188c41a862110e6 0x21f444085e110fe 0x11fc51c401d8136 0x12e43d780cd0292) (w 0x21c40738101065a 0xacc157831d131a 0xcac19b881d0f1a 0x34c443f801d0646)))) (q (q (q (w 0x220c41a88810bc2 0x188430d862310e6 0x12b200ec09b10fa 0x216c21d402d899e) (w 0x269c56b40438b96 0x19c135409b9302 0x8164b5814e81e7 0x106c17742af861e)) (q (w 0x1a3c31b814885df 0xbc619880e9061a 0xcb607a84b91399 0x29421d1c4450d3d) (w 0x106618b83ff8d8e 0xc5a222c41112b1 0xa0c1ad869511ca 0x120661d891e88ff))) (q (q (w 0xc5a242c0e90619 0x130627e86dd0cae 0x23a2a6c4b90c0d 0x9f45084025804a) (w 0x14fc2ba8bbe8a9f 0x15ee0ca836a8abb 0xbb628b85d905d9 0x26a2bec91704ad)) (q (w 0x33fa2bfc4b901ea 0x145c5fd458387a6 0x3d44bc857e8b3b 0x16861e98aa48aff) (w 0x122a2d1c3870cc1 0x15ba245c65f0d86 0x11522d5c23d048e 0xb0222ac32b04f6))))) (q (q (q (q (w 0x107c21142c18142 0x108e104830a883f 0xc3c185809d1641 0x16c60318094813b) (w 0xb9c6248c2d173d 0x10442cf45b983ae 0x7f4550459f86ba 0xbb62c682ec8ba7)) (q (w 0xb9a2c6c5f70b49 0x247a166c2cd05a6 0xf4c50245d580ea 0x17fe0e682b88bb3) (w 0x824494868b061d 0x1e6c2e7879e8c63 0x17942f488d28b9f 0x235c25c88928ccb))) (q (q (w 0x19c648384fe8cd7 0x224a340c21b1479 0x1794422468b8bca 0x1a861cc85408d3f) (w 0xc74190823f06a1 0x53448b825a8d57 0x1b3e04d864e8d87 0x22372c5e71185)) (q (w 0x119c35146e784d6 0x1ac4a444679476 0x16462c8856e8d47 0x164237cc21d1931) (w 0x9e43514591842e 0x104c208874c8d47 0x1bf60758a3a8df7 0x9aa386c1c90d41)))) (q (q (q (w 0x1de238bc28d039a 0x178445b471999a6 0x71c0098cc68e53 0x5c009811c8f5f) (w 0x1bf625d86fc8fa7 0x278a400c9c11165 0x29b2402c27900de 0x6a4173487384f6)) (q (w 0x21de208884090eb 0x297a43cc41115a1 0x12e43a1488187a6 0x1a0c3e148dd8ea6) (w 0x23b6259813e8d07 0x23de3cc80eb111d 0x240653889551229 0x13f248bc3ff1729))) (q (q (w 0x131406349278966 0x250e32b8b949283 0x2d324aac5e10f7d 0x74415c49598826) (w 0x257e2f288c88573 0xc261ad830904ad 0x19524bec32b0afd 0xddc29e49ad83a2)) (q (w 0x272c2d249c386fa 0x16c614b85b09393 0x27ce005800d0239 0x28060098c8b1981) (w 0x1d3c502c5e10ea1 0x28e651a8d1c9457 0x93a168c2d10e7d 0x9bc04a4a3b8646)))))) (q (q (q (q (q (w 0x29560328138947b 0x2f626980bd0271 0x232243ac1ad10e9 0xd1435f49ed93da) (w 0x29b625c80c694bf 0x2a260d181a104b5 0x2a661b783711435 0x2262550c517195d)) (q (w 0x2ac64508aa98bc6 0x27c315864701f5 0x3ee3328416813f 0x1f0220bc0c30da1) (w 0x12e4462462b98a2 0x3c00b86fe8c8f 0x5c3704acb8026 0x25ba568c013001e))) (q (q (w 0x2b5e3f588ad10c2 0x2c0646584b91119 0x2c4e1a682490271 0xdf400a837915fd) (w 0x3dc07c862e9643 0x2d361c78b428c5f 0x21145b0c5e31079 0x2de60ae878696d7)) (q (w 0xe6a188c2090621 0x100c4078af107a2 0x1adc4a9870117ba 0x2a3c13b86f513aa) (w 0x1e1a13bc4111412 0x179441a439b8976 0x2942407c84507a3 0x8f43d74b818976)))) (q (q (q (w 0x2e965aa87ba9723 0x1b325d5c0e90295 0x2e040ae89439286 0x1d40ae8cce9703) (w 0x2eee40f87b10f1e 0x2ef641682091191 0x2efe25d895d1729 0x2f0e0ae81670e61)) (q (w 0x224a617c73f0085 0x232446b879d1726 0x2e545dd4c39905a 0x20bc48f87c29877) (w 0x2f440378a0898a7 0x250c56a4c678e8a 0x2f0c5cb87329287 0x2e5e03a87a695ab))) (q (q (w 0x31ce63a852d0f5d 0x1e1264cc411177d 0x15d45144cad9876 0x5643c84a298406) (w 0x30ec38f87a682b3 0x2eec62984fd17ce 0x19f44b4863712a6 0x2f3412c8bcd0cee)) (q (w 0xcc438d8cce8cef 0x1ecc4df88a30f22 0x2f344e786771042 0x1cc45df87428cef) (w 0x1e645df888e8e37 0xde41ed81b48e3f 0x23740b38d08937f 0x2f9e3658637154a))))) (q (q (q (q (w 0x30ee0b481630ec1 0x33060b4817b0ead 0x30be00b863f185d 0x5c009800f0fb1) (w 0x1cbc14a8cc4802f 0x1d52663c16702c6 0x1df2667c16302ba 0x3406667875702de)) (q (w 0x2b42644c0ad1911 0x104452c4ad1915e 0x17944674d0596b6 0x326603a8c989a0f) (w 0x13d45738d05119d 0x31dc2f287d49a13 0x5e44480168fab 0x1cba685c4891059))) (q (q (w 0x13f420987510912 0x151c59c4d1189f6 0x1d442f287409a27 0x1a2e34588709a33) (w 0x34863b381790e81 0x5cc3aa81790e61 0x2d44121802082e7 0x1dec24488d69a4b)) (q (w 0x1e9c5cb8cac9a4f 0x342e685875e995b 0x25ec694c4c50f39 0x2f4a695c4650bca) (w 0x2f4e27f84fb0972 0x34b668884b91a4d 0x2f4a694cd2911ad 0x1d45ca4bd39a5a)))) (q (q (q (w 0x26b448e4b958f3e 0x10444784d2d81f6 0x34be27a84fb09fa 0x34c60b381790ead) (w 0x34c439981630e5d 0x233c28088c89a67 0x17943c645018ea2 0x2e4c43d4d358f3a)) (q (w 0x26144bd868b0f1a 0x1d0a5c9cc390bca 0x9f412c4c3980de 0x30e644787431872) (w 0x1d4269bc2df18c9 0x34842f2877902f2 0x341e683887c9a43 0x1a3c4a984f90822))) (q (q (w 0x273c48e899d1726 0x349441f44f989ea 0x2d525c9c3cd07a6 0x34ee0a58d398d8e) (w 0x4dc09e8461017d 0x1f043118d0888c3 0x37a684c4650bca 0x34f653982e703b6)) (q (w 0xdaa684c0e11a11 0x261a69fc18f052a 0x1eea684cd0902c6 0xb9c05a81c91762) (w 0x2ec612882ab14e6 0x35065e686fb0ce1 0x1afa6a1c5171a3d 0x32242a14d458676))))))) (q (q (q (q (q (q (w 0x32260e8851705ce 0x12b425885c30ff1 0x31941728ba69a8f 0x24146974d498a2e) (w 0x12a407384b30292 0x2e7a6a3cd47120b 0x29cc06e8d4707b6 0x742198cf71a92)) (q (w 0x3840b18d090c46 0x24142584d4784a2 0x63c22c84f2920b 0x24427a84751a82) (w 0x2b3c49a8d4111fa 0x144025847508b6 0x6a448288d907ae 0xb9c2e585c90a76))) (q (q (w 0x37467b84f501aa 0x14e4697404b8866 0x24141eb8acf0966 0xad421980dd035a) (w 0x2b4a025ccf70096 0x324454d845b8722 0x14ee67b804b0a32 0x188c6a3801d0866)) (q (w 0x23f607081631a12 0x172222dc45b0f8d 0x116e22d893585c2 0x2b3a569c43319ee) (w 0x24d43e3839508be 0x742198ad31a92 0x23f6684862311fa 0x241249acd090039)))) (q (q (q (w 0x10cc06e80d5137e 0x24d4219853b137f 0x38447e82fb0c46 0x9f4504453b82c6) (w 0x21f247ec06b0836 0x23943698a710c46 0x220c40e84b90baa 0x23cc5dd487190e2)) (q (w 0x24d636e8657195a 0x1fdc5ce84b91485 0x24d46974ad3802e 0x229a49ac4f5139e) (w 0x2f4c6084bbb8bc6 0x52c47286d309fe 0x39c0c78bcd0df6 0x15c2656c13f0282))) (q (q (w 0x86465684e907f2 0x15c61a584f500be 0x5c38883d315a5 0x23746088c1c95a7) (w 0x29925e9cd1117a6 0x31dc25c80f50912 0x58c00b87f7173a 0x314e629889494cb)) (q (w 0x344614a818f0045 0x351e17b873f1995 0x171c2388b4d1689 0x2d362968517085e) (w 0xaac39f80bf0ae1 0x6a4619852d169a 0x188c28b8c6503b6 0x15c6217843719ee))))) (q (q (q (q (w 0x352e5e6890717a5 0xdac1a5834915a5 0x352c0c78cef04de 0x100a569c2e70392) (w 0xe646888bcd0df6 0xe3c369890b1346 0x12cc27483f51a5e 0x76c0d4805f195a)) (q (w 0x2fc63281c30696 0x2b4c15585c314ca 0x10dc67b84f50ae2 0x24d46848871085e) (w 0x58c29d86230852 0x176c5c6405f81c2 0x11c46a5854100c6 0xd9c1b28a6505c6))) (q (q (w 0x10a449a805f05ee 0x342429d887101c2 0x24d202fc62302c6 0x15c62e5851715a6) (w 0x352c2edc34b1a7d 0x1cfc656c623126a 0x188c2b882ab1a23 0x25c6a545719382)) (q (w 0x109c06a81b70bae 0xe441ca803d0b26 0x2fcc2e485170f8e 0x3744e08cf709ea) (w 0xd941af8d4705c2 0x27042b882f706ce 0x14ec43880e100be 0x17e31181631a12)))) (q (q (q (w 0x58c0708cad14c9 0x10a44e08d10812f 0x94453982ab012e 0x17c0b1853b01c2) (w 0x58c0708d4a812f 0xfd4681824e884f 0x48c029804d09d2 0x109c0318cf10282)) (q (w 0x10bc49a8a65017e 0x38427a8429086e 0x58c684853b10e2 0xd941b382f70c46) (w 0x25c22d809706be 0x14ec4388cf700be 0x2aba02fc1631a12 0x101c5c640978b86))) (q (q (w 0x11d423784ff0a82 0x223c2bf8828849f 0xe64201841111a2 0x1b4c04b824f08e6) (w 0x239419189690d6a 0x5341b5864f0ca6 0xa6402d8075031e 0x33dc6a58935173e)) (q (w 0x74406e8aa30c46 0x274c49d424f85f6 0x63c02d8099011e 0x96c3118203126a) (w 0x311c0e481f10a32 0xa640dd81bd1546 0x534329867b1a96 0x12e4427442780ea)))))) (q (q (q (q (q (w 0x116e073830d105e 0xe44217845d0751 0xc8c22d8139017e 0x12cc0c7805b06d6) (w 0xa8c3118d2f126a 0x23944b486d3084e 0xa6403a814d0c9e 0x37406a8d4b036a)) (q (w 0x33dc12782fb037a 0x384438805f049f 0x17e29d8d0902c6 0x109e41780f51129) (w 0x13bc48485e3119d 0xbbc3a8445b89fe 0x349c2448c1111e2 0x237222ec0e109ea))) (q (q (w 0x11be22e84fb08b6 0x14ee41285e31059 0x15c60de8c831545 0x1bea2ebc2f71995) (w 0x1344e789cd011e 0xcf40738119008e 0x263453e81f106c6 0x350c0d78a7303da)) (q (w 0x327400e8d1f01aa 0x188c6a285d70caa 0x6ba0f6c2b309ea 0x33e40f8c0d501ba) (w 0x743e3cc470c7e 0x21c615981ed18fe 0x31fc43882fb1909 0x94402f82b303da)))) (q (q (q (w 0x1b0a02fcd0902c6 0x3a44f741ed80ea 0x1b4c2374935898a 0x178c460446f91ca) (w 0xd2c26348c18bc2 0x178420888cc898f 0x178c3a8493b89fe 0x1b4c27f845b1212)) (q (w 0xbc43ce445b91ca 0x2332484c82d11ae 0x23f44674a658bc2 0x20b446b87511192) (w 0x20bc10488ca9547 0x34a46188892955f 0x1e9446b84b30972 0x24ea641c8cf0e1e))) (q (q (w 0x320c49dc5390912 0x27b40f64c8382c6 0x31940e4893b04a2 0x7b60b18c830a3a) (w 0x24ec372c6e511a5 0x58c06a80dd03da 0x342400e862300be 0x1b9646086e483db)) (q (w 0x1b9415cc1bd0571 0x7b602f81ed05f6 0x13ea49dc2a918fd 0x14ac29e4c838a72) (w 0x299653288ce995b 0x2992665c5e1119d 0x317c27d4cf19a0a 0x63c1b54c5f898a))))) (q (q (q (q (w 0x188c6784d05867a 0x304a02fc05f02c6 0x12b2609c6d30826 0x304442786b50b82) (w 0x12cc25c8d290ca6 0x349c18387a5029a 0x233c06e841100ea 0x58c07084f515ce)) (q (w 0x188c02f848903da 0x71c0078c8c80bf 0x187c02f41ed8026 0x1e5437e888a80bf) (w 0x224c64c879c8b83 0x37438746fd919e 0x16a42998402991b 0x144c1398af88a67))) (q (q (w 0x2a3c50889371272 0x178462887bb0aee 0x272c4c087c10bc6 0x1b4c36b86d513aa) (w 0x188c3de841109fe 0x1e9c3e187b50f42 0x244c5084af980be 0x2fbc1b5826f1762)) (q (w 0x17bc3024913989a 0x1a244e5872115e2 0xa8c19184230d1a 0x244c14c857106d6) (w 0x1f0c05a87bb0aee 0x1f0431187bd0822 0x1f042f187b90bb6 0x2fca489c05f0f4e)))) (q (q (q (w 0x24e41de4bb19a6e 0x19a44ea87011422 0x244c17d8bb10a1e 0x1eac05a87bb0aee) (w 0x1ee420887b50f42 0x188c3de87c10bc6 0x255402f87c30f4e 0x340469887330f82)) (q (w 0x17c0708af902aa 0x1ed424487c08f6b 0xcbc28a47b580be 0x2a3c49c8a0d0c06) (w 0x1b544ea89cb1302 0x15dc27d86d30dae 0x1ed630f87b49227 0x1ef24aaccd90619))) (q (q (w 0x2ac5484af98822 0x3274659831d0636 0x1ed465c87ad0566 0x7c44c44a9180be) (w 0x17843df8c8119f2 0x1ed417d82f717de 0x17e02f8a910f82 0x1ed635f85191901)) (q (w 0x340202fc61f00bd 0x2642548ccc50692 0x264603584ef04fa 0x172c0088b4d01bd) (w 0x31d463782ab0446 0x145c63281db198a 0x1d5415182f0969b 0x2d340e085db188e)))))))) (q (q (q (q (q (q (q (w 0x31940e489910e5e 0x1dec3af82510a2e 0x34f2178c6230eea 0x331459a82ab0096) (w 0x12cc25c85db0ed2 0x24d4489872f0eaa 0x944178877311fa 0x1d7c3ac876d0a62)) (q (w 0x188c3ba87790ef6 0x26fc12742f180be 0x12c3b3424f9912 0x244c25c87690bca) (w 0x14c4178824f0ee6 0x1dd43bc87590eda 0x17c3af877b0c46 0x9544818d1a85e3))) (q (q (w 0x9bc17382090392 0x2d341b582ab0ee6 0x1dec1288a91198a 0x17c31187750ebe) (w 0x264668085db02aa 0x88c02485ad1719 0x145c63a853f18de 0x25c55d45ad83a2)) (q (w 0x1c843b38a8f0c0a 0x1a3434485e513fa 0x16b43b985770846 0xb9c1b582a30646) (w 0x176c4c881d10532 0x5540b38d010e5e 0x1dec3bc877505e2 0x17c27a82510ebe)))) (q (q (q (w 0x91c14f40978c46 0x62c263836a85e3 0xe3c0678678898f 0x19e628b8cf70b32) (w 0x19dc38d827d0e3d 0xbc426386fb179a 0xbc629684f504a2 0xa8c17882950af5)) (q (w 0x92c6928c4707b6 0x6a461986790382 0x188c28b8c650392 0xbc606680c319ee) (w 0x33c2bdc5e50039 0xbc43118aa30cef 0x119c345471b812e 0x4dc25980e70216))) (q (q (w 0xd2400e805b0282 0x65406781b90176 0x222464883a688cf 0x1f7c29e89130972) (w 0xe4c297851f0a56 0x1fdc3888c470e7e 0x31dc31f8ad1173a 0x188c67b853108ce)) (q (w 0x232449a879c88cf 0x26144bd851f919e 0x188c067801d0bca 0xbc406680c308ce) (w 0x72233c71b012e 0x19dc28f4711819e 0x119c2ed82f10c46 0x1e1238fc0970e36))))) (q (q (q (q (w 0x1c7c414882718be 0xc8c2ed82f10c46 0x654233829506d6 0x1a3a38fc0970e36) (w 0x824074830f1946 0x20bc46588d10f3e 0xa541b583230e3e 0x1c6c0ca84670bb6)) (q (w 0x119e04b862305e2 0x19e4125824706d5 0x145c63281a91866 0x3340618cf70c46) (w 0x1bec5e68a088cf3 0x1d1c00d84c704de 0x1d2c3a987390e9a 0x59c06680c31786))) (q (q (w 0x1c6e0aa86790c46 0x12cc12a89730c05 0xb740a081c90b9a 0xd2402d826f05ce) (w 0x131c2bb82ab0176 0x233c4648c770e1e 0x176c12888b713da 0x188c061867705bb)) (q (w 0x25ea263c0cd0cf2 0x1e72263c4c7019e 0x57438d84c70cee 0x119e04b846702aa) (w 0x23c20380670ce1 0x131e0c5805b0132 0x654338c34f06d5 0x350401c8299098e)))) (q (q (q (w 0x131e31181bb037a 0x232233bc5e51545 0x26144bd88cf04ee 0x19c657850f0bca) (w 0x16c1a7471b811e 0xe414c836b0e36 0x2a8426381550cee 0x6f40dd80cf003a)) (q (w 0x30c066887508ce 0x25e3118cf7012e 0x1c3a1a7c0cf01f5 0x31cc6374467820e) (w 0xd261a4834b0c7e 0x25c263c34f0e31 0x25a44eb409780be 0xf345f346778c9e))) (q (q (w 0x35243848d250ed2 0x9f412785a7169a 0x94439781670836 0x15d431187750ebe) (w 0x17c06a875b1866 0x25c27a8ae701ba 0xa642d6424f8a2e 0x93c2ed818f169a)) (q (w 0x188c02f84f504a2 0x1e92127c05f0e32 0x93c6678755098a 0x188c02f877b0eea) (w 0x13160678aa0849f 0xbc22d6c0cd0cf2 0x16b40668155098a 0xd3c12742f1849e)))))) (q (q (q (q (q (w 0x23f440e424f85e2 0x23f439742f19106 0x1d7c3bd87750ee6 0x1d04178887c898b) (w 0x11ec26280cf10f6 0xaac56942f19546 0x2b9c66289910096 0x24d460785db09ea)) (q (w 0x1dec3b9875f0eea 0x188c127809705e2 0x17c4392404b80be 0xdac15183230846) (w 0x63c02582990ae2 0x1de449a8577181e 0x1d7c3bd87750ee6 0x25c311824f05e2))) (q (q (w 0xb7446b404b80be 0x11ec38842dd832a 0xb7606680c305ba 0x233c464850f04ed) (w 0x11ec65788d7105a 0x33c047801d00ce 0x16c16e80390532 0x30c0668cf710ea)) (q (w 0x147c4164039832a 0x24d440e427791ae 0x21ec43e878d1106 0xe4067827708f6) (w 0x25c02f82f10096 0x17c263824f0c46 0x12e2f187708073 0x93e02f80978ef2)))) (q (q (q (w 0x1cfa13bc0cf1239 0xd24155836b0b56 0x9dc12742dd94e6 0x8f467640398072) (w 0x93e1a4836b053e 0x9de3ce815d1211 0x6f40dd82990ce1 0xa7e06789888533)) (q (w 0xe4178c05f0eae 0xd2666c85828073 0x24e449b83bd003d 0x275433f87010e42) (w 0x8242bb8a8f0dee 0x2ec428785170ee6 0x1d8c3ac876d0a62 0xbdc662822b0ef2))) (q (q (w 0x1dd43af877b05f6 0x17c01c82fd0c46 0xe417e87790096 0xbf43bc8cd300be) (w 0xe630f805f0072 0x8ae52e88f30f1d 0x4a1dec05f0ef1 0x22dc387893b19f2)) (q (w 0x195464e81d11a86 0x3ec06783bc898b 0xe412880c3098a 0x34b2262c3bd05fa) (w 0x1b9417e8af5019e 0xe412883bd098a 0x1ddc4d68870877b 0xe412885e10bca))))) (q (q (q (q (w 0xef4025805f077a 0x179443844c580be 0xbec1de825119a6 0x131602f8039098a) (w 0x1d6c031802b0049 0x4240828cc7198a 0x350c18e893b0ae2 0x59c39781550566)) (q (w 0x12c6698ccf067a 0xe402f8251098a 0x33e431f4025877a 0x15c463f81a9188e) (w 0xacc6a1865519ee 0x7440fc853e80bf 0x33402f834e898b 0x9412882fd0186))) (q (q (w 0x1e4c56540398072 0x147e067891a898f 0x62e19e818b06d5 0x9219ec22110e9) (w 0x187c1de80390a3e 0x15dc613402585e2 0x1cc420d87988073 0xef6506888e85e3)) (q (w 0x147e3ca85eb0f19 0x22f22f8c5771019 0x178c46246718bc6 0xe238dc8d70cf3) (w 0x209c414882d04fa 0x88a38fc75f0e72 0x1c7c417422393f2 0x6ec1118c748e3f)))) (q (q (q (w 0x88e0c08623049e 0x233c127c5e3117d 0xe541fc80a28e4b 0xb742b781bb0b32) (w 0x188c11185290a2e 0x54c0278051008a 0x60406b887501fe 0x153a051c0d119ee)) (q (w 0x1d4446788c91396 0x13fc4bd85e50dae 0x1bec0518d210447 0x94406d801d15ce) (w 0x28e012862309ea 0x203436e81931679 0x13ec20d827d0662 0x34ac3a8879d119e))) (q (q (w 0x2b9c4bd89850bca 0x188c27a80db003a 0x64e0518173004a 0x9416ec0db1239) (w 0x36c57341938326 0x7437d82228a9f 0x9406d862302e6 0x13d42a781930146)) (q (w 0x36c07d40a3804a 0x28c2a7c0250327 0x34406b88748147 0x1d060c282a719ee) (w 0x13e627a8ae709f1 0x54c17281130085 0x31940ed81a900ee 0x1d1e068851701b6))))))) (q (q (q (q (q (q (w 0x1d3603b811302a5 0x1d6643a81db178d 0x16542c983f71a05 0x54c06d805309f2) (w 0x1d1c3ac80770e9a 0x6143a0829901a2 0x33dc31180a3004a 0x72051c02505ba)) (q (w 0x28c0c942998bd2 0x28e01280c9004a 0x34438785e5167d 0x26bc00943f7804a) (w 0x36c02284610696 0xbf417b80ff02a6 0x6060c080d105f6 0xfda1a5c5171761))) (q (q (w 0x28c012818101ae 0xfde2f187948303 0xcc428044f98f3a 0xbc44bd85e51a56) (w 0x741a5871f0446 0x5cc17d84f515ce 0x188c05182fd0302 0x9416e802501b6)) (q (w 0x33dc0db8d4682e7 0x3440c0c71305f6 0x88e051802501ae 0x23c04a83c30079) (w 0x11c2eb829505e3 0x88c03b815305c2 0x35c05182fb05fa 0x153c0128173030a)))) (q (q (q (w 0x28e037875080ef 0x1a120b9c24d07f5 0x32c5db422384a2 0xa5629583ba849b) (w 0x2cfa1ddc2870c59 0x229c5f143c3802a 0x5fe0bf82a687f7 0x2ae2153c0ad18f9)) (q (w 0xadc2b445018552 0x82e006820a8a9f 0x14522b4c5230d59 0xacc59641a7834e) (w 0xf9e29283e68a2b 0x1a8a176c52f05d9 0x594679459382ca 0x1a164f48b048c5b))) (q (q (w 0x1712351c1bd1909 0x6410546ad8a2e 0x69e29381a68417 0xfa228ac61f0a29) (w 0x5745df43e982ea 0x5441b1831c82bb 0x65c19e41518566 0x35c06881aa867b)) (q (w 0x1dc0a880fa8e27 0x29f42b84151804a 0x17c43a8af50222 0x34464e82b319ee) (w 0x1dc012825101f6 0x43c06b81aa80bf 0xcec67c8b9b1936 0x3ec15985d719ee))))) (q (q (q (q (w 0x1dc012815100be 0x1eba012c02501b6 0x5e43af405f8486 0x187c01240778e72) (w 0x546633889a804b 0x90e31280250d0d 0x12ac25482b50235 0x19dc0a5471f8b96)) (q (w 0x1d0606887588cef 0x30523a3c0ef0f3d 0x2a3c49c89370a42 0x105450447678aee) (w 0x1f6c3b3889a8edb 0x92c63a47679142 0x1e960e689928f1b 0x2fb23edc1d718c9))) (q (q (w 0x1f020cbc21d032e 0x1f6c004427784ee 0x75c4dd85b8901b 0xfea438c009103b) (w 0x1eca1fdcc770bc6 0x56656a874502b2 0x1ee243dc2430011 0x220e412879514ba)) (q (w 0x20b43ce8a5d0f81 0x244e25c84fa91fb 0xacc28c893b188d 0xddc1c68ab6926b) (w 0x51e0758146926f 0x25ba49cc2b30dc9 0x11722a4c54b0a92 0x31dc3848ba912a6)))) (q (q (q (w 0xa141458a111606 0x106c46b857704de 0x2d0220dc8cf0ea2 0x1a244b1830d15b2) (w 0x152e0de85fe88bb 0x20822ffc27d0ed9 0x12a20a8c89d02a2 0x273c1e687098866)) (q (w 0x15dc4f789ff0966 0x1ecc44d833101d2 0x26a3b6c7911042 0xcc4242496f897e) (w 0x25ce0128cd6890b 0x1db6451876d1139 0x16e2357c6af072d 0x16024c8c2fb0516))) (q (q (w 0x1bec36988791346 0x266a2c0cce117a6 0x2274478888f0df6 0x160662885811052) (w 0x205640a80251145 0x1c7c43cc7f51535 0x40e548f18866 0x69432c89310cce)) (q (w 0x148429286688003 0x8c415f81e10002 0x24a4188830f04b6 0x25a4503867b0412) (w 0x607a864f0ca6 0x20920d2c0251561 0x72e41688291a26 0x2d520f0cc3504cd)))))) (q (q (q (q (q (w 0x3bc25d8a7112ca 0x336466687b0857f 0x35417187ca8623 0x694004452181ba) (w 0x1d400085d48a4b 0x2431289728cb3 0x13be0b384ee8ccf 0x16641c781a50db1)) (q (w 0xcf453e80550ade 0x347c64e80d503e2 0x187c49a8d450a2a 0x21ec33386250c46) (w 0x15c449d87c6834b 0xacc43d81a51a86 0x14920d2c61f0cce 0x15d45a9433d8c4a))) (q (q (w 0x21d43278c331302 0x145606e80d50456 0x1e4428b88f1139e 0x208442986230eda) (w 0xd9c0aa861f102a 0x199c19e80db0f66 0x2401286250486 0x272c2ae4525834a)) (q (w 0x21d432981c91866 0x37406a814d138a 0x1ac0a885170abb 0x14940c7874511b6) (w 0x5541b380db0f66 0x214c121861f102a 0x240128623113a 0xcf43338625034a)))) (q (q (q (w 0x273c0ab85148a4b 0x145c2d688f10ed6 0x2084429876d0f22 0x149406d87b3102a) (w 0x90c311833d0cce 0x2401286250c3e 0x236c0a84515834a 0x18f402c4151913a)) (q (w 0x9cc11d86e307ca 0x158c3b38513065e 0x281c4c089cb151e 0x8242bb864f0ca6) (w 0xefc51e40599136 0xf3402887371766 0x22142198a0f0956 0x24ac073814501ea))) (q (q (w 0x22402d805916b6 0x35443a803f02a2 0x208444b800901ba 0x49429885b710a6) (w 0x16644e889b0aee 0x236c66e806b0ab9 0x2d0a0a2c8530e8a 0x16644e9838f1716)) (q (w 0x30cc0b981450bb6 0x37406a887513ea 0x225c311889d0c3e 0x18943b5851710a6) (w 0x145402c85ad004a 0x149406d87b3102a 0x90c311833d0cce 0x2401286250c3e))))) (q (q (q (q (w 0x1342304059834a 0x37406a818105e2 0x18c17d82fd05ee 0xd2c1af876d02a2) (w 0x1641b282fb1a8e 0x199c19e852501b6 0x240128243112e 0x188c30f8815034a)) (q (w 0x2ac62a40258c4a 0x1eba02cc0df0032 0x2ac43a4145841e 0x33220a8c31d131a) (w 0x7340a883390676 0x33dc1598655193a 0x1ed42eb41518c3e 0x187c159815106be))) (q (q (w 0xe241bd893682a3 0x940a886e4834b 0xac41548be482a3 0x8ee0eb82e70b72) (w 0xd7c62c820f19e9 0x94c294823b06ca 0x188c0a881d71376 0x1dc0e54151804a)) (q (w 0x1dc203bc7391a16 0x22f445f87490072 0xa4413785e3118a 0x1de4698841a8073) (w 0x33c01c88c90ea2 0x187c28c891d01b6 0x1b9431180250522 0xa1415583fa8073)))) (q (q (q (w 0x31a459c41cb8516 0x8ee46887531a4e 0x90e21983db1209 0xcb412188911125) (w 0x34cc03b823b1962 0x6a412e8c750df6 0x37406780d505ce 0xe448e80db0396)) (q (w 0xa1414886e519ee 0x94311861f04de 0xb94624403982a2 0x9461682b5035a) (w 0x187c3728cf70072 0x2e9c1ed851880ef 0xcb4073888b141e 0x32c446288eb14f2))) (q (q (w 0x283a0e5c53b0bc6 0x2e9c085851907b6 0x20b43e0832d1126 0x21d437d81cb11ae) (w 0x33c06a80db0332 0x18943118077123a 0x5540128c2d02a2 0x1b9467b803906d6)) (q (w 0x178c47e40778c3e 0x13ec36e86571106 0x37c05780ab18ae 0x6140ca862515ce) (w 0xdac0aa8077031e 0x940a88039185a 0x8ac65841998c3e 0x34bc36e86570a76))))))))) (q (q (q (q (q (q (q (q (w 0x1e41348cc31816 0x6540cc80d510ea 0x33dc03b818f030a 0xdac61681550dca) (w 0x94311861f0072 0x734624403982a2 0x9a457e8c1e80ef 0x18e42bf41859986)) (q (w 0x1b54462888b031f 0x13fc2f18cb10dba 0x33c02541958a76 0x54430f81950912) (w 0x188c37d80db0646 0x3546168875030a 0x247431281a50dca 0x656012803906c2))) (q (q (w 0xbbc36e818f0da9 0x233c41687510f82 0x6140ca889311ae 0x187c37280d510ea) (w 0x30b419181510c46 0x18940d2802506c2 0x63e01c891d01b6 0x36c0c780cf1a65)) (q (w 0x1e429a418f923a 0x12406782f0832b 0x35443a807904d2 0x24740d281d3039a) (w 0xd8461683630c4a 0x2ac40c780250072 0x160413b40398c4a 0x26c460583a7019e)))) (q (q (q (w 0xe3c1fc8559095a 0x4dc2b781590b32 0x19c022804d00a2 0x21d45138a77043e) (w 0x26440a886250c3e 0xa141b4826f0546 0x147416783610522 0x2b42948be50556)) (q (w 0x26ec12982e70b72 0xe4311802503ae 0x56406e80fa82b3 0x2b42948be50556) (w 0x26ec12982e70b72 0xe4311802503ae 0x14a45f282ab19ae 0xb9c12985b9015a))) (q (q (w 0x188c01c81d71376 0x31d201cc0250c4a 0x57427c40ad8356 0x19c2308cb11122) (w 0x1bec1348afd02e6 0x14641dd8211127a 0x285c16f8bf30bae 0x187c0c08c49030a)) (q (w 0xd9417b80250c46 0xe41af82fd06ce 0x1b94312891d034a 0x1f020acc91d01aa) (w 0x285c10888930902 0xd9430f8181030a 0xbdc63b886b06ce 0x1d440bc846f05f6))))) (q (q (q (q (w 0x21ac0c081850ef2 0xbf4311861f123a 0x3540c083bb06ca 0x20b463b86e5123a) (w 0x544012861f02b2 0x30b401c82fb05ee 0x54601c8365004a 0x6020acc0d50af5)) (q (w 0x312430f8159185a 0x99c62c82130a3a 0x5443ed836503ae 0x188c01c82fb004a) (w 0x34449f898882b3 0x2acc4d8418581aa 0x60403d802f0df6 0x275432b8701030a))) (q (q (w 0x23242bb85610dee 0x56446b88cf0ef2 0x19c10182130a3a 0x9ac133850f18b2) (w 0x5440eb87db1892 0xd9401286230c3e 0x54601c82fb05fa 0x1a1a0acc6251562)) (q (w 0x75c3ed8c4903e2 0xd9417d815102b2 0x188c31280250072 0x30ec66087a8804b) (w 0x5460bc873a8073 0x56640b817b0ebd 0x14640c0c501188d 0x32c20c2c2b314fa)))) (q (q (q (w 0x13ec36e86570292 0x6662f188ea831f 0x21d20e5cca30d35 0x74e67b81af1902) (w 0x189a108c411182d 0x2802109c02509ea 0x195211dc31f068a 0x1343e981cd04ca)) (q (w 0xc841a083450232 0x90e159821b1936 0x85611d82151401 0x17f211dc02516c1) (w 0x9ec208807516d2 0x2de05b88ec84bb 0xb742f1825d0f71 0x278a11dc23b0012))) (q (q (w 0xc8418e82030646 0x996064841684bb 0x9ce08781010dfd 0x245213bc67506b5) (w 0x28cc36e85f70d3a 0x2452142c27b09fe 0x17d42fc85a90c6a 0x28b4397428b84f6)) (q (w 0x5a40bd8cb50192 0xb3e0aa8b6102fa 0x28b40a8c1510ec1 0x8ea177c1550192) (w 0x246a167c025059e 0x1c4447542fd81aa 0xbf436d433988f6 0xb3e16782fd8bc6)))))) (q (q (q (q (q (w 0x1d82132c2650eb5 0x3fc3c380c902de 0xcee5bc87a882df 0x3fc19ec0c90ea9) (w 0x5ec0b48175196a 0xb3c0128b610476 0x1b6c07e87948697 0xd2c65a81750bc6)) (q (w 0xb3c5b0823b02d2 0x1cba07ec24f004a 0x24e4190423b819e 0x2da1a5c21b059f) (w 0xd6407184fb0646 0x190c34a86d300b6 0x1944472845b05e6 0x33c2e081490ee2))) (q (q (w 0x178c48d888b01ea 0x1dc44db8b62816f 0x12ac06784b309b2 0x33c475435f8866) (w 0x178c658835f016e 0x2d8448d88c10a76 0x2de1a584f5004a 0x2da1afc21f1a45)) (q (w 0x2de07e821305ba 0x16a2109c0db0039 0x2bf21b0c35d0bee 0x272c1b0836384de) (w 0x13fc36e86d70d3a 0x2d842f184110672 0x5407e84f5004a 0x2de05b80530022)))) (q (q (q (w 0x247219cc0cf0eb5 0x2dc17e436581aa 0x8741588320816f 0x6e4070830485fb) (w 0xce619c8875036a 0xe6c41b4367834a 0x5d40b4877c86d3 0x1364255433b8676)) (q (w 0x20f40b487b886d7 0x198c1ddc5e30737 0x5ec13243bf82aa 0xefc3e6816904cb) (w 0xefc06883ba877f 0x3f605b80fd004a 0x3fc0ba817b0ea9 0xeec0b7c0c902de))) (q (q (w 0x178c06886da877f 0x9405b80fd077e 0x2de05b80250776 0x93a07ec32916c5) (w 0x61437240b7816e 0xd1c50786fc849f 0xc8418e87c100ae 0x247437282b301b6)) (q (w 0x1c3a127c813049e 0x93e127836586ca 0x11121dfc9ed061d 0x20b4409827b0976) (w 0x272c35a853287cb 0x10442ea80750ca6 0x9ec06d87c107f7 0x230c409882d123a))))) (q (q (q (q (w 0x94422824f1126 0x256a20bc0b7119e 0x27b43e0841100ea 0x283c1e683db01b6) (w 0x9ec48e86e5082e 0x211412788cf1026 0x2dc1b280b7004a 0x93e05b83650696)) (q (w 0x16a419383250a91 0x27321a5c9cb06b6 0xd2c32944178822 0x327a1a5c8e50d2a) (w 0x1de220dc48716e2 0xd2c20d8445819e 0x21a43f988e50d2a 0x23d420888c3116a))) (q (q (w 0x1044012884514f2 0x3d420b84b5096e 0x20b448e80db0f82 0x2dc44988cf049e) (w 0x3a426c879c8837 0x324451b89cd0bbe 0x12cc28c84111752 0x10cc50784ab07b6)) (q (w 0x1b9406d87c10836 0x93c41688cf123a 0xad4546424f816e 0x2dc12783648837) (w 0x224c25d8416849f 0x42408c87c10f3a 0x39c05b88cf0222 0xafc3ce4365849e)))) (q (q (q (w 0xfea22dc82d01fe 0x1f021fdc81304f6 0x232422d8461882e 0x93c07383651126) (w 0x1a5222dc0b7119e 0x9bc305835b08ba 0xf94134856f0c4e 0x13d407f879d0652)) (q (w 0x39c0128845119e 0x20b4029804d00aa 0x39c372845b08c2 0x224c467824f06ca) (w 0xfec46143e5816e 0x1e7407f87c1105a 0xd9444983e50976 0x233c0128845049e))) (q (q (w 0xd2c47a43fb816e 0x20b445a88690fe6 0x21ac1fd83630822 0xd9402980111186) (w 0x12d44678025108a 0x12ec3ce80ff096e 0x2dc44983e5049e 0x33c4a98d2e81ff)) (q (w 0xa8c259830d0d1e 0x1b942198ba70e3e 0x20b43ce83290a32 0x189a1a5c025108a) (w 0xd2c2b9851b19ce 0x247407f81130216 0x13d402a805306ca 0x93c0738025016e))))))) (q (q (q (q (q (q (w 0x3fc055870e81ff 0x1c3a07fc0b7049e 0x1d443e080d102fe 0x5d40be81690f3a) (w 0x9405b884501fe 0x247406d8cb0816f 0x178c47585c081ff 0x61418e8347019e)) (q (w 0x3fc27a86e50566 0x178c44540ff923a 0xd2e06a8366849f 0xc842b983790359) (w 0x60217ec2fd043a 0xc8410e85190c36 0xd2c48e41818566 0x3fe07f84f5004a))) (q (q (w 0x12e41a5c32b018d 0x178c41e88c506c7 0x2dc012861b0a76 0xa3c03b40ff81fe) (w 0x6b44fb8c4680ef 0xd960d781ab0372 0xf9614781cd04cd 0x93a1fdc0751251)) (q (w 0x6140e940ff81fe 0x12ac219891c830b 0x33ea22dc0ff0dca 0x61418e84390e2a) (w 0xd2c462445d8566 0x118629d85e3107a 0x9422d84b308ba 0x2da07fc0ff0dca)))) (q (q (q (w 0x3fe07f845b8c36 0x2cfa22ec367129d 0x311a237c4650226 0xd9c0298a570c36) (w 0x29ac42d80b30876 0x13d401282b31482 0x146437280ff016e 0x1184323888a88f7)) (q (w 0x2dc30d84618bc6 0x172a23dc02508f6 0x63a058c0b10166 0x12a425980cf0332) (w 0x2e9c23781ad00aa 0x13d448e81a50866 0x146423d80b101ce 0x2bd20c7c0ff0dca))) (q (q (w 0x27441a881bd1802 0x1540298109131a 0x666159861b03a6 0x161c230447b81aa) (w 0xd9402a80530ade 0x247423d84f5034a 0x3fc372818f016e 0x69607f80ab004a)) (q (w 0x15402680531691 0x11ec055836488f7 0x694240c61b19ee 0x1b940c780b701fe) (w 0x13e622c83a8834b 0x10cc25484f30722 0x15bc2c38589123a 0xd9402a80530216))))) (q (q (q (q (w 0x13d401281991642 0x1b940c780b701fe 0x120407f80ab034a 0x2dc07f86e5031e) (w 0x5f40bd872e81ff 0xbbc0648a2d031f 0x9943e6419982aa 0xeec0a180d10332)) (q (w 0x24720ccc0ff004a 0x940b780d106ce 0xeec07f416f89ea 0x3fc0cc816f004a) (w 0x5be3fa84e881ff 0x32720ccc96912f9 0x7d40a241a59902 0xc820a2c26b04da))) (q (q (w 0x9bc62442658436 0xeee1eb84a885df 0x12061bd837708e5 0x6d443a80c90609) (w 0x9ec4b845158372 0x32b459b4525922a 0x11b428e890a8a67 0xeee1dd8ace8a6b)) (q (w 0xae22a4c27b0b49 0x21ac1cb42b98ba6 0x1fe22aec491116e 0x15863fa8a9b1432) (w 0x17fa2b8c41516b1 0x5c4397458180de 0xe542188ace82e3 0x5b40bb87308b0f)))) (q (q (q (w 0x5c60b887548b13 0x3192056c1b70159 0x2b22d6c1a9036a 0xa0c57040ad835e) (w 0x174e19b8a0c8b83 0x175e46c84811771 0x20ba2edc5770ac5 0x1e1441388290ba6)) (q (w 0x43c08886e08bef 0x182e19b87548bff 0xd5a1dbc3b708e5 0x2a405f46358c6a) (w 0x18f64d980088153 0x1e120b8c58902e1 0x22522c4c75f02da 0x2252323c8cb16aa))) (q (q (w 0xef444646678e8e 0x269c323849f077b 0x79c32e46759302 0xb1c11685270d7a) (w 0x181c221842b14fe 0x2bac423442b86b2 0x21043c38837107e 0x1df457587bc8887)) (q (w 0x10aa293c7b10f76 0x19d418681a30142 0x26044b489b5061e 0x10ae32788e50d2a) (w 0x19760b2815b0e61 0x1b1c35ec0f5093d 0xcac4dc46c791e6 0x22a441f88c9118e)))))) (q (q (q (q (q (w 0xf4c4c086950fce 0x290c32788e506e6 0x2d8a36cc8f30d8e 0x1ea43e087570656) (w 0x5a441f46fd8f66 0x5a441b47119136 0x1f3c293471f8f62 0x1da40b6878e8e8f)) (q (w 0x1d840ab87a88e93 0x5843aa41578f0e 0x3bc1988cfe8ecf 0x2ebc41b476d87a6) (w 0x20dc19583bc8f6b 0x1f2e037895a8f8f 0x1ef2386c70d04b1 0x222d0c88f0b42))) (q (q (w 0x58441947d38512 0xfe43fa84f08fcf 0x2322409c94d0a2e 0x8243b646718ce2) (w 0x21ee2f188b6902b 0x1b3a1a4c2090691 0x56c66885d50546 0xd243dd879700ea)) (q (w 0x31721a4c32b19b2 0x25e404d46cf8a52 0xe3c1c884e89107 0x1bc60984fc9153) (w 0x3640d5406f8826 0x1dac0bb8744917b 0x5ec3ee418f831e 0x23244f685829183)))) (q (q (q (w 0x1ecc1b187c08b07 0x231638f888486c7 0x253428b83f902dd 0x236e4bc85c882df) (w 0x1a5434b86891105 0x130620984c09107 0x75c06e8c4908b9 0x1f3c44d445d88ca)) (q (w 0x31c3e788c891d7 0xd8e195836311d6 0x1bf625980cf0df9 0x23b6004829308b9) (w 0x178c10480d51132 0x5a41e98cff1142 0x19bc37e871101ea 0xd8e259832b06c6))) (q (q (w 0x13042ea88ed0e75 0x2237ec0f51072 0x33c01c471180ea 0x35441e86fd11db) (w 0x2d5436686570bc6 0x1ea441f884501ea 0xd8e25983631072 0x1bf607a89670d79)) (q (w 0x80c5b5832b1962 0x13a41fc83ef0ade 0x5bc1d4842908a6 0x36c45484b306c6) (w 0xd2c44943638c42 0xd8c44288370e3e 0xd8e06d86210966 0xd8a43cc50f10f1))))) (q (q (q (q (w 0x268423043638c46 0x19c004829311ae 0x1b3432b8c530baa 0x13043a983070c8e) (w 0x225407a884702d2 0x23c625988a30f86 0x1884478816f0e35 0xd8e311836301b6)) (q (w 0x10a4357c9c10d5d 0x1374270832b15e6 0x149c3de87a90f76 0x149e1b184b301b6) (w 0x10ac18b87470e95 0x3d40a185b70cba 0x5940b0823a8857 0x14a41cb83ab0db2))) (q (q (w 0x181c15185cd0b8e 0x258c31c8721061a 0x1abc21486bd0d9a 0x119421584dd09c2) (w 0xcac07a83630966 0x26c40678b8a8477 0xa344d985590092 0x141c0d78c4900f2)) (q (w 0x2412981d70a0a 0xd262598c230692 0x53c03380750c79 0x1bf433a82030c9e) (w 0x137427086af0852 0x12cc195823b0692 0x37407a814306c6 0x77c3ed423b81aa)))) (q (q (q (w 0xcbc28781a70012 0x2bcc2af85d90c06 0x258c21489fd0e42 0x15dc5aa86af0d92) (w 0x20fc26e84e107a6 0x8ec2218841108a 0x12cc298852701ea 0x2ccc30341df86c6)) (q (w 0xcac5b5423b861a 0x258c31c87210476 0x32c407a86bd0d9a 0x1fd454d842901b6) (w 0x77e25981df0a32 0x1da40b082f31245 0x1a7406d87b1019e 0x20dc3e388930e56))) (q (q (w 0x189c1b184b303be 0x1b120efc02506c6 0x248a11dc429079a 0x1a740ad8c7b0be6) (w 0x2d0406d86cd18a2 0xea43ca883d0852 0x178c2598c231026 0x15d411d432f83be)) (q (w 0x253454e823b95f6 0x22bc42088bf0656 0x8ec35743498966 0x23ca11dc4b3129a) (w 0x1cac32b80cf1796 0x1f8c42c88a51372 0x314407a8883107a 0x229c5b680db0756)))))))) (q (q (q (q (q (q (w 0x13841a484b30476 0x77c2f1832f09ba 0x32a4403423b86c6 0xd264a685170b32) (w 0xcac41d883d16da 0x178c19784e10476 0x23ca11dc36303be 0xc340b0868f0c6e)) (q (w 0x172406782a30ef2 0x584222432f81ea 0x1b34215c65711e6 0x173419784290d7a) (w 0x1282197c4b30656 0x18e44b1830f0e46 0xcbc303872b0e42 0x3d419584b30aea))) (q (q (w 0x1824215872a865f 0xcac06d87c1065e 0x77c259823b108a 0x118406d839a8477) (w 0xcbe18385e31132 0x6640b486d514e1 0x233c42280db0f82 0x8ec0b7832f1142)) (q (w 0x6660ef83630966 0x8ee0e28529188d 0x30e20ccc0250331 0x14400482470126) (w 0xf241e0867f07ba 0x18242cc88ff0e56 0x5cc1d081c903ae 0x1fe4403857507f2)))) (q (q (q (w 0x178c445894d0ac2 0x2224259832b1122 0x18940b7432f9126 0x224c1978837049e) (w 0x6661b181df0332 0x77e506896116a9 0xcbe32789690afd 0x1ef21cdcc6d0939)) (q (w 0x53c3e143c1984a 0x3544d9806712a2 0x80c557800901ba 0xf4c3668cff0cae) (w 0x199c4da88cb0c8e 0x225418384b31026 0x584363442b8332 0x33c06d877b0f86))) (q (q (w 0x137427086af0852 0x66444a84b30856 0x5a454f8aa48857 0x5ec065877a8887) (w 0x1f0c57686d314e2 0x104446583d30886 0x12cc21588a302de 0x6644688847112a)) (q (w 0x18940cc871b06c6 0x32c0bc877a8857 0x3644b6817f0ea6 0x33c3bd444381a6) (w 0x110c3e1816308c3 0xf4c57686d314e2 0x13b4451816f1196 0x234444a84b30856))))) (q (q (q (q (w 0x66438d819906c6 0x1d9a1b1c5030333 0x2eec45b442b82b6 0x141647587b28887) (w 0xd8c45484591555 0x32c24b41998332 0x141e2bb85d886c7 0x231a293c411111d)) (q (w 0xf4c52745618b42 0x5a45318aa48aff 0x176630e81988b43 0x33fa31bc61b0331) (w 0xa12323c0ef0652 0xafc42042858516 0x1da2145c83f0f0e 0x3f43b942bf8196))) (q (q (w 0x258c5aa87971192 0xa2c0678d2f0da6 0x1eca07eccd90a0a 0xcec41c879102b6) (w 0x105a07ec0fd0517 0x22143d8888f199a 0x12cc31b828b01fa 0x141207ec0db0bb2)) (q (w 0x1af41cd433b8966 0x1b4c0678d2e8737 0x10a419d839b12c6 0x66427384e50d5e) (w 0x1f3c338433b8966 0xcee259833b1962 0x1ecc0b080cf0ed5 0x2ac220bc8ed1072)))) (q (q (q (w 0x13966588b6b02d2 0x36c2ec84170675 0x2207ec63701fa 0xd84137827b08ba) (w 0x1a744e580d51116 0x29c436e86d70bc6 0x2214447871f0822 0x18dc07e8893106e)) (q (w 0x3f625985d901b6 0xcee658816916d5 0x1b1a282c6111299 0x18a405a86af0852) (w 0x12cc4a6851707f2 0xf3c1d140b58332 0x127c25081270172 0x1a5434b89630c96))) (q (q (w 0x26dc3b882f306b2 0xc1c2f188a50f2a 0x49c05c83a2893f 0x290c32783cf0c96) (w 0x1e7419486c70456 0x119424f88b50ef2 0xea406783ab0b6e 0x32c45b586c70852)) (q (w 0x12cc06d8cd9016a 0x141455440b581fa 0x66427188a101fa 0x18a427540b5816a) (w 0x2e64a6851707f2 0x66405a861d1109 0x8ae1c78b1a816b 0x116a1d1c5050331)))))) (q (q (q (q (q (w 0x3f40cc83a301ba 0x187455840b5816a 0xe8e07e81990a0a 0xe8c28280db0675) (w 0x2d60cc80fd016a 0x20e207ecaf714b9 0x1c1a0a8c18f02a2 0x2c54588433b8412)) (q (w 0x305c07c80f717ba 0x1eec5d285e307a6 0xe6c1b987c10f42 0x187c05a40f78822) (w 0x8ac55540b58332 0x3e605a850308b2 0x36c3d981610cb1 0x178c44c89b10012))) (q (q (w 0x22843b585b71136 0xe6c6218aa88737 0x2c5c24783c50772 0x2d444b88a11072) (w 0x66407c84e709c6 0x35c2d08cb08737 0x19c45b580b707a6 0x3dc2b043a39362)) (q (w 0x195c4d189630baa 0x330427d86dd0da6 0x3de259846501b6 0xf4c52680db17c1) (w 0x2407b883f1082 0xeac1e283b90746 0x116423a84b3092e 0x110c236853281ef)))) (q (q (q (w 0x3dc24785291382 0x139c2718637016a 0x3de1cd819901f2 0x310c1d1c0dd016d) (w 0x110a1d5c459092e 0xeac247852d129a 0x18dc05a839b01ee 0x66407c84e709c6)) (q (w 0xe6e4d8800881ef 0xbcc2f189011116 0xf141dc87b50ed2 0x22144478b17091e) (w 0x3dc4448893106e 0x18dc07c84e309ce 0x187c05a81990966 0x183467b40b58332))) (q (q (w 0x2d41be837b0b8a 0x29ac15981dc816b 0x1ce4075841881ef 0x3e641387850f4e) (w 0x15fa0ccc62109d9 0x275454d81dd8a1e 0x2bcc39084290757 0x205c41483370bee)) (q (w 0xf3e413882f0f0a 0x292420cc09b0d2d 0x1dd43de88f705e6 0x97222dc8cf0f32) (w 0x182407383c100ea 0xd6c34b89810136 0x2e5204dc45b04f6 0x1e7c46587c307fe))))) (q (q (q (w 0x1ea407581de87ff 0x26c420883f0f0e 0x5b43be409b87fe 0x55e0ab842b0eae) (w 0x75c11a82cd14c1 0x26c01a4235931a 0x74c4c68323046a 0x36c06a80dd0566)) (q (w 0x2d40cc83cf1846 0x74a04dc4ed0966 0x6145358c471a2a 0xea421b82b3034a) (w 0xf3c611809b0a32 0x140c25980b50332 0x36c0ab409b89da 0x174a04dc0cf0136))) (q (q (w 0x205c414857f13be 0x33ec413882f0f0a 0x114c22f87f50a1e 0x2d425981990136) (w 0x8d62298acc8137 0x26c40980b50a75 0x6f44f08a72879f 0x88408e831d14c2)) (q (w 0x1fe42b785910b86 0x265431083a9086e 0x13c41fc83ef079e 0x308c2768813046a) (w 0x13b406d85030136 0x137 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(2,36271648864107700828045351),(4,1425454),(7,1026919682631073927),(9,1026919682631073931),(11,981883686357368922),(13,657604719695413264),(14,1753174),(15,50180425894263872336332128754988285986),(16,1094504467595583690),(17,515043509127709532471063355532),(18,193),(19,109962371203209),(20,109412682498185),(22,1013430326238879898),(26,1094498417932353582),(28,864778000075071521),(33,8966135553199758000274),(37,126454038732824),(44,64684468167423723828347014),(47,1067478468093370536),(48,8966104026352293486731),(55,3579082722150455705617),(59,132502896582795),(66,648596970684858415),(69,111526358554691710335696904),(75,15436283928),(77,5111768925780508924153292964200539),(78,6368958896100940945220405467365416),(79,1683603422718953213516427619811334),(81,79172890648591),(82,8117414157133615882380),(83,1058466873409495179),(84,954879131560116373),(86,76171182131329593450250374),(88,133605830647955),(90,1094496220117393467),(91,131956831469665),(92,42041764574133294031844151901581492380),(94,66196547657538609962229900),(96,788217906391629969),(99,37783396411922745173442592),(118,129207784546474),(120,123615100291544634567647238),(121,96768768655375),(123,76171292789293634186338478),(124,4746544408707430948163699039748128),(125,1982678),(126,19647258443769735723343901),(127,126452830773345),(141,7490215850328657715346),(143,981886983952629915),(144,878304192523108507),(162,68915671633582329186009230),(163,32342123342418310018080782),(168,1008911879848984609),(171,864778000343957537),(172,7084387477404552478753),(174,3579078221848289452046),(183,623995230714383416589069009090),(184,702645114417717281),(185,138554573168781),(191,87421711687819),(192,8966203113789426360474),(194,76171292789272189816946822),(197,7121285486749087408281),(198,1292591923034980366),(199,1008889889078911009),(201,1982623),(202,1058442681200550027),(203,76171182131326297667141807),(204,1135039612081356956),(210,1135040711928275079),(211,37783396502000237560561704),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(216,155186539809360769894013406616960666820642),(217,14905419600110310195234),(218,873791246241448070),(219,873793445264703622),(220,873797843311214726),(227,107214464712872),(229,1445717609303179296),(233,9298253490673201266822),(238,13356465095208189386843),(239,37783101309053563839152154),(240,8633913992795529773222),(246,1026919682631073959),(248,15235473546),(258,173175161962510),(261,134156727246986),(262,10994736881380184383498),(264,12322934006826255736902),(265,1302614),(266,9335079424827686338699),(273,1080969473349263407),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(277,1008927827197239452),(281,212523165492200682788326650029407069528578917757329434),(285,138554774429874),(289,626471110534501574781065986187),(294,118208171425816),(295,126458467917914),(297,1080990919330119855),(302,463043377573595008880301309966),(306,842270998598467723),(313,6899798441129537486876),(315,19647258394225192691089440),(322,36574175444396339576037408),(325,1008911880251736097),(330,1094502817254269082),(332,1753203),(335,10604453918),(339,12617998483),(343,2213875024314985824270),(348,1089998118584795305),(351,981902926937800728),(352,4427745561524495343667),(354,106397794988025603334340622),(355,114859759342597481028821024),(358,12685058214),(359,126456387944602),(360,1103507265045233832),(366,1884319),(374,626471715551038917278556504230),(375,96218408640561),(376,435805674616520401644369838214),(378,4427475311459307946008),(382,71032730672950128652927110),(388,6491118808599484406086204083363854),(392,981871590654828571),(395,1288047087694594065),(396,6936818042713054355603),(406,37782510941179011878092831),(407,710651029405472784137509625887),(412,7932973755585732362374),(413,32342381650910976496066607),(414,87421643620376),(420,41875611087040789124659010428407980226),(421,37783396411922745173434400),(423,1982617),(431,1058470171944280203),(432,911220587444230069240163860512),(433,8265118744352747225247),(434,73451135930684825226264710),(435,8265109724504679071878),(436,8043645193034236928064),(437,1139531116342124698),(450,2515266406971510306941989988876316),(451,14794739153262386675778),(461,127558852591662),(462,73148646153823890047664332),(463,12027736550504451858438),(465,131956832133217),(467,117661167575174),(468,8486475169637500256450),(469,8377259161538005623649387961737307),(475,972895731106586825),(477,1053963273782313099),(478,940906974040123966614305194044),(479,777497073694638756173210673178),(480,8855491084563197567006),(481,13087531094),(488,117660630065216),(492,70124486732194071539032209),(494,119860459298954),(495,128656552321162),(496,128657491845258),(498,132502896591017),(499,307042076882487431396084695084),(500,4612122915974116999197),(502,119860794843274),(504,131956832125040),(507,126454307168284),(509,11142315338119512449055),(523,1008924526917173281),(524,794830954032359615985265115162),(525,133605831172243),(527,8892357580805304238225),(529,11585037196439035723823),(531,9298140900131283918875),(541,981902380739747986),(542,8412701705241055789210),(543,1089990970819895442),(544,1085496717980950733),(545,1884389),(546,14429388824),(548,12987034802380415344672),(549,1058448728716075162),(552,1094503917571219669),(554,309519165923789298674753200160),(558,69823731192469341531922578),(560,138552894521368),(563,8080381054647694049400),(567,120410952949915),(573,1085496714557874315),(575,34154552751076428336021521),(576,14497276099),(578,11585118260681968443421),(581,2434136767347830231678982132613144),(599,8670960626972128403595),(608,3579082699059637731345),(610,127008761061545),(611,810742502202245148),(621,9335079445721964413122),(626,1035951072483721249),(630,1135030266232520860),(631,12987016787981636984849),(636,69521389057112789134934210),(640,1094498966815809690),(642,76473524266718039000170690),(643,109412398870107955571154991),(648,222109000056931),(649,194621209362531),(650,7158201479148734595206),(652,15705358563),(653,16242229475),(654,16242262243),(655,126458199769116),(656,7932937722942436270138),(658,34154552733070276633559054),(659,1080983763846643793),(665,1080990919330308294),(666,4908937406033245095285073406222536),(668,194066956681247),(669,15436562490),(676,13577312604388730609711),(677,1089973376754507945),(678,14020088509750865256508),(679,1094503916765667475),(680,13282196222757367775272),(684,131957033337000),(686,8302012232500166361208),(692,297137347494716228791800496162),(696,37783101309038718284464145),(701,1753209),(702,1292559484488859662),(703,13356005721448725102683),(704,4612194984013112664081),(705,4746544413541805826861176191410202),(706,842269899086766219),(707,1094503367077224661),(708,6862891440529069260833),(710,13577348635934797013040),(713,292766964282286097),(714,1135039063399415980),(715,1080994218401956011),(716,1135039063399170220),(718,8966176092743229816966),(719,36574175444388092634857504),(721,2434171433598455653919885563068482),(725,129206173704365),(726,72544072590559982507868294),(728,72845455256526777952116878),(732,1040438178899951791),(736,1657386792527601681),(743,9298248970029465772060),(745,114852565058373786924490781),(746,10551947470166701637663),(747,601708682971479263127449272524),(749,13356005721448724906026),(750,123155503587415),(751,138554908508340),(758,1837534626316075094),(760,309519165923789306921090285597),(765,7708187196958688130282974519984208),(766,1020099166546597742856454406176),(767,8855279415932480438384),(773,5756068766864579731480),(779,9039899997201130422428),(788,1139544311555875029),(789,15771877406),(790,292764765259030545),(791,122407096840672632358789126),(792,32340979549718945017839630),(793,15089887040847405711394),(794,1661864000654606384),(796,3547451),(797,105565532823699),(798,127005002678318),(799,124806650757288),(801,3449113),(802,3514649),(803,27808651491859996669722653),(805,3416349),(806,3023135),(810,133603213639846),(811,3547423),(812,282282671486287045049010356255),(813,2150183021712667094620374800023562),(815,14499591248083033849922),(816,1801505829297111126),(817,788217906391629963),(818,1982551),(820,13355929156955920621615),(821,1135026960918650973),(822,11031603344631304355874),(823,1008911880251637793),(824,15705358442),(825,1819520227806593110),(827,2535566137458255851763176300560398),(828,138553901154425),(829,3481903),(831,3547439),(832,846779546028187787),(833,9298140884736309698590),(834,8412701696994047139994),(835,15034138720),(836,3383611),(837,14631485530),(840,1711498158918041660),(841,80273610948675),(846,3547457),(847,12885614656),(848,127558852329543),(849,9298253516514476359849),(850,3187015),(851,14942313105852063088706),(852,15052993570294320398402),(853,76169411027718040785748122),(854,1099011915513651410),(855,601708682528739388760551686338),(856,1418702609883824188),(858,3481935),(859,3514703),(861,1080959577744744497),(862,12765561280206010277919),(863,1094503914685292717),(864,2892119),(865,1734183115005916078094),(866,37782916774058281973399612),(869,3514715),(871,129207985979596),(872,711649014735487006),(877,1035908187906162790),(879,1089951383434608754),(880,1080944184179867760),(882,1982694),(883,96768164479022),(887,2974017),(888,2973999),(889,32342381650910976496189482),(892,8670811983992216232071),(893,131951059804241),(895,702641815480746012),(898,1053937981860438159),(899,3948044635120968810538),(900,1094495670428688586),(902,91282459710525253729247246),(903,80273610948728),(904,11677196303),(905,106664104812682),(906,16443482301),(907,96218610016398),(908,16241590296),(910,69823509818040105039192202),(911,8043645194133748531233),(914,16108011632),(916,1876083),(918,2434178864865468816020628893401122),(922,133603280773259),(923,8412710713539151020189),(927,1026919683100868776),(928,1040438178899812490),(932,8043483061248158343201),(934,986376289995858059),(940,8523269561547263983754),(941,684627416971264024),(950,37782879880570133010530333),(960,1558304301049856026),(966,76171182140359338062487722),(977,11806208973589243494429),(978,1058448728581857449),(983,1026919682631098536),(994,139104530219189),(997,2951812344557387202577),(998,864771402066083904),(999,3948017612971300880415),(1000,29319845722916825407553565),(1001,132503030833198),(1002,117659825176744),(1004,981864992377716826),(1005,1080990919329964200),(1006,1008886590141939808),(1008,1053937981860438171),(1010,8633918497494601515146),(1011,878307482668359705),(1012,1053958323832209555),(1014,34156139261156903793066016),(1016,32342160285446053338234897),(1018,133605831188693),(1019,1135006073687965820),(1020,9298240006267967611082),(1023,127008761258119),(1024,15369650290),(1026,2398346971401226027025),(1027,127008761258150),(1028,29319845722916825340444701),(1029,4169450593403546238990),(1030,1080990919329906734),(1031,14362869824),(1033,623995230714383414939600044188),(1034,37782879880570133010571293),(1038,127005942481071),(1063,707150362641645626),(1069,133605831123122),(1071,2951812335760220307470),(1080,127005942480942),(1081,13577312604388260847663),(1082,873799492578656390),(1083,1080969470195408960),(1084,1135040711592919139),(1085,1876071),(1088,12765709907790813421594),(1108,1135030266232520905),(1118,7932973744041732751498),(1120,67705232969259177191153689),(1122,8265123235304366096417),(1132,1094495120471548102),(1133,94909679945346522674585626),(1134,9298140877039728304144),(1135,864786795631353905),(1136,1504264404458881094),(1137,132501755133982),(1138,3383583),(1139,2629919),(1140,176473763995674),(1143,1292568831210160160),(1145,1288079525166710815),(1148,1292568830941724704),(1149,8264979067335235330075),(1151,1094503917638443206),(1152,34155733486830477442932768),(1153,3383599),(1155,194065950040078),(1156,76169189527144573882859551),(1157,8855477612254001168582),(1158,3023183),(1159,1058448728514674830),(1160,138554908508349),(1161,12987070831177367224352),(1162,11806425149669892284448),(1163,32342160285446053338259470),(1164,87971601735822),(1166,1884374),(1167,10551947470165694996494),(1168,86441775180659589822799886),(1169,11806479192865622130720),(1170,990912328101912715),(1171,1585388571379499040),(1172,11142315338119512449038),(1173,157233317142554),(1174,1044962120431952007),(1175,8965991420966902775942),(1176,34458075442046894512341010),(1177,11806479192865622130736),(1184,37783396411907901430693917),(1185,37782879876034095910985742),(1186,127558852821167),(1187,176473763995662),(1188,2398346971950310744078),(1189,990912328638898323),(1193,3514721),(1194,94906506713487256108621874),(1195,1445708812874547232),(1196,37782510941170765541007377),(1198,1292586425543950368),(1199,15704342615),(1201,3383643),(1204,3416379),(1205,2580767),(1206,1134987379708313724),(1207,1032515441575152628214060523546),(1210,14765744323),(1211,68917073748282960992985282),(1213,16913186940),(1215,9335079443522806939842),(1216,3416445),(1217,14315123807345938333762),(1218,14362820666),(1219,10603913246),(1220,14362591262),(1221,16309330098),(1222,103366643826827),(1223,842270997591875723),(1226,1062978718233223343),(1227,16241918016),(1228,133055269830720),(1230,1094504467595583658),(1231,19647258394225192422604814),(1233,3383631),(1234,4169401058205691543566),(1235,3416411),(1236,1094503917571162290),(1237,2744607),(1240,127558852591791),(1241,127005338452110),(1242,1134992872366907451),(1245,15503745190),(1246,2398328957551801262094),(1249,15571148995),(1251,8486340030308973068315),(1252,1914091971288039472),(1253,3481969),(1254,3579082725447983947802),(1255,1135030266030686301),(1256,129206173802669),(1258,3383659),(1260,19647110820272602746191886),(1261,5829855740962542395422),(1262,6494024117452704669832),(1264,102816753819802),(1265,19647258394225192691040270),(1266,37783101309053563100954672),(1267,8633913992245169733770),(1268,14698438810),(1269,9298167940976341516444),(1270,1053944579064004651),(1271,309519165923766777377276010522),(1272,129207784136843),(1273,981871590655615111),(1274,129207784038539),(1275,1139543212648317098),(1277,76472970792326687528386754),(1278,3481963),(1279,32644945066126123295170586),(1281,96218677321870),(1282,9664618512),(1283,3416427),(1285,8855301948225745174700),(1286,14020088508102268911676),(1287,1094495120404332698),(1288,13577366650333239574576),(1289,14161338506),(1290,7084252354570109820987),(1293,2730433392477196206094),(1294,8412728726839155589314),(1295,105565532823704),(1296,72846525446946367144100034),(1297,8412728729038447247554),(1298,1013431422864801934),(1300,71635164107590728847581198),(1301,16241524752),(1303,133603213525146),(1304,1013397337668722827),(1305,34155991763778153507848224),(1306,123617277192009961460531234),(1307,1094498968963555482),(1308,20771215915288153484462613428554760226),(1309,8707655931444491026493),(1311,120410617782426),(1312,133605831098555),(1314,1292566082363932698),(1315,8634067138824709439682),(1316,11806479192865420607517),(1317,986391685037965471),(1319,13356005721448725102666),(1320,12765628834750780399645),(1321,1058449279075721355),(1322,66498483964537087903039633),(1324,1292586425275514912),(1325,29319698112917294823981070),(1327,1139544312159625389),(1330,16242311280),(1331,1139539913509396685),(1332,13577348635934797078569),(1333,134156727894203),(1334,37783396411922195417628704),(1335,986376289995956366),(1336,1585329197751697440),(1338,3579064711052293357600),(1339,1058442130840871051),(1340,3579064711049474465818),(1341,1657386792527921249),(1342,1094503914617913483),(1343,11806479192865622065184),(1344,8966176093294126874824),(1345,132506655146153),(1346,1585333595798052896),(1347,12987052816778924392473),(1348,166029410197518),(1349,1058469622188753101),(1353,914318695958003851),(1354,118761685926023),(1355,8929264583050610270409),(1356,301758769300455438),(1357,1135040711928479954),(1358,76171292811814382176207058),(1363,777500098112323837167787278395),(1364,126458870571104),(1366,4612172457219889520669),(1367,9298212957725321977899),(1370,14020088512500382269497),(1371,8265109735504090824902),(1374,109411734719749163661615131),(1375,15235014794),(1376,1508759207657734176),(1377,3579082725450802528270),(1378,29319845686892974311727121),(1379,436899746356125713),(1380,1058466323049701515),(1384,1080962878159519856),(1387,594245071879327059109264850984),(1389,227051298873370),(1390,2398346976348357255194),(1391,37782289463144991978422303),(1393,2951812335760220307473),(1394,4169297444625050714129),(1395,123159664853081),(1396,4169297444074959347729),(1398,1022603762376592208827599511626),(1399,133603280773274),(1400,13577366650333239771233),(1401,37783101309053563839332412),(1402,8966153550553823953064),(1403,1292568831210225696),(1404,1080950778497736734),(1405,76171292834334579537576138),(1406,7158129430352400441490),(1407,8670987639222433071242),(1408,9298212975316300472413),(1411,1878069771875745852),(1412,13577366650333239771216),(1413,120960976511003),(1414,34155991687204313848217632),(1415,12765709898993713274909),(1417,41875144472763757057525538908229812372),(1419,9335079443521531822237),(1420,1288079525166702606),(1422,11806353092076122865689),(1423,123616834470152191827386402),(1425,1085494518957662409),(1426,1950108670390173727),(1427,1135035757280059467),(1428,1094503916765667467),(1429,8966203116541158547657),(1431,127008761372807),(1432,1094477525197996179),(1433,133605830336563),(1434,1094495670428213395),(1437,73449401725068866288173190),(1441,73451099037217024275710150),(1442,1103513866007642316),(1443,1062978719844090060),(1445,1711489362825216060),(1447,873792347162427530),(1448,1094503917571096746),(1450,1558304301117038618),(1451,1058448728715903115),(1452,309519165923712737481087778833),(1453,157233317150751),(1454,157232310509585),(1455,14020088496554242351149),(1457,4464548965583463874585),(1458,1445681871819456526),(1459,238046415151118),(1460,227051298873358),(1461,15436611648),(1462,8412728729037172129949),(1463,29319808829428677921341469),(1464,11806208973589042167833),(1465,122105197422654854925770786),(1466,851283146058317978),(1467,102816485294234),(1469,792729752825897095),(1470,1085463728873414798),(1471,1085463728604979342),(1472,3948040130967558660110),(1473,1013412731167154318),(1474,1630361895557619754),(1475,8670987648018593210506),(1476,1094478076094660755),(1479,1040428282691272873),(1480,1026919682966642856),(1481,73450766802137018494705728),(1483,837756396002205711),(1484,7969961822627082592394),(1487,106664641511558),(1488,8560329705974331482306),(1489,8633913992245169840270),(1491,1094498968963571890),(1493,10551803340134145040398),(1494,4624869764775942602002249773301894),(1497,32644945066125572801159182),(1498,1040450824424702118),(1502,1053944575439527979),(1504,1139531115805270173),(1506,127008760971399),(1508,1621361843598065703),(1510,86871082655759),(1511,1657386792259026961),(1512,1008885488952279121),(1514,1058469622188712090),(1515,8855274911783164182555),(1516,12987070831177165439005),(1517,1085496717980573866),(1518,1504264404458881038),(1519,1945617167941189646),(1520,864777994169081871),(1524,986391134678106271),(1525,8412526042313250930856),(1528,864790096045736000),(1529,1135040711928258738),(1530,864787346394046528),(1531,72844938756707060769087634),(1532,7084391984856363483200),(1533,1040455773099180166),(1534,1094503917571063974),(1535,1094503917638443174),(1536,102816753819818),(1537,101716571013289),(1538,995415378779332754),(1539,1053962723422060682),(1540,842269349196808334),(1541,1135026963334570077),(1542,1585329197751664672),(1544,981868288160776281),(1548,1504261105521393678),(1549,788217355763310608),(1550,1585320401054203921),(1552,1058470170803527855),(1553,1135028616763613340),(1556,1040455770549117063),(1557,8412728724089973784721),(1558,11812593799),(1559,73450656238788712510881960),(1560,1058466873409249419),(1561,129758144512139),(1563,1053944579802652841),(1565,864774697848676383),(1566,981871587366625310),(1567,990912328639144093),(1568,131957033476281),(1569,1094503917571219657),(1570,1504242962169978911),(1571,1135040711928217778),(1572,96768768655499),(1573,8043744303020015943879),(1575,1058472916629209118),(1576,129203220455454),(1578,7158183480145334190214),(1579,9298167934925336166493),(1581,601696894136758918143689146432),(1584,7084252339176946802713),(1585,7158129430351393734795),(1586,1080990919329906854),(1589,788217906391654539),(1591,8707921672960638042284),(1592,873794545648779402),(1595,98967590600824),(1596,981871590655615114),(1600,1135040711928275129),(1601,3579082729847037100063),(1603,68917073748281861346967709),(1605,1026923531391565992),(1606,118207299010680),(1607,981870489063325789),(1608,1099011914909573335),(1609,1094495120471548039),(1610,990912328102273181),(1611,8412557564211637756058),(1613,133603280773290),(1614,133603213639815),(1616,1040427732599791755),(1618,118208103432216),(1619,9298240006267967250602),(1621,127005942497455),(1624,15436333086),(1627,10604142622),(1629,66195846802871445708161179),(1630,1040418382992457758),(1631,8375664084311025746090),(1632,711652310518341665),(1633,1094495120404078731),(1637,16107069552),(1638,981870484633411611),(1642,15033327712),(1644,711654509138894875),(1645,14630674522),(1647,225322920576877649162462814222),(1649,12483190842),(1650,133051376934940),(1652,1008893184392421391),(1653,11806425149670160719904),(1655,216198623187435551),(1659,16913424579),(1661,134156727763131),(1662,1085463728873529489),(1666,7121285486749087408273),(1667,16107880560),(1669,837753100084912186),(1670,122408351372412926619615298),(1671,11806461196059701379097),(1675,1753191),(1676,14362476560),(1678,123315045737123898500644930),(1683,1134990677303369817),(1684,1134992876058189917),(1690,14362574876),(1692,1292591923102179354),(1693,32342160285446053338234894),(1697,1135040712532615355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576518 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6413782e90b71 0x308c675803506b6 0xef4395869d09da 0x20dc44a878f066e) (w 0x1ec201ac88f0966 0x4760ad816d057e 0x66408e8035049d 0x26c41b878f1126)) (q (w 0xd4409824e806b 0x1f0a01ac09b1126 0x26e3cf88cb14a2 0xd627686250069) (w 0x1cec1e984150f95 0x476111883f1082 0x2084037c3d300dd 0x66641380090e72))) (q (q (w 0x67211ac4131589 0x1a0459d419d819e 0xa4c06a845c857f 0x67606d8621033a) (w 0x320a1dec65716b5 0xf3e3d388211a16 0x2d42598aef0331 0x1884096813302aa)) (q (w 0x2bbc1e743ff806a 0x2d425983ff0312 0x1884096813302aa 0x67406d8009006a) (w 0x674577881e833b 0xd40968133016a 0x104034809e825b 0x258c200849d16aa)))) (q (q (q (w 0x104c27e86d31346 0x246445e404187a6 0x1ce467e807d02fe 0x1f2409281430082) (w 0x14842dc40699032 0x8d439c809f8526 0x208425980690f4e 0x1a641383d30c42)) (q (w 0x5640b480cb0f4d 0x205c4108069033b 0x2d401a8621025a 0x1e84020873280d3) (w 0x32fa020c7bb0f56 0x32040e98a1f0436 0x37432a80d5019e 0x1a6034823583ae))) (q (q (w 0x2bf21ffc1d916f5 0x10ae08481050356 0x1a405a8235103d 0x12cc310819880d3) (w 0x97407387f08333 0x1d143d982790566 0x116e5e6889b1072 0x13040a58d390e95)) (q (w 0x9e4063875088bb 0x39c577825d0646 0xacc5e6804108ba 0x20fc037873a8083) (w 0x232c037875288bb 0x2422d845d0082 0x664310812501b6 0x1a401a80b50966))))) (q (q (q (q (w 0x36c06783ce8083 0x188403480090966 0x4140d5406f816a 0x49664d8aef00a6) (w 0x1a8c14d81fb011d 0xd0c19087af0e0a 0x494098833f026a 0xd4159823b01ba)) (q (w 0x1bc0208069025a 0x49419180c68083 0x1be40f889301ba 0x225441b8621110a) (w 0xd405a84b30082 0x205c0ce88208083 0x19bc0fd89dc826b 0x1ebc06d86a303ea))) (q (q (w 0xcfc1a187e50642 0x37411d81250262 0x10409681350566 0x2d401a80690c42) (w 0x69408483668083 0x10dc01a853b0302 0x1fd405a8a9b0c42 0x14ea034c0410a32)) (q (w 0x1fd405a806901ee 0x10631180410a32 0x15fc3018a69034d 0x258c4e589fd0e42) (w 0x2bcc24e83350d92 0x1aba034c57707a6 0x4b626e84e1190e 0x1c0439085fb15e1)))) (q (q (q (w 0x15dc37a89d512a6 0x21e42bf41818822 0x10a409688210302 0x205c414882d00d2) (w 0x12cc4118827105e 0xd5c08e40698a62 0x2f3412b89030d2a 0x282c0fd89dd0446)) (q (w 0x4c10186a305d2 0xd0c09980090642 0x4940848323067e 0x170c06e80db03e2) (w 0x47611a8529025a 0x37453587150249 0x4140d7411d823a 0x1a408e8626825b))) (q (q (w 0x1a605a80350082 0xc6a08ec17f0eb5 0xafc49781050356 0x42409641818d02) (w 0x66606e8124825b 0x155c3a1803b0795 0x279400b8407082a 0x494191833f0686)) (q (w 0x8d4401827b01ba 0x12cc6438b6d0742 0x223441b88951112 0x36c38f4017911e) (w 0x12cc00b888500de 0x1a441b881f112a 0x940208035016a 0x14ec0d28180802f)))))) (q (q (q (q (q (w 0x2d401a80170a32 0x146438a8a6a8077 0x10401d80f68083 0x5c28c87f50a76) (w 0xc0c0c54017816a 0x10610d81aa8077 0x37409281310642 0x5bc29d40698566)) (q (w 0x14ea037c0b5002e 0xd2400b418b9656 0x13845b6818b0a76 0x2d44118017006a) (w 0x170c5c3406f80de 0x604340831b152a 0x2cc40344181843a 0x1b3c50e81810262))) (q (q (w 0x5c10e803509c2 0xfe41f7899480d3 0x114c22f8cfa8263 0x1a409884e90303) (w 0x612034c06f002e 0x3dc06a80dd025a 0x5c01a84dd1a86 0x13e201ac06900de)) (q (w 0x8840f8418588a6 0x3dc1fc83ef0ade 0x5bc454818509d2 0x1bc0348035002e) (w 0xd60b28316802f 0x5a034c21f03e1 0x2e5c5c0406f8c3a 0x141400b40f78f4e)))) (q (q (q (w 0x1e1c48b883e82df 0x1b4c1b18aec830b 0x1f020c5c3d314e2 0x1eea0cec8a102d2) (w 0x27c41441a7987a 0x258c3698a710a76 0x3e407b8a510012 0x1e140ba88270f4e)) (q (w 0x1164576409f902e 0x20a4538818b0da6 0x8ac0ba809f0c36 0x12cc3c2861d1042) (w 0x207c1e98817002e 0x56204fc0b5104e 0x2bb436984fd019e 0xe6c41240f78822))) (q (q (w 0x1d7c17985e31202 0x3dc24a83c50772 0x208430d81351052 0xf4c04f84e3162e) (w 0x207c4168817104e 0x5c05a84b31046 0x26340f88a6a813f 0x27c15986150c1a)) (q (w 0x5bc29d409f802e 0x252207bc0b5013e 0x9ec07cc0750646 0x20e444e87b30e6a) (w 0x35406e80b706ce 0x36c14580db0012 0x1bc05c84eb0262 0x27c00b861b0302))))) (q (q (q (q (w 0xd1c0cc406f81ee 0x9400b80f700de 0x1be1bd8a40802f 0x2d400b881b06fa) (w 0x2db46438a96802f 0x37406a81aa813f 0x2e648487c0816b 0x27a207bc2690011)) (q (w 0xcdc30341318242 0x1b41418948826b 0x27e267809e82b3 0x1aa20b7c8671166) (w 0x248a0c0c483090e 0x220c5c91f11ce 0xba4137822b8b72 0x9bc13e822a846b))) (q (q (w 0x33ac11a83588457 0x2d4133423586b6 0x100a11dc8671892 0x1884466427d8d42) (w 0x187446a42bf84f6 0x26cc03389bc8607 0x1b7c624821b04de 0x240eb80dd01aa)) (q (w 0x234c3bb82f30c5a 0x9442181650dca 0xd3c0c987bf01f6 0x287c0f043179456) (w 0x1a5449183028693 0x64c3df816511ca 0x210c3bb82f31056 0xd3c5ae88d3004a)))) (q (q (q (w 0x210c5158165062e 0xc5e0c987bf004a 0x204401282bf1085 0x276215fc6e503ae) (w 0x1efc0b082bf00ea 0xd3c3bb82f30326 0x72446980251086 0xafe37281d71022)) (q (w 0x20ac1ff842b0279 0x248c13780090646 0x1a541ae891506b2 0x19446a814d11ca) (w 0x5bc2868a1d0c3a 0x1b9443388b30322 0x64c3df8161062e 0x210c1a7877705e6))) (q (q (w 0x233446980fb004a 0x2924181416f8c42 0xbcc0c987bf02c2 0x251c46980251086) (w 0x1ddc0b0816f0f36 0x210c0c987bf069e 0x8ec004416f804a 0x2345b48695122a)) (q (w 0x19c31088cd02de 0x64c3df8161062e 0x210c1a7877705e6 0xafc46980fb004a) (w 0x245413786e6811b 0x23345b4869506ba 0x64c3df81610c42 0x210c1a7877705e6))))))) (q (q (q (q (q (q (w 0x23415f88d3004a 0x3194034851c82df 0x1c5c4d9826b0526 0x2340b780750012) (w 0x1efc07d86e5057e 0x100a046c3170326 0x12dc27e416f80ea 0x94421423b8812)) (q (w 0xc0e06a86de857f 0xc0a18bc9ab17b9 0x43464b430381ba 0xd8e0fa854a869f) (w 0xe43bb82f31379 0x227c06d80cf0f7e 0x3ec15f8353011a 0x9bc4d9806711a6))) (q (q (w 0xd9e37281d704ce 0x33c3df80391379 0xd4c046889f01b6 0xa4c3a743c5857e) (w 0xbcc4de87db00da 0xe41b1851d04de 0x87c62487bf0eee 0xc0c06d80cf0436)) (q (w 0x3ec46981d706ce 0xd4c046889f0dca 0x15f40a64303857e 0x2c00880de86c7) (w 0x1efc064877686cf 0x23444f816902f6 0x64c3df43cb857e 0xf3e0f182548327)))) (q (q (q (w 0x20421f7c66510fd 0xfe60c9830300ea 0x121c215c4830b45 0x13fc27e83e30912) (w 0x122421543e38802 0x38c1648b728857 0x19cc1798d0f078a 0xc0c40882bf0fde)) (q (w 0x10ac34a86510c86 0x1b4c1f1840d0812 0x53432986b511ca 0x14c41e583f90326) (w 0xfbc23280cf0eee 0x22c4432808d113e 0x38c17988d28607 0x13ec18186a7089a))) (q (q (w 0xf8c20684090856 0x227c43288b10a62 0x1ddc23282bf011a 0x194432183ef019e) (w 0x239436986530d6a 0x64c1e583f9029a 0xbfc1ec408d8dca 0x15a20c9c1d10aaa)) (q (w 0xf3c00f42bf83d6 0xc0e0888b56803f 0x280a1e2c01118c5 0x45425643cb843a) (w 0xac40558320879f 0x45c0578c068563 0xf8e07f884487b3 0x86c6048a030025))))) (q (q (q (q (w 0xfe60eb854287df 0x36606c80d30f99 0x2eb2215c2590011 0xc3a22cc013001e) (w 0x1f3222dc237045e 0x1204425445d8156 0x12562668016891f 0x2c3210ac1110429)) (q (w 0x138452a449784f6 0x12e41e98ac6893f 0x6f40e0829c8943 0x245403a8b64853b) (w 0x19c13e44e184f6 0x73c5c7826d03f2 0xc743f0831a839f 0x129c059843a863b))) (q (q (w 0x3a415740b388a6 0x11dc23c86a8855f 0x12a408d84aa88a7 0x300c1228ad08237) (w 0x2b42169c2d304ce 0x99223cc2f905fe 0x34406b86e10bfe 0x139e0fa8c48894f)) (q (w 0x534274c32315ed 0x30b403380b500b2 0x22bc43181451806 0x129c3de816105d2) (w 0xbec420877503ea 0x2b4417182e109ce 0x1e4150405988f2 0x6f410d8c4904da)))) (q (q (q (w 0x300405a8d0685f7 0x218c02c82f705f6 0xb4c18d405985c6 0xb8c1708059041e) (w 0x75c392405985ce 0xacc532405980b2 0x1464520405980b2 0x87432a81d71426)) (q (w 0x37437042d38436 0x56c3ce42e381aa 0xbee2f282f7908a 0x129e44780f51051) (w 0x1a1a273cc3b1071 0x9ec12a44eb81b6 0x1214074820489db 0x12162f3808c840b))) (q (q (w 0x301a278c4290945 0x13e600881170fd2 0xfb2282cd0b1819 0x9ec37343ed80a2) (w 0x27ac258452184de 0x5940ac454b895a 0x1586144873e82b3 0x15a615483e504ce)) (q (w 0x1dac3d9816109cd 0x9ec50840398072 0x15f62f4883489cf 0x211a2c8c21b0ad1) (w 0x1eca2d0c8d104f6 0x26ac62245a38d06 0x1d43dc45c396b6 0x1bec5e8889c8bb3)))))) (q (q (q (q (q (w 0x46408489ce8bcf 0x2c02e82f08bef 0x228c40a879080bb 0x273c41088851136) (w 0x1ea45f081848bf7 0x239407581488bff 0x179434a87c10c07 0x113e227872c8c23)) (q (w 0x49c09a82c704e2 0x16e432487210012 0x1fcc43580eb0c06 0x17942f487c1116a) (w 0x79c13782e9097e 0x16e6524833706b6 0xb1c3048239089d 0x1c840948127026a))) (q (q (w 0x229407586030c92 0x79c2dc87e30f72 0x17a419b8a4906b6 0x211425f85e50bd6) (w 0xc12093c5e50c22 0xd0c0928c9d019a 0x49c2f2879d10d6 0x4a60dd81c10cca)) (q (w 0xafa09ac4150805 0x2b6a11cc5a5075e 0x1f044f0869501ce 0xba40a2826f06ba) (w 0x14640eb865504d6 0x2bc02141458a52 0x4b21d7c2b31482 0x243c225851f03aa)))) (q (q (q (w 0x179423281450a2e 0x17620a2c6650566 0x113e33285eb0a2e 0x7443d7833f0f39) (w 0xd9c17f8c2e8a3f 0x28bc28f8655059a 0xc742f284650fca 0x1f022dcc6650566)) (q (w 0x1954174835911d2 0x76c096879c8bb3 0x16e407385d90c07 0x113c18e85190646) (w 0x179403381450012 0x51629486650566 0x17942f586031185 0xc762328665075e))) (q (q (w 0x4b41378c2d0449 0x26f439a8c9b0a2e 0xc8c3e088c30f3a 0xc7432a85d905d2) (w 0x5142f285eb01ce 0xc762328665075e 0xba41ac89470f81 0x27843d7444f8caa)) (q (w 0x147c3dc41ef83de 0x7bc16980090d86 0xc8c101844f0392 0x51418e8aef145e) (w 0x119409483af0a52 0x12642f285eb0cca 0x1794416869f024e 0x1af42de854c824f))))) (q (q (q (q (w 0x25a44d38981061a 0x12e448f80f50c9e 0x1df44b787c28253 0x1a5c472814b0f62) (w 0x6bc03741458d2a 0x326c153806f8356 0x30ac2168a4683df 0x17e296805e854f)) (q (w 0x37a18ec06d0ea1 0x82a06fc4390866 0x12342ae420b8022 0x9ce0888272889f) (w 0xf120c9c29b0325 0x64424f429b802a 0x7be39a81ee878b 0x1db224fc4811731))) (q (q (w 0x441ec451f897e 0x1760dd805c87b3 0x13021d4c4810751 0x270c5d0416782ce) (w 0x71e0e384588983 0xfba22cc1a30cb5 0x87413443ef8222 0xfbe03f83ee84d3)) (q (w 0x1ac13c88ef0295 0x72e0e589148a9b 0x15761a283410c7d 0x532132c11904c9) (w 0x9bc0794317862e 0x2eac0748a4481e7 0x16f623e8a748b73 0x20dc41c83690309)))) (q (q (q (w 0x1ecc54387c0830b 0x106620c835a86d3 0xcbe195832f1241 0x55a20cc26f0831) (w 0x22522ecc1550276 0x11c0a0409b8136 0x4ea08fc123023e 0x1964417413b9626)) (q (w 0x5063e188cb112a 0x180e3af82f31059 0x172a304c0f50f01 0x1762308c437056e) (w 0x48a08fc155023e 0x4404145d9809a 0x2c9c44a400d801a 0x187e179876a8c2b))) (q (q (w 0x21ca0cec19d1089 0x2b8a316c5d50c9a 0x1ecc44e874517a2 0x18de442889b07a6) (w 0x244a321cb250ded 0x14e640f8d0b0a72 0x19263d989a50f79 0x7343d281f50ca9)) (q (w 0x19362148b0e839b 0x20ba328c4890ec1 0x196e4da8785066e 0x11602285d9027d) (w 0x15ca09fc28f0ac1 0xa202fc56b00be 0xa604a80930312 0x1822b0c27b0011)))))))) (q (q (q (q (q (q (q (w 0x6bc2e5406187b6 0xf6c2558b9f0156 0x19763848433152a 0x13ec27f840d1a39) (w 0x24c400384588ccb 0x1d5c17987c0800f 0x199e06780db08b3 0x8ca33ac0db1949)) (q (w 0x18445fd4233875a 0x184630e87c2875b 0x1a744e5858d06ad 0x26222c6c72b0e4e) (w 0x288c65b87bf002e 0x5a340c7b70f5a 0x5c37246839446 0x33643c246a18742))) (q (q (w 0x1e2c26d46a981d6 0x207a271c4e30f26 0x21aa354cccd0d52 0x59423f46af8bca) (w 0xe9e01983a688ff 0x74432a81fd0a81 0x18d631a85a68d7b 0x2a5a363c27b0b4d)) (q (w 0x943c346cf943a 0x326a36cc2f30dab 0x13ea120c2490482 0xd6c1ac84fd0466) (w 0x239432586950da6 0x2282119c3290c9e 0x283c00b42498c3a 0x22840be87508c97)))) (q (q (q (w 0x1b6636c87548dbf 0xecc1da808b0b51 0xed628b80b08117 0x1c3c370c1db1789) (w 0x3ec1da851713e2 0x18bc28843b5923a 0x2e1403985370b7e 0x24a412a8423061e)) (q (w 0x824481868913aa 0x1dac0ba876080e7 0x5b43c842558eaa 0x1446358830e8847) (w 0x2fc229bc5e11089 0x24bc22545bf85f2 0x15ac51485728c5f 0x114462183968ad7))) (q (q (w 0x15ce16c813c88a3 0x1ac6008805b017e 0x128a373c02b14dd 0x1ac5b346fb81ea) (w 0x1de40b087c08dfb 0x1c5e47388f28e2b 0xd741ac826f1475 0x1c7e13d8a328e37)) (q (w 0x1c8e01280cf02ad 0x34d2393c5e10119 0xa6c004472d8e46 0x1d3e03f80088e8f) (w 0x1d9e25984ad1815 0x1db6605843318ad 0x3de137827b01ed 0x15c23bbcc911a69))))) (q (q (q (q (w 0x28c40a9873102aa 0x189c3bb878f12aa 0x14402a83530b36 0x143c2e382a312d2) (w 0x17341e68a07149e 0x15dc4c086050b9e 0x1e122b8c79d0f3e 0x18142e78571145e)) (q (w 0x15c02a879d1302 0x8d22b8c79f0aee 0x34d43ca85cf8e46 0x17043988a310bc6) (w 0x15dc2b886970e06 0x189c3cf879d0f16 0x15c602a83530b36 0x34d43ca80db0b9d))) (q (q (w 0x1e743c586970bc6 0x5540a9872c8b9f 0x1df42ea87848d2f 0x23943cd80db14fa) (w 0xd6c34a85e11a6a 0x26cc004827b0d2e 0x14402b80550f3a 0x1e5234bc3db0f1e)) (q (w 0x1c0e3ce85e31366 0x1e742f186970f29 0x15fa2b8c5710f2e 0x1cb43cb82350dde) (w 0x94c3c7850f0a2e 0x1e6c3ca8a0f01b6 0x1e2c2f085e31a6a 0x15c43cf859b0f3a)))) (q (q (q (w 0xc3c06d8cd88d2f 0x1cc3cb8b510406 0x1e3c3c4877f0d12 0x33c36c4073941e) (w 0x1cc34a83570db3 0x178c69a879b0f2a 0x9ec2b8879d0bc2 0x2ad2039c6970012)) (q (w 0x1e5c2bb81b10b1a 0x178c3cd879516a2 0x3dc38180090bc2 0x1dfc0398053009a) (w 0x15c43cf879d0f12 0x39c08c814480e7 0x1d4391825d19d6 0x1e6c06d82b30efa))) (q (q (w 0x1e143ce85e11a6a 0x1c0a07bc27b00e6 0x1a5c0a2c21b009a 0x1cc3c280f70012) (w 0x9cc5bb83ee80e7 0x263207bc21b0016 0xf2a154c3410552 0xd0610d856f00a2)) (q (w 0x90c07f851d04a5 0xd1430984c70682 0x3dc1548145063e 0x1e743c587930436) (w 0x18743c8859b0016 0x3334507879a81ef 0x1cc423f85e11a6a 0x1fc02880790efa)))))) (q (q (q (q (q (w 0x1e7407f89b3009a 0x1e1430e87910016 0x34d207bc07301ee 0x14745c2878f141e) (w 0x3fc50382530a1e 0x15c10f87970b9e 0x1e743c5820300a6 0x18743c8859b0016)) (q (w 0xc7a07bc0f700e6 0x26745a8861300aa 0xa2c0bd833c828b 0xd4c3ce82850517) (w 0x104407b80090f22 0x1ce039861d0f22 0x3de32d873519c9 0xc7e19182a98f3a))) (q (q (w 0xa2e3c883530515 0xc7c30e8791050a 0xaa218fc0730f3a 0xc7c20887910c3a) (w 0x167a154c0730646 0x9bc3ce8d350db2 0xa2c07f81d71892 0x2c3ce861d0f22)) (q (w 0xc8c07b82a90f06 0x1ce36a879d00e6 0x3de19187350cb5 0x302c3b680550e11) (w 0xa2c07b80c70966 0x1e742f08d350f36 0x186c3cf86210f22 0x1cc3cc86230f0e)))) (q (q (q (w 0x3de21b8d3480e7 0x3de07b82b50b95 0x76c2a183a51a69 0xfdc03980f70dfe) (w 0x7f463240f78f3a 0x7fc2ac428b8a7e 0x7c469a41ff8792 0x1e7467280f700e6)) (q (w 0x3de2f0879c80e7 0x20b2154c78d0ad9 0x86c5ba431f8b06 0xea219ecc5507de) (w 0x2044f34341876e 0x61c0604345835e 0xede365849c8183 0x9f2021c2ab0085))) (q (q (w 0x2f3a130c06704c2 0xd1c64d427d921a 0x28430488928793 0xaf40f38931174e) (w 0xd6c1ac82070546 0x269c34a830f061a 0x22d432788e512d2 0x1f0428c884511a6)) (q (w 0x16dc0a488c9004a 0x2282050c6e50f82 0x235c30e861b016e 0x81e01288450656) (w 0x10cc51b836b1535 0x3a407a879d1126 0x33c38a436b81ce 0x81a1f7c025108a))))) (q (q (q (q (w 0x14641b580a101ba 0xc045f540a18f82 0x329c0cb403b8076 0x2b0a0cbc21d0552) (w 0x12c425583cd0966 0x1b4c49384a8840f 0x52c42f88e5079a 0x3fa103c20701ce)) (q (w 0x14d2154c1d503ae 0x12440868c3f17aa 0xdae1228cbe8603 0xfde01287230bfd) (w 0x99c655836b0635 0x13422e436b83ae 0x16ac2d782a088bb 0x75c13380250ade))) (q (q (w 0x14403c8cab1806 0x1514130447f9366 0x11fc3e64261979e 0x354407447f804a) (w 0x266223fc02508fe 0x20cc05780b51352 0x9423f821f0f9a 0x3745fe8998815f)) (q (w 0x75c01280af0066 0x30a40fe8c5a815f 0x75c012881d04ce 0x2fc4123899c843f) (w 0xaac10f81f91722 0x9441d8bff0a2e 0x1fec4cb80af03ae 0x18ec0db40af804a)))) (q (q (q (w 0x265a10fc025044e 0x9f409a4227804a 0x1144a18786848f 0xa543258847106e) (w 0x1d841b3815f0c36 0x4c16682d505f2 0x13c0288289145e 0x1ea400680831892)) (q (w 0xac22e873b1076 0x945fa427d804a 0x20fc0fe827c88ff 0x75c113847f015e) (w 0x61213ec0250ff6 0x192c50780450c42 0xbe43b0836702be 0x28bc00982cd05aa))) (q (q (w 0x13c028804d0512 0xbc04180771892 0x2bc41d827d1362 0x89c23f800d0f52) (w 0x9439d87fb03ae 0x2074155813e805f 0x20ec01780459956 0xbe01282270ff6)) (q (w 0x75c6248c2d0f99 0x203a03bc0250ff6 0x268c60c883711b2 0x2f3c12387010732) (w 0x210420a85451882 0x187441c40838e76 0x211c42285f509de 0x268c36987011422))))))) (q (q (q (q (q (q (w 0x26c41cc8247026a 0x2bc41f826f0106 0x1fec113847f0f52 0x1cec0178841082a) (w 0x11fc0068077004a 0x12b203bc0250ff6 0x19bc4238837099a 0x53c5ae8a1101ea)) (q (w 0x1ae44d186570e02 0x1ea4057883f039e 0xbc420822b082a 0x205c40e825f08ba) (w 0xac43a80510caa 0x89c23f800d00ee 0x1fec419873b03ae 0xb441b4083804a))) (q (q (w 0x81440587871726 0x20fc30e88470aee 0x20d2016c8171082 0x283c09a84ef08d2) (w 0x239441b86b50da6 0xc5c5ae8b930ca6 0x2fc401688390cde 0xaac22e80510106)) (q (w 0xac43a822b0546 0x105403b8cab0caa 0x1ea4006802f1082 0x1fec0eb883308fe) (w 0x9439d8227015e 0x20dc5078834805b 0x281c4228b850bca 0x15c1cc81350d66)))) (q (q (q (w 0x32ac0198b9f00a6 0x7e40fa850f1362 0x20cc42082a1098a 0x1cec11380af107e) (w 0x9ac4d9823d0406 0x943fd81d7005a 0x36c0a687a8805f 0x179436e88350cae)) (q (w 0x104c244817909fe 0x188441c4077804a 0x1d84422873b00ee 0x2fc441d804505f2) (w 0x26cc11e802f051e 0x89c0eb802d04d6 0x1ea2016c0250ff6 0x7d42df402f80da))) (q (q (w 0x944074083804a 0x4fc06d802e827f 0xb6012873b005a 0x20dc08f86431709) (w 0x14c02b8cc30c96 0x1e440b89b30406 0x3540f881ef0f52 0x2bc41f80dd01b6)) (q (w 0x143c16a8083059a 0xaac65581d70516 0xa1c1468bf1044e 0xb401287fb0526) (w 0xb6012884507a2 0x99c62480b5101d 0x20cc3fd81d7005a 0x6345ad402d804a))))) (q (q (q (q (w 0x330c3d48be1106e 0x55420383d101b6 0xb401289dd0126 0x1884111402f8092) (w 0x1dc0af83631072 0xb406d87a917c2 0xbc1e880250e76 0x94410182250e0a)) (q (w 0x20fc0fd81bb0ec2 0x940e881fd17fe 0x11c42a0402f805a 0x2ba430d884080ef) (w 0x39c08483d306a2 0x440b8c9b145e 0x6f42db8531004a 0x20e016806b0376))) (q (q (w 0x2be22f860d0bbd 0x172404188370776 0x57c035814d00ee 0x2ffc41f81bd0e76) (w 0x36c3d4802d03a2 0x2bc2e4406b804a 0x1de00580df0776 0x51a000c0011631)) (q (w 0x24c3c38157080e 0x28bc0268109008e 0xb42988001102e 0x20dc01287a90b6e) (w 0x2f843e6806b00ee 0x20d406d80dd01aa 0x2ffc41f802f0bca 0xb417081fd03f6)))) (q (q (q (w 0x21140e881bd0ec2 0xcc4157402f804a 0x25fc39b88470f0e 0x175a035c83b1066) (w 0x1ac1c78391078e 0x441b80df0776 0x2ffc100883f0412 0x205c2db85311076)) (q (w 0xb43d481d10caa 0x20d406e80d50f9a 0x27bc423406b804a 0x2d444fd84b3107e) (w 0x42c02a87870236 0xa5466180df01ce 0x1f3440b883b1066 0xbb40b9809280ef))) (q (q (w 0x5bc356873b080e 0xe6423886b5026a 0x2ff43298c6f13ea 0x3d441f814f0a2e) (w 0x210403b88370002 0x1ac2aa81ff0aae 0x20d406e80d50f9a 0xb412885311066)) (q (w 0x195440b81bb0b6e 0x943d481d1005e 0x2f8401288450bca 0xf42017c025005a) (w 0x2114017802501b6 0x11b454e402f804a 0x1dbc30087191686 0x188404b848d0922)))))) (q (q (q (q (q (w 0x1de30e877a80d7 0x10cc553406b80d6 0x163455a86348107 0x2be2bb84150506) (w 0x163434e83550469 0x37e2f986050e56 0x8c0048c371039 0x2722011c26f04f6)) (q (w 0x47e30286990bde 0x37c011858d1266 0xcac3b985770eca 0x1cbc03280238ebe) (w 0xcac5568755015e 0xf4c2bb87790ebe 0x11b435e40af8ee6 0xcfc53585c90c7e))) (q (q (w 0xacc09289110686 0x1d942f0808d01ba 0xeac04641358ef2 0x2bcc2f087210852) (w 0x4fe25f83370ba6 0x2bc09f81350ea9 0x1dbc3b28a1d0922 0x142c2848779091a)) (q (w 0x18843ba86250ec2 0x1ac3b9861d0ef6 0x30fc2198300815f 0x27fc4f38008826b) (w 0x1d6c07380310056 0x2cd41e683d7087a 0x1dcc3b787090866 0x1d7c19587270ebe)))) (q (q (q (w 0x1d9450e8491026a 0x1d8428187790ede 0x18843ba85770c4a 0x1ac3b9861d0ef6) (w 0x8a09ac0af0ed2 0x18142e6872f19f6 0x275438087210b82 0xfcc54d850f0abe)) (q (w 0x2343848433079a 0x4d403983370bc2 0x1dd42bb80af0ed2 0x140c28587610ef6) (w 0x189430e85090c42 0x1dbc3b28a1d0922 0x1ac3b98779091a 0x32aa011c7790096))) (q (q (w 0x12143b8404b8546 0x2be174881c80d7 0x30ac07a842f11b5 0x1734041850d0ed2) (w 0x15dc50686050966 0x55438c86210eea 0x1dec195876f0eca 0x1d5c0b2872f0c3a)) (q (w 0x1d843af80db0046 0x1814599830c8107 0x30cc3b4857501ea 0x20c3b9851700c2) (w 0x1d7c30e877b0656 0x178c3b880dd0eb6 0x1d843ab877901aa 0x18638c80db02ae))))) (q (q (q (q (w 0x15d413d80df06ad 0x145c1298c330eba 0x1dc43b087750eca 0x2c22041c7790bc6) (w 0x12cc2f7850d080e 0x1dcc2bb8a0d0c0a 0x1a244e586950106 0x18843ba80610d1a)) (q (w 0x1d7c30e877b0656 0x1de406a80dd0eb6 0x1c6401181550ec2 0x240eb8c4880c3) (w 0x15dc2c6826f04f6 0x1cac34e80830ee6 0x35406e875b00c2 0x18843ba85e30ee2))) (q (q (w 0x1dec19587790e32 0x1863b0875f0c3a 0x1f6c2bb85170ee5 0x272c13781f90b4a) (w 0x75c3ad86991892 0x1d9419580d5046a 0x20e2a287750ec2 0x18431080dd00ee)) (q (w 0x1da203bc75f0e32 0x293c2bf83cd0e12 0x2ffc28789d50ee6 0x8d40eb89450d2a) (w 0x1dc30e877b0656 0x1843af87610eca 0x1de31087750e32 0x20c4d883a10d05)))) (q (q (q (w 0x188406e87650ede 0x1dc3af871900c2 0x20c24a877a8107 0x2d6a03bc71900ee) (w 0x29fc34a808391ca 0x1d7413d861d0ef6 0x36c3ab876100ee 0x18843ba80610ebe)) (q (w 0x32ec3174061812e 0x24137821d1592 0x2834675835b0ee6 0x193c47289810d2a) (w 0x10cc26781570292 0x1dd401187651926 0x36c3ab87610c42 0x1dec00b84b300c2))) (q (q (w 0x133c00b40778e32 0xacc132875a812f 0x170c0048c9301aa 0x23645078399079a) (w 0x1d540ab80eb0ed2 0x39c03080db0eae 0x1dc38c80970046 0xcdc04b875480ef)) (q (w 0x25e3bd876100ee 0x1d5404b809f00d5 0x1dbc3bd8077066e 0x1aa03bc7610eca) (w 0x1d9426d84df0d9e 0x5c03b84cd0ede 0x1482035c077099a 0x3543ad802b03aa))))))))) (q (q (q (q (q (q (q (q (w 0x242c2827b0012 0x94a03bc26f04f6 0x1dc44ea800903ba 0x202c2f1870100ea) (w 0x1da41e980771422 0x1d943b7841d054e 0x18406d87570ec2 0x15dc2ad877900d6)) (q (w 0x18743bd86210eea 0x161406e875a812f 0xcdc03b87ec81d7 0x14340aa81910eaa) (w 0x1843b08577012e 0x18743bd86210eea 0x7c203bc02300d6 0x9ec0048197032a))) (q (q (w 0x884037409784de 0x1dc44ce80d501ba 0x17842f18575011a 0x1d5419b80970fda) (w 0x1843b081550322 0x18743bd86210eea 0x4d603b87730ef2 0xacc21789a90681)) (q (w 0x30ac3bc85e1011a 0x1dc3b981350a1a 0x18401187650ede 0x19343b4407780d6) (w 0x258c159865d1352 0x178c34a808d0ee2 0x1d9404b835b0bc2 0x25e3bd83370eea)))) (q (q (q (w 0x47e1ad858d023d 0x9bc13d80eb0011 0x1dcc2bb80d5023e 0x6443aa8337012e) (w 0x1dc203850d02aa 0x18406d87570ec2 0x18743bd86210eea 0x8e3bc802300d6)) (q (w 0x37428b8c330eb5 0x2343b8877301aa 0x17842f185750aee 0x66438c406b823e) (w 0x59403583230eca 0x182c3ba87790506 0x1cbc141816500d6 0x18743bd87790046))) (q (q (w 0x1d8406d875700c2 0x1894011c6210eea 0x1ae5fe808c80c3 0x330406b80d10239) (w 0x63c3b5835304aa 0x25e5d3808c80ef 0x3082075c4510cb9 0x5ba08ec37d06f2)) (q (w 0xb4209ac6530d6a 0x172c046413f8a5e 0x53e0898662828f 0x5ce51789b30dc9) (w 0xc8c64784190535 0xacc1f7884511ae 0x247401282431936 0x4444498ca10dca))))) (q (q (q (q (w 0x39c45b81190212 0x37406a870e82f3 0x3ea0c6c91d030b 0xac136418f830a) (w 0x634055870f03b2 0x28bc0c7417982f2 0x1ad4130418f82f2 0x10540a686531396)) (q (w 0x75c45b8591119e 0x1d440b2826f00ce 0xb403f87c100f2 0x33c182419784a2) (w 0x99c0cb83208333 0x63c0bc817303ae 0x8740b9c179059e 0x204068870e82f3))) (q (q (w 0x5e41ec407f80fe 0x1ec03c870e8103 0x86c01581aa831f 0x2040cbc86b02e6) (w 0x22400681968103 0xcfc18c400d80fe 0xa4463b82f7055a 0x1f0412f8287051a)) (q (w 0x1c52044c18f00fe 0x63c03f88450186 0xec68241978c4a 0x2e040b1879d0ef2) (w 0x83c0cb88a1033a 0x22dc033808902e6 0x1fc3e081791192 0x343a880811126)))) (q (q (q (w 0x22606a80fa8077 0x143c5c28b670ded 0x80c1318089075a 0x63c01d8173031a) (w 0x343a8807b00f2 0x232403380811126 0x3603f87c102f2 0x2e2401dc60f1221)) (q (w 0xadc05885c710b6 0x1c8c17d801c80ff 0x1c8c4c440818f52 0x2240ad80728113) (w 0x1dc3b040898102 0x1ccc0b0872e81f7 0x5dc0b2875682e7 0x2d64464417382e6))) (q (q (w 0x3d4195830c82f3 0x63e195830e831b 0x2d72094c32b0251 0x2320cbc41312ba) (w 0x276c3e041cf933a 0x776219808c83b3 0x2320fcc2ab0119 0x171404641fd8b8e)) (q (w 0x8062e4808c83ff 0x1472102c5170119 0x16dc21f42258b6e 0x8ae217808c844f) (w 0x23211ec4310119 0x10dc04642478872 0x97e159808c84ab 0x232130c2b50119)))))) (q (q (q (q (q (w 0x16dc28d4263941e 0xa26520808c84fb 0x232147ca370119 0x29f404642919536) (w 0xa8654e808c8537 0x232155c6290119 0x23fc04642ad9656 0xace42d808c855f)) (q (w 0x2a5a010c0210119 0x236404642b58b6e 0xb3e2db839c856f 0x232168caf50119) (w 0x2cd404642d59686 0xbde57d808c85db 0x23217dcbf30119 0x311c04643019902))) (q (q (w 0xc66540808c862f 0x232198cc910119 0x29ac0464341993a 0xd5e64d808c86ab) (w 0x2321cec6550119 0x33dc04643ab8d46 0xf1e67d808c875b 0x2321ecccc30119)) (q (w 0x1afc04643ef8a02 0xa5614a808c87e7 0x23220cc54f0119 0x1f14046420b8416) (w 0x10c65a8808c885f 0x232219c5b70dc9 0xd94046441b8836 0x6960d2808c86cb)))) (q (q (q (w 0x2320e9c1d30119 0x16dc15c42438486 0x2c6058808c8573 0x23200bc0170119) (w 0x1cd404644378b0e 0x496092808c8873 0x23221eca5f0119 0x28bc046443f8bae)) (q (w 0x11a6617808c88bb 0x232169c2d30119 0x2bbc046446d97fe 0x12164b7808c88ff) (w 0x232037c06f0119 0x262c04641ef83de 0x127635e808c892b 0x232254c65d0119))) (q (q (w 0x73404642418482 0xcbe197808c839b 0x2320a2c1450119 0x10c04643c98792) (w 0x1146228808c8087 0x232050c0a10119 0xebc04644bf9652 0x27e2db809e875f)) (q (w 0x232022c0450119 0xbc04644c78b3a 0x136e2db8726805f 0x232075c0eb0119) (w 0x237c215407f80fe 0x157430781fc811b 0x137e0ee8c068857 0x4e14682870025))))) (q (q (q (q (w 0xa1e41f851f0f0d 0x48e05281230279 0x1da11cc2390b4d 0x104453a407782f6) (w 0x2d6c23e8a58851b 0x916122834c88fb 0x5a277c8e516b9 0x1b7c4224501899e)) (q (w 0x138e27186188a13 0x142e3ce80ef1125 0x26228bc5e50339 0x2ed204cc29700c6) (w 0x5ec21142978772 0xee463088388773 0x15f422e43b981f6 0x1f340278bf901b6))) (q (q (w 0x1c3420144238056 0x6bc5fd451b9346 0x147e33588a08a3b 0x211a29ac3d31125) (w 0xd522a1c65b142a 0x153e294852f0e52 0xcac19484e31175 0x14b429783930646)) (q (w 0x15dc06f81b08727 0x1fdc45b88ab0bc2 0x2514004861d18de 0x14b429585290a62) (w 0xe4c42b88550fbe 0x7140df8bf11046 0x1884457854f0386 0x22bc22187db0ac2)))) (q (q (q (w 0x6fc5f885290c42 0x83206fc1c3038a 0x133c61f41b1845e 0xf4c1db868e841b) (w 0x10a4444830b0972 0x125440083310546 0x22ac10485e10faa 0x14b4297800918de)) (q (w 0x208c19580df112e 0x6fc3fb8bf10a9e 0x14a445b81c50386 0x14a443d88a7128a) (w 0x2222185c61b0a56 0x1f5435b83310422 0x7241cc84ed0cfa 0x14bc294853f0a7a))) (q (q (w 0x2fc406f88970a56 0x22bc0e181c5037e 0x22ac10484430616 0x208c296852918de) (w 0x110a06fc1c30012 0x14ac29480df128a 0x37e012854f0e52 0x48609084cf12e9)) (q (w 0x205a0dfc3bf1309 0x11aa0e1c5430cb6 0x7161cc84ff0d82 0x5a108c4a51809) (w 0x37c1cb4227844e 0xe4e06f897e8617 0x242a1cbc0df1439 0x37c15043b781be))))))) (q (q (q (q (q (q (w 0x3e06f800e8543 0xb521dfc0df0e6d 0x37c39f42d581be 0x11ae06f8c2a8887) (w 0x1eba24ac0df1915 0x37c34244a581be 0x10fe06f843e89c7 0x321a294c0df1445)) (q (w 0x37c5b6452b81be 0x107e06f841e8a5b 0x11a20e3c0df038d 0x37c1a7446981be) (w 0x85606f8214869f 0xa9a297c0df1721 0x37c0f642a781be 0x14f606f856883db))) (q (q (w 0xcf2228c0df08a1 0x37c075433d81be 0x27e06f809e81d7 0x112121c0df0485) (w 0x37c009404581be 0x37e06f89768027 0x7205dc0bb026d 0x28d41ac413783ba)) (q (w 0xdcc1b886fa8a7f 0xc2c22f80ea8a87 0x81415684410662 0x10440ba8ac081d7) (w 0x1364428878911c2 0xdc41b784b3099a 0xe8429483ba82eb 0x8140ee82b703e2)))) (q (q (q (w 0xab6310836d04a6 0x28fc1dd80ab0d25 0x81415683970a06 0x3741b6862104a6) (w 0x1c8c54c42ad83ba 0x1a4c3d5810700ea 0x28fc1dd80e708de 0xdb41cb80df1516)) (q (w 0xeea083c7fd03ba 0xe8434985290952 0xab408382b701aa 0x41e1b681dd01ba) (w 0x12b2156c5e510d1 0x2122198c3db13e2 0x41e083845f855a 0x140e43485e310b1))) (q (q (w 0x3543494107820e 0x21b40ba83bb0a53 0x94418885d149e 0x238406e86b3140e) (w 0xdbc1b8810710a2 0x117c0ee837510c2 0xf641ed843082eb 0x5d4102841b0d26)) (q (w 0x21a42f1885901ba 0x2df43fe417588be 0x1cf450d80750a9f 0xdbc073804d02ce) (w 0x1eac0b4817506e2 0x41c42880251062 0x1cf42e1854e8aab 0x15541318051032e))))) (q (q (q (q (w 0xdc41b787ab02d2 0x41c42880251062 0x46a083c3d902ea 0x12cc1dd8c31095e) (w 0x77400880db020e 0x41c06e8528820f 0x1794424410788be 0x65e310885082eb)) (q (w 0x2144191816914d9 0x36c31084390f56 0x35406e886d0d26 0x213401288310c36) (w 0x21a40ba8869020e 0xa8406e843a82eb 0x2d1c10c83950d26 0x984221858b17b6))) (q (q (w 0x814541810703f2 0x1b1425c81968433 0x1140e08c6f0aea 0xcac10c82fb062e) (w 0x20c41b9837110da 0x2064083884d004a 0x70630d820502ea 0x3544d98c1b0f55)) (q (w 0x80c3fe816902fa 0x1bcc19d80c71092 0xdd41b884b90bca 0xcac083884d06e6) (w 0x21b40cb80251062 0x20640e0885d0c36 0xc020bac86902ea 0x5d4281417d997e)))) (q (q (q (w 0x104403b85bc82eb 0x20c41b8836f10a2 0x1d8c0ba8861004a 0x216402089b2832f) (w 0x1cf42f187fd00f2 0xc8c0b081590b86 0x7bc3b186930f56 0x33c06e80d501b6)) (q (w 0xdc41b782ad1092 0x2184012883106da 0x63a0acc86902ea 0x18744d9886d0406) (w 0x18e407a80251062 0x218447088510d9a 0x1ad462287fd02ea 0x41c42685430d92))) (q (q (w 0xdc41b781591032 0x36c3d5418f8a06 0x3240cb418f831e 0x63c22f41979092) (w 0x1aec0028bce831f 0x17ac2f2808d0e7a 0x1a4c4248c6b1462 0x60c06880d701b6)) (q (w 0x20c41c1837f0702 0x1c0435c867f004a 0x3bc3c480e71346 0x150c3d583730946) (w 0x19c20286b3134e 0xdbc0ba8861031e 0x2064083884d06e2 0x65c3d5408d82b2)))))) (q (q (q (q (q (w 0x56440c808d0a86 0x1acc4d38107109a 0xdbc0c78067080a 0x122443440ef86e2) (w 0x32c3b18077051a 0x1eac046885101de 0x101435989a70a86 0x56440c818f00ce)) (q (w 0x41c426817510c2 0x94418837106de 0x1dc2f0886880ef 0xd74079814c80ef) (w 0x6a2046c69d0cae 0xd7c08e82fd022e 0xe4415040ef83aa 0x4fc5ed858f05aa))) (q (q (w 0x7cc10281ff028e 0x3ce0e7806b055e 0x10c0f68bdb05a9 0x7cc10283910456) (w 0x3ce079806b055e 0x28841728b4503f9 0x8140e780ed01e6 0x4400a82af00d6)) (q (w 0x15641c782f681e7 0x7e421782b31442 0x3cc02b802100be 0xabc0f98205002a) (w 0xf7457f405f80d6 0x156424f838f075e 0xabc0f982050a66 0x188402f806b03ae)))) (q (q (q (w 0x10ec30e82a080bf 0xc2c1d083dd0022 0xddc10280ed0862 0x156418c40f380be) (w 0x3192083c5990376 0x18842cc81bb05ca 0x3cc15980ed039e 0x6e2076c61d040a)) (q (w 0x312c18b83a504aa 0x2d1c1c782a10e3a 0x187402f8377040a 0x86076802100ae) (w 0x8140108395168d 0x3ce31082f68043 0x842b3861d072a 0x11c4625411d81da))) (q (q (w 0x47430e805f0542 0x18741c780f280bf 0x17c07680210ace 0x35c0bf87cc8043) (w 0x36c1fb405f81a2 0x1e1c30e88390976 0x156c1048287108e 0x3b642285e5003a)) (q (w 0xc0410281f11239 0x4140e940f38682 0x164c68c41058212 0x23c06e802f1312) (w 0x7d40fd80090a32 0x3cc0be830105fe 0x4140158341001e 0x4ac097833f0686))))) (q (q (q (q (w 0x4241ab83c90646 0x23e40a5400f8202 0x23e2088a78805f 0xc2a079c221169d) (w 0x2ddc0e34105885a 0x47610e83cb1812 0x522095c3690ead 0x57c3d4412f948a)) (q (w 0x4fe0b987610e76 0x5663d687e70ec9 0x5844518625108d 0xe5a0afc7c302c6) (w 0x5ce0ee84a91516 0x34406b817f12d9 0x5f64ea8b8482eb 0x1aa0c7c6b90589))) (q (q (w 0xf7a018c031074a 0x106c51f84b1040a 0x65e0558011048e 0x65c2f482e310f9) (w 0x3541f841978022 0xd640f3809c8383 0x27634e863906b6 0x248a0cbc1970381)) (q (w 0x23420e0c4b912ae 0x153400441c78c3a 0x7e603b838483e7 0x1a9a0fdc077070d) (w 0x1dc4c141ff80ee 0x91e03b865e8433 0x3432078c07701e1 0x1dc68e426180ee)))) (q (q (q (w 0xa3603b83e6850f 0x122a0c0c0770301 0x1dc22942ad80ee 0xb5603b8664858b) (w 0x28e2119c0770465 0x44419e407780ee 0x3e007845c85c7 0x9442082f3119d)) (q (w 0x7bc2748b5a85ef 0x58417b82fd81ba 0x36c00487750f7a 0x944208059019e) (w 0xc660a186a885ef 0x17a113c2271809 0x8840a2405f804a 0xcee0b1847c828b))) (q (q (w 0xb8a19ec0250a29 0x77425542e38016 0xda62f088d686bf 0x97612e80e7005d) (w 0x211c17ec2fd12f5 0xdb641782e9004a 0x1542fb84310135 0x235c4b680ff0232)) (q (w 0x269c22e800f0562 0x2d6c361864f0406 0xdb41ce83410392 0x20bc03a814309ea) (w 0xbcc230897a80ab 0x18842d088d704ba 0x211c12f80551146 0x1564178075004a)))))))) (q (q (q (q (q (q (w 0xd0c19f83ab0fed 0xd04061812501e6 0x26e007886f073a 0x1fdc11f80cd0249) (w 0x3c04d82f905fe 0x21bc0b080890ef6 0x26e01288470286 0xc0446b82050cf1)) (q (w 0x97606d897a81e7 0x25ea02ac0550011 0x21bc1b5821b016a 0x221b6c51904be) (w 0x9743e1836d05fa 0xc041748025108e 0x3ce41780f3105e 0x7ba02ac30700a9))) (q (q (w 0x13c40a3425d8682 0x9bc13485190c2a 0x22544d3869506b6 0x994026864f11ca) (w 0xac4073896d0292 0x32ac169832308ba 0x211c12f834104ba 0xc1c0798055004a)) (q (w 0x3ce18380f280ab 0x228c46b876716c5 0x20143a981751462 0x80c10d80570012) (w 0xc8c088877b0642 0xd0412e896d0192 0x1543e180f301a2 0x156012884704be)))) (q (q (q (w 0x3441a0898f12d9 0x26c3e1815504be 0x5ec45140f380aa 0x324355877b1706) (w 0xc844f08713009e 0x94423825f10de 0x3cc02a809b0f86 0x43c06b896c81e7)) (q (w 0x26c3e180f30222 0x7fc375405580aa 0x1ac48e409b8aa2 0x1ac06e829880d7) (w 0x1ae06e81d50066 0x129c19185e108fd 0x1a6c0a48b1d01ce 0x58c320864511ca))) (q (q (w 0x3ce01288410932 0x129c2f082f71a0d 0x2b5a0a3c4990f7a 0x8c40f484b7096a) (w 0x1a54369835d09f6 0x2b741d888e50592 0x38c0a38a790292 0x1ef40b180f301ca)) (q (w 0x39601288410912 0x6bc1fc8aff0451 0x3ce0d5837906ee 0x1bc0a3c4db10d5) (w 0x81a079c1ab01e6 0x178c43541638822 0x5d60d580f30db6 0x4c2090c12113d1))))) (q (q (q (q (w 0x5d20d5c97509b2 0x6605a80dd0032 0x303416183b3057d 0x1a54369835b06ba) (w 0x15441468a7a816b 0x2d20eac28104fe 0xd6c2d485a7046e 0x2394001869503aa)) (q (w 0x1a94374814b073e 0x86412384b90936 0x100460c823b09fa 0x1ae436e870b0806) (w 0x1044243848316ce 0x6cc5af89488007 0x239434a82c7146a 0x6ce0a6864f1302))) (q (q (w 0x7561378b7310e1 0x8020f4c5e10339 0x1daa10cc2d70596 0x113c247422980c2) (w 0x138a118c38b08ca 0x23743a2423787ae 0x1cec0b58786848f 0x1464148426582e2)) (q (w 0x1942b983c484d3 0xafe05f83c48563 0x9ac13681f50a5d 0x9b6012841683eb) (w 0x109409080ad054d 0x124c30e850d083a 0x5940b0801b0046 0x940aa87cd0da2)))) (q (q (q (w 0xeea00dc4cf01ba 0x16c09c86b108ae 0x42c61880cf027e 0x940aa84cf0036) (w 0x94044401b84da 0x55a00dc01b054f 0x252a163c025018a 0x6c21a82c7099e)) (q (w 0x133c255401b84da 0x3640288a24858f 0x1cc25884ab02da 0x940658061058e) (w 0x5b412640d988de 0xb1e06980dd0dfe 0xb1c065874d02e1 0x1d3439d42c782aa))) (q (q (w 0x1f34065806102d6 0x37401282c70f0e 0x12b20b5c15501a6 0x4ea163c4cf1526) (w 0x32c26780bf0c3a 0x11bc0b582c70372 0x9406c837b085a 0x2fe0aa80d301ba)) (q (w 0x1f743e6817b0499 0x2fc06980dd004a 0x1d340a840d38036 0x9406980cb02aa) (w 0x20fa00dc01b017e 0x7dc01e40bf81da 0x1c52048c091012a 0x9411585370bc2)))))) (q (q (q (q (q (w 0x31441e0409581b6 0x1ef4195827b0c6a 0x58422c87150f4e 0x1ea409a892a8197) (w 0x26cc1cc80090196 0x14c04a83a908e6 0x36c0af802501ce 0xd34122805c812b)) (q (w 0x25409e813905b2 0x940ab805b02aa 0x441f405d81b6 0x1ea440b88370a6e) (w 0xea406589d10a62 0x2416c8457069a 0xfb403c813d0272 0x57c02e80670bb2))) (q (q (w 0x18430e84dd00b6 0x6c012815502ae 0x1084212840701b6 0x541cb846b0022) (w 0xce2000c0cf083a 0x17606e802501aa 0x1740ac84930901 0x606d8001004a)) (q (w 0x402ec0cf027d 0x9420b80db004a 0x94272400181b6 0x2040ad80f6812b) (w 0x32e38a88448103 0x176409c82b10151 0xa4403282550122 0x14342468491072e)))) (q (q (q (w 0x37428c8433002e 0x554000861d0036 0xe40ac813f02ae 0x4e2054c02501b6) (w 0x2b42ec80d38d62 0x294488820a81b3 0xe5c032809101b2 0x5c286848d0922)) (q (w 0x430e801b01ba 0x4fc0ab862102aa 0x9406d803902b2 0x252052c4330152) (w 0x124c286409581b6 0x2942198017012a 0x256000801b02aa 0xad404f80810d01))) (q (q (w 0x940aa850d002e 0x123c00080db0036 0x34a040c09508ca 0x92c2ca409f809a) (w 0x178401083e107fa 0x1884048809f0246 0x1234248852b00ca 0x187404083970196)) (q (w 0xe40ac8157027e 0x36c0008095019e 0x37401281550036 0x31424081b88003) (w 0x6e136849301ba 0x6b463b85e1062d 0x187406281b7035e 0x124c06e8465091e))))) (q (q (q (w 0x6d200dc01b04da 0x119400d848f018a 0x6e136849301ba 0x35436881610f99) (w 0x6c136806101ba 0x14ac069401b804a 0x18602d8015091a 0x143409c845708d5)) (q (w 0x133c26e82268103 0x1a8429640818102 0x184040820d08e6 0x554008810900b6) (w 0x6c00a813f0002 0x9b401280e102ae 0x118c29b83c68123 0x244286813908d6))) (w 0x42402d80610102 0x5540708157027e 0x4400a826d0002 0x48c0250036))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429929505),(1,10962522410937311888044401098057254190921757696014),(2,36271648864107700828045351),(3,2312457168329683110406533138440232),(4,1425454),(6,102816082419832),(7,102815746990194),(9,810745251450986635),(11,121510666362994),(12,14429806730),(13,118208104316961),(14,1753174),(15,50180425894265383641185104880162127906),(16,1058472921126355058),(17,1013428126544494616),(18,193),(19,109962371203209),(20,515043206896254627164032450700),(22,15502671918),(23,19647110820264355939172366),(24,1058472920454586482),(26,1288065229636452369),(28,1008911880251703329),(29,16443408573),(32,7158178969948368552070),(33,8338910223695376171122),(34,1085494516138762354),(37,127005942472755),(42,138551015473266),(44,131953946124400),(46,968379483605303329),(47,87421711687744),(48,4564079491784342169967157050482827),(52,1058470721431658667),(53,15772016775),(55,6899852479377263607922),(57,1277980),(59,2535548817784198423395765091368994),(63,124257364500594),(64,37388918904394483070578185099814248588),(65,227052305514527),(66,648596970684858415),(68,105563720744993),(69,279801350429790208583092281358),(70,130872677081342682534772767),(71,4169401058202872963098),(72,968360785598488601),(75,1017933926738837618),(76,72845455256526777952116872),(77,297137347494842347175700660264),(78,8782565638935674197615564604915744),(80,579425459552997396244916035616),(81,79172890648591),(83,1058466873409495179),(86,76171182131329593450250374),(87,127005405601849),(88,124255217016946),(89,121510397894811),(90,560805281397815644977810959200937048293408),(91,131956831469665),(92,76169189536171569044668448),(93,56826191963904516446953612),(94,66196547657538609962229900),(95,70729244699791685132443695),(96,1013406134097363089),(99,37783396411922745173442592),(101,864778000075259937),(111,8302030249098034733250),(114,594258975891473832132378820633),(117,72846451641947976141127794),(119,8670987648568349024423),(120,15089702383366206349318),(121,1040425531965784198),(124,6973162020229423038495),(125,1008911879848075288),(126,19647258443769735723343901),(127,126452830773345),(130,8080642294216836841666),(131,5111761502976603751697256352907378),(141,66499000698567076326113426),(142,1058448728514576526),(143,309521583996838996413585424416),(144,1013430325769355422),(146,7158183480144126066802),(147,58034269075629479643529248),(148,2535585955985303166299219354181646),(149,106393736979084699435794462),(150,1022419930287661190),(151,2213875024315052974106),(152,986395533261389980),(155,120410684145750),(160,41875428490870182496116642493294305312),(162,9335110974215608688754),(163,1597555),(167,986384536400289931),(168,1008911879848984609),(174,3579078221848289452046),(177,66196436765371991681392654),(179,436899743470403601),(183,1504246260704862239),(184,702645114417717281),(185,71032693928104962286960754),(186,94018043199622),(188,4746393368536256137195623459061777),(190,1860045476553515050),(191,87421711687819),(192,15052993577442018426905),(194,14429536376),(197,309512515282083774287235506190),(198,94905288935630121780789279),(199,130576975463104840372322318),(201,1085494515131949201),(202,1058442681200550027),(203,131956093378672),(204,968379485417537704),(206,1008911880251441185),(210,1135031363461767282),(211,1053962170175938590),(212,873790146729820294),(213,1139531115335729310),(214,873796743799586950),(215,124804368777350),(216,10994750418568285085706),(217,556769080831991280749670487092035387121678),(218,873791246241448070),(220,873797843311214726),(223,777497074727710497187314499610),(224,309514329630138468605683499040),(225,1135012671697158205),(226,60147638590542702562639904),(227,131956495843440),(229,34155733468816078933450784),(230,1058448728514699378),(231,1062978720179241074),(233,9298001266553543245938),(234,1000325373997522221778801664034),(236,711652310518538270),(238,120410953375858),(239,37783101309053563839152154),(240,8633913992795529773222),(244,1008911880251400225),(246,98967590600871),(247,103366643466354),(248,15235473546),(249,52590671500199523250290705),(250,833264898855452814),(252,307039356319764441765379637276),(253,1805998431794724936),(254,134155586650226),(255,1824012830304206920),(256,134154512908402),(258,129208120270962),(259,66196436693305051794628622),(261,16375767154),(264,995413179554685074),(265,1302614),(266,1139513521337524363),(268,115461137539186),(271,70729318621927653019566214),(273,1080969473349263407),(274,15705333875),(276,118207701319704),(280,123709488128120),(281,47688082829932397421023843468236267546),(282,96722588838692842268753952),(283,8080597252170094690443),(284,61146921975065661993044060364001869858),(285,1585320401255899168),(286,120410819158130),(288,102815948185714),(289,76471457961125669351022706),(291,9298167939322576871440),(292,16979525728),(295,126458467917914),(297,1080990919330119855),(302,103366643875954),(303,12550824050),(304,14942425704640249831496),(305,986406529451376754),(306,7084252369418885275673),(308,9298212981920484704370),(310,123159732011041),(313,842260551895662620),(315,19647258394225192691089440),(318,15436898419),(322,36574175444396339576037408),(323,15053106169082507141192),(324,124258908332146),(325,1080990919330046118),(326,37480722275694266527842348),(327,1017933926604423282),(328,1135031365140103282),(330,1049459124130234482),(331,127008157278374),(332,1753203),(333,1058448727105167474),(334,1080969475833340078),(335,10604453918),(336,9298217486069867888754),(339,10604478497),(340,96218475602017),(341,1139534964968824946),(342,297135835857889432578000748568),(343,1058473471284658290),(344,557139516162480238034152538257),(345,124259109585010),(347,986407080079966322),(348,1040455771220156531),(351,4564067109362372636890783504547985),(352,4427745561524495343667),(354,15052993577442018517068),(358,12685058214),(359,70730278001254219290083443),(360,8486344548203460100210),(362,123323420671525002857349152),(366,1884319),(369,873801143792427147),(374,990912325082046578),(375,96218408640561),(376,435805674616520401644369838214),(378,4427475311459307946008),(379,1080982120619196528),(381,1135031363327901810),(385,1058448728715944075),(388,6491118808599484406086204083363854),(389,116561924391106),(392,981871590654828571),(395,1135031362992357490),(396,981886983817388059),(398,79172890517519),(399,579412159856177469099264671770),(406,37782510941179011878092831),(407,309519467786282299260091490318),(408,1058470172011749515),(413,3579060207450853728281),(414,873785748683309190),(416,102816686334066),(418,579424551788798115483334361226),(420,579413973687921528972961431704),(421,37783396411922745173434400),(423,986391134141218973),(426,134155586723954),(427,103366643761266),(431,990912328974418034),(432,911220587444230069240163860512),(433,1771099123350495289358),(434,72846451475274652586131570),(435,117658348617867),(436,16912449651),(437,8523418181985509957802),(457,1139532216458084546),(459,1013429227600052418),(461,127558852591662),(462,102816686588018),(465,131956832133217),(467,14362935495),(469,9298212958279105323122),(470,16913031282),(471,1017933376915988594),(474,129206978830456),(475,1080990919330169030),(476,1008911880117485601),(477,1053963273782313099),(478,238047421792287),(479,995415927595483293),(480,8855491084563197567006),(481,13087531094),(483,134154512982130),(487,990912328102273183),(488,117660630065216),(492,986406527370879090),(497,1035933476404863040),(498,132502896591017),(500,4612122915974116999197),(503,1017916332270895218),(505,1058449279075852402),(508,127008761233583),(509,11142315338119512449055),(511,1040428282691068039),(524,1058466321505869938),(525,124259511984242),(527,1085484072456175761),(529,7084391984855759577152),(531,9298140900131283918875),(533,9334903784442890092658),(537,1884275),(539,1053963273782337650),(540,103366643507314),(541,981902380739747986),(542,1139539910891774066),(543,69823546729544850863652978),(544,1085496717980950733),(546,14429388824),(548,12987034802380415344672),(549,1058448728716075162),(552,8671010165468115255410),(554,309519165923789298674753200160),(556,711652308370792478),(557,1414190210337841178),(558,102815746965618),(563,8080381054647694049400),(564,8043744285425212391538),(565,1013426478418247825),(566,1058473471284396146),(572,1080965626938466416),(573,1085496714557874315),(575,103366643630194),(578,1032495794575179479080858001434),(583,14497112150),(586,102816351092904),(587,34155991687204313848209440),(590,1040440378124476530),(592,4612167956919937654801),(594,98967590625448),(607,1058466321505804402),(608,1044962122311319761),(610,127008761061545),(611,8671010163816297185394),(623,8634062633022300176498),(624,34154552733070276901994527),(627,111225787599529898595065903),(629,15033688160),(630,11142342363015744405542),(631,227051298873361),(636,1053962721878720659),(640,1013431426622922866),(642,106392334999492059604664352),(643,109412398870107955571154991),(644,1008911879311917089),(645,981870488727281691),(648,37783211921946417352228890),(649,194621209362531),(651,1008911880251170849),(652,15705358563),(653,1022629754909434637268208181262),(654,8523359623643334262918),(655,1135030266030391389),(656,747675611052908593),(658,34154552733070276633559054),(659,1080983763846643793),(666,119854821367883),(667,12885844032),(668,4422025853234471582138152127823903),(669,15436562490),(670,8892172915076358291622),(671,8296297847301297351307029624668192),(676,13577312604388730609711),(677,76170591763467142023053466),(684,131957033337000),(686,1139535512979595432),(693,581900130225930512271197724686),(701,1753209),(703,13356005721448725102683),(704,4612194984013112664081),(708,6862891440529069260833),(715,1080994218401956011),(721,9298167939323516395550),(726,72544072590559982507868294),(728,72845455256526777952116878),(732,18136064199188913963900942),(736,1657386792527601681),(746,10551947470166701637663),(749,13356005721448724906026),(750,123155503587415),(755,131956428898385),(758,1837534626316075094),(760,309519165923789306921090285597),(765,623992510225402346361575964719),(766,1020099166546597742856454406176),(769,837753097937174585),(772,12765628834200420835359),(776,123705662341150),(778,1135035763588563019),(779,9039899997201130422428),(783,8264825958692135903289),(789,15771877406),(790,2292179709580933125888004757651487),(792,32340979549718945017839630),(793,15089887040847405711394),(795,4868357728522675850199276651282458),(796,3547451),(798,127005002678318),(799,124806650757288),(803,27808651491859996669722653),(804,594278924532448435928868044814),(808,7084234337974791905344),(811,3547423),(812,282282671486287045049010356255),(816,1801505829297111126),(819,118201862529054),(820,13355929156955920621615),(822,11031603344631304355874),(823,1008911880251637793),(824,15705358442),(825,1819520227806593110),(826,14428651544),(827,2535566137458255851763176300560398),(828,138553901154425),(829,3481903),(831,3547439),(835,15034138720),(836,3383611),(837,14631485530),(840,1711498158918041660),(846,3547457),(847,12885614656),(853,76169411027718040785748122),(855,1597527),(858,3481935),(865,1734183115005916078094),(867,13577312604387119996975),(869,3514715),(880,15503999111),(883,986376289995956359),(887,2974017),(888,2973999),(892,8670811983992216232071),(894,1950084479322415121),(898,1053937981860438159),(899,3948044635120968810538),(903,80273610948728),(904,11677196303),(905,106664104812682),(906,711652312061845537),(907,1445705512124678175),(909,792352958149339777467081490464),(911,279805884528870633537433624608),(914,16108011632),(928,1040438178899812490),(931,96767426256942),(932,8043483061248158343201),(934,986376289995858059),(935,87420772114478),(940,8523269561547263983754),(941,684627416971264024),(977,11806208973589243494429),(999,3948017612971300880415),(1000,29319845722916825407553565),(1001,132503030833198),(1002,117659825176744),(1004,981864992377716826),(1005,1080990919329964200),(1006,1008886590141939808),(1010,8633918497494601515146),(1014,34156139261156903793066016),(1020,9298240006267967611082),(1023,127008761258119),(1026,2398346971401226027025),(1027,127008761258150),(1028,29319845722916825340444701),(1030,1080990919329906734),(1031,14362869824),(1038,127005942481071),(1063,707150362641645626),(1080,127005942480942),(1081,13577312604388260847663),(1082,873799492578656390),(1083,1080969470195408960),(1088,12765709907790813421594),(1120,67705232969259177191153689),(1122,8265123235304366096417),(1137,132501755133982),(1138,3383583),(1139,2629919),(1140,176473763995674),(1143,1292568831210160160),(1145,1288079525166710815),(1149,8264979067335235330075),(1153,3383599),(1155,194065950040078),(1159,1058448728514674830),(1160,138554908508349),(1161,12987070831177367224352),(1162,11806425149669892284448),(1166,1884374),(1169,11806479192865622130720),(1170,990912328101912715),(1174,1044962120431952007),(1184,37783396411907901430693917),(1188,2398346971950310744078),(1193,3514721),(1196,37782510941170765541007377),(1199,15704342615),(1204,3416379),(1205,2580767),(1206,1134987379708313724),(1213,16913186940),(1216,3416445),(1218,14362820666),(1219,10603913246),(1220,14362591262),(1231,19647258394225192422604814),(1235,3416411),(1240,127558852591791),(1241,127005338452110),(1245,15503745190),(1246,2398328957551801262094),(1251,8486340030308973068315),(1253,3481969),(1254,3579082725447983947802),(1255,1135030266030686301),(1258,3383659),(1264,102816753819802),(1265,19647258394225192691040270),(1267,8633913992245169733770),(1270,1053944579064004651),(1272,129207784136843),(1273,981871590655615111),(1274,129207784038539),(1275,1139543212648317098),(1279,32644945066126123295170586),(1282,9664618512),(1283,3416427),(1288,13577366650333239574576),(1304,1013397337668722827),(1306,123617277192009961460531234),(1317,986391685037965471),(1319,13356005721448725102666),(1321,1058449279075721355),(1325,29319698112917294823981070),(1331,1139539913509396685),(1334,37783396411922195417628704),(1335,986376289995956366),(1336,1585329197751697440),(1339,1058442130840871051),(1340,3579064711049474465818),(1341,1657386792527921249),(1343,11806479192865622065184),(1345,132506655146153),(1346,1585333595798052896),(1348,166029410197518),(1364,126458870571104),(1367,9298212957725321977899),(1371,8265109735504090824902),(1374,109411734719749163661615131),(1375,15235014794),(1390,2398346976348357255194),(1391,37782289463144991978422303),(1394,4169297444625050714129),(1395,123159664853081),(1404,1080950778497736734),(1407,8670987639222433071242),(1408,9298212975316300472413),(1411,1878069771875745852),(1413,120960976511003),(1414,34155991687204313848217632),(1423,123616834470152191827386402),(1425,1085494518957662409),(1431,127008761372807),(1445,1711489362825216060),(1452,309519165923712737481087778833),(1453,157233317150751),(1454,157232310509585),(1457,4464548965583463874585),(1459,238046415151118),(1461,15436611648),(1463,29319808829428677921341469),(1464,11806208973589042167833),(1470,1085463728873414798),(1471,1085463728604979342),(1474,1630361895557619754),(1475,8670987648018593210506),(1483,837756396002205711),(1487,106664641511558),(1489,8633913992245169840270),(1493,10551803340134145040398),(1497,32644945066125572801159182),(1502,1053944575439527979),(1504,1139531115805270173),(1508,1621361843598065703),(1515,8855274911783164182555),(1516,12987070831177165439005),(1519,1945617167941189646),(1520,864777994169081871),(1524,986391134678106271),(1531,72844938756707060769087634),(1532,7084391984856363483200),(1533,1040455773099180166),(1539,1053962723422060682),(1542,1585329197751664672),(1544,981868288160776281),(1548,1504261105521393678),(1550,1585320401054203921),(1558,11812593799),(1560,1058466873409249419),(1561,129758144512139),(1563,1053944579802652841),(1572,96768768655499),(1575,1058472916629209118),(1576,129203220455454),(1586,1080990919329906854),(1589,788217906391654539),(1591,8707921672960638042284),(1592,873794545648779402),(1595,98967590600824),(1596,981871590655615114),(1601,3579082729847037100063),(1606,118207299010680),(1607,981870489063325789),(1610,990912328102273181),(1616,1040427732599791755),(1624,15436333086),(1627,10604142622),(1629,66195846802871445708161179),(1630,1040418382992457758),(1637,16107069552),(1642,15033327712),(1645,14630674522),(1647,225322920576877649162462814222),(1649,12483190842),(1652,1008893184392421391),(1653,11806425149670160719904),(1655,216198623187435551),(1667,16107880560),(1669,837753100084912186),(1671,11806461196059701379097),(1675,1753191),(1676,14362476560),(1683,1134990677303369817),(1684,1134992876058189917),(1690,14362574876),(1693,32342160285446053338234894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576518 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9404880cf0045 0x9402e409184da 0x2562f0850080bb 0x11ac23185e1078d) (w 0x20404a850d0272 0x33c030805b0e2a 0x40aa810900ba 0x24400d8011002a)) (q (w 0x36c012808904da 0x460d785ac8003 0x2200acb5b0011 0x195c00a401b841e) (w 0x176193835a802b 0x8ec0ea844d03fd 0x2dc41ae80e309f6 0x18634a86410da6))) (q (q (w 0x1b4c5b8863305a9 0x239413882750d2a 0xcac03a8b5b1292 0x24608e80088103) (w 0x1ee03c807b035d 0x1f6a04ac8fb1109 0x1b4c0c7409f8572 0x2d7403688e50cae)) (q (w 0x9c404e40a58826 0x19c5bf831c8153 0x186c09488d6818b 0x3660eb80c501a7) (w 0x364004807501a5 0x224c450819d105a 0x34e0a185e10a6e 0x81406cc2e105f5)))) (q (q (q (w 0x312410f826681c3 0x1ce414983ff01c7 0x11407088270942 0x3d4213881b03ae) (w 0x19c5bf40ed812a 0x59c41387391a76 0x75c02284b901c2 0x11207bc821105e)) (q (w 0x31469d410981c2 0x38a08ec8c90a3e 0xba4017826f01ba 0x1d2c12387ce81c7) (w 0x38c033806d16fe 0x26ec08e85e5003a 0x75c01680450212 0x94430d80ed01ee))) (q (q (w 0x33c29c406d81a6 0x3d4213898501c7 0x38c4174095812a 0x235a071c821130a) (w 0x182076c845065e 0x22e4693877b05e6 0x1863698a85065e 0x1d8442384891225)) (q (w 0x7407080cf00c2 0x18636980ed0bca 0x38606782f30451 0x1a1c45088a30316) (w 0x1d407180611072 0x2084440882680c3 0x2324580834a81c7 0x38c32c889b107e))))) (q (q (q (q (w 0x19ec54480610282 0x193c32988e5134e 0x1d430d80950296 0x14c40a1806d0012) (w 0x145c00e406181a6 0x50c030806d8002 0x1c6038814c80c3 0xa1c03880f115b9)) (q (w 0x1a6c4728953150a 0x11417483590d2a 0xcac44988870fae 0x343a038c895103e) (w 0x2d6c3b488e50d2a 0x31c0388009019e 0x1a2c30d88950656 0x231441b8893103e))) (q (q (w 0x50c0698061110a 0x2524177870e80c3 0x75c06280dd01aa 0x256000829880e3) (w 0x3160eb83490089 0x12a030c62100c1 0x25a456f818d05d2 0x87a025c8f30c9e)) (q (w 0xffc13389bb0212 0x75c022861b1892 0x22c15640d38526 0x59c2238003096e) (w 0x1d444678a5b0506 0x11942f088b5063a 0x179c07a85310532 0x1a44d9400399aa)))) (q (q (q (w 0x1a403c81f080d3 0xa640eb89bb04a6 0x2d2034c09f044a 0x19ec2d48257045e) (w 0x104413d862d1396 0x332c32988e50fe6 0x2403a85d50bc2 0xc66a853100d2)) (q (w 0x22e02583688007 0x184671800319b5 0x175447382348007 0x22c46b80090656) (w 0x178443588cf0c3a 0x336c001806119c6 0x22e38b835c8007 0xe29b80950005))) (q (q (w 0x50c3ba82f301c9 0x184467889d111e 0x38e0308d07019e 0x1964004804b038d) (w 0x38c01088c70a62 0xc0308829111e 0x39604686dc81c7 0x75c06786030a0a)) (q (w 0x261420882850012 0x16a2078c82d1042 0x17b205ac411016a 0xc9405a8b1f058a) (w 0x272c34a8235064e 0x29e432988e5096e 0x3d429888f3139a 0x1fcc43588a10822)))))) (q (q (q (q (q (w 0x156c10f40f7916a 0x207414682671892 0x123c06e8a7b03ae 0x17d4004826f04fe) (w 0xcb42fe84b508ea 0x29c46068a85050a 0x272c2f2801d0822 0x23cc47286d30ca6)) (q (w 0x26cc03c87dc823b 0x18dc5c2820301ba 0x35428782051136 0x214c07a814304a6) (w 0x2407089148247 0x281c34a811d0246 0x74479864f11ca 0x38607880f70bca))) (q (q (w 0x3032078c20504a5 0x1da460882f301ca 0x240eb80cf1126 0x22143458527050a) (w 0x22070c0e11126 0x18407040e581e2 0xafa070c0e30006 0x124c24683970562)) (q (w 0xc640c8850d01aa 0x143c12940f781ce 0x5243278a07149e 0x101c20a873901ee) (w 0x8441383d31036 0x180a07bc61d105e 0x19c290411d819e 0x1ae438584011422)))) (q (q (q (w 0x20bc07b811d011a 0x18407181d70c3a 0x8441383d3002e 0x26f200bc00301c2) (w 0x245cb827b023a 0x26140718143002e 0xbcc290808a802f 0x33c4b6802300f2)) (q (w 0x2b9406e875301aa 0x187446b861512f6 0x8407181d70096 0x5c07a800301c2) (w 0x337c30e8aae8047 0x2413d807514fe 0x38c47286950046 0x5c00180e10042))) (q (q (w 0x47a00bc01711e6 0xcac2bb8c4904de 0x35406e88950fb2 0x224c40f81d70c3a) (w 0x2252011c021111a 0x8244f1832b0c3a 0x8c004827b00ea 0x5c40f888d0d16)) (q (w 0xc070802101c6 0x75c4dd80f0802f 0x303406786508047 0x7401086d31072) (w 0x17542f2883f11ca 0x20dc298802d0cb2 0x21044228003102e 0x261200bc061002e))))) (q (q (q (q (w 0x1a1a025c0170002 0x1e60b480010042 0x63430482c10c09 0x275431c86cb0e42) (w 0x143c2bf86f70dea 0x27fc25e800904a6 0x235c195857703be 0x21ac464861d07a6)) (q (w 0x742f286871a0e 0x22e07a81690002 0x16c1b382cd0175 0x279c4d9801300a6) (w 0x22a009c1d704d6 0xc030804b00f2 0x9ec1fd4003802e 0xc345404b8012))) (q (q (w 0x7434f80170002 0x7ca001c0170002 0x5e074832900e2 0x1b744d886fd0011) (w 0xefc27e85530742 0x30c464640618966 0x10d400b879d00c2 0x228418e8413040e)) (q (w 0xa64502886b105a 0x99a00bc0030bc2 0xa4c0eb81950032 0x12cc348856e80c3) (w 0x21c0278c3107b6 0x102426184fc809f 0x22e0c082d480f3 0x23603c82eb0c66)))) (q (q (q (w 0x18c2d880bd083d 0x64c15d8c770312 0x13c046877905ea 0x9c446b832b1246) (w 0x1b4c184861b04ea 0x23944c0867b0d2a 0x1fcc45a864f0ca6 0x534073800910d6)) (q (w 0x50c074879d01ba 0x13e2f0829900c2 0xa94031c08d05e9 0x248c186827504e2) (w 0x186c46b832b14fe 0x23944b486950da6 0x22d4027814b0c9e 0xa6403080090fe6))) (q (q (w 0x18400480750bc2 0x178414c882d1142 0xd6200bc0170006 0x252434a826f015e) (w 0x235c5ae832b11ca 0x2d2027c751063a 0x10d438740618e02 0x30c425580dd015f)) (q (w 0x1d40348008816b 0x39c01a814b140a 0x1844728299016a 0xc9c194879d09b2) (w 0xd646787f30a62 0xa340fc80e908b5 0x30341d9844707d6 0x272c4a985a914e2))))))) (q (q (q (q (q (q (w 0x1a5434c869b0d12 0x126401a82350fda 0x50c0d586010ab6 0xd64678411116a) (w 0xa0c00480690ea1 0x1784467803504f6 0xd667180170006 0x5e01a80170c4d)) (q (w 0x335201ac09f0011 0x3ac4c24017802e 0x1a640d80170006 0x15ac5b383cd17bd) (w 0x50c5cb80b584f6 0x1a441480e50822 0x5c102881b1042 0x152c02d802880d3))) (q (q (w 0x9e41ed89f50ea2 0x76c4cf836504de 0x201c15784c10392 0x1104147830b0aa6) (w 0x3ac1028a830836 0xed4014c86b0c36 0x235c004832b00ea 0x21ac075861b0212)) (q (w 0x3ac00e80690bca 0x5c001861b075a 0x233c20880b480b7 0xaac21f406980ea) (w 0x6ac53384510af6 0x189c00182050286 0x814011800900d2 0x182034c05b002e)))) (q (q (q (w 0x26f202ec69500ba 0x9ec34380cf0c3e 0x2284011800900ea 0x5c034805b113a) (w 0x16e0848008802f 0x2e7c23689f10529 0x814018809705ca 0x18600b85368063)) (q (w 0x20cc0018031101d 0x61200bc061002e 0x23a411a406187b6 0x1e740e1806981d2) (w 0x20b400184cf099a 0x1a544728baa816b 0xca4004823500ea 0x14c026879d1366))) (q (q (w 0x1c3c05a84ad1862 0x50c09080d501ba 0xc00b8061105a 0x178400b8621119e) (w 0x14c65040618532 0x14e04f806b035e 0xa8205ac621002d 0x81426487f90422)) (q (w 0x41c0dd8c6e8177 0xf540ed880718ca 0x106c0188aff015a 0xcc405ec0f1040a) (w 0x106c05a861d0176 0xc00b81210062 0x18400bc2050286 0x1a1a00bc0170a6e))))) (q (q (q (q (w 0x5c018c1690002 0x2d604a801680c3 0x1884090861d0179 0x18403984cf1862) (w 0xc0a1801702b6 0x42bd4061816a 0x5c0308845016b 0x1865918298802f)) (q (w 0x144205dc2250726 0x3a42dd807113da 0xa6446b879d0172 0x70c038c1430bc2) (w 0x5c0018ce30176 0xfe438840b98966 0xe8407482331756 0x22d43f988a10f3a))) (q (q (w 0x235a05dc5e10532 0x1e7420883930be2 0x332c05d88a11192 0x89405c8ce30bc2) (w 0xc09884b3002e 0x89403040b98286 0x214c1a5886e80c3 0x18205dc81b10d6)) (q (w 0xfe40044061802e 0x235c1d0845501c3 0xa6466588a11192 0x18467182250bc2) (w 0x2e426c80bb077e 0x7a425980170006 0x34a445040618286 0x186c0e185e100e2)))) (q (q (q (w 0xb3a038c01719c6 0x41205cc3911646 0x2ee08584ab046e 0x38e06e84670955) (w 0xa6459780bb015e 0x279a057c2250bc2 0x1c205dc9b300ae 0xc00b8061015e)) (q (w 0xe3c05c4071828e 0x5c112800300e2 0xca4034406180c2 0x240c12b4069905a) (w 0x27b403a827b00ba 0x1fcc41688a1119e 0x27c2f0805d8012 0x18400b82250a62))) (q (q (w 0x81a030c537012a 0x1c63a8831d0826 0x984303844903f5 0x1b7439586610ce6) (w 0x10342048271013a 0x27b403a820713c6 0xcac03880d30012 0x740ee861b11ae)) (q (w 0x228441688b50a62 0x2eac4b581be80e3 0x2be41680e90652 0x13e41680d3009d) (w 0x10dc185806507f9 0xf342da8553077e 0x19a42b284070aea 0x27436e86f7031e)))))) (q (q (q (q (q (w 0x34643ce826f04e2 0x1d440280af13c6 0xcac027800913da 0x21ac45a861b11ae) (w 0x119446488a1105a 0x50c0ce850f00e2 0x196001801700c2 0x13dc16281ff0365)) (q (w 0x249404340b988ee 0x2642d883cd006e 0xaec28987d50aca 0x98431981890dc6) (w 0x13ec16a87790966 0x101c20680b90102 0x1b7437b818f00f2 0x1e741388275013a))) (q (q (w 0x1d468c80af13c6 0xcac00489ed100a 0x50c30d88d7009e 0x20b43f988b50a62) (w 0x19454184651192 0x674001806100e2 0xde00b88a10286 0x13e0ee83bb01c5)) (q (w 0x34640c4807b0025 0x740a18ae7014a 0x8d41e68abc80cb 0x39c34e89d5095a) (w 0x303404786dd0da6 0x143c176804f00ca 0x1e74313825309b2 0xdc467805d00d2)))) (q (q (q (w 0x21ac03080030a62 0x22844168143033a 0x250201bc0171192 0x186c3c2882f0386) (w 0x1b72027c821006e 0x342c27d89b3002a 0x33c25983d900a2 0x213c131835f09be)) (q (w 0x13c4c2849901ba 0x5c410800300c2 0x26cc1ec89e6802b 0x19c5cb800903ae) (w 0x26140a181dd040e 0x208400a88290822 0x560018061002e 0x11417480fd00e5))) (q (q (w 0x12cc06a811a809f 0x1b4c1ac85f909f6 0x245ad88e50d2a 0xdc30d81c3009e) (w 0x1840a181dd002a 0x8640cc405d8006 0x1960ee8045186e 0xbb41dd81af0521)) (q (w 0x11d46414071886e 0x12cc26984d7087e 0x77406e861b00e2 0x17403280090103) (w 0x1760308003002e 0x13c0048ce90ced 0xcac0a1879101d2 0x15040e486c2809f))))) (q (q (q (q (w 0x33a410485530742 0x1940388009077e 0x214c30d88a3009e 0x77406e805d1136) (w 0x18400180170286 0x34c004404f802a 0xdc027857a80bb 0x134414b843e809f)) (q (w 0x6bc1dd84d50726 0x1960ee80d501ba 0x6ac0eb82530af6 0x12cc11940878286) (w 0x1e645eb811b1756 0x10443f588ad032e 0x23e0a18075040e 0xeec0d681af012d))) (q (q (w 0x23c0ee84d905da 0x50c0d581dd01ba 0xc04380090af6 0xdc0308627002e) (w 0x1a1a01bc04f002a 0x214c0eb825300ca 0x82413d8362810f 0x189a047c14319d2)) (q (w 0x22740478009010e 0x5402780371136 0x5603080170006 0x4e009807b04a5) (w 0x1faa00ac0310029 0xeb2018c1a109da 0x16e43c340378356 0x18430d80810386)))) (q (q (q (w 0x205c10488390006 0x50c5f08017107e 0x21142bd8015005a 0x4dc103404f802a) (w 0x18402788770d3e 0x50c5f088390006 0x211405a8015005a 0x187446b4015802a)) (q (w 0x1d413d89e30656 0x233c04f800913da 0x8942f0882d0c42 0x13e29b8017002a) (w 0x52030c6210029 0x37c21f407b8c3a 0xa42040c4c90996 0x20421b83bb03e2))) (q (q (w 0x12a043c03703ba 0x170468c81910026 0x133c17689031396 0x15dc3ce86950d32) (w 0xcac4648069046a 0x2614683897b0bca 0x18403d8087003a 0x13c01b8015002e)) (q (w 0x21a025c1430006 0x21142bd80618c3a 0xc0a1804f0096 0x254025c015002e) (w 0x2ecc5858630809f 0x15dc004807504f6 0x3464464832b0026 0x17944bd89851a0e)))))))) (q (q (q (q (q (q (q (w 0x133c1768143006e 0x400e815502ca 0x13c044861d0c42 0x50c00180150096) (w 0x400e869f002e 0x12ec32340038096 0x5606e80fe8027 0x14ea00bc0030865)) (q (w 0xe8c124404b8006 0xc46b891d0c36 0x187400a8898809f 0x247402780030bc6) (w 0xc02786790006 0x3540ca8174809f 0x2414980dd16fa 0x3b40338075063a))) (q (q (w 0x224c30086211142 0x9fc140800680d3 0x63453f8ceb057a 0x193c47289690d2a) (w 0xcac56f88f3025e 0x1a4467800781ea 0x224c02788b50ab6 0xc48e8017105a)) (q (w 0xcac5368aa880d3 0x14ec310824f00f7 0x178c4528006810f 0x178c445855b0e4a) (w 0x13c034853b010e 0x282003c003002e 0x2c1c32740698286 0xcac56f88f30be6)))) (q (q (q (w 0x222c31087250aee 0x178c445807b0bc6 0xc025867100d2 0x247400b8007009e) (w 0xf6c13440078006 0x1a63ce870f09a6 0x178c4e385011131 0xd7c06e8069002a)) (q (w 0x39c0ee80d504c6 0x180400180e9123a 0x12c0a18007002e 0x8b40314069809e) (w 0xc3453f82bd03ce 0x23944b486950da6 0x52456e812f0c9e 0x1ee3f988b50656))) (q (q (w 0x14642e68b4b02e5 0xc3415180970402 0x21e0ee89691302 0x21e043864f0291) (w 0x50c01b807b1142 0x21c44c407b8656 0x50c01b85e3002a 0x1a448e807b0656)) (q (w 0x13c00b80030096 0x1e0018b6b000e 0x1c00080031239 0x1e000891c8007) (w 0x13ea00bc7f90959 0xddc1db40378172 0x22025c37d0712 0x24b4004404f843a))))) (q (q (q (q (w 0x1ee133800880d3 0x22043c21b0011 0x1f4004408f83ae 0x26653b800880fb) (w 0x2204ec25105a1 0x2e1c004409f97ee 0x29648780088143 0x22057cc370011)) (q (w 0x31c400440b59892 0x34e61680088173 0x2206fccbb0011 0x1be400440e384a6) (w 0x3ae128870481d3 0x22076c3e50011 0x9443f240f188f6 0x3de225800881eb))) (q (q (w 0x13e202cc0590011 0x94414e40fd84a2 0x41e29e8008820b 0xc7a084c1cd0011) (w 0xd14004410b84a2 0x47617180088237 0x22090cc6b0011 0xdac00440c18182)) (q (w 0x3600680088247 0x22094c2430011 0xaa40044045808a 0x1060208008825f) (w 0x22098cba30011 0x3bc004413583c2 0x4de0fa800881df 0x22035c06b0011)))) (q (q (q (w 0x2ec00440c5818a 0x14e02980088177 0x2209cc14f0011 0x400e40098046) (w 0x4ee01280028047 0x5e1ed8113002d 0x8e2018c1a30061 0x32c2089c577066a)) (q (w 0x1b7209ec0250006 0xb0c08940a98152 0x94001862a8227 0x9400187a8827f) (w 0x50e14287c08283 0x51e3de87b30822 0x261c01a80150039 0xc3d982250f82))) (q (q (w 0x10440a18025027e 0x50400187bd0f66 0x122433a4015804a 0xd63e085e5003a) (w 0x1a744e5852106c1 0x192436e86d700ce 0x1940d38035181a 0x1eb401287a901c6)) (q (w 0x179400e8cb1025e 0x1ef43d984110f82 0x189c09d813f002a 0x51c3d44015804a) (w 0x5601280150276 0x19614c803581b6 0xb441e80351a2d 0xd448e4067804a)))))) (q (q (q (q (q (w 0x12cc40489848277 0x4fe5e084ad00e6 0x3034464817d0da5 0x177409f85e50d16) (w 0x4c429080c90406 0x46c3a7863d0176 0x7403380e30a1e 0x54068808f006a)) (q (w 0x19409d80090096 0x203a004c0250c4e 0x257a025c025006a 0x7c1018209039e) (w 0x21cc16183270aea 0x19fc4e58ceb0062 0x1b7436b85230d3a 0x72c606871f0c06))) (q (q (w 0x5420880c90bba 0x7409d853100ca 0x24025827b006a 0x7e06d8d068013) (w 0x52004c0150012 0x141a004c00909d6 0x5613d8a7f0dde 0x484018c0d70679)) (q (w 0x4f201ac18301a2 0x1d34018404b85ba 0x212018c18701a2 0x29bc37384ad00a2) (w 0x1460c184cf0206 0x36c0988053098d 0x30403e80d701a2 0x14e025808f0012)))) (q (q (q (w 0xc441b8021017d 0x5c05e405f80be 0x2410280210c3a 0xf0408f40178096) (w 0x2d43e1826f0656 0x374047861d0022 0x1e9c3d48c5101aa 0x243e089890f7a)) (q (w 0x19602580250006 0x194033c0db0531 0x179420a8178810b 0x744c28d1912f6) (w 0x214072861d01b6 0x12c004802d00a6 0x14e032801f00ca 0x32f43d880150c21))) (q (q (w 0x1ea42f08c5100c2 0x1f044c487bd0f4e 0x94001804b0012 0x1794109406580a6) (w 0x194042c025108a 0x2ee06d8984816b 0x5e0328067002d 0x5405ec61d12f5)) (q (w 0x7434585e51192 0x2d405d803101b6 0x5c004805300ca 0x23245ac80bc802b) (w 0x7468c85e5082a 0x2ec00b801501b6 0x7c0328009016a 0x1604423400980ca))))) (q (q (q (q (w 0x9440b873b107e 0x1eb42f283c2802b 0x5e012800310d6 0x44c440098012) (w 0x940018009003f 0x196003800880a7 0x2d6068817f0679 0xee205dc0950011)) (q (w 0x2d401280bd8192 0x2fe004805301ae 0x1f405c80990261 0x8203ec0c1011e) (w 0x2fc01880230bd2 0x266004805300ca 0x205a05cc0c900a5 0x17e03e802500be))) (q (q (w 0x25ec2858c8f0215 0x1d2430e81c30bca 0x2ec05c805f0b12 0x2fc018807d0132) (w 0x401280d7016a 0x2403280530046 0x17e2f285088063 0xc40048023004a)) (q (w 0xd4064817080fb 0x1440104035805a 0x8430e80148043 0x24012876104ca) (w 0x34640bb8778802b 0x2e405d80150bca 0x194018807d006a 0x24011800100a6)))) (q (q (q (w 0x5600480011a0e 0x2400a86af0045 0x940018cb68013 0x168c0ee8070802b) (w 0xcac4c480c70966 0x1ea43d387c10f86 0x8601280030f66 0x313c010861b0011)) (q (w 0xc09e8621002a 0x17200ac009004a 0x37400a40218bc2 0x5601280031312) (w 0xc60128003053d 0xd647181d91839 0x1cca010c0210011 0x1f040048021006a))) (q (q (w 0x1e8c34d8953027a 0x1e9c3d4803108b2 0x9400180150efa 0x184259812a8043) (w 0xc3c073831106be 0x1a244a98cbd0412 0x1a6c2f0898918a2 0xc422c87a30d2a)) (q (w 0x1df41948021027a 0x1ea43d387c1002a 0xc00f80250006 0x1e40454003804a) (w 0x7e07f87dc802b 0x2302010c0670005 0x54407d80d702fe 0xd606b80b48063))))))) (q (q (q (q (q (q (w 0x36c00140538006 0xcf40cf813880c3 0x9402e80d70192 0xc010800901a2) (w 0x27c41ed854a80cb 0x162c021846880e3 0x8145418c3301b6 0x8406887590012)) (q (w 0x10a40e240438006 0x16cc10c84130736 0x31405783050ea2 0x94022805d00b6) (w 0x2402580210c36 0x20140148bbc80bb 0x17401a87510146 0x1a1c08180c915ce))) (q (q (w 0x742f288450656 0x36c4bd8985004a 0x2402580210c36 0x1ffc19e40298006) (w 0x110414780710616 0x34406d8205076a 0x2a43e8405d8c36 0x2ef40648ae717b2)) (q (w 0x19469a8d2900ba 0x22d4422832b0052 0x1a1c4bd89850bca 0x186c01280db003a) (w 0xc004804b0042 0x346420981c08053 0x1a1c4bd868b130a 0x114030802d05d2)))) (q (q (q (w 0x2402580210c36 0xa02ec02900a6 0x25644c24061810a 0x25ec3458d190d0e) (w 0x14c02e806101b6 0xa400180090c36 0x2b9c5b78d3480bb 0x36c137868b130a)) (q (w 0x27c09a84eb0192 0x344016808f00b6 0xc00480210c36 0xb7c06b84c680b7) (w 0x81402180db05f6 0xc00480210c36 0x20b4063882e8043 0x185455780128087))) (q (q (w 0x42a009c79f112a 0x4c06388930a16 0x18401085fb0086 0x1740e189cf00b6) (w 0x12c012861b0052 0x4e00486210012 0x8c012805300bd 0xc01280bd0026)) (q (w 0x5c00486210026 0x1c02004c3070007 0x1cec13785a909de 0x3a403d88770cde) (w 0x20f42a380b7025e 0x1643d488451072 0x4e001804f004a 0x42412f842b0c4d))))) (q (q (q (q (w 0x4c1a9843306ae 0xa009c003009e 0x85c0014017867e 0xa611080028043) (w 0xa021c04f0005 0x45c001404b8232 0x14e0868002809f 0xa02cc1150005)) (q (w 0x404001405b8222 0x17e087800280bb 0xa030c31b0005 0xc840014065868e) (w 0x1ee12f800280e3 0xa00dc01b0005 0xc4c001407d810e 0x21e1a18002810b))) (q (q (w 0xa045c3150005 0xa6c00140998512 0x28e0538002813f 0xa053ca530005) (w 0x2fe4001409d813a 0x28605080028153 0xa052c0a50005 0x125400140af93c2)) (q (w 0x2e61aa8002816b 0xa05dc3570005 0xeac00140bd873a 0x3061e38002817f) (w 0xa062c3ef0005 0x106400140c787e6 0x37e06f800281c7 0xa072c1a50005)))) (q (q (q (w 0x9cc00140e983a6 0x406096800281f7 0xa081c4390005 0x1aac001410b824a) (w 0x3d607a8002821b 0xa087cc950005 0xc0c001411188ba 0x3de07b8002822b)) (q (w 0xa08bc34f0005 0x8540014119879e 0x48623f80028237 0x49a07ec0fd0005) (w 0x157400141258012 0x41e0838002824f 0xa037c06f0005 0x292c001412b83de))) (q (q (w 0x4be24e8002825b 0xa098c2410005 0x51400141098212 0x4e625f8002826b) (w 0xa08ec11d0005 0x1fc001413b875e 0x48e091800280ff 0xa006c00d0005)) (q (w 0x4a4001413d887a 0x4fe5f480028253 0xa0a0c3410005 0x240d840418082) (w 0x50e21180028013 0xa077c0ef0005 0x244001400f801e 0x15602a80028123)))))) (q (q (q (q (q (w 0xa0a2c2f70005 0x176c46b400384ba 0x25c48e41479192 0x4c28c843300f6) (w 0x52e09389f68027 0x444083827d01dd 0x6e2077c04301ee 0x1840a5835100d6)) (q (w 0x13c06f87d3016a 0x3b408b80ef0096 0xc5a05ac0250086 0x10cc30d807b018a) (w 0x31600980b50a32 0x39200fc01f0e1d 0x13c00f84330c36 0x2d428c80c50096))) (q (q (w 0x14d446440138026 0x27c405040b5828e 0x31e40358100818b 0x3144fa809081bf) (w 0x286009827d0142 0x49c31380f118f1 0x42405d800f018a 0x4c02180a10222)) (q (w 0x4a448840a1804a 0x7c0208103001e 0x2e415980dd01aa 0x1464219807b0276) (w 0x4e16e80130142 0x1292018c0310771 0x10608b8017010e 0x214050c91103f9)))) (q (q (q (w 0x3143a380de810b 0x186050806081bf 0x4445cf827d13e9 0x10c035809101ee) (w 0x12c30e80ac8123 0x244009806b009e 0x2dac4778148809f 0xc8c06f826f1962)) (q (w 0x9f408080bb0112 0x1ac012804f018a 0x188404880e70086 0x1874009404f8026) (w 0x48415980848027 0x13c28c843300f6 0x10cc088406b8026 0xb340cc406b80d6))) (q (q (w 0x3a2042c02505ce 0x4c21980e50162 0x1ac03e804f0a32 0x6a40da80848027) (w 0x2c4094891d01ba 0x10cc03d80bb001e 0x13c009806b0a32 0x186159806080d7)) (q (w 0x1464035843300f6 0x4e16e8013009e 0x5e043801703d9 0x1a2027c053054d) (w 0x131443840698b66 0x1ae047880d0516 0x294006c5e10019 0x4c047806b044a))))) (q (q (q (q (w 0xe4401d820a810b 0x4bc01583a701e6 0x48405784a5026e 0x23c00c801b017a) (w 0x2b744c4401b80fa 0x13c02a8073066e 0x165c21d861900a6 0x1564059838f0722)) (q (w 0x4bc2a0821905ae 0x3cc0158033026e 0x6c07380ab0116 0x48c174807d0032) (w 0x214102807b017a 0x4c047802d00d6 0xcc00c8bfa8057 0x10c03e822501c2))) (q (q (w 0x18f200cc013011e 0x360098019001a 0x3cc019806901a5 0x48c03e801b0156) (w 0x3403d804501b2 0x36009802b0c36 0x34406b811d0a39 0x4c00680db011e)) (q (w 0x8bc3368008801b 0x1514481851a8013 0x9ec48a84970d2a 0x2600482388027) (w 0x4453884b30145 0x58c21a80dd120e 0x22840068075003a 0x662f085e91996)))) (q (q (q (w 0x35403280a71919 0x1784449815d0f3a 0x335400680750822 0x189c14c8ccb0032) (w 0x3740564019804a 0xae01285368037 0x2200dc61d0035 0x26f4199833503c6)) (q (w 0x1c2c4a48cef06c6 0x22d403a827b16ce 0x156c2f088d70fe6 0x6c665803f0a62) (w 0x1874006802b01aa 0x10cc65b82990032 0x7ac1d9809a8013 0x1b1c2d484470af2))) (q (q (w 0x1c2c00984ff09fa 0x22845b384110dba 0x1d42f088c9116a 0xac219853104f6) (w 0x4e6658009001a 0x9ec4cf81130a49 0x174451a86048033 0x2f240f280050dda)) (q (w 0x642a4840f0816 0x187446b857709ce 0x1cac46487f3116a 0x1d41de85e10e16) (w 0x2400685310056 0x32dc66584330026 0x9d4046853e800b 0x1a54369801504e2))))))))) (q (q (q (q (q (q (w 0x78c03140098106 0x1112009c2c3066a 0x1fcc01285370012 0x186c46b88a1116a) (w 0x3414c80050bc2 0x252400989bc8013 0x2394369800919de 0x14dc0068075029a)) (q (w 0x228445a87f3004a 0x1430d85e111ae 0x1665b80050c42 0x301c258805700e1) (w 0x941f188388013 0x19c04a80048027 0x3240188142800b 0x560aa815301a2))) (q (q (w 0x3ec054816d0eb5 0x4200cc05f00b6 0x81409a807f0dc2 0x72a008c0050c36) (w 0x44200dc7b303b2 0x1384017820301ce 0x9ec002801b00ea 0x3e4001402b801a)) (q (w 0x9ec01582e908b2 0x2dac3928005001a 0x2d6c006402b8072 0x4430e802a805b) (w 0x21dc19d402b8c36 0xd7a017c8390ec2 0x2444001403380a6 0x81405c80d90566)))) (q (q (q (w 0x2dac01dc00500f6 0x80c007403f8056 0x6ec0e4835104b6 0x27405e8003037a) (w 0x2472021c00d000a 0xd64191812b01ba 0x19ec34a804305d2 0x1d4016865311ca)) (q (w 0x11601d800d000a 0x114027c03b1961 0x1160158039007e 0xba448a81451239) (w 0x239433d86950086 0x3403a802d0ca6 0xec01f804f000a 0x1c02286210056))) (q (q (w 0x20da003c02b0076 0x30641cc8475056e 0xba015c16f09fe 0x32017c01d0c36) (w 0x21da015c0050056 0x3403a802b0c36 0x239436986530d6a 0x20fc017802b805a)) (q (w 0xe4003800d1072 0xba40e480bc805f 0x3413d891504b2 0x186c0a2403f800a) (w 0x186c6834045800a 0xbc01f8045808a 0x194c472867b0d2a 0xe4006802d00ea))))) (q (q (q (q (w 0x6c30d87bc805f 0x1ea401c800d0cce 0x6e0178989005e 0x1e1c41b84b30065) (w 0x12245ec891309f6 0x15441c8761108a 0x239436980050036 0x1d0a017c039005a)) (q (w 0x11c026848505e2 0x80c08880e70096 0x5c12d819b00e6 0x9e405e80bf0392) (w 0xd641ad82e904de 0x35407481030646 0x193c02a807b01ba 0x194c33d88e50d2a))) (q (q (w 0x140068075005a 0x6c003802f0072 0x43c02b80f4802f 0x1a2c259800f00a6) (w 0x2f6448984fb00e6 0x1b4c00b8ae70d0e 0x34003802d11ca 0x6c02a803900f6)) (q (w 0x168c5b14017800a 0x3c08583d90646 0xfa406a877d01d2 0x199c3e081d901ba) (w 0x1ecc3ab800500aa 0x6c00b87a91312 0x3f41dd81ae802f 0x3404081dd012e)))) (q (q (q (w 0x80c030401b800a 0x15dc2bf85630a1e 0x1884420402f87a6 0x37400d8837005e) (w 0x20fc30e805516d6 0x281c00b800500f6 0x1c000802d0c9e 0x1a5401f401b8f52)) (q (w 0x1d432988e50cf6 0x1df2017c00d005a 0xc8c19b80dd0216 0x1542bb87c1023e) (w 0x9ec01787bb0c3a 0x431081450036 0x5c0038005001a 0x341a00dc80f000f))) (q (q (w 0x32a019c02f0c42 0x5c01980230bca 0x1c4c4801b000e 0x1ec389813e800f) (w 0x36c0034017800a 0xce42283d10037 0xba427581cb1a0d 0x46c57381d1017a)) (q (w 0x24a01cc00d000a 0xfd40de8105007a 0xe42798351071e 0x67c30b80b90a32) (w 0x4640a9823d0266 0x15c07580490012 0x36c005809f047e 0x5c09f812d002a)))))) (q (q (q (q (q (w 0xcc003800d00b2 0x4ea005c00500f6 0xf606d8039957e 0x1403d8007022a) (w 0x72c343403f8016 0x49a023cae71a0e 0xba405e800303a2 0x6c09d8519008e)) (q (w 0x14019800d007e 0x52001c6270016 0x1c00183b900ba 0x2e01d82dc8007) (w 0x24c0e4826f04ed 0xe3c1fa82cd004e 0x4cc279819f021a 0xc8c11e811902a6))) (q (q (w 0x8fc02b80eb0092 0x4fc09680090406 0x1403d8059002e 0xc30d800b001a) (w 0x1a1a004c0070066 0x1c1c464401587d2 0x304214868b0bca 0x484086820305b6)) (q (w 0x4ec287807b0222 0xba402d87408037 0x273c03980150036 0x1409d851900aa) (w 0x346200ac0db003a 0x80c191801b900a 0x17400780350242 0x36c0048ae7002a)))) (q (q (q (w 0x3401980070016 0xe00280030c36 0x1c00180d10061 0x2630e80038066) (w 0x1ec08a80170079 0x724166400b800a 0x144111835104ee 0x28c4101823f0646)) (q (w 0x16400b813f025a 0x56006800500f6 0x80c1918a310035 0x1ec088812101ea) (w 0x2afa00dc00d000a 0x5409d801b00b6 0x14004800b01b6 0x260018033000e))) (q (q (w 0xe2001c6210005 0x1403d8115002e 0x54c11f80ea8017 0x1400681110242) (w 0x5406b8018802b 0x240aa80010016 0xe01280070006 0x189c00880cd003d)) (q (w 0x3341b240078006 0x140718139000e 0xbc5b540078006 0x11e40a080fe8013) (w 0xc00288cf113a 0x5041748b0c8017 0x2be413d80b70a8e 0x1ea43d987b90f82))))) (q (q (q (q (w 0x4f4008800b0012 0x26313800d000a 0x44400789f30025 0x4c4010858b0e36) (w 0xbfc17c80d90c7e 0x19ec34a804305d2 0xb403a865311ca 0xec0038003001a)) (q (w 0x32c400480050c36 0x1874004861b0076 0x92c38d8b6a800f 0x18fc0988021018e) (w 0xba417f82f901b2 0x239433d86950086 0xc01680750ca6 0x32c401d800d000a))) (q (q (w 0x1ba003c0070076 0xc00280c3019a 0x224002800f0052 0xac41a4007800e) (w 0x20e4422883f0bca 0x2401780448013 0x12c0884009800e 0x33c001400b8406)) (q (w 0x9d403b80368023 0x96a009c35d06b2 0x5040e488750016 0x103400982e9017a) (w 0x742f2818f116a 0x443438079101e 0x1b4c34a865701fa 0x194c33d8a8911ca)))) (q (q (q (w 0x340028075005a 0x1a2c092801c8017 0x2402a800b0022 0x2622004c005000e) (w 0x26004800b8022 0xc00282ff017d 0x2603680088023 0x33c407802f1a0d)) (q (w 0x10409040138006 0x1bc412b401580a6 0x341c2f2827b016a 0x441018015101e) (w 0x8c044861d001e 0x2431080130002 0x140068075000e 0x9400180c90016))) (q (q (w 0x2001c37d0003 0xdec00040058712 0x261bb8000800f 0x2ada005c38d0001) (w 0x1c00580050012 0x262002c0011096 0x2600180070bd2 0x178404c4005800a)) (w 0xc002884b0462 0x48001000e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h75 h91 h95 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have good : Claims4 f s2576518 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4023,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3177⟩,⟨⟨Z343,(R Z4122 u124 124),Z343,Z343⟩,Z1200,Z2235,Z3553⟩,⟨Z647,Z1432,(R Z2461 u64 64),Z3826⟩,⟨Z806,(R u34 Z1715 34),Z2768,Z3942⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4056,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,Z2055,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u1 Z426 1),(R Z4139 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1234,(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨Z668,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,Z2878,Z3961⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4075,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2117,Z3432⟩,⟨⟨(R u75 Z539 75),Z4155,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u18 Z1297 18),Z2341,Z3716⟩,⟨Z723,Z1533,(R (R Z2645 u119 119) u123 123),Z3907⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2946,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z282,Z4095,Z282,Z282⟩,Z1161,(R u98 Z2161 98),Z3495⟩,⟨Z565,(R u91 (R u75 Z1370 75) 91),Z2370,Z3769⟩,⟨Z783,(R u128 Z1647 128),(R (R Z2722 u55 55) u61 61),Z3925⟩,⟨(R u18 Z971 18),(R Z1904 u103 103),(R u63 (R u59 Z3019 59) 63),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R u39 Z2013 39),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,Z1212,Z2242,Z3589⟩,⟨Z652,Z1455,(R u128 Z2478 128),Z3831⟩,⟨Z814,(R u98 Z1730 98),Z2782,Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1075,Z2064,Z3319⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1262 91),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z695,Z1503,(R u98 (R u82 Z2577 82) 98),Z3878⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1795 u103 103),(R (R Z2884 u55 55) u64 64),Z3966⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4081,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1119 82),(R u34 Z2131 34),Z3451⟩,⟨⟨(R u91 (R u75 Z544 75) 91),(R Z4160 u124 124),(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u18 Z1305 18),Z2356,Z3738⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),Z1538,Z2653,Z3912⟩,⟨Z917,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z4099 u124 124),(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2178 59),Z3505⟩,⟨Z621,Z1394,Z2376,Z3794⟩,⟨Z787,(R u128 Z1652 128),Z2745,Z3930⟩,⟨(R u18 Z982 18),(R u34 Z1918 34),(R u63 (R u59 Z3030 59) 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4031,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1052,(R u39 Z2019 39),(R u128 Z3217 128)⟩,⟨⟨Z401,Z4130,Z401,Z401⟩,Z1216,Z2254,Z3596⟩,⟨Z658,(R (R Z1473 u31 31) u61 61),Z2511,Z3855⟩,⟨Z818,(R u98 Z1736 98),Z2789,Z3952⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4065,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u18 Z1087 18),Z2096,Z3327⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u91 Z1273 91),(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨Z707,Z1510,Z2594,Z3896⟩,⟨(R u18 Z891 18),(R u34 Z1812 34),(R u128 Z2902 128),Z3971⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4085,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1129,(R u98 Z2145 98),Z3463⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4164,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u82 Z1323 82),Z2361,Z3756⟩,⟨(R u75 Z751 75),Z1552,Z2671,(R Z3916 u124 124)⟩,⟨(R u91 Z952 91),(R u39 Z1855 39),Z2971,Z3992⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4114,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1184,(R u75 Z2211 75),Z3525⟩,⟨Z630,Z1412,Z2380,Z3803⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),Z3934⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R u59 Z3074 59),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1059,Z2028,(R Z3228 u125 125)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,Z1225,Z2276,Z3617⟩,⟨Z664,(R Z1494 u95 95),Z2537,Z3860⟩,⟨Z825,Z1746,Z2805,Z3957⟩⟩,⟨⟨⟨Z184,Z4070,Z184,Z184⟩,(R u18 Z1095 18),Z2109,Z3339⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,Z1286,Z2332,Z3688⟩,⟨Z719,Z1527,Z2623,Z3902⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),(R u59 Z2914 59),Z3975⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4091,(R Z269 u2 2),(R Z269 u2 2)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3488⟩,⟨(R u75 Z556 75),(R u82 Z1331 82),Z2365,Z3762⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),(R Z2699 u124 124),Z3920⟩,⟨Z962,Z1888,Z2997,Z3998⟩⟩,⟨⟨⟨Z329,Z4118,Z329,Z329⟩,Z1190,Z2228,Z3539⟩,⟨Z638,(R u91 Z1423 91),(R (R Z2456 u47 47) u64 64),Z3813⟩,⟨Z795,(R u98 (R u65 Z1692 65) 98),Z2756,(R Z3938 u124 124)⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R u59 Z3081 59),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4024,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1023,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z348 u103 103),Z4123,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1202,Z2236,Z3560⟩,⟨Z648,Z1437,(R u128 Z2473 128),Z3827⟩,⟨Z807,(R u34 Z1716 34),Z2776,Z3943⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1070,Z2056,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4140,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1235,(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨Z670,Z1500,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),Z1782,(R (R Z2880 u55 55) u64 64),Z3962⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4076,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3434⟩,⟨⟨(R u91 (R u75 Z541 75) 91),(R Z4156 u124 124),(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u18 Z1299 18),Z2343,Z3726⟩,⟨Z724,Z1534,(R (R Z2646 u119 119) u123 123),Z3908⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),Z2958,Z3980⟩⟩,⟨⟨⟨Z287,Z4096,Z287,Z287⟩,Z1167,(R u98 Z2163 98),Z3496⟩,⟨(R Z588 u11 11),(R u91 (R u75 Z1375 75) 91),Z2371,Z3773⟩,⟨Z784,(R u128 Z1648 128),(R (R Z2724 u55 55) u61 61),Z3926⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R u63 (R u59 Z3023 59) 63),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R u39 Z2014 39),(R u128 Z3214 128)⟩,⟨⟨Z378,Z4127,Z378,Z378⟩,Z1213,Z2247,Z3591⟩,⟨Z653,(R (R Z1469 u31 31) u61 61),(R u128 Z2480 128),Z3832⟩,⟨Z815,(R u98 Z1731 98),Z2783,Z3948⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4062,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1076,Z2088,Z3321⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4144,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u91 Z1265 91),(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z700,Z1504,(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R u128 Z2896 128),Z3967⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4082,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),(R u34 Z2132 34),Z3452⟩,⟨⟨(R u75 Z545 75),Z4161,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u82 Z1316 82),Z2357,Z3739⟩,⟨(R (R Z748 u31 31) u47 47),Z1540,Z2654,Z3913⟩,⟨(R Z941 u27 27),Z1850,(R (R Z2964 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨Z308,(R Z4100 u124 124),Z308,Z308⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2192 u11 11) u47 47),Z3506⟩,⟨Z622,Z1406,Z2377,Z3799⟩,⟨Z788,(R Z1653 u95 95),(R (R Z2747 u119 119) u125 125),Z3931⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),(R u63 (R u59 Z3035 59) 63),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4032 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R u39 Z2020 39),(R u128 Z3218 128)⟩,⟨⟨Z402,(R Z4131 u124 124),Z402,Z402⟩,Z1218,Z2256,Z3613⟩,⟨Z659,Z1478,Z2512,Z3856⟩,⟨Z819,(R u98 Z1737 98),Z2800,Z3954⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4066,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u18 Z1088 18),Z2102,Z3328⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1274 91),Z2329,Z3682⟩,⟨Z713,Z1513,(R u59 Z2602 59),Z3897⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R u128 Z2903 128),Z3972⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4086,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1132,(R u98 Z2148 98),Z3464⟩,⟨⟨(R u75 Z551 75),(R Z4165 u124 124),(R u75 Z551 75),(R u75 Z551 75)⟩,(R u82 Z1325 82),Z2362,Z3758⟩,⟨(R (R Z774 u95 95) u111 111),Z1606,Z2679,Z3917⟩,⟨Z953,(R u39 Z1866 39),Z2977,Z3995⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4115,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1186,(R (R Z2217 u111 111) u123 123),Z3528⟩,⟨Z632,Z1413,Z2381,Z3806⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R u59 Z3075 59),(R Z4013 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4052,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1063,Z2031,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,Z1227,Z2285,Z3618⟩,⟨Z665,(R (R Z1495 u95 95) u125 125),Z2538,Z3861⟩,⟨Z826,(R u39 Z1751 39),Z2859,Z3958⟩⟩,⟨⟨⟨Z186,Z4072,Z186,Z186⟩,Z1100,Z2112,Z3341⟩,⟨⟨Z497,Z4152,Z497,Z497⟩,Z1288,Z2333,Z3697⟩,⟨Z720,Z1528,Z2636,Z3903⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R u59 Z2916 59),Z3976⟩⟩,⟨⟨⟨Z275,Z4092,Z275,Z275⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3489⟩,⟨(R u91 (R u75 Z557 75) 91),(R u82 Z1332 82),Z2367,Z3763⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),Z2700,Z3921⟩,⟨(R u91 Z963 91),Z1898,Z2998,Z3999⟩⟩,⟨⟨⟨Z332,Z4119,Z332,Z332⟩,Z1191,Z2229,Z3540⟩,⟨Z639,(R u91 Z1425 91),(R (R Z2458 u47 47) u64 64),Z3816⟩,⟨Z796,(R u98 (R u65 Z1694 65) 98),Z2757,Z3939⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),Z3085,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4025,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1025,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z349 u103 103),Z4124,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1210,Z2240,Z3561⟩,⟨Z650,(R Z1446 u124 124),(R u128 Z2475 128),Z3829⟩,⟨Z811,(R u34 Z1720 34),Z2778,Z3945⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4059,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1072,Z2057,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u65 Z437 65),Z4141,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,Z2307,Z3637⟩,⟨Z671,Z1501,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,(R (R Z2881 u55 55) u64 64),Z3963⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4077 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),(R u34 Z2126 34),Z3437⟩,⟨⟨(R u75 Z542 75),Z4157,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u18 Z1302 18),Z2345,Z3733⟩,⟨Z726,Z1535,Z2647,Z3909⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨Z288,Z4097,Z288,Z288⟩,(R Z1176 u95 95),Z2170,Z3498⟩,⟨(R Z590 u11 11),(R u91 (R u75 Z1381 75) 91),Z2374,Z3774⟩,⟨Z785,(R u128 Z1650 128),(R (R Z2726 u55 55) u61 61),Z3927⟩,⟨(R u18 Z974 18),(R u34 Z1912 34),(R u63 (R u59 Z3024 59) 63),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R u39 Z2016 39),(R u128 Z3215 128)⟩,⟨⟨Z389,Z4128,Z389,Z389⟩,Z1214,Z2250,Z3594⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),(R Z2483 u111 111),Z3849⟩,⟨Z816,(R u98 Z1732 98),Z2787,Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4063 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z2091,Z3323⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4145,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1267,(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z701,Z1507,(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2897,Z3968⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4083,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),(R u34 Z2135 34),Z3460⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4162,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R u82 Z1319 82),Z2358,Z3741⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),Z1548,Z2664,Z3914⟩,⟨(R u91 Z948 91),Z1852,Z2965,Z3988⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4101,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1181 u95 95) u119 119),Z2198,Z3517⟩,⟨Z625,Z1407,Z2378,Z3800⟩,⟨Z789,Z1659,(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R u59 (R Z3042 u27 27) 59),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4033,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1057,(R u39 Z2021 39),(R u128 Z3219 128)⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,Z1222,Z2258,Z3614⟩,⟨Z660,Z1481,Z2513,Z3857⟩,⟨Z820,(R u98 Z1739 98),Z2801,Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2103,Z3335⟩,⟨⟨(R u65 Z452 65),(R Z4149 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u91 Z1277 91),Z2330,Z3684⟩,⟨Z717,Z1515,(R u59 Z2603 59),Z3899⟩,⟨(R u82 Z901 82),(R u34 Z1814 34),(R Z2908 u119 119),Z3973⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4088,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3465⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4166,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R u82 Z1328 82),Z2363,Z3759⟩,⟨Z777,Z1623,Z2680,Z3918⟩,⟨(R u91 Z960 91),Z1886,Z2978,Z3996⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4116,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1187,Z2223,Z3536⟩,⟨Z634,(R Z1418 u27 27),Z2435,Z3808⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),Z2753,Z3936⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R u59 Z3079 59),(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4054,Z88,Z88⟩,Z1064,Z2052,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u1 Z423 1),Z4137,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1230,(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z666,(R (R Z1496 u95 95) u125 125),Z2539,Z3866⟩,⟨Z828,(R u39 Z1763 39),Z2871,(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4073,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),Z2114,Z3378⟩,⟨⟨Z498,Z4153,Z498,Z498⟩,(R u18 Z1290 18),Z2335,Z3703⟩,⟨Z721,Z1529,(R (R Z2641 u119 119) u123 123),Z3904⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2922,Z3977⟩⟩,⟨⟨⟨Z276,Z4093,Z276,Z276⟩,Z1156,(R u98 Z2158 98),Z3491⟩,⟨(R u91 (R u75 Z558 75) 91),Z1337,Z2368,Z3764⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),Z2719,Z3922⟩,⟨Z966,(R Z1900 u103 103),Z3001,Z4000⟩⟩,⟨⟨⟨Z334,Z4120,Z334,Z334⟩,Z1192,Z2230,Z3542⟩,⟨Z645,(R u91 Z1426 91),(R (R Z2459 u47 47) u64 64),Z3817⟩,⟨Z797,(R u98 (R u65 Z1695 65) 98),Z2762,Z3940⟩,⟨(R u82 Z1011 82),Z1955,Z3091,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4026,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1032,Z2011,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z352 u103 103),Z4125,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1211,Z2241,Z3582⟩,⟨Z651,Z1447,(R u128 Z2477 128),Z3830⟩,⟨Z812,(R u34 (R Z1729 u2 2) 34),Z2781,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1074,(R Z2058 u103 103),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1259 u27 27),Z2309,Z3639⟩,⟨Z694,Z1502,(R u34 (R u18 Z2561 18) 34),Z3877⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1794 u103 103),(R (R Z2883 u55 55) u64 64),Z3965⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4078,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3445⟩,⟨⟨(R u75 Z543 75),Z4158,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u18 Z1303 18),Z2354,Z3735⟩,⟨(R (R Z746 u11 11) u47 47),Z1536,Z2652,Z3911⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨Z300,Z4098,Z300,Z300⟩,(R (R Z1177 u95 95) u119 119),(R u59 Z2173 59),Z3500⟩,⟨Z618,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2375,Z3793⟩,⟨Z786,(R u128 Z1651 128),Z2736,Z3929⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),(R u63 (R u59 Z3029 59) 63),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,(R u39 Z2017 39),(R u128 Z3216 128)⟩,⟨⟨Z400,Z4129,Z400,Z400⟩,Z1215,Z2253,Z3595⟩,⟨Z656,(R (R Z1471 u31 31) u61 61),Z2488,Z3854⟩,⟨Z817,(R u98 Z1735 98),Z2788,Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),Z2093,Z3325⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4146,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1268,(R Z2327 u125 125),Z3651⟩,⟨Z705,Z1509,(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),(R u128 Z2900 128),Z3970⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4084,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1126,(R u34 Z2137 34),Z3462⟩,⟨⟨(R u91 (R u75 Z548 75) 91),(R Z4163 u124 124),(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,(R u82 Z1322 82),Z2359,Z3745⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),Z1551,Z2665,Z3915⟩,⟨Z950,(R u39 Z1854 39),Z2966,Z3991⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4102,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1182,(R u75 Z2205 75),Z3521⟩,⟨Z628,Z1410,Z2379,Z3801⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R u59 Z3073 59),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,Z2025,Z3222⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,Z1224,(R Z2275 u124 124),Z3615⟩,⟨Z663,Z1490,Z2525,Z3858⟩,⟨Z821,(R u98 (R Z1745 u66 66) 98),Z2802,Z3956⟩⟩,⟨⟨⟨Z172,Z4069,Z172,Z172⟩,(R u18 Z1094 18),Z2106,Z3337⟩,⟨⟨Z459,(R Z4150 u124 124),Z459,Z459⟩,Z1280,Z2331,Z3686⟩,⟨Z718,Z1516,(R u59 Z2609 59),Z3900⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2912,Z3974⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4090,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3467⟩,⟨⟨(R u91 (R u75 Z555 75) 91),(R Z4167 u124 124),(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u82 Z1329 82),Z2364,Z3761⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),Z2683,Z3919⟩,⟨(R u91 Z961 91),Z1887,Z2989,Z3997⟩⟩,⟨⟨⟨Z328,Z4117,Z328,Z328⟩,Z1189,Z2224,Z3538⟩,⟨Z637,(R u91 Z1421 91),Z2446,Z3809⟩,⟨Z794,(R u98 (R u65 Z1689 65) 98),Z2755,Z3937⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),(R u59 Z3080 59),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,Z2053,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u1 Z424 1),Z4138,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1231,(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨Z667,(R (R Z1497 u95 95) u125 125),Z2541,Z3868⟩,⟨Z829,Z1770,Z2872,Z3960⟩⟩,⟨⟨⟨Z194,Z4074,Z194,Z194⟩,(R u82 Z1107 82),Z2115,Z3397⟩,⟨⟨(R Z509 u66 66),Z4154,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1293 18),Z2339,Z3706⟩,⟨Z722,Z1532,(R (R Z2642 u119 119) u123 123),Z3905⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R u59 Z2927 59),Z3978⟩⟩,⟨⟨⟨Z281,Z4094,Z281,Z281⟩,Z1158,(R u98 Z2160 98),Z3493⟩,⟨(R u75 Z560 75),(R u91 Z1369 91),Z2369,Z3765⟩,⟨Z782,(R u128 Z1645 128),(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨Z970,(R Z1901 u103 103),(R Z3017 u124 124),Z4002⟩⟩,⟨⟨⟨Z340,Z4121,Z340,Z340⟩,Z1197,Z2233,Z3543⟩,⟨Z646,(R u91 Z1428 91),(R (R Z2460 u47 47) u64 64),Z3823⟩,⟨Z805,(R u34 Z1714 34),Z2767,Z3941⟩,⟨(R u82 Z1012 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3097 u64 64),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
