import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131951999451166) (lf 90119) (lf 90119)) (lf 8486285992611741450374) (lf 7896134315035445444742) (lf 133605831098546)) (node (node (lf 113811198697607) (lf 138550679928886) (lf 113811198697607) (lf 113811198697607)) (lf 792729753094504590) (lf 133605361361107) (lf 3375389)) (node (node (lf 7969822190145161576596) (lf 14362124374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622741) (lf 120410617757850) (lf 3359067)) (node (lf 53328528793617) (lf 68723570860061) (lf 127558852591782) (lf 15369109520))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 12416524425) (lf 58829174300683) (lf 942183)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 14832836821) (lf 3162407)) (node (node (lf 102815008792731) (lf 138553095848026) (lf 102815008792731) (lf 102815008792731)) (lf 828762948696850582) (lf 121510733455517) (lf 3178857)) (node (lf 88521357598865) (lf 139100905971869) (lf 1630362445917470762) (lf 13087473688))) (node (node (node (lf 110512261243017) (lf 100067235512366) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 14832738507) (lf 1711436585662906428)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 1777753) (lf 3326259)) (node (node (lf 121506572230797) (lf 983141) (lf 121506572230797) (lf 121506572230797)) (lf 66524816023577) (lf 9298167940976408625308) (lf 3539313)) (node (lf 417827) (lf 869298094524989600) (lf 110016382146554406048989228) (lf 100066027552796))) (node (node (node (lf 17043571204103) (lf 138550143057966) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 6510207049) (lf 3187075)) (node (node (lf 118209782145159) (lf 1597560) (lf 118209782145159) (lf 118209782145159)) (lf 1089973376486105250) (lf 119311441666201) (lf 3178821)) (node (node (lf 1288046537603203086) (lf 138554706460786) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1414162721943142426) (lf 827491) (lf 3539325)) (node (lf 1482925) (lf 1876169) (lf 1657386792527921200) (lf 10603487262)))) (node (node (node (node (lf 9518817198302440800262) (lf 11677319203) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 860233) (lf 68727329415221)) (node (node (lf 927837190414786694) (lf 113262180548666) (lf 927837190414786694) (lf 927837190414786694)) (lf 96768768655502) (lf 1744981) (lf 3359007)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 9002857885867424759956) (lf 68725987057755) (lf 3539291)) (node (lf 53328528777241) (lf 95509714816837451367415836) (lf 66528037642281) (lf 133050571571216))) (node (node (node (lf 11208417415) (lf 1876003) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 129207314784459) (lf 843831)) (node (node (lf 5570256915) (lf 119859653066816) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 14832803989) (lf 3162411)) (node (node (lf 102265185861787) (lf 131956428636256) (lf 102265185861787) (lf 102265185861787)) (lf 101167352037526) (lf 139103322218709) (lf 3359083)) (node (lf 123708011454623) (lf 9298023808193998979228) (lf 130307900137643) (lf 123155503644696))) (node (node (node (lf 1812062219) (lf 13087653934) (lf 1812062219) (lf 1812062219)) (lf 1053944579064422562) (lf 14832738445) (lf 16980549821)) (node (node (lf 30238650327047) (lf 15033983072) (lf 30238650327047) (lf 30238650327047)) (lf 8855234388183685070992) (lf 53332287348761) (lf 3473723)) (node (node (lf 121506572181645) (lf 128658296356966) (lf 121506572181645) (lf 121506572181645)) (lf 106115288719529) (lf 15101305049) (lf 3277175)) (node (lf 1466531) (lf 680003) (lf 132507057873101) (lf 13087506460))) (node (node (node (lf 25840603750411) (lf 13087719478) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 7583948817) (lf 3326211)) (node (node (lf 1253401) (lf 119860592590926) (lf 1253401) (lf 1253401)) (lf 7852171315) (lf 1008925627771322520) (lf 3293509)) (node (lf 87971601793166) (lf 102816351084699) (lf 1876195) (lf 86871082516496)) (node (lf 1368103) (lf 1630279) (lf 132506990739632) (lf 102265185058846)))) (node (node (node (node (lf 1105927) (lf 12482723875) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 13490512009) (lf 139104664576213)) (node (node (lf 720655664502898824) (lf 12483076154) (lf 720655664502898824) (lf 720655664502898824)) (lf 62125695688749) (lf 7852466261) (lf 3490079)) (node (node (lf 50029725442067) (lf 123159932829786) (lf 50029725442067) (lf 50029725442067)) (lf 3825655831) (lf 68725987057749) (lf 3473761)) (node (lf 35736342700049) (lf 103916399665309) (lf 132506789404841) (lf 86871619387416))) (node (node (node (lf 84122371432583) (lf 15704809578) (lf 84122371432583) (lf 84122371432583)) (lf 58827831894059) (lf 1053962173263995074) (lf 8121131097)) (node (node (lf 99516339658901) (lf 128655746220096) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 5839151127) (lf 3359023)) (node (node (lf 85837127663781805736280084) (lf 15435874405) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558553) (lf 139103322218653) (lf 3539307)) (node (lf 106113677893777) (lf 1441187618913452080) (lf 129758144315562) (lf 128653061865496))) (node (node (node (lf 95118293082253) (lf 123156980039726) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 113813078204559) (lf 2072817)) (node (node (lf 100615985504407) (lf 15436636262) (lf 100615985504407) (lf 100615985504407)) (lf 63225878470707) (lf 66526963769417) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 1859683) (lf 3449251)) (node (lf 434221) (lf 1728707) (lf 130307900154029) (lf 123155772080156))) (node (node (node (lf 87420906365063) (lf 123157516910646) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 7584096273) (lf 3547567)) (node (node (lf 119309428007063) (lf 126457662455886) (lf 119309428007063) (lf 119309428007063)) (lf 4094074901) (lf 1558296054712582170) (lf 3359055)) (node (lf 18144022470681) (lf 102816283967642) (lf 1892455) (lf 102264245534736)) (node (lf 100616656707719) (lf 113812943986823) (lf 7718330419) (lf 113260301500446)))) (node (node (node (node (lf 2617434119) (lf 1597603) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 1044953874296258696) (lf 991347)) (node (node (lf 792721505079361672) (lf 131953878499386) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446959) (lf 14564368595) (lf 3227941)) (node (node (lf 32437673615371) (lf 128657491050586) (lf 32437673615371) (lf 32437673615371)) (lf 101717107957927) (lf 68725987057693) (lf 3162467)) (node (lf 88521357631641) (lf 139100906021021) (lf 1925227) (lf 100065759117336))) (node (node (node (lf 110511187370119) (lf 16241680498) (lf 110511187370119) (lf 110511187370119)) (lf 90068884532266470469812234) (lf 761933) (lf 13872496542763149099064)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 118761685926086) (lf 3506479)) (node (node (lf 86322065875085) (lf 16107044965) (lf 86322065875085) (lf 86322065875085)) (lf 66524816023605) (lf 8265136760400524181660) (lf 3375473)) (node (lf 8265006124671624741008) (lf 11806208974138999439392) (lf 62129722712141) (lf 138548666662936))) (node (node (node (lf 112161729937549) (lf 128654538260526) (lf 112161729937549) (lf 112161729937549)) (lf 7315234829) (lf 13893157006) (lf 1974465)) (node (node (lf 118209782161559) (lf 16107724912) (lf 118209782161559) (lf 118209782161559)) (lf 133603213615283) (lf 123709622509781) (lf 3473729)) (node (node (lf 17044242358287) (lf 133057014022256) (lf 17044242358287) (lf 17044242358287)) (lf 33539064422427) (lf 133606435250403) (lf 3391869)) (node (lf 1482915) (lf 1679555) (lf 9298240007367613317292) (lf 131951865233436))) (node (node (node (lf 113810124972175) (lf 128655075131446) (lf 113810124972175) (lf 113810124972175)) (lf 1360113478899384334) (lf 50033618214931) (lf 3277079)) (node (node (lf 119309428072601) (lf 13825409102) (lf 119309428072601) (lf 119309428072601)) (lf 12685058227) (lf 120410684874907) (lf 3162451)) (node (lf 18144022437905) (lf 35738222026781) (lf 127008828350631) (lf 113259361976336)) (node (lf 127005875364007) (lf 127008023109831) (lf 134156727894226) (lf 10604027934))))) (node (node (node (node (node (lf 155655) (lf 133051511095326) (lf 155655) (lf 155655)) (lf 8486322021408760414342) (lf 8486430125394151096454) (lf 2007157)) (node (node (lf 113811198828687) (lf 105565599039546) (lf 113811198828687) (lf 113811198828687)) (lf 96768768688294) (lf 133605361377491) (lf 3391773)) (node (node (lf 7969822186296669536392) (lf 15369683030) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443187381) (lf 1810525) (lf 3391835)) (node (lf 53330676293663) (lf 68723839311925) (lf 127008761233574) (lf 126453501706256))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 99739700883462732043010058) (lf 942167)) (node (node (lf 3422740499) (lf 13087801408) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 16443449557) (lf 3211559)) (node (node (lf 120407194837147) (lf 15369764960) (lf 120407194837147) (lf 120407194837147)) (lf 101167352135846) (lf 139103053766861) (lf 3211625)) (node (lf 123705863954585) (lf 139100905906333) (lf 1630362445917274154) (lf 113259898847256))) (node (node (node (lf 900812294115631238) (lf 102266258800686) (lf 900812294115631238) (lf 900812294115631238)) (lf 837765199746654370) (lf 15906480331) (lf 1711436585126035516)) (node (node (lf 47832447000599) (lf 14630469699) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 53332287348821) (lf 3211577)) (node (node (lf 121508719730843) (lf 1876088) (lf 121508719730843) (lf 121508719730843)) (lf 94300641405253634983526424) (lf 1843297) (lf 3309941)) (node (lf 811043) (lf 1597507) (lf 110016824868412175078228012) (lf 102265050841116))) (node (node (node (lf 25840603766799) (lf 102266795671606) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 7583948873) (lf 3195139)) (node (node (lf 819742003801809030) (lf 16912449603) (lf 819742003801809030) (lf 819742003801809030)) (lf 1482805) (lf 123709622493337) (lf 3195205)) (node (node (lf 720663361889681550) (lf 16912449656) (lf 720663361889681550) (lf 720663361889681550)) (lf 103916399648939) (lf 860261) (lf 3383707)) (node (lf 1876141) (lf 1745101) (lf 16175177961) (lf 10940039198)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 598025) (lf 68727597867093)) (node (node (lf 927837191354310790) (lf 117660227125306) (lf 927837191354310790) (lf 927837191354310790)) (lf 96218677297294) (lf 5973385299) (lf 3408159)) (node (node (lf 17044376608779) (lf 133055269191766) (lf 17044376608779) (lf 17044376608779)) (lf 1499191) (lf 53332555816989) (lf 3318163)) (node (lf 35736342732817) (lf 106115557187765) (lf 108807456308923179341512744) (lf 9664659472))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 129207314800843) (lf 712759)) (node (node (lf 5570453523) (lf 123158187999296) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 1761367) (lf 3244331)) (node (node (lf 119857371906203) (lf 133055940280416) (lf 119857371906203) (lf 119857371906203)) (lf 100617260679318) (lf 123709890928797) (lf 3391851)) (node (lf 88521223381137) (lf 1581121) (lf 129207851638955) (lf 10201374744))) (node (node (node (lf 2885902347) (lf 113261375242286) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 1062970472097464460) (lf 16980484317)) (node (node (lf 47832447049751) (lf 1876035) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827363070096) (lf 66526426882073) (lf 3506491)) (node (node (lf 121508719730837) (lf 131956831289446) (lf 121508719730837) (lf 121508719730837)) (lf 106115288719513) (lf 15101304993) (lf 3309943)) (node (lf 1859747) (lf 811075) (lf 132507057873069) (lf 113260167282716))) (node (node (node (lf 43432789794827) (lf 113261912113206) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 7584096333) (lf 3350935)) (node (node (lf 31337759301653) (lf 123159127523406) (lf 31337759301653) (lf 31337759301653)) (lf 4094107701) (lf 1794139) (lf 3342661)) (node (lf 87971601760398) (lf 103366643826858) (lf 1908965) (lf 10939924496)) (node (lf 88859811120682653817520134) (lf 98531217821732469624815622) (lf 1990771) (lf 105563719991326)))) (node (node (node (node (lf 1006706695) (lf 12483584058) (lf 1006706695) (lf 1006706695)) (lf 11879653543) (lf 15638143177) (lf 139104664576181)) (node (node (lf 792713258540826760) (lf 15369453626) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416622121) (lf 5973385237) (lf 3522847)) (node (node (lf 50031738724379) (lf 14630559834) (lf 50031738724379) (lf 50031738724379)) (lf 3691405351) (lf 53332555767837) (lf 3490145)) (node (lf 53328528744465) (lf 139100906021045) (lf 128108608430249) (lf 10200834072))) (node (node (node (lf 92918464454791) (lf 16107044899) (lf 92918464454791) (lf 92918464454791)) (lf 58827026554891) (lf 1053962173398212802) (lf 8121131065)) (node (node (lf 117108525703317) (lf 131954281152576) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783057) (lf 119311441748167) (lf 3408175)) (node (node (lf 85837127663781805736280076) (lf 15436914790) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524816023607) (lf 139103053717661) (lf 3244397)) (node (lf 123705863938193) (lf 1441187618913452064) (lf 129207784521898) (lf 131951596797976))) (node (node (node (lf 112710479126669) (lf 11677769774) (lf 112710479126669) (lf 112710479126669)) (lf 3288702989) (lf 13893189830) (lf 2072801)) (node (node (lf 118208171548823) (lf 15704342595) (lf 118208171548823) (lf 118208171548823)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3375425)) (node (node (lf 8117414157133615939724) (lf 131957099724906) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 864792845495992488) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 10773348927599370633250) (lf 1859779) (lf 132507057627309) (lf 15369207836))) (node (node (node (lf 96216999387271) (lf 12214640694) (lf 96216999387271) (lf 96216999387271)) (lf 26941189349391) (lf 1728595) (lf 3383707)) (node (node (lf 101715094446217) (lf 128656685744206) (lf 101715094446217) (lf 101715094446217)) (lf 7852236853) (lf 1558295504352788506) (lf 3408207)) (node (lf 18144022470673) (lf 1548349) (lf 7047274535) (lf 105562780467216)) (node (lf 127005875314855) (lf 127008023060679) (lf 134706483716307) (lf 117658348077086)))) (node (node (node (node (lf 9597689991) (lf 13825064995) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 1663051) (lf 991335)) (node (node (lf 1543675923) (lf 133053390143546) (lf 1543675923) (lf 1543675923)) (lf 62125695688721) (lf 14832804051) (lf 3260709)) (node (node (lf 50029859659787) (lf 131956025983066) (lf 50029859659787) (lf 50029859659787)) (lf 101717107957911) (lf 123709890978005) (lf 3228003)) (node (lf 88521357631633) (lf 106115557138589) (lf 59930565173323) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 983075) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 893005) (lf 2072701)) (node (node (lf 17044108140563) (lf 13825065027) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607917) (lf 118761685926038) (lf 3522863)) (node (node (lf 103914386186389) (lf 16108003440) (lf 103914386186389) (lf 103914386186389)) (lf 66524279119897) (lf 9298167940976811344028) (lf 3408241)) (node (lf 8265006124671490523280) (lf 12953559225) (lf 68726792478765) (lf 86871887822876))) (node (node (node (lf 112161730035853) (lf 131953073193006) (lf 112161730035853) (lf 112161730035853)) (lf 11879686315) (lf 113813011087502) (lf 1843393)) (node (node (lf 100615985488007) (lf 16241279043) (lf 100615985488007) (lf 100615985488007)) (lf 133603213631667) (lf 119311441764505) (lf 3506497)) (node (node (lf 1288047087694594070) (lf 16107110512) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 1414163272303001642) (lf 8634112179769926238370) (lf 3416479)) (node (lf 1417385) (lf 1745091) (lf 1974385) (lf 133051376877596))) (node (node (node (lf 113811198713999) (lf 131953610063926) (lf 113811198713999) (lf 113811198713999)) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 3375385)) (node (node (lf 119309428007049) (lf 138552290541646) (lf 119309428007049) (lf 119309428007049)) (lf 12148170901) (lf 120960977617098) (lf 3342675)) (node (lf 35736342749209) (lf 68723839311931) (lf 127558852821190) (lf 117657408552976)) (node (lf 127005338427527) (lf 118211393151111) (lf 134156727894194) (lf 15369224222))))) (node (node (node (node (node (lf 548871) (lf 10604183582) (lf 548871) (lf 548871)) (lf 1384489) (lf 1646665) (lf 68727597867123)) (node (node (lf 783713206245908614) (lf 12482797626) (lf 783713206245908614) (lf 783713206245908614)) (lf 792729753094504590) (lf 981902380739748034) (lf 3490077)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685058197) (lf 53332555817045) (lf 3473755)) (node (lf 18143888220177) (lf 68723839311917) (lf 1908841) (lf 128652524994576))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 120410416455883) (lf 942135)) (node (node (lf 5570224147) (lf 113262583201856) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 14564368533) (lf 3309863)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 101167352135830) (lf 121510733389981) (lf 3309929)) (node (lf 106113677910161) (lf 9298023808194401697964) (lf 1630361895557480490) (lf 117657945423896))) (node (node (node (lf 900812294652502150) (lf 105564793733166) (lf 900812294652502150) (lf 900812294652502150)) (lf 1053937981860438178) (lf 13758980237) (lf 16980549869)) (node (node (lf 30238650327059) (lf 14631329882) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607889) (lf 53332287348809) (lf 3359035)) (node (node (lf 121508719763613) (lf 16912449637) (lf 121508719763613) (lf 121508719763613)) (lf 106115288719541) (lf 6510321753) (lf 3342709)) (node (lf 1368227) (lf 581699) (lf 110016824881924623227781164) (lf 105563585773596))) (node (node (node (lf 43432789811215) (lf 105565330604086) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 7584096335) (lf 3260675)) (node (node (lf 963857191877664902) (lf 16913031292) (lf 963857191877664902) (lf 963857191877664902)) (lf 3825639475) (lf 123709622395033) (lf 3227973)) (node (lf 720663361889681550) (lf 103916399648923) (lf 893029) (lf 83572547584016)) (node (lf 1876149) (lf 1876173) (lf 16175177905) (lf 95668115193886)))) (node (node (node (node (lf 1597575) (lf 12214255651) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 14564270279) (lf 68727597867061)) (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 7852433491) (lf 3440927)) (node (node (lf 32437673631771) (lf 14362280022) (lf 32437673631771) (lf 32437673631771)) (lf 3825655859) (lf 68725718605909) (lf 3375457)) (node (lf 53328528777233) (lf 106115557187757) (lf 108807751456828358694338600) (lf 138548129792016))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 981897982156300482) (lf 13798705061769037660214)) (node (node (lf 15944596496403) (lf 15369502784) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783081) (lf 5973401683) (lf 3309867)) (node (node (lf 119859250954395) (lf 15033368672) (lf 119859250954395) (lf 119859250954395)) (lf 1515577) (lf 139103322218701) (lf 3457387)) (node (lf 106113677893785) (lf 35738222010417) (lf 129758144512202) (lf 15369175064))) (node (node (node (lf 5033385995) (lf 117659421818926) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 1695823) (lf 139104664395965)) (node (node (lf 84023517546404981246148614) (lf 1876163) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1466419) (lf 66526963769429) (lf 3522875)) (node (node (lf 6936696433977169445004) (lf 133056342933606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107875993) (lf 15101272225) (lf 3375481)) (node (lf 434211) (lf 1630403) (lf 139104127639757) (lf 117658213859356))) (node (node (node (lf 43432789794823) (lf 117659958689846) (lf 43432789794823) (lf 43432789794823)) (lf 15906218125) (lf 7584096329) (lf 3482023)) (node (node (lf 84628054252200188107210772) (lf 13825253454) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639445) (lf 1558296054712647754) (lf 3342663)) (node (lf 87421510402190) (lf 103366643826842) (lf 1941733) (lf 95667175669776)) (node (lf 100617059377319) (lf 118211393167559) (lf 7852679267) (lf 10603749406)))) (node (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 14564270217) (lf 134706483601589)) (node (node (lf 792721505079378060) (lf 126456320278586) (lf 792721505079378060) (lf 792721505079378060)) (lf 62125695688745) (lf 6241820693) (lf 3178789)) (node (node (lf 32437673615379) (lf 15369715802) (lf 32437673615379) (lf 32437673615379)) (lf 3691405335) (lf 68725987057741) (lf 3514795)) (node (lf 53330676293657) (lf 103916399599773) (lf 1049465172316979368) (lf 10939990040))) (node (node (node (lf 110510650499207) (lf 16107462768) (lf 110510650499207) (lf 110510650499207)) (lf 58827831861259) (lf 1679437) (lf 8121032761)) (node (node (lf 116560313385109) (lf 133053792796736) (lf 116560313385109) (lf 116560313385109)) (lf 132504104607919) (lf 119311441748119) (lf 3440943)) (node (node (lf 103914654638235) (lf 15704342629) (lf 103914654638235) (lf 103914654638235)) (lf 66524279136281) (lf 139103053652125) (lf 3309933)) (node (lf 106113677861009) (lf 1441187618913386528) (lf 1941613) (lf 133051108442136))) (node (node (node (lf 112711552966797) (lf 15369355310) (lf 112711552966797) (lf 112711552966797)) (lf 7315267629) (lf 113813011087502) (lf 2072769)) (node (node (lf 100615582834823) (lf 15705071722) (lf 100615582834823) (lf 100615582834823)) (lf 102816619602099) (lf 66526963769369) (lf 3408193)) (node (node (lf 8117414157133615890572) (lf 15704457322) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864792845361676440) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 1384611) (lf 11953940565911115726914) (lf 9298240007368016167084) (lf 126454307012636))) (node (node (node (lf 113809185431687) (lf 15369420854) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417126) (lf 50033618231379) (lf 3178773)) (node (node (lf 119307280490633) (lf 131955220676686) (lf 119307280490633) (lf 119307280490633)) (lf 7852171285) (lf 121510733439131) (lf 3457359)) (node (lf 35736342749213) (lf 35738222026805) (lf 6912794663) (lf 9664225296)) (node (lf 127004935774343) (lf 118210990497927) (lf 134706483716275) (lf 119857371365406)))) (node (node (node (node (lf 10134560903) (lf 13825761358) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 50033081294923) (lf 991319)) (node (node (lf 1812111379) (lf 12483231802) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 16443416787) (lf 3309861)) (node (node (lf 50031738740763) (lf 133055537627226) (lf 50031738740763) (lf 50031738740763)) (lf 101717107859607) (lf 123709890977997) (lf 3309923)) (node (lf 106113677910173) (lf 106115557073053) (lf 59930564976683) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 1335416) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 630797) (lf 1711436585663037532)) (node (node (lf 17044108140551) (lf 13826023502) (lf 17044108140551) (lf 17044108140551)) (lf 132503030833297) (lf 118761685827734) (lf 3162419)) (node (node (lf 121506572230805) (lf 16241279077) (lf 121506572230805) (lf 121506572230805)) (lf 35737953443865) (lf 9298167940976811278492) (lf 3457393)) (node (lf 319523) (lf 12953526449) (lf 68727060930637) (lf 10940022812))) (node (node (node (lf 1171471) (lf 133052584837166) (lf 1171471) (lf 1171471)) (lf 12684992683) (lf 6510207053) (lf 138554573062336)) (node (node (lf 118208171532423) (lf 16241942642) (lf 118208171532423) (lf 118208171532423)) (lf 837769598330101922) (lf 123709622509769) (lf 3522881)) (node (node (lf 1288047087694594062) (lf 138554572243056) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 1414163272303001626) (lf 8929260084949279064226) (lf 3473789)) (node (lf 1482921) (lf 1679561) (lf 7584194665) (lf 10469965852))) (node (node (node (lf 96217938911367) (lf 133053121708086) (lf 96217938911367) (lf 96217938911367)) (lf 97318524510375) (lf 120410953392339) (lf 3490073)) (node (node (lf 6789122479188201341064) (lf 119861129461846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443154611) (lf 120960977617050) (lf 3211609)) (node (lf 53328528793625) (lf 68723570860085) (lf 127558852821158) (lf 119856431841296)) (node (lf 127005875298439) (lf 127007486173319) (lf 134156727763122) (lf 126454441230366))))) (node (node (node (node (node (lf 155659) (lf 138549069316126) (lf 155659) (lf 155659)) (lf 3288670247) (lf 729161) (lf 68727329415253)) (node (node (lf 927828394321764486) (lf 13087752250) (lf 927828394321764486) (lf 927828394321764486)) (lf 96768768688270) (lf 1089990970819895490) (lf 3522845)) (node (node (lf 7969822190145161560200) (lf 128657222615126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16443220149) (lf 53332555817037) (lf 3490139)) (node (lf 35736342732825) (lf 68723839311901) (lf 66528037642313) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 129206509478091) (lf 843863)) (node (node (lf 3422773267) (lf 117660629778496) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 16443482325) (lf 3326247)) (node (node (lf 120409073901723) (lf 128657893703776) (lf 120409073901723) (lf 120409073901723)) (lf 828762948696850582) (lf 139103053766813) (lf 3342697)) (node (lf 123705863954577) (lf 9298010295745849426076) (lf 130307900334251) (lf 119856968712216))) (node (node (node (lf 1006739467) (lf 11677491246) (lf 1006739467) (lf 1006739467)) (lf 1053944578930204834) (lf 15906611405) (lf 16980549853)) (node (node (lf 47830836371475) (lf 15033172035) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320616) (lf 66526963769431) (lf 3391803)) (node (node (lf 103914386137229) (lf 16913309820) (lf 103914386137229) (lf 103914386137229)) (lf 101717107974297) (lf 1585320401323098144) (lf 3252619)) (node (lf 1400995) (lf 614467) (lf 139104396091627) (lf 10469531676))) (node (node (node (lf 43433863553039) (lf 12214362166) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 6510206993) (lf 3293443)) (node (node (lf 963870386419851398) (lf 117661569302606) (lf 963870386419851398) (lf 963870386419851398)) (lf 4094074931) (lf 1008925627905638600) (lf 3260741)) (node (lf 87971601793174) (lf 103916399583387) (lf 958565) (lf 85771570872336)) (node (lf 1026919682631073954) (lf 1026937276964864194) (lf 16175145137) (lf 100066161770526)))) (node (node (node (node (lf 13020446854) (lf 12215148598) (lf 13020446854) (lf 13020446854)) (lf 3288670217) (lf 15638012103) (lf 112434528969722038816768052)) (node (node (lf 6493974569610265067656) (lf 123157785346106) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622125) (lf 5704933397) (lf 3473695)) (node (node (lf 50029859676187) (lf 138552827412566) (lf 50029859676187) (lf 50029859676187)) (lf 3825655847) (lf 68725718605853) (lf 3408225)) (node (lf 53330676293661) (lf 106115557187741) (lf 132506789404873) (lf 85772107743256))) (node (node (node (lf 7305658333200028598407) (lf 15704342563) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 1053955576194228418) (lf 8121131113)) (node (node (lf 10182981059645284720658) (lf 126456722931776) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 97318524493969) (lf 5973401623) (lf 3326251)) (node (node (lf 119859250970779) (lf 138553498501216) (lf 119859250970779) (lf 119859250970779)) (lf 35737953558581) (lf 123709890863261) (lf 3506539)) (node (lf 123705863938201) (lf 35737953509409) (lf 129758144512170) (lf 126454038577176))) (node (node (node (lf 15944059559947) (lf 119858445107246) (lf 15944059559947) (lf 15944059559947)) (lf 4094009387) (lf 1504245711217672206) (lf 1139544861982818492)) (node (node (lf 87421443301511) (lf 15435874371) (lf 87421443301511) (lf 87421443301511)) (lf 63225878454323) (lf 53332287332377) (lf 3277117)) (node (node (lf 8117288054694580748428) (lf 15436021862) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288703129) (lf 123709823844512) (lf 3424633)) (node (lf 434217) (lf 1663171) (lf 139104127639725) (lf 119857237147676))) (node (node (node (lf 43433863667727) (lf 119858981978166) (lf 43433863667727) (lf 43433863667727)) (lf 8707709976289488486540) (lf 6510157841) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 15369617486) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7852204085) (lf 1558296054712647706) (lf 3342667)) (node (lf 1318945) (lf 103366643761306) (lf 2007269) (lf 100065222246416)) (node (lf 127005338443943) (lf 127007486189767) (lf 64329148424243) (lf 13087522846)))) (node (node (node (node (lf 2617368583) (lf 1335363) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 15638012041) (lf 1135041811574325428)) (node (node (lf 792721505079378056) (lf 128655343566906) (lf 792721505079378056) (lf 792721505079378056)) (lf 35737416622097) (lf 7852433429) (lf 3195173)) (node (node (lf 50029859659795) (lf 126458467762266) (lf 50029859659795) (lf 50029859659795)) (lf 3691307031) (lf 53332555702301) (lf 3539297)) (node (lf 53330676293649) (lf 139100906021037) (lf 1080992018976014504) (lf 95667712540696))) (node (node (node (lf 92919001325703) (lf 16241279011) (lf 92919001325703) (lf 92919001325703)) (lf 90068884478223274941366282) (lf 6241755211) (lf 8120901689)) (node (node (lf 116560313417877) (lf 12885884992) (lf 116560313417877) (lf 116560313417877)) (lf 132503030849681) (lf 118211661586583) (lf 3457327)) (node (node (lf 121506840682651) (lf 15705350250) (lf 121506840682651) (lf 121506840682651)) (lf 35737953542169) (lf 9298167940976811344076) (lf 3285391)) (node (lf 123705863905425) (lf 1441187618644951072) (lf 68727060930667) (lf 10201530392))) (node (node (node (lf 94568470151309) (lf 126455514972206) (lf 94568470151309) (lf 94568470151309)) (lf 7315365933) (lf 13893189774) (lf 1974497)) (node (node (lf 118207768879239) (lf 16107044931) (lf 118207768879239) (lf 118207768879239)) (lf 133602945179827) (lf 103972048106303450790821912) (lf 3440961)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 106994141370980030466244642) (lf 3375485)) (node (lf 1417379) (lf 1646787) (lf 8855504637150434525356) (lf 128653330300956))) (node (node (node (lf 96217938927759) (lf 126456051843126) (lf 96217938927759) (lf 96217938927759)) (lf 1360113478899417102) (lf 63228026216531) (lf 3211543)) (node (node (lf 119309428007061) (lf 133054732320846) (lf 119309428007061) (lf 119309428007061)) (lf 12416622771) (lf 121510733373595) (lf 3539279)) (node (lf 53328528793629) (lf 35738222026797) (lf 128108608413863) (lf 13087408144)) (node (lf 100617059360903) (lf 127007083520135) (lf 133605898215603) (lf 123155906297886)))) (node (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 58829979639883) (lf 991287)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 14295916693) (lf 3326245)) (node (node (lf 50031738707987) (lf 14630715482) (lf 50031738707987) (lf 50031738707987)) (lf 100617327796375) (lf 123709890977949) (lf 3342691)) (node (lf 123705863954589) (lf 139101174472861) (lf 1630362445917470794) (lf 10201096216))) (node (node (node (lf 110512261177481) (lf 16912769148) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 7315628109) (lf 1711436585663037500)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 118211594469526) (lf 3309875)) (node (node (lf 103914386186381) (lf 16242221170) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023593) (lf 9298154428528259072156) (lf 3482023)) (node (lf 352291) (lf 12953526433) (lf 68727060930605) (lf 95667980976156))) (node (node (node (lf 17043571204107) (lf 11677925422) (lf 17043571204107) (lf 17043571204107)) (lf 11611234445) (lf 7583948877) (lf 3162371)) (node (node (lf 118209782210711) (lf 983107) (lf 118209782210711) (lf 118209782210711)) (lf 1089971177462849698) (lf 123709622509721) (lf 3547567)) (node (node (lf 1288047087694561294) (lf 16241328242) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1414163272302936090) (lf 8929278099347788546210) (lf 3506557)) (node (lf 1876137) (lf 1745097) (lf 62129722695729) (lf 138548935098396))) (node (node (node (lf 113810124955783) (lf 12214796342) (lf 113810124955783) (lf 113810124955783)) (lf 97318524477583) (lf 133605092925651) (lf 3522841)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685090997) (lf 120960977551514) (lf 3293529)) (node (lf 35736342749201) (lf 68723570860077) (lf 1044962122311188646) (lf 123154966773776)) (node (lf 6715398561535624495238) (lf 127008023044231) (lf 1099011914909499570) (lf 128653464518686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21424b2c4830971 0x21124b3c77f0536 0x1dca4b4c29b054a 0x25a64b4876d0532) (w 0x24b44b5c46511f1 0x21fa4b7c95b12db 0x1d8c34449718c52 0x56c4b9c6d30d13)) (q (w 0x25de12f844a92eb 0xed24bcc7630da5 0x13543d9497b92e6 0x56a4bec95b1252) (w 0x22740c1897f823a 0x115a4c0c91f100a 0x186c496498380f6 0x19c436e4985924a))) (q (q (w 0x261e30d87ae8dbb 0x1a441db866f0db5 0x1d3e3a8874e9313 0xeda3a8c02308b1) (w 0x474447498b854a 0x263e2ac857a931b 0x1ac24c8c4e107cd 0x186c4a549938ec6)) (q (w 0x1a24386499592b6 0x25c24ccc15f132f 0x186c4ad49718c36 0x267630d88049337) (w 0x25c44a7861f10ed 0x1b163b186c492e3 0x11c43c1499f8e1a 0x11c43b449a19296)))) (q (q (q (w 0x1ba4385869c9347 0x269e1ea89a583a6 0x24924d4c3f912e1 0x25e435849ab8c36) (w 0x26be21584fa935b 0x114a4d8c32d0649 0x8642cb49b387f2 0x26de30f8878936b)) (q (w 0x12fa4dcc48309f5 0x1d8c39c49bb8ea2 0x26fe2138456937b 0x1162349c6710d25) (w 0x1d1c39949c180ea 0x170e1ea85c30dca 0xdba372c2410515 0x11c43c549c38452))) (q (q (w 0xc924e3c92d138b 0x264c39c49c985b6 0x273601284589397 0xeda4e7c2db06d5) (w 0x142c3ec49d18532 0x1cfc34749d39236 0xde43ec49d58d6e 0xecc1bc87ce93af)) (q (w 0x1f9412087e893b3 0x225430d889c93b7 0x1874313894e93bb 0x278630e895a93bf) (w 0x277a4f1c61d1259 0x187445b49df8ab2 0x279e30d88ae93cb 0x24124f4c0d70979))))) (q (q (q (q (w 0x24324f5c61b0c3a 0x27b64f5894f0c4e 0x60c4f7c11d02b9 0x27ce30e884c93e3) (w 0x18ac43f49f590be 0x187c43649f78c3a 0xc8a4fcc9f7121a 0x27ee0f985810446)) (q (w 0x1dfa4fec23104ed 0x16024ffc18302fe 0x7240074a0183f6 0x28160d3816a9407) (w 0x186c48e8559122d 0x1d4c35e4a078c32 0x74c16986950d7b 0x282e06f816c9413))) (q (q (w 0x11fc25d84a30bf1 0x103c2bb8594941b 0x283e1bd83b08aef 0x18fa508c3030c2d) (w 0x1782509c60d06fa 0x11250ac2950b12 0x27540ae4a17803e 0x5f405f815e9433)) (q (w 0x287617b82dc9437 0xd6c50fc6c50da5 0x28860c1837b0766 0x15f2511c3bf02d5) (w 0x25cc0af4a2583f2 0x1c3a514c3b5144f 0xdb2515c7590eb6 0x34c0b54a2d8732)))) (q (q (q (w 0x2304410800e945f 0x20fc472800e9463 0x28d61a680fc9467 0x1b6c389c7150e25) (w 0x1bd639f86f4946f 0x28e63ac875b0da9 0x1c3451dc7630e01 0x28fe33786ca947b)) (q (w 0x1a2c520c75b0d8d 0x28fe51f87069487 0x204e4438813001d 0x20964628825001d) (w 0x1d5a522c813024a 0x20540074a479476 0x232400748159146 0x14a41f34827904e))) (q (q (w 0x109427f45298a5a 0x136e26d89908a5b 0x9e435bc66d0d6d 0x1ac413c49918db2) (w 0xf4427d46b18ce6 0xb341ae4a49879e 0x243c30e89629497 0x23e430f886a949b)) (q (w 0x21a4407800e949f 0x1aee33886ba901f 0x229c43683331219 0x294e315888094a3) (w 0x21fa52ac1f90655 0x295e438886d098e 0x1a423acc75b0eb1 0x1d5434b466f8cde)))))) (q (q (q (q (q (w 0x23fa348c1d30d86 0x194c44049e393c6 0x240c41081e694b3 0x296e37083d49043) (w 0x20fe4a3883f03cd 0x2976445861d1139 0x297e3f9861d1009 0x2012530c4df13f1)) (q (w 0x1a7a531c7e70c3e 0x2692335c1d30cd6 0x17ea176c3d505da 0x26962b4869f8ade) (w 0xcaa532ca370769 0x2092533c1c50392 0x9041414a69824e 0xf341e884be94d7))) (q (q (w 0x29be12085b094db 0x29c645b86191169 0x29ce432861f116d 0x29d6438861f1259) (w 0xed253bc5590b5d 0x7e41444a799322 0x1bc63b186f094f7 0x1d6c3814a7d8e1a)) (q (w 0x2a061fc845894ff 0x1602541c6f50d1d 0x2da542c1ef0b22 0x12a618284a90296) (w 0x240a042c08508b1 0x1602543c9430c3a 0x7e41454a8983f2 0xdec1bc87de9517)))) (q (q (q (w 0x22541bc87d4951b 0x1efc1c38860951f 0xf341e985829523 0x2a564c4815e9527) (w 0x1a464a086910685 0x2a5e4058849001d 0x299e5368a67001d 0x207645e881d001d)) (q (w 0x53a54cc2fb016d 0x15bc2fc4a9b8a4a 0x27540af4a9d8ad2 0x7141004a9f84f2) (w 0xe2c16a836a8403 0x19b6336873c9543 0x1cf642684c710bd 0x1f44497850f1221))) (q (q (w 0x1d8e3b187289547 0xd7a552c3fd08b1 0xeda553c3810462 0x26441db4aa9852e) (w 0x272e4e585e09557 0x16842f089bd0e51 0x2ab61fd8458937b 0xfec557c08108b1)) (q (w 0x2ace0cc81669563 0x25e43944ab581a6 0x76c0f083528e53 0xf341e7845292f3) (w 0x2ae651c83b2956f 0x106255dc7630ead 0x11c44844abd8446 0x2b0606e800e957f))))) (q (q (q (q (w 0xdb2561c02b08b1 0xd72562c2f705fe 0x2b261d98ac7943e 0x1a54565c7530cbd) (w 0x8cc566c1d30012 0x1c43be4acf845a 0x2012534c12714d2 0x8c413d4ad18c0a)) (q (w 0x2b46568880695a7 0x2b5613b89ad0769 0x197e330865f0011 0x1162330c7590e75) (w 0x96c1234ad7805a 0x2b6e3ad86b295b3 0x2b5c1454add8d8e 0xcc419987b695af))) (q (q (w 0x2b8650f835e95bf 0x2b8e44e823110bd 0x2b9642083331089 0x1b32573c12709f9) (w 0x15a42ae46718ce2 0x1b143ab455d8396 0x2ba603f816a8d9b 0x18fc11485b50b5d)) (q (w 0x2bb6215845a95d7 0x16ba577c47111e9 0x11c43d94af18b8e 0x2bd6238880095e7) (w 0x238255fcabf0ef5 0x9da57bc8a30666 0x1cfc39649cb9396 0xa1a57dc6c915f3)))) (q (q (q (w 0xa1a57ec25d04c6 0x8c42d14aff8426 0x168c57d835e9603 0x2c0e3ad872a95f7) (w 0x1402395cadb0e55 0x1be256dc3cf07a2 0x2a5a37cc6e10ea6 0x1e1a582c07f0106)) (q (w 0x9c414c885b052e 0x2c262db8642960f 0x12f219ac335116d 0x22ca585c4dd07da) (w 0x120c2804b0d88d2 0x2c462a68166961f 0x2c4e10082150649 0xf9a58ac51d09fd))) (q (q (w 0x147427d4b178a3a 0x2c6e1c087c49633 0x2c76014802d097d 0x205258fc4a107cd) (w 0x12f2590c8a500fe 0x11a43b94b23805a 0x2c9e20684ba964b 0x2ca626c84dd07cd)) (q (w 0xcaa595c3fb097d 0x76c1aa4b2d859a 0x2cc624d83e6965f 0x5a2599c51b162d) (w 0x1d6c3794b358a96 0x8c22a46c78d8e 0x2ce6041845a966f 0x3a59dcb130655))))))) (q (q (q (q (q (q (w 0x190a3cac7a10f2a 0x1b82339c6730eae 0x1b861ea80091596 0x193632683070c2d) (w 0xcaa0eac1d5001d 0xb6c1b84acb85b6 0x156e2b4855a967b 0x14f2532ca650a8d)) (q (w 0x12ea29dc53b07c6 0x136c4f4453d8906 0x2d0625385f8967f 0x114a5a1c48109fa) (w 0x147c27e4b458856 0x2c9e59384be968f 0x151a5a4c0e1001d 0x110427e4b4b932e))) (q (q (w 0x3040ad4b4d8a02 0x2d4616d8600969f 0x5725a9c75b0d15 0xdec0bf835d1486) (w 0x2d5e21784fa96ab 0x1c025acc3870765 0x1c0627686738ce6 0x1125adc5b70b3d)) (q (w 0x8845aec0210822 0x1c0e5a9870296bf 0x2d4e08e84f112fe 0x138e27284e307cd) (w 0x139620f810f09e1 0x1cb6396873f0e09 0x107c39fc5a509da 0x2d8e0fd800e96c3)))) (q (q (q (w 0x1125b2c10d02b5 0x2d9e04c80950036 0x13c25b4c3f9097d 0x2bfc1454b6b8a12) (w 0x196c32983a895ff 0x1164012808496db 0x2dc651e854696df 0x8840214b7389de)) (q (w 0x2dde2e685ac96eb 0x1e45bcc1a102d5 0x2df615185e096f7 0x2df25bfc2db0bf5) (w 0x48c0b44b7d8b12 0x79c2e585969703 0x119442d4b838c2a 0x2e1e2c8857c970b))) (q (q (w 0x13542a34b8983e6 0x2e360be87969717 0xca25c7c70f0a8d 0xf525c8c1f1069a) (w 0xc407e46eb8dd6 0x17640fa8b869727 0xb42be4b8783ce 0x76c5c1857b172b)) (q (w 0x17e430a8611170e 0x215a5c3c3e30ab2 0x2e6642f8b978c36 0x190a5cdc0d90f2d) (w 0x194c4304b9d9472 0x2e864cb815a973f 0x2e8e38b86dd16b1 0x12ea5d2c4651095))))) (q (q (q (q (w 0x114a5d3c4b90056 0x153a5d4c457004e 0xfec59b4bab836e 0x2e8c2a34b379656) (w 0x2eb61b482429747 0x7cc5d7c61f1081 0x172c0f385910afa 0x2154405846510b6)) (q (w 0x15f418f81fe9763 0x17625c1c5591706 0x21445c181db0cae 0x12ec1fc884b1762) (w 0x21545c383e30972 0x180425186151016 0x15642fc861110be 0x12e25c1c9f51732))) (q (q (w 0x3a5c3cba70806 0x2ec6424880b1752 0x21244058b490649 0x2ece01482009693) (w 0x2eca5dac323064a 0x2ece191832503ba 0x17e430082fd0c2d 0x2e645dcc559176f)) (q (w 0x21545c183e70b9a 0x11a43b64b839092 0x2ef610d83289777 0x2e925dfc3490645) (w 0x90c2d94bc19366 0x2f160f9857c9787 0x17442d98bad09fd 0x12041f38443088e)))) (q (q (q (w 0x2f042424bad8ab2 0xf9c22184eb1092 0x2e645c1884910aa 0xb40074bc190b6) (w 0x76c2cb857b0afa 0xb5c1fe81fe978f 0x165c0f3857b0afa 0x15f401684009793)) (q (w 0xff42c14bcb8af6 0x2f2400781f5179b 0x12742fd885b174a 0x15645c18bc1178e) (w 0x202c42a88491732 0x15ec4da85829783 0x213c24189f4936b 0x18fa5e0cb831782))) (q (q (w 0xffc0074bc98c66 0x12125e7c8491016 0x2f3c2758b831092 0x2e6442a8559136a) (w 0x2f1c32985d897a3 0x21244058bd107c6 0x21542ac8bc110a2 0x165c5ca4bc19732)) (q (w 0x17ec30b81dd001e 0x12041f38bad0b9a 0x202c4da8bc1109e 0x15645c1884910aa) (w 0x27342c14b959732 0x15640078bad87fa 0xb642168bc29783 0x15645e5859103ce)))))) (q (q (q (q (q (w 0x21244058bc09787 0x11fc24e85fb1786 0x172c2e483e70902 0x212442a880b172a) (w 0x2e0e5cc85591706 0x216a5c6cb8d0fc9 0x4741b04b95974a 0x2c662148b18974b)) (q (w 0x13a25e0c11d09e1 0x2f0e25c84bf01b2 0x17e2374c6e907a9 0x2f463018bc78aa2) (w 0x2b040b58071001d 0x60c0cb87e50eda 0x2b06424880b02de 0x1c1a37cc6f907a9))) (q (q (w 0x2d643df47078e2a 0x2f5626c8b8697a7 0x2e6a5ebc42d0b59 0x2b964228ae50682) (w 0x2f2a5cdc07f08b1 0x90c5d381db0b2e 0x10b427e8369001e 0x2f641fe800e97b3)) (q (w 0xf8c25184a7136a 0x90a5ecc6010bf2 0x2f625edc36304ba 0x212442a880b0cae) (w 0x2f643298bb697b3 0x29dc2ac85ad10aa 0x27d25eccb831732 0x2124405800f174e)))) (q (q (q (w 0x12e2405c5f90946 0x2f7e4fa8bdd87f2 0x202e5cc85591015 0x109c5ca8651176d) (w 0x2f64428880b07ce 0x15642d6884910aa 0x572405cb831732 0xb41954b9580ca)) (q (w 0x15761e9855c97b3 0x156a10bc217142d 0x724170455b8396 0x7fe0e281fe85c3) (w 0x157a242c3d10909 0xf34200455f8396 0xb7e0e482de8803 0x90a243c3d1090d))) (q (q (w 0x71c1234243838e 0x9160e38244848f 0x80a216c3cf0859 0x15ac2bb4203838a) (w 0x100e1e684028aef 0x284216ec1c905b9 0x15bc30b4a118ade 0x9260e382488c2f)) (q (w 0x175a218c3cf0861 0xf3c21745d78ada 0x10ce1e78432885f 0x17622cbc56b0b2d) (w 0x15b42ea45d98ada 0x16562b585948bab 0x2b6250bc1c91439 0x129c3264a1d838e))))) (q (q (q (q (w 0x7260e48bda8c9b 0x162a11bc1bf046d 0xf141f5458b8ac6 0x108e1e3842287d7) (w 0x163211cc1bf0471 0x159c307458d8ac6 0xb4e0e082d28c1f 0x17022e2c5650b89)) (q (w 0xf2423d45c18aca 0x7ae0de81ea88f7 0x154a2aac1c30aa9 0x70c2ab45538386) (w 0x2b6606a8b908aaf 0x1a42504c1c11411 0x71c5b146919076 0x2b3e0df8ace96c7))) (q (q (w 0x220ebc1d7001d 0x19a400446678cce 0x198e33180088cd3 0x74a004c6650011) (w 0x1a5c0e946658d2a 0x1a5e34c81d28d2b 0x74a34cc69b03a5 0x1b8c1ea41d38d3a)) (q (w 0xf5637383d48d37 0x18b234ec7490c59 0x1d6c341462d8e96 0x19f638a867c8d07) (w 0x19fa342c7150d09 0x1b7c343467f8dbe 0x1b7e3a987188d0f 0x1aa2350c7530d41)))) (q (q (q (w 0x1d5433146a98ea6 0x1a563aa86948cc7 0x1c6a34dc7550d35 0x1d1c34b46e38e8e) (w 0x2639b80088d2f 0xf5234cc7370d31 0x1c2c37f43d58e6e 0x199e38586668dcf)) (q (w 0x1a9a374c70b0dd1 0x1b4435746a78da2 0x1b0636886c08d5f 0x3a334c6d10cd1) (w 0x76400741c5838a 0x72e0e5800e83b3 0x3a0e3c1c7001d 0x1f8c00746d1902e))) (q (q (w 0x1c2e416800e8dff 0x3a38ac839001d 0x1ef40074719906a 0x1cde41e800e8e37) (w 0x3a3a3c831001d 0x2c0f3400f8ed6 0x79e40c81e68017 0x154a2aac3cb0aa9)) (q (w 0xf2c2ab45538796 0x15562b085548aaf 0x155a2a9c5610aa5 0xf4c2ad45578ac2) (w 0x157e2b4855e8e93 0x19322bbc2190aed 0xf4c0e5464d8ade 0xf0e1e186d08397)))))))) (q (q (q (q (q (q (q (w 0x1bfa0f3c8cd03cd 0x234438546d18fde 0x1c2e46e87148dff 0x1c6a38ac8d90e31) (w 0x238439b47198f92 0x1cde46a87468e37 0x26d2007c777001d 0x10b40e3865707fa)) (q (w 0xb723a3c3e70902 0xffc242474b83fa 0xb40e247539406 0x7742cb857d0eab) (w 0x26d43a985fb0c2e 0xf8c21486530cae 0x202c42a88490e8e 0x2e0c2ac85ad14ee))) (q (q (w 0xc6c50b47479732 0x1dae366863e8eb7 0x9419547bd86ba 0x205e0058a028fc7) (w 0xeda40cc3790765 0x974122482d8682 0x168a418c37106da 0x199c35f483586b2)) (q (w 0x126c5a0483985a6 0x17ec24e8600907b 0x113c541815c91ab 0x2e4621884529683) (w 0x107c3218abb16b5 0x20f44278a910aa2 0x16dc281851b0a56 0x6cc5e94bdb90c2)))) (q (q (q (w 0x1e5c2a7876d02f6 0x37c06c84690fca 0x1cc430f86dd1082 0x218432b885b16b6) (w 0x2b9442288590ca6 0x1ef25e9c85f0cb6 0x210c3f2811d06f6 0x187c4208b5101be)) (q (w 0x23542fc82cd0c06 0x27d425d8bd30aa2 0x217c5ab884f083e 0x212c5ed88610b6e) (w 0x196c422865710b6 0x212442a83e70ca6 0x27d23dec74710b2 0x13644fa4bd388fe))) (q (q (w 0xf9c5e987bd17b7 0x19aa3dec84910aa 0x2f6c5ef4be1870a 0x2f7e20d845697b7) (w 0x2e643de8bd317b5 0x1ef6424885507ce 0x44c3218a4709e1 0x72a5e9c3810a1e)) (q (w 0x161c4d34bdb81b6 0x143c2724be38b12 0x2f1e2398bc697cb 0x2edc3b185510b3d) (w 0x1c0432184730eae 0x2154281852f1522 0x13925f3c63b07c6 0x1efc548850f0ce6))))) (q (q (q (q (w 0x6cc5dd46738c76 0x1b744b483b49777 0x190c3f28761034e 0x1efc54886730a1e) (w 0x2f9c2a7816f1776 0x195c422885b0b6e 0x21643de841f0cb6 0x27d2339c63b0e8e)) (q (w 0x2da25ddc4411366 0x27d45728be788e6 0x1b7451d8b5909de 0x43c32187610eae) (w 0x18ec3df8a910a1e 0x1602572c85f108a 0x17841fc858516de 0xedc36c866d13ea))) (q (q (w 0x6cc3cb89690682 0x21143f28ae5035e 0xed2572c16f10be 0x1efc548850f173a) (w 0x2b940d3819f12d2 0x16dc5dd854f02de 0x196c32b884510b6 0x1ef45cc86731096)) (q (w 0x19ce31d874710b2 0x1802548c55116b5 0x2be45484ae58aa2 0x1986330863e9523) (w 0x1e5c1a0818716b1 0x1d8436e89f509be 0x211428783870c86 0x212a5ddc85f0cb6)))) (q (q (q (w 0x2fa620d841f1366 0x1544420860316fd 0x1d645ad861f0c7e 0xecc36986d50ec6) (w 0x9844bb4beb8b6e 0xb6c1b582450866 0x21642758beb06e6 0x2ec035883892ef)) (q (w 0x5741ae8a13002a 0x1a24362875902b6 0xdec1d986d30daa 0x21044bb8843023a) (w 0x2024423817b0c3e 0xd0442d85b70bd6 0x113442c8be910be 0x2c4406e8a969013))) (q (q (w 0x2d6c39684f29073 0x26d425f855108e6 0x42454b83ff01ba 0x2fa442d88551072) (w 0x20e63a388591732 0x5741b9810902a5 0x1cc436e86930766 0x26d402e855116b6)) (q (w 0x26cc1fc844508b2 0x1f940bd88091096 0x1e5c1a08be91072 0x2eec3df89f509be) (w 0x15342a4884510be 0x1ef45cc88550cb6 0x216442d85b70ce6 0x2c54b46738e8e)))))) (q (q (q (q (q (w 0x20e623985fc9013 0x2b92339c6570ce5 0x2e7a4bbc2cd08e6 0xb344d846738ce6) (w 0x2b960708a969363 0x1efc1bd81251085 0x1f925cccb590766 0x61c0bd87bf0246)) (q (w 0x12ea5ccc3411732 0x2e643cb84df01b2 0x1cc430f86dd1082 0x2edc20d85510b3e) (w 0x27d42418b4d09f6 0x2114430885b0b6e 0x217c32d86530cae 0xf8c3a3885910aa))) (q (q (w 0x1ef4339884f0a3a 0x1d1e1ff84be8ce7 0x13ba3dec6dd0765 0x186442f4b998e0e) (w 0x1c025ddc85d173f 0x13ba5f5c5b7083e 0x1bd42274bed8e06 0x1d8436e83b897df)) (q (w 0x2fce4b983b297e3 0x16cc5fac2610bb1 0x2fe605c84bc97ef 0x1cd25fdc0250389) (w 0x5aa5fec5c10dd2 0x2e9c54b4bff80e2 0x2ec627c8bb09803 0x5aa601c1a3145d)))) (q (q (q (w 0x16f44d34c0581b6 0x1d6431f45bd8b7e 0x106c08484fe980f 0x302e23984ba9813) (w 0x3036087850f09dd 0x12fa607c0b502a9 0x14343744c11804e 0x202642a88089827)) (q (w 0x11ea60ac18f14c9 0x107c27646f98df2 0x306606984ba982f 0x306e299853507cd) (w 0x11cc2d6841b09d9 0xeca405c80b0ab2 0x121c25c4c1d832a 0x308639985c0983f))) (q (q (w 0x15641f9858f0af5 0x309606984bc9847 0xc925c1cc231705 0x7f42c14c27868e) (w 0x156454b8c2987fe 0x27a61ff89e89857 0x210406c8bcf0979 0x1e5c30d861f10ae)) (q (w 0x1cf6260873d09aa 0x2b044224bcf90be 0x18f2616c6591583 0x30b42a34c2f8c16) (w 0xdcc4e188429863 0x1544320837b0b4a 0x19445db884510c2 0x1c3c3b187590cb2))))) (q (q (q (q (w 0x12242468c310e1a 0x42405484730df2 0x214c42a84f109da 0x30ac42c841f108e) (w 0x1c3451d885d1082 0x118422e8c2d0a8e 0x187c4fa861d10ae 0x2f3c232885b0c36)) (q (w 0x16b2054cb9f10be 0x1954560448d8ab2 0x184423f85f890a7 0x21843288b849387) (w 0x12f2054c0a90a12 0xfcc2c04ac181b2 0x2e7e30985fa970b 0x16b22f9c5f31785))) (q (q (w 0x2425e7c5c90852 0x35c5c64c2b888a 0x1d1a5c6ca9701ba 0x120c54b874781c2) (w 0x186442b884110ba 0x27d442f861b0c3e 0x167a054c0a9109e 0x300221bc43f086e)) (q (w 0x19ac3934c018906 0x30c61f984b8985b 0x28ae3208a2b0a8d 0x28de1d98a370a8d) (w 0x1ef61bd87bd0e2d 0x40a113c03b044d 0xfdc2c14c339532 0x103c2be4c3583fa)))) (q (q (q (w 0x28445d94c378b06 0xde460a4bb38c2e 0x30ee18386169873 0x1564246844117ad) (w 0x30f61ff84bc97af 0xdc41b782f905bd 0x31065018370987f 0x292a621c0d7152d)) (q (w 0x13f42fe8c458212 0xa8c19f8a0e988f 0x20d641a84f09893 0x16f419f82a30761) (w 0x190c320860d0c16 0x16b411f85d88b7b 0x137c2a74c4b8b66 0xf7c1f98c1e989b))) (q (q (w 0xfcc57284bc983f 0x186c30f88571082 0x2eec33984dd10be 0x2a44288c4f93ea) (w 0x314616d83228153 0x56a629c0b7020d 0x19ac3a24bed97da 0x315e29083e698ab)) (q (w 0x111c5fa4c598a4a 0x8da5fac5ad0b66 0x30f2355c6970d56 0x37425e4c5b81ba) (w 0x317e1fa84bc98bb 0x15f42bd802d03fd 0xca417b82e098c3 0x36c0fe8c638656))))))) (q (q (q (q (q (q (w 0x319e2e485ac98cb 0x16b42d985d10485 0x31ae0708c3c98d3 0x31b62bd840d1795) (w 0xed2637c37b0765 0x10a45bb4c7186f6 0x31ce16f836a96ef 0x202263ac03b0209)) (q (w 0x29921d0c3a10746 0x2ae4320480986f6 0xb6c11f836a9573 0x31e60ca880898ef) (w 0x23a63dc2db06d9 0xb6c5da4c7d80a2 0x32060ac84ee98ff 0x155e2ab86df0cc9))) (q (q (w 0x2132641c42708a5 0xfe42bd4c858c46 0x1e45c6816a990f 0x5f40c987e50eda) (w 0x10944d94c8982de 0x323621383e69917 0x12f2647c2610485 0x2a5a648c3fb0ea2)) (q (w 0x324454b4c9380ea 0x325e62c84fe992b 0x12fc64cc023152d 0x1c3451d84ed08e6) (w 0x136c3cb8c890a8e 0x26cc22c841b084e 0x212c42a884907f2 0x114a64dc4c10152)))) (q (q (q (w 0x10ac4d94c9d87de 0x212c64d8c94993f 0x109c6334c9b8152 0x26bc5d884fe98cf) (w 0x9454b4bb18856 0x1902650c3f908b2 0x11cc25f4ca38c0a 0x114c20d84ed171a)) (q (w 0x32961ef8538971b 0x329e14f82a30cd5 0x13b2654c2e51411 0x183a5e3cb5b178e) (w 0x11623a1c6e90e86 0x110458f4cab80ba 0x190c5f48834995b 0x1c3c51d87630eb2))) (q (q (w 0x26d241ac5b70e1a 0x2e3427087051522 0x32243cb8c9517d2 0x21541fc88350a8e) (w 0x20d642d80a91096 0x18f43018be9178d 0x1c3c51d87630eb2 0x2d22548c5b70e1a)) (q (w 0x151c64487970696 0x187c42082db1522 0x216441a88430cba 0x217c430885b1936) (w 0x2a442588511776 0x210e5728bae906b 0x216e427848316d2 0x212c42f8bbb106a))))) (q (q (q (q (w 0x2a5a41ac9f50152 0x2a46241842b166e 0x20d642f8835172d 0x263c4da84131929) (w 0x2d261fc88550ab2 0x2fa42768ae517cd 0x2a4425870d1476 0x151a572c61f1082)) (q (w 0x216c4288ae510a6 0x20d442f8b4910b2 0x27d4054884b1776 0x183a41ac85f172e) (w 0x12443a1485398aa 0xbce321863d05e6 0x217c428873d1069 0x20d621889b28e7b))) (q (q (w 0x1db438781810a8d 0x2c146498a7f0fca 0x213c5b4847309da 0x116420d84251886) (w 0x2e5c26083f91366 0x21441ee83e309d2 0x1db642f80a91096 0x2e0c611880b109d)) (q (w 0x32645b447e59522 0x11643f288350906 0x1c3451d8b9707f2 0x136c3cb8c890a8e) (w 0x214442a88490eda 0x2a4425873d1776 0x25fa39ec4c110be 0x16d42f4476d8196)))) (q (q (q (w 0x1cf44fa47978c86 0xf741f68b908e7b 0x2a464a884a8fcb 0xfb44b28b909017) (w 0x216e17c82dc90b3 0x217c39e880b13e5 0x202e2208b308e7b 0x160a4f9c2cd0bf5)) (q (w 0x2ec2548c3f91942 0x1cf4284884f0a06 0x2b96054884b10a2 0x157c3108a9110ad) (w 0x2a4425884915ca 0x116a42bc86110ba 0x215c6424a9187fa 0x8d42d2485790ba))) (q (q (w 0x2a5c1fd89ba95cb 0x215c054884b0906 0x1cf44308509109e 0x7f45e6485790a2) (w 0x7f41fe85809377 0x215e42b89f49663 0x26d25c1c499090d 0x7fa5c6c57b0826)) (q (w 0x110c4d94bb18426 0x17dc4fd83a10c9e 0xf741f189b51786 0x20d41fc865110aa) (w 0x213c28587bf0a06 0x2eec5a488510e7a 0x215c32880a91096 0x17ce2f989b48743)))))) (q (q (q (q (q (w 0x18442f983dd1069 0x2d241fc88550742 0x212c42b8bbb0ca2 0x27d442f8baf0152) (w 0x2a5a1d0c85f172e 0x17ce1fc8b690ea2 0x13a41f68843097d 0x136c2f9855b1386)) (q (w 0x13ec4d7885f084a 0x21544248c010906 0x215c5dd873d0a06 0x27d4054884b0742) (w 0xe861f884588153 0x27b22f9c4db1849 0xdb2308c3ef07da 0x28fc1af473d9406))) (q (q (w 0x210e1f684b88f7f 0x2a2424c2cd0645 0x63451540a9989e 0x3440b5484b8a32) (w 0x104c10f8596909f 0x215608984ee90a3 0x71242bc5591369 0x7ec2ad485f8052)) (q (w 0x21aa2adc2410512 0x27ee43889f588ce 0x21c251fc3fb0979 0x299254bc76f08e2) (w 0x146422c83fb14ae 0x2a5c43d86511102 0x684438876f13f6 0x295c2a349fb8346)))) (q (q (q (w 0x220428c845907f6 0x2a5e32b865110e2 0xfec43b862710d9 0x21025a4c45907fa) (w 0x2e5e14682990512 0x19443e085191101 0x11943b7887b0336 0x11c43b74baf88ce)) (q (w 0x202628488089777 0x21aa4d4c9a913f1 0x124c1764bc788ca 0x4c41068253087a) (w 0x194444042538266 0x124e067880e85db 0x1c44074be782d6 0x1f9c3cc8be717d3))) (q (q (w 0x65c0c181950ede 0x11a443d4be782de 0x137c25e4c018cae 0x21ac234876e9847) (w 0x310e03f8071184b 0xa5c43d865910c9 0x11c443d4c4f8536 0x2204642c65118ab)) (q (w 0x21ec23288709913 0x2e8e28c8ba2992b 0x21fa64cc46510f5 0x1b745ac8c9b8682) (w 0x219428c85470e2e 0x66c0d287990f82 0x188443b4ca18342 0x32c626a887e995f))))) (q (q (q (q (w 0x203a659c1a10f32 0x310e32b887b1886 0x27d265ac46910d5 0x1dbc621887100fe) (w 0xdc2621c80f00e2 0xa40e34cb78482 0x313c42082870512 0x16ca65cc869051a)) (q (w 0x3744fc4cbb8ab2 0x11644354cbd901e 0x143c52c8870997f 0xe043214cc18a16) (w 0x21ec65082ec9987 0x132422c802d172e 0x21940b78aad10da 0x5ac0d08799034a))) (q (q (w 0xbb66218a0510e2 0x220443f84d51941 0x2e5c43d8ca18ca2 0x694432816f1886) (w 0x32825cbc1a10f32 0x21c40d0879902de 0x310c65e816b140a 0xbb44358c990ede)) (q (w 0x310c65e8a0510e2 0x21ea176c80f0ede 0x32cc4384c99978e 0x310c65e816b140a) (w 0x20b443f4ca18ede 0x32842a387170dba 0x1f040d087991982 0x69443282ed0336)))) (q (q (q (w 0x5bc3b78a0510e2 0x20b66218cbd02d6 0x21ac5d78cb11871 0x21bc09388631692) (w 0x1f040d08799105a 0x219440782ed0336 0x1dbc5028871034a 0xbb66218cbd02d6)) (q (w 0x119c43d8a9710d5 0x2ab452b482d88e2 0x310c2a1846710d6 0x282252bc80f05da) (w 0xd7414e82a105d2 0x2a5e1bd8c790c82 0x21fc43d83411315 0x11dc54b88810ca2))) (q (q (w 0x218c3cc8b7308f2 0x42443981210332 0x1c5c33886dd05da 0x295c2a3870f0eb2) (w 0x262e64282ec88ef 0xbd432f8675015d 0x2dcc23c84751096 0x1a1c099804f0262)) (q (w 0x22041c385470e2e 0x1f040dd80e91316 0x2034433886d08ee 0x150c176808d0212) (w 0x295c40780110756 0x13c55689f4809f 0x13e40782ed1886 0x13c057c5091911))))))))) (q (q (q (q (q (q (q (q (w 0x267c416404f85da 0x2104143822906be 0xde44fd828d189e 0x48c43187c10376) (w 0x203c027886f024e 0xbb404681091886 0x218a027c3ab0a86 0x2e0409387c11872)) (q (w 0x310c176816b1972 0x106c22d89f4811b 0x28ec046886f09e2 0xbb408485470e1a) (w 0x37443684c90056 0x5ac40780cf0f32 0xbb2046cc43009e 0x3222057c08d015e))) (q (q (w 0x21bc5c087c10a32 0x310c027808d015e 0x196462a404f85da 0x13e027886505da) (w 0x21ec6218aad1969 0x27e440782ed0cae 0x21c2027c04f10e2 0x6440c988650cb6)) (q (w 0x2342498798811b 0xbb4027816f02d6 0x2eec43d404f9886 0x196c32c81a510e2) (w 0x236621804f02d2 0x5b40158467197d 0xee2057cc43009e 0x21fc36e83870682)))) (q (q (q (w 0x151c32887171102 0x21ac2328baf10f6 0x234432816f08b2 0x33c3cc84c90056) (w 0xa406e886d172e 0x1dbc0cd87c102da 0x310c0278169015e 0x1dbc22c8cb4811b)) (q (w 0x21c432b81a710f6 0x5a40b6802b011a 0x13e4078c43009e 0x2822046c58b0c71) (w 0xd0451b40af814e 0x26b413b41bb89aa 0x45408c866885db 0xee61c183b285eb))) (q (q (w 0xbbc320445b8672 0x1992177c3830766 0x31c223ac28f0526 0xa2a23bc37b15c2) (w 0x11e60fd85830b56 0x162e08b811b0ccd 0x16ae297852b07cd 0xeca33ac50b1871)) (q (w 0x74a416c375066e 0xdc2425c28f0526 0x19aa4c5c36f05f2 0x9fc5d8499f867e) (w 0x2c407427f804a 0x128c24c85f893eb 0x295e039828893f7 0xa2a54bc55913f5))))) (q (q (q (q (w 0x2c5a101caff0406 0x28741454b178942 0x7bc2be4a1d8512 0x2e0624c84849693) (w 0x2e5e2a38a3d09d9 0x10b25d7c2d906d5 0x2ec62d985af0886 0x2d724fac87513e9)) (q (w 0x310e0488095043a 0x264112841716cd 0x315603a880e989f 0x2fde246855917ed) (w 0x2a5c636841307cd 0x9c25e4c6d8ab2 0x7bc1414c7982d6 0x5441348058990b))) (q (q (w 0xd444fa4059829e 0x43c0ae4c89869e 0x32c632888009943 0x2c22659c18d0f75) (w 0x32d61c08aa70d9a 0x32e61fd807508a9 0x13f24e0c3fb1381 0x1fda65ec3e70942)) (q (w 0x12f257ac76915ea 0x8c5014cbf90be 0x331657083b49983 0xbe41d44cc786f2) (w 0x332e5c184bc9993 0x91a666ca810405 0xbf416e4ccf83b6 0x18fa668c6010bf2)))) (q (q (q (w 0x10342014cd38b76 0x335e25f84bb19ab 0x180266cc4690efd 0xbf43004cdb8906) (w 0x2b3266ec4830bf2 0xb74300424f849e 0x32f216ec48319ba 0x7e41944cbd969a)) (q (w 0xdec1b6888a99bf 0x7141454ce186e6 0xf3c59c4ce3838e 0x8640ff4b39879a) (w 0xed2672c57b0b06 0x12f2673c3790316 0x33a61fd8b2b0932 0x2a92602c07f1809))) (q (q (w 0x2b741ad4ceb80fe 0x16cc64785ac99db 0x33be39585a2991f 0x160a678c4130b01) (w 0xf3c22a4cf387f2 0xfcc1f34455879a 0x33de1fc8ce499eb 0x77410a82e10649)) (q (w 0x178267ccc630402 0x321c49946618cc2 0x9d267dc5690ad6 0x106c2d249ad935a) (w 0x104c20784bc99fb 0x12ec0138cd499ff 0x9ac2ec4cd5897e 0x33e40128c629a03)))))) (q (q (q (q (q (w 0x340e676827a99f3 0x341601280270b05 0x2b52683c3f30979 0xa5c6384d0986e6) (w 0x343606d8a309a17 0x7a44244d0f82da 0x1aec338827506b6 0xc8c06d8a029a23)) (q (w 0xfbc6784d138652 0x345e0f48b2c9a2b 0xda614583690655 0x2b608880ad0261) (w 0x4462d784430b65 0x110e44484690ee1 0x22924e5c2991395 0x346e4558d1988ca))) (q (q (w 0x3476033806f0ed1 0x34743f880630ef1 0x347e23288aa9a3b 0x22ca690ccd911d5) (w 0xe1c3e84d2388ca 0x349e02980989a4b 0x1dca68dcd1b1165 0x34a645587eb0302)) (q (w 0x1fc4695c4650fed 0x2c562148b149a5b 0x59a697c46511dd 0x32544354d318242) (w 0x2494232894a9a67 0x1fc408687ca9a6b 0x14642a34d379112 0x34ee2e585ae9a73)))) (q (q (q (w 0x34a2696cd2d1001 0x34f60b7809913fe 0x34fe484846511cd 0x4442d78d0106dd) (w 0x229403787ea9a03 0x24fc005870a9a83 0xab415388169a87 0x224c00588129a8b)) (q (w 0x352609383709a8f 0x33c6a5c07d02d5 0x71c0e282829a9b 0x35460f3800b1a9f) (w 0xa0a6a9c4650e29 0x1dc25fdc28717f6 0x11944444d5588ce 0x356611d8bfa9aaf))) (q (q (w 0x356e3f787fb1aa2 0x357627a849b090d 0x357e3fd800b0da1 0x62c2878bf11611) (w 0x2c40a4bf1870e 0x3541954d61915a 0x23545084d6383ee 0x1f440a4d658bf6)) (q (w 0x35a623388aa9acf 0x22aa6b5c07d03b1 0x1f40e34d6d8cae 0x35be15582830512) (w 0x1dcc45584671149 0x35ce23387729ae3 0x10026bac3fd005d 0x15642c14d77986e))))) (q (q (q (q (w 0x35ce6b988a49af3 0x22ca6bdc2ff06d5 0x8541414d7d8ca2 0x6845ff4d7f8436) (w 0x360e24d84849b03 0x222201cc03901fd 0x36163b8888f08ce 0x361e145823d1439)) (q (w 0x5b26c4c5cf0b5d 0x2bf41b74d8b80fa 0xbdc6bd4afd8476 0x86c10a82809af7) (w 0x2bbe2338aee8503 0x3636284850b0fbd 0x33526c7c1a302d5 0x120c0964d918e8e))) (q (q (w 0x365624c84e89b27 0x23a46cbc4651235 0x1f7426a878e9b33 0x247c26a87a69b37) (w 0x367e67f85949b3b 0x1f0a6d0c2f70655 0x15526d1c88f0a16 0x3a6d2c66b0e3e)) (q (w 0x332a6d3c07d00ee 0x22ca6d4cb1d005a 0x11943c34dab9a32 0x36be23289229b5b) (w 0x10be2808b4d085d 0x1c126c5c0dd1b15 0x2fbe27683e917de 0x299a6d8c4671191)))) (q (q (q (w 0x7dc1954db381be 0x36de2848b729b6b 0x36e606f807114cd 0x36ee3b98b0d1641) (w 0x1fc0138ccb1b21 0x5b26dec12714ce 0x1e8a6dfc0dd004e 0x119c3c54dc188ca)) (q (w 0x24826e2c8f91b87 0x36366c687cf0a32 0x1e226e3c46711d1 0x256a6e4c95908e2) (w 0x33041b64dcb938a 0xe4c1b54cc182d2 0x268e4d187f69b9b 0x5aa5d8c2411761))) (q (q (w 0x180c41c4dcf8052 0x23ac66c89289073 0x2bbc6d6877899b3 0x14fa6d6ccd915df) (w 0x22ca6e8c3dd07be 0x36345514dd38cae 0x36362db87fe9547 0x375625d8ba701c5)) (q (w 0x375e68281fb0511 0xa226eccb0316b5 0x34ea6edc0230052 0x1d43684ddd847a) (w 0x76c1238d7e9bbf 0xaf41618d5e9bc3 0x379601e80fe9bc7 0x13c26f3c4670ed1))))))) (q (q (q (q (q (q (w 0x49427e4de9883e 0x37b620985969bd7 0x73c1694def8446 0x199c35286bf03d6) (w 0xd6c1af8017014e 0x264c362827504ee 0x73e11883b10da6 0x1b1413b804906bd)) (q (w 0xec40e786d31326 0x8c42d041cf8462 0x37ce28487f49be3 0x37d6209840d131d) (w 0x297a6fbc2230651 0x268a6fcc6d107fe 0x15f24d1c0930ca6 0x195c3fb4df79bee))) (q (q (w 0x1b440fd82429bf7 0x298a6fec5fb05b2 0xbf4181885f064a 0x160c3f781e11bfa) (w 0x1b4217ecdf90ab2 0x235430b474b8e96 0x8fc3a58dfd8bf6 0x86417e8d5f0c76)) (q (w 0x37e44c785590b06 0x1d2e3a585829bff 0x105c3688d051345 0x201c32888010b2e) (w 0x357c12d825f1bfe 0x15642c1821905fa 0x298a17ecdf9131e 0x357c30985fb05ae)))) (q (q (q (w 0x263c2c182190b9e 0x156417e85af1bf2 0x15646fc874a9347 0x1d2c16d8a628e97) (w 0x165c1ef86170bf6 0x37e44c785830432 0x268c08885d903c2 0x178c2ac82fd0b5e)) (q (w 0xbf42d78df9131e 0x132c3d442fd8ab2 0x132449644cb898e 0x1e923a5c4cb0f6e) (w 0x24344c7c8ff09aa 0x299c518474b8e96 0x37c6c58a669347 0x37fe23288009bf3))) (q (q (w 0x1fc2700c2e10645 0xe6c6af4e0388ce 0xbf44014e05873a 0x186c30c87fd1c0f) (w 0x87c10c82889c13 0x2bce57987649c17 0x1a8434d800503d5 0x82c2c687210e46)) (q (w 0x104402140058ac6 0x1c8625e8105005a 0x27fc3b481970fed 0xae415f89f48e47) (w 0x3836058810693ff 0x2c5a707c06f10d5 0xf4c2af4b1789ba 0x217e1e8885e8abf))))) (q (q (q (q (w 0x324a5c0c4b51701 0x37c6864c9380f6 0x32261a58c889a1b 0x263a391c7231a51) (w 0xf3c65644cb8996 0x202e1e8880a931f 0x124a656c0791bbd 0x33c6c0449381a2)) (q (w 0x36060708db49a53 0x343a3a9c3d10ea5 0x3459f4d0f9416 0x2d5e5248b56967f) (w 0x1be25dbca9d176d 0x159c3a146f98792 0x34f60ab8d3c8e87 0x32f26c8c0231b21))) (q (q (w 0x10b42d64cbd95b6 0x205e0f388169b6b 0x156a0ddc1950375 0xa945f8455b801a) (w 0x175e13085d697e3 0x30426efc4f70861 0x7dc6314c118046 0x95e12b89a69c23)) (q (w 0x1e32709c7130a8d 0x354270ac8fb08ce 0x2f4a6a8c349068a 0x119c3c14e17883e) (w 0x386e2b68db49c33 0x168270ec0230651 0x6243e24e1f8b6e 0x15f461b85969c43)))) (q (q (q (w 0x3896234878a9c47 0x11944924e2791f2 0x38ae06881669c53 0x1632716c2430b5d) (w 0x7dc0e24c2d985a 0x36c6714e2f9a26 0x281603b8a049c63 0x280a719c0810da1)) (q (w 0x4442ec4e358056 0x2c38d4e378b5e 0x35dc2c14e399286 0x28c46868a6c9aef) (w 0x107c2794e3b801a 0x17fe30a85fe9c7b 0x21a71fc42b1751 0x291c3204e418046))) (q (q (w 0x15dc22c4e43981a 0x91455045778512 0x380c3fb4e4583c2 0x3641924e038ed2) (w 0x392616d8d649c8f 0x1d22396c72d0b49 0x3144725cdfd03e6 0x14bc5944e4d85b6)) (q (w 0x394601580e49c9f 0x23da6a8c5691aa1 0x72a729c78908d2 0x205a72ac5690016) (w 0x11a43b34e5785aa 0x1a6634c86ce9cb3 0x2fea367c0811521 0x2f7c2d14a918482)))))) (q (q (q (q (q (w 0x39760fd855c9cb7 0xf4c1e783d91895 0x2b5e0408ad69897 0x2e9a72fc4830bf1) (w 0x2f43344e618906 0x399615b82869cc7 0xdc41b783951cad 0x39a6039828a9ccf)) (q (w 0xca2735c41b0b61 0xa41924e6d8056 0xc92737c2db18a2 0x39c601481f11cae) (w 0x1fda739c0730da1 0x103458f4e7588ce 0x2c7e25d84bf14da 0x387273bc3ff0b01))) (q (q (w 0x3643c84e1d804a 0x38dc13385ae9cf3 0x39f60fc83229cf7 0x395a73fc1fd1c45) (w 0x3a06192832903e6 0x7cc4cec99d0ff9 0x3a0e1c6838b1abe 0x20e627788390c81)) (q (w 0xc8a742c61b0ff9 0xe2c6af83491d06 0x3841944e83871a 0x3a2630c88049d0f) (w 0x3a0c16d8e8b9006 0x3a361568c849d07 0x3a3e3f386290ff9 0x3a4640182fd0ffd)))) (q (q (q (w 0x337a741ce8314c5 0x35fc72a4e9381be 0x38d41914e959af6 0x3a5e32987b89c6b) (w 0x1e5274cc0dd0f29 0x1cda74dc7ad0016 0x71a74ec9370016 0x39546fe4e9f8016)) (q (w 0x2c40e4ea18692 0x4343e74ea391de 0x3a9e0ae89ef1d4b 0x33be1188cef13f9) (w 0xd74118810d0fad 0x3a9c3458a4106b6 0x2bee1188afa9d53 0x3aae475841f1221))) (q (q (w 0x2d4a752c11d1d49 0x8a41414ead883e 0x32c05f87a49d5f 0x218c11888789d63) (w 0x3ad600588269d67 0x3ade089811d0f75 0x3ac43cc80c110d9 0x5e40be877e9d73)) (q (w 0x9dc4ea89ee9d77 0x3ad64918eb49d7b 0x13f275fc0631d79 0x3b062418b4d163e) (w 0x103e207841312c9 0x3984761ca030bf9 0x103c1f3898f094e 0x13f45a68adb161e))))) (q (q (q (q (w 0xb645cf4ec58906 0x362611f8d889d8f 0xeec1a28c771d41 0x5a401181669d93) (w 0x3b3614c83b49d97 0x17962d785e51cf5 0xc9419580251445 0x12c11b4a2381b6)) (q (w 0x1632767c35b06ba 0x71a2b9c5730416 0x1bc475458d81ae 0x3b4e0378a9e9da3) (w 0x5440a680530a6d 0xa5c0318a94829b 0x183c36087449dab 0x22ca360c2e905a6))) (q (q (w 0x283a4b4cb0712d2 0x86c1634b07973a 0x3b5e2db8df0973b 0x254048821d058d) (w 0x1ebc0bd87fc9db3 0xf441ed8bb69db7 0x143c7214edd87a6 0xb6c2fe4e43870e)) (q (w 0x3b8603b8e649dbf 0x13c2597c1e1165d 0xce40e74ee38f7e 0x186430f861b06ea) (w 0x9b413380949dcb 0x76c0f48e2284db 0x3b9e114824304ea 0x3ba6138855914ee)))) (q (q (q (w 0x3bae08e806302b9 0x241a776c2311d7d 0x15442da859b0b5a 0x18a4436459b8836) (w 0x48c686816690db 0x15dc2d485e89ddf 0x15de03d828708ae 0x155e302860d0aad)) (q (w 0x3bc6320864304aa 0x3072779c5110dd1 0x10ac47e4ef58682 0x2f8277cc5ad1def) (w 0x35345184be18706 0x3bee0b781830fe6 0x95e2f0846b04ad 0x3bee0ca8efb0f49))) (q (q (w 0x5aa660ccc102cd 0x1dec03c81a51a1a 0x23fc232847111ce 0x3bbc3e64d0d8cb6) (w 0x3bbe284851911fa 0x2d423a2cca70e89 0x329e62889c910be 0x3bf632a832d14a2)) (q (w 0x314277fc57113d9 0x14443754f0190be 0x180c4f94f038a2a 0x92c1148e3693e7) (w 0x280a767cecf06b6 0x1e94782c32301aa 0x29441a081f919be 0x24144608a0f065a)))))))) (q (q (q (q (q (q (q (w 0x3c1e4868eff0756 0x3b9e32b8ee70b5d 0x182c2c384390dd1 0x16d431f86430bc2) (w 0x264c3ac866d1dce 0x3b9e36986d50db2 0xc8a784cbe10c7d 0x3b3c0fc82cd1aca)) (q (w 0x241c4828551109a 0x3bfc2a9871f0d5e 0x1abc1388ee68d5f 0x240445f86d30d8a) (w 0x241c31d89050aa2 0x242477f85530e3a 0x3b3e445890d0cae 0x3b9e31f8d110ec1))) (q (q (w 0x19ac42685bf0456 0x3c1c19683390c66 0xdec7678a0f1892 0x1c7c40f89011116) (w 0x195c4848eff0aa6 0x243430c890b13f2 0x329e7248ca69d9f 0x27e430c890b1d9e)) (q (w 0x3b3e31d8551121a 0x2082779c5151de5 0x11446bb4f0785ae 0x160c2d68289004e) (w 0x28940fc85e30bce 0x1544426865d13f2 0x241c31d8eff120a 0x17b4575835a88a3)))) (q (q (q (w 0x1b4c36285510be2 0x20822f6c6d50eb2 0x8ac69d8557040a 0xb3416b835b0452) (w 0x207c48086030bf6 0x90a2abc9070aa2 0x10fc2d785c10496 0x155c31f86410b6a)) (q (w 0x243432e89f90bb6 0x114413885ed1216 0x1b4c36a86c50eb2 0x1ccc483863b0aa2) (w 0x222c77f85530dc6 0x17c667682748aaf 0x1dec575cd291461 0x60c0cb87a50fe6))) (q (q (w 0x155c6388ced832a 0x23fc1d5888b06f6 0x35419445579d9e 0x3c2e5188ecf83fa) (w 0x27e430c8ca71215 0x15442ab8f0d921a 0x195c35745578c76 0x1b1431d845113f2)) (q (w 0x241c2f6890b0da6 0x284c28a85c088a3 0x195c47f890d1de2 0xa4c14784751212) (w 0x24041bd84510532 0x1ccc36f83ab103e 0x155c77f85530dc6 0x28c2228c6d50eb2))))) (q (q (q (q (w 0x7e42c18289004e 0x17b677f89050aa2 0x60c3d28aeb0fe5 0x116c32b88ff1dea) (w 0xa5c23a89090ef6 0x27e42f6884d0532 0x222c1bd8451121a 0x1b7c2ab828d1e1a)) (q (w 0x154440f89010aa6 0x3692228c63b1dfe 0x2f322a9c6050c1a 0x333c141455783f6) (w 0x39f452846059c46 0xeac77d83b3065a 0x337c6ed8a308d5f 0x9dc00b81ea8dc7))) (q (q (w 0x16445a4401784ea 0x388c10f860495d7 0x15444fc8a2503f2 0x11442cc8eff120a) (w 0xcb43198ee68c0b 0x27e430f8619039e 0x213414c8231121a 0x22fc445837b0c0a)) (q (w 0x24242db8eff103e 0x39bc518460588a2 0x3c343024b499c92 0x17b2302c63b0aa2) (w 0x24142a88a250bce 0x1d846694bcd9dfe 0x18cc19f8d110cd6 0x187c77281cf065a)))) (q (q (q (w 0x333e118837b0c32 0xecc320816f1ddd 0x1b143f986d30eae 0x37f4166835b1442) (w 0x11d417183390c1a 0x22fc1bd8231199e 0x11442a8881f1202 0x1b7c38f865711fe)) (q (w 0x2f344268eff0aaa 0x27e448686191216 0x222a228c63b0c0a 0x186448584511692) (w 0x154431d890d13f2 0x87c11186e288a3 0x154451281f91c46 0x18163288eff120a))) (q (q (w 0x7a45a4c2051c45 0xca40158a30979b 0x7cc2c1857d0446 0x19142fd82d71042) (w 0x15444c98ee90b9e 0x213414c890b120a 0x194448489f90c0a 0x1144487890d0c32)) (q (w 0xdd44cf45cf9dfe 0xa641da89d106ee 0x9d45e680168c8b 0x264c2e789070462) (w 0x240444586450da6 0xa644828551103e 0x24244fc8605109a 0x155438f86a70ca2)))))) (q (q (q (q (q (w 0x187c6768eff0c32 0x243c32988ff121a 0x7f45a445cf88a2 0x8a45188993002e) (w 0xedc324836b0da6 0x173c77e8b7f05b6 0x1c7c14c86a719da 0x18144858555109a)) (q (w 0x24344fc861f0c32 0x194c32888ff1212 0x24142a88451121e 0x382c71144519dfe) (w 0x38d419445cf8afa 0x5c42646058b06 0x87c71b85ed0452 0x15f471181db040a))) (q (q (w 0x196432a89050aa2 0x1c7c353861f13f2 0x229c48686190aaa 0x268a322ceff08a2) (w 0x38dc0f08dfd063e 0x7f442682750452 0x154432281e903f2 0x196432a8eff120a)) (q (w 0x243430c890b13f2 0x1812322c451114e 0x18162be8e230446 0x1ba4266860b0c71) (w 0x18f24cfc46b08da 0x161c3178ef30bba 0x1ad43ac874f133e 0x240445f86450d66)))) (q (q (q (w 0x1954487865b11fe 0x155438e86591212 0x1144453890d0c32 0x8c400b45dd9dfe) (w 0x39342f6888b109a 0x774102821f0446 0x24142a8857d1c46 0x187c4fc86590caa)) (q (w 0x155438f86a71216 0x1144453890d0c32 0x185a35ac9071dfe 0x2dfc5a88aa1093a) (w 0x9d411482311116 0x1ad40f481f9109a 0x195477f89050aa2 0x243430c890b13f2))) (q (q (w 0x12764838451114e 0x11b43178ef30c79 0x264c3ac87390bc2 0x241c2db849d0d66) (w 0x196c47f8901117e 0x19644848655121e 0x243430c85550e3a 0x127677f8451114e)) (q (w 0x3bcc4738bc11df1 0x11943f985b50b36 0x1ce468685e108da 0x1acc4c9863514fe) (w 0x3c3432285dd1116 0x18642aa871d093a 0x154448088bf13f2 0x243c32d88ff1dfe))))) (q (q (q (q (w 0x243432c89090caa 0x28c224ec451114e 0x241c71b81db1cfe 0xdf41ad82290462) (w 0x37f416682db1116 0xa54148866b05c6 0x15542f6871f109a 0x24044fc86191216)) (q (w 0x3bfc4828551103e 0x19644848655121e 0xa3422888a7121a 0x3bca2cdc6c5093a) (w 0x177c320863909a2 0xb6c4458a1306fa 0x154c33582e31bfa 0x1c7c42682950522))) (q (q (w 0x242c2aa85ed0e3a 0x240445f89f90c32 0x23fc77f8551103e 0x242432a890f0cb6) (w 0x1144453890d0cb2 0x1d5c3a6849d051a 0x7242d742958b36 0x16dc0da89070782)) (q (w 0x37f431f87a50b6a 0x1dec17182eb0676 0x2134148829b0cd6 0x242c2aa85ed0e3e) (w 0x8344fc86190c66 0x166c3ab8295065a 0x2424486849d051a 0x229c32a8659121e)))) (q (q (q (w 0x154440f890108a2 0x9c50141c99dfe 0x388c1118e0b0646 0xa5651281f90b06) (w 0x182c5f1433b93da 0x18fc50985e1045e 0x1d6433685a1086e 0x1b4c36a86d90ec6)) (q (w 0x16dc1bd8a0f160e 0x47477b88e686fb 0x17468787f300de 0xdec23b8ad50212) (w 0x11462488546886f 0x127630281fd1461 0x166e31a86330cc1 0x176c460849d13d9))) (q (q (w 0x1a8400b449d93f2 0x2e40ad45dd8cca 0x17b603d877a8bbf 0xe1c67081250f99) (w 0x242c30c890c8c0b 0x18e42ac89ec8c73 0x198624e89070c8b 0x7a42bc8cab04f1)) (q (w 0x1c7e03a8aa48d6b 0xdec2db859b06f9 0x240445f890d06fb 0x28722cdc1c9103e) (w 0x267e0fc874d80f6 0x11c43bd846511ce 0x169402e8bde9543 0x2a84426823113fa))))))) (q (q (q (q (q (q (w 0x23fc4fc846511ce 0x222c2cd890f0ca6 0xec22cdc5990392 0x1cec36e87591792) (w 0x28e41d84aa18e82 0x178431786350c7e 0x27e44e783731542 0x16dc2d08229121a)) (q (w 0x28e62cc855f0392 0x72a550c22919f9 0x11c4473877b0e3e 0x243c32988ff08ca) (w 0x1d242cd8a391693 0x264c3b186610b32 0x74a2cdc49d114e 0xe0c1c288fd1826))) (q (q (w 0x18f431f86050872 0x18bc2c4858705b6 0x16dc1be85e11116 0x72440f8901117e) (w 0x1d2448689f91692 0x1d5c33085990abe 0x229c24e859b0e72 0xa240398a3086fb)) (q (w 0x10fe21f85c28873 0x27e44f686450529 0x21342ed88c1120e 0x161e453837d0532) (w 0x10e42c4c1fb1461 0xcec4fc44398e92 0x161c2cc84391182 0xa64152884d0ef6)))) (q (q (q (w 0x176c453837d051a 0x11c42f688e68677 0xc8a1bec28908ca 0xef415682a71e0e) (w 0x18640fc890b06fa 0x196c47f89f913da 0x1f321bec33b121a 0xdcc1c78b090a32)) (q (w 0x161e1218e368873 0xc7c2cdc1fd1345 0x7840ed8dfd1c46 0x27e41be85db0b0e) (w 0x243430c890b13da 0xcec32a86451e1a 0x1ba47798c2e8b87 0x17b63ab846b08da))) (q (q (w 0x5c31e8ef30d49 0x1cc43b186bb0eae 0x5e2db8ed70462 0xfbc4e7825f16cd) (w 0xd2c1df83bd1d42 0x31442c08bbf0776 0x3762330c2db0caa 0x1ad422986b30836)) (q (w 0x222c72286610af2 0x18bc473877b002e 0x11b423284710b0a 0x240445f8a150bc2) (w 0x213432d88ff0392 0x187c4f689f906fa 0x243430c890b0c36 0x243c2e189070b6e))))) (q (q (q (q (w 0x5e24e833b0caa 0x222c1148439139d 0x1d8c3ac8ed70b42 0x23fc0e487390e76) (w 0x195448785b70cb6 0x17b450981d28873 0x16dc76b87630eae 0x1c7c51842918522)) (q (w 0x23fc23288e7093b 0x5c14d877b0cb6 0x242c2e189070872 0x21344fc89ed0c32) (w 0x5e19d890d06fa 0x341423c83f707cd 0x142447e8a31179e 0x23542fd86030c82))) (q (q (w 0x16b4114835b059a 0x23fc460890314ee 0x1964453837b0cae 0x5c4848651121e) (w 0x178c2c4857c8677 0xcee00b89090676 0x133426886f909d9 0x2024284811f0876)) (q (w 0x10ac11488fd08ee 0x16d42d685af0836 0x243432b88ff1202 0x243c63886d31476) (w 0x242432c88a70ca2 0xe841f3411f802e 0x28c447e84811a0a 0x190c30185090bf2)))) (q (q (q (w 0x47c36a87590c7e 0x23fc460890318e2 0x229c1bd85eb0cae 0x319c328890f0cb2) (w 0x23fc67680171212 0x242432c88a70cae 0x20450e411f802e 0x21221d0c1fb06fb)) (q (w 0x2ff21fbc1f9065a 0x190c305843b08de 0x10e636a87590c82 0x142447e8e3f1461) (w 0x1944487865711fe 0x11e60fb828888df 0x294451884cd8102 0xa7423784390766))) (q (q (w 0x22fc48385770ef6 0xdec146890d1202 0x23fc77d8651121e 0x242432c88a70cae) (w 0x1d6419d4439802e 0x156436986d50d8a 0x11be70e84788677 0x11e653286310c81)) (q (w 0x12041f38c351461 0x27e44608903188e 0x140c36986c513da 0x23f45e786191216) (w 0x1b543ac84790a12 0x33b4786888b18e2 0x23fc32c88a7121a 0x1914328890f0cae)))))) (q (q (q (q (q (w 0x10da268c0171212 0x16d42e0848d0456 0x1cd426886030c7e 0x118423c85151de6) (w 0xcec4738759109a 0x22fc638811f0daa 0x27b44fc890f1202 0x229c32b88ff19da)) (q (w 0x243430c890b0cb2 0x241c3228f0d1116 0x47e00b89090ca2 0x10142f1842b1795) (w 0x3bcc2d785b311fa 0x151c42582290a12 0x1b14389884d06b6 0xb3436986db0676))) (q (q (w 0x183431885fb0766 0x240445f86030c66 0x27b448788c1103e 0x229c32b88ff19da) (w 0x243430c890b0cb2 0x241c3228f0d1116 0x47c00b89090ca2 0xa5c24e877a886f)) (q (w 0x19644538439109a 0x1914786888b13da 0x5c4848651120e 0xb5c3574439823e) (w 0x3774575833b1042 0x1964453865711fe 0x186448589ed13f2 0x1914786888b121a)))) (q (q (q (w 0xcee00b89090ca2 0x2ae43af86371c25 0x11845fe449d8c82 0x134636a87590c7e) (w 0xecc3d2832d1e15 0x144426885779dea 0x2134147849d0a2a 0x10dc21c88e70676)) (q (w 0x240445f8907023e 0x27b44fc8651121e 0x229c32b88ff19da 0x5c484890d0cb2) (w 0x27b41d08a30823f 0xbd40ae433b8b32 0x4403e805d0fe6 0x207c45f8a31143a))) (q (q (w 0x229c32b88ff19da 0x27b40fc888b0cb2 0x3c0c00b890913f2 0x22fc19d88e708c2) (w 0x195c47f85991202 0x5c4848651121e 0xd6c19f80ae8677 0x8c40e785bb08ee)) (q (w 0xcec4268df11dca 0x207c48088bf1116 0x47c30c861b0392 0x1b4c3b186c50d12) (w 0xed436a875908f2 0x229c486861f19da 0x23fc328890f0cb2 0x2be00b89090cae))))) (q (q (q (q (w 0x4941b88aa109fd 0x23f43e680af05b6 0x11e428185090a32 0x1b4c36a87630eb2) (w 0x194448781c9076a 0x195c47f8ced13f2 0x18644858659114e 0x47c00b8909121a)) (q (w 0x18cc3188a36815f 0xb34510433b893a 0x2cbc6b187f30743 0x8a41238a311ade) (w 0x7e43718283065a 0x16644f689f91182 0x229c057828d023e 0x23fc328890f0cb2))) (q (q (w 0x222c00b89090cae 0xd7c60485a4886f 0x15da21cc6c50ec6 0x213411884390da6) (w 0x27e40e4888b086e 0x23f4281811f13da 0x2434676833b0a12 0x195c47f8659114e)) (q (w 0x5c4848651121e 0xa240138a848393 0x9145b188211462 0xdb41b8825d0722) (w 0x1f340e482db024a 0xcec284851911fa 0x47c2cc80af051a 0x27e4328890f1182)))) (q (q (q (w 0x195c47f8ced13da 0x18644858659114e 0x2be00b8909121a 0x3540ad84cb1695) (w 0x1fcc0fe8acb0172 0x4240908a310a12 0xb6c302836d11fa 0xdec1c3888b0f9a)) (q (w 0x33b448580af06e6 0x24344fc89ed0c32 0x196447f890f114e 0x5c48486570ca2) (w 0x2be0128aca802f 0x308208fc1190cbd 0x109c2d841c98d2e 0x235424244378b92))) (q (q (w 0x29fc41c44798c02 0x32432f449d8eb2 0x5420386e08193 0x10f402384970136) (w 0x5740ad85470c82 0x1c4c3ab81330262 0x1b2c36286850cde 0xe04086851906ba)) (w 0x8f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,297137347494770285183347638311),(4,14794586003383372562438),(5,1026919682631073927),(7,9664774160),(11,1753174),(28,65289410570967669760229511),(35,20771215915279992755492794126762762269),(39,12215115830),(44,66498447071048940483936400),(66,7637843854910089724038),(70,62481017768964913116192491671568973864),(84,1425454),(86,703177750965524787600633831443),(87,8965959893568541810823),(100,963137299869344482792256454666),(136,129207784546474),(143,963137300016918435382201303046),(166,41875225666782005104206695762565955729),(221,4464548965583463874585),(226,13020487814),(227,13020520582),(228,2271899778577775211286597128749090),(229,1859718),(231,1271288134118283426971757827006145081196797986),(233,14905419600110310195234),(234,13020504198),(235,13020536966),(236,13020602502),(243,107214464712872),(245,10847144912192706764806),(255,819750800968704134),(256,1035923583082487942),(257,8486322025257252274310),(267,109962371203209),(275,70124486732194071539032209),(283,10994736874783114616842),(284,10994736881380184383498),(289,102266259734699),(290,128654538801323),(291,128655344107691),(292,128655344124075),(295,16616688737389691836617105506075492358),(297,25942769225122153478127861994331950864809295323162),(299,33615797792288566055551687413644021402669643268130),(310,1067448230181216398),(319,100067437764751),(320,833262149740863630),(328,11419330890557600452357785333550205835935274565666),(330,8855477611152341917871),(361,11289920813158069854226),(366,8966135553749580988598),(367,133053122248883),(368,133053390684339),(374,1445681871819456526),(375,114859759342597481028821024),(377,517249969341432039186687935647780430217282),(378,123615100291544634567647238),(382,1094503917570736158),(410,864726316652879897),(413,37783396411922745173442592),(436,56524034363536096271450254),(446,8634008573885262643335),(464,443220316574990212290379595807),(476,11806479192865420779552),(481,1097795),(490,14794739153262386675778),(501,12027736550504451858438),(507,1040432130981044275),(512,963883583378350214),(513,1035941177416278150),(519,1094502817254269129),(529,12175256455500821782538),(534,119860593524939),(535,1053962723422486682),(536,128657491853515),(537,128657491869899),(539,1085496716705767594),(540,1022604971449958754996294475818),(543,2515288693821595332952751874785324),(545,927843787484307514),(552,12987034802380415344672),(554,13893132430),(557,11806479223652350337056),(567,828762948562706567),(570,117269494144196338226946082),(571,37781330205425513064038426),(572,1094498968896454834),(573,12470512451469814947858),(578,119861130461395),(579,133055538430163),(582,1094504467595583690),(585,87421443301430),(590,1032515441575152628765896966170),(596,14832607381),(614,932345739992227975),(621,8412692696941886718105),(625,8412728726838417309849),(626,104576031414278396255133725),(660,9335079445721964413122),(662,990912328437964954),(669,1135030266232520860),(670,1094495120471548054),(681,2535600817310809674953263623241762),(682,194621209362531),(683,1040455772629491847),(685,68613440138143526198296711),(686,16242229475),(687,16242262243),(697,1621361843598065703),(707,76171182131347188320944300),(709,122407096840658888262115334),(710,968380583989420183),(714,128108541313192),(715,131957033337000),(717,1040432130444935254),(725,8412728729037172129949),(734,4237577169922119083631047376055497164277121058),(738,13429788193594314162220),(743,8855477611151066710158),(746,1135039063399415980),(747,1080994218401956011),(748,1135039063399170220),(750,411078048925814595148352666896638757109794),(751,1288112508703596570),(754,1135036313881682090),(760,18136064235226508149735462),(761,68916704736828746720600217),(767,8966135550450710519986),(775,13724918087124272185396),(776,13893181639),(779,138554908508340),(790,14905509706191610757174),(796,16242098262),(806,16443482301),(815,14351864145614343323654),(817,14499438098204019736582),(818,14315123789751604543522),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,3481969),(823,3514655),(824,3547451),(825,1094498417932353582),(826,29319808829428677921341469),(830,3514649),(831,3547417),(833,3416349),(834,3514653),(835,3547421),(836,3383583),(840,36269877760486248263516184),(841,3547423),(842,14499591230488700059682),(843,14647165183078376472610),(844,11695686131284848214050),(845,14499591248083033849922),(846,14757935753601934344246),(847,133606032556210),(848,3186983),(851,3350823),(852,3186987),(853,2150183021712667094620374800023562),(856,1860013037537509390),(859,3481903),(861,3547439),(862,3186995),(864,36272091640008663909163026),(866,3383611),(867,2744635),(870,3121467),(871,1040445326933483655),(872,10604298270),(878,3547457),(879,3187043),(882,1058448728514674830),(883,3318105),(884,14942313105852063088706),(885,15052993570294320398402),(888,3383631),(890,3481935),(892,282280555275775397087943393298),(895,15436136550),(896,37782916774058281973399612),(897,2842911),(899,3514715),(901,16241442930),(905,3514721),(906,16107225200),(908,10470080540),(909,1097848),(911,127007485730951),(912,4381532844222440085561630317002896),(913,1008911880251637793),(916,2974017),(917,2973999),(918,1562807901146923050),(923,15704572010),(926,873801694353506438),(927,32342381650910976496189482),(929,297140974714950986839901093940),(930,112736502093620529255030818),(931,1040449725516931207),(932,15705358563),(933,123159664853081),(934,8634008573885262643345),(935,3449209),(936,113812742267015),(937,8523377663334973759667),(938,13356253351),(940,3416445),(941,102266997989527),(945,3383659),(949,1418702609883955260),(950,86441553801713007995387935),(970,10201645080),(971,114856845238965178563526716),(990,13023964301730452537376),(991,1562782060006162458),(1009,824256598411174023),(1010,1053962174002225353),(1028,309514329630174497402702397472),(1029,1026942225236975816),(1031,12214911030),(1033,12483346490),(1034,12885999680),(1035,1026919683100868776),(1036,11806208973589243494429),(1038,13825523790),(1040,963869287847886934),(1042,14630830170),(1043,15033483360),(1046,11806208973589042167833),(1048,1053945129088696474),(1050,8634116677871190270156),(1054,133605831188693),(1055,1135006073687965820),(1057,972895731106570441),(1061,122105197422654854925770786),(1063,824246703410585742),(1064,131957033476273),(1065,2434178864865468816020628893401122),(1066,12765561280206010277917),(1067,73451099037217024275710150),(1068,73450877590710949338775753),(1069,103916332564659),(1071,14161338519),(1078,117659958829142),(1130,133605831123122),(1202,1094495120471548102),(1203,8264925050529462878257),(1204,8855301942176215605295),(1205,113257751650401),(1206,123159127720049),(1207,131956429406328),(1208,1884342),(1209,2629919),(1210,1445673074652561430),(1211,133597307232307),(1212,105565532897453),(1213,1292568831210160160),(1214,1080987066072694873),(1215,10551947470165694996502),(1216,708167595791306944670606041110),(1217,113813010899089),(1218,15436873824),(1219,126454038732824),(1220,1292568830941724704),(1221,102816485294234),(1222,8264979067335235330075),(1223,1026942225639629000),(1224,1445681871819423758),(1225,3383599),(1226,16108011632),(1227,2892063),(1228,1589788262728384526),(1229,16107044967),(1230,15436333086),(1231,70730683775565250262589585),(1232,1080990364070625377),(1233,100615381368918),(1234,16309330098),(1235,2028448957264014187371642338213922),(1236,13893165238),(1237,126458870571104),(1238,1445681871819456550),(1239,1058466873409683663),(1240,100615380738099),(1241,127008023109834),(1242,8855477612254001168582),(1243,128655075254378),(1244,1094495670428688586),(1245,1040455772629557383),(1246,34156139382775536758947882),(1247,129206509478030),(1248,118211392708743),(1249,1139544311555875029),(1250,79172891189345),(1251,123154966970481),(1252,1094477526137757846),(1253,34156139369243293977493518),(1254,113812742398087),(1255,1094478076094898346),(1256,11806425149669892284448),(1257,8855419025868775497821),(1258,2482463),(1259,8855139778499468304443),(1260,792347517355601883927392223264),(1261,8670739917045080899614),(1262,15436562490),(1263,133606435217495),(1264,16107044951),(1265,15034138720),(1266,12885614656),(1267,126456723087424),(1268,1040450275608043655),(1269,15436791929),(1270,1884374),(1271,10551947470165694996494),(1272,86441775180659589822799886),(1273,133605830336563),(1274,819754099772031030),(1275,1491031),(1276,1753270),(1277,133605831155925),(1278,11142315338119512449038),(1279,7121262966551994310710),(1280,1044962120431952007),(1281,13020586118),(1282,1013406134097330321),(1283,1058470721632542810),(1284,282280554095039643588122443794),(1285,968374535870169230),(1286,1094498968695120022),(1287,11806479192865622130736),(1288,138554908508345),(1289,14020088512500382261301),(1290,13577348635934796931113),(1291,102266998014131),(1292,1364608281359892494),(1293,10551974489564368805902),(1294,1053944579131490446),(1295,2629947),(1297,869295345343127687),(1298,1044962122311065775),(1299,1445673074652528654),(1300,19647258394216945615552526),(1301,37783211944482009621430304),(1302,1139513522008596634),(1303,968361891486441614),(1304,14362394710),(1305,16912531580),(1306,55314591967526261657600136),(1309,3383643),(1310,2892123),(1311,972895730904776839),(1312,3416379),(1313,2580767),(1314,707150362641645626),(1315,3121499),(1316,14765744323),(1317,1414228693312036890),(1318,16913186940),(1319,13825917006),(1321,138550679928919),(1322,1040432131183337622),(1323,792729752825897095),(1324,123707272953910),(1325,14315123807345938333762),(1326,14362820666),(1327,14362591262),(1328,123709622239385),(1329,12215107614),(1330,29319845722916825407553568),(1331,118209782136966),(1332,6899798441129872670736),(1333,1058448728581857446),(1334,14430003350),(1335,1062978718233223343),(1336,16241918016),(1337,12886392896),(1338,15033876576),(1339,1094504467595583658),(1340,19647258394225192422604814),(1341,1040432131049119886),(1342,2892111),(1343,3416411),(1344,127008023109774),(1345,2744607),(1346,1085494517078286505),(1347,1876182),(1348,1044962120432017583),(1349,1040432130981970062),(1350,1134992872366907451),(1351,8486340029205837258813),(1352,1058452577610760367),(1353,15503745190),(1354,19647110820264355939139598),(1355,1094503917571219669),(1356,116560246309013),(1357,66196252509633430609363084),(1358,16309330130),(1359,14508844000472858901004302),(1361,1135030266030686301),(1362,127007485706375),(1363,94905289007684416478355482),(1364,11806208971939372072977),(1365,19647110820272602746191886),(1366,118211392684167),(1367,113812742463623),(1368,118211392954503),(1369,716158662750707862),(1370,968361341596418201),(1371,1695939),(1372,37783211921949166198521888),(1373,3121515),(1374,7969898772231695442056),(1375,1080981567977562198),(1376,972895730301067417),(1377,113809588076679),(1378,102816753819802),(1379,1445688469694595098),(1380,19647258443769736931311642),(1381,1094477526070509718),(1382,2028404384168011861222355525255174),(1383,2170465435547780508135207559380998),(1384,1134993975368638494),(1385,11142315338119445266446),(1386,19647258394225192691040270),(1387,113811198918791),(1388,100616656593031),(1389,14698438810),(1390,2580783),(1391,83567246254135),(1392,1445688469694529562),(1393,837765196256469035),(1394,13355924648406880313355),(1395,990912328639144095),(1396,932333094467453063),(1398,1058466322848465038),(1399,131955220938849),(1400,1139543212648317098),(1401,1080947483117101080),(1402,1080987066475610142),(1403,107215269077047),(1404,3481963),(1405,32644945066126123295170586),(1406,842269349196808334),(1407,96218677321870),(1408,13355929156954310008879),(1409,3416427),(1410,113810124955694),(1411,309517654212968340240143417392),(1412,14020088508102268911676),(1413,1013428127551529110),(1414,1080969468987310097),(1415,1094495120404332698),(1416,1013429223841546390),(1417,69519986937908557633470598),(1418,1058469622188712090),(1419,68917073748282960992985282),(1420,1058469622188753101),(1421,7084252354570109820987),(1422,118211594215559),(1423,8412710711340798935190),(1424,864778549226750016),(1425,972895728220422279),(1426,864770300876283968),(1427,118211594494102),(1428,8412728726839155589314),(1429,968389382498336903),(1430,100616455241779),(1431,105565532823704),(1432,1044962121035997319),(1433,8412728729038447247554),(1434,1013431422864801934),(1435,968389382498762887),(1436,113812541137055),(1437,8486326530506415587462),(1438,1094477526070542490),(1439,8412683683694915035271),(1440,23879015370781403396653070),(1441,1094498968963555482),(1442,129207314800838),(1443,1013430326775750810),(1445,1292586425544015904),(1446,120410617782426),(1447,10551929440923711389721),(1448,1094498968359362743),(1449,27808651491856696322809878),(1450,309504657042854804172140847118),(1451,8634067138824709456076),(1452,11806479192865420607517),(1453,13356005721448725102666),(1454,109412682498185),(1455,109413823348873),(1456,32342381650910976496230442),(1458,10551803340134145040406),(1459,60452784991338113027678348),(1460,1040449725517127830),(1461,12765709902292852490266),(1462,1013413832088191132),(1463,7637843854910693818512),(1464,1562802403186245664),(1465,29319845736440270149648410),(1466,900821639964467334),(1467,1139539913509396685),(1468,716156463458951310),(1469,932332544308986001),(1470,13577348635934797078569),(1471,1099011914909311159),(1472,119861331779735),(1473,133055538471123),(1474,1044962121573015718),(1475,69521204589670402503540930),(1476,1085494518957400233),(1477,12987052816778924392473),(1478,8855477612254001307846),(1479,1873550777474809888),(1480,1053962173465329862),(1481,55616491349509745386070151),(1482,10551893412126692425745),(1483,29319845736440270149992480),(1484,1932094823784398874),(1485,113812742332551),(1486,8855301948225745174700),(1487,1139544311555596466),(1488,1589788262728417302),(1489,37782510927659966457446429),(1490,11584965138294637936671),(1491,118761685926023),(1492,13893189767),(1493,1013430876934185105),(1494,127008761307271),(1495,1094478076094881962),(1496,8670987648019868377263),(1497,76171366576262230496919726),(1498,8486331036855090659496),(1499,1135040711928479954),(1500,76171292811814382176207058),(1501,819734304602726454),(1502,824256049930616982),(1503,869295345343209638),(1504,12765561280205473407007),(1505,67707778953249512037597367),(1506,1044962122311065769),(1507,927841586380546102),(1511,1085496717980950733),(1512,133604756594787),(1513,4612172457219889520669),(1514,569520428081687583222958457026),(1515,601710194387062244390360170690),(1516,896316943107276935),(1517,124806851977367),(1518,1040450275608510671),(1520,123617277192009961460531234),(1522,104576695564619044209549341),(1523,819708462857895969),(1524,819742553087795254),(1525,309519165923766794971811274812),(1526,27808651527870649867649046),(1527,60147454136610015368790030),(1528,309519165923762277076787503121),(1529,1292568831210225696),(1530,9298240006267967611082),(1531,76171292834334579537576138),(1532,118761685827607),(1533,106664440488106),(1534,2271899778577775247328590166507564),(1535,720663361621205127),(1536,1013409977018531857),(1537,1013428124329910414),(1538,932345738918355079),(1539,1878069771875745852),(1540,120960976511003),(1541,118761685434451),(1542,12765709898993713274909),(1543,544757697290793403921059741836),(1544,118211594018951),(1546,29319845722916825407553565),(1547,12765628834750780817487),(1548,972895731106177177),(1549,9335079443521531822237),(1550,11806353092076122865689),(1551,8929264583050610270409),(1553,1013428126947156118),(1554,927841588461051958),(1555,824258249557745814),(1556,1040455773166428295),(1557,7564079388915934544008),(1558,2434149150677748454006948261855266),(1560,1040450275608510665),(1561,534854176828931903333271257224),(1562,1040455772226904199),(1563,127008761258150),(1564,29319845722916825340444701),(1565,138554908508349),(1566,1040450275608019079),(1567,1089973926376063130),(1568,873801143456841862),(1569,7342524800849396482188),(1570,1414228699687387195),(1572,96718677800186443045756969),(1573,1135039063264878779),(1574,1013430876867133593),(1575,8596975459854200217740),(1576,1094477526137757862),(1577,534854176828936409132123234440),(1578,932345188155777078),(1579,68916926165314924583600285),(1580,8412710713539151020189),(1581,1040450275608092807),(1582,972895730300870791),(1583,972895730502123655),(1584,8560329705972183711912),(1585,1089973376687325334),(1586,8929264565456209174663),(1587,1085496717980852429),(1588,8670987640872774353070),(1589,1040450275608289415),(1590,4929207435329698817189611755372738),(1591,11806479192865622130720),(1592,11806479192865622065184),(1593,8929070911221921120426),(1594,65288783422205408773849233),(1595,8966176069101918019757),(1596,7969961801734012715143),(1597,1094478076094898330),(1598,53199119357155448965939336),(1599,73450729886136926427529384),(1600,104575478007447634317598735),(1601,129206509478086),(1602,1040428282691272873),(1603,1044962122311327951),(1604,869296444452053046),(1605,1040451924875927757),(1606,71032804572534009650282690),(1607,1058470170803519662),(1608,118761685901447),(1609,113809185431598),(1610,1080987068085690422),(1611,68916852301775236653883546),(1612,1080977172481187894),(1613,819690870134980633),(1614,127007486197961),(1615,1058472920723677391),(1616,10551947455322220896270),(1617,14020088512500852293692),(1618,8265136760399987286172),(1619,1135040711928275127),(1620,282280554205729115229634494482),(1622,113809185431582),(1623,126456051949622),(1624,139098825031710),(1625,5829873742162616893457),(1626,309519165923766777377276010522),(1627,1058448728716075162),(1628,968387732895309959),(1629,1094503917571096746),(1630,8412701705241055789210),(1631,972895730301157543),(1632,7158183480144327598234),(1633,14020088505352482938909),(1634,19647258443765338347929626),(1635,19647221500734295821754394),(1636,9298023808193931870364),(1637,8929206034605851328662),(1638,64987400576084184753356934),(1640,1094498968359354550),(1642,8486470663288824971407),(1643,8486470663288824971398),(1644,1080987069696835680),(1645,1094498968963571890),(1646,1094498968963571893),(1647,1040432681274695830),(1649,106664373108870),(1650,8523413684433464967302),(1651,11806208973588706598929),(1652,968391031765778567),(1653,127007485845639),(1655,32644945066125572801159182),(1656,1040450824424702118),(1657,1040455773166624934),(1658,69823878766432928203858114),(1659,69823804979453883109982342),(1660,73148498426729119146492047),(1661,125908511481958),(1662,1630414672719790122),(1663,128107534688406),(1664,76171182131347188388020378),(1665,18136064235225958058344462),(1666,127008760782983),(1667,1040450275608436886),(1668,57124143269719434202447886),(1669,96718677547955175890878481),(1673,873799495061913759),(1674,1040450824827379878),(1675,100615380688935),(1676,927847083938684992),(1677,1080987069697228864),(1678,927828394320977935),(1679,1008911877231206464),(1680,1008919575893254240),(1681,1080969470195392576),(1682,8264843975289668640829),(1683,7563957791726800871560),(1684,87421443252359),(1685,1008893185533534238),(1686,1080987069696950302),(1687,125907906732129),(1688,842261101920100502),(1689,1080987069697146934),(1690,1080990369439334479),(1691,7600896314770914394139),(1692,12987070831177165439005),(1693,1085496717980573866),(1694,67706930240854047609593887),(1695,1080981572138311766),(1696,7600923336362504347663),(1697,1089970077414260850),(1698,68915929924028158407221423),(1699,837768498281513018),(1700,986391134678106271),(1701,788217906391597191),(1702,788217906391621767),(1703,106664440488070),(1704,68613661539609205741576364),(1705,131950388715599),(1706,837748702038319162),(1707,927843785403801658),(1708,873801143859667117),(1709,56523923687580202316316702),(1710,133055739748507),(1711,810742502202261534),(1712,864790096045736000),(1713,824256600088977543),(1714,1135040711928258738),(1715,864787346394046528),(1716,1008911874949382161),(1717,873797845257543823),(1718,132504036835392),(1719,8892204438074592379039),(1720,1008919579114733632),(1721,927847086019059776),(1722,69823103782471361639809159),(1723,8523413693231168536710),(1724,1094503917571063974),(1725,102816753819818),(1726,139101106733120),(1727,101716571013289),(1728,968374537145409671),(1729,121510666354899),(1730,1008919578712080442),(1731,837765749569536142),(1732,1139539913509134509),(1733,968370137823658119),(1734,8633787863964255625246),(1735,1013397337601654926),(1736,7933045820878834753671),(1737,8966086009753686999195),(1738,1008925627704213656),(1739,1080983763846643791),(1740,1080983771161567322),(1741,702645111263797276),(1742,981868288160776281),(1743,1049465171444301974),(1744,833266548525547670),(1745,8264979100320718872634),(1747,96217938911248),(1748,8929206034602898145415),(1749,1080977173152276544),(1750,131956429406352),(1751,125909114691663),(1752,123158389186577),(1753,118209782210694),(1754,8707921672962785788108),(1755,37782510941183411468107802),(1756,968374535870095503),(1757,8855301933929879167040),(1758,599227965676834869090075197583),(1759,968383331963191431),(1760,927825093706129432),(1761,79172891058255),(1762,113259362320481),(1763,981897974974726161),(1764,1090003060883603553),(1765,131951059992673),(1766,1139513522210095274),(1767,752189109372567687),(1768,1135028616763613340),(1769,123707943944256),(1770,7969961829223346978968),(1771,1040455770549117063),(1773,96768768532615),(1774,1085496717980590253),(1775,1053963822531436699),(1776,1053944579802652841),(1777,8892141388778314014750),(1778,65289410570967669760229521),(1779,711647912471945246),(1780,12765628834750780792858),(1781,990912328639144093),(1782,131957033476264),(1783,131957033476281),(1784,13355929156955920621615),(1785,8043492053604476100638),(1786,1094503917571219657),(1787,8523413676186255278230),(1788,968374536943952026),(1789,132501755133982),(1790,1135040711928217778),(1791,1080950778497720350),(1792,8929061902373466046630),(1793,1008919576833032222),(1794,7121294485151041167390),(1795,1058472916629209118),(1796,129203220455454),(1797,128104850071694),(1798,65288783476248604570755208),(1799,7600878243190485016591),(1800,8929061901823173116039),(1802,1135020365459718241),(1803,37782916841612276182507549),(1804,1035907085978312783),(1805,8671001163217602461900),(1806,101167351849095),(1807,13356005721448725102634),(1808,7084252339176946802713),(1809,1080990919329906854),(1810,79172891189327),(1811,113259362320497),(1812,1035951067181662287),(1813,824246703410593945),(1814,8707921672960638042284),(1815,873799495061987487),(1816,7158160955549053804686),(1817,932341340737495070),(1819,9298240006267967209642),(1820,98967590600824),(1821,107214665932886),(1822,12765628834200420999194),(1823,129207314800775),(1824,927828394791534735),(1825,37783211917454912755327005),(1826,8633945524040772264110),(1827,968375087236792473),(1828,9298253512116429856951),(1829,623995230677273731467394228391),(1830,623995230677291748065262600361),(1831,68917073748281861346967709),(1832,963879732268695703),(1833,1089984369185931377),(1834,124806650757288),(1835,8412557571359201657000),(1836,702640714290946076),(1837,13356375032561155268650),(1838,1089995916138832007),(1839,1099011914909573335),(1840,1094495120471548039),(1841,1012654900665982928595003260938),(1842,1085463728873414798),(1843,68915671624569631903293594),(1844,788223404419457159),(1845,129758144053323),(1846,896317493198766215),(1847,1094477526137757831),(1848,68915671629080378624761991),(1849,788216805940387870),(1850,1008893183251431441),(1851,1044962121572728967),(1852,7932924197298468274200),(1853,9298240006267967250602),(1854,1040432681274720431),(1856,69823878640316744065187990),(1857,869298644481982494),(1858,126454441386014),(1859,968375087236694151),(1860,10604142622),(1861,16241639454),(1862,1040437628540108969),(1863,126456052301854),(1864,1040418382992457758),(1865,8523364137141049614495),(1866,8375664084311025746090),(1867,123705259687960),(1868,968361341260849176),(1869,810742502202212376),(1870,1053941280395296874),(1871,8412589094906856038568),(1872,623995229164649726271867469996),(1873,927840490828922958),(1874,981870484633411611),(1875,86446239585456102966550542),(1876,38884340828257813667862648739894386702),(1877,8265123242997524987979),(1878,264946977058585753522872246294),(1879,96768768655403),(1880,963853886832238615),(1881,8633913996085943459883),(1882,1008905284121591904),(1883,711654509138894875),(1884,963870386016215063),(1885,1008885483583037465),(1886,225322920576877649162462814222),(1887,225322920576877649162462814225),(1888,8966144560948835467414),(1889,1099011913835626630),(1890,8966167083895043580058),(1891,1139544311555645621),(1892,623995230714212259459847610546),(1893,87971601793159),(1894,11806425149670160719904),(1895,1040432681274515591),(1896,8265069139324829949967),(1897,23878056036510077672480790),(1898,19647110815760756311769105),(1899,109412398870107956040917039),(1900,594269253716565678909459382412),(1901,8486213926217247629345),(1902,16913424579),(1903,1099011913835569335),(1904,1085463728873529489),(1905,27808651491857247890653210),(1906,2454436501159933558788927737159714),(1909,86441553675605619815735313),(1910,264946673646399610962649014289),(1913,122408351372412926619615298),(1914,11806461196059701379097),(1920,8966067982160903987351),(1921,123315045737123898500644930),(1922,7158165463547197464727),(1924,8296446400106602086429351135739938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139204dc48f0df1 0x142c42a443d8e06 0xecc186835c891f 0x9d4189835a8997) (w 0x13462158c8e8627 0xc4e4c986c50625 0x283c186830f0be1 0xc361bd83130da6)) (q (w 0x32208fc115023d 0x3ae43f940c5818a 0xc4e4ea82768193 0x15de284811d0939) (w 0x35da2c4cd650649 0x3bcc42545a18ab2 0x47452585768b77 0x170620f8bc08aef))) (q (q (w 0x170e34d86fd09ad 0x99e12d82670b61 0xd6a2f6c0ab0d81 0xba45fe85f18462) (w 0x10ec248874303a2 0x1b143ac86430c82 0x202436986d5080e 0x10ee284837b076a)) (q (w 0xd7c1ad80a71951 0x124605c897e814f 0x280a302c0510129 0x7e466f83231bb6) (w 0x198603c84568c8b 0x2e7a34dc2231789 0x1782357c55905ae 0xbfc19146b58c6a)))) (q (q (q (w 0x1bc4f746c185f2 0x1b8e20f8b008dc3 0x8c44fe8add06bd 0x1cd61a38e0c8dfb) (w 0x1cee30e862312bd 0x1d0e4b18509123d 0x1d7e1c8839513e9 0x275413d480983de)) (q (w 0x1274345481f82be 0x212614480a89073 0x2e82426c29715a9 0x23fe5b985470962) (w 0x23fc25684af17d9 0xe2634c838891ff 0x28a234cc5090c81 0x17442d8490180c6))) (q (q (w 0x24361208e688ba3 0x7a44eac04b04f5 0x174611f85d09443 0x240251bc0810515) (w 0x119c3c44901852e 0x189c43b4a3991ee 0x14246e34a518c56 0xaa41434aa18a8e)) (q (w 0x2b7670787e6850f 0x2bae56f8c9b0f31 0xcd656f83350f39 0x12ac75c80c30f21) (w 0x2b7e037815e8187 0x7b41444b018182 0x79c74f4b49855e 0x16b41e78c8c96c7))))) (q (q (q (q (w 0xaf416188169743 0x2f262c5884a978b 0x2b525e5ca9d127d 0x256a5e6c29700ce) (w 0x7141914bdf88ca 0x2dae20f8b6a97c7 0x2fb64ae85091235 0x2ff63c685090ef9)) (q (w 0x2572609cdf3100d 0x3282610c7d9070e 0x144c375443d887a 0x1a4c6504c2f8a2e) (w 0x23fe08e88fe988f 0x323647481130f95 0x22c264dc1f31c01 0xcb41944cab8462))) (q (q (w 0x333e13c83b703d2 0x1b2c1da827306bd 0x187c3ee42738db6 0x7cc6284cd38f82) (w 0xf4c1e6857a99c3 0x343633685e099db 0x28ca302c2bd0c09 0x1440484d0f8a12)) (q (w 0x1d40fe8d749a23 0x54a6bac03101aa 0x27446104da580a2 0x2f847814c218766) (w 0x37661b9826e9b8f 0x53a6f9c11d10c5 0xe8c6d24e0180a6 0x383605880fc8747)))) (q (q (q (w 0x2f8a707c2971dd9 0x142447f4e139406 0x39a657189549c6b 0x28861948a210ccd) (w 0x39fe18783111da5 0x1ac636983170d61 0x31da74fc61911ed 0xd3463a4ee7872e)) (q (w 0x3ba61e68ce498eb 0x132a777c3d3001a 0x1a2c3448a410da6 0xd1c16b8e468997) (w 0x3bde2308f029de3 0x14411f85cb04dd 0x63c0cb87669df3 0x3bf623288989df7))) (q (q (w 0x72a31cc73b0c71 0x3c1e3a48eff83fa 0x58a785c50912a1 0x357a0b1c0cf00e2) (w 0x23d2786c3950722 0x243a787c8f30b6e 0x21b44824f1194a6 0x2c38a486d94a2)) (q (w 0x29460c787ca920b 0x244c41188c3134d 0x24e446b89a69e27 0x142448c48339066) (w 0x9a40a7493992ae 0x119440e49a7874a 0xf9c2e68ba09e2b 0x2e860bb87c48b9b)))))) (q (q (q (q (q (w 0x1f125d2c2311749 0x347c4594f178a16 0x139628584e49e33 0x1cb6118872d1781) (w 0x1f9a78dc25b16c5 0x32ba78ec8030c4a 0x4340ae4caf8c4a 0x311e62387089e3f)) (q (w 0x1e12272c4e502ee 0x3c8644b87ff1dd6 0x1f3c03781771d4d 0x3c8e44688e90fea) (w 0x3c9644e823112a9 0x3224793c61f1c71 0x21ba794c34f06a2 0x3cb648f8f2b8c3e))) (q (q (w 0x3cbe0bb81810ecd 0x254a798cca11e45 0x201a799c8990462 0x258a79ac89f13de) (w 0x2f9279bc8810c3e 0x30cc7234c47988e 0x7841644c3381b2 0x32cc3b442c983ba)) (q (w 0x1bc3f44cb39e5e 0x8c46814f2f9112 0x3ce60bb8b649a07 0x3cee3b7861f0f15) (w 0x3a9c798cf310f85 0x3cfe2b68e2c9e7b 0x3d06431861f1139 0x7527a1c61d11f1)))) (q (q (q (w 0x3c8448c4f45879e 0x60c0be879c9e43 0x60c0ca87909e8f 0x21ec30f895a9e93) (w 0x1e6431487ae9e97 0x3d3e00588249e9b 0x3d4630e80c10f6d 0x3d4e0be81770f1d)) (q (w 0x3d4c3c881890f75 0x241649d89049eab 0x3d5e3d184d511f1 0x3d6e4be8f5988ca) (w 0x22727a7c9151e9d 0x13543b24f5d89aa 0x151c7ab84670f16 0x32ec130848c9ebf))) (q (q (w 0x1ee426a89629ec3 0x1fa47978f309ec7 0x3d767ae879a9e63 0x38527b2c5190fb9) (w 0x2fb27b3c5470a12 0x3d8a5f6cbfd08e2 0x258a7b4cf5f0a12 0x3da47b34f659eca)) (q (w 0x208630e88209ecf 0x338631c8ce113d9 0x3d6e2a18f5b0a8d 0x23f2473cf4311cd) (w 0x1f3247ec91f0c3a 0x388a7a1c7dd0c3a 0x278448443198632 0x1ecc0c487d893c3))))) (q (q (q (q (w 0x23ec78786428313 0x14245a5897e9ed3 0x187432c8bde9ed7 0x3927b6c4ab11ce) (w 0x2ed4191832503fa 0x6c415c83c09edf 0x3dce38f871a9ee3 0x19644ad84710f16)) (q (w 0x3db4255861d13da 0x119432c895c9edb 0xe6c7a74f7591f6 0x3dac4744f77873a) (w 0x8c5524f6b9112 0x3dee2ac8ca69ef3 0x2b2a7bec38d18ed 0x7f45528f7f8046))) (q (q (w 0xca472885829f03 0x336a728c1f30ab2 0x388c5dc8a0d063e 0x3e0e2418a9d0ab2) (w 0xca425f802d19ad 0x56c4cb8f5a9f0b 0x3e1e27d81090a06 0x2ed47c280e11405)) (q (w 0x5c2418edd1f06 0x3e261388f6d0cb2 0x2f8a7c3cf870a01 0x3e2e24187471dba) (w 0x3e3624187471405 0x3e2a7c7c9fb176d 0x2e1a7c5cedd1f1a 0x2edc251c3df0946)))) (q (q (q (w 0x3b747c587491cbe 0x3db47c480170906 0x3e364fd84e89f13 0x2bba251c4a31421) (w 0x3164252815500a2 0x335c09483f509d2 0xc6c29e8ec1097e 0x128c2fc85fd1caa)) (q (w 0x120c54e8edd0a86 0xf8c2538b56894b 0x1d1c7c18ec31422 0xefc1dd8483094a) (w 0x3e241a28edd002e 0x12967b680e90cb2 0x3db4508c6591a7d 0x1d1c5018bbe9a7f))) (q (q (w 0x3e1a761c48303e6 0x3e1405c80e11e8a 0x120c1a48edd1d86 0x3a425286591a7e) (w 0x280c5da44a582fa 0x2f740e58b8c9a7f 0x336a761c74707f2 0x2edc4fd8e611406)) (q (w 0x72c5fa4f458e92 0x120c21589af166e 0x2a7476e8ec31e8a 0x129432c80170906) (w 0x25fc79144a59eda 0x26be38b86931e62 0x20fc6a3850916a5 0x26bc7ad4b379e9e))))))) (q (q (q (q (q (q (w 0x3c8a4d7c5431546 0x1a4c51d8f3d1902 0x26bc7ad87170e1a 0x2cda640c5431546) (w 0x3d3c7518e9d083e 0x24846ce8aa09d3b 0x2a867af8f6717fa 0x142408e84d516e5)) (q (w 0x3d3c41f8d471c72 0x3cd44904d9d82fa 0xd1440b8ea09d47 0x3cc60fe81c49e47) (w 0x19642ac8f359c46 0x26645504f3d9dba 0x3d5c7b549999a3a 0xe6c74e4aa191f6))) (q (q (w 0x3b4c14683c1073a 0x7a44cc81b11542 0x2a8619283230172 0x3cf455085f71e69) (w 0x19642398c811dba 0x3a76074817d094a 0x26642c08051189d 0x3cc419580b9096e)) (q (w 0x17dc18c4c4f9dba 0xefc1de8d9d189e 0x11cc6408e9d068a 0x3db42528a1101d2) (w 0x26ba627c65902fa 0x180405c85591542 0xe747b84aa1864a 0x3cd62bc84be9d3b)))) (q (q (q (w 0x3a744cc4f3d8652 0x3e324ccc659135e 0x12fc25d8f3d07e6 0xb5c40b89990172) (w 0x2a7432c85431542 0x1d1c76e81d6935f 0x3cf604b8aee9543 0x2a744d78aa11e45)) (q (w 0x129450880e9189e 0x2bba4d7c17d1eda 0x3a46408d9d1d3a 0x2662550c65902fa) (w 0x2a747c288170172 0x2ed416b8aa108e6 0x129450880e904e2 0x26664d7817d1eda))) (q (q (w 0x2bbc0a6c12f0299 0x11cc23f8c81016a 0x129450880e90a86 0xd1432c817d1eda) (w 0xeee4cc83bb077e 0x335425f8b5d1e79 0xeec25185fd0636 0x26bc4cc83bf077a)) (q (w 0x284407486591dba 0x12dc2c143bb9eda 0x3840ea44a38bee 0x299a4d7cedd1333) (w 0xd244d7832903e2 0x3db450883bb135f 0x28465f685468777 0x1df43b88ba50f09))))) (q (q (q (q (w 0x1a4c338815f00c6 0x2482550ca110e2e 0x25f25aec89f023a 0x2a845f6c4d5138a) (w 0x2a860be80e90a86 0x266e238899b1341 0x2fb6074854317d9 0x128c2c08ded17b9)) (q (w 0x3841fc8be3063e 0x196476e8d3f189f 0xeec00b827101c2 0x2e3425e4c819eda) (w 0xfe467d85f71a7f 0x11626cec57116d2 0x367410083fb1c3a 0x320419283290cb2))) (q (q (w 0xeec7b68271002e 0x21613880849903 0x9dc48d829b0ef9 0x19c41b08159023a) (w 0x2fb450841598d76 0x277411881588537 0xa6c38b86931e42 0x5f42c482cd1542)) (q (w 0x12f20acc749094a 0xa6e0228b5f082a 0xc6c07081d71d41 0x2ab220acedd068a) (w 0x16242ac8b3b004a 0x13b44464a118656 0x1c343498a3b1d4e 0x16455185470e2e)))) (q (q (q (w 0x130420d84270a6e 0x12f405a805d191e 0x33a455684730bee 0x299c59583fb025e) (w 0x5f407485431422 0x11fc27484bc80b3 0x1f940ac8b6907f2 0xd14074854300b2)) (q (w 0x5c20a83bf0cb2 0x12941dd8c811eda 0x2704533405984e2 0x12960fe8a6682b3) (w 0x56402c4a118e92 0x3db46408017082a 0x5c4cc80598776 0x13a20accedd1eda))) (q (q (w 0x7c40e243bb87c6 0x1641a481590652 0x392c5df40599dba 0xd14750415983ba) (w 0x2d7e0e58ca69543 0x3df45508bbf9cde 0x3840e54bed85b6 0x32042cd8aca9903)) (q (w 0x5c6fe8e4b8e92 0x2fb616d8bed1c8a 0x1667b6827100b2 0x3a8628c810d1969) (w 0x253630c861b1299 0x2684790c61b0f15 0x18643c5499b9336 0x25627a2c7891e7b)))))) (q (q (q (q (q (w 0x33ec69f4f578c32 0x8c44ab4d3f87f2 0x119474f4f6b913e 0x75c59b4f719eae) (w 0x2d1420d83cf03b2 0x1c6c7b883f91366 0x2a0447c4b3782fa 0x39a440f805d00de)) (q (w 0x217c5ee4f7d84e2 0x15c41fc8cfb171a 0x3df47b88f879c46 0x2cdc2af8e2303d2) (w 0x253a59bc0b902fa 0x25364a6895f0c42 0x196402c80e1166e 0x36da59bcf6d002e))) (q (q (w 0x11cc5a2891f023a 0x119447c8b6907f2 0xfe47ac4db782fa 0x256c6db84c1097a) (w 0x36de074889d12c6 0x36da2cdc59b18c5 0x196400b8b371ee2 0x121a6dbcf6d00b2)) (q (w 0x12f47acc499168a 0x1646db8b6907f2 0x36de59b8f6d002e 0x3dc47bec96b12b5) (w 0x34fa7b8c65900b2 0x157c7b88d3f8ae2 0x5c32c80591b6e 0x253259bcb371eda)))) (q (q (q (w 0x2cde59b8db780b2 0x253464dc1dd1935 0x2cde02c8b370692 0xca274fce9f11f1) (w 0x15ac2bd44a5894a 0x3d5e7ab895a8af7 0x3e2600b8c811f0d 0x2da425e8f590abd)) (q (w 0x3e2400b83f91a7e 0x196402c8f6d1ee2 0x186c4994db79b6e 0x3dc630c895a9eb3) (w 0x26627c4c6211295 0x76c0f98e811526 0x5c4a6834903be 0x16459b8db71eda))) (q (q (w 0x26661fc84bc80b3 0x2cde0f3800b0389 0x1bc797811d11d1 0x13a26dbc15f02b6) (w 0x3db625d84bf081a 0x22325fcc3f317f1 0x31ac38d4da39b46 0x16632a80589f1b)) (q (w 0x1643f886591bfd 0xc6618c8d649f23 0x2c2431e837f0aa5 0x19b43ac8ed7142a) (w 0x1c34388870f0ec6 0x3b0a388c5b70a8e 0x36741924ec38906 0x18bc12b4f93989e))))) (q (q (q (q (w 0x284c23682910c16 0x1d5c50a8b090c7a 0x16dc6f887630e72 0x7cc18e8c4e84af) (w 0x95c2a88cf31a7e 0x1fec52f8ec31826 0x1fe43f087ef0fda 0x1ffc4008805100e)) (q (w 0x1864401425785fa 0x3e4432c880504ae 0x201474280590fd2 0xdaa305c65500b2) (w 0x39bc7418c4f838e 0x182c74587ef05b6 0x320452f4e8580b2 0x392436881fd1596))) (q (q (w 0x201430586191006 0x39227c8c0591d0a 0x200c7cacc770e92 0x20141c68f910c32) (w 0x3a141a283491abe 0x16632a860b00b2 0x11a2c3c5590b0d 0x3a746fe878f059a)) (q (w 0x11c43b2858703c2 0x1e4c3d582710ab2 0x1ecc3dc879b0f3e 0x3e2c7b7460b8cb2) (w 0x3a743d38e9b05ae 0x1c443b2878f0a12 0x182c3d884711d42 0x1e4c3d5857104e2)))) (q (q (q (w 0x1ecc3db87b90f36 0x3942305c0590cb2 0x3e2c3d249af935e 0x1c4428487a70c3a) (w 0x15c430589af0f62 0x1ecc3db87930f56 0x1643cd87b90cb2 0x1e947c98dc08c17)) (q (w 0x1ecc3db8edd0c3a 0x2f42388c0590cb2 0x1e9476b863f0946 0x1b1430e8af90eae) (w 0x1ec42db85f10d92 0xf0416683730b0e 0x7cc15f83290646 0x3d543b28e9d0e22))) (q (q (w 0x1ecc305816f0302 0x9c43cd87b90f6e 0x1e02251c65900b2 0x5a305c81708e2) (w 0x3a843ee47818c3a 0x372a4d7c95b12aa 0xe9c1e04bd18c3a 0x128c7678e12874f)) (q (w 0x43c44644a39dba 0x18643db4dc18f86 0x3642cd4e518f6a 0x1c2a742c6390e76) (w 0x3a147284f6f8c32 0x1f6a251c0590946 0x3643904f8b8c32 0x16432c8af28e43)))))))) (q (q (q (q (q (q (q (w 0x3e4474e85869f23 0x164728865904e2 0xc8c0fe87948b0f 0x3d4c3c78047059a) (w 0x1e7c3cd87b90b0e 0x11e02c87ab0f26 0x161e7678edd1c25 0x2c41704e859d0a)) (q (w 0x3d4e06c8e470202 0xb8402182fb0205 0x2a62081c4bd07e6 0x391c25d8101093e) (w 0x3a1402342fb81b2 0x6b40218c32808f 0x11fc0f9872107e6 0x31ac25d8329097a))) (q (q (w 0x131c5798abf01b2 0x1daa021c4c11b96 0xb341b985f10c62 0x1c4415f81590782) (w 0x3a842db8d9b0362 0x1ee43d987b10f6e 0x196402380430f36 0x2272021c0590946)) (q (w 0x222a0acc963135e 0x24243e6890f1d42 0xbec0ac84c7120e 0x10e2c380428c63) (w 0x3647238c6b0205 0x372c57984c7157e 0x1ed2081cc9b0982 0x3d4c31c47118c32)))) (q (q (q (w 0x6d431881b50982 0x11c02181031ca2 0x16425184c10cb2 0xca41fd82008087) (w 0x27b406c8f85097e 0x3c843c140478bee 0x128e32c899a8207 0xb410046318086)) (q (w 0x1dae4c387b68e43 0x205a445c04300b2 0x2ed416b8e551e7e 0x243c56c8e12921f) (w 0x26be76e82711d3a 0x97413580470b5d 0x2ed448782b90782 0x9c40218631036a))) (q (q (w 0xafc1d340479116 0x26bc02381dd03b6 0x18c444581b50086 0x205a023c043129a) (w 0x2ed416b8e391eb2 0x2b640ea43a784e2 0x128c74e8edd074e 0x1f521d3c88b0086)) (q (w 0x22544a889491d42 0x19640ac861b1296 0x11e0238043074e 0x10e02380431299) (w 0x3bc419481f3102d 0x1fc2023c0d91c8e 0x1964400846504ae 0x3a2a0acc0430fd2))))) (q (q (q (q (w 0x10c4ce81590086 0x284c14885dc8087 0x1aec39c8757142a 0x16dc76b87310ec6) (w 0x15442ac87b10462 0x1eac18585710632 0x92c3db879f0f26 0x1ee41a483451d36)) (q (w 0xd2c32c87b30f36 0x1edc4c380590086 0x1c4402c80430696 0x164021834b0f6e) (w 0x25fc3e740438caa 0x1643db415996ca 0x95e737871a8497 0x92c1a580d90949))) (q (q (w 0xd2c02182570c72 0x391c67042578496 0x25341a582db18fe 0x10c138824b04ae) (w 0x18745f687b48497 0x92c02182710c32 0x3b740e2405980b2 0x87c2be425798a2)) (q (w 0x95c7b7429183e6 0x92c021834b1d9e 0x71c2d9425780b2 0x128e50c8276874f) (w 0xd2c16d8e4713d5 0xe3c0d683c0894b 0x164252894c835b 0x195412582570086)))) (q (q (q (w 0x1661e78e128087 0x16422983cd1c25 0x1ecc264890880b3 0x95e584891a8497) (w 0x1f32252c45915dd 0x2542264c7d50c4e 0x18c64b185af8c36 0x1c460b58e1d1c25)) (q (w 0x1c4638880db1c25 0x16239ccbd1002d 0x19640218aef19d6 0x1c4202cc6591336) (w 0x344a388c1a51dba 0x17523c9ce1303fa 0x36c5ff426d84da 0x10c38880588f57))) (q (q (w 0x1f3631180168e23 0x222e6dc80df02d5 0x10c0d287110c72 0xc6c6b2405980b2) (w 0x18744d147118396 0x164388c71b0e22 0xc662ac8318912b 0x36c574865915dd)) (q (w 0x2256021819d112a 0x15fa487c61b12a9 0xefc02c499b8bee 0x1ce632c8738935f) (w 0x59c5338d930e8d 0x2254021873901be 0x120c6084739935e 0x5ac0968a671427)))))) (q (q (q (q (q (w 0x1ce44f680df02ce 0x1ce60218895135e 0x1ce40d287ab0e21 0x1c6a02cc0590086) (w 0x36cc31c47398c32 0x225602c804318ca 0x27b406f8cf902d5 0x10c13889af112a)) (q (w 0x11046ef405980b2 0x26be0418e32912b 0x3a624b4c27112d1 0x15ac7624a1981a6) (w 0x30e18580c29533 0x30b255fc2bd1df1 0x70c2a945638ac6 0x2bce16d8ec88aa7))) (q (q (w 0x10fa0e4c5650391 0x5fc480443f8aca 0x2f460bf8ed49203 0x3b925f6cadb192d) (w 0x77472641cd839a 0x30ce2ac85f8985b 0x154a55fc395157d 0xdec58345538ace)) (q (w 0x2bce32a8af2960f 0x5aa5d1c18f1745 0x71a64bc1671b7a 0x186c37f4ce181b6) (w 0x1645df863899f3 0x273c51181c6977f 0xb6c5508edd071a 0x1640218bbf0c72)))) (q (q (q (w 0xca470e81c49447 0x282c2558e3b01be 0x49c6d48db2977f 0x37c1948bbf01be) (w 0x288c02c8043077e 0x30440138cca977f 0x1645df8c969997 0x2efe0218a2301be)) (q (w 0xe347ca81fd0e21 0xb6c56583251542 0x16451180df177e 0x9845b140438086) (w 0x1dec30e878a80b3 0x20864108e3884c3 0x1f52511c6550085 0x38745334aa18c36))) (q (q (w 0x278a5dfc0df02d6 0x13f264bc65b1446 0x188c4014d138252 0x186449547f38fe6) (w 0x288c32d8d93925a 0x36a61cd8eb49b37 0x36f6130846911cd 0x372e3ea8113122d)) (q (w 0x1292535c1ed14d5 0x7e471144a58056 0x9046258bfa9bbf 0x7e454986449897) (w 0x108e37784229c67 0xb6c3a48e451bf9 0xf341ed8bc28ddf 0x389e713895a9c9b))))) (q (q (q (q (w 0x2e1a742ca3b1819 0x3a2e2418b191652 0x33cc69f82191f0d 0x38ec3c94e99990e) (w 0x106c4dc4e9b8956 0x32d457d85031546 0x249c1c0810d0b6e 0x3a863e8888f0fee)) (q (w 0xe04762c10d06b9 0x24bc75089288703 0x3bb476189109d43 0xcaa761c9271a42) (w 0x7f41ff8def1336 0x5ac4d18c11187a 0x266e25580df177e 0x302a618cc3107cd))) (q (q (w 0x288c4974c0b8982 0x1a4c248486190c2 0x344c41e8bb68923 0xc0f54ec98906) (w 0x70434a8a090d46 0x15842b28df08007 0x94417382070006 0x27f45d2835f04f6)) (q (w 0x2c0c35b80038462 0x474345868f1482 0x1c5478a88268383 0xb9e1668ba4840f) (w 0x37a26abcd57111d 0x3a943fa4a3d947a 0x44c6f44ecf9d6e 0x1bc0e086e09dab)))) (q (q (q (w 0x3b9664b80a89daf 0x2a2776c6191259 0x288c4c24d9b9b36 0x329c64089c89df3) (w 0x366c32a86ef15e6 0x3cc456546ef9dca 0x3dec7228dfd1902 0xb6c76e8ee50dde)) (q (w 0x262377c6551b36 0x3be4054429b8536 0xefc74d49c98cb6 0x39160708e1295e7) (w 0x23ac1c08a430dc1 0x39141928d3f059a 0x156476489111a7f 0x232432c8ea10fa2))) (q (q (w 0x5bc32a8861111e 0x272457987f7077e 0x288c32d8c971b36 0x24a274dc6ef0152) (w 0x1dfc44789231d86 0x24443378eea9d87 0x7cc13c8f830d72 0x3b0c722832903d2)) (q (w 0x6c43bf896700c6 0xefc57987f71d36 0x232464b865502de 0x288c44786591252) (w 0x366c32d86ef0152 0x5c469f41b19392 0x161c76487a91222 0x232475087d10ab2))))))) (q (q (q (q (q (q (w 0x266c3fb8861111e 0x19644e48d9b0362 0x288c32d8655192e 0x3b0a1dfc6ef0152) (w 0x161e49489671d76 0x3482430c8c91c89 0x367416b88171d3a 0x2184194832503e6)) (q (w 0x366c1df89231252 0x196c64b86591392 0x16021dfc0a91446 0x31ac0fe83ff1bde) (w 0x161c02884150536 0x3c8c18c87a91d42 0xefc1de834b0692 0x27240d8899b0fee))) (q (q (w 0x288c64b89231b36 0x196432a86ef0152 0x8ec5b141b18cb6 0xf5c1e88e4c8537) (w 0xb5c30589048633 0xd2e15682b3054e 0x27b41a58d8117c5 0x196432a894d1dba)) (q (w 0x11bc501434b8362 0xd2c32a894d1dba 0x6c42378be30362 0x19544a68edd0696) (w 0x384a1a5c65b130a 0xd2c0d881f91526 0xefc70e84a4877f 0x2a4c3228cdf0566)))) (q (q (q (w 0xd2c32c81b103f2 0x15a46a282d71b26 0x2a4c19182950c8a 0x196c32c834b03f2) (w 0x71c71b434b8362 0x10560288098877f 0x25341a586550e21 0x1cc0408aee88df)) (q (w 0xef40fb8289094b 0xd2c32c846f0362 0x1954252871088df 0x354411e855f0512) (w 0x377c1de81f90506 0xd2c1a481b108de 0x196c4c2846f8cb2 0xcac2fb8746894b))) (q (q (w 0x157c4f18c810e22 0x7e46ef8283047a 0xd242378eb5094a 0x6c41a58345077a) (w 0xd1632a86590cb6 0xd267a38f490fd5 0x369a0c9c1930ee5 0x1e6a1a5cd67032e)) (q (w 0x2b2a1dec883032a 0x268a237c2db1626 0x1dc5bc44a581b2 0x2ce4671458795de) (w 0xdb41148d088c17 0x36451846ef86e2 0x218606886d08e23 0xed24b3c1210e31))))) (q (q (q (q (w 0x1b744e849ad935a 0x64c3ce49c98e2e 0x131c25d80168327 0x2e843f54af38982) (w 0x12240748f6c9627 0x1bec33c847b019a 0x5405286690012 0x11cc349897f13de)) (q (w 0x150c2a38b730e2e 0x12943ca40a5823a 0x764074835488f7 0xc6423d8e1303aa) (w 0x3c5c45443198956 0x63c0c187ba88f7 0x60c3f844899626 0x60c3fe44a5914a))) (q (q (w 0x2c4e30d86fb915e 0x22c44548e3d1149 0x20540c186d096f3 0x2f8e1bc81ba9743) (w 0x1c6a64bce6906bd 0x6647154d0999f2 0x351632889609a7f 0x245a6a8c1ab0129)) (q (w 0xdec19d4d938c36 0x1c5a6cec5091b37 0x2962a380a50922 0x7645018af11bf9) (w 0xa0a248c1cb038e 0x27f26d3c2b103da 0x116c2dd4e3780de 0x22bc6cd89508b77)))) (q (q (q (w 0x39364ee8e458c36 0x28c21d3ca49074d 0x3c2c48b4a318632 0x1d9274dc61b1c9a) (w 0x259a750c197032a 0x1c6275dc815031e 0x20f429b4ec3831e 0x16562ca85e89d93)) (q (w 0x3bec3e2818d0ee5 0x1fec0c188ac831b 0x29041bd85769dcb 0xecc4d8835c9df3) (w 0x5aa4d8c6db0d96 0xb342f84efb833e 0x3c5632988069e17 0xdf278bce491cdd))) (q (q (w 0x86c14d437d83ee 0x31a214dc2890516 0x3a041704c698852 0x37bc0ee81db064e) (w 0x2caa170c56b0b2e 0xc9a674cce9090e 0x33cc2fb85811bde 0x287c54685f09e43)) (q (w 0x1e2c4b1889d1a16 0x182e041860a943f 0x3fa2ffc2d70bfd 0xf3425c4f23893e) (w 0x3441aa4f3f87a2 0x7145018e130656 0x26427a9c1d903aa 0x2e324c8c9d10532)))))) (q (q (q (q (q (w 0x72c679457b8af6 0x26d25c6c3f9197e 0x17827b6c4b30abe 0x1a6c64d4f6f8532) (w 0xf3c2138b289937 0x30e06180c89ef7 0x13744a188e107cd 0x26cc215855e8193)) (q (w 0x110441a4f839d32 0x202c5fa4f879366 0x21ea405c83d176e 0x49c6604c25984a) (w 0x3e4e0c587649f23 0x22325ffc0dd17fd 0x2d5a65ac919196a 0x1d9a7cac3e30902))) (q (q (w 0x1e3a7cbc1870322 0x75c1df4f939f26 0x7140ea8e22877f 0xefe0e583be9f33) (w 0x3a7cdc3871611 0x3cfc67a4f9d8322 0x16dc2d14f9f92ca 0x22647cd889e9f43)) (q (w 0x31e27d1c7c3112e 0x23641f34fa581ba 0xf446684fa79276 0xc0405b4fa987a6) (w 0x2a205bc0ff020a 0x3e5c7c94fab9516 0x3e5e19a88649f27 0x255c47d8de91241)))) (q (q (q (w 0x95e12b89189f5b 0x1d6453f8fad09de 0x9c01184bc9f5f 0x385e2db8e169f63) (w 0x22a445888a51172 0x20027d9c8b30f8a 0x1fc43ff87bb1c2e 0x5d43b34e178fea)) (q (w 0x4742774fb582fe 0x23e430d88f09f6f 0x25fc3818fb69f73 0xa941a08b069f77) (w 0x1de447c88a50f46 0x6ea583cf0f11ea 0x25543d88f0f86f6 0x100a7dec9271162))) (q (q (w 0x37c50584bd1f62 0x3f0670a892e9f7f 0x1fac4028f0f0f21 0x12944754fc38fee) (w 0x3f160c188a8894b 0x247c4548f0f0f4d 0x65c3bc4f0f9222 0x28227e3c8eb114a)) (q (w 0xb941888fc98146 0x25fc1ae820d053e 0x1a4c3388c710766 0xdec7b487610dba) (w 0x23d447488a5023a 0x2c227e5c7f111da 0x1fdc1bd8bc1148e 0x24a448889271d56))))) (q (q (q (q (w 0x1c1c4d84fcd9156 0x60c6ff4fcf8172 0x3f143fa4fd19a46 0x3f467e884a49f8b) (w 0x3f4e20f8eb71dc5 0x3f563fa81750f9d 0x1f143ce81710fd5 0x3f5e0bd878e82e3)) (q (w 0x3f66454837b04ad 0x3f2e47d84a51f95 0x20024dbc9b712a9 0x204a2e0c91b0b82) (w 0xef40cb87711a52 0x119444743bd9106 0x3f760bd88a29fb7 0x1564223883d0a7d))) (q (q (w 0x8c47e94fdf97ae 0x1b8416688389fa7 0x1f5c03781751d52 0xdec75b8fd30ffe) (w 0x8c41bd8bcc9073 0x386e2b48e1a9d53 0x10ea525ca4b0939 0x3ec440e443b9b3a)) (q (w 0xf741ef85369fa7 0x34c7e9816a9fc3 0x23e40dd87a30332 0x140c47588a506f6) (w 0x13b27e9c6570a76 0x8c42f885a512ee 0x1d8c51d86c5083e 0x249c469843a8be3)))) (q (q (q (w 0x1d6432085670be2 0x17ac63886d30daa 0x3ec4044443b86f6 0x25de69487368113) (w 0x1c4c30f8f671259 0x13c5758c6f0db6 0x37846b583549ecf 0x6646fc8f669fc7)) (q (w 0x72c6fe4df9826e 0x126c2018d6b0ea6 0x30646a684bd02d6 0x5aa7f2cfe101a6) (w 0x3d9c06f8bbf1fc6 0x14ec1ab8df91fca 0x14ec0cc8fe49bf3 0x5ac06e81c69fc7))) (q (q (w 0x37e40cd8ee100ee 0x1e2a6fcc6570a76 0x2baa7f2c77f1b3a 0x424637816701a6) (w 0x8c42f88ee30da6 0x3ef22f8c37b083e 0x66c44585f112ee 0x2a421d82971fca)) (q (w 0x14ec2ed85031bf2 0x247a21dcfd30cae 0x140c21d89110676 0x1dfa21dc37b0cae) (w 0x17c675087a90322 0x1dc0b580dd19c5 0x25de0b78fe30be2 0x226069808902d5))))))))) (q (q (q (q (q (q (q (q (w 0x209a6fcc16f0be2 0x3b2c50c8ea1832a 0x3b8a7dec16f02ce 0x187c4aa8e69083e) (w 0x34a44124fe586ae 0x3ef40848fe51e1e 0x25dc6fc888b009e 0x140c1bd843b02de)) (q (w 0x299a21dcfd30cae 0x37c74d897798d6 0x22dc455835714e6 0x3ef64458a729bf3) (w 0x37e40b78d690ee6 0x10ee32b8fd30876 0x16b420185f71b01 0x14dc223844117ae))) (q (q (w 0x37c25d84bd0936 0x3f8c7878f671fc2 0x6640444d698a06 0x100c2fb8bd88113) (w 0x111c2208bd70b5a 0x12ec25e849b0a6e 0x3c3a5eccfe101be 0x140c6b480891ece)) (q (w 0x1242044cbd90a76 0x2240cd8d699f4a 0x22621d86570a76 0x10ec044816f1ad1) (w 0x2245ec8a728113 0x22632c86570876 0x28cc62d862912a1 0x3f040cd888b1102)))) (q (q (q (w 0x22604486570a76 0x10ee475833b11f1 0x2e545ecc7031bd1 0x37e603981c69ad3) (w 0x3b22787cfc51221 0x3b265eb8559088e 0x1b4c36a86c51495 0x1fdc6ce88049497)) (q (w 0x3e966358a309ecf 0x3f3c6f44fc18956 0x4744938a751d5a 0x1c1c4d8887e9f9f) (w 0x37a463780b90622 0x3be44aa86d51d5a 0x47421d8fcf0676 0x357a7b3c37b1ece))) (q (q (w 0x1bd4227805d0c0a 0x11cc1f484ed0e0a 0x3bc425d84bd18ea 0x3f0c20f8a6301b2) (w 0x1c8c0b7853b0ffe 0x3f0e2818f67094a 0x29d430d8fc11249 0x3d9c7e18183125a)) (q (w 0x1bc0544f678a06 0x186c7d288ae9f87 0x12ac7b388b714e6 0x4743df8fb69ecf) (w 0x3e961bd899d0f7f 0x3e944f3c9e7116d 0x111c22085b10452 0x2e1c239849b0a6e))))) (q (q (q (q (w 0x3f842818f671d92 0x247a7b3c6570112 0x24444548fc51b36 0x22432b85031ece) (w 0x3e96314886e9ecf 0x3a6a7b3c6591ecd 0xadc4b18f3714f6 0x3a8c370805d0152)) (q (w 0xd5c7d687090d26 0x22e40c184670f1a 0x23ec4038921023a 0x18c253dc503125e) (w 0x22432b8a7b1d92 0x3da2044c6591ece 0x2c1a53dc8a506f6 0x21ac4cd81a3034e))) (q (q (w 0x2c1e3f888f90c3e 0x3d2c612861f1c49 0x3a8e2a5899a984b 0x2a746184c25984a) (w 0x2246128b069863 0x14bc67a4c258a06 0x334c54e84b90a56 0x16dc5f58bd308e6)) (q (w 0x3d2c1bd89b7083e 0x266a25cc50314e6 0x2c1c25c8c25034e 0x30c2612c0890a06) (w 0x14bc1bd8beb08e6 0x20043f587ff0a56 0x140c5838c251c2e 0xb8c30b4b078112)))) (q (q (q (w 0x11cc2fe8a09094e 0x3edc11782cd0156 0x28ec624835f06ba 0x1d843ab86dd0ce2) (w 0x23e453d837b0c3e 0x23b447a88f3114a 0x29ee08e85eb0a06 0x20e405481cb0529)) (q (w 0x1bc7d548398a06 0x12f405c816100ba 0x17ec2b485ab07e6 0xd7432082cd0c06) (w 0x8a434586710eae 0x1efc7d787091476 0x14bc61884731f6e 0x140c1bd88390a56))) (q (q (w 0x31ac08e81570112 0x2a41028dde82c3 0x18f41bf85510aa6 0x1d5c5f5859f0dc6) (w 0x1c1451d847315f2 0x107c2db8de91862 0x22dc458852b0a5e 0x12e40b08fb31166)) (q (w 0x15c4583811d14f6 0x3efa0b0c0890a06 0x12e66e8837f825a 0x67c0b58fb11ea5) (w 0x190225cc0df0972 0x279a41cc35d13e6 0x19c43ab883906f6 0x4747db87091476)))))) (q (q (q (q (q (w 0x25c425c89f3933a 0x1d2441e8bb708e6 0x5861ab850302c2 0xcb405c81f9064d) (w 0x2d645b282cd0152 0x1f3c1ae8cb502ea 0xc9e1bd83571d4a 0x1e9c0bd834118dd)) (q (w 0x16ac1f984bd01b2 0x245c75187f5064e 0x1a4c3388f2d0c36 0x3f6448f87610dba) (w 0x58448a891b1152 0x21aa0b0c0890a06 0x10ec30f816f1336 0x17ac7e588f91f72))) (q (q (w 0x11947a5432786f6 0x3362583ca7514f7 0x5bc0cd8e271b3a 0x4dc63c499b9336) (w 0x12f44cd8fbf0806 0x2f7a201cb0701be 0x3f346ff81830676 0x14ec1bd83270806)) (q (w 0xc9e68d85031fc2 0xc9c201cd991221 0x196c0b0c08902c2 0x266e1a28a4e864f) (w 0x24b2612c345160d 0x30944cd4c4997be 0x5860b08089064e 0x1c02193c4651221)))) (q (q (q (w 0x31ba380c4730836 0x1b740ba8e430c66 0x215425c87091c12 0x25c43ea88af08e6) (w 0x140c6e88fdf170e 0x30960b0861b06ae 0x1c065fb85b50e01 0x252c1bd8bd71772)) (q (w 0x252e281893b1166 0x140c5eb87011861 0x36476d897e8e03 0x13bc23984bb0172) (w 0x1d843ab86931476 0x20ac46789310b7a 0x47452588af023a 0x16ac25c84051c12))) (q (q (w 0x140c38089711266 0x14ac297894b06ae 0x2240b0861b184a 0x78418f8dfc8b7b) (w 0xfcc2ec8c37097a 0x16ac18fcbd70ab2 0xdec4568a73115e 0x186c612852f0b7a)) (q (w 0x1a422dec08902c2 0xbbc2df820d01d6 0x564637813118e2 0x1a1c3ab81751986) (w 0x1c2451d88050d26 0xc2c52588550972 0x2e1c4b8811308e6 0x140c6e88fdf0fba))))) (q (q (q (q (w 0x2244ad816106ae 0x3ae2de88b706f6 0x5ec365866f12fd 0x36416687b706ba) (w 0x47425d85fd0172 0x25fc1068fc88d0f 0x9ba42acc6f18e2 0x2cec25481490552)) (q (w 0x3fc39a83f51c72 0x36401e8c2318ea 0x5fc0bd878b0f6e 0xb34174885502de) (w 0x8a4349867106ba 0x11cc7db87bf0e12 0x25042f586030d0e 0x292c18589430b56))) (q (q (w 0xba6281837b023a 0xd7c27882291cd5 0x1d843ab86711476 0x16d42df82e90c82) (w 0xba608e837b0a06 0x3644bf817b0f6d 0x13bc23984bb0172 0x1d843ab86931476)) (q (w 0x201408e82e90c86 0x14bc38089710972 0x22dc1bd80eb0a56 0xd5c28185bd12b6) (w 0x1e0a075c1610112 0x65c0b786fb1116 0x186c49288af1d36 0x3b244b7835712e2)))) (q (q (q (w 0x3ae0b0808901d6 0xba60f285691bf9 0x25c225cc65b01d5 0x3ac25c8ec9068a) (w 0x111c21640eb82c2 0x186c48b8bd717ea 0x2240b0891f140e 0x118437c408981d6)) (q (w 0x21aa075c48b08ba 0x21e20b0c8f10c52 0x37a225cc9490c52 0x15da2decb09148e) (w 0x16fe34585779482 0x154433882e70bf5 0x107c6f4872d0e12 0xc545d242e7823a))) (q (q (w 0x1c066c688008d0f 0x22479b8c6b1465 0x3f5a044c0890c62 0x1524044472d82ea) (w 0x1efe2328a748e6b 0x207419d80711f8d 0x23ac0cc80d302d6 0xcea42ac8a506f6)) (q (w 0xdec4758855094a 0xcaa252c8f9114a 0x341401288558bee 0x22be2558a311822) (w 0x3534539837b1fc9 0x22bc027861f0e36 0x34c0b3816b0212 0x3f3c3fb48f18332))))))) (q (q (q (q (q (q (w 0x29d24a5c37b0676 0xadc7574a0797ce 0x107c0548ee303f2 0x1fdc493811d05ce) (w 0x7a468180a8948f 0x391c1948cdf059a 0x25404c805d01f6 0x291c0c187ff1bc6)) (q (w 0x281c06c8ef10c2e 0xdec4a5816f0e46 0x34f24a5c61f0cba 0x151c66f82b701f6) (w 0x1dcc173870d0152 0x2f0423386171476 0x219420f80d91de2 0x252c45588b10fd6))) (q (q (w 0xb9e32e84c10c3e 0x201477c8183171d 0xb9c30bc8b7125a 0x140c25284c111e2) (w 0x3b2429b84490a76 0x1cd47f084a109d2 0x22bc79642e78112 0x11260cc80d302d6)) (q (w 0xdec2248fc50675 0xb9c48f88a91222 0x3f8429d850309d2 0xb9e39a80890942) (w 0x2a41b0837b1955 0x1d5c03e82cd1072 0x28ec7a985890ce2 0x42427789710e12)))) (q (q (q (w 0x1d240cc816702d6 0x11243a489f28893 0x12966c9891e8893 0x2edc2398b810892) (w 0x25e2224c4e90e92 0x9412180fd0656 0x12442fb807d0036 0x59c0b5813d19aa)) (q (w 0x34c0cc85ad0b62 0x36e40cb8782827b 0x25c4726861b02d6 0x31244d58d2306ae) (w 0x140c0cc80d3027a 0x4f625084e906ae 0x185c4d58b131c89 0x13042818fb9027a))) (q (q (w 0x11242528441088e 0x14dc7f0853b0a06 0xb9c39a80890942 0xb9e60b87fe827b) (w 0x37c505813702d5 0x185e1a28a748893 0x4f241cc99b0279 0xd1441c8a7b0cb2)) (q (w 0x4f639a813d0c2e 0x254a371c5b70dc5 0x107c5ad45c18b82 0x23c67d289169073) (w 0x34c0b588af1e6d 0x2dc45e0494b8332 0x252c403499b8306 0x23ec4ab841f1336))))) (q (q (q (q (w 0x18c4490892f1172 0x252c76485ae9297 0x130428184e912c6 0x2242508fe10a76) (w 0x24ba044c735027a 0x22439a813d1eea 0x4f631488808113 0x1cd625d80df19a1)) (q (w 0xde44a5c61b0fb9 0xd5c4d8899b951e 0x3eec3f849f392e2 0x2e44f94a4791d2) (w 0x292e2778fbb0e0e 0x2cfa487c90f1291 0x194c044494987ea 0x334c76a89b69627))) (q (q (w 0x334a5b8ca3b1e5a 0x2e3e53a8a73031e 0x15a40ef856b18c1 0x12f402e8bee97cf) (w 0x243c06f8449083e 0x305e252850312e2 0x2072612c6510111 0x28c45834c4998b6)) (q (w 0x3b8a518cc5b0956 0x8c4630c11306f2 0x31e649387d11d56 0x36ca518ca311891) (w 0xdfc4b84c4998b6 0x270c29c83dd06ff 0xd5c0448a310e92 0x293a518cc251626)))) (q (q (q (w 0x306c1f984bd01be 0x36bc7d34cab91de 0x37c25e83f31836 0x32ac29a8533160e) (w 0x2245188c251626 0x28c460b8fb89957 0x32ac3a4873508e6 0x31ac40e473586ae)) (q (w 0x3f3a518cfb9149e 0x22ac3e887f706f2 0x25545f187b0982f 0x1c3451d8de90fae) (w 0x18dc1d94be39eb6 0x11943ec895b06f2 0x13bc5b987090dba 0x2f8c06c84bb08e6))) (q (q (w 0x3adc5838c171a46 0x1f440ba87f697c7 0x28c260bc4891156 0x30942018c1717c6) (w 0x28c639a8b130a06 0x1fdc60d8bf91d59 0x140c49188eb124e 0x291c5fc8c1a97c7)) (q (w 0xb9a523c50311de 0x341c7d342e79f6e 0x1c347ad846501b2 0x291c58382e71476) (w 0x14cc618847317c6 0xb9e28180890a6a 0x3ee44b7861b1a69 0x1ea2173c2e70a67)))))) (q (q (q (q (q (w 0x306c0bd83f31582 0x248c53a88ab0fee 0x298c0c18a72948f 0xfcc25e80d917c7) (w 0x291c77283491836 0x279c0c18984948f 0xb9c5238bf9933a 0x28c439a8b130112)) (q (w 0x2c4c6128403184a 0x1e4406c89b085cf 0xde46f481bb0e0e 0x1fac40287ff14c6) (w 0xa220ddceb70f76 0x192c5eb4735856e 0x12f405c8fba9463 0xbf461883f308e6))) (q (q (w 0x27ce5cc89f2948f 0x27cc089894b1b95 0x279c06f84bb08e6 0x2242818a3112e2) (w 0x291c1f3494b85ce 0x15642b684471386 0x27ce044850317ae 0x4c4056841d0135)) (q (w 0x28ec34184ef09e2 0xd041d986d30daa 0x24c43ea8a8f0f5e 0x26a523c3570c36) (w 0x10743418131015a 0x2e40ac8b530d16 0xde452584730976 0x291c4a087b70fba)))) (q (q (q (w 0x266a04dc5eb0956 0x101404d40ad86ae 0x11cc25d8b8701b2 0x26744f38fb91496) (w 0x252c75b89f312e2 0x26aa04dc2e70a06 0x14c449682e71462 0x14e204dc09b0112)) (q (w 0x2f5c2ac84471386 0x26c329891082b3 0xf74652409b8112 0x23a43288d96880b) (w 0x10141ab837e883b 0x150c04482e702b2 0x292c4ce494b8136 0x252c20e8eb713ce))) (q (q (w 0x5642028b8708e6 0x150c17380890a06 0x11946be441d8136 0x3ec4684494b914a) (w 0x266e51889710892 0x291e044841d05ce 0x2f5c4f985c71b31 0xce433245c78112)) (q (w 0x292e7ac894293e7 0x3424547c0e118bd 0x171c4b88a4b1836 0xb9c044841d148e) (w 0x194c4c2409b8136 0x107617380891462 0x1224518840506fd 0xd5c04482e70136))))) (q (q (q (q (w 0xb9c4cd841d0a86 0x19442a18fd10112 0x26e044809b083a 0x64e2f881931155) (w 0x582173c62910e1 0xa4672437f88ca 0x10761f98c37097a 0x29ec52744898ab2)) (q (w 0x28ec23285c08b8f 0x195404d45c18e1a 0x31e4455409b8112 0x28c652888a49337) (w 0x293c2a38b710e19 0xa341d84a47971e 0x8a419682830dba 0x3b8c66f81f90e12))) (q (q (w 0x2a406c89251bd2 0x186c755811306f2 0x1f444cd8a7509d2 0x24b449388eb1156) (w 0x15242508503080a 0x1c4c4d8499b8136 0x1f2c51883790a8e 0x161a518c8a5191a)) (q (w 0x20bc052458781b2 0x28ec7538de900d6 0x1c5c38683c90d26 0x3adc2a38b730376) (w 0x17ac2558587182e 0x291c06c8a310616 0x36e43b340a58982 0x119c08481131416)))) (q (q (q (w 0xa6433a41bb9bd2 0x161e45887d712a6 0x151c3868a3b0375 0x3b8c4eb88b28377) (w 0x5bc715810908ca 0x6ee118841f0376 0x305c75b8a3d0a8d 0x29405485870376)) (q (w 0x266c52380d91462 0x13a461284c10a06 0x26c2a484a1080a 0x6ee2328fb8814b) (w 0x5642994587932a 0x2242a48c25014a 0x7dc67c40a58136 0x21bc06c8cdf0652))) (q (q (w 0x1b741d9832d0666 0x151c14c87170152 0x246c0c783791872 0x247c45489110f9e) (w 0x152420284e9014a 0x26c25084c10a06 0x36e469040a5984a 0x5ec76b45338892)) (q (w 0x2a2405485330fee 0x29d430f861b124a 0x1ea447585eb124e 0x37d44d54533925a) (w 0x136c209840d0a66 0x24b445589291836 0x14c4612809b1246 0x14ce04480a50a6a)))))))) (q (q (q (q (q (q (q (w 0x2a242a389c90151 0x1e8c7dc81950682 0x19d645288f911ea 0x11262248db915dd) (w 0x11247a485c10a8d 0x171c33a8d230a06 0x140c2748413081a 0x15ea224c4a10982)) (q (w 0x15a454e8a4b0966 0x309404d844909b6 0x22405285350a62 0x37d42c344498a66) (w 0x292a2c3c4a109d2 0x161c26d856d17ae 0x309404d85330892 0x22405285350a62))) (q (q (w 0x309405285310806 0x22604486550112 0xf442fc86471db9 0x226044809b87a6) (w 0x2965bf82db1765 0x20e2224c6570a75 0x14ce3b18bb70aa2 0x3e8c5f5875708e6)) (q (w 0x1f0c4418899070e 0x161e4448897113e 0x26dc7a58f9b19a5 0xecc36a87591e6e) (w 0x1e522e0ca7315d6 0x1eea2fcc719030e 0x3e4a33ac791030e 0x17e406e816b00e2)))) (q (q (q (w 0x19d23b3ca730bf3 0x28ca0b8c1710e5a 0x330440a8967070e 0x312462d85c106e6) (w 0x334c1c38f368ceb 0x140c53985c10e5b 0x17046358b5e8b83 0x140c04484490b0e)) (q (w 0x1702417c53b0a92 0x161c4178749194e 0x170628180890892 0x6143b9888b0ecd) (w 0x5c42fc879d0f8a 0x170629d854b0b82 0x207440a83870b79 0x1c544b38a330e6e))) (q (q (w 0x300c0b38fb10212 0x1cde26f81a301a6 0x3d2a417c54b0a75 0x293c79b89b70b7a) (w 0x259c0878cd292cf 0x1cb6539872d14c6 0x15e42c449678a06 0xb6c06c832b097a)) (q (w 0x14ec39b84df12ce 0x392417d49678a06 0x20bc4b3874912e2 0x2242c385c109be) (w 0xbee281853b0892 0x29cc669817514c5 0x20e455d8f9a8b0f 0x227c3e188831132))))) (q (q (q (q (w 0x37522e0c889112e 0x1cdc39646758cea 0x30643b346758cea 0x3b7c41786750b0e) (w 0x13645c385510b82 0xbec24d84a7107a 0x374404485030892 0x126c5ea42fb8a76)) (q (w 0x3f7c04489dc8b0f 0x2c8c23745c185f6 0x2bc7a946759596 0x2be4b880df02d6) (w 0x7745628bb512e1 0x17dc095836d16da 0x195c5c38bf50ba2 0x111c22085c114de))) (q (q (w 0x14ec7ef85870a7e 0x2bc2a482fb1ba2 0x14ec17d8fdf0b82 0x8a425140af905e) (w 0xa34196864485f7 0x19cc1da83b31e5a 0x1b7429d8dd11d9a 0x1f3c1c382570ec2)) (q (w 0x246c28188a91242 0x34c534816684af 0x62c3fa87a71806 0x364a2c3c175030e) (w 0x1124417858704ae 0x247c044888d0a76 0x95e05788a90f9e 0x247c12b8fdf1b25)))) (q (q (q (w 0x2be29d865b015e 0x293c53a861f1b85 0x95e62d8db3009e 0x11267f084a109d1) (w 0x195c0cc819b04ae 0x8ec40b4257815e 0x30f4501453b85b2 0x36141b7836d0b1a)) (q (w 0x376c61e41b98372 0x1cf47e08f408b0f 0x2240dc82b70b0e 0x2bc32b8137028a) (w 0x2a14005458784ae 0x1cf411d82d907fe 0x162a2c6c36f06da 0x36dc0ae884b017a))) (q (q (w 0x1c5c36e8693076e 0x3d741a083830a8e 0x223c3cd889d0676 0x221444187e91e5e) (w 0x6e22c5c8111122 0x195c09b81450112 0x11d20dcc257015e 0x1d5c1db85c185de)) (q (w 0x1c2451d86df0dba 0x13b40e185610aaa 0x2bac4db841f16c2 0x37545398a4f08e6) (w 0xdbc1b6822905b6 0x140c0dc81ab0b16 0x5bc2b880890bd6 0x2bc32b8137028a)))))) (q (q (q (q (q (w 0x6e62c382570152 0x6e44468c7b1e59 0x2bc09b81450112 0x2242c68d848373) (w 0x6ac1f28137028a 0x195c25085370892 0x29d20e1c1b9015e 0x1ae438985618a8e)) (q (w 0x9dc14b8f3a8b0f 0x35c42c3836f0452 0x13042818d8518f6 0x70c0548d1d0152) (w 0x2240dc84490356 0x195c09b814502de 0x3cda0dcc257015e 0x4dc0dc889f18f6))) (q (q (w 0x5160578089028a 0x7e41418df90511 0x119c3b88f41056e 0x2244448657111e) (w 0x293c2338f3a8373 0x14ec1b641c394ea 0x195c0e1425786de 0xb6c6c08b5e8893)) (q (w 0x6e60dc84490a77 0x353c224c1fb14ad 0x6e60dc82b70b1b 0x370a339c6571b09) (w 0x3cdc53a872d8676 0x36cc1b98d71149e 0x1cde0908cc11d96 0xb6c37781091ad1)))) (q (q (q (w 0x1dfc3fb81c3052e 0x347447589271156 0x273c08482fa8e7b 0x10ec14b83730dde) (w 0xb6c68e87f10ef2 0x5745ec878485f7 0xcec3c5443b88ce 0x31ec3778373052e)) (q (w 0xbec6f3843b0212 0x35cc70a82db1a3a 0x1cdc054873d0386 0x22428186730cae) (w 0x70e0dc8145015e 0x57217dc88b1e81 0xd34023443b97b2 0x11e77888931a8e))) (q (q (w 0x36402388af0c09 0xbec2c5861f10c6 0x70c0a28503113a 0x195c44f81b90152) (w 0x20c2023c089015e 0xbee0908ecb1406 0x280a2c5c0510489 0x162c04a80990036)) (q (w 0xdb41b782d9178a 0x10ec084833b06e6 0x140c054806f136e 0x13b407585468b17) (w 0x1a2c3448a7f0e1a 0x12f42398bee81d7 0x1d642e046738976 0x1c5c38782790dba))))) (q (q (q (q (w 0x19cc26085470b0e 0x2b7c05c8317018a 0x237c4a0887f01d6 0x46c08b858b1076) (w 0x1bc4db841f0876 0x17ac2558a4f14c6 0xbec0548a7517ce 0x11c32b81450386)) (q (w 0x29cc28180af0372 0x38456540c59e6e 0x71c4e740eb83fa 0xe541228370822f) (w 0xb6c07581170286 0x6e405780c50237 0xdcc19d4047808e 0x247c79680eb022e))) (q (q (w 0x22a432b8911111a 0x22428180471242 0x60c1de87e8808f 0x29d2062c883111e) (w 0x6e417d41c38cae 0x70c5f180af028a 0x11c0448657018a 0x195c02380c50236)) (q (w 0x11e04480af0372 0x3c5c18c40c592e2 0x22432b89dd018a 0x2492023c0470e92) (w 0x48455a40c585ce 0x11e32c80468237 0x20e431e8b7d0aa5 0x28ec3368af90eae)))) (q (q (q (w 0x2fac27683850e0a 0x30c20a2c5b7083e 0x6e6295852f1c9e 0x22740a284731fb6) (w 0x225c44f88831132 0x15c428188931112 0x1c1457c883885cf 0x26dc20f84ed1e96)) (q (w 0x140c2a88a4f1e6e 0x32fc61b42fb88e6 0xef62a485ab07e6 0x22b449d81451285) (w 0x3cdc1de8145926e 0x30c423982fb149e 0x15c4281853b0a92 0x72a1dec52f0a56))) (q (q (w 0x15a40dc82fb01d6 0x393c20e85aa8373 0x3cdc0a281b9077a 0x11cc2b88503149e) (w 0x51629581b9176e 0x3ac5bf864d022d 0xb9c32e81b9028a 0x51604480af008e)) (q (w 0x6e64448fdb1131 0x160a173c3ff1401 0x313a17dc3ff03f6 0x2a3c79543bd9406) (w 0x14ee08b8f2c883b 0x164c3be803f0831 0xe441ca8f4f08d2 0x16ac1f9841d0a76))))))) (q (q (q (q (w 0x247c48d89151c9e 0x23a448d888d064e 0x11c0578089028a 0x51630f8942807f) (w 0x4dc1b685f71821 0xab470582230782 0x7ec17d85810b2e 0x6e41c783bd07fe)) (q (w 0x10c7a041b98cb6 0x293a021c88f0152 0xe3c08b8327960e 0x196c7f081b90086) (w 0x2bc01f8089008e 0x10c0758326883b 0x196c7f081b90112 0x224023803f015e))) (q (q (w 0x3c5c4b8403f883a 0xfc3a489dd077a 0x2dfc4b840438112 0x277402187490c9a) (w 0x362a01fc089007e 0xd440d640438242 0x50c0e38370808f 0x6e616d8d81022e)) (q (w 0xfa20ecec913b9 0x3d0432b89dd063e 0x2bc2978e4f0b56 0xfc20e80891126) (w 0x12845c3431f8112 0x10c620441d8936 0x17dc5d840438242 0x9041de836b174e)))) (q (w 0x375402081068943 0x395474a81b90bee 0x52c1ca8d0106e2 0x10c25081430722) (w 0x386c59483e70a96 0x2bc295852f0cae 0x20c03f0482 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,33069976172687890742095584226902422332824149508110),(2,297137347494770285183347638311),(4,14794586003383372562438),(5,1026919682631073927),(7,9664774160),(11,1753174),(28,65289410570967669760229511),(31,623995230677444889146438566082),(32,41875611049898356226086576867369246895),(35,7121285482350571135129),(39,12215115830),(44,1067478468093370536),(66,7637843846113057095727),(68,8966113035201688485947),(70,62481017768964913116192491671568973864),(77,16309264579),(82,623995230529893451254484885678),(83,52174511276858908223245567086349860904),(84,1425454),(86,1035913680564756539),(87,623995230197816030781236592796),(91,65289816399338940839149704),(97,7896026205551489114135),(98,126458871070816),(100,8302012232500166361208),(117,8966158069546815512711),(129,15436218384),(136,129207784546474),(139,8965991421517195829382),(141,968376734893449369),(143,117570471193471488694116358),(158,138550679928935),(162,1876023),(166,343041848662278185814620495891771715387537),(172,344406135391299944708867292377756391194780),(176,126457663111246),(177,5903674260600472608903),(184,864778000343957537),(196,8855139800492855271457),(198,864776900026572833),(201,1008911879848984609),(214,7121285486749087408281),(216,12953510062),(221,126457662546017),(224,47688366808428672603897123629693132814),(225,16174727264),(226,13020487814),(227,13020520582),(228,277331515939561726010775109666),(229,1859718),(230,299613830707999702000601530415),(231,1271288134118283426971757827006145081196797986),(233,14905419600110310195234),(234,13020504198),(235,13020536966),(236,13020602502),(243,107214464712872),(245,10847144912192706764806),(255,819750800968704134),(256,1035923583082487942),(257,8486322025257252274310),(259,131956429406342),(267,109962371203209),(275,70124486732194071539032209),(283,10994736874783114616842),(284,10994736881380184383498),(289,102266259734699),(290,128654538801323),(291,128655344107691),(292,128655344124075),(293,8855401009271242760281),(295,16616688737389691836617105506075492358),(297,25942769225122153478127861994331950864809295323162),(299,73450656103665879947215002),(304,14362476560),(307,129206173704365),(310,76171182140358783877128334),(313,1059696320886729280101571313679),(319,100067437764751),(320,833262149740863630),(323,788225053955334286),(328,1040455771018895529),(330,8855477611152341917871),(333,68915671633582329186009230),(356,1080963428250927248),(361,11289920813158069854226),(366,8966135553749580988598),(367,133053122248883),(368,4908937405731013590832472214782102),(371,1044962121572802695),(372,138554774429874),(374,1445681871819456526),(375,114859759342597481028821024),(377,517249969341432039186687935647780430217282),(378,123615100291544634567647238),(381,1040455773166362759),(382,1094503917570736158),(390,37781330205429361757511722),(393,1292559484488859662),(396,1008924526917378182),(399,623995230197816030781236592826),(403,131956429406390),(410,105563317280823),(413,37783396411922745173442592),(418,1581239),(420,864778000075071521),(421,7084337941660029427745),(436,56524034363536096271450254),(446,8634008573885799587975),(447,1035941176207614049),(448,11585118260681968443421),(452,2515266397298923014271456770277404),(464,443220316574990212290379595807),(465,76472675437228434505547921),(467,8670987649120252543110),(476,11806479192865420779552),(477,1008925627301560472),(478,106665245892742),(479,1135039063264870534),(481,1097795),(490,14794739153262386675778),(501,12027736550504451858438),(507,1040432130981044275),(512,963883583378350214),(513,1080987070502649946),(514,1008927827197239452),(519,1094502817254269129),(522,6494033124652764766344),(526,69521389057112788866498754),(529,15052948530999511834634),(534,119860593524939),(535,1053962723422486682),(536,128657491853515),(537,128657491869899),(539,1085496716705767594),(540,1022604971449958754996294475818),(541,264946977058585738679398121486),(542,264946977058585738679398146062),(543,307042076882487431396084695084),(545,927843787484307514),(548,1040428282691068039),(552,12987034802380415344672),(554,13893132430),(557,11806479223652350337056),(567,73450729886136376067539078),(570,117269494144196338226946082),(571,37781330205425513064038426),(572,1094498968896454834),(573,8043645193034236928064),(578,119861130461395),(579,133055538430163),(580,601709892007965830849303593134),(582,1094504467595583690),(583,12765583798204147130397),(584,1094507216374349958),(585,87421443301430),(590,1032515441575152628765896966170),(593,14508844018487257410519054),(594,15436824666),(596,14832607381),(604,128658296979562),(612,126458199769116),(613,86742825904327642453377050),(614,932345739992227975),(616,8670987648569691291822),(621,8412692696941886718105),(625,8412728726838417309849),(626,32342344752912628957028366),(660,9335079445721964413122),(662,990912328437964954),(665,68626507051319342068935786182552019023),(670,1094495120471548054),(682,194621209362531),(683,1040455772629491847),(685,68613440138143526198296711),(686,16242229475),(687,16242262243),(688,12987516734269788192800),(689,297137347494716228791800496162),(697,1621361843598065703),(699,1032515439619671655611281924127),(701,1080990919330308294),(708,9298253512116161364118),(710,1040438178363072657),(714,8892393619497323724968),(715,131957033337000),(717,8929264565456209100886),(720,73450914551752541345202310),(725,8412728729037172129949),(727,138553901154425),(733,29231426707906249435325580566021436396928479019040),(734,309519165923766794971609792538),(735,710651029405472784137509625887),(737,2434136767347830231678982132613144),(738,13429788193594314162220),(739,131955221250145),(742,626468692683038006252437831874),(743,8855477611151066710158),(744,1058458625931436205),(746,1135039063399415980),(747,1080994218401956011),(748,1135039063399170220),(750,411078048925814595148352666896638757109794),(751,1288112508703596570),(754,1135036313881682090),(758,36272091640008665855344691),(760,1008889889078911009),(761,68916704736828746720600217),(764,64985666478548018056929313),(767,8966135550450710536373),(770,8892109854235006476430),(773,113811198828678),(775,13724918087124272185396),(776,13893181639),(779,15033966688),(790,14905509706191610757174),(792,16913318012),(796,1982678),(802,8523269561548874842287),(815,14351864145614343323654),(816,113813010768017),(817,14499438098204019736582),(818,14315123789751604543522),(819,14942159955973048975366),(820,15089733908562725388294),(821,15089887040847405711394),(822,3481969),(823,3514655),(824,3547451),(825,534855082268526168386226962446),(826,601708380297284471357550477462),(830,3514649),(831,3547417),(833,3416349),(834,3514653),(835,777458686794466667999950790679),(836,3383583),(840,36269877760486248263516184),(841,3547423),(842,14499591230488700059682),(843,14647165183078376472610),(844,14020088509750865256508),(845,1040455771153162409),(846,14757935753601934344246),(847,133606032556210),(848,3186983),(851,3350823),(852,3186987),(853,2150183021712667094620374800023562),(855,9335147005214604058805),(856,11843057419692470886414),(858,13577348635934797013040),(859,3481903),(861,3547439),(862,3186995),(864,103916131229862),(866,3383611),(867,2744635),(870,3121467),(871,1040445326933483655),(872,10604298270),(878,3547457),(879,3187043),(880,86441553765684210439553055),(881,896306371543924372040243961903),(882,1058448728514674830),(883,3318105),(884,14942313105852063088706),(885,15052993570294320398402),(888,3383631),(890,3481935),(892,282280555275775397087943393298),(893,8486367051903113371681),(894,32340979549718945017839630),(895,15436136550),(896,8855491084563197567006),(897,2842911),(899,3514715),(901,16241442930),(904,824242854582861910),(905,3514721),(906,16107225200),(908,10470080540),(909,1097848),(911,127007485730951),(912,1035937327380496551),(913,1008911880251637793),(916,2974017),(917,2973999),(918,356564513825135201233100308512),(922,1085463728604979342),(924,1097843),(925,1982551),(927,32342381650910976496189482),(929,1135026960918650973),(930,112736502093620529255030818),(931,1040449725516931207),(932,15705358563),(933,123159664853081),(934,8634008573885262643345),(935,3449209),(936,113812742267015),(937,8523377663334973759667),(938,13356253351),(940,3416445),(941,102266997989527),(943,6973711533059362496566),(945,3383659),(949,15436283928),(950,86441553801713007995387935),(960,1753209),(969,1040438178900009119),(970,10201645080),(971,114856845238965178563526716),(981,824246703410520199),(990,13023964301730452537376),(991,123157517049935),(998,1753203),(1009,824256598411174023),(1010,1053962174002225353),(1017,133055269552158),(1028,571985426794724513149929889846),(1029,623995230898868873924032831688),(1031,12214911030),(1033,12483346490),(1034,12885999680),(1035,1026919683100868776),(1036,11806208973589243494429),(1038,13825523790),(1039,14206428078128464511811598),(1040,117659825176744),(1042,14630830170),(1043,15033483360),(1046,11806208973589042167833),(1048,1053945129088696474),(1049,594245071879327059109264850984),(1050,8634116677871190270156),(1052,109412398870107956041179215),(1054,133605831188693),(1055,1135006073687965820),(1057,972895731106570441),(1060,96768164479022),(1061,122105197422654854925770786),(1062,19647258389718843613388814),(1063,824246703410585742),(1064,131957033476273),(1065,2434178864865468816020628893401122),(1066,8966140052949014200470),(1067,73451099037217024275710150),(1068,73450877590710949338775753),(1069,103916332564659),(1071,14161338519),(1072,824242854582861854),(1078,15436791990),(1093,968374535937319057),(1098,128657693171867),(1130,133605831123122),(1139,14362984526),(1144,126458468417626),(1150,14631485530),(1151,29319845736439718850330655),(1152,2398346971400487747601),(1154,1080962878159519856),(1158,8670811983992216232071),(1159,15705358442),(1180,9298212975316300472413),(1188,8412683683695116361863),(1189,1139523968308092992),(1190,1982694),(1202,1094495120471548102),(1204,1080969473349263407),(1205,113257751650401),(1206,123159127720049),(1207,131956429406328),(1208,1884342),(1209,2629919),(1210,1445673074652561430),(1211,1040450275608289430),(1212,105565532897453),(1213,1292568831210160160),(1214,1080987066072694873),(1215,10551947470165694996502),(1216,708167595791306944670606041110),(1217,113813010899089),(1218,15436873824),(1219,126454038732824),(1220,1292568830941724704),(1221,102816485294234),(1222,8264979067335235330075),(1223,1026942225639629000),(1224,34154552733070276633559054),(1225,3383599),(1226,16108011632),(1227,2892063),(1228,1040450275608486038),(1230,15436333086),(1231,70730683775565250262589585),(1232,1080990364070625377),(1233,100615381368918),(1234,16309330098),(1235,41875144472763757057525538908229812372),(1236,13893165238),(1237,126458870571104),(1238,19647258394225192691089440),(1239,113811198697502),(1240,1059731987518848873676346228762),(1241,127008023109834),(1242,8855477612254001168582),(1243,15704965226),(1244,1094495670428688586),(1245,1040455772629557383),(1246,34156139382775536758947882),(1247,129206509478030),(1248,118211392708743),(1249,1139544311555875029),(1250,79172891189345),(1251,123154966970481),(1253,34156139369243293977493518),(1254,113812742398087),(1255,1094478076094898346),(1256,11806425149669892284448),(1257,8855419025868775497821),(1258,11142045110595588571147),(1260,792347517355601883927392223264),(1261,8670739917045080899614),(1262,15436562490),(1263,133606435217495),(1264,16107880560),(1265,15034138720),(1266,12885614656),(1267,15436611648),(1268,1040450275608043655),(1269,15436791929),(1270,1884374),(1271,10551947470165694996494),(1272,86441775180659589822799886),(1273,960678044181140015910979174434),(1274,819754099772031030),(1275,1491031),(1276,1753270),(1277,133605831155925),(1278,11142315338119512449038),(1279,7121262966551994310710),(1280,1044962120431952007),(1281,13020586118),(1282,1013406134097330321),(1283,1008906376451637281),(1284,282280554095039643588122443794),(1285,968374535870169230),(1286,1094498968695120022),(1287,11806479192865622130736),(1288,8634098661821265535126),(1289,1094495120403849351),(1290,13577348635934796931113),(1291,102266998014131),(1292,118208171532312),(1293,10551974489564368805902),(1294,1053944579131490446),(1295,41874454781691947221414047594290995232),(1296,4516311994377647635237340834997019526157156358),(1297,106115153797167),(1298,1044962122311065775),(1299,1445673074652528654),(1300,19647258394216945615552526),(1301,37783211944482009621430304),(1302,1139513522008596634),(1303,968361891486441614),(1305,16912531580),(1306,55314591967526261657600136),(1307,932341341542989959),(1308,1089984369185931361),(1309,3383643),(1311,972895730904776839),(1312,3416379),(1313,2580767),(1314,707150362641645626),(1316,14765744323),(1317,1884389),(1318,16913186940),(1319,13825917006),(1321,138550679928919),(1322,1040432131183337622),(1324,123707272953910),(1325,14315123807345938333762),(1326,14362820666),(1327,14362591262),(1328,123709622239385),(1329,12215107614),(1330,29319845722916825407553568),(1331,118209782136966),(1333,8670811988390934077609),(1334,14430003350),(1335,1062978718233223343),(1336,16241918016),(1337,12886392896),(1338,15033876576),(1339,1094504467595583658),(1340,19647258394225192422604814),(1342,2892111),(1343,3416411),(1344,127008023109774),(1345,2744607),(1346,1085494517078286505),(1347,1876182),(1348,1044962120432017583),(1349,1040432130981970062),(1350,1134992872366907451),(1351,972895730502393991),(1352,1058452577610760367),(1353,15503745190),(1354,19647110820264355939139598),(1355,1094503917571219669),(1356,1094502817254269082),(1357,66196252509633430609363084),(1358,16309330130),(1359,14508844000472858901004302),(1360,126454307168284),(1361,1135030266030686301),(1362,127007485706375),(1363,94905289007684416478355482),(1364,11806208971939372072977),(1365,19647110820272602746191886),(1366,118211392684167),(1367,113812742463623),(1368,118211392954503),(1369,716158662750707862),(1371,1695939),(1372,37783211921949166198521888),(1374,7969898772231695442056),(1375,8892389092256384262289),(1376,972895730301067417),(1377,113809588076679),(1378,102816753819802),(1379,1445688469694595098),(1380,19647258443769736931311642),(1381,1094477526070509718),(1382,2028404384168011861222355525255174),(1383,2170465435547780508135207559380998),(1384,1134993975368638494),(1385,11142315338119445266446),(1386,19647258394225192691040270),(1387,113811198918791),(1388,100616656593031),(1389,14698438810),(1390,7600878300365559554063),(1391,10551893420373096783894),(1392,1445688469694529562),(1393,837765196256469035),(1394,13355924648406880313355),(1395,990912328639144095),(1396,932333094467453063),(1397,100065759207481),(1398,1058466322848465038),(1400,1139543212648317098),(1401,945838393240854617),(1402,1080987066475610142),(1403,107215269077047),(1404,3481963),(1405,32644945066126123295170586),(1406,842269349196808334),(1407,96218677321870),(1408,86441406191725022686732313),(1409,3416427),(1410,113810124955694),(1412,14020088508102268911676),(1413,1013428127551529110),(1414,1080969468987310097),(1415,1094495120404332698),(1416,1013429223841546390),(1418,1058469622188712090),(1419,68917073748282960992985282),(1420,1058469622188753101),(1421,7084252354570109820987),(1422,118211594215559),(1423,8412710711340798935190),(1424,864778549226750016),(1426,864770300876283968),(1427,118211594494102),(1428,8412728726839155589314),(1429,968389382498336903),(1430,100616455241779),(1431,105565532823704),(1432,1044962121035997319),(1433,8412728729038447247554),(1434,1013431422864801934),(1435,1026919682631073959),(1436,113812541137055),(1437,8486326530506415587462),(1438,1094477526070542490),(1439,8412683683694915035271),(1440,23879015370781403396653070),(1441,1094498968963555482),(1442,129207314800838),(1443,1013430326775750810),(1444,824254950418817166),(1445,1292586425544015904),(1446,120410617782426),(1447,10551929440923711389721),(1448,1094498968359362743),(1450,309504657042854804172140847118),(1451,8634067138824709456076),(1452,11806479192865420607517),(1453,13356005721448725102666),(1454,9298140900131283918875),(1455,1135040709310996614),(1456,32342381650910976496230442),(1457,1026919682631098536),(1458,10551803340134145040406),(1459,60452784991338113027678348),(1460,1040449725517127830),(1461,104576695564622343550132250),(1463,7637843854910693818512),(1465,29319845736440270149648410),(1466,900821639964467334),(1467,1139539913509396685),(1468,856725237389638869256136818714),(1469,932332544308986001),(1471,1099011914909311159),(1472,119861331779735),(1473,133055538471123),(1474,1044962121573015718),(1476,1085494518957400233),(1477,12987052816778924392473),(1478,8523368657784717983878),(1480,1053962173465329862),(1481,55616491349509745386070151),(1482,10551893412126692425745),(1483,29319845736440270149992480),(1485,113812742332551),(1486,8855301948225745174700),(1487,1139544311555596466),(1488,864777998867111969),(1489,4612122915974116999197),(1490,94904624852840169098043423),(1491,118761685926023),(1492,13893189767),(1493,1013430876934185105),(1494,127008761307271),(1495,1094478076094881962),(1496,8670987648019868377263),(1499,1135040711928479954),(1500,76171292811814382176207058),(1501,819734304602726454),(1502,824256049930616982),(1503,968375087236645023),(1504,12765561280205473407007),(1505,67707778953249512037597367),(1506,8892357563211104788625),(1507,927841586380546102),(1508,136128068075627420567365118791552516448262),(1509,15369650290),(1510,23878683284360327426474001),(1511,1085496717980950733),(1512,2398328957001978265617),(1513,4612172457219889520669),(1517,124806851977367),(1518,1040450275608510671),(1519,131949449191503),(1520,123617277192009961460531234),(1522,104576695564619044209549341),(1523,127008962429102),(1524,819742553087795254),(1525,309519165923766794971811274812),(1526,8412701696994047139994),(1528,309519165923762277076787503121),(1529,1292568831210225696),(1530,9298240006267967611082),(1531,76171292834334579537576138),(1532,1035951072483721249),(1533,106664440488106),(1534,9298140877039728304144),(1535,968361891486376071),(1536,1013409977018531857),(1537,1013428124329910414),(1538,932345738918355079),(1539,1878069771875745852),(1540,120960976511003),(1541,118207567044691),(1542,12765709898993713274909),(1543,544757697290793403921059741836),(1544,118211594018951),(1545,9298140884736309698590),(1546,29319845722916825407553565),(1547,1008911880251736097),(1548,972895731106177177),(1549,9335079443521531822237),(1550,11806353092076122865689),(1551,8929264583050610270409),(1552,792357796324418850233786949664),(1553,1013428126947156118),(1555,824258249557745814),(1556,1040455773166428295),(1557,7564079388915934544008),(1558,76171292807286590339997865),(1559,123314123386407213708361757),(1561,1099011915513651410),(1562,1040455772226904199),(1563,127008761258150),(1565,138554908508349),(1566,1040450275608019079),(1567,1089973926376063130),(1569,7342524800849396482188),(1570,1414228699687387195),(1571,309517351944682983435171766286),(1573,9298240006265349996719),(1574,1013430876867133593),(1576,1094477526137757862),(1577,534854176828936409132123234440),(1578,932345188155777078),(1579,68916926165314924583600285),(1580,8412710713539151020189),(1581,1040450275608092807),(1582,972895730300870791),(1584,27808651491859996669722653),(1585,1089973376687325334),(1586,8929264565456209174663),(1587,1085496717980852429),(1588,8670987648569557074094),(1589,1040450275608289415),(1590,4929207435329698817189611755372738),(1591,11806479192865622130720),(1592,11806479192865622065184),(1593,8929070911221921120426),(1594,65288746528717261354746001),(1595,8966176069101918019757),(1597,1094478076094898330),(1598,53199119357155448965939336),(1599,73450729886136926427529384),(1600,124808999657623),(1601,129206509478086),(1602,1040428282691272873),(1603,1044962122311327951),(1604,869296444452053046),(1605,1040451924875927757),(1606,8043708243427744768027),(1607,1058470170803519662),(1608,118761685901447),(1609,113809185431598),(1610,1080987068085690422),(1611,777497073694638756173210673178),(1612,1080977172481187894),(1613,8929264587446643253417),(1614,127007486197961),(1615,1058472920723677391),(1616,10551947455322220896270),(1617,14020088512500852293692),(1620,282280554205729115229634494482),(1622,113809185431582),(1623,15436529779),(1624,139098825031710),(1625,711654512695975969),(1627,1058448728716075162),(1628,968387732895309959),(1629,1094503917571096746),(1630,8412701705241055789210),(1631,972895730301157543),(1634,19647258443765338347929626),(1635,19647221500734295821754394),(1636,9298023808193931870364),(1637,8929206034601757237383),(1638,64987400576084184753356934),(1639,6491118844266153468700924303376398),(1640,1094498968359354550),(1641,12215091228),(1642,8486470663288824971407),(1643,8486470663288824971398),(1645,1094498968963571890),(1646,1094498968963571893),(1647,1040432681274695830),(1648,873798944500736151),(1649,106664373108870),(1650,8523413684433464967302),(1651,11806208973588706598929),(1652,8929206034605582499975),(1653,127007485845639),(1654,15571148995),(1655,32644945066125572801159182),(1656,1040450824424702118),(1657,1040455773166624934),(1659,69823804979453883109982342),(1660,15436136569),(1661,125908511481958),(1662,1630414672719790122),(1663,128107534688406),(1666,127008760782983),(1667,1040450275608436886),(1668,1884294),(1669,96718677547955175890878481),(1670,1914091971288039472),(1671,1134980779886747739),(1672,6383294111765278867592),(1673,8117553796211801309340),(1674,1040450824827379878),(1675,100615380688935),(1676,927847083938684992),(1677,1080987069697228864),(1678,927828394320977935),(1679,1008911877231206464),(1682,8264843975289668640829),(1683,7563957791726800871560),(1684,87421443252359),(1685,1008893185533534238),(1686,1080987069696950302),(1687,125907906732129),(1688,842261101920100502),(1689,1080987069697146934),(1691,7600896314770914394139),(1692,12987070831177165439005),(1693,1085496717980573866),(1695,824246153520562329),(1696,7600923336362504347663),(1697,1089970077414260850),(1698,133057081213042),(1699,837768498281513018),(1700,986391134678106271),(1701,788217906391597191),(1704,6493961063209630810252),(1705,131950388715599),(1706,837748702038319162),(1707,1008919578711826490),(1708,873801143859667117),(1709,56523923687580202316316702),(1710,133055739748507),(1711,810742502202261534),(1712,864790096045736000),(1713,824256600088977543),(1714,1135040711928258738),(1715,864787346394046528),(1717,873797845257543823),(1718,132504036835392),(1719,8892204438074592379039),(1720,1008919579114733632),(1722,8523328107792261324935),(1723,8523413693231168536710),(1724,1094503917571063974),(1725,102816753819818),(1727,101716571013289),(1728,968374537145409671),(1729,121510666354899),(1731,837765749569536142),(1732,1139539913509134509),(1733,968370137823658119),(1735,1013397337601654926),(1736,7933045820878834753671),(1737,126458467917914),(1738,1008925627704213656),(1741,37783396411922745173434400),(1742,37783396411922195417620512),(1743,1049465171444301974),(1744,833266548525547670),(1745,8265123232005697019962),(1746,66497856833787026402918545),(1747,1085468127255675049),(1748,67706967192906584519057504),(1749,1080977173152276544),(1750,131956429406352),(1752,123158389186577),(1753,118209782210694),(1754,8707921672962785788108),(1755,5801308950768048777592174132060182),(1756,968374535870095503),(1757,8855301933929879167040),(1758,117661569777777),(1759,968383331963191431),(1760,8043618171433854951451),(1761,79172891058255),(1762,113259362320481),(1763,20771215915288153484462613428554760226),(1764,1090003060883603553),(1765,8486484144393913065499),(1766,1139513522210095274),(1767,752189109372567687),(1769,123707943944256),(1770,7969961829223346978968),(1771,1040455770549117063),(1772,8707655931444491026493),(1773,96768768532615),(1774,1085496717980590253),(1775,8855477611151603654824),(1776,1053944579802652841),(1778,65289410570967669760229521),(1779,711647912471945246),(1780,12765628834750780792858),(1781,990912328639144093),(1782,131957033476264),(1783,131957033476281),(1784,13355929156955920621615),(1785,6863008500583537827867),(1786,1094503917571219657),(1787,8523413676186255278230),(1789,132501755133982),(1790,1135040711928217778),(1792,66498483964537087903039633),(1793,1008919576833032222),(1794,7121294485151041167390),(1795,1058472916629209118),(1796,129203220455454),(1798,55617266144289887205113992),(1799,264946673867810079443064709137),(1800,8929061901823173116039),(1801,106664977424518),(1802,1135020365459718241),(1804,1035907085978312783),(1806,101167351849095),(1807,13356005721448725102634),(1808,7084252339176946802713),(1809,1080990919329906854),(1810,79172891189327),(1812,1035951067181662287),(1813,824246703410593945),(1814,8707921672960638042284),(1815,873799495061987487),(1816,7158160955549053804686),(1817,1040432681274704047),(1818,37782510941182860168790047),(1819,91277847339953085911261215),(1820,98967590600824),(1821,107214665932886),(1822,12765628834200420999194),(1823,129207314800775),(1824,927828394791534735),(1827,968375087236792473),(1828,9298253512116429856951),(1829,73450877640250543897501782),(1831,68917073748281861346967709),(1832,16241590296),(1833,1089984369185931377),(1834,124806650757288),(1835,8412557571359201657000),(1836,702640714290946076),(1837,13356375032561155268650),(1838,1089995916138832007),(1839,1099011914909573335),(1840,1094495120471548039),(1841,1012654900665982928595003260938),(1842,1085463728873414798),(1843,68915671624569631903293594),(1844,1053944579064004651),(1846,896317493198766215),(1847,1094477526137757831),(1848,68915671629080378624761991),(1849,788216805940387870),(1850,1008893183251431441),(1851,1044962121572728967),(1852,7932924197298468274200),(1853,9298240006267967250602),(1854,1040432681274720431),(1855,23878388113937700028153887),(1856,69823878640316744065187990),(1857,869298644481982494),(1858,15237573604870793191453),(1859,968375087236694151),(1860,10604142622),(1861,40380067307745012927016967075641491650),(1862,1040437628540108969),(1863,126456052301854),(1864,1040418382992457758),(1865,8523364137141049614495),(1866,8375664084311025746090),(1867,123705259687960),(1868,1080990919330291919),(1870,869295894763380881),(1871,16242032718),(1872,1008879988172398617),(1874,981870484633411611),(1875,86446239585456102966550542),(1876,309517351501898090115840081937),(1878,264946977058585753522872246294),(1880,963853886832238615),(1881,8633913996085943459883),(1882,1008905284121591904),(1883,711654509138894875),(1884,963870386016215063),(1885,58035339139943329654644769),(1886,225322920576877649162462814222),(1887,225322920576877649162462814225),(1888,8966144560948835467414),(1889,702635215658950689),(1890,11584825526706189361181),(1891,1139544311555645621),(1892,5111768930012228948697653322563778),(1893,87971601793159),(1894,11806425149670160719904),(1895,981871590654828571),(1896,8265069139324829949967),(1897,23878056036510077672480790),(1899,18943669410329915909079727572120764447),(1900,594269253716565678909459382412),(1902,16913424579),(1903,1099011913835569335),(1904,1085463728873529489),(1906,1031429878388105249),(1907,9335147005211651268781),(1908,8523413682784197525638),(1909,86441553675605619815735313),(1910,15033327712),(1911,127006680727726),(1912,1094492919233421465),(1913,122408351372412926619615298),(1914,11806461196059701379097),(1915,123315045737123898500702274),(1917,1013397337870090382),(1918,1080966171660509242),(1919,127008828219559),(1920,8966067982160903987351),(1921,123315045737123898500644930),(1922,7158165463547197464727),(1923,128658095661223),(1924,8296446400106602086429351135739938),(1925,11585361481450796834863),(1926,6973711525362110013470),(1927,8265123235304366096417),(1928,138552827887740),(1929,539769061058762446553242501160),(1930,123705662341150),(1931,9298253512116429840519),(1932,1080987068756779072),(1933,1026919682966642856),(1934,133053122068510),(1935,10551803340134145040398),(1936,330794342172799683370721218246018749218966),(1937,65289853522512868277403784),(1938,1053944575439527979),(1939,98967590600759),(1940,106115288629401),(1942,14631223386),(1943,7600896314764337471503),(1944,127006613627047),(1945,8855491099955487432747),(1946,8523418197380820164758),(1947,16912924796),(1948,10551974491763392094230),(1949,12214992912),(1950,9664618512),(1951,14497276099),(1952,12483739706),(1953,14362574876),(1954,16241524752),(1955,864774697848676383),(1956,711652310518341665),(1957,16107618416),(1958,126456052252696),(1959,981883686357368922),(1960,83568722436119),(1961,873803893108367494),(1962,711654513232846881),(1963,16242311280),(1966,837753100084912186),(1967,106393072869272050417238048),(1968,1094503917571096749),(1969,1134990677303369817),(1970,1134992876058189917),(1973,9298212957725321977899),(1974,4908937406033245095285073406222536),(1975,13577312604388730609711),(1976,16107069552),(1977,127007485730936),(1979,8043649714780571410522),(1980,127007485780103),(1981,71032804631086303169601739),(1982,131955220742241),(1983,8965959893569615552647),(1984,8966158065148769001607),(1985,8929305122594283512015),(1986,69521167673662056447795350),(1987,8634116679520659103951),(1988,131956831314032),(1989,133051376934940),(1990,1040450275608289400),(1991,1135040711928520914),(1992,8080547705979137163423),(1993,702645114417717281),(1994,8966171583096624423118),(1995,864791194214334521),(1996,1080990919330119814),(1997,114852565058373786924490781),(1998,648592017982758937),(1999,601708682971479263127449272524),(2000,13356005721448724906026),(2004,133603750527158),(2008,118761685377159),(2010,702640711069343775),(2011,12765561280206010277919),(2012,15436726350),(2014,7932964730795164049472),(2017,95662813470735),(2026,8043492070646436339745),(2030,878307482668359705),(2032,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e223844114dd 0x3b24021841d0a6d 0xc7c01f80411fc2 0x202c72784888083) (w 0x195c4b8855917ce 0x52e057803f0082 0x393c2d58a8f16bd 0x2bc0a582db05d2)) (q (w 0x3b244b840af863e 0x39520a5c03f015e 0x2b2c27481f11de2 0x174418c8c810cea) (w 0x107429b80a50882 0xfe01f8ec91fc2 0x29624d84a71dbd 0x2bc0a581b1007d))) (q (q (w 0x194c01fc31f0082 0x22243288efc8083 0x104044803f111e 0x1f1421e88b08113) (w 0x52e328803e815f 0x52e0a58041064d 0x6c63dd818b0ed1 0x6e649681831009)) (q (w 0xba643881830fcd 0x14d4325842d14dd 0xc9e4a588aa863f 0x12ac3238e4b16fd) (w 0x10760a5803f0112 0x28a2223c9731d99 0x38418c448986e6 0x11ba18cc4e90cea)))) (q (q (q (w 0x3bc4723834d0016 0xf94021831901b2 0x10420281590a72 0xfc77380a505b6) (w 0x1060a58089083a 0x34744b484a315e9 0x7c012808f0e46 0x8a40548acb173a)) (q (w 0x4dc0a080e11cde 0x45c4e781090242 0x14c41cc831f18f6 0x22477386510082) (w 0xd1401f814b083a 0x6c201fc09b0296 0x18944af40419f6a 0x186443f40438c3e))) (q (q (w 0x307a044c04310fa 0x328a04dc5ab1c9e 0x71a052c35d0d9a 0xb3456441379b02) (w 0x337c0a0c32b065a 0x86c6a1414b83f2 0x3ae406187e682b3 0x6c60168e6c8187)) (q (w 0x222444b843d0f85 0x4a456d4319911a 0xf960118cca863f 0xa644e886b11529) (w 0x101603782991cfe 0x2b2220ec3870c81 0x26a21ec3150622 0x237449f809b8a3e))))) (q (q (q (q (w 0x133c26986ea8943 0x27bc4b98c6e894f 0xa3432280a8899f 0xed476683b3065a) (w 0x2a0403f870a89a7 0x222a29ac639129a 0x10c43e8537834e 0x14d472945398c72)) (q (w 0x14d629c865712b2 0xa6429cc65712b1 0x152e32989608a77 0x2cbc72b820503d5) (w 0x199c194832b0d4a 0x9e413b804b03d2 0x2f4344899302ba 0x2f4436980b90176))) (q (q (w 0x5fc0318297076e 0x1a6c535855e840b 0xcac5978e570436 0x2a522a9c1f919be) (w 0x384385458780ba 0x81405485530b17 0x236c49f87b50682 0x25342b8895f106e)) (q (w 0x21f431c8345116a 0x81629a88030086 0x137c2a9cc3d0e15 0x2534021887d01b2) (w 0x394c29c45938c72 0x14e606c8c2307f2 0x318a2e0c1f918c5 0x1b4c4c9827903d2)))) (q (q (q (w 0x217403182971552 0x200c0bf894d0b82 0x22d43da83410a6a 0x257c021887d068a) (w 0x3d14102858b1e8a 0x14e4021887d0c72 0x10c43e8639129a 0xd1429d88b4840b)) (q (w 0x21f44a681f910ba 0x2a0447b45398086 0x2aac29dc05d00de 0x14d4401817b0a72) (w 0x22d42c987b50682 0x7a44af8639068a 0x21f44a681f910ba 0x1b0405a45398086))) (q (q (w 0x574084814f02a6 0xa342c680a88b83 0x1a2436983b713a2 0x136459480530b82) (w 0x24fc0d984a10a9e 0x5ec102894d11ba 0x1ed41a085351006 0x18e41a288b50b26)) (q (w 0x14e44af804310fa 0x341a250c65712b2 0x2e448e8b3309ba 0x237449f815f1942) (w 0x14d44018639129a 0x5ec5ac854a8b1b 0x22d41a085351006 0x257c021887d068a)))))) (q (q (q (q (q (w 0x113c23183ea8a97 0x13fc37688f70836 0x2f448e86691f06 0x163408480a10216) (w 0x1bc40ae815f1942 0x1f6c2a586d30d12 0x1cec41b88db0942 0x1ed40bd894d0ae2)) (q (w 0x22d429a88030b26 0x10c43e8639068a 0x1741f5c65712b2 0x1b94640859a8943) (w 0xa2415b8e230abe 0xfac29d80a91692 0x10c43e85390942 0x200c31c873b129a))) (q (q (w 0x22d2102c2050a6a 0x10c43e8a230532 0x1be21f5c2051256 0x1c2a250c48b095a) (w 0x3c1466f44ad954a 0x28fa29ac0a903f2 0xd1445a453981c2 0x37222a5c04310fa)) (q (w 0x19a22c6c2ab0552 0x49473345938176 0x1ed41a08a948b37 0x2e406c88030692) (w 0x8144958cdf1d26 0x257c31c854b0756 0xa0c1468a8b00ba 0x10c43e894d03f2)))) (q (q (q (w 0x200c1a48a948b83 0x21f405c80df01b2 0xeac102892b0086 0x16346a145d18a96) (w 0x1744195821b05ee 0x17414685c1065a 0x8144958a8b0506 0x21f44a681f90c72)) (q (w 0x96c0ac458d8086 0x163411d8c6282b3 0x10c43e894d03f2 0x11942f489588b83) (w 0x2a242d383f911ee 0x350c34d82230abe 0x18e4102892b0b82 0xca419582f702b2))) (q (q (w 0x10c43e894d03f2 0x21f431c858b0b1a 0xc4c0af41598086 0x163610482748627) (w 0x226a2e0c73b1215 0x162c2e045d186de 0x93a2c5c04310fa 0x28402580190412)) (q (w 0x57c0ae827904ee 0x93e17586930d76 0x1c2a2e0c33f12bd 0x2a0431c464780ea) (w 0xa5c3c4894d0c8e 0x152c0ac885d0c8f 0x152c1c18d448c97 0x151c53e844e8c9b))))) (q (q (q (q (w 0xe240f58f030aea 0x12c085804d04f6 0x1aec037811f0cce 0x19ac3498adf0142) (w 0xd642e8404d8d42 0x13400c827b0452 0xdcc326884b08ea 0x20dc46d893d0766)) (q (w 0x24ac230806f0086 0x152c1478293040a 0x1a4c56f86bb0212 0x13647b815910ba) (w 0x24f46a28f030675 0x152c102892b11b6 0xd0c05e8a208217 0x19ac34a86c30216))) (q (q (w 0x20dc46d893d1096 0xa4c2c5804310fa 0x2840ac885d051e 0x42e2a583ad065a) (w 0x134085833912bd 0x152c35d869315be 0x11840ac885d00de 0x136102892b11ee)) (q (w 0x151c4af85bb1a89 0x236c49e804d0e2e 0x56442e854b106e 0x81449588f708c2) (w 0xce4306808c809b 0x3c0c779866b0e4a 0x257c2b8865112c2 0x20dc46d893d129a)))) (q (q (q (w 0xa4c2ed82051256 0x152c0ac885d051e 0x1d3c389808d8a8e 0x118402686d70db6) (w 0x136102892b11ee 0x1a243a7870d0119 0x1bc026815d0d1a 0x23dc230815910ba)) (q (w 0x19a2026c2051256 0x9dc05080190096 0x264c56f815d04f2 0x2f82025c06f0d12) (w 0xed441b893d0b82 0x2584781854b076e 0x24ac46d893d0ca2 0x3c0c6a2408d840a))) (q (q (w 0x24f404686d30096 0x56442e883711b6 0x81449588f708c2 0x93c1db404b809a) (w 0x151c53287170dba 0x23dc037804d0096 0x24ac41b88db127a 0x56442e854b040a)) (q (w 0x174256894c8097 0x192c53283b7049e 0x24f42a387170dba 0x814495883711b6) (w 0x12c0ac885d0a96 0x24742848d44809b 0x12f43da84db084a 0x257c4d983f90682))))))) (q (q (q (q (q (q (w 0x24ac46e893f0c72 0x134025858b040a 0x25342a583b71006 0x157c21b83e6809b) (w 0x8a424c8cf31a2a 0x9e413b84bd03d2 0x24fc29d8b6907f2 0x162c0ac885d11ba)) (q (w 0x1b4c4c9894d0c72 0x191c401804b009a 0x56442e854b0096 0x162c2a9404b9006) (w 0x1cec485894d0982 0xd34113404b8096 0x36ca026c1f30b22 0x2534021887d18ca))) (q (q (w 0x66c0b3408d8096 0xcec4af410b8242 0x81449583870a32 0x33ac7a942278a96) (w 0x81449588dd1472 0x89c3ed810b0756 0x2344a6865112c2 0x162c025804310fa)) (q (w 0x158a021c6390a96 0x16342ee404b8422 0xd040f48aaa811b 0x12641f387b51a2a) (w 0x157c02e8c8309b6 0x2a045b483f91332 0x18e423288f71d32 0x24ac46e893f12be)))) (q (q (q (w 0xfac2c5854b040a 0x56442e804312b2 0xedc12783b48087 0x2740ad41598dba) (w 0x333a04ec0bb01da 0x2532108c6dd0d76 0x34a438540438086 0x65c40187b50f12)) (q (w 0x152c0218183032a 0x262021c2051256 0x14c07ac14f01ea 0x89e0cf8d30840b) (w 0x2cea127c50909d9 0x28dc50143898fc6 0x80e1208202875b 0x160a1f5c6511e31))) (q (q (w 0x1c4592443783f2 0x14ee06e8814895b 0x338a2a5c70309e5 0x35ec63945538016) (w 0x162e5758f968ac7 0x27ba2c6cf3f1181 0xd7a2a5c11d0a96 0xaac6ac45919486)) (q (w 0x1706287849c8b77 0x56a11ec23d050d 0xb6472e42878962 0xc404b44b1921a) (w 0x14bc70045d180e6 0xdc06a8a348bbb 0x18362848546806f 0x572323c1490131))))) (q (q (q (q (w 0x86c04c464b9312 0xc666d183188c9b 0x19a6483862b10f1 0xc4418bc3171555) (w 0x39fc18b8a948ceb 0x784163431780de 0xa9c5fd468d83ba 0x1bc17642a78476)) (q (w 0x572176c29913a2 0x142c27846a58d12 0x1aee0fd8a368d63 0xdaa13fc27f08b1) (w 0x13d424246cd848a 0x1740ae44f58936 0x1bb60c087e68daf 0x1baa377c9d91151))) (q (q (w 0x1ac2262c4c3098a 0xbc456646b18226 0x3b4107801304a2 0x57c07783b7013a) (w 0xa7415089f28027 0x263a04ec3b50766 0x1bae22b8459081a 0x342237cc1751031)) (q (w 0x1c52381c1f903ee 0x98c482470b83ee 0x1c9617f82831afe 0x1c2e3858acb1ead) (w 0x1cde1a3834d1209 0x1c52009c0130765 0x1d3e385873d81b6 0x3923b3c37317e5)))) (q (q (q (w 0x23646bf8ddb026e 0x1c2c18d821b0e9e 0x27823a7c737120a 0x23643a78d7b026e) (w 0xeca3a7c70b0636 0x1c941b5477992ea 0xc7418d874f0476 0x1d245a8431b8e16)) (q (w 0x90462881f910be 0xc6c7378714863b 0x1c9607087148637 0x1c2c39286231211) (w 0x76218dc31b12b2 0x1ec22c870b8042 0x1d3e7ea88a88e4b 0x11142a9870b0121))) (q (q (w 0x138c2a7470b89c6 0x116438589828f13 0x1c94048470b80f6 0x1c96220807b00b6) (w 0x154c39286110b55 0x11644c1870b0a9e 0x184615782a900f6 0x3b64048802103ad)) (q (w 0x754163470b88b2 0x1c2c03a872583ae 0x138c32b865b088a 0x16ac02d470b8c22) (w 0x116404883f104ca 0x1bba02dc0750062 0xefa377c88d0e9e 0x153c220843100b6)))))) (q (q (q (q (q (w 0x10c6329870b0cae 0xf462981d71739 0x146c599805b0d1a 0x195c2a7865b0a3e) (w 0x1844218842509c6 0x10c61bd86fc80b7 0x184432b8ba90e49 0x5d43ee405b80b6)) (q (w 0x196c02d4611916e 0x246c08e889880b7 0x1c967a388aa8e17 0x9d23a7c0df13c5) (w 0x11cc27942758532 0x1f6e03d8a808f6b 0x1c423f1c1ab1bc9 0x1bc227471181aa))) (q (q (w 0xd1c16a83249017 0xa3414c8848905f 0x21261558816906f 0x217616a8da70506) (w 0x1ea43fb817b0e49 0x2f1404943498692 0x92e12589288127 0x202a392cc130fed)) (q (w 0x22aa43ecadf1506 0x3b94491489b9a4a 0x22d62338260915f 0x303246ccab71179) (w 0x28ec344810f050e 0x18743698805050f 0x125e24b885291b7 0x4c420e82ef051e)))) (q (q (q (w 0x191434087570152 0x20ec470810f050e 0x18ac402887f1282 0xcb4287861d0c46) (w 0xe1c1da820d051a 0x96424b464596b2 0x4c420e82ef0c86 0xa1c34087570266)) (q (w 0x20ac3fe8931021e 0x2d641da820d0c8a 0x18743138623070e 0x187446d88b70a1e) (w 0x4740e0815c8267 0x31dc3a484788383 0xb6c25584c9072a 0x35456542598e76))) (q (q (w 0x45c73781fd06aa 0x9643ee88e1072a 0x1cec09984eb0c3a 0x12a12cc1db03c2) (w 0x21fa025c5e10812 0x96630e862b04b2 0x1b4c0848689169d 0xedc4028ac50f6e)) (q (w 0xcb414d8347051a 0x1d240fc8c510512 0xb6c23c42878ad2 0x1b940fb81ca8537) (w 0xa1e39d861d050e 0x1f72204c9df0e75 0x10760f98b630722 0x125e39d82db1061))))) (q (q (q (q (w 0x2e41d989751009 0x13266288acb065a 0xdcc24b81091dfe 0xa1c20486cd0e92) (w 0x1cec16d861d00ba 0x189c77f894e850f 0x12ac39d829b0c3a 0xa346ed82448813)) (q (w 0x2a544e785590396 0x2e41b98805129e 0x314456584c9065a 0x187431381090812) (w 0x12ac39d829b050e 0xecc51388048813 0x3144565832d0172 0x8545628b62892f))) (q (q (w 0x207c20e87fc8993 0xc9418e80b90152 0x8a424b81e90992 0x102463d8b3d06e6) (w 0xb6c14d8569050e 0x1cec255825913ee 0x4cc275861d0c4e 0x4ce30e889d13ca)) (q (w 0x9660418b391c61 0x80610087211399 0xd747db85ef0d31 0x1a2c5208a7f0eb2) (w 0xa1e28489ef023a 0xc7647380eb1f71 0x1026016802b1595 0x8060f881f70401)))) (q (q (q (w 0xcaa20ec4090ea1 0x3e0416d841d0402 0x10760128f7e8403 0x1a7a100c2010639) (w 0x2cf412e84c91caa 0xc7617f821505b6 0xb6c2fd86491c91 0x2d441e881c4892f)) (q (w 0x132616d832b0396 0x71c0e583d116a1 0x3c02322c9cf0bdf 0x19140e58b51092e) (w 0x31ea100c2010992 0xb6c192832b063a 0x125e2638546863b 0x162263c07f02d9))) (q (q (w 0x3cd43a440598ada 0xf02264ccdb0906 0x1dca340c2bf06a2 0x1043e287eb02e6) (w 0x1a6606a886082e7 0x34ea064c4d90191 0x6d4340469f847e 0x136161804c836b)) (q (w 0x32fa2eec1b30bb9 0xf744a446819e7e 0x16e0db805a8d9b 0x17e20dbc1571b6d) (w 0x79c2a945f982de 0x1aae0df86aa8aa7 0x2da2102c1ab0409 0xf8436647219e42)))))))) (q (q (q (q (q (q (q (w 0x1c861fc87208d9b 0xa170c41305c1 0x137c7304003823a 0xa5c4bd815c8827) (w 0x88c2c0473b80c6 0x1ff60918ab28ea3 0x3952415c1231d95 0x2aba1cbc3970726)) (q (w 0xffc0e5485387fa 0x15ea430c483097e 0x2a0246dcc5b07fe 0x2a0246eccf71a0a) (w 0x44c3e848f780ba 0x3c7c0868590920b 0x24260338786920f 0xc7c56d81431491))) (q (q (w 0x229423d80ae8287 0x2012057c8a91156 0x27c223dc7f71716 0x5422dfc37b0b7e) (w 0x3b5c44f490b934e 0x23ec40389571242 0x1e6c1a0889c921b 0x23a408e8888923b)) (q (w 0x47471e492b8fe2 0x3a9c6e0815c927b 0x25261098bbc927f 0x25424a5c41f0a95) (w 0xd043d4413d827a 0x6e60dc88b6929f 0x5624abc465149d 0x1bc05e815d1792)))) (q (q (q (w 0x1c5c1c18693036e 0x3d74284860d0676 0x204444288910f36 0x31424acc88d1112) (w 0x25860f68a6b0436 0x112a4b3ced10fed 0x142447d497580a6 0x1b741db8a7292f7)) (q (w 0xe1c44f49838e2e 0x5424c4ca8d0f86 0x25ec4744151825e 0x2126158884892f7) (w 0x280c0fb8c110511 0x17f416b865d1092 0x17d432b8a9d1dba 0x1df22fac651068a))) (q (q (w 0x14c0a9477d852e 0x66c3d5499b8356 0x27265018e7c934f 0x1662d680590b65) (w 0x1dfa2d6c2990151 0x6343e888ab0316 0x280c0e586008317 0x151a0c6c483174e)) (q (w 0x140c3cb49cd9dee 0x1e5e2418a9909fa 0x1e50480070d55 0x1aae3c883411009) (w 0xcb41928e4701be 0x276606f8e7893af 0x273a129c40704a5 0x39bc2374407848a))))) (q (q (q (q (w 0xaa41578d5e93bf 0x17462e886d093e7 0x25a510ce830369 0x5bc4f9803b1ce6) (w 0xd241c78f549447 0x7bc7474a278fee 0x298a0f6cf0d03da 0x297c3f78a31826e)) (q (w 0x27cc0f6828306c6 0x289c32d81710722 0x267422486d083db 0xb5416c8f1c944f) (w 0x289e51389f305ab 0x1fce78e8d810fe5 0x289c1b58a3114bd 0xdaa0f6c1ed0fde))) (q (q (w 0xd3c6ad4a2785aa 0xe346af4a318782 0xacc5108a310716 0x153c26f8a5e871b) (w 0x17440f64a218a06 0x77451145d182de 0x1ad41d84a2383da 0x1d843ae86dd0cda)) (q (w 0xec451086428763 0x201c1c687eb100a 0x201c1c388010e02 0x289a35ac38d0fd6) (w 0xd5c13886b513b6 0x27cc15b828d0ca6 0x9f43608a628d6b 0x1d240fd828a8d83)))) (q (q (q (w 0x200c36885fb00e6 0x20141d8863f15a2 0xe343f586c1100e 0xbe41b98801051a) (w 0xe4c4038701060e 0x201217cc2b713e6 0x1ad417c83939c12 0xe343dd8c170ba2)) (q (w 0x39ea17cc16f03da 0x27cc1b586d10962 0x9c44ed8a91056e 0x298a1c6c3570fde) (w 0x7b416a86d11ac6 0x16ec739826c8963 0x357c11d805104de 0x1fbc0b784b113e6))) (q (q (w 0xbe45118f0d071a 0xc2430987f284df 0xc241a38a628613 0x3c3405886d105aa) (w 0xc260188c7c85ab 0x27cc6af86d100e6 0x288c17c826f05aa 0x21320f6c16f03da)) (q (w 0x2a43b487230462 0x1fac02e89af195a 0x2c2c2d5854e84df 0x6443c889d909be) (w 0x9bc56a816f0082 0x2a43b48231052e 0x1fec02e89af195a 0x2672020c3ab0fde)))))) (q (q (q (q (q (w 0x2624020426f85fa 0xd1410087eb0fd2 0x9bc53187ff089a 0x2ccc01f85ab0a52) (w 0x2672020c7fb0fde 0x137442c42d59502 0xb54137804107ba 0x13747cf899c8083)) (q (w 0xfc599851d0a36 0x297c3f787fb0082 0x9be74488030083 0xb56082830101fd) (w 0x43e0878eb70f85 0x14c43e987c90a51 0x3a94087888c85f3 0x1f2c1bc88a4821f))) (q (q (w 0xc0611888f285fb 0xe36432817f0edd 0x2382258cdf310dd 0x2e244f645298c3a) (w 0x1d44628453193f2 0x32445c641f383e6 0x9a412f89ce8b77 0xecc129854684bf)) (q (w 0x1a0c369870d076a 0x9a61bc868b0d12 0xfa2e8c6531259 0x65c3c546b5961e) (w 0x195c39146c1925a 0x91c03e84908e03 0x1d466b782830512 0xb5c6b58e3114a9)))) (q (q (q (w 0x35bc3a882b11042 0x5c30e88e10c72 0x1d464f689f903f2 0x23844f68f310655) (w 0x1d7600b861d13f2 0xd1447080db1ea5 0x1f2600b861d13f2 0x20643f9c32d0f25)) (q (w 0x29744f68f43030e 0x27e41a288b711c2 0x73a401c0170c3a 0x269c1968261052e) (w 0xdec401871b0f26 0x15c4185865112c6 0x22dc47088df0bd6 0x2a44f6883b068a))) (q (q (w 0x1b4c31c89f912aa 0x1d7416683610d8a 0x1d4473481090f92 0x200e52e80170c3a) (w 0x2ba43a18de911cd 0x66447e871b13c6 0x194408487fd0cae 0x34a40c58a1e909b)) (q (w 0x213445b871b0cae 0x1c1c32888030f6e 0x1d7416683610d96 0xd144aa8e690f92) (w 0x5c30e8a5d0212 0x1d463a880a913f2 0x363c130846713c5 0xff41aa88e71a52))))) (q (q (q (q (w 0x3414195858305ae 0x12443c980db03fa 0x27b43a885590a62 0x187447083450c72) (w 0x388a3a8c9f9002e 0x27e43a887930d36 0x37dc711469b93da 0x1d460fe85830056)) (q (w 0x18e42ac871b13f2 0x1b1c1b0475d93da 0x106c05482291016 0x205c02c8ddd1a76) (w 0x120446a85ff059a 0x1d742988bcf07ce 0x239c34d8a5f025e 0xfa420483fd14ba))) (q (q (w 0x1c6c0fe8c370b06 0x18e44f689f90ab2 0xd864708109150e 0x12061bc8ae10df1) (w 0x30da298c6530f7d 0x15641f98df50d02 0x22dc19a8c1c8bff 0x8c418643358f6e)) (q (w 0x1b1e0c387d08d37 0x279a37cc619116d 0x1d7601280271af2 0xe2c5d74793902a) (w 0x1e1c0bf88008717 0xe343f347bf9166 0x2a5c6fa83e6871b 0x200e18281528f93)))) (q (q (q (w 0xd14453834513c9 0x5bc6028348909b 0x4742794859868a 0x131e06d84c6935f) (w 0x18e14b806302b1 0x18e24ecc49901fd 0x1c8a4edc44d0402 0x27ce1a2816f180a)) (q (w 0x395a50fc0231585 0x15ac194832b0446 0x1edc0bd88049443 0x30f43908ce89447) (w 0x289e4dd81fd1902 0x28c6637897312fd 0x376251ac3fb1735 0x28e61db83b3051a))) (q (q (w 0xfec59f8c2b1971 0x1eac457803100ea 0x383251ec16f068a 0xfc42734a3f868e) (w 0xdc63a802f0166 0x28fc688800b03e2 0x28f46028c17115e 0x5bc4f980750062)) (q (w 0x276201bc0d5068a 0x38459543f1893e 0xde01b885889cf 0x1f4a42cc8d9038d) (w 0x1f4e45687fb02ea 0x18443fdc6190085 0x32444d148af868a 0x1f4c59988af007e))))))) (q (q (q (q (q (q (w 0x364536854f0956 0x305c0b7817109be 0x104405b47d3868a 0x153c25d849b0fa6) (w 0x5bc06c8c2309be 0x10461a28171182e 0x15f2308c61d0c21 0x341414487d38bce)) (q (w 0x3e3c5d348af83f6 0x27ce0fe8cd293b3 0x27cc2c183ff1e85 0x27ce3ee8aa10e32) (w 0x28f668281fb0b9d 0x88e2be82231c45 0x89620b82250b2d 0x32043a381fd10a9))) (q (q (w 0x1f7430d8f430faa 0x105e669871913e6 0x31ba3eacaa316e5 0xda40b64855958e) (w 0x3e2a1b4c07d03ee 0xd0a20bc7dd082e 0x199c3618619017a 0xb940e986951412)) (q (w 0x27443f43438146 0x2034439837b0cbe 0x2a044b8409d90ce 0x2740638695802e) (w 0x1b1443586d3013b 0xd7402e806500c2 0xdec11a834316aa 0xa84433880d10e6)))) (q (q (q (w 0x18404e429d853a 0x574435805d00be 0x1b1433786d3172a 0xdec14e835f0d96) (w 0xb4c31180cc80bf 0x198c19e86bf0cee 0x28c17283430cce 0x1b140ae835d00c2)) (q (w 0x1b4c11a822f0d12 0xdec02f83b508ee 0x17e433880d10e6 0x27dc00b8aad1999) (w 0xd7c435805d0452 0x1a243628b9502ba 0xdec39d80a90da6 0x18402f83b280c3))) (q (q (w 0x17ac044405f86f6 0x7ec608828480c3 0x13cc4378483101e 0x25c4319863f0b3a) (w 0xb4c055887f13f2 0x199435e80610086 0x8bc172828d0542 0xd7463883b30452)) (q (w 0x29fc3ac86d306be 0x56c34586891482 0x2a4439880d00be 0x56a02fc37b0e76) (w 0xdec02f84cb087a 0x22606e871a80bf 0x3b04430812705b9 0x10c4b889430112))))) (q (q (q (q (w 0xc2c31580170c4a 0x13a462d409d8c3e 0x339425b8cd08157 0x187c682871a845f) (w 0x25c431280430ab2 0x66405542358616 0x4b42ff871b033e 0x11fc044816b02da)) (q (w 0x8d404e861f19a2 0x189402189710ab2 0x2ae185862b002e 0x18ac00b861f0111) (w 0x29d423987d4850b 0x13042a684bf0ca2 0x48462d83ff11b6 0x5b40b781090e36))) (q (q (w 0x8d4055828502d6 0x18ac00b861f0ab2 0x3cb44b886250086 0x29d2055c30b013a) (w 0x334c2a68f371a72 0x5bc18581210ca2 0xde419a42358982 0x1e2c0d281a1116e)) (q (w 0x1ac438486dd08ce 0x187c0558955083e 0x686185809d1e5a 0x5aa0d2c5b717a5) (w 0x5c30f829d8112 0x1ef47af42a18c56 0x6640cd88b70b16 0x23e40d087dd033a)))) (q (q (q (w 0x2a040b7861f0616 0x19443a182a11e6e 0xc2c315801712e2 0x1a520ccc61f013a) (w 0x8d20cec30b0c56 0x37a462d8a3b0e1a 0xa140b681090e36 0x66444e819d11f2)) (q (w 0x255404e8f2d0e86 0x25c4328861f0156 0xa84185862b002e 0x3cda0ccc30b0386) (w 0x1e2c5f8819d8ca6 0x69c45b858b19a6 0x5c0d48c03033e 0xc2c04e8f2d0c56))) (q (q (w 0x6644ad80ab12aa 0x2a044b541a18c3e 0x256c4b8862b002e 0x68453a861f0332) (w 0x18ac00b829d0616 0x1fc38d41998c3e 0x68429888f88343 0x6a6185861f0332)) (q (w 0xc2c0d486511e95 0x65c3a18b968353 0x196432b88b714ea 0x1c423984c10f16) (w 0x23e420f8c1118b6 0x18ac00b81990342 0x3cb430f80ab12aa 0xc2c4b881a9013a)))))) (q (q (q (q (q (w 0x1c6a04ec61f0e36 0x2ae30f819900e2 0x23e404e895b1c4a 0x187c40281990342) (w 0x2ca428185608333 0x1c4c7968b4d09fa 0x17c36d8109023a 0xc2c315801718e2)) (q (w 0x130430f894311c2 0x194479b41a182fe 0x1e2c45b81a10353 0x201418582b7056a) (w 0x686146809d0c3e 0x8d634d865914e5 0xa3418586511e6e 0x10c2ac80a912aa))) (q (q (w 0x6a2142c61f0c4a 0x5fc796811d00be 0x6843c588b70906 0x5c14282b7056a) (w 0x274402830b0c56 0x1894021855912aa 0xfcc62b41a18c3e 0x120c4b28b4d09fa)) (q (w 0x43408e87dd1e5a 0x22dc0bf805f0212 0x5c15b82b50f16 0x238404e88050c56) (w 0x10c2ac89551286 0x3cdc0d0861f0c4a 0x2a202fc30b0ca2 0x194479b805f046a)))) (q (q (q (w 0x10c185855912aa 0x17e146861f0c4a 0x68618581810385 0x6a611485e51cd1) (w 0x68475f8cdd1e59 0xb0415d878b1c72 0x6a41868a73058a 0x18ac00b86511e6e)) (q (w 0xd5c31280430616 0xa3404e861f100a 0x33ca0d0c0a900be 0x3cda0d4c3f904fe) (w 0x2e5432884cb06f6 0x3cb408e81a911f2 0x38e445b8cdd02fe 0xac415582b50f16))) (q (q (w 0x5c02f81a1056e 0x1894021830b0c56 0x17e04e861f100a 0x21520d0c37b0995) (w 0x6844bf83150622 0x47432c88b706f6 0x27430f88051e5a 0x6e20d4c30b1e6e)) (q (w 0x187c0e1c6570cb2 0x8d432881a8846b 0x18ac00b82dd013a 0xd5c31280430616) (w 0x3e5432b84e8846b 0x12fc20780d7143e 0xffc7308b1d0b02 0x18ac00b84830e36))))) (q (q (q (q (w 0x189402185590c3e 0x19440dc81a884ff 0x8d413f86590cae 0x263a0d4c09d0c3e) (w 0x114c2dd8f871bea 0x1e5a11ac03f07f2 0x19c43ac85fd188a 0x28ac38b870f0c06)) (q (w 0x29d479b837b0a8e 0x196432b8651116e 0x120c281805f0982 0x23844a181a9046a) (w 0xc2c31580170c3e 0x3ce202fc6250086 0x29d445b810d04d2 0x3164599865919a6))) (q (q (w 0x14f44b280b907e6 0x250404e880500be 0x8d4281883b11be 0x187c47089430352) (w 0x10c185862b002e 0x187c04e81c30c4a 0x354202fc30b12e2 0x25fa04ec2bd00a2)) (q (w 0xc2c4b841a9817e 0x2a0403f81ca8387 0x9b6136844a84ff 0x3c6a142c1570331) (w 0x1f450e429d85ee 0x252414e42a18396 0x38aa14ece2f0656 0x1c1c27642b58346)))) (q (q (q (w 0x9f613e829c8577 0x24b214ec657111d 0xe644e742c188ce 0x247c0bf894a861b) (w 0x1e2c44e88f908e6 0x2046c88a13100a 0x1c6c03e8073083a 0x257c1a288b700ba)) (q (w 0x2b2c50e431192aa 0x1c6a18ac1f701c2 0xc4418a4335955a 0x312a188c5eb1a12) (w 0xda218ac2411cf6 0x524083434381b6 0x3d60d580f48733 0x10f601480230dc9))) (q (q (w 0xe0423bca431e3d 0x132e3298dac8703 0x129a298c2f714a9 0x84c2c045618b26) (w 0x2c547b64213843e 0x164e26e81251bd6 0x20522cec2631d29 0x16741b545e5868a)) (q (w 0x16760fc82831cfa 0x205233bc9e5114d 0x29c234ac3451bae 0x75c123469b868a) (w 0x211404088148d63 0xd146b346bd868a 0x1c3e30e88a68d87 0x212434a85f70bea))))))))) (q (q (q (q (q (q (q (q (w 0x22b47208a5505ee 0x211434d86c30d7a 0x21222fac345116e 0x1a5673e8e3305ae) (w 0x1a6c42288ad0bea 0x1af44528b0d068a 0x280a2fac3450ee6 0x86c5448e7d0362)) (q (w 0x96c45182cb043e 0x7e42fa82891516 0x1c3a0d8c345108a 0x358416b88b7026e) (w 0xa2412d81b10562 0x7e445185f51516 0x6c61a2869b108a 0x7e41118c8114a9))) (q (q (w 0x358434d82d71cfa 0x211415b82a9055e 0x22dc38781b1068a 0x112440a425b868a) (w 0xd1442281b104b6 0x91613882448363 0x187445380e11029 0x261a12dc345116e)) (q (w 0x1e8459484271366 0xaa63d187b70f5a 0x17ac2af86571d31 0x383a165c7a30ed6) (w 0x2a43c887650e02 0xdf467589c1144e 0x8043ce879b0f2a 0x1e9c3d187b1068a)))) (q (q (q (w 0x109c30f8798884f 0x26cc21282cb0086 0x1e8c3db8b290ed6 0xaa615487ad0f42) (w 0x394442b84b31771 0x136426e87ad0c76 0xb2e74b86570ed6 0xec436e83af09a5)) (q (w 0xebe319863f0ec2 0x2d9c0548de11c65 0x3432212c28d0532 0x109e31f86d90c5e) (w 0xebc21283b1141e 0x16dc3d0861f0f32 0x10963cd837b0f62 0x1e3c234876500a6))) (q (q (w 0x16dc3db879b17a6 0x7ca2fac7b1083e 0x2dfc2fe8e550966 0x45c61d83950722) (w 0x10c3cc80eb05b6 0x1edc3d086190c3e 0x11cc29980428967 0x3e6c5f586190eae)) (q (w 0x1e3a287c50f070e 0x13742fa850f0966 0x13643d687a11652 0x1e742a682a90f6e) (w 0x1ee432b87b30cb6 0x12ce16587b10ca6 0x143e6f584830b25 0x2bec299ca1d0151))))) (q (q (q (q (w 0x1e540848b1d1426 0x26e4241841b197a 0x1fec3cd87b10f5a 0x1374287879b06f6) (w 0x1edc3d687a11652 0x16dc32d879d0a92 0x194c3dc86570f66 0x12cc3d382cb0f62)) (q (w 0x1e6476f84248a1f 0x18fc30f86030eca 0x167c3b1875708d2 0x106c2228bb70aa2) (w 0x186402189b90906 0x1e9c2878417070e 0x1ee43d985b70966 0x195c2a4854d0f3a))) (q (q (w 0x2ca426e865b0ca6 0x1edc26c87ad0f42 0x1dac15482cb0f62 0xb2e6168c7e8553) (w 0x10962558fb11345 0x1ebc3cc8c6b0f29 0xaa43db861b0c3e 0x143e21e80a88967)) (q (w 0x109a2c9c4871ba9 0x10a1d8c3b50762 0x141c52d44279af2 0x5bc5ff459f8a0a) (w 0x180e5ff87948beb 0x1e92317c7ab0f29 0x18bc3cc86030c56 0x17c43d48f4902de)))) (q (q (q (w 0x180e0298c428be3 0x336c021462f88b2 0x1af63e4818c8d37 0x10a361c61f0f6d) (w 0x19443545778aee 0x19447c46d98ede 0x60449647018f16 0x12ca0c0c8050f16)) (q (w 0x1e3e061876b817e 0x2cca300c6010085 0x3ac23cbc03f081e 0x2b5c38d476b8ed6) (w 0x1e96040871a8f37 0x27b416d8d810e35 0x1c6a3d6c971129a 0x308c6d647af883a))) (q (q (w 0x1cc74a8b2f10ba 0x34140708e1d1b02 0x1ebc31c871b004e 0x250c1a28a8b03f2) (w 0x3ec231cc79b0f5a 0xa2c2f3821f1bda 0x1c6c5fd81fb05ce 0x1eb431c89f911c2)) (q (w 0x195c160421f8482 0x195c496463992b6 0x23e423486388f37 0x1eb6039871a8c73) (w 0x1e2a3d7c65312c5 0x18e63d286390f5a 0x5a3d2c58b16b1 0x1fac20886118c22)))))) (q (q (q (q (q (w 0x10462647ad94e6 0x105a020c16f14be 0x5c402087b182ea 0x184452f47d5982e) (w 0x18442088a728c23 0x305c0b880410faa 0x10462f8879c8083 0x9961328263181d)) (q (w 0x17c63b4817b0ec9 0x17c40c8817f0f21 0x184602e84ce8be3 0x1d9608e837b06b9) (w 0x30ca3eac37b06bd 0xa1a30acbb90c2a 0x242447a484586f6 0x218653b804290ab))) (q (q (w 0x229e1a2865b14e9 0x10a241c4830085 0xb6402142d785ae 0x184e309804285b3) (w 0x10a2fdc5fb0085 0x156402145fd8bfa 0x157e2f5855e8ab3 0xb7a2fbc5f70085)) (q (w 0x17ac24342df8bd6 0x11fe23f8042890f 0x10a16dc2db0085 0x17ac2ae48ad941a) (w 0x236e5a880428abb 0x10a484cb430085 0x2b2c021494b976e 0x25ae5dc804292bf)))) (q (q (q (w 0x10a4c3c9c30085 0x2354021483d907a 0x1236246804291ab 0x31924b2c9650085) (w 0x31fc021498f8bd6 0x215e42b80429347 0x10a4e1c9fb0085 0xb7402149f3952e)) (q (w 0x27ee66e804285bb 0x10a504c5eb18c5 0x31b40214a0d97ee 0x291e2f58d5c944f) (w 0x10a528cd650085 0x37f40214a579c92 0x29a6730804294cb 0x10a535ce5f0085))) (q (q (w 0x2dfc0214a6f9cde 0x273e4e7804294e3 0x10a53bcc510085 0x2e7c0214a7b985a) (w 0x2a0e76e804294fb 0x10a543cedf0085 0x31dc0214a8999a2 0x14f629e8042951b)) (q (w 0x10a548ca990085 0x3b1c0214a979d82 0x103e20780429533 0x10a357c6af0085) (w 0x1274021447988f2 0x2a7665d8042893b 0x10a2c4c5890085 0x3d840214aa19de2))))) (q (q (q (q (w 0x25362f5894c9553 0x10a557c5eb1d3d 0x3a2c0214ab39866 0x11be2378042956b) (w 0x10a1f2c5eb07c9 0x17ac67444918922 0x1c8639080429577 0x10a170c5eb05c1)) (q (w 0x2d7c0214ac39e2e 0x2b262f58c9a958f 0x10a01fc03f0085 0x3e5402140eb81d6) (w 0x26e64dc80429597 0x10a08bc1170085 0x3b9c021425784ae 0x2b5e7cf8042959b))) (q (q (w 0x10a570cfa90085 0x17ac2b14aeb967a 0x2bbe63d80428ac7 0x10a100c2010085) (w 0x17bc02145c18b82 0xc7618e80428bdf 0x30fa322c6450085 0x17ac5c14af58bd6)) (q (w 0x13262648042960f 0x10a20ec41d0085 0x102402149a5934a 0x7ce0f980428813) (w 0x10a0c6c18d0085 0x101c02146b58d6a 0x277e4ef8042880f 0x10a12fc25f0085)))) (q (q (q (w 0x16fc021496192c2 0x8d611a80428b7f 0x10a186c30d0085 0xe2c02145ff8bfe) (w 0x1f263e480428717 0x10a3c9c7930085 0xc44021475d8eba 0x8be11780428623)) (q (w 0x10a586c5eb1c21 0x276402144138826 0xa6e14d804293b3 0x26a509ca130085) (w 0x1a54021409b8bd6 0x16862d080428d2b 0x10a3fdc5eb0ff5 0x17ac2c942cb8596))) (q (q (w 0x17ae35e80428b27 0x10a35ec7970085 0x185402140418082 0xda606e83688087) (w 0x18561cb86490bf5 0x2de23cbc5e710a1 0x6640274b0f88e6 0xda61b48b1382ae)) (q (w 0x55c6d98199101d 0x120c217436986d2 0x2c8e6d9880e885f 0x54a59dc4731279) (w 0x2ffc4134b3d825e 0x2d3602787e69687 0xeea5a7c65b10c9 0x5f45a643bb87ba))))))) (q (q (q (q (q (q (w 0x596249816496a3 0x13c43881770fcd 0x27fc04c4b538cb6 0x2d4e5a987c096ab) (w 0x2d4c43281751699 0xe642a74b538f82 0x287c5e3439989c6 0x2194162887b01ce)) (q (w 0x3f426d849305d2 0x5bc4348875020e 0xba4432410790e2 0x2c409c89ff02ca) (w 0x25c0298399020e 0x5bc43488750122 0x58c174410796a6 0x4e41e0880f10ca))) (q (q (w 0x5965a9816f028e 0x3f45afc023101d 0x41a5b6c10702de 0xe640b24b7196be) (w 0x21a443a809900a6 0x5965b68b5302de 0x27fc4328a6105d1 0x4140b28b530162)) (q (w 0x41c5b68be916e2 0xd3c5aa410782de 0xbfc4fa416582de 0x25e404c81550436) (w 0xe665a9816f0a5e 0x25e61748be90121 0x41c07b816f0732 0x138c4bc439990ca)))) (q (q (q (w 0x5bc43488750732 0x138c503439990ca 0x21d4432839900a6 0x5921cccb5310d2) (w 0x2d4c1cc8c8900a2 0x58c4074165820e 0x5bc24980ff0272 0x153a09ccb5302ca)) (q (w 0x35c4fc41638292 0x2d4c0b180ff101e 0x219409c82e902de 0x41c5a980511912) (w 0x2d7c048413982ca 0xd4a0b1c13902de 0x4e408383ab0c9a 0x5940b7816305aa))) (q (q (w 0x41c5aa8864820f 0x59409c816305aa 0xc4407410782de 0xbfc1a94107820e) (w 0x16ac02987888273 0x1bb44384163807a 0x41c3b7865b009e 0x594027838c82cb)) (q (w 0x5ec5a74107820e 0x41c3cc804f0fce 0x5945a8887082cb 0x4a083c1070f32) (w 0x31ba009c8650b16 0x59608388650b16 0xba64fc8061007d 0x42408e852d10dd))))) (q (q (q (q (w 0xe3628f803e86a7 0x29844b885bb13f1 0xd4c36b439990d2 0x16ec2a48b291502) (w 0x1b4c4b889f90d12 0x21a443a839902ca 0x196c02787e7020e 0xd4e329888110c6)) (q (w 0x20e416981d1046d 0x1b143b1876506be 0x33407481650da6 0x1ab435f86790aaa) (w 0x203433380090e3a 0x474432837b10ce 0x1e64530854e8013 0xba44fb80090176))) (q (q (w 0x6cc32b887b0c36 0x25fc36c806b00da 0x41c27586e113de 0x218c030804f0fce) (w 0x261a9886b10fe 0x6cc25f86031651 0x2e402e8a690826 0x56c0ae880f0ede)) (q (w 0x120c27e8109172a 0x41c4348875002e 0x18428f804f0fce 0x21ac004886f13ee) (w 0xe34626400986a6 0x5940d789f7002e 0x18400486890da6 0x296432d886306a6)))) (q (q (q (w 0x1ae2ac83148013 0x1ac43c85b70761 0x21a442983bd06e6 0x194c43f8881020e) (w 0x219415280610012 0x21ac32b887b0cb6 0x2d6c43c40cd9802 0x26cc64185510836)) (q (w 0x26a42dd8b290af6 0x2104031873113f2 0x21ac30d8877019a 0x219c40688731802) (w 0x1f9c083886910ea 0x196c4328881009e 0x194c32b887f10f6 0x27040e58ce4819b))) (q (q (w 0x7aa0b2c9f91352 0x2a5455586a10032 0xe0c1c286350cca 0x1d041d885e1142a) (w 0xa64439886702b2 0x215a0d7c80d020e 0x21e42ff880f07fe 0x74643d88750b6e)) (q (w 0x9c40d7816515b9 0x196c432804f0fce 0x3343b7887f10f6 0x220443b89f903a2) (w 0x59603086570ca6 0xbec2e788090779 0x6be32b800910d2 0x1d7c1d881ef106d)))))) (q (q (q (q (q (w 0x2194440810706e6 0x195c43f887b0cb6 0x26f211bc0090ca6 0xa3414585850452) (w 0x11240fd83ff1402 0x6bc2a88237077a 0x3343b7887b10d2 0x21e444089f903a2)) (q (w 0x24329865700d6 0x1cc407400980c2 0x1dbc0b288410012 0x21fc30d8877019a) (w 0x1ae02f8f408013 0x193a066c6c1116d 0x2414488416585f2 0x1f74089891e835f))) (q (q (w 0x8de15e841483a3 0x33c215ec0d7104d 0x65436342f9881a 0xd4c71088aa86a7) (w 0x12b459043538822 0x24c3b7438d902a 0x21d4232846710f6 0xe66329894a8127)) (q (w 0x25c2206c9c30906 0x13a420784138afe 0xa44b2840d1386 0x120c25f880f01ae) (w 0x20f4241894a881f 0x2c7c34985de882b 0x10542a385230e2e 0x29a4260840d10e2)))) (q (q (q (w 0x41c093880f0fce 0x140c43a82dd0906 0x2c740158412882b 0x120c43a8a971522) (w 0x42420a4413901e 0x111404944138826 0x10341f3886b10e2 0xfd41fd80211386)) (q (w 0x103c4078a1314d2 0x1a6c4fd84131372 0x13a2010c87510d2 0x1e9443240938a86) (w 0x41c5ad887b0cb2 0x1a2458186d314b2 0x21c4083815b0d16 0x12fc05c80d70126))) (q (q (w 0x10a443c874907fe 0x842a883dd07c6 0x13f408489b90836 0x1f9c6f587c114d2) (w 0x2d5a049c48315ce 0x22021fdc559154a 0x21ec38686511a72 0x210456f84650d12)) (q (w 0x1d24215843d10d6 0x8408380b907f6 0x1f042608a131372 0x120c57387e71bd6) (w 0x21d40498b2910e2 0x2d02206ca6910d2 0x2d5c372884115ba 0x12fc59583e910d6))))) (q (q (q (q (w 0x2b9c3f38093081a 0x4244dc841b020e 0x120c58e8a1309fa 0x12fc1ff89708127) (w 0x109c4b8440d8906 0x120c206802b163a 0x1d241dd83fa881f 0x3746898009081e)) (q (w 0x29a4049840d01ae 0x203c24180211426 0x24c58b8c948127 0xfee435886910ea) (w 0x57c02486590025 0x136c05c879902b6 0x21cc27b8441152e 0x1a4c36e8867101a))) (q (q (w 0x21c42a387170cfe 0x41c4348875162e 0x1f9c04985030982 0x2102009c3fb009e) (w 0x2c743b78add0e6a 0x72c233815d1426 0x1f9c00986b50212 0x120c43583fb009e)) (q (w 0x151c38b86930042 0x21a443a8b1710e2 0x24c28184c1020e 0x1bac50981ca8027) (w 0x4c04988750042 0x4c534880e8027 0x86641855e8027 0x12603e834b104d)))) (q (q (q (w 0x2052049c619123d 0x65c40a434b9d86 0x35da0cbc00f104e 0x1d0c49643fb8396) (w 0xd142b183c0881b 0x104e20f891e881f 0x10564c48b1b1171 0x29c421ec6191285)) (q (w 0x251a220c5690ade 0xdcc1bd837902ca 0x5962b6856f07c2 0x18642db83af039d) (w 0x38b441f8943126e 0x15c451280a90ca6 0x20a42b6856b0ad2 0x59418588cd1196))) (q (q (w 0x7940ef8d611126 0x195c49d844103c6 0x24ec5258ddf0b5a 0x77c6b085690cae) (w 0x21d20b2c1e303ca 0x5960b28145828a 0x5121d7c4df1831 0x15bc2b4843d14e2)) (q (w 0xf861be8d08828b 0x1b2a21ec61b1285 0xd6c284841f0576 0xb34239891511de) (w 0x26945e58a6b19f6 0x24dc11886191042 0x15b42b780a91c5a 0x224c1bd81651246)))))))) (q (q (q (q (q (q (q (w 0x77c41f8d61028a 0x10f44a181e503c6 0x17c43a42bb8ad2 0x10f449982bb144a) (w 0x514449856b0ad2 0x321c69741458ca2 0x248c2b585691042 0x78c0f281df02ca)) (q (w 0x51652581451276 0x34ba0b2c0e11575 0x18ac314890319f6 0x24ec0a2834510ea) (w 0x248a0efc1450cb2 0x5160a281df0cb6 0x77e094851f1491 0x3920f1cba1104d))) (q (q (w 0x7641aa41e5943e 0x14e41a283d103aa 0x14e470980d9096a 0x7960f283d1096a) (w 0x35438886270dfd 0x3de40e541e583ca 0x79642f81e50b06 0x208215dcc9714b9)) (q (w 0xf440ec81d703aa 0x7960f284b70056 0x39e0f28a1f01cd 0xd6e20a89891105) (w 0x1bfa20ac981116d 0x13ba21ec80f0c52 0x16ea220caa3021e 0x10f2249c3d1096a)))) (q (q (q (w 0x39c24981e5143e 0x194c32b83be81cf 0x13c14280e683cb 0xf447a9443d81ce) (w 0x39c21e80db068a 0x10f61e885ba81cf 0x124e00b862b009d 0x210a256c62b002d)) (q (w 0x121c01f40e781ce 0x138e1f18525096f 0x136a1f3c14507cd 0x51459f44db828a) (w 0x148e0a28b2889ef 0x25aa296c1451369 0x5140054539828a 0x15260a28c588017))) (q (q (w 0x17ca2b1c14510ad 0x51460d4569828a 0x15b60a288168ad7 0x395a2b7c145144d) (w 0x51473845ad828a 0x177e0a28e808b9f 0x2d8a2f0c145152d 0x51455a45f3828a)) (q (w 0x18d60a28bec8c07 0x95a326c1451ef5 0x51456b4257828a 0x19e60a28b328ccb) (w 0x16aa33fc1451c9d 0x5142a945ab828a 0x166e0a2859a8aa7 0x3c6a02dc14500b5))))) (q (q (q (q (w 0x5142e646ad828a 0x1ad60a28b368b9b 0x2122360c14510b9 0x51411a46c7828a) (w 0x1b5e0a287c8846b 0x1af213ec14504f9 0x5142f546bd828a 0x26e0a2809a8bd7)) (q (w 0x1a52021c1450085 0x5140b14695828a 0x5160a28b1682c7 0x237a36ccbe10765) (w 0x284c54046eb8c32 0x10f621e8bdc8ddb 0x1424388c657118d 0x156463386d68e3b))) (q (q (w 0xf241e389ae8e87 0x15645e785ea8ebf 0xf241e3824e8bd7 0x1e2632988c6849f) (w 0x231a3d2c1f5084d 0x8a408847c988ca 0x1e2623287889013 0x237240bc55909a1)) (q (w 0x1e2446b48298ab2 0x20de30f88de8f13 0x219c24187470785 0x187446f483d906e) (w 0x20f4421c8bf1083 0x233c30d88de907b 0x151a41ec83d1093 0x187445f48578e1a)))) (q (q (q (w 0xac6158828890bb 0xf0a42fc5090675 0x217441b886718d6 0xb5c2c4485d91be) (w 0xf0c0fe842690eb 0x2e0443a8a650ea6 0x219c2ac89f30a72 0x217642e883d106e)) (q (w 0xf2c1e3871d0e7d 0x20f446188e30792 0x8a438ec85d11a6 0x21d674a8a568e7f) (w 0x1b4c51d824f0e21 0xaac43a8885141e 0x1a54141832d051a 0x219c1a288a103f2))) (q (q (w 0x238c41e88c3106e 0x202c6d987ec849f 0x187445f80eb0402 0x42427987050dea) (w 0x1c74118888515d6 0x237c39f824f108e 0x219c1e483c7078a 0x234c41e88c3106e)) (q (w 0x93e424865110ba 0x1c4612787c911ad 0x2d6c467855911a5 0x13cc3828af90c36) (w 0xf1c18e85890212 0x93c46b83c90796 0x237c41b886705b6 0xf2e41e88c311c6)))))) (q (q (q (q (q (w 0x22fc1e580e10785 0xf2e41b88671082 0xf2e1e5824f0f11 0xf2c41b820110cd) (w 0x16262ac82948797 0x22ec30d8a81119d 0x233a38ec8df1086 0x186c06c84df1332)) (q (w 0x60c0bd88c70f3e 0x22841e483c70a96 0x230c41b8867068a 0x22ec1e58885107a) (w 0xf0a39fc8df1086 0x17439f87ed00fe 0x1f5238ec71d1176 0x194c54588e30452))) (q (q (w 0x19c408e83451142 0x235c23288c70e12 0x1bd44058847049e 0x20f4461875f0e0a) (w 0xf1438e83cb110a 0x212441b8867078e 0xa9436e8ce68deb 0x13cc3e387750e12)) (q (w 0x5ac084819f034e 0xf241e380df1416 0x93c46b83451142 0x20f446183cb110a) (w 0x1bd43f6883710ce 0x235c3e4871c8deb 0x1bd4421424f849e 0x36c1e1424f849e)))) (q (q (q (w 0x1f1c084819f02ce 0x1fb41e484f30226 0x113c3798a7f0ebe 0xf1438e824f00ba) (w 0x221441e88c3078e 0x1c4441b88670796 0xde4762424f8e3a 0x93e375824e8787)) (q (w 0x14e21e2c64d1365 0x158c34083df090a 0x109c2ac86570af6 0x1d5471143c78ca6) (w 0xf342ac85d903b6 0x44443086570793 0xf2e3298559078e 0x121453283ff03b1))) (q (q (w 0xf342ac85390ea6 0x792227c653078e 0x113c1f18db507fa 0xf1e1e383cd0ab2) (w 0x194c1f186571419 0x113c1e583c70b52 0x93c05d8e62878f 0xac60f782b08177)) (q (w 0xb1a1e5c9970c19 0x25c2227cb6704c6 0x107404c88510b02 0xf94012801b004e) (w 0xe9476c812503aa 0x9c422781dd03b6 0x194c0d9805307ba 0x2d9a279c3d90cae))))) (q (q (q (q (w 0x13cc60781dd0d1a 0xf7413881b30cae 0x27b2279c05307c6 0x7c42ac895f1902) (w 0x14e6537800b14ae 0x96c52f890104c1 0x257c04780eb0172 0x86c11080a90e92)) (q (w 0x14e443a8a5703e2 0x2b1c20e8a6f0016 0x4d409f8391072a 0x4844e7830d06e6) (w 0x8fc2e781c6811f 0x18d421483e6826b 0x1d1c0fe82f908fa 0x1c40b6413f98d6))) (q (q (w 0x1b446718fc28443 0xba12dc05d103a 0x11ec3c8402f844a 0xc360cd888a844b) (w 0x1faa23dc59102b5 0x17c43ce877302f2 0x1fbc7ee87a082f3 0x63458c852288fb)) (q (w 0x1b5c683418d8906 0x3cda29cca6d07ce 0x29d47968b970a12 0x30ac0b587228b23) (w 0x106c32c859102de 0xf1c2b185c9091a 0x11cc24185630ca2 0x109c25f81fd003e)))) (q (q (q (w 0x34142ff84c10dae 0x15645368c3d07fe 0x14e40e38110803f 0x7c2ac8a6d130e) (w 0x14e423f84ba891b 0x71a29cca6d0dae 0x14e4088801f14da 0x17dc25f41118ab2)) (q (w 0x14e661e83ff0af6 0x158e4af85591e0d 0x2aca2c8c0d50536 0x3732021c0430c26) (w 0x2e122d4c00b0b5a 0xffc21345c999fe 0x3d2a00fc01f0052 0x2954054402981d6))) (q (q (w 0xecc10680a68b9f 0x29e36e8671076a 0x257224bc997092d 0x81426d45d98ca6) (w 0x274c0c48546840b 0xd520c4c9290496 0x137c25d424b94fa 0x25c0b180948be3)) (q (w 0x60c71a405b80b6 0x58e1278ace812f 0xf522ffc24f0ccd 0x93c37443d5849e) (w 0x19361278a5a8c27 0x198a32fc24f0cbd 0x93c1794663849e 0xbd612782f485e7))))))) (q (q (q (q (w 0x3bca0e7c24f039d 0x93c0e64667849e 0x1ba61278f02839b 0x10fa08fc24f023d) (w 0x93c617443f849e 0x56612781588dd7 0x170a253c24f094d 0x93c26245c3849e)) (q (w 0x94e1278252898b 0x9a2379c24f1399 0x93c0314269849e 0x1bd61278dc680c7) (w 0x15822cfc24f0b3d 0xa438a424f849e 0x23e0478aea8053 0x384322876715bd))) (q (q (w 0x38419545618172 0xa601489948e0b 0x43a388cab10151 0xc2c035410f82ae) (w 0x1c7675d8ba080d7 0x1e3a25bc4b71b05 0x784132473f82ae 0x1d4e1a28f5284cb)) (q (w 0x1d5621e8b0716d1 0x9da3afc1fd1411 0x4021acc3b506b2 0x126424f83f116ea) (w 0xe9e0e583a687e3 0x13f224fc0b902bd 0xc461544fd8906 0x1d242fb87468ecf)))) (q (q (q (w 0x1dd417d86308eeb 0x18c217dcf371b02 0x152a17dc2fb003e 0x1584526463188e6) (w 0x25442b183451172 0xcb452b89630c36 0x28ca2b1c89f0402 0x227c2b1878994de)) (q (w 0xe4453d883e8ac7 0x29bc08b8135072a 0x4d604788e514ee 0x45c09280eb0b21) (w 0x8fc12e874915de 0xd1c1a68a65107e 0x1043dc808f026a 0xb6c0ab88e502f6))) (w 0x2a209ac3451172 0x15642d7425d8ac6 0x158e44f8a5712c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4036862325767564787853464871448049601174822926),(2,297137347494770285183347638311),(3,18943649122957368540276134029824450600),(4,123707273224246),(5,98967590600839),(7,9664774160),(9,986406528108871734),(11,1753174),(15,1058472920454586482),(16,1022430928625516659),(20,1080982120619196528),(23,72544146251420094885380231),(27,1008920128266493985),(28,65289410570967669760229511),(31,995415378846400626),(32,864778000343646241),(33,1058472920119418994),(35,7121285482350571135129),(36,8265006132368273170465),(37,61146921975065661993044060364001869858),(38,8892371075658583056529),(39,12215115830),(44,1058470170803470504),(45,557135586747643543626013876366),(47,16173719607),(48,1491059),(49,1072086299564918101250582765585),(53,16174759991),(66,7637843846113057095727),(68,118208171532408),(70,411078048925822023393198867443441444667426),(71,842273747042017394),(73,14630674522),(75,37782510941182860571664415),(77,69823768112991732306780275),(78,8892109852585470599310),(82,309521584070553912365539541018),(83,71946777714161043026866710741162213408),(84,1425454),(85,10671497271),(86,1035913680564756539),(87,38884462676264131148999594988861120526),(91,65289816399338940839149704),(93,15089589791725851959306),(97,963870386419859479),(98,126458871070816),(100,1013429227600052344),(102,1008911879311917089),(115,972895730905194647),(117,8523364138790316728434),(122,544759208005242478348265988236),(129,15436218384),(131,12214255649),(133,842260552030011537),(135,981886983817388059),(136,1058472920454709362),(139,7158183480145870897266),(141,968376734893449369),(143,14351832620417824284678),(153,58034269075629479643529248),(154,76169226542232114559197215),(155,7932973750640077824171),(156,864795044720591016),(158,138553901629564),(159,4766938251352913992966193431134343),(160,3752698912905893307607043270770714),(161,986395533462945950),(162,8302030249098034733250),(165,4685689757393953241241532473016346),(166,343041848662278185814620495891771715387537),(168,544759510679549847462653173908),(172,8782530966035846037480816169443342),(176,126457663111246),(177,264949393471234821048244518918),(178,8043748803868984664179),(184,864778000343957537),(185,864778000343892001),(188,864778000075456545),(192,1008893187614244897),(196,871582331471207838678326116464),(197,1008911880117420065),(198,8670983144970600857714),(201,1008911879848984609),(203,1008911879312031777),(204,450590),(206,15100985468),(208,86745039536134485736423450),(210,37783101309053012942479389),(212,86441553675610017862246425),(214,7121285486749087408281),(215,8265123215508995792923),(216,127005874454574),(218,869298093518168209),(219,708167596529302768272017711126),(220,1008911880251441185),(221,126457662546017),(224,18943669410329915171187442776304508942),(225,1884215),(226,13020487814),(227,13020520582),(228,277331515939561726010775109666),(229,1859718),(230,36573953939340721308172335),(231,155186539809358292502740654338078587346978),(232,981870488727281691),(233,14905419600110310195234),(234,13020504198),(235,13020536966),(236,13020602502),(239,8302021228702559617179),(241,1008911880251555873),(242,129207717347462),(243,107214464712872),(245,10847144912192706764806),(246,6899870500373311791134),(249,8523287577596651708530),(255,819750800968704134),(256,102816619053134),(257,71032878246906568029356166),(258,4462667443767338282014475365326993),(259,131956429406342),(264,1072111387911702669827462397966),(265,127006882013353),(267,109962371203209),(271,129205167054968),(272,716157013214765191),(273,1080990919330046118),(274,106393736979084699435794462),(275,1013412731167154326),(279,4685796232327918672648607372460146),(282,8523391177432659148914),(283,8892109854235006476424),(284,10994736881380184383498),(286,1058442131310518414),(289,102266259734699),(290,128654404575279),(291,128655344107691),(292,128655344124075),(293,626465971271593633750669525106),(295,16617317561419300461217300369379508230),(297,386577386038335460941741772061737450971162),(299,6936818041063652671602),(300,932345739924988055),(301,927848186470514703),(302,623977094576104474514674679839),(303,842273747243212914),(304,14362476560),(306,66498742295524109997809816),(307,129206173704365),(308,47688082829932397421023843468236267546),(310,41875550224952163267083328312845648012),(311,123709890478110),(313,1059696320886729280101571313679),(314,11142342363015744405542),(318,58639654556873845458067606),(319,1040456322922438815),(320,833262149740863630),(322,1302583),(323,2535585955985303143781221217329166),(328,1040455771018895529),(330,8855477611152341917871),(333,8338910223695779127410),(334,132503634182202),(336,8634098645877810053279),(339,873804443132747949),(340,1013429227599626264),(344,1085494515534733454),(346,1013410532143874201),(349,777497074727710497187314499610),(350,1008924524299870304),(352,123153356021777),(356,1080963428250927248),(357,623992510446623662559943049330),(361,11289920813158069854226),(362,7969808679346279465096),(363,100617462112370),(364,102816485367922),(365,102816619585650),(366,8338914727845095194738),(367,100067639189619),(368,594281647309348227890413748339),(371,1044962121572802695),(372,121510666289334),(374,279798327561762288056119066655),(375,114859759342597481028821024),(377,63140865398124028221031242144504447048),(378,15089702383366206349318),(380,127008157278374),(381,9298127383285826814066),(382,7600923335263932358715),(384,8634004010904221769771),(388,435807185773817442327222927495),(390,968374535870193809),(392,70730646918104250057687154),(393,14508844018487257410486286),(394,9298240006267967332527),(395,23878683261842879380979743),(396,38884462676264130927638662805811617806),(397,1080966727188471920),(398,842273745968218226),(399,986395533261389980),(403,1139533864853045312),(410,118211392684152),(413,37783396411922745173442592),(417,842273747377578119),(418,1581239),(420,1008911880251703329),(421,864776899355484193),(425,1008911880117485601),(428,6491118808599484406086204083363854),(429,1135012671697158205),(432,129206978830456),(436,118210050777247),(446,8634008573885799587975),(447,1035941176207614049),(448,37781108803955435071840270),(452,8486326530506415587471),(453,869297544567799922),(454,864778549227036736),(457,15771877406),(459,1139535512979595432),(460,1017937225072656498),(464,443220316574990212290379595807),(465,76472675437228434505547921),(467,1058466873409618054),(470,7637825843261500375206),(471,1013428127752511641),(472,309521583996838996413585424416),(476,11806479192865420779552),(477,123159866613912),(478,106665245892742),(479,1135039063264870534),(481,11584848044704326213661),(482,8671010169867034353871),(483,1058472921126355058),(484,623994324093823700157685358706),(485,10588994101595125514272),(490,1805998431794724936),(496,8634112168222302593199),(498,981902925864427635),(499,116561924391106),(501,1139533863912595520),(504,527426234951974958342899630214),(507,1040432130981044275),(509,1040449175492542598),(512,963883583378350214),(513,1080987070502649946),(514,34155069282441135797829663),(515,70729097265501268822294642),(516,896319142465953906),(518,1135030266030391389),(519,58337607614447471222325363),(520,1008911879848075288),(521,981850696645730379),(522,708167596012793995236951728150),(523,1277980),(526,842273745229897842),(529,15052948530999511834634),(530,972895729294164111),(531,1058472919313989746),(534,119860593524939),(535,8634062633025789968498),(536,309517350985362228406894411790),(537,128657491869899),(539,1040455772025577647),(540,1022604971449958754996294475818),(541,264946977058585738679398121486),(542,127008090284239),(543,37480722275694266527842348),(544,57494222539580762643956300438370402335),(545,927843787484307514),(547,10588940040805330313248),(548,1040428282691068039),(551,39880896830894309771985448407890272396),(552,12987034802380415344672),(554,13893132430),(557,11806479223652350337056),(567,69520134534379144305754226),(570,117269494144196338226946082),(571,11621714496409299034126),(572,1017933376915914866),(573,18136064199188913963876374),(574,878307491057958945),(575,118211795902578),(576,19647221536763092773609498),(577,120410953375858),(578,119861130461395),(579,119860996235379),(580,57124143269711187126960142),(582,9335110974217487827058),(583,12765583798204147130397),(584,1085496715832770674),(585,14362787999),(587,10588976087196683132960),(590,1032495794575179479632694444058),(591,1288112508703596558),(592,34458075608697675058839570),(593,14508844018487257410519054),(594,15436824666),(595,15052993577442018426905),(596,14832607381),(598,1753143),(600,8043618185727237677083),(601,123709487775768),(603,995415378645115086),(604,128658296979562),(610,15052993577442018517068),(611,932345738851205255),(612,70730241089731879131857010),(613,139104328728720),(614,932345739992227975),(615,309512515282083774287235506190),(616,8670987648569691291822),(617,792351447766887042228163149856),(621,977399330331181209),(625,8154429270511809306781),(626,32342344752912628957028366),(627,968389382498607239),(633,306290688400543962477379709021922773835823),(634,121510397894811),(635,968386083359498375),(638,990912328974418034),(647,1058448726903808046),(657,1013429227600052418),(660,1597527),(662,1080990919330169030),(664,8523229028602338467990),(665,1053944578527313966),(666,8523269561548874653742),(667,1013428125940572305),(668,72544072541012140537995378),(669,968379483672469568),(670,986407080079573106),(676,995415927595483293),(677,27506087995559712257204238),(681,810744151738220686),(682,194621209362531),(683,1040455772629491847),(684,129208120270962),(685,68613440138143526198296711),(686,15436898419),(687,15705333875),(688,292673909968463400804451898652064083083295),(689,76170997438702826195664954),(692,7933018794883762348185),(693,1139532215182966941),(694,98968060395688),(695,581901641937062285611019812978),(697,1621361843598065703),(699,1032479775902164654429017956383),(701,1080990919330308294),(707,43221496380180544797007894),(708,72544220187030572804464754),(709,105565331324985),(710,14497112150),(713,539807147055739804713724608627),(714,8892393619497323724968),(715,131957033337000),(717,8080516178031825715357),(718,69823841746828046554751146),(719,14315123814493904920648),(720,71032915262005098922950770),(724,76471457997162163891142791),(725,1013431425616593053),(726,842273747646120104),(727,138553901154425),(733,1040450275608486082),(734,309519165923766794971609792538),(735,309519467786282299260091490318),(736,1032495794575179479080858001434),(737,297135835857889432578000748568),(738,13429788193594314162220),(739,131955221250145),(740,1040449724912812182),(742,76473229078270016700874946),(743,1040432131183132718),(744,16979525728),(746,1135039063399415980),(747,1080994218401956011),(748,131956495843440),(750,8301958157414907936913),(751,8523238036351483216022),(752,986406526230118514),(754,12282019904),(757,72846451641947976141127794),(758,36272091640008665855344691),(759,842273747108937842),(760,1013428127752462486),(761,98967590625448),(762,968361340790956065),(763,124808731189362),(764,7932816109807967150113),(765,134155586650226),(766,134154512908402),(767,1823976541990764550),(768,124258908258418),(769,4766935777286371820168416515866738),(770,8892109854235006476430),(773,113811198828678),(774,12987070831177367224352),(775,13724918087124272185396),(776,354088633525081903613127950367),(777,1824012830304206920),(778,9334903784442890092658),(779,15033966688),(790,14905509706191610757174),(791,62569475050789542951002254),(792,63774194625391914270318606),(794,986399382491603098),(796,11745222776),(802,846779546564870258),(803,66799645508284469707153544),(805,19647110820264355939172366),(806,1747451636638908488),(815,1751918947952836614),(816,113813010768017),(817,1769933346462318598),(818,69823546729544850863652978),(819,14942425704640249831496),(820,128657223237738),(821,15089887040847405711394),(822,3481969),(823,3514655),(824,3547451),(825,534855082268526168386226962446),(826,19647073926784454924361742),(827,14362869824),(828,1013431426891710658),(830,3514649),(831,8302030247998388715677),(832,118761685827751),(833,3416349),(834,3514653),(835,777458686794466667999950790679),(836,3383583),(838,1080969475833340078),(840,36269877760486248263516184),(841,3547423),(842,8892371076209278574706),(843,14647165183078376472610),(844,100615582834718),(845,1017933926738837618),(846,14757935753601934344246),(847,1085496717980688557),(848,3186983),(850,1860004240370647054),(851,3350823),(852,3186987),(853,711652308370792478),(854,98967926169768),(855,9335110974215340597362),(856,1053948977916240006),(858,98967590600871),(859,3481903),(861,1040445325121503367),(862,70428231022799047699742834),(864,72844680538322124993282214),(865,10200997912),(866,3383611),(867,1085466478256726191),(870,118210990121095),(871,1040445326933483655),(872,10604298270),(875,8671010165468115255410),(876,8296297847301297351307029624668192),(878,3547457),(879,3187043),(880,86441553765684210439553055),(881,896306371543924372040243961903),(882,1058448728514674830),(883,3318105),(884,15053106169082507141192),(885,15052993577442286829597),(886,8523382168583599612018),(887,792347518684199853932508037176),(888,3383631),(889,1010265462141132823407404638240),(890,2535548817784198423395765091368994),(892,12885844032),(893,8486367051903113371681),(894,32340979549718945017839630),(895,15436136550),(896,927820696128839695),(897,12282355879),(898,968374537145335943),(899,3514715),(901,8855419042361449373723),(903,117660630065216),(904,118211392626734),(905,3514721),(906,16107225200),(908,10470080540),(909,1097848),(910,7084391982655930638369),(911,127007485730951),(912,4868350298766709493825410859974770),(913,1008911880251637793),(914,9298167939323516395550),(916,2974017),(917,2973999),(918,356564513825135201233100308512),(922,1085463728604979342),(923,8855270421928506237040),(924,1097843),(925,19647258389713345988214801),(926,1080964526554407024),(927,8301854571868054609943),(929,72846451641946876092629106),(930,112736502093620529255030818),(931,1040449725516931207),(932,15705358563),(933,123159664853081),(934,8634008573885262643345),(935,1008906932516479072),(936,1080990919330029703),(937,106664910119046),(938,8523377664983972364403),(940,3416445),(941,102266997989527),(942,8670834484396086411328),(943,8523233532199885135987),(945,3383659),(946,94905288935630121780789279),(947,61964938354003734032400519),(949,1013393482733314071),(950,86441553801713007995387935),(954,70730536237639808068935794),(956,19647258430245742634549270),(958,8043428983966091583535),(960,1753209),(964,9298001287447283990642),(969,1058451475145834560),(970,10201645080),(971,15638143153),(973,16174219360),(978,8671010155020405497970),(981,824246703410520199),(982,864778000343236641),(983,15100510328),(984,85766269313055),(986,1558361475654434842),(990,13023964301730452537376),(991,8855301933380123099169),(998,1753203),(1001,1085494518957351078),(1005,1040449725315539089),(1009,65289410557456870878118033),(1010,1053962174002225353),(1017,1040438178832703545),(1021,991347),(1022,986375740105891990),(1025,66497598520821549844570252),(1028,129207784546347),(1029,12322780866295170981919),(1031,12214911030),(1033,12483346490),(1034,12885999680),(1035,71032915284523648158122098),(1036,11806208973589243494429),(1038,13825523790),(1039,14206428078128464511811598),(1040,117659825176744),(1042,14630830170),(1043,15033483360),(1044,71032915266509249380204658),(1045,986376289995956359),(1046,11806208973589042167833),(1047,842273747780182166),(1048,1053945129088696474),(1049,594245071879327059109264850984),(1050,8634116677871190270156),(1052,109412398870107956041179215),(1055,1135006073687965820),(1058,2535585955985303166299219354181646),(1061,122105197422654854925770786),(1062,14362796096),(1063,824246703410585742),(1064,131957033476273),(1065,127007485976711),(1066,8855364976076176875535),(1067,1855536378965327904),(1068,11476713550),(1069,103916332564659),(1071,37783396411922195417628704),(1072,1062978720179241074),(1078,15436791990),(1086,23879015370789649801011222),(1098,128657693171867),(1101,8265006121920630620221),(1107,1581152),(1110,1017931727581134962),(1111,1085494518957334663),(1114,117657408643151),(1130,124259109585010),(1132,1597518),(1133,1017928977057505394),(1134,8523413693780991590574),(1139,14362984526),(1144,126458468417626),(1147,127008023109647),(1150,14631485530),(1151,29319845736439718850330655),(1155,18136064199188913963900942),(1156,1017933926604423282),(1157,5111711971772808855189187672096916),(1158,2810212435535938036314063761064562042285187104),(1159,15705358442),(1166,837753097937174585),(1173,8043708259925788049435),(1180,9298212975316300472413),(1182,104576031409769848825667615),(1183,86446239720617418101612558),(1188,100617193595030),(1189,1135031365140103282),(1190,1884275),(1191,8264825958692135903289),(1195,113261912399969),(1196,2431061650217814913501919617662676736611188767),(1199,842273746773524594),(1200,8670811988390866919538),(1203,8265069173412978876431),(1204,1080969473349263407),(1206,123159127720049),(1207,131956429406328),(1208,1884342),(1209,2629919),(1210,8707854107422428995729),(1211,1040450275608289430),(1213,9298140911124588765262),(1214,1080987066072694873),(1215,10551947470165694996502),(1217,13024266107226715193376),(1218,15436873824),(1219,1139534964968824946),(1221,102816485294234),(1222,8264979067335235330075),(1223,8523233532200489115763),(1224,34154552733070276633559054),(1225,3383599),(1226,16108011632),(1229,66498484090637877469454481),(1230,15436333086),(1231,70730683775565250262589585),(1232,1080990364070625377),(1233,69520134538887693346340978),(1235,824246153520488583),(1237,126458870571104),(1238,19647258394225192691089440),(1240,1059731987518848873676346228762),(1241,127008023109834),(1243,15704965226),(1244,990912328974811250),(1245,1040455772629557383),(1246,34156139382775536758947882),(1247,129206509478030),(1248,118211392708743),(1250,79172891189345),(1251,123154966970481),(1252,8523269561548874834054),(1253,34156139369243293977493518),(1255,846779546565165170),(1256,11806425149669892284448),(1258,11142045110595588571147),(1259,7932924208287813410846),(1260,9298176944876993699954),(1261,117661637238967),(1262,15436562490),(1263,69520134538887693346193522),(1264,16107880560),(1265,15034138720),(1266,12885614656),(1267,15436611648),(1268,1040450275608043655),(1269,15436791929),(1270,1884374),(1271,10551947470165694996494),(1272,86441775180659589822799886),(1276,1753270),(1277,1017933926738862194),(1278,11142315338119512449038),(1280,1044962120431952007),(1281,13020586118),(1282,1013406134097330321),(1284,837770147146154099),(1285,968374535870169230),(1288,8634098661821265535126),(1289,986406525491798130),(1291,102266998014131),(1292,118208171532312),(1293,10551974489564368805902),(1294,1053944579131490446),(1295,13892771975),(1296,8597025012095827361942),(1297,711652312061845537),(1300,19647258394216945615552526),(1301,37783211944482009621430304),(1302,1139513522008596634),(1303,968361891486441614),(1304,309512515282083774287235506198),(1305,16912531580),(1306,118211392823431),(1307,932341341542989959),(1308,792352958149339777467081490464),(1310,1080990919329964167),(1311,55315034689386229911437448),(1312,3416379),(1313,2580767),(1314,707150362641645626),(1315,121510196109427),(1316,14765744323),(1318,16913186940),(1319,13825917006),(1320,1135031363327901810),(1321,138550679928919),(1322,1040432131183337622),(1323,9298176929482153582706),(1326,14362820666),(1327,14362591262),(1328,123709622239385),(1329,12215107614),(1330,1135031362992357490),(1331,118209782136966),(1332,986407080079450226),(1334,14430003350),(1335,842274297670066290),(1336,1099002566443196530),(1337,12886392896),(1338,15033876576),(1339,842274297670320242),(1340,19647258394225192422604814),(1341,76170960554222431746990194),(1342,1139534962686836850),(1343,3416411),(1344,127008023109774),(1345,16913031282),(1346,1085494517078286505),(1347,1098993770350174322),(1348,1017928976990388338),(1350,8670816494190054449266),(1351,972895730502393991),(1352,1049459124130234482),(1353,15503745190),(1354,19647110820264355939139598),(1356,1139534963089514610),(1357,66196252509633430609363084),(1358,1058472919582457970),(1359,14508844000472858901004302),(1360,968374537346556018),(1361,1135030266030686301),(1362,127007485706375),(1363,94905289007684416478355482),(1364,1058472919582482546),(1366,118211392684167),(1367,13825368142),(1371,1695939),(1372,37783211921949166198521888),(1374,7969898772231695442056),(1375,8892389092256384262289),(1376,972895730301067417),(1377,9298176929482018971762),(1378,102816753819802),(1379,1135009922716582002),(1380,8523413677836462268531),(1381,8634067138824910782578),(1382,9335110950026084720754),(1384,1134993975368638494),(1385,11142315338119445266446),(1386,19647258394225192691040270),(1388,100616656593031),(1389,14698438810),(1390,7600878300365559554063),(1391,10551893420373096783894),(1392,107214867447922),(1393,837765196256469035),(1394,13355924648406880313355),(1396,932333094467453063),(1397,842273747041992818),(1398,1058466322848465038),(1399,846779546565034098),(1400,1139543212648317098),(1401,945838393240854617),(1402,842273197286178931),(1403,107215269077047),(1404,3481963),(1405,32644945066126123295170586),(1406,842269349196808334),(1407,96218677321870),(1408,86441406191725022686732313),(1409,3416427),(1410,113810124955694),(1411,119861331779699),(1412,14020088508102268911676),(1413,1013428127551529110),(1414,6863013050369096867955),(1415,856725237389661394958237040666),(1416,1013429223841546390),(1417,1491103),(1418,1058469622188712090),(1422,118211594215559),(1425,118208171393078),(1426,864770300876283968),(1427,118211594494102),(1430,100616455241779),(1431,105565532823704),(1432,1044962121035997319),(1434,1013431422864801934),(1436,113812541137055),(1437,104579868404599722252656671),(1438,544759510679549847462653173900),(1440,23879015370781403396653070),(1441,8265109706913365500000),(1442,129207314800838),(1443,1013430326775750810),(1444,824254950418817166),(1445,1292586425544015904),(1446,12214255646),(1452,11806479192865420607517),(1453,13356005721448725102666),(1454,9298140900131283918875),(1456,32342381650910976496230442),(1458,10551803340134145040406),(1459,60452784991338113027678348),(1460,1040449725517127830),(1461,104576695564622343550132250),(1463,7637843854910693818512),(1467,1139539913509396685),(1469,932332544308986001),(1476,1085494518957400233),(1480,1053962173465329862),(1481,55616491349509745386070151),(1483,29319845736440270149992480),(1489,4612122915974116999197),(1490,94904624852840169098043423),(1493,1013430876934185105),(1494,127008761307271),(1496,8670987648019868377263),(1501,819734304602726454),(1503,968375087236645023),(1504,12765561280205473407007),(1505,67707778953249512037597367),(1510,23878683284360327426474001),(1511,1085496717980950733),(1517,124806851977367),(1519,131949449191503),(1520,123617277192009961460531234),(1522,104576695564619044209549341),(1530,9298240006267967611082),(1532,1035951072483721249),(1533,106664440488106),(1534,9298140877039728304144),(1535,968361891486376071),(1538,932345738918355079),(1539,1878069771875745852),(1540,120960976511003),(1541,118207567044691),(1544,118211594018951),(1545,9298140884736309698590),(1546,29319845722916825407553565),(1547,1008911880251736097),(1550,11806353092076122865689),(1552,792357796324418850233786949664),(1553,1013428126947156118),(1555,824258249557745814),(1556,1040455773166428295),(1562,1040455772226904199),(1563,127008761258150),(1565,138554908508349),(1571,309517351944682983435171766286),(1574,1013430876867133593),(1578,932345188155777078),(1582,972895730300870791),(1584,27808651491859996669722653),(1588,8670987648569557074094),(1589,1040450275608289415),(1591,11806479192865622130720),(1592,11806479192865622065184),(1594,65288746528717261354746001),(1598,53199119357155448965939336),(1600,124808999657623),(1602,1040428282691272873),(1605,1040451924875927757),(1606,8043708243427744768027),(1607,1058470170803519662),(1608,118761685901447),(1609,113809185431598),(1612,1080977172481187894),(1614,127007486197961),(1615,1058472920723677391),(1620,282280554205729115229634494482),(1622,113809185431582),(1623,15436529779),(1624,139098825031710),(1625,711654512695975969),(1627,1058448728716075162),(1634,19647258443765338347929626),(1635,19647221500734295821754394),(1636,9298023808193931870364),(1641,12215091228),(1642,8486470663288824971407),(1643,8486470663288824971398),(1647,1040432681274695830),(1648,873798944500736151),(1649,106664373108870),(1650,8523413684433464967302),(1651,11806208973588706598929),(1653,127007485845639),(1654,15571148995),(1655,32644945066125572801159182),(1657,1040455773166624934),(1659,69823804979453883109982342),(1660,15436136569),(1662,1630414672719790122),(1666,127008760782983),(1668,1884294),(1669,96718677547955175890878481),(1671,1134980779886747739),(1673,8117553796211801309340),(1675,100615380688935),(1676,927847083938684992),(1677,1080987069697228864),(1678,927828394320977935),(1679,1008911877231206464),(1683,7563957791726800871560),(1684,87421443252359),(1685,1008893185533534238),(1686,1080987069696950302),(1689,1080987069697146934),(1691,7600896314770914394139),(1692,12987070831177165439005),(1695,824246153520562329),(1696,7600923336362504347663),(1699,837768498281513018),(1700,986391134678106271),(1701,788217906391597191),(1705,131950388715599),(1706,837748702038319162),(1707,1008919578711826490),(1711,810742502202261534),(1718,132504036835392),(1720,1008919579114733632),(1722,8523328107792261324935),(1725,102816753819818),(1728,968374537145409671),(1729,121510666354899),(1731,837765749569536142),(1732,1139539913509134509),(1733,968370137823658119),(1735,1013397337601654926),(1737,126458467917914),(1738,1008925627704213656),(1741,37783396411922745173434400),(1742,37783396411922195417620512),(1743,1049465171444301974),(1744,833266548525547670),(1746,66497856833787026402918545),(1747,1085468127255675049),(1748,67706967192906584519057504),(1749,1080977173152276544),(1750,131956429406352),(1752,123158389186577),(1753,118209782210694),(1756,968374535870095503),(1757,8855301933929879167040),(1758,117661569777777),(1759,968383331963191431),(1761,79172891058255),(1762,113259362320481),(1765,8486484144393913065499),(1767,752189109372567687),(1769,123707943944256),(1773,96768768532615),(1775,8855477611151603654824),(1776,1053944579802652841),(1779,711647912471945246),(1781,990912328639144093),(1783,131957033476281),(1784,13355929156955920621615),(1789,132501755133982),(1793,1008919576833032222),(1794,7121294485151041167390),(1795,1058472916629209118),(1796,129203220455454),(1801,106664977424518),(1802,1135020365459718241),(1804,1035907085978312783),(1807,13356005721448725102634),(1809,1080990919329906854),(1810,79172891189327),(1812,1035951067181662287),(1813,824246703410593945),(1814,8707921672960638042284),(1817,1040432681274704047),(1818,37782510941182860168790047),(1819,91277847339953085911261215),(1820,98967590600824),(1821,107214665932886),(1823,129207314800775),(1827,968375087236792473),(1834,124806650757288),(1836,702640714290946076),(1837,13356375032561155268650),(1842,1085463728873414798),(1844,1053944579064004651),(1850,1008893183251431441),(1851,1044962121572728967),(1854,1040432681274720431),(1858,15237573604870793191453),(1859,968375087236694151),(1860,10604142622),(1862,1040437628540108969),(1864,1040418382992457758),(1865,8523364137141049614495),(1866,8375664084311025746090),(1868,1080990919330291919),(1870,869295894763380881),(1872,1008879988172398617),(1876,309517351501898090115840081937),(1878,264946977058585753522872246294),(1881,8633913996085943459883),(1882,1008905284121591904),(1886,225322920576877649162462814222),(1894,11806425149670160719904),(1895,981871590654828571),(1897,23878056036510077672480790),(1899,18943669410329915909079727572120764447),(1904,1085463728873529489),(1908,8523413682784197525638),(1909,86441553675605619815735313),(1910,15033327712),(1911,127006680727726),(1914,11806461196059701379097),(1917,1013397337870090382),(1918,1080966171660509242),(1923,128658095661223),(1924,8296446400106602086429351135739938),(1925,11585361481450796834863),(1927,8265123235304366096417),(1928,138552827887740),(1929,539769061058762446553242501160),(1930,123705662341150),(1935,10551803340134145040398),(1937,65289853522512868277403784),(1938,1053944575439527979),(1939,98967590600759),(1940,106115288629401),(1942,14631223386),(1943,7600896314764337471503),(1945,8855491099955487432747),(1947,16912924796),(1949,12214992912),(1950,9664618512),(1951,14497276099),(1952,12483739706),(1953,14362574876),(1957,16107618416),(1958,126456052252696),(1959,981883686357368922),(1960,83568722436119),(1969,1134990677303369817),(1970,1134992876058189917),(1973,9298212957725321977899),(1975,13577312604388730609711),(1976,16107069552),(1977,127007485730936),(1979,8043649714780571410522),(1982,131955220742241),(1986,69521167673662056447795350),(1988,131956831314032),(1990,1040450275608289400),(1992,8080547705979137163423),(1993,702645114417717281),(1996,1080990919330119814),(1998,648592017982758937),(2000,13356005721448724906026),(2008,118761685377159),(2012,15436726350),(2014,7932964730795164049472),(2017,95662813470735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2452680eb1b65 0x8ec2ce459194ae 0x295c3a482db04ba 0x97644f8591100e) (w 0x23942ce81371499 0x80209bc74905b6 0x293410a895f0ac2 0x2a420382ff107e)) (q (w 0x1644403825d026e 0x295c19683451172 0x191209bc563113e 0x4dc3c4425d94de) (w 0x338418e413786ae 0x201c16d88e506e2 0x24ba17fc137026a 0x107406d87b91b1e))) (q (q (w 0x1f7c5198187031e 0x4d440382ff0242 0x4d61a288b9026e 0x4de106824d1951) (w 0x10b20c7c0730e69 0x2884133859707ba 0x15742c086571292 0x2ec4120841d0506)) (q (w 0x204011802703ee 0x9363af83c6841b 0x99e011820d1619 0xbfe0bc8c2313d9) (w 0x2d42a6890b082d 0x12f401f838108fe 0x267417d84bf1846 0xb5c17f89ed13ba)))) (q (q (q (w 0x99c1958653059a 0xd14106812f049a 0x8c013805d03ee 0x836040807d00e6) (w 0x284c126c42713d9 0x2824106802703ee 0x87a011c02303ee 0x8e011841d0c32)) (q (w 0xa24194821b0aa5 0xca40fb8d871b42 0x8e0fb80230dca 0x93401180e10f99) (w 0x7dc01180e10056 0x8362108ae48047 0x1c2c1b9861915dd 0x1b6c0ad8c1d0212))) (q (q (w 0x5f433d867d0d12 0x87e1a288b309d6 0x1c2c30c802913c1 0x20ca126c4eb1002) (w 0x94410785070a0a 0x1b4c38683b70a8e 0x1de4205868905e2 0x3bc076824d02b6)) (q (w 0x1354400817d043e 0xe9a077c3451166 0x182a107ce3f0856 0xf34296421f9b9e) (w 0x2b840e3424d87ae 0x10dc647824884a3 0xf340e5862510d2 0x90a133c1c7079e))))) (q (q (q (q (w 0x94421b82491552 0xf3c1e681cb04ce 0x1fec4704243838e 0x9260e382430bde) (w 0x160c11d82190d69 0x8661e68ce519da 0x86431282d90c01 0x90c0e383d10396)) (q (w 0x38a10cc249101e 0x1bfa121cf3f09be 0x2382128c2190c42 0xb3637f82678c36) (w 0x2b6a10cc1c70432 0x149c18f41df83be 0x4240ae42f19492 0xe066c0821885ff))) (q (q (w 0x1222203c53119bd 0x11b42cf440b8172 0x28a412a86428843 0x1b4c1778be103a6) (w 0x57c34587590d12 0x10b671980a884ab 0x220a244c28d1096 0xb52283c8a9023a)) (q (w 0x66216ac0d70062 0x5f61a2810702fa 0xd14293c625020d 0x10f41dd88348a5b) (w 0xd1436181068a63 0xbdc2fe417d82fa 0x214c05442f78606 0x158625987a88a9b)))) (q (q (q (w 0x1f622b1c6191139 0x16322c1c787030a 0x16461ec84ab0192 0x36a20bec17d114d) (w 0x2a0a2cfc3c11d3a 0x15fc46886550c42 0xb14159885103fe 0xd140f3839b0782)) (q (w 0x3a7400683cd07a6 0x29b4255858d01e2 0x142408e80a481e3 0x2b8447282d1118a) (w 0xdcc1cf88870286 0x3c415f81b5008e 0xd143f788c911c2 0x3c606b81d4808f))) (q (q (w 0x414254814701e9 0xd4407880fd0276 0x11c15f81b50076 0xd14083817d0cb6) (w 0x14441f403b82de 0x3c61e08153069e 0x3d61cd839d107d 0x195407a812f01e1)) (q (w 0x3c60b7817d0076 0x3d3c09dc0511679 0x50e7bb83c1069e 0xd3c75a839d0275) (w 0x3c40a185090b3e 0xec0b7817d0cb6 0x3dc7d840f18a06 0x4ee02881d702aa)))))) (q (q (q (q (q (w 0x50e72a862505b9 0xf041a783450276 0x395429682dc828f 0x6d60be834f068a) (w 0x51c0da830903ad 0xd14083865b008e 0xf0407885030076 0x50a0a3c17d02de)) (q (w 0x51c0a1c39b073a 0xec1a2810701e2 0xd140a1810681e3 0x3ca41e041438076) (w 0x51e0be816f0286 0x1b3463e85490275 0x51c0dac1d70062 0x41c0be865b008e))) (q (q (w 0x5bc0a183c1068a 0x126c2b5814c8287 0x51e0a884bb0fc6 0x51c26d80fb1a4d) (w 0x4bc6d28e5481f7 0x121c323865514ca 0x2cc07b80f30976 0xf041a78a1701f6)) (q (w 0x75c79440f3868a 0x11c1e080f301ae 0xd14083817d0cb6 0x3ce0a1803b02de) (w 0x47416880a51c71 0x2966a38e5514ca 0x3d207dc2310151 0x38147bb885b014a)))) (q (q (q (w 0xdcc1cf839b073a 0x41c078814301e6 0x2942052c03b068a 0x39542f9856d081e) (w 0xc41f28c7c81e3 0x3ce1c7840f04a2 0x270463e803f0275 0x6b407981d70062)) (q (w 0xd3c07881b5071e 0x2940d68655071e 0x41c0be865b008e 0x29601d816f068a) (w 0x764078c0d71725 0x11c793834f0162 0xd14083817d0cb6 0x29415c803b02de))) (q (q (w 0x2dc79184ba8077 0x2960cc8106808f 0x5dc30b40b7868a 0xec32d8417016e) (w 0x41c30f81808077 0xee32d803b068a 0xe627080d70071 0x2de0e58a0314c9)) (q (w 0x3ce0698a6d17fe 0x196c32c8ae91b59 0x34c53680b701e6 0x5f401d865502de) (w 0x3d653681d881e7 0xb2407e83050781 0x3d45ff807d0036 0x28bc079834f0cb2))))) (q (q (q (q (w 0x5f401d80d302de 0x19446d6403b8a5a 0x367c13185e881e7 0x1542e98d0502aa) (w 0xca400585f701ee 0x5bc56c8a3f0656 0x62c27b80250036 0x308c32e83e51822)) (q (w 0x3cc052803b004e 0x30440c584e30ffa 0xec6118c5d09ee 0x9c03880dd02ae) (w 0x2c1c25f405580fe 0x2ff43bf4071897a 0x5bc02a816a814b 0xd947c8405581ba))) (q (q (w 0x7f44c781670656 0x340b780710a4e 0x160a079c3ff01ba 0x12cc32b85f9071a) (w 0x5ac0b381930242 0x37401d816f17fe 0xdec3c640f580aa 0x1dc43c286fd0ca6)) (q (w 0x2a44b48dbb0322 0x17403e84b30cae 0x5bc5ff816b0326 0x3d402a80dd0076) (w 0x374088810901eb 0x3740b7816701e6 0x3de523816681e7 0x1f1207ec0f31299)))) (q (q (q (w 0x4ee7c98773030a 0x3d43ae81910205 0x3cc0b581670212 0x64c06e80fd0966) (w 0x5bc01d80550bea 0x5e4279853280ab 0x3426f8523031a 0x13f458e8a1314d2)) (q (w 0x15401d80411bd6 0x1d9c26d40f38906 0x26e407983490e46 0x154006803b02de) (w 0xd22079ca1314d2 0x3cc33f854909c2 0x3401d804114d2 0x1b342a440f380aa))) (q (q (w 0x3401d8349182e 0x35c61140f580aa 0x147c33c817107ea 0x154006803b01ea) (w 0x2d42798a9a81eb 0x264039868d0152 0x14c26c86570122 0x5c40bc800d0a46)) (q (w 0x5bc07a854f09be 0x177207ec0550076 0x149a0a1c0531006 0x50c092801d1412) (w 0x85c5b382650016 0x5e402980fd0066 0x136426e852302e2 0xec0b7854f09be))))))) (q (q (q (q (q (q (w 0x3d40798055001a 0x3cc30c81b8803b 0x7601d8055003a 0x54c10d82630015) (w 0xfd455e40f38132 0x14c02883e70016 0x3ec40484051801a 0x3f60b7803101eb)) (q (w 0x1c8c2a786cd0b55 0x3401d816f01fa 0xd407a40fd80aa 0xd240bc854f0b56) (w 0x3401d816f01fa 0x164c35e40f580aa 0xfd401a84191922 0x153c29585ab151e))) (q (q (w 0xec0b7834902f2 0xd600e8055001a 0x153c2d581490071 0x2cc0284039801a) (w 0xc416a810501fe 0xd406b80390e46 0x15401d816f01ea 0x35c0188046806b)) (q (w 0x5bc01a817102e6 0x249201ac0550076 0x15401d86290df6 0x3c409c81548073) (w 0xb0c00580b1147e 0xc404c80d7046e 0x3426d805302de 0xd426f8723182e)))) (q (q (q (w 0x3ca023c03b00aa 0x41c20e8329025e 0x35c3cb85810072 0x741f28027004a) (w 0x304427180470d1a 0x244039809900ea 0x136c029816f0062 0x137c3918c17001a)) (q (w 0xe601d8055006a 0x13cc023c0b50bb9 0x26403980a90d1a 0x14c33f84d90122) (w 0x34291865702f2 0x5c40b78349006a 0x14602a803b0072 0x4bc372843304d9))) (q (q (w 0x994163800b0286 0xcc10b801b16ce 0x14c32b89c100a2 0x136426e85230cfe) (w 0xd240b881790ca6 0x5bc00e80350072 0x6e02a800d0076 0xa24145821b0d59)) (q (w 0xec00d81e2803b 0x5ec62684b28067 0xec0b788150da2 0xd6019851f0036) (w 0x10420b81751d11 0xec01a87ad0076 0x105c0c3853a806b 0x59c06984b3168e))))) (q (q (q (q (w 0x12ca01cc03b02de 0x205438c8187075e 0x6c01d80390246 0x6c6d985268073) (w 0x1ff201cc0390906 0x20540ca84111432 0xe400d803b104e 0xd2c4134051806a)) (q (w 0xe400d803b00a2 0x59c0968035806a 0xec1a980d302de 0x14610c85b28073) (w 0x24404a821d0089 0xc340558106808b 0x6c0cb40398072 0xf9a01cc0390076))) (q (q (w 0x15a425d83ed07e2 0x136c069801b02de 0xebc0c8879480ab 0xec1e888a30eee) (w 0x4ec25940918036 0x14fc24d83af012b 0x6c7ce40998076 0x6c01d88148167)) (q (w 0xebc02a84b681e3 0x14ac07880b30966 0x194c291854f0132 0x3e7440a405582de) (w 0x14bc2a784df0552 0x26600d803b02de 0x59a04ac03b0129 0x5bc04a80d3025a)))) (q (q (q (w 0x25404c8054812b 0x15601c80350122 0x2dec01f80f7075d 0x5bc06984df0a9e) (w 0x25607b84ba8123 0xfc04a86190111 0x2a204ac16f0a9e 0x186454440999dc2)) (q (w 0x37c04484b50396 0x13cc09640898036 0xfc53685231622 0x22450280a90076) (w 0x6c39c8091012a 0x148c22280448113 0xf3c00d816f09ba 0x79444a8b34808b))) (q (q (w 0x19841e780450a9e 0x6c0b7808900f2 0x15401c80350122 0x1160738b0a8073) (w 0x153c2c680558b56 0x5e4391817309be 0x22601d816f0956 0x16ac048c7b10f59)) (q (w 0x5bc2a7804504de 0xe45fc80390076 0x2fe2022cab70076 0xe401d804509be) (w 0x7740ed83a4808b 0x18bc59e807b089e 0x2561ee852f00a6 0x25429180550a9d)))))) (q (q (q (q (q (w 0x11f40b886530cae 0x5bc04480450692 0x11601c80350076 0x2d202aca23116d) (w 0x14c097814f0286 0xfc2a784d90a46 0x5c40b78035129a 0x1141a4847d02f2)) (q (w 0x2fe2044c03b0072 0xfc62680390076 0x5bc0228089129a 0x2441374045806a) (w 0x5bc2a7803f0136 0x10f401c80350076 0x22602284ab0b1a 0x78a048c2b70151))) (q (q (w 0xe400d803b0112 0x26c26f81e28137 0x26e01c801b0076 0x10cc225826b0ba9) (w 0x25459e8619078e 0x15433f80530cae 0x5e432980890a46 0x26c1a4847d02e2)) (q (w 0x5bc01a8039008a 0x3cfc0ec40358076 0xe601984df0036 0x280c71c861914c9) (w 0x163432981d70396 0xcc26f801b0956 0x16340ea40398072 0x137c00d84ab0072)))) (q (q (q (w 0x5ec40a40398066 0xcc259801b0da2 0x22ca019c03b0072 0x72c7cc4039871a) (w 0x1bfc774801b008b 0xda46d981cb0c52 0xcc01a801b1646 0x1c740b340898cae)) (q (w 0xd4c0c580d31686 0xcc00d803b02de 0x3ef200dc089006a 0x10440c98b43032a) (w 0xcc044801b0236 0x6e0b7803b006a 0x37418680ab101d 0x76405b40338216))) (q (q (w 0x182c67b81c2806b 0xee5ff81cb101e 0x204c407805f1aa5 0x66c5ff803b103a) (w 0xcc0cd8b43061a 0xee4ed837c8067 0x2a202fc2ab0151 0x8ec0544089854e)) (q (w 0x26e57e80a8812b 0x117424484950c25 0x20b41db80ed0a8e 0x2ae369867b0e1a) (w 0x2a2059c7bd0c19 0x19ac37940b5947a 0xa4c369870d105a 0x2c045148689051e))))) (q (q (q (q (w 0x3061bd80c100de 0x151a069cde106a9 0x1cc0e540e78a06 0x55c71a813280e7) (w 0x3c624c83e681db 0x377a079c98d1221 0xf3c02840f59592 0x6fc0de827a80a3)) (q (w 0x1f7428588fe81ef 0x18744f1889d123e 0x7466f40fd802e 0x142424b876c81ff) (w 0x42e14780a6820b 0x1b8405c814b0151 0xde42858269082a 0x247c496889d0fba))) (q (q (w 0x1be403089411076 0x43c0ab8c170c32 0x7e420380fe8237 0x52c02e831881ff) (w 0x1de405c811101fe 0x43c0d88695065a 0xcec43f412f84e2 0x4bc53a8a731102)) (q (w 0x305c07e8aa306b6 0x1134328806b02ae 0x142c134412f8236 0xc49a87d7124e) (w 0x29040878319015e 0x1adc07b868b1606 0x55c60b893f0d1e 0x106c02180588007)))) (q (q (q (w 0x8bc27884731712 0x7c3288aa30882 0x15c400185590222 0x1a2c53f80a9021e) (w 0xe0ab8c17127e 0x145c30984890769 0xde41e1832d05ca 0x1bbc13484610a26)) (q (w 0x2234454886f0f9e 0x3dc00189131222 0x1a2452086b70da6 0x1bc49f868b0d1e) (w 0x3f4035812f0152 0x43c0ab8c17089a 0x1cd438040038236 0x21144b1404380ba))) (q (q (w 0x7e402180598ca2 0x1bc02c40af889a 0x6e444e80af0152 0x1be4030891f125a) (w 0x3fa02cc1570c32 0x2942057c0b900ba 0x46e2ac81110eb6 0x1124097c6b10505)) (q (w 0x46c2338771056e 0x221c52e81f90d2a 0x1ac079811d0962 0x10ec02e87348273) (w 0x46c23388970ee2 0x227c0fc86950a12 0x4ee4478a5d1e82 0x30dc08d88af0801)))))))) (q (q (q (q (q (q (q (w 0x15640fc8695086e 0xdec42f8a74828f 0x526539887f1e6e 0x255420680430875) (w 0xbec0974043889a 0xcb432584cf051a 0x1e140528eac825f 0x19407f87350172)) (q (w 0x187400b812f00ba 0x1a540a38a930086 0x4ec0a481f90362 0x113413886510272) (w 0x136a021c06b00b2 0x119c33987711336 0x3640888897083e 0xcec4ac803f06e6))) (q (q (w 0x221c44e8a5d0a12 0x141c08e84b116ba 0x1bc226810901e6 0x44406c8958814b) (w 0x227452e8f41113e 0x258a079c88f1106 0x2aa097c8b70b7e 0x25147b187b90682)) (q (w 0x1832055c4610b7e 0x2ac3ce88b909aa 0x44408d80b901b2 0x1c34097861d002e) (w 0x3641a085608157 0x24b44978111099e 0x52405588ab13c6 0x2ae037844d01e6)))) (q (q (q (w 0x3ce4478b6b112d 0x22c44aa89391b35 0x24340798ed7124e 0x29fc35b80f70156) (w 0x574345868f0d12 0x2a40378651014a 0x15c40ab806b0086 0xe02c8003089a)) (q (w 0x6c00b861d0371 0xe0ab80030087 0x57c05c8a0314a9 0x1de2036c01100da) (w 0xbd432f835d0146 0x1b7c2aa820d00da 0x1d8c230864d0dd2 0xecc36986890d8a))) (q (q (w 0x1a540a3832d1232 0x244c411844d0ae2 0x1444446837b118a 0x3bd2036c9210a2a) (w 0x6dc3d386890da6 0xd7a052c0b901b2 0x6dc5698019023e 0x1b4c34489930d8a)) (q (w 0x11843268f1308b6 0x8c456a8293051e 0x1bc05281111232 0x144428a806d0152) (w 0x1944490837b0676 0x208c22688fd1e5a 0x22a448f888d1226 0x16400189111e1e))))) (q (q (q (q (w 0x2e40a5400382ae 0xe32b800280b3 0x290451883f70ec9 0xdec02c897f0d16) (w 0x864141406d823a 0x29615b81f90892 0x9ca055c003155d 0x2a4143860d0e26)) (q (w 0x474036837b0982 0x24b444e8963087a 0x3ce30c87cd0df2 0x16ea055c6510156) (w 0x195c055411b878a 0x71467940ab80c2 0x23ec4bd833a823f 0x4e432b88ea8273))) (q (q (w 0x229447d837b11f2 0x4ee32880031112 0x15644dd8a830921 0x5261be8812828f) (w 0xa720a6c9c11025 0x1dc403187170c1a 0x13040a480a9029a 0x220c4088891087a)) (q (w 0x194409d8147113e 0x10da0a4ca5d0156 0x2f0a0a6c37d0396 0xf8c20d805d0c62) (w 0x20d44d9845907ba 0x51c32b814f87f2 0x52405586510276 0x25c32b89e282a3)))) (q (q (q (w 0x38d46b64097949a 0x54400b80971172 0x2f0204bc6510292 0x2da453f82bd1a1e) (w 0x152c4f784730d16 0xeec20d805d0102 0x10f441a89b308b2 0x1d0c7a0865707f2)) (q (w 0x4ec32880ab087a 0x12b44314081812e 0x38d449640ab812e 0x54671a88708293) (w 0x54419980cb1461 0x22aa0a4ca530292 0x219445c88b7020a 0x5c32886570292))) (q (q (w 0x20604080ab012e 0x152c2398c110395 0x116420d805d11ba 0x3d04055c3f91366) (w 0x27e404b80810276 0x2bdc3084081812e 0x221c22a886911ca 0x4ec04b80811146)) (q (w 0xfe40a640818ca2 0x24c0a388fd012f 0x27043be410591d2 0x116402e882515aa) (w 0x23f445483f90152 0x246408280a90462 0x24841bd8093028e 0x223400188e90ca2)))))) (q (q (q (q (q (w 0x20479680811152 0x20600d87cc8007 0x195c082c01b13c5 0x5c4f280030306) (w 0x3fa001c0030036 0x11947b8413b9902 0x5367768aaf0293 0x546036861912c5)) (q (w 0x134a0aac0030299 0x2a41bd86e112e6 0x256c329815112c6 0x23ea0a8c61911c2) (w 0x54455741718ca6 0x1840aa80030ac6 0xdec329892082a3 0x24e0a8809282ab))) (q (q (w 0x10fa03dc07b0275 0x1d042a3804b0a0a 0xa640ac846d0e2e 0x4ec1ba84d28277) (w 0x192c344822b0da6 0x2a0402e89ef1d7a 0x271c03d80a90532 0x13042af863b0b32)) (q (w 0x10f474c811d01e6 0x20ec48f88e1125a 0x18643e68f711282 0x158c04980030ae2) (w 0x3a6401080c880f7 0x18643e6843d07f2 0x184049800300f6 0x1ecc6ba87148043)))) (q (q (q (w 0x204010407b8f7e 0x101c06940218df2 0x254c76b80a919be 0x2cc05c895d091a) (w 0x25f43d9834101de 0x2264010857102ae 0x27847a589291236 0x24e001895b0c3e)) (q (w 0x295411187750395 0x3b5c05481f919be 0x24c06c811112a6 0x15c47a589e10c3e) (w 0x256c48d889911ea 0x1762049c0210006 0x187c76b80a900da 0x254c4ad85711e96))) (q (q (w 0x226448d8093078e 0x24e010800311ea 0x209a059c0ff0151 0x249c49e84730e8e) (w 0x34e46482950ab2 0xd0408880d90ac1 0x2a476b89d1124e 0x29fc369846501a6)) (q (w 0x15c44bf868b0d12 0x25b430e80170616 0x1dd450140d39aae 0x337c52a822301df) (w 0x249c76b80a903f2 0x2e4536811108ca 0x5c185857101a6 0x34e6ab896d0c3a))))) (q (q (q (q (w 0x156464080ef14a9 0x184a077c8bd052a 0xcfc2a381d30a0a 0x2744235846d0c6e) (w 0xddc1ba80ef0152 0x22f4369870d09a6 0x1afa077c81b11da 0x73405182d30bfe)) (q (w 0x2a414c8069174a 0x2e408888f301fe 0x27bc4bf805d002a 0x23ac07786890d8a) (w 0x187400b80d31036 0x34e1858d5712da 0x34c077c95714e9 0xc01080930806))) (q (q (w 0x148c0a1804681a7 0x6cc2a784df09b2 0xa52023c109021e 0x1a2c5818b5b0aa2) (w 0x11a43b8804702b6 0xf1c44b841f110e 0xc0498653113e 0x3ce01080d3007e)) (q (w 0xfa448e80d91845 0x3cbc14c887d152a 0x24c0ab80f30152 0x34c1e38897083e) (w 0x17c41aa40f38042 0x29541118de10bee 0x43e0fc8cdf080e 0x1dc425f80470f69)))) (q (q (q (w 0x1c24405846907d2 0x3cbc14c81590dee 0x3cc05c810f0152 0x297444b803f083e) (w 0x55c44388911022 0x34c1e380030126 0xbec51940478042 0x34c0368653149a)) (q (w 0x3daa036c0470042 0x1bc6388ebd0ca6 0x1b4c03680a90532 0x34c1e380930d12) (w 0x2a2036c0470042 0x1b844f7897f015e 0x5c2023c04700da 0x43c054406d86f6))) (q (q (w 0xd7c05c8231015f 0x1b4c34486c512fe 0x239c479806d09a6 0x11c45e88891256) (w 0xf1c049800302ae 0x2092023c02101a6 0x1b61e3810f01c2 0x1bc118815515a9)) (q (w 0x23f403680a90532 0x11c474888d1232 0x34c1e380030126 0x6840ce40478042) (w 0x29845d5406d90fe 0x389403681a90f6e 0x3ce08e8a4f10fe 0x1f0432981a51101))))))) (q (q (q (q (q (q (w 0x107c079861f0012 0x3cb452782e91e82 0x34c1e38047136e 0x53a023c0210126) (w 0x10f41fc857b0ab2 0x204a049c89913c2 0x11c422c877100ea 0x34e4478a5d07f2)) (q (w 0x12c11485b510c1 0x27441bb8375011a 0x19b435b86d309a6 0xc2c2b8868f0d12) (w 0x31d441040f38532 0x140c0d586af0746 0x3b447f8f5112c6 0x5c07e83610dae))) (q (q (w 0x1743c58111137e 0x10544f88eeb0172 0x24b42c480a901e6 0x34c4a0883b11c2) (w 0xc01080470126 0x3a6400b40ed82ae 0xc2ac80ed0c3a 0x1e2a076c0470042)) (q (w 0x3ce0fc84710e9a 0x39a414c808d13a1 0xddc1ba80f30152 0x1a2435b86d309a6) (w 0x250418585710d1e 0x1082046c8e11076 0x23fc06380690cbe 0x2a0407f80170152)))) (q (q (q (w 0x27c405c805d002a 0x20ec496808d082a 0x11c04980d31282 0x3b40ab80030042) (w 0x18740a78016802b 0x24c06980ed002a 0x5602380210006 0x25c02e81c10151)) (q (w 0x22644f089531502 0x1a61e3830b0ae2 0x2a540f480b90e41 0x2a448e89910532) (w 0x2a0404b84df00ba 0x2361e38a5d087a 0x39a2049c37b0f5d 0xd7c02e80b901fe))) (q (q (w 0x1b144f7897f018f 0x24c26986d30d12 0x192a069c11d11c2 0x2a425982990682) (w 0x2a0404b84df00ba 0x34c30e8017087a 0xf1c034808d023a 0x11c0108003002a)) (q (w 0x26cc3988cfc802b 0x8c4540805d02b2 0x246404b80a90532 0xfe42bd85510ab2) (w 0x223448d88fd087a 0xc00a88231226 0x162200ac0470042 0x2eea034c1f91526))))) (q (q (q (q (w 0x29d47a589c70c3e 0x2343ed80aa811b 0x672046cf2d13f2 0x298402e858b099e) (w 0x3d0421e808d1502 0x11c0018f2d13f2 0xdec2ec4015802a 0x22c41e38d1e808f)) (q (w 0x15c418581b11dae 0x229453988831152 0xc00a88b30042 0x22c447b81c0811b) (w 0xc2c2b88e990ab2 0x22a401087810362 0xc00a88b71106 0x5600a8a73011a))) (q (q (w 0x23600a801b14b9 0x2ae00d83c713c5 0x17b431f40d38306 0x1c1c3ab8765127a) (w 0x1cc439787630ce2 0x2a414a85511072 0x16dc2de8afb0a1a 0x194c20f896306f6)) (q (w 0x278c4f088e112aa 0x6c00b88e70c3a 0x3b608e830b0306 0x3b2079c1f91439) (w 0x84001808d01a6 0xa6471b408d802a 0x23447e40d38152 0x27e2046c0150036)))) (q (q (q (w 0x2344fc40ed8036 0x2aa046c0150036 0x2ae00a81830042 0x5407ec1830209) (w 0x293414c843081ff 0x474329805d0152 0x1544aa805b133e 0x98452e88fd11c2)) (q (w 0x6c00b816f0c3a 0x3fc03d80ab02fe 0x2340bd80210082 0x27e40ab8003002a) (w 0x5c4f280150036 0x3cf2001c0150036 0x5630c8aaf0582 0xcb411483a10701))) (q (q (w 0x1944719828312c6 0x1bca010c2b703f2 0xcdc335805b894e 0x27471c407b88ba) (w 0x1edc348804d05c6 0x258c637808b00f6 0xd643288293051e 0x1a2435b86d30e1a)) (q (w 0x20ec4a0830b0d1e 0x212c53c408d8152 0x2ae19e833703d6 0x1c4c22e824f0de5) (w 0x1a8c0558c6f0db6 0x2f405d86630bfe 0x10a426d40ab86f6 0x2c401e81010c6a)))))) (q (q (q (q (q (w 0x27471c8a3f068e 0x1edc02681ab0116 0x2e432889630156 0x1f7409f808d02be) (w 0x4240868119022a 0x2abc185857102ae 0x2a4470883b1282 0xf630c87cd0042)) (q (w 0xb3c046c07b0d21 0x31bc1ae8293051e 0x19444b1837b18e2 0x1a2452086d30e1a) (w 0xc2c01e815d0d16 0x2a441d8941155e 0x1bc30c87cd0042 0x227449680210152))) (q (q (w 0xc30c87cd155e 0x2abc0a48061002a 0xf607a80a88043 0x2752010c0211dd9) (w 0x7f4248409d83d6 0x2f3c48483e7186e 0xd84055c8e10ab2 0x5c30e88e10bd6)) (q (w 0xc3288a830bd6 0x2a0c2f589f90042 0x2c601080030ca2 0x1b5c3c089870cc9) (w 0x15640ab82f116ee 0x845ef865d0006 0x253c54a40ff8162 0x278c08880b901b2)))) (q (q (q (w 0x1a4054806f0532 0x2c453a8929125a 0x3312058c02101fe 0x280c34d40ff8212) (w 0x239c080c559003e 0x840588003117a 0x2c664f87cc8043 0xa082c1f91411)) (q (w 0x2162058c0210162 0x156454e84d10aae 0x84226842b0162 0x2c637c80218006) (w 0xc05885eb0f01 0x36ac01088b71146 0x115a087c0211156 0x43c21580b10f26))) (q (q (w 0x3e32010c0030042 0x1a92058c4290192 0x134c05486d300de 0x42425a837b0296) (w 0x194c27f84fb12c6 0x195c4ad8f8d028a 0x77c47c889d0162 0x18640ab80030042)) (q (w 0x32632b80208163 0x43e07a80230395 0x2c603080b10f99 0x388c1e481db1c59) (w 0xefc21481fd084e 0x194c2c48559191e 0x840ef80c9022b 0x2c4064c1570006))))) (q (q (q (q (w 0x4ec16e89f88277 0x2c600180b10ab2 0x10ac1078c9d0cf1 0xc01081df0162) (w 0x32437c802182ae 0x3f4010c02114e6 0x32604080208163 0x153c2b78a3d18d1)) (q (w 0x6c0b78653077e 0x77c20b851f0cae 0x55c01081750162 0x83c06485590006) (w 0x5d405884170a3e 0x1e02058c0210006 0x2c433b40c98036 0x2a2010c0210036))) (q (q (w 0x30a438d40b1886e 0x157c30c87cd0277 0x52603081438042 0x1b1478f80c716c9) (w 0xde426986d30d12 0x2d92063c89d021a 0x14640a582690172 0x1c6a0a7c37b021a)) (q (w 0x26ec08f41519376 0x5c664584da82ab 0x199c320845107a9 0x1c5c3b0869d0c5a) (w 0x118422e828f014e 0x2a4734806f15aa 0x258c1bd8dc5014a 0x22744a085710ca2)))) (q (q (q (w 0x5ce47c830b125a 0xde478f8a430575 0x370a0bac89d021a 0xf9a0bcc8f9014a) (w 0x163c2a48acb12ea 0x16942da841b0bd2 0xa3c05387311be2 0x2b5413087dd051a)) (q (w 0x39a40378bcd02ea 0x258c1bd81790152 0x227447089410ca2 0x23e41858955125a) (w 0x6e42a881730956 0xc010814902ae 0x1314309825482f7 0x5f625784c30a8a))) (q (q (w 0x8dc30280310115 0x19ac0d582e31042 0x5f406086f30f6e 0x29c38b845d08c2) (w 0x2b543ee828f0526 0x2f34037826102ea 0x5e41bd80a91cd2 0x25040ab865112c6)) (q (w 0x23e4185889d1076 0x5cc0bd8b890956 0x24b40ab81b90292 0x2da2045c96f0042) (w 0x29e24181551902 0x1b2422b8af919f9 0xde40ba82bb00ba 0x255444e87dd021a))))))))) (q (q (q (q (q (q (q (q (w 0x25043ee814f1cd2 0x72a060c89d1076 0x1cac569414f86fa 0x11640f485a500ba) (w 0x163c64e85810836 0x1c7c130417387de 0x10e438d86d31a16 0xdec06081730a92)) (q (w 0x255444e865112c6 0x39a42a888e1014e 0x84001814f0152 0xbd421185a48183) (w 0x56425187310232 0x2a9402e89cb0b72 0x1c6c0088b310b0a 0x53c0548e690532))) (q (q (w 0x5442a880c112b6 0xc275808b089a 0x6e441d89410292 0x2554496889d02ae) (w 0x1ac43f40118042 0x1c6a045c96f0022 0x4404589f90dda 0xcea008c0030292)) (q (w 0x1f0c44f835b0a32 0x22e44780110ca2 0x120c3a38a45085d 0x5240458a5d09d6) (w 0x223c77e80210006 0x4343bc408b9112 0x30634a832d082e 0x18dc2a385031a25)))) (q (q (q (w 0x1a24369870d0766 0xd6c06080a915be 0x120c04580110ca2 0x466001814902ae) (w 0xbf423d80c101f5 0x55c08c88f31a6e 0x3ee04581490042 0x106c38680e71371)) (q (w 0x1bc0ae8b410d12 0x19441ad814b0152 0x4240088af30116 0x2e425f83e90bc2) (w 0x524001848301f6 0x10d42e28df081cf 0x136c3998d390aaa 0x1a5c57c87130dbe))) (q (q (w 0x1b2c14784750f46 0xcfc1a083390d92 0x8c4240835f198a 0x1f2c17e814b0152) (w 0x39c476881b11e6 0x14f42f08af30212 0x55c18f80fb0172 0x22c00880210ae2)) (q (w 0x52400184830bb6 0xbdc54980b681cf 0x1d1c34a81f90ca2 0x72c4a540fb8906) (w 0x2d2c56f41199596 0x2c9c33280b90982 0x140c2a485210a4a 0x1d1c3288a830232))))) (q (q (q (q (w 0x2a440e814b8906 0x1d1c01080e701f6 0x39e0a480030906 0x2a9a02cc0590181) (w 0x164054896708ee 0xdec0ab87d1021a 0x2e40f4881e80b3 0x163c1f98b270b02)) (q (w 0x2a42a489670462 0x24bc02c80fb0232 0x39c49388c90ca2 0x840ab84830e8e) (w 0x16604581490006 0x1e02045c0a50151 0x1a6a02cc01100b2 0x1d1c50180a58396))) (q (q (w 0x1e040ab82f10906 0x440a4865d0006 0x1cc14a405980b2 0x3f402c407381e6) (w 0x30630f801280b3 0xc060805913f1 0x16602c80110292 0x27e2073c5e1002d)) (q (w 0xbc454140c18182 0x3ee053878081e7 0x52402c815701e6 0x72a02cc0110006) (w 0x16406040fd943e 0x4600181490022 0x52c1ad89070f89 0x22ac00181490ca2)))) (q (q (q (w 0x8445888830462 0x6c40ab8d41114a 0x4445b87810022 0x32400888ab1b56) (w 0x3cc07d8011116e 0x22dc0ab80030292 0x460088a730022 0x1bc14c809315a9)) (q (w 0x256c07a80a91cd2 0x1864557889d0cae 0x195c00840598abe 0x32632980108127) (w 0x1be401080590021 0x14740a2866480b3 0x1d1c08c80f58a36 0x34a07dc0f30906))) (q (q (w 0x264c234826100e6 0xdec4aa84d30da6 0x29744f08a4d0c3a 0x32407d801711ce) (w 0x3cc00880210126 0x34e0ab800300b2 0x1e0407dc65301f5 0x55c02c80d3116e)) (q (w 0x16600880210006 0x302437e40d38102 0x2a4037829919de 0x25541bd80730b6e) (w 0x239c52e89e104c2 0x55c079861d149a 0x6c00b817f0a3e 0x34c02086530cae)))))) (q (q (q (q (q (w 0x55c001801100b2 0x6c00b89e50042 0x31c7a1405980b2 0x147c00b861d13c2) (w 0x3cc05380110042 0xc0a1805902ae 0xec73440738126 0x154436981cb0872)) (q (w 0x25540a8837b09a6 0x18745268a5d13c2 0x55c07980a7002e 0x1640a1809300e6) (w 0x279406480030042 0x55c07980a7002e 0x86001814300b2 0x5fc30e8f7304c1))) (q (q (w 0x29c00b8021109a 0x55c02c814301e6 0x298429e40218006 0x1b40ad80b90ed6) (w 0x4c07a84fd0212 0x444fc8f410182 0xc0a480f30042 0xe0108a7302ae)) (q (w 0xa008c01313f1 0x3182001c02101da 0x2ab468440218a16 0x2a201dccf900ea) (w 0xc4a6405987c2 0x1ce00189dc80db 0x342203ac11d0949 0x31e2f0809381c2)))) (q (q (q (w 0x32605c80cb01cd 0x360419482d70039 0x1742065c0e103ee 0x27044e340d39efa) (w 0x17442a18d0912b6 0x258c4f6865101a6 0x194c49240d38006 0x3ee43298e2881cf)) (q (w 0xc328861b132a 0xec4d040f581a6 0x186c073861b13d6 0x39e16b8c268077) (w 0x34c32880030075 0xc06985af01ea 0x34e1be80a88077 0xfa44dc841b1681))) (q (q (w 0x4a459384bf0a92 0x120c0ab80c70126 0x32c10c8e648127 0x17403787010152) (w 0x18ec32b892d025e 0x1a07ac44d123e 0x3b34172829f0546 0x2904369876518e2)) (q (w 0x25fc23d868b0d12 0x1e08e837b1462 0x96a086c66f1361 0x57437080a90046) (w 0x25bc00380b9021a 0x55c18580f512b6 0xdec47089410b32 0x227448f811d0076))))) (q (q (q (q (w 0x1e6a07ac06d089a 0xdec4bf868b0aee 0x31c40518136821b 0x1b4c3b2835f18de) (w 0xdec34586891482 0x17419a40a3823a 0x434094c0a302ba 0x227448f811d1282)) (q (w 0x4a4003410d8616 0x3d447c810d12b6 0xc2c4a0806d0b32 0x227448f811d12e2) (w 0xc4f680030076 0x277408e8d9281eb 0xdec42f89aa821b 0x277432b8d93023b))) (q (q (w 0x2654223815c8253 0x2a0c0f2412f80de 0x2a432e80230c76 0x27741bd8129025e) (w 0xec07a810d0c76 0xefa097c00300da 0x28c0ae805d155a 0x186c7dc8931000e)) (q (w 0x18ec5418599132a 0x27740948d930616 0xec001810d025e 0xc4b8806d01ea) (w 0x3d626680a8800f 0x1e001800713d9 0x1b8447c89c10e35 0x11ec39d80a30f16)))) (q (q (q (w 0x247c1888ae30152 0x243c1bd830b1282 0x18cc603868a8147 0x4361bd8a3112fe) (w 0x22b43838b3b1295 0x16dc08680b91362 0xdec31d8657132a 0x338a086c61b122e)) (q (w 0x1e0c0548c9306fa 0x16dc1d882a50532 0x4347dc8657132a 0x186c4688917023a) (w 0xdec3a4890f0146 0xec001807300ea 0xc4f6806d000e 0x2a2003c00312e2))) (q (q (w 0x424063403b8196 0x159c2b2863e80e7 0xc03989ec80eb 0x3f0a039c00700da) (w 0x139c7dc80930196 0x55c0798d091426 0xc03989ed0906 0xc4b8800700da)) (q (w 0x13bc605860c800f 0x1a2c3448a7f0e1a 0x2c9c301406d8a12 0x1c4f340738906) (w 0xc4f640078006 0x27b2001c0070036 0x2d242a940078036 0x7f473b4093847a))))))) (q (q (q (q (q (q (w 0x31e0be85468147 0xd1430b806b0b8d 0x195479b40cb8cb6 0x196464c40f38a12) (w 0x196c065834510e2 0x4360fa86b48197 0x18208ec1cb023d 0xd144fc411f868a)) (q (w 0x2a4367811c8253 0x11cc2a581c10836 0x2da4437887900ba 0x4a400981111502) (w 0x47c06585710172 0x4be1a2886310d2 0x13041a280f30a8d 0x1c3445380f3887a))) (q (q (w 0x4c437897f0d12 0x47c065812f13f2 0x2da2097c34510c6 0xb7407ec48301fa) (w 0x47c06583450252 0x2a4343897e826f 0x1c5c3ed86930ce2 0x3cb42a180f3138e)) (q (w 0x15644db861f12b6 0x1ac45383451d32 0x47c09b8129025e 0x1ae1a28f410196) (w 0x932065c0d70239 0x3b403540d787a6 0x1ae1a28971068a 0x2872028c00d00a1)))) (q (q (q (w 0x662041c083043e 0x1ac1a28b4d00d6 0x3ce12080a880d7 0x2a208fc1f70151) (w 0x2804054412983f6 0x1f603e80a8825f 0x2a209bc2830151 0x7e405441438516)) (q (w 0x52615680a8828b 0x2a203bc0770151 0xabc054414b83de 0x54657f80a8829f) (w 0x268a0acc27116dd 0x2a14054415b84e2 0x5d62ad80a882e7 0x33920bccce30151))) (q (q (w 0x9c467b417b84e2 0x5fe59c80a882fb 0x2a20c0cc850151 0x1b94054418397f6) (w 0x61e14080a8830b 0x2a20c6cd810151 0x376c05441919cca 0x65e50280a8832b)) (q (w 0x2a20cdce930151 0x28dc054419d9d2a 0x6966ef80a88343 0x13420d4c27108dd) (w 0x369c05441ad84e2 0x6de12b80a8836b 0x2a20dcc2711061 0xe0405441bf85ce))))) (q (q (q (q (w 0x70e13883888383 0x2a20e6c5530151 0xc6c05441d3996e 0x75e35d80a883ab) (w 0x2a20efce7d0151 0x9c446e41e38d82 0x79e12c80a883cb 0x2a20f6c1ed0151)) (q (w 0xeb405441ef9392 0x7de36380a883eb 0x2a20fcc27113bd 0x9c411741fb92c2) (w 0x83613e80a883ff 0x2a2107c2a10151 0xd0c0544217862a 0x87645780a88437))) (q (q (w 0x2a210fcd8b0151 0x18e4054422b8b3a 0x8ee34a80a8845f 0x2a211ec2710595) (w 0xda405442418e06 0x12602480a8849b 0x2a2127c2711051 0x80c05442518562)) (q (w 0x7600e80a88407 0x2a212ace8d0151 0x352c054418f831e 0x8e01180a884af) (w 0x3bba12cc271102d 0x24c054425b84e2 0x20e04180a88127 0x2a2082c1050151)))) (q (q (q (w 0x43c05442658d9e 0x25e04b80a8821f 0x2a2134c99f0151 0x6c00b406980d2) (w 0x1461e980508153 0x10ac71f8bf5074d 0x7c0ff811084db 0x85435a41ff8ab2)) (q (w 0x1ac0018ad084df 0x9ce035800284e3 0x12e2db83850095 0x66213ec27f03c9) (w 0x1f9a0ccc06b0006 0x1ac001819900b2 0x1ac001899c8503 0x3d410681a08507))) (q (q (w 0x79c68480f5823e 0x6640288283009e 0x8360cc804e80a3 0x146028828100b2) (w 0x16619685350d55 0xa0603580030725 0x834143c1e70165 0xa060288281160a)) (q (w 0xa042af803d00c1 0x13c703403d80a2 0x25c52f428180d2 0x14401e82810fce) (w 0x25e0cc806b0006 0x5142994289841a 0xa0404b8b050512 0x1ac0018051007a)))))) (q (q (q (q (q (w 0x2c14299403d8332 0x1240f3816a812f 0x24c1a381ee8093 0xdc39183491926) (w 0x5bc02481451526 0xdc1348722806f 0x1260358199020e 0x24e0cc82731699)) (q (w 0x12420f7cb05050d 0x3d60bf81e701ea 0x414132869901c9 0x24c0288c9f0856) (w 0x2ae432b872481cb 0x39402c880706f6 0x2a4c0d887e904e2 0x19440358003028a))) (q (q (w 0x7bc0498051007a 0x1f3202cc0510126 0x51402c855f19e6 0x381a02cc0510126) (w 0x34c36840e581ea 0x164035800301ca 0x25c0288093007a 0x514035800301ca)) (q (w 0x24c01e805100b2 0xde32b803680b3 0xdc04186570091 0x5bc01e806b00a2) (w 0xde0cc8059020e 0x36c11089a70259 0x12651a89ec807b 0x27b2028c20d0505)))) (q (q (q (w 0x12414181991646 0x287c39040498506 0x2a046568159010a 0x186452f83f9087a) (w 0x366a02cc7e7100a 0x29c32888071826 0x20143f3861914be 0x1fa43f580590fde)) (q (w 0xdc03580030092 0xdc02c8dfb0332 0x1ac00181990092 0x20e00d8a5e80b3) (w 0x166035800300b2 0xdc030824f13f1 0x26ec3a940858092 0x1640248ab70ab2))) (q (q (w 0x2a0403c89c48127 0x3dc430c87cd125a 0x16402480850126 0x664027805880f3) (w 0x6b41e98752810b 0x164024898f006e 0x12406f87548127 0x51a049c09300b2)) (q (w 0x1f3204bc0490ca2 0x1e404280970126 0x1f34470815480f3 0x12403c855f0c32) (w 0x33ac3a94079810a 0x299a049c6511506 0x25e06f8a8100fe 0x2cc41fe807f005d))))) (q (q (q (q (w 0x187438d81fd01b6 0x1640428097002e 0x42c38b402f8092 0x1e4049802e814f) (w 0xbe02c8049010a 0x5f203cc259078d 0x2a0403f827f012e 0x12401b861d002e)) (q (w 0x1f3403c407f80b2 0xbc02480370236 0x396a03cc07f11c2 0x2b54369805d0ec6) (w 0x29341bd85b718e2 0x256c14c8653012e 0x1e4792865712aa 0x1fc44e887f116e))) (q (q (w 0xdc0cc806b005e 0x1d4a017c0590092 0x5bc602844d11b2 0x66402c802f020e) (w 0xde1798546805f 0x34b2024c2eb0095 0x12e035802f0006 0x326202cc465155d)) (q (w 0x16203cc02f0332 0xc044444059805e 0xbf4662407f805e 0x1ac4448c8d00fe) (w 0xc346d64085805e 0x25e02c8f888127 0x12c04b898f0e29 0x166776807900b2)))) (q (q (q (w 0x2cbc1aa8247030d 0xee03e803a812f 0x83c11140d39a12 0x34c03481450336) (w 0x12c02c807900d3 0x34c23288e681a7 0x1f450140d3805e 0x6ea03ec0b30b9e)) (q (w 0xbc68c40b3805e 0x1d1c6d940e580d6 0x3fc2f040f58906 0x36b4186808505fa) (w 0xbc035888900fe 0x1e406f81110532 0x16402580d301ca 0x239a03cc4650166))) (q (q (w 0x1e603c8465005e 0x21ec02c806913c1 0x1a6025819900f2 0x265203fc73d00f9) (w 0x24c3ec40b380f2 0x254c799841f0042 0x37c07a81111236 0x1ac459819910f6)) (q (w 0x278401788f51132 0x12c03c80590166 0x1a64c2802180d2 0x12c464874f00f9) (w 0x1a40cc802110e2 0x1f440d78cc680f3 0x249c1188dad061a 0xa6406f80f50222)))))))) (q (q (q (q (q (w 0x1a403c89e31252 0x21c4447806b1156 0x12c02c80210332 0x1ca43714021805e) (w 0xc8a025c29918e2 0xcb40f486c51e16 0x3b340e789ad0da6 0x110a02cc2310532)) (q (w 0xbdc04b4069805e 0xebc7c28cd500e6 0x4c24180df1c76 0xbc0cc806b0956) (w 0xa0c4a6802113da 0x1d4c06d825680f3 0x4b410f4093833e 0x24c2558e3b0ea6))) (q (q (w 0x1444f684ab1c76 0x1e603c82830042 0x69c049c7ab0ea5 0x13643a48398812f) (w 0x120c06f853d00e6 0x9dc404890e80e7 0x3ec44c9852313fa 0x17dc1db87530da6)) (q (w 0x1740e18cd5065a 0x840cf8efb177e 0x27b406f89dd005e 0xa641418051129a) (w 0x1ac4f38079132a 0x34e30d8e248167 0x19c1ae8d1714f1 0x1b1406987831b96)))) (q (q (q (w 0x2cc0568ecd0da6 0x37c03982990a6e 0x3ee44f3899513ba 0x84035894d13da) (w 0x1441418079005e 0x1ce00682cc80a3 0x43c2d0405180a2 0x1dc06d80df0a66)) (q (w 0x514010802f032e 0x25c592407780a2 0x8408a83c680f3 0x38402240b380a2) (w 0x1f9c30c8e09015e 0x840cc880514be 0x2be028806b0006 0x1dc03e80df1b79))) (q (q (w 0x2bc028802f041a 0x1dc03f887a80ef 0x1de0288199015e 0x3a443fa804b1e29) (w 0x1fc430c8e0901f6 0x1f9c40087e90fd6 0xbc0cc880514be 0x1ac00180510042)) (q (w 0x44c662404b80ee 0x7fc1bc886f1d66 0x27e414c87c10026 0x2194431800900c2) (w 0x229203fc19900d6 0x1fc017806b00f2 0x8402880770096 0x25c2348f3c80f3))))) (q (q (q (q (w 0x2be0178aaf00fe 0x1fc52e853700d1 0x2bc059807e80d3 0x8402880770096) (w 0x12c04b807e8167 0x25e010805100ee 0x1b140f48b2d06b9 0x44c03386d314f2)) (q (w 0x1e1448c837919ce 0x6f44d640d38fae 0x166118829900b2 0x34c02c83791cb1) (w 0x16614c8199010a 0x37bc19585f70afd 0x3ec401380250e8e 0x67c77d8db3177e))) (q (q (w 0x8407a80df00b2 0x25c6de80510ae2 0x1e405780690166 0x144010802f00fe) (w 0x2b5202cc04b00ee 0x25a442a8f33008e 0x278407a8537078e 0x21ec45988991ee2)) (q (w 0x1ac03b804b00b2 0x144010802f0332 0x20c010c05101ae 0x24a023c06b0006) (w 0x84083804702de 0x187406640478332 0xbc00d8dbc8097 0x6c4f080470042)))) (q (q (q (w 0xc3f740478042 0x14a4054405180d6 0x63a010c021008e 0x2b646af40478482) (w 0xc406a8a3f046e 0xc3f380211a12 0x8202cc19900d6 0xc74440698ca2)) (q (w 0x120c08c407780d6 0x297c19d85030e4a 0x1fa4402880706f6 0x1ac00187f70fd6) (w 0x381c0348079805e 0xc02c865700ee 0x357a03bc02100d6 0x3540188a3f046e))) (q (q (w 0x8402c804d00ee 0x1ac00181990fce 0x382432880788063 0x195c40280598c32) (w 0x1de03580030042 0x7f41dd82f901e1 0x195c03b8c6b0e8e 0x84018828314be)) (w 0x1ac00181990fce 0x63 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12886425631),(2,297137347494770285183347638311),(3,1884193),(4,123707273224246),(5,98967590600839),(7,9664774160),(8,120408737988662),(9,986406528108871734),(10,123159127916659),(11,1753174),(13,1761313),(14,833264898251276334),(15,1058472920454586482),(16,1966266),(17,1058469619772219438),(20,1080982120619196528),(23,1695930),(24,58639765160767747261603872),(25,1008924524702572689),(26,138551485317234),(27,4237620726065064683823065261805323755931107360),(28,1080969474356666432),(29,7932924197847151034414),(30,8043618186284040855687),(31,995415378846400626),(32,864778000343646241),(33,123158188507169),(34,131956899070086),(35,1085468125242122286),(36,500916415729224516758209594190558925291554),(37,1008911879311646753),(38,8892371075658583056529),(39,12215115830),(40,13087752350),(42,864778000075259937),(44,596754805644352149571638657054),(45,8276094665860160089348510792810521),(47,132503030833198),(48,1491059),(49,1072086299564918101250582765585),(52,2072762),(53,1581242),(54,710642567847198789508945674266),(56,981902929555538035),(57,1884355),(58,208915598712892),(61,3925101312742167678799194081404364583195639833),(62,8523269560997508202542),(64,942113),(65,10603470878),(68,873804443132731438),(69,1085494516071407662),(70,263409090406047136186487045656971166531104220813475872),(71,842273747042017394),(72,132503030603822),(74,102815948431406),(76,1085460979356147758),(77,842268248410013742),(78,50184320121860138040179832348880232454),(81,1044962121572868231),(82,986406527840600178),(83,480497645619706956167812220016184139268128),(84,704545),(85,596758131850837802953248538738),(86,1035913680564756539),(88,1040455772025577518),(90,1080990919329636398),(91,1135013770805952626),(93,15089589791725851959306),(96,120408738046066),(97,963870386419859479),(98,126458871070816),(99,263409090183035599982172552130523957984085425042743310),(100,8080367521303252688919),(101,8523364149786171351191),(115,824258247879999602),(117,8523364138790316728434),(118,1490977),(119,123159128227953),(121,129205167022126),(122,8523382168581989195890),(123,166029410197518),(125,38884604670466447118377108465377329266),(126,8523418199580179292274),(128,8671010166568365080690),(129,15436218384),(131,12214255649),(134,1040430481513177223),(136,1058472920454709362),(139,7158183480145870897266),(142,1040449725315694726),(143,100616522227758),(148,127004801294382),(151,1044962120431624238),(153,58034269075629479643529248),(154,1135009922716500082),(155,96768433111086),(156,5111707024241493631745852722085920),(157,1040455773166428280),(158,138553901629564),(159,4766938251352913992966193431134343),(160,3752698912905893307607043270770714),(161,93469629595694),(162,127005875298350),(164,106114751733806),(165,127004935774254),(166,131956429406323),(167,97318121644078),(168,93469830922286),(170,8523413693780991688887),(173,69520134538887692943245359),(176,126457663111246),(177,264949393471234821048244518918),(178,8043748803868984664179),(184,69823546734048450155397273),(185,1085494517078237230),(186,68613440138141325228826670),(188,106662158450734),(189,8523413684433464639535),(192,1040428282355720238),(193,106664440447022),(194,1058448727910498350),(196,871582331471207838678326116464),(197,1008911880117420065),(198,968374537145081902),(199,1085458779393286190),(200,1085460978416599086),(201,1008911879848984609),(202,96767157788718),(204,1523767),(206,8375664084310824402990),(208,932338592495231022),(210,8855477611151603597358),(212,69520134534365949092315183),(216,127005874454574),(218,1085468126920122414),(219,6936818037214422122542),(220,1053945129088532527),(223,1044962121572474926),(224,968374537145376814),(225,8486326530504804917295),(226,13020487814),(227,13020520582),(228,277331515939561726010775109666),(229,1859718),(230,810742502202130478),(232,981870488727281691),(233,1058448728715903022),(234,1080966727187955758),(235,1040445324785672238),(236,13020602502),(239,1040432681274720302),(241,72844680538322124657705006),(242,8523413693780991590447),(245,10847144912192706764806),(246,6899793932026177134622),(249,8523287577596651708530),(250,7637825843261164797998),(251,1085466478256726062),(252,69520134538887691735285807),(253,8670811988390463815726),(256,102816619053134),(257,71032878246906565814698030),(258,4462667443767338282014475365326993),(259,131956429406342),(264,1072111387911702669827462397966),(265,127006882013353),(267,9298240006267967332398),(268,1400966),(269,842273746303639598),(270,1085494518957006894),(273,1080990919330046118),(274,106393736979084699435794462),(275,1013412731167154326),(277,69823841746828046554710062),(279,9597550638),(282,8523391177432659148914),(284,10994736881380184383498),(285,8892371076209278074926),(286,623992510446623662559942557743),(288,12282290222),(289,68010010331576579684229254),(290,128654404575279),(292,127005875331206),(293,626465971271593633750669525106),(294,118210050646062),(295,71032915266509249379713071),(296,1085494515131858990),(297,386577386038335460941741772061737450971162),(298,1040437628204556334),(301,127006680727599),(302,846779546632380530),(303,842273747243212914),(304,14362476560),(307,1597543),(310,9298240006267967594703),(311,101716906573991),(314,11142342363015744405542),(318,8523364149785366093871),(321,15436562590),(322,1302583),(328,1040455771018895529),(333,8338910223695779127410),(346,1013410532143874201),(364,102816485367922),(365,102816619585650),(367,100067639189619),(368,594281647309348227890413748339),(374,279798327561762288056119066655),(375,114859759342597481028821024),(379,115461137539186),(383,1288114707726852110),(393,14508844018487257410486286),(395,23878683261842879380979743),(398,842273745968218226),(403,1139533864853045312),(413,37783396411922745173442592),(418,1581239),(420,1008911880251703329),(425,1008911880117485601),(432,129206978830456),(447,1035941176207614049),(453,869297544567799922),(459,1139535512979595432),(472,309521583996838996413585424416),(476,11806479192865420779552),(477,123159866613912),(478,106665245892742),(479,1135039063264870534),(483,1058472921126355058),(485,10588994101595125514272),(499,116561924391106),(501,1139533863912595520),(509,1040449175492542598),(514,34155069282441135797829663),(516,896319142465953906),(517,57127316186261854995341326),(518,1135030266030391389),(520,1008911879848075288),(521,981850696645730379),(523,1277980),(526,842273745229897842),(530,972895729294164111),(534,1040432681274703918),(535,8634062633025789968498),(537,128657491869899),(541,264946977058585738679398121486),(542,127008090284239),(570,117269494144196338226946082),(572,1017933376915914866),(575,118211795902578),(577,120410953375858),(578,119861130461395),(583,12765583798204147130397),(584,1085496715832770674),(585,14362787999),(590,1032495794575179479632694444058),(591,1288112508703596558),(592,34458075608697675058839570),(598,1753143),(604,128658296979562),(611,932345738851205255),(612,70730241089731879131857010),(613,139104328728720),(621,977399330331181209),(626,32342344752912628957028366),(634,121510397894811),(638,990912328974418034),(647,1058448726903808046),(657,1013429227600052418),(660,1597527),(664,70730683852144038261678232),(667,1013428125940572305),(668,72544072541012140537995378),(678,127007485648942),(684,129208120270962),(686,15436898419),(687,15705333875),(694,98968060395688),(697,1621361843598065703),(707,43221496380180544797007894),(709,105565331324985),(710,14497112150),(712,123709488128120),(714,8892393619497323724968),(715,131957033337000),(717,8080516178031825715357),(724,76471457997162163891142791),(726,842273747646120104),(736,1032495794575179479080858001434),(737,297135835857889432578000748568),(739,131955221250145),(740,1040449724912812182),(742,76473229078270016700874946),(747,1080994218401956011),(751,8523238036351483216022),(752,986406526230118514),(754,12282019904),(759,842273747108937842),(761,98967590625448),(765,134155586650226),(766,134154512908402),(767,1823976541990764550),(774,12987070831177367224352),(775,13724918087124272185396),(778,9334903784442890092658),(779,15033966688),(802,846779546564870258),(805,19647110820264355939172366),(820,128657223237738),(821,15089887040847405711394),(825,534855082268526168386226962446),(826,19647073926784454924361742),(827,14362869824),(832,118761685827751),(833,3416349),(834,3514653),(836,3383583),(840,36269877760486248263516184),(841,3547423),(845,1017933926738837618),(847,1085496717980688557),(848,3186983),(851,3350823),(852,3186987),(853,711652308370792478),(859,3481903),(866,3383611),(876,8296297847301297351307029624668192),(878,3547457),(883,3318105),(885,15052993577442286829597),(888,3383631),(890,2535548817784198423395765091368994),(892,12885844032),(898,968374537145335943),(899,3514715),(903,117660630065216),(904,118211392626734),(905,3514721),(909,1097848),(911,127007485730951),(917,2973999),(918,356564513825135201233100308512),(923,8855270421928506237040),(927,8301854571868054609943),(930,112736502093620529255030818),(931,1040449725516931207),(932,15705358563),(933,123159664853081),(936,1080990919330029703),(937,106664910119046),(940,3416445),(945,3383659),(956,19647258430245742634549270),(969,1058451475145834560),(978,8671010155020405497970),(981,824246703410520199),(998,1753203),(1001,1085494518957351078),(1010,1053962174002225353),(1017,1040438178832703545),(1029,12322780866295170981919),(1031,12214911030),(1034,12885999680),(1036,11806208973589243494429),(1045,986376289995956359),(1047,842273747780182166),(1050,8634116677871190270156),(1052,109412398870107956041179215),(1061,122105197422654854925770786),(1063,824246703410585742),(1064,131957033476273),(1067,1855536378965327904),(1078,15436791990),(1086,23879015370789649801011222),(1101,8265006121920630620221),(1114,117657408643151),(1130,124259109585010),(1133,1017928977057505394),(1139,14362984526),(1144,126458468417626),(1147,127008023109647),(1150,14631485530),(1156,1017933926604423282),(1180,9298212975316300472413),(1190,1884275),(1195,113261912399969),(1199,842273746773524594),(1204,1080969473349263407),(1208,1884342),(1211,1040450275608289430),(1217,13024266107226715193376),(1218,15436873824),(1221,102816485294234),(1223,8523233532200489115763),(1224,34154552733070276633559054),(1225,3383599),(1226,16108011632),(1230,15436333086),(1235,824246153520488583),(1240,1059731987518848873676346228762),(1243,15704965226),(1246,34156139382775536758947882),(1255,846779546565165170),(1256,11806425149669892284448),(1259,7932924208287813410846),(1260,9298176944876993699954),(1261,117661637238967),(1262,15436562490),(1264,16107880560),(1265,15034138720),(1267,15436611648),(1268,1040450275608043655),(1270,1884374),(1276,1753270),(1277,1017933926738862194),(1281,13020586118),(1285,968374535870169230),(1288,8634098661821265535126),(1289,986406525491798130),(1293,10551974489564368805902),(1296,8597025012095827361942),(1301,37783211944482009621430304),(1302,1139513522008596634),(1308,792352958149339777467081490464),(1316,14765744323),(1318,16913186940),(1319,13825917006),(1320,1135031363327901810),(1323,9298176929482153582706),(1326,14362820666),(1327,14362591262),(1329,12215107614),(1330,1135031362992357490),(1331,118209782136966),(1334,14430003350),(1335,842274297670066290),(1336,1099002566443196530),(1337,12886392896),(1338,15033876576),(1339,842274297670320242),(1340,19647258394225192422604814),(1341,76170960554222431746990194),(1342,1139534962686836850),(1343,3416411),(1344,127008023109774),(1347,1098993770350174322),(1350,8670816494190054449266),(1352,1049459124130234482),(1354,19647110820264355939139598),(1356,1139534963089514610),(1359,14508844000472858901004302),(1360,968374537346556018),(1361,1135030266030686301),(1367,13825368142),(1372,37783211921949166198521888),(1375,8892389092256384262289),(1376,972895730301067417),(1377,9298176929482018971762),(1378,102816753819802),(1379,1135009922716582002),(1382,9335110950026084720754),(1388,100616656593031),(1390,7600878300365559554063),(1391,10551893420373096783894),(1397,842273747041992818),(1398,1058466322848465038),(1399,846779546565034098),(1400,1139543212648317098),(1402,842273197286178931),(1409,3416427),(1412,14020088508102268911676),(1415,856725237389661394958237040666),(1417,1491103),(1418,1058469622188712090),(1422,118211594215559),(1425,118208171393078),(1431,105565532823704),(1442,129207314800838),(1452,11806479192865420607517),(1456,32342381650910976496230442),(1460,1040449725517127830),(1476,1085494518957400233),(1480,1053962173465329862),(1483,29319845736440270149992480),(1489,4612122915974116999197),(1493,1013430876934185105),(1494,127008761307271),(1505,67707778953249512037597367),(1510,23878683284360327426474001),(1511,1085496717980950733),(1517,124806851977367),(1522,104576695564619044209549341),(1534,9298140877039728304144),(1545,9298140884736309698590),(1546,29319845722916825407553565),(1552,792357796324418850233786949664),(1562,1040455772226904199),(1563,127008761258150),(1565,138554908508349),(1571,309517351944682983435171766286),(1578,932345188155777078),(1589,1040450275608289415),(1612,1080977172481187894),(1623,15436529779),(1624,139098825031710),(1625,711654512695975969),(1634,19647258443765338347929626),(1636,9298023808193931870364),(1641,12215091228),(1643,8486470663288824971398),(1648,873798944500736151),(1668,1884294),(1677,1080987069697228864),(1678,927828394320977935),(1684,87421443252359),(1685,1008893185533534238),(1686,1080987069696950302),(1689,1080987069697146934),(1692,12987070831177165439005),(1695,824246153520562329),(1700,986391134678106271),(1706,837748702038319162),(1720,1008919579114733632),(1725,102816753819818),(1729,121510666354899),(1732,1139539913509134509),(1738,1008925627704213656),(1742,37783396411922195417620512),(1749,1080977173152276544),(1752,123158389186577),(1753,118209782210694),(1756,968374535870095503),(1759,968383331963191431),(1761,79172891058255),(1769,123707943944256),(1779,711647912471945246),(1789,132501755133982),(1793,1008919576833032222),(1796,129203220455454),(1801,106664977424518),(1802,1135020365459718241),(1804,1035907085978312783),(1807,13356005721448725102634),(1813,824246703410593945),(1820,98967590600824),(1821,107214665932886),(1827,968375087236792473),(1834,124806650757288),(1850,1008893183251431441),(1858,15237573604870793191453),(1859,968375087236694151),(1860,10604142622),(1864,1040418382992457758),(1872,1008879988172398617),(1876,309517351501898090115840081937),(1895,981871590654828571),(1897,23878056036510077672480790),(1923,128658095661223),(1924,8296446400106602086429351135739938),(1928,138552827887740),(1938,1053944575439527979),(1942,14631223386),(1947,16912924796),(1949,12214992912),(1950,9664618512),(1953,14362574876),(1957,16107618416),(1958,126456052252696),(1970,1134992876058189917),(1975,13577312604388730609711),(1976,16107069552),(1986,69521167673662056447795350),(2000,13356005721448724906026),(2008,118761685377159),(2012,15436726350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6cc40280590041 0x16603580030062 0x3843a385c91b29 0x297c02c81fd18d6) (w 0xc40d581b30506 0x1ac00181990fce 0x8432b8e748063 0xc43b4802f0fe2)) (q (w 0x380a018c06b0006 0x11c6844059805e 0x840cc87e700b2 0x8432b806b0006) (w 0x379c0458020808f 0xbc3f881990fce 0x37ec0358003008e 0x11e03580030042))) (q (q (w 0x16608485e11d9d 0xce42a3866b0dd5 0x1b4c23083b30c6e 0x1b1414782930e26) (w 0x1641af8cc50d96 0x36411886570fee 0x8430c8a5f1d22 0x1f840cc87e7100a)) (q (w 0xde401787f10ff2 0xc3f487eb0f76 0x140c112405980d6 0x42476784fd01f6) (w 0x1c4c748823106be 0x186452f8e090d8a 0x1aac40c86d30db6 0xde4023828300b2)))) (q (q (q (w 0x1f9c40280310f76 0xc3f587e90332 0xc041802f00d6 0x117402d400380d6) (w 0x66402780028063 0x263c6d987cc808f 0x1660018047129a 0x205202dc2311799)) (q (w 0xc0b7806b1056 0x34fc750841080ef 0x1e60b7882b0246 0x64c20887ab1d41) (w 0x1ac6b8407f82de 0x37c2f04083805e 0x11c09189ed010b 0x1d4a049c00300b2))) (q (q (w 0x4240a040979a52 0x2147c28cd7163a 0x27b405680df0906 0x1ac04989e713ba) (w 0xc0238059005e 0xc01e8752810b 0x370c30d8e18807b 0x1d4a049c02f1f72)) (q (w 0xee00180590076 0x186c4a88d9d122d 0x27b40198092815f 0x118425040338006) (w 0x123c22e860d013e 0x1a1438387130262 0x1f7448f81d11362 0x2a8c057894112c6))))) (q (q (q (q (w 0x261401980ad00d2 0x279c4ee89ed01be 0xbc03580851f72 0x195c001804700b2) (w 0x36c3a940338042 0x370a034c00300fa 0x1f601080330116 0x3c92042c9a70ea5)) (q (w 0x2143c58bcd0156 0x239c4f1812300fa 0x187445b837b005e 0x293452e806b002e) (w 0xcc02c865101ea 0x1f600180470042 0x24241f38c350ea5 0x3d42ac8361179e))) (q (q (w 0x34e40538c148117 0x2f3413080970e96 0x3d0c7b2808b1e4a 0x22dc1bd807d00d2) (w 0x293452e861d1282 0x3d400b89e311ce 0x1944017819900d6 0x11c010803300b2)) (q (w 0x22d447340698006 0xbc01d807d93c6 0xee0238069007a 0x11c034803d0105) (w 0x22e06f81108107 0x4e203ec02f00f9 0x222447c88fb06f6 0x16c5fe4093805e)))) (q (q (q (w 0x38541bd872d1272 0x16e01780931aaa 0x24bc3bf8ea9124d 0x22c02d888f11d6) (w 0xf401d808300fa 0xcc02c8651005e 0x1a400180470042 0x1da017c0210cae)) (q (w 0x41c001806b00f2 0xd4a019c02f0332 0x1ac019818b012e 0x66401781070006) (w 0x12a001c0210cae 0xc054806b007a 0x195c0178199020e 0x8602880038042))) (q (q (w 0x846d98529002d 0xc0cc8869001a 0x346a010c3570007 0x85c2d9842b0caa) (w 0xbe00180f30aba 0xe2c72a81490305 0xc10b80f30112 0xb45768daa8067)) (q (w 0x22ac3c981430406 0xc0798655005b 0xec019802c8077 0xb600180f3005e) (w 0x342412081a11b55 0x3cc01683451156 0x185432e402d8006 0x25344e781fb05b6)))))) (q (q (q (q (q (w 0x3cc01683ab12e2 0x5dc0f6402d8006 0xa017c0031966 0xe44001403385b2) (w 0xf611f80028077 0xa023c0f30005 0x49c001404b824a 0x166090800280a3)) (q (w 0xa02dc36b0005 0xdb4001406986de 0x1de1b8800280d7 0xa03cc0210471) (w 0x254001407d85b6 0x2261b180028107 0xa049c3950005 0x236c001409586ce))) (q (q (w 0x27e4af8002812f 0xa053c15b0005 0x61400140ab82ea 0x26e04d8002815b) (w 0xa057cac50005 0x295c00140b39af6 0x34e2d68002819b 0xa06bca710005)) (q (w 0x29dc00140e5939e 0x3ce53d800281e3 0xa07aca870005 0x2a3400140fb8bbe) (w 0x41654c800281ff 0xa083c19d0005 0x6a4001410b957e 0x44e5618002821f)))) (q (q (q (w 0xa08acac70005 0xef400140eb81d6 0x45e08b80028233 0xa08dc1b70005) (w 0x2bac00141218372 0x4960e980028247 0xa093c59b0005 0x2bbc001412d83aa)) (q (w 0x8601081328263 0xa099c2010005 0x36240014139872e 0x51e0f180028283) (w 0xa0a4c5ef0005 0x19140014159863a 0x5d657a800282b7 0xa0bbc69f0005))) (q (q (w 0x1074001417d905e 0x616204800282ff 0xa0c3c1f30005 0x97c001418b83f2) (w 0x65e51080028327 0xa0ccc21b0005 0x276c001419b8536 0x67e2878002833b)) (q (w 0xa0d0c22b0005 0x2b3400141a99316 0x6be6a48002835b 0xa0d9ca6f0005) (w 0x93400141b7847a 0x6ee11380028373 0xa047c08f0005 0x4d400141bd8b52))))) (q (q (q (q (w 0xa60148002826b 0xa0e7c25d0005 0x5440e64003945a 0x258a04dc1a90136) (w 0x280a0a8c9551f42 0x1d24436869b0e22 0x2da016ccaf005a 0x2de24189fb13b2)) (q (w 0x32bc014837f0189 0x4ca016c86d005a 0x2614096894d08ca 0x4e4578402d805a) (w 0x67c08f8320825b 0x4b41d480b303b2 0x60c02f80d300b6 0xd1402381b5024e))) (q (q (w 0x253432881128167 0x25c405987491a12 0x104c4aa402d805a 0x4aa059c15111f2) (w 0x2534069c123011e 0x47e4b8802d008e 0x1f40cd818d1a11 0xb408f8749129a)) (q (w 0x6e44f6402d92e2 0x24c2f9402d805a 0x17ea049c1270076 0x194c016411f9876) (w 0x22045f2886a824f 0x21bc00488790f82 0x16e08f805a8257 0xb40118653077d)))) (q (q (q (w 0x8e016865712e2 0x49c4a681130229 0x8e011874912e2 0x8ba016c8d500b5) (w 0x15340e3405b8c32 0x171c30b411f8046 0x142c5b041278cb6 0x26dc527842f1e5a)) (q (w 0x11cc2a889f914ea 0x192420b85fd0bf6 0x1ac092865d0006 0x8a408f8061024e) (w 0x183c41d87448007 0x18fc30f832f0a1a 0xed409580751612 0x1b7438387570766))) (q (q (w 0x168c398872f0ec6 0x10bc2db8f2d083e 0x3d2c79b89b7149e 0xc32989f914e6) (w 0x1ac1b9812514c6 0x8a408f8061024e 0x652001c07701da 0x27e429c83ff0426)) (q (w 0x2240308a030236 0x71203ac0030046 0x1a413181370252 0x132a092c02300ea) (w 0x6040a581f5029e 0xc01981250ada 0x49e03a802300c2 0x1974664861f0011))))))) (q (q (q (q (q (q (w 0x4942b68255024e 0x8bc03480030066 0x8c03a80610136 0x94401381728007) (w 0x47c21789f88067 0xf9a03ac061008e 0x163c2f180570896 0x71c09481bf031e)) (q (w 0xec18385fd08fe 0x71a01dc0830046 0xfc01d85f30066 0x1ac04180030046) (w 0x27e4023843300c2 0x46a01dc11f00ea 0x8c0448a030066 0xce00180610076))) (q (q (w 0x7dc09b81291405 0xc01981a900ee 0x3bc01440038046 0x27e40308653023e) (w 0x57402e80aa8067 0x1cc44de8693051a 0x3cdc4db8e1f0b6e 0x6fc2a8858514c6)) (q (w 0x71c0238229016a 0x8c00181090052 0xce4fc803300c2 0x284c0df85e70155) (w 0xcc0e389f9043a 0x57201dc02300c2 0x3cdc7968a7500da 0x2ac0ca805d14c6)))) (q (q (q (w 0x46410e81bf0bce 0x195c00180950212 0xec01180330ca2 0xce28488568007) (w 0x185a001c00313f1 0x10420b865b005e 0x3b4001402f8096 0xee02280228007)) (q (w 0x4ba02bc08702f1 0x50c013806b8bce 0x1d6001818280db 0x16044288fb113f1) (w 0x4a40c18143004e 0xee01180030076 0xec32881d70069 0xd600180610046))) (q (q (w 0xec03a809100ad 0x1b40c14035806a 0xec01a80230252 0xa4421640038006) (w 0xd60a281a50446 0xd42af805b0159 0xee0118003028a 0x2bc00e817f0491)) (q (w 0x297a02bc14501e2 0x4d420b83870ef2 0x1214327804b005e 0x13d41ee83df0bae) (w 0x160417b83030b2e 0x5fc0c2801d030e 0x15c08480950492 0x68405c832d0382))))) (q (q (q (q (w 0x156403e809f01e2 0x5140d880350076 0x76200ec0230006 0x2c42f981970056) (w 0x20c2af8b890afa 0xc00e8145008e 0x41c3e9402b8046 0x4dc0a3805f03be)) (q (w 0xc00e81450056 0x1ac0ca402b8046 0x3340d08249030a 0xac03e823b013e) (w 0xc0a2801d0ca2 0x6e43e640038046 0x6e4249401d8006 0x6641fd402b8006))) (q (q (w 0x51400e8133089a 0x8c00181b90056 0x760b1827a8007 0x38463582e10145) (w 0x1c12011ca0303fa 0x1be2015c3bf03fa 0xaa017c061068a 0x1840a686530046)) (q (w 0x2642011c94d0f9a 0xae14c8a790092 0xd6349849f0421 0x1439386071e11) (w 0x118c22f85730416 0x258c2db802b1ede 0x255441d89410ca6 0xd430c87410ec2)))) (q (q (q (w 0x2abc14c830b00de 0xc0308571005e 0x3dc44a6814d0046 0x1ec36c40059d12) (w 0x8e018828f0526 0x9ea015c6d30e1a 0x1a9c05d81eb0466 0x7ac00e402f817a)) (q (w 0x7614984750d42 0x1b7400e83370771 0xa4c01780310e2e 0x57456f80a1017a) (w 0x264c037802b0d12 0x11842e1401d8056 0x17fc350809c805f 0x3dc149884b08ea))) (q (q (w 0xbbc3488b588063 0x38e40858f650fba 0x1edc02680d902fa 0xa5c149802b1e7a) (w 0x1be43e6830b051e 0x258c4a0883b068a 0x1a2c3ac86510c32 0x23201dc6890da6)) (q (w 0x9e417583850412 0x1c3401d83b7076a 0x1a3c34486b70da6 0x20ec1a286f90616) (w 0x194430c89631282 0x6403c827a8077 0x11d401886a90002 0x1c6a000c28f0142)))))) (q (q (q (q (q (w 0x24b47b2840d027e 0xca42bc81768033 0x130419684bd01f6 0x18241c18a2b1572) (w 0x18f430384d68063 0x11742a381c908c2 0x264c3ac87130056 0x437386b30d72)) (q (w 0x614782931096 0x1c5c2a384c112ed 0x640188001006a 0x2b7c0ae80b90212) (w 0x176c18585990076 0x188c001806f0ae2 0x20ec1a286f90f9a 0x18644b1892d1282))) (q (q (w 0x130401940018ca2 0x107c40586730de2 0x157c09d401980de 0x1430c87cd0002) (w 0x2abc002865700c2 0x258a000ce89129a 0x16496891f0c1a 0x592018c11d0f99)) (q (w 0xc41fe819d168a 0x157c0aa87cc8063 0x253400080610062 0x71c0ba40018102) (w 0xce1ff80708063 0x5d416f81e10489 0xcc4a640358242 0x1d4c3e680db00a2)))) (q (q (q (w 0xe201dc0610067 0x5bc0b48e2b00fe 0x3746df80708073 0x282c6dc8014808f) (w 0x563e680610002 0x2024c24500d1 0x131c026c0610ea6 0xcc000801500c2)) (q (w 0x12f200ac0610002 0x36fc0238b150a46 0x406e8003006a 0xce3e6804d002a) (w 0x10940388b150a45 0x1f34000816d002a 0xcc06d816d004e 0x122013c001009a))) (q (q (w 0xcac3298b2f1992 0x5b401281bb1d0e 0xcc01387cd01b6 0x540008003009a) (w 0x59c0678030804b 0x400a82b50346 0x196c00a4025804a 0x6000803b004a)) (q (w 0x44b880e30221 0x5400f8970802b 0x11200ac9f90002 0x432885590ea2) (w 0x8a40848122804b 0x34ac03782ed0c96 0xc14c80010266 0x73c037840a804f))))) (q (q (q (q (w 0x9c19686ab0316 0x409980030532 0x9e1a48d1b132a 0x57405c810902b1) (w 0x4099800315be 0x4099800300de 0x9432980268063 0x2202013c0150ca2)) (q (w 0x21cc43887990046 0x3d34498802a8047 0x8c314813d018a 0x1adc369870d01ee) (w 0x2a5456f868f0d12 0x2d643e0402380de 0x1b4a019c8810012 0x73a01ac7c11d0a))) (q (q (w 0x35c06688d51876 0xee000807d0ab2 0x11e013801513ce 0xea413d8229011d) (w 0x73c0ee81db03d2 0xc00080a701e2 0x56c07089ec8093 0x8a413d81e9013e)) (q (w 0xcb41d9837301ca 0x1a2435b86d30092 0x4cc03780310d1e 0x13601d80030002) (w 0x13402bc03b1339 0x9c00a8349008e 0x274401489ec809b 0x1adc3698049065a)))) (q (q (q (w 0x1bc018868f0d12 0x15c00081330006 0x195c013803b008e 0xec0038015009a) (w 0x34ca003c027002a 0x40148003080a 0xd244fc8651149e 0x1a2450d401594e6)) (q (w 0x25043db883b0056 0x9e037861f062e 0x21bc26a89830c19 0x1e64009887f003a) (w 0x3cdc013880d10e6 0x42c58a75136e 0x1c52785710006 0x9e00a8a730692))) (q (q (w 0x1c3419e822d00f5 0x743448a950626 0x21ac3cc887102be 0x18ac406887315ba) (w 0x5c0618f110cd2 0x1c2b88015004e 0x7653983490006 0x8a013c6510051)) (q (w 0x3b4a011c331017e 0x21f434485750056 0x11cc5cb402b95be 0xfa426084bf008f) (w 0xac05c80190ce6 0x21dc4788509083e 0x8c40688730026 0x12e409e80c51e9a)))))))) (q (q (q (q (q (q (q (w 0x584000800300de 0x29cc1a48007002a 0x298c00e886d003a 0xa200cc653002b) (w 0x400184050cae 0x21bc62387c0803b 0x21e444080130012 0x4001806f003a)) (q (w 0x1c00c8a73149e 0x298c07689f9002a 0x4cc6958cb08027 0xcb40f480f0802b) (w 0xc14c89d104f2 0x401340198002 0x7432889e0803b 0x1b4c1938019003b))) (q (q (w 0x1bc34786890d6e 0x4c09980030062 0x4a011c3490002 0x560118001002a) (w 0x4011c0eb0229 0x1d245288048804f 0x5403e8007004e 0x4099800300de)) (q (w 0xd24018868f0d6e 0x12c09040278026 0x34e4306841711fa 0x1c34013874b13c6) (w 0xc00380310d12 0x5409a834900fa 0x2672013c0010026 0x9c52f80010046)))) (q (q (q (w 0x29200ac013002a 0x8a401640238002 0x16dc41c85a30aa2 0x8c4548dd3083e) (w 0x194c09a89e701d6 0x4099807d1162 0xc43458b03002a 0x1fac00380130036)) (q (w 0x1adc36980188047 0xc4037868f0d12 0x6600081330006 0x9e1b980eb022d) (w 0x16dc40283b1133a 0x643ff8653026a 0x195c01480230532 0x4c00080030036))) (q (q (w 0x19dc003c015000e 0x6432b89e08047 0x2a430e80548057 0x4c00380150056) (w 0x1e0038a5f0046 0x1440d78ce102b1 0x279a009c00100fa 0x453980070116)) (q (w 0x294200ac8b70e1e 0xc940f88f070496 0x1f406f85e5013e 0x1c45b80150e1e) (w 0x1a00ac00114e6 0x8e003804f050a 0xae0118013000d 0x6f44c9822904e9))))) (q (q (q (q (w 0x27440f481f10da6 0x275c0148a67013e 0x1f40ab800301be 0x193a016c001035a) (w 0xc0c17b85a71b06 0x7c41aa81bd0272 0x2f6c684809f064a 0x6b4012802d0336)) (q (w 0x8c03e8015000e 0x92a016c02b0002 0x27c1928f07042a 0x8c03e800701be) (w 0x11944f1404d8002 0x4cc016804d13c2 0x1702016c0010046 0x11943e889111136))) (q (q (w 0xcb41db86d5009b 0xc9414c810900b2 0xc06f802902b2 0x409a813300fa) (w 0x1c4c026818880a3 0xcb461086d50db6 0x564192810900b2 0x4d4099807d0006)) (q (w 0xac01680510002 0x2f6c00380150046 0x1c01680510336 0xac0008023002a) (w 0xd4c02c8038805b 0xb60118007005a 0x1b545d1849d1221 0x1a045ac83870982)))) (q (q (q (w 0x1640c28aa3082e 0x27c0ac810f0212 0x55c00180df13ae 0x4c000813500fa) (w 0x294201cc03b13da 0x37c04f83251e0e 0x278a026c00100fa 0x4d420b87f31746)) (q (w 0x134000819b0e92 0xdcc5e6826080a3 0x23c04281310452 0xac3a5805100b2) (w 0x540038039009a 0xb432880030266 0x1c03f80010046 0x194c015c023002a))) (q (q (w 0x26440338102805b 0xc9429b81e9065a 0xc06f8029013e 0xe6000813300fa) (w 0x19c3c186270ef5 0x1b4c4b4899304f2 0xcb40b58c21034e 0x6ec19281c303d2)) (q (w 0xe40cd8bdb013e 0x4cc03e803b0026 0x27a01cc0010006 0x4c0cd8bdb1e0e) (w 0x40168039009a 0xac0118015000e 0xae32b802a802b 0x72c5ed817f02d5)))))) (q (q (q (q (q (w 0x6c00080130336 0x8c015801502de 0x93c4b84007800e 0x422681330006) (w 0x4340bd4013800e 0x5042e683ef186e 0xc2ac8a7d11aa 0x56000844d0266)) (q (w 0x280c2b683fd0f49 0x156400a81050282 0x4c43640158002 0x54000844d0266) (w 0x4cc5394013800e 0x284c08e4015889a 0xfe41dd8b9108b2 0x194c0008007087a))) (q (q (w 0x4cc4b840138026 0x4c0008007089a 0x8e5d68a028027 0x1134099801313f1) (w 0x57a009c001000e 0x1564136402b8796 0x400a8006805b 0x27e407e81e4802b)) (q (w 0xc000844d0266 0xa642c38a808073 0x4cc00a858b0052 0x1c0018001089a) (w 0x20d432b83ba809b 0x10f4001824f009a 0x4226813313f2 0xd2026c0070072)))) (q (q (q (w 0x13a439f80330012 0x2da43f2847308fe 0xe4796804d0172 0x27e479b824f087a) (w 0x4cc2c580130006 0x1c0008015089a 0x1c226813314c6 0x113409989710002)) (q (w 0x4cc0768001000e 0x4e0008007089a 0x13c001827d0959 0x1c22681330026) (w 0x113409989710002 0x196c003c001000e 0xa423286168027 0x27e400380010cb2))) (q (q (w 0xd145278007068a 0x11e2009c013000e 0x93c2ac802d0046 0x196432a83450006) (w 0xe429840158002 0x196c00a834513f2 0xd144b880070026 0x40804007800e)) (q (w 0x56031876e8027 0x4e4b8801313f1 0x6cc56c83470015 0x19740d680251a12) (w 0x1652005c0070002 0x13e407a8c3b07be 0x172c07f85b104c6 0xd1c0ac8e55007a))))) (q (q (q (q (w 0x6cc06a8ad90226 0x2c32884910076 0x2e00380010026 0x8e54f830f1529) (w 0x29d47a5824f12ad 0x25c4000800313f2 0x113400c8d1a805b 0x3422019c0010266)) (q (w 0x1c00087370366 0xd40198d2c806b 0x4cc22681ad004a 0x9632e8001005a) (w 0x944fc801f0921 0x34a00fc9710002 0xd1c0668e55007a 0x1a3c35b8049069a))) (q (q (w 0x1c001803100de 0x194401d81330016 0x267400f80250002 0x9400f86510076) (w 0x25c200fc6530017 0x2c0008013078e 0x9ac51c89e68017 0x39540c9803d01fe)) (q (w 0xcb41a68347019a 0x1a2435b86d30092 0x1c018806f0d1e 0xec00180010266) (w 0x2c00f803b133a 0x522009c0ed0017 0x7e003800101aa 0x27c19280e704dd)))) (q (q (q (w 0x1f4047803d003e 0x10400980070002 0x8a005c0010016 0x293c47b80138cea) (w 0x27e47a584050532 0x2a0200fc00314e6 0x1dbc4fc802398aa 0x21c443d8c9908e2)) (q (w 0x96328801f803e 0xda016c2ff0191 0x13f42f485030b6a 0x1c3434587591522) (w 0x94c5ac40338d12 0x334c7b283871a72 0x1c3401981090096 0x1a2c34486830da6))) (q (q (w 0x30441d89411e6e 0xb456f4033851a 0x1bc22e84610066 0x29cc53a8a4f062e) (w 0x400f80250006 0x7c0b8843c803f 0x400889f9000e 0x1174245802e8023)) (q (w 0x29fc38684ed000a 0x2504284868b0d12 0x2e41028672800b 0x1e2c084800515be) (w 0x119c21d828d0fba 0x1bc18b841f09ca 0x12ac00380e90006 0x2da2002c5090c3e))))))) (q (q (q (q (q (q (w 0x114c065841b008e 0x293c21e83f90982 0x3cb479b8509000a 0x8d45398a75136e) (w 0x940088001000e 0x27a2002c9f90016 0x54c029880f09b6 0x10ec3b781090356)) (q (w 0xc56e886b08ce 0x1c5a00fc509000e 0x13043068023002a 0x411a801f087a) (w 0xc4378873101a 0xdcc1c387c113f2 0x220443785090676 0x2194438887910fe))) (q (q (w 0x2c0128011000a 0x1194658400592e2 0x160028a628023 0x5600083eb0265) (w 0x1400a80190039 0x364264809e802b 0x76000807d000e 0xecc14986f5018d)) (q (w 0x6cc709401f876e 0x2504230801f065a 0x117433b80170c3a 0x1c34369801d13c6) (w 0x1a3c35b80f70d12 0x4099806f0062 0x8400b401f8006 0x2994508809e802f)))) (q (q (q (w 0x1f40038aa101b2 0x5c47e40218002 0x5409a801f0042 0x5600080050016) (w 0x4ca00bc01d14bd 0xcea008c0010022 0x304c4ce8a5f004e 0x201400b8011026a)) (q (w 0x1400a87eb0fee 0x3ca002c00b0002 0x460038001069a 0x194c002c0430009) (w 0x4e4b48012802b 0x137c05b89e90395 0x144fc80070002 0xfc5d54017802a))) (q (q (w 0x1400384df087a 0x4a00fc001002e 0x311c66980090cae 0x26dc7968f37149e) (w 0x137c21e801f1a3a 0x1400580070006 0x27e45398017002a 0x260768a6312e2)) (q (w 0x2433b801913c1 0x640848b0e8027 0x7401481590976 0x29fc00984df01b2) (w 0x1400380310d16 0x24099844d0016 0x24c09840138002 0x1cac13b40158096))))) (q (q (q (q (w 0x278430e82990166 0x4411480150cee 0x2a40208653011e 0x113432b80130036) (w 0xc037800b000a 0x4600080090266 0x2b0404f85790199 0x137c06c8e470ca6)) (q (w 0x297c000807d000e 0x4600880050012 0x1d243298a51036d 0x14004807d0022) (w 0xe00080030016 0x2b044f640059626 0x6140fe884f01f2 0x27c192875302fe))) (q (q (w 0xc002807d01a2 0x1964001c0070002 0xd144ab8028800b 0xd144fc80010006) (w 0x1400186170006 0x1438f8044800b 0x16001834512e2 0x401484711e75)) (q (w 0xd144fc8003068a 0xc00286170006 0xc32d80030cb2 0x2001c3d30003) (w 0xf5c0004005801a 0x261e88000800f 0x2005c3cd0001 0xf3c000400d87b6)))) (q (q (q (w 0x4e1ec80008023 0x230200ac0050431 0x1410340178c56 0x1412184be8033) (w 0x5c00580090002 0x164200dc0010616 0x188c00088c10c32 0x6400d8869012e)) (q (w 0x6600480030002 0x2c002830b02f5 0x188c04b401b8006 0x6c59188691182) (w 0xc00280010032 0x6e400b401b8012 0xc00080b110d2 0x5e00c801b0016))) (q (q (w 0x200cc09710d1 0x5c039401b84ce 0x2f0c12d40178002 0x34003800b0002) (w 0x19442a040078012 0x5c2808a490096 0x440008013001a 0x644007400d8012)) (q (w 0x230400380728027 0x188c00c40078002 0xc00480010c56 0xaa003c0070013) (w 0x29b447284c10172 0x1fbc00b86510b1a 0x231446080a91192 0x4a006c001001a)))))) (q (q (w 0x5c45e805d00ca 0x4e00a80050002 0x1c00980090019 0x5c32b80010fde) (w 0x38ec0bd88d0800f 0x14003801b0012 0xe000800b0006 0xc04c8db1001d)) (q (w 0x445e8017000e 0x5c32b8005002a 0x5801108a6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h40 h59 h69 h73 h95 h124 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3977,(R u1 Z8 1),(R u1 Z8 1)⟩,Z966,Z1794,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z345,Z4049,Z345,Z345⟩,(R Z1176 u95 95),Z2096,Z3451⟩,⟨⟨Z614,Z4116,Z614,Z614⟩,(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨Z786,Z1510,(R (R Z2645 u119 119) u123 123),Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1010 82),Z1868,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u1 Z417 1),Z4065,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R u98 Z2154 98),Z3498⟩,⟨⟨Z647,Z4132,Z647,Z647⟩,(R Z1388 u95 95),Z2362,Z3793⟩,⟨Z808,Z1545,(R (R Z2722 u55 55) u61 61),Z3927⟩⟩,⟨⟨⟨Z187,Z4017,Z187,Z187⟩,Z1064,(R u98 Z1936 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,Z1226,Z2223,Z3561⟩,⟨⟨Z706,(R Z4149 u124 124),Z706,Z706⟩,Z1413,Z2381,Z3832⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1653 u95 95),Z2776,Z3944⟩⟩,⟨⟨⟨Z305,Z4033,Z305,Z305⟩,(R u82 Z1109 82),(R u40 Z2016 40),Z3318⟩,⟨⟨Z558,(R Z4100 u124 124),Z558,Z558⟩,(R Z1286 u73 73),Z2258,Z3632⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4166,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3879⟩,⟨(R u82 Z910 82),(R u98 Z1737 98),(R (R Z2881 u55 55) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3981,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u40 (R u34 Z1811 34) 40),Z2972⟩,⟨⟨(R Z349 u69 69),Z4053,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1180 u95 95) u119 119),Z2117,Z3460⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,Z1337,Z2332,Z3741⟩,⟨Z790,Z1525,Z2665,Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z1886,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u1 Z424 1),Z4069,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R u98 Z2161 98),Z3517⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4137,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R Z1392 u95 95) u123 123),Z2367,Z3801⟩,⟨Z813,Z1552,Z2736,Z3931⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4021,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1075 u69 69),(R u98 Z1949 98),(R u128 Z3216 128)⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,Z1231,Z2230,Z3594⟩,⟨⟨Z715,Z4153,Z715,Z715⟩,Z1425,(R u128 Z2473 128),Z3855⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1668 1) 34),Z2782,Z3948⟩⟩,⟨⟨⟨Z314,Z4037,Z314,Z314⟩,(R u82 Z1119 82),(R u40 Z2021 40),Z3327⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,(R u18 Z1297 18),(R Z2275 u124 124),Z3639⟩,⟨(R (R Z774 u95 95) u111 111),Z1490,(R u98 (R u82 Z2577 82) 98),Z3897⟩,⟨Z917,Z1746,(R (R Z2908 u104 104) u119 119),Z3965⟩⟩⟩,⟨⟨⟨⟨Z88,Z3985,Z88,Z88⟩,(R u18 Z985 18),(R u98 Z1829 98),Z2997⟩,⟨⟨(R Z401 u104 104),Z4057,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1186,(R u34 Z2131 34),Z3465⟩,⟨⟨Z625,Z4124,Z625,Z625⟩,(R u59 Z1351 59),Z2341,Z3761⟩,⟨Z794,Z1532,Z2680,Z3919⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,Z1038,(R Z1903 u69 69),(R u59 Z3074 59)⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,Z1215,(R u59 Z2186 59),Z3536⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,Z1400,Z2371,Z3809⟩,⟨Z817,(R (R Z1628 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3935⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,(R u18 Z1087 18),Z1997,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z544,Z4092,Z544,Z544⟩,Z1248,Z2240,Z3613⟩,⟨⟨Z720,Z4157,Z720,Z720⟩,Z1437,Z2488,Z3861⟩,⟨(R u18 Z894 18),(R u98 (R u65 Z1694 65) 98),Z2789,Z3952⟩⟩,⟨⟨⟨Z331,Z4041,Z331,Z331⟩,Z1129,(R u40 Z2031 40),Z3339⟩,⟨⟨Z601,Z4108,Z601,Z601⟩,(R u18 Z1305 18),(R (R Z2300 u47 47) u61 61),Z3680⟩,⟨Z778,(R (R Z1499 u95 95) u125 125),Z2594,Z3902⟩,⟨Z951,Z1779,(R u59 Z2927 59),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3992,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),(R Z1850 u104 104),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R Z405 u104 104),Z4061,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1191,(R u98 Z2145 98),Z3491⟩,⟨⟨Z632,Z4128,Z632,Z632⟩,Z1369,Z2345,Z3765⟩,⟨Z804,Z1536,Z2700,Z3923⟩⟩,⟨⟨⟨Z176,Z4012,Z176,Z176⟩,Z1048,(R u40 (R u34 Z1916 34) 40),(R Z3097 u64 64)⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1222,(R (R Z2217 u111 111) u123 123),Z3542⟩,⟨⟨Z702,Z4145,Z702,Z702⟩,Z1407,Z2377,Z3826⟩,⟨Z828,(R Z1632 u64 64),Z2756,Z3939⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4029,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u18 Z1095 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,Z1268,Z2250,Z3617⟩,⟨⟨Z735,Z4162,Z735,Z735⟩,Z1455,Z2525,Z3874⟩,⟨(R u82 Z903 82),(R u98 Z1731 98),Z2805,Z3957⟩⟩,⟨⟨⟨Z335,Z4045,Z335,Z335⟩,(R (R Z1154 u31 31) u55 55),Z2077,Z3427⟩,⟨⟨Z610,(R Z4112 u124 124),Z610,Z610⟩,(R u82 Z1319 82),Z2320,Z3697⟩,⟨Z782,Z1503,Z2636,Z3906⟩,⟨Z961,Z1789,(R (R Z2959 u123 123) u125 125),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3978,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,Z1795,Z2965⟩,⟨⟨Z346,Z4050,Z346,Z346⟩,(R (R Z1177 u95 95) u119 119),Z2102,Z3452⟩,⟨⟨Z615,Z4117,Z615,Z615⟩,(R u82 Z1329 82),Z2329,Z3735⟩,⟨Z787,Z1513,(R (R Z2646 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),Z1874,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u1 Z420 1),Z4066,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,(R u98 Z2157 98),Z3500⟩,⟨⟨Z648,Z4134,Z648,Z648⟩,(R (R Z1389 u95 95) u123 123),Z2363,Z3794⟩,⟨Z810,Z1546,(R (R Z2724 u55 55) u61 61),Z3928⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4018,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1070 u69 69),(R u98 Z1937 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z522,Z4083,Z522,Z522⟩,Z1227,Z2224,Z3582⟩,⟨⟨Z707,(R Z4150 u124 124),Z707,Z707⟩,Z1418,Z2435,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),Z1659,Z2778,Z3945⟩⟩,⟨⟨⟨Z308,Z4034,Z308,Z308⟩,(R u82 Z1113 82),(R u40 Z2017 40),Z3319⟩,⟨⟨(R Z559 u73 73),Z4101,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1288,Z2262,Z3633⟩,⟨⟨(R Z771 u95 95),(R Z4167 u124 124),(R Z771 u95 95),(R Z771 u95 95)⟩,Z1478,(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨(R u82 Z912 82),(R u98 Z1739 98),(R u128 Z2896 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R u40 (R u34 Z1812 34) 40),Z2977⟩,⟨⟨(R Z352 u69 69),Z4054,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),Z3462⟩,⟨⟨Z620,Z4121,Z620,Z620⟩,Z1341,Z2333,Z3756⟩,⟨Z791,Z1527,Z2670,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4005,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,Z1892,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u1 Z426 1),Z4070,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,Z2170,Z3521⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4138,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R Z1393 u95 95) u123 123),Z2368,Z3803⟩,⟨Z814,Z1606,Z2745,Z3932⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4022,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R Z1955 u104 104),(R u128 Z3217 128)⟩,⟨⟨Z531,Z4088,Z531,Z531⟩,Z1234,Z2233,Z3595⟩,⟨⟨Z716,Z4154,Z716,Z716⟩,Z1426,(R u128 Z2477 128),Z3856⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1669 1) 34),Z2783,Z3949⟩⟩,⟨⟨⟨Z315,Z4038,Z315,Z315⟩,(R u82 Z1120 82),(R u40 Z2025 40),Z3328⟩,⟨⟨Z568,Z4105,Z568,Z568⟩,(R u18 Z1299 18),Z2276,Z3641⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨Z941,Z1770,Z2912,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3986,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z997 82),(R u98 Z1839 98),Z2998⟩,⟨⟨(R Z402 u104 104),Z4058,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1187,(R u34 Z2132 34),Z3467⟩,⟨⟨Z628,Z4125,Z628,Z628⟩,(R u59 Z1356 59),Z2342,Z3762⟩,⟨Z795,Z1533,Z2683,Z3920⟩⟩,⟨⟨⟨Z173,Z4009,Z173,Z173⟩,Z1039,(R Z1904 u69 69),(R u59 Z3075 59)⟩,⟨⟨Z498,Z4075,Z498,Z498⟩,Z1216,Z2198,Z3538⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,Z1401,Z2374,Z3813⟩,⟨Z818,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨Z288,Z4026,Z288,Z288⟩,(R u18 Z1088 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z545,Z4093,Z545,Z545⟩,Z1259,Z2241,Z3614⟩,⟨⟨Z721,Z4158,Z721,Z721⟩,(R Z1442 u124 124),Z2511,Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1695 65) 98),Z2795,Z3954⟩⟩,⟨⟨⟨Z332,Z4042,Z332,Z332⟩,Z1132,Z2064,Z3341⟩,⟨⟨Z605,Z4109,Z605,Z605⟩,(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3682⟩,⟨Z779,Z1500,(R u59 Z2603 59),Z3903⟩,⟨Z952,Z1780,Z2946,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3993,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),Z1852,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u1 Z408 1),Z4062,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1192,(R u98 Z2148 98),Z3493⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,Z1370,Z2356,Z3769⟩,⟨Z805,Z1538,Z2706,Z3924⟩⟩,⟨⟨⟨Z184,(R Z4013 u124 124),Z184,Z184⟩,Z1051,(R u40 (R u34 Z1917 34) 40),Z3177⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,Z1223,(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨⟨Z703,Z4146,Z703,Z703⟩,Z1410,Z2378,Z3827⟩,⟨Z829,(R u128 Z1645 128),Z2762,Z3940⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4030,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z555,Z4097,Z555,Z555⟩,Z1274,Z2253,Z3618⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R Z4163 u124 124),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R (R Z1469 u31 31) u61 61),Z2537,Z3875⟩,⟨(R u82 Z906 82),(R u98 Z1732 98),Z2859,Z3958⟩⟩,⟨⟨⟨Z336,Z4046,Z336,Z336⟩,(R (R Z1155 u31 31) u55 55),Z2088,Z3432⟩,⟨⟨Z611,Z4113,Z611,Z611⟩,(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z783,Z1504,(R (R Z2641 u119 119) u123 123),Z3907⟩,⟨Z962,Z1790,(R (R Z2960 u123 123) u125 125),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3979 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,Z970,Z1799,Z2966⟩,⟨⟨(R Z347 u69 69),Z4051,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1178 u119 119),(R Z2112 u73 73),Z3456⟩,⟨⟨Z616,Z4118,Z616,Z616⟩,(R u82 Z1331 82),Z2330,Z3738⟩,⟨Z788,Z1515,Z2647,Z3913⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),Z1880,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z421 1),Z4067,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,(R u98 Z2158 98),Z3505⟩,⟨⟨Z654,Z4135,Z654,Z654⟩,(R (R Z1390 u95 95) u123 123),Z2364,Z3799⟩,⟨Z811,Z1548,(R (R Z2726 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4019,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1072 u69 69),(R u98 Z1938 98),(R u128 Z3214 128)⟩,⟨⟨Z524,Z4084,Z524,Z524⟩,Z1228,Z2228,Z3589⟩,⟨⟨Z713,Z4151,Z713,Z713⟩,Z1421,(R u40 Z2446 40),Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1663 1) 34),Z2779,Z3946⟩⟩,⟨⟨⟨Z309,Z4035,Z309,Z309⟩,(R u82 Z1114 82),(R u40 Z2019 40),Z3323⟩,⟨⟨(R Z560 u73 73),Z4102,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u18 Z1290 18),Z2267,Z3635⟩,⟨(R Z772 u111 111),Z1479,(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨(R u82 Z914 82),(R u98 Z1740 98),(R u128 Z2900 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),(R u98 Z1827 98),Z2978⟩,⟨⟨Z353,Z4055,Z353,Z353⟩,Z1182,(R u34 Z2125 34),Z3463⟩,⟨⟨Z621,(R Z4122 u124 124),Z621,Z621⟩,(R u59 Z1345 59),Z2335,Z3758⟩,⟨Z792,Z1528,Z2671,Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R Z1900 u69 69),(R u59 Z3042 59)⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,Z1213,(R u59 Z2173 59),Z3524⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z4139 u124 124),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1394,Z2369,Z3806⟩,⟨Z815,Z1617,(R (R Z2747 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4023,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z1958,Z3222⟩,⟨⟨Z536,Z4090,Z536,Z536⟩,Z1235,Z2235,Z3596⟩,⟨⟨Z718,Z4155,Z718,Z718⟩,Z1428,(R u128 Z2480 128),Z3858⟩,⟨(R u18 Z887 18),(R u98 (R u65 Z1689 65) 98),Z2787,Z3950⟩⟩,⟨⟨⟨Z318,Z4039,Z318,Z318⟩,(R u82 Z1121 82),(R u40 Z2028 40),Z3335⟩,⟨⟨Z588,Z4106,Z588,Z588⟩,(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3651⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨Z948,Z1777,(R u59 Z2914 59),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3988,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R u98 Z1840 98),Z3001⟩,⟨⟨(R Z403 u104 104),Z4059,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1189,(R u34 Z2135 34),Z3488⟩,⟨⟨Z630,Z4126,Z630,Z630⟩,(R u59 Z1357 59),Z2343,Z3763⟩,⟨Z796,Z1534,(R Z2697 u124 124),Z3921⟩⟩,⟨⟨⟨Z174,Z4010,Z174,Z174⟩,Z1043,Z1905,(R u59 Z3080 59)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4076,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1217,Z2200,Z3539⟩,⟨⟨Z700,Z4143,Z700,Z700⟩,Z1404,Z2375,Z3816⟩,⟨Z820,(R (R Z1630 u31 31) u64 64),Z2753,Z3937⟩⟩,⟨⟨⟨Z293,Z4027,Z293,Z293⟩,(R u18 Z1089 18),(R (R Z2006 u104 104) u111 111),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,Z1262,Z2242,Z3615⟩,⟨⟨Z723,(R Z4160 u124 124),Z723,Z723⟩,(R Z1446 u124 124),Z2512,Z3868⟩,⟨(R u82 Z901 82),(R u34 (R Z1729 u2 2) 34),Z2801,Z3955⟩⟩,⟨⟨⟨Z333,Z4043,Z333,Z333⟩,(R (R Z1151 u31 31) u55 55),Z2065,Z3412⟩,⟨⟨Z606,Z4110,Z606,Z606⟩,(R u18 Z1308 18),Z2309,Z3684⟩,⟨Z780,Z1501,(R u59 Z2614 59),Z3904⟩,⟨Z953,Z1781,Z2947,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),Z1854,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u1 Z411 1),(R Z4063 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1196,(R u98 Z2151 98),Z3495⟩,⟨⟨Z634,Z4130,Z634,Z634⟩,Z1375,Z2357,Z3773⟩,⟨Z806,Z1540,Z2710,Z3925⟩⟩,⟨⟨⟨Z185,(R Z4014 u124 124),Z185,Z185⟩,Z1053,(R u40 (R u34 Z1918 34) 40),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z517,Z4080,Z517,Z517⟩,Z1224,(R (R Z2221 u111 111) u123 123),Z3553⟩,⟨⟨Z704,Z4147,Z704,Z704⟩,Z1411,Z2379,Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),(R u128 Z1650 128),Z2767,Z3942⟩⟩,⟨⟨⟨Z300,Z4031,Z300,Z300⟩,(R u82 Z1107 82),(R u40 Z2013 40),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,(R Z1282 u73 73),Z2254,Z3619⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4164,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R (R Z1470 u31 31) u61 61),Z2538,Z3877⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),(R u40 Z2871 40),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z343,Z4047,Z343,Z343⟩,Z1156,Z2091,Z3437⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3726⟩,⟨Z784,Z1507,(R (R Z2642 u119 119) u123 123),Z3908⟩,⟨Z963,Z1791,(R (R Z2961 u123 123) u125 125),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3980,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z971 18),(R u40 (R u34 Z1810 34) 40),Z2971⟩,⟨⟨(R Z348 u69 69),Z4052,(R Z348 u69 69),(R Z348 u69 69)⟩,(R (R Z1179 u95 95) u119 119),(R Z2115 u73 73),Z3458⟩,⟨⟨Z617,Z4119,Z617,Z617⟩,(R u82 Z1332 82),Z2331,Z3739⟩,⟨Z789,Z1516,Z2664,Z3914⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,Z1881,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R u1 Z423 1),Z4068,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R u98 Z2160 98),Z3506⟩,⟨⟨Z660,Z4136,Z660,Z660⟩,(R Z1391 u123 123),Z2365,Z3800⟩,⟨Z812,Z1551,Z2733,Z3930⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4020,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1074 u69 69),(R u98 Z1948 98),(R u128 Z3215 128)⟩,⟨⟨Z525,Z4085,Z525,Z525⟩,Z1230,Z2229,Z3591⟩,⟨⟨Z714,Z4152,Z714,Z714⟩,Z1423,(R (R Z2458 u47 47) u64 64),Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1666 1) 34),Z2781,Z3947⟩⟩,⟨⟨⟨Z310,Z4036,Z310,Z310⟩,(R u82 Z1115 82),(R u40 Z2020 40),Z3325⟩,⟨⟨(R Z564 u73 73),Z4103,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u18 Z1293 18),(R Z2270 u124 124),Z3637⟩,⟨(R (R Z773 u95 95) u111 111),Z1481,(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R Z1745 u66 66) 98),(R u128 Z2903 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z3984,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u18 Z982 18),(R u98 Z1828 98),Z2989⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,Z1184,(R u34 Z2126 34),Z3464⟩,⟨⟨Z622,Z4123,Z622,Z622⟩,(R u59 Z1350 59),Z2339,Z3759⟩,⟨Z793,Z1529,Z2679,Z3918⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,Z1032,(R Z1901 u69 69),(R u59 Z3073 59)⟩,⟨⟨(R Z483 u2 2),Z4073,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1214,(R u59 Z2180 59),Z3525⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4140,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1395,Z2370,Z3808⟩,⟨Z816,Z1623,(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨Z249,Z4024,Z249,Z249⟩,(R u18 Z1081 18),(R (R Z1984 u47 47) u55 55),(R Z3228 u125 125)⟩,⟨⟨Z543,Z4091,Z543,Z543⟩,Z1242,Z2236,Z3602⟩,⟨⟨Z719,(R Z4156 u124 124),Z719,Z719⟩,Z1432,(R (R Z2483 u104 104) u111 111),Z3860⟩,⟨(R u18 Z891 18),(R u98 (R u65 Z1692 65) 98),Z2788,Z3951⟩⟩,⟨⟨⟨Z320,Z4040,Z320,Z320⟩,Z1126,(R u40 Z2029 40),Z3337⟩,⟨⟨Z590,Z4107,Z590,Z590⟩,(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3670⟩,⟨Z777,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨Z950,Z1778,Z2922,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3991,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u98 Z1841 98),(R Z3017 u124 124)⟩,⟨⟨(R Z404 u104 104),Z4060,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1190,(R u34 Z2137 34),Z3489⟩,⟨⟨Z631,Z4127,Z631,Z631⟩,(R u59 Z1361 59),Z2344,Z3764⟩,⟨Z797,Z1535,(R Z2699 u124 124),Z3922⟩⟩,⟨⟨⟨Z175,Z4011,Z175,Z175⟩,Z1046,(R u34 Z1910 34),(R u59 Z3081 59)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4077 u124 124),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1218,Z2211,Z3540⟩,⟨⟨Z701,Z4144,Z701,Z701⟩,Z1406,Z2376,Z3823⟩,⟨Z821,(R (R Z1631 u31 31) u64 64),Z2755,(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4028,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u18 Z1094 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,Z1265,Z2247,Z3616⟩,⟨⟨Z724,Z4161,Z724,Z724⟩,Z1447,Z2513,Z3873⟩,⟨(R u82 Z902 82),(R u98 Z1730 98),Z2802,Z3956⟩⟩,⟨⟨⟨Z334,Z4044,Z334,Z334⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z3424⟩,⟨⟨Z607,Z4111,Z607,Z607⟩,(R u82 Z1316 82),Z2311,Z3688⟩,⟨Z781,Z1502,Z2630,Z3905⟩,⟨Z960,Z1782,Z2958,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),Z1866,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u1 Z415 1),Z4064,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1197,(R u98 Z2152 98),Z3496⟩,⟨⟨Z637,(R Z4131 u124 124),Z637,Z637⟩,Z1381,Z2359,Z3774⟩,⟨Z807,Z1542,(R (R Z2721 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨Z186,Z4016,Z186,Z186⟩,Z1058,(R u34 Z1922 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z518,Z4081,Z518,Z518⟩,Z1225,(R (R Z2222 u111 111) u123 123),Z3560⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,Z1412,Z2380,Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),(R u128 Z1651 128),Z2768,Z3943⟩⟩,⟨⟨⟨Z302,(R Z4032 u124 124),Z302,Z302⟩,(R u82 Z1108 82),(R u40 Z2014 40),Z3317⟩,⟨⟨Z557,(R Z4099 u124 124),Z557,Z557⟩,(R Z1285 u73 73),Z2256,Z3620⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z4165 u124 124),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1471 u31 31) u61 61),Z2539,Z3878⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),Z2872,Z3960⟩⟩,⟨⟨⟨Z344,(R Z4048 u124 124),Z344,Z344⟩,Z1161,Z2093,Z3439⟩,⟨⟨Z613,Z4115,Z613,Z613⟩,(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3730⟩,⟨Z785,Z1509,(R Z2644 u123 123),Z3909⟩,⟨Z964,Z1792,(R Z2962 u123 123),Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
