import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443416787) (lf 3416479) (lf 141838208024582)) (node (lf 368681) (lf 66528037642313) (lf 138555109113976) (lf 368681)) (node (lf 63225878470707) (lf 68727597867093) (lf 63225878470707) (lf 63225878470707)) (node (lf 139100906021037) (lf 3350935) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 11476885643) (lf 8120901717) (lf 128655075131446) (lf 11476885643)) (node (lf 1035923583082487942) (lf 15906726091) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12685090997) (lf 7986896999) (lf 12685090997) (lf 12685090997)) (node (lf 1679561) (lf 3522863) (lf 1679561) (lf 1679561))) (node (node (lf 14161436819) (lf 1810525) (lf 136353267253326) (lf 14161436819)) (node (lf 837765199746654346) (lf 1974503) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1515577) (lf 8389615723) (lf 1515577) (lf 1515577)) (node (lf 1663051) (lf 3457359) (lf 1663051) (lf 1663051))) (node (node (lf 1269899) (lf 16242229475) (lf 1917034) (lf 1269899)) (node (lf 11142112669538808283150) (lf 16174948529) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 94905178124558541550600218) (lf 139104597278908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13893197967) (lf 3359083) (lf 13893197967) (lf 13893197967)))) (node (node (node (lf 9799024774) (lf 14832803989) (lf 3441023) (lf 9799024774)) (node (lf 1482925) (lf 136904835915945) (lf 1482925) (lf 1482925)) (node (lf 102816619585683) (lf 139104664576213) (lf 102816619585683) (lf 102816619585683)) (node (lf 1548461) (lf 3383707) (lf 1548461) (lf 1548461))) (node (node (lf 11745222795) (lf 119311374647496) (lf 119859250413626) (lf 11745222795)) (node (lf 12416589993) (lf 1062978719843958954) (lf 12416589993) (lf 12416589993)) (node (lf 1499191) (lf 7986798647) (lf 1499191) (lf 1499191)) (node (lf 1630279) (lf 3473719) (lf 1630279) (lf 1630279))) (node (node (lf 12282159251) (lf 16980353237) (lf 128657222615126) (lf 12282159251)) (node (lf 11879686315) (lf 1925327) (lf 11879686315) (lf 11879686315)) (node (lf 136901614297269) (lf 8255332443) (lf 136901614297269) (lf 136901614297269)) (node (lf 129207314768011) (lf 3490135) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 14698111123) (lf 57731273482279) (lf 2064508) (lf 14698111123)) (node (lf 11745452199) (lf 111830139851395719213236274) (lf 11745452199) (lf 11745452199)) (node (lf 103916399583387) (lf 1056863) (lf 103916399583387) (lf 103916399583387)) (node (lf 62127843434573) (lf 3375473) (lf 62127843434573) (lf 62127843434573)))) (node (node (node (lf 13355835527) (lf 119311441748119) (lf 100067235512366) (lf 13355835527)) (node (lf 56628540153895) (lf 1080992019110232232) (lf 56628540153895) (lf 56628540153895)) (node (lf 837769598330101906) (lf 1135043461982863540) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 4228341807) (lf 3326245) (lf 4228341807) (lf 4228341807))) (node (node (lf 13892968591) (lf 104576584825608357357895706) (lf 131953878499386) (lf 13892968591)) (node (lf 58827831894059) (lf 68727060930637) (lf 58827831894059) (lf 58827831894059)) (node (lf 93696104730988573316399126) (lf 113643749955258445950812216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 127008023044231) (lf 3440955) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 14429642887) (lf 6376087631) (lf 138552827412566) (lf 14429642887)) (node (lf 11879686285) (lf 1695919) (lf 11879686285) (lf 11879686285)) (node (lf 16711622837) (lf 8255135803) (lf 16711622837) (lf 16711622837)) (node (lf 14832738507) (lf 3539291) (lf 14832738507) (lf 14832738507))) (node (node (lf 120409073868939) (lf 15638257891) (lf 136354877866086) (lf 120409073868939)) (node (lf 7583703087) (lf 134156727894226) (lf 7583703087) (lf 7583703087)) (node (lf 103366643761306) (lf 1007679) (lf 103366643761306) (lf 103366643761306)) (node (lf 133605092925651) (lf 3391859) (lf 133605092925651) (lf 133605092925651)))) (node (node (node (lf 9597722763) (lf 118761685827734) (lf 113261912113206) (lf 9597722763)) (node (lf 100617059377319) (lf 13355992207901063921706) (lf 100617059377319) (lf 100617059377319)) (node (lf 3825639475) (lf 8121147507) (lf 3825639475) (lf 3825639475)) (node (lf 1540280) (lf 3408175) (lf 1540280) (lf 1540280))) (node (node (lf 12013723795) (lf 120960977617050) (lf 119860592590926) (lf 12013723795)) (node (lf 129205167038635) (lf 139104127639725) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135846) (lf 136905574121656) (lf 101167352135846) (lf 101167352135846)) (node (lf 14564270279) (lf 3293509) (lf 14564270279) (lf 14564270279))) (node (node (lf 1269787) (lf 194621209362531) (lf 131956025983066) (lf 1269787)) (node (lf 26941189349391) (lf 13577380161132188991536) (lf 26941189349391) (lf 26941189349391)) (node (lf 33539064487979) (lf 139104664395965) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832738445) (lf 3342691) (lf 14832738445) (lf 14832738445))) (node (node (lf 1261718) (lf 15504007335) (lf 138554169589866) (lf 1261718)) (node (lf 16174686381) (lf 133605831098546) (lf 16174686381) (lf 16174686381)) (node (lf 12685107381) (lf 8658067577) (lf 12685107381) (lf 12685107381)) (node (lf 1089988771796639890) (lf 3449251) (lf 1089988771796639890) (lf 1089988771796639890))))) (node (node (node (node (lf 1138823) (lf 14832836821) (lf 3359103) (lf 1138823)) (node (lf 160532187676712) (lf 66528037642281) (lf 160532187676712) (lf 160532187676712)) (node (lf 11289920813158069854226) (lf 68727597867061) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16980091067) (lf 3449251) (lf 16980091067) (lf 16980091067))) (node (node (lf 13624369291) (lf 8120901705) (lf 131953610063926) (lf 13624369291)) (node (lf 11879653543) (lf 15906726059) (lf 11879653543) (lf 11879653543)) (node (lf 12416622741) (lf 7986896983) (lf 12416622741) (lf 12416622741)) (node (lf 1745097) (lf 3162419) (lf 1745097) (lf 1745097))) (node (node (lf 116560313360530) (lf 139103053766869) (lf 138552290541646) (lf 116560313360530)) (node (lf 1053937981860438154) (lf 1974479) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 66524279136297) (lf 8389615707) (lf 66524279136297) (lf 66524279136297)) (node (lf 58829979639883) (lf 3490127) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1532059) (lf 16242262243) (lf 1966192) (lf 1532059)) (node (lf 97318524510375) (lf 1085497268139327664) (lf 97318524510375) (lf 97318524510375)) (node (lf 94905178124557991190806554) (lf 139104060407996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13893165199) (lf 3391851) (lf 13893165199) (lf 13893165199)))) (node (node (node (lf 2617368583) (lf 103367511432038939215151174) (lf 3473791) (lf 2617368583)) (node (lf 12081004712) (lf 136905372803241) (lf 12081004712) (lf 12081004712)) (node (lf 133603213631667) (lf 139104664576181) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980091053) (lf 3178789) (lf 16980091053) (lf 16980091053))) (node (node (lf 13892706443) (lf 136354006204616) (lf 1523770) (lf 13892706443)) (node (lf 15637815465) (lf 1941613) (lf 15637815465) (lf 15637815465)) (node (lf 93696104730989123407855654) (lf 7986667575) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 56630151028807) (lf 3522871) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 14429642899) (lf 16980353229) (lf 131955757547606) (lf 14429642899)) (node (lf 12684992683) (lf 1925295) (lf 12684992683) (lf 12684992683)) (node (lf 12416639145) (lf 8255332411) (lf 12416639145) (lf 12416639145)) (node (lf 981897982156300426) (lf 3359067) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 12550627467) (lf 13208400238713586335782) (lf 128658296356966) (lf 12550627467)) (node (lf 792729753094504590) (lf 134706483716307) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 846779546229620890) (lf 1056831) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7583965263) (lf 3457393) (lf 7583965263) (lf 7583965263)))) (node (node (node (lf 11208417415) (lf 118761685926086) (lf 1425454) (lf 11208417415)) (node (lf 56628540203047) (lf 1117020816129196200) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089973376620331187) (lf 1117027414004367540) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 4228309039) (lf 3162407) (lf 4228309039) (lf 4228309039))) (node (node (lf 927837190347636870) (lf 121510733439179) (lf 136351925076026) (lf 927837190347636870)) (node (lf 102816082665643) (lf 68727060930605) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107957911) (lf 113643749955258445145505848) (lf 101717107957911) (lf 101717107957911)) (node (lf 963883583378350214) (lf 3473723) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 14429905047) (lf 6376054863) (lf 1785946) (lf 14429905047)) (node (lf 15906250925) (lf 1080992568866095278) (lf 15906250925) (lf 15906250925)) (node (lf 16711622825) (lf 114852675792889672658419772) (lf 16711622825) (lf 16711622825)) (node (lf 15906480331) (lf 3318163) (lf 15906480331) (lf 15906480331))) (node (node (lf 103364428988556) (lf 128108608643271) (lf 138553901154406) (lf 103364428988556)) (node (lf 11879702701) (lf 134156727894194) (lf 11879702701) (lf 11879702701)) (node (lf 102816283967642) (lf 974943) (lf 102816283967642) (lf 102816283967642)) (node (lf 133605361377491) (lf 3506547) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 10403045515) (lf 118211594469526) (lf 119858981978166) (lf 10403045515)) (node (lf 127005875314855) (lf 13355992207901063725098) (lf 127005875314855) (lf 127005875314855)) (node (lf 12416622771) (lf 8121147495) (lf 12416622771) (lf 12416622771)) (node (lf 1540272) (lf 3440943) (lf 1540272) (lf 1540272))) (node (node (lf 14161207443) (lf 120960977551514) (lf 1687630) (lf 14161207443)) (node (lf 102816082649227) (lf 139104396091565) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352135830) (lf 136905573990584) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638012103) (lf 3342661) (lf 15638012103) (lf 15638012103))) (node (node (lf 50031738707987) (lf 194621209395299) (lf 136354072559706) (lf 50031738707987)) (node (lf 11142112670088899674150) (lf 13577380161132188794928) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 33539064422427) (lf 139104127525053) (lf 33539064422427) (lf 33539064422427)) (node (lf 1695823) (lf 3424615) (lf 1695823) (lf 1695823))) (node (node (lf 1261710) (lf 1044962122311188646) (lf 136355548954736) (lf 1261710)) (node (lf 16174686377) (lf 2007157) (lf 16174686377) (lf 16174686377)) (node (lf 12685107373) (lf 8658067569) (lf 12685107373) (lf 12685107373)) (node (lf 1089990970819895442) (lf 3187075) (lf 1089990970819895442) (lf 1089990970819895442))))) (node (node (node (node (lf 1204359) (lf 16443449557) (lf 3383707) (lf 1204359)) (node (lf 1417385) (lf 136905372803303) (lf 1417385) (lf 1417385)) (node (lf 102816619602099) (lf 139104933028083) (lf 102816619602099) (lf 102816619602099)) (node (lf 1548469) (lf 3482023) (lf 1548469) (lf 1548469))) (node (node (lf 1171471) (lf 136903762043093) (lf 136351656640566) (lf 1171471)) (node (lf 12416524455) (lf 130307900334283) (lf 12416524455) (lf 12416524455)) (node (lf 16443187381) (lf 7986896951) (lf 16443187381) (lf 16443187381)) (node (lf 1745101) (lf 3408183) (lf 1745101) (lf 1745101))) (node (node (lf 1237015) (lf 139103053766861) (lf 1753174) (lf 1237015)) (node (lf 1053944578930204810) (lf 1974447) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8120639543) (lf 8389615675) (lf 8120639543) (lf 8120639543)) (node (lf 12175328513094859710474) (lf 3359063) (lf 12175328513094859710474) (lf 12175328513094859710474))) (node (node (lf 1794203) (lf 1892455) (lf 1982578) (lf 1794203)) (node (lf 97318524477583) (lf 1990771) (lf 97318524477583) (lf 97318524477583)) (node (lf 103916399648939) (lf 1056891) (lf 103916399648939) (lf 103916399648939)) (node (lf 936862535504150670) (lf 3457387) (lf 936862535504150670) (lf 936862535504150670)))) (node (node (node (lf 10134610055) (lf 103367511432038939215151126) (lf 3506559) (lf 10134610055)) (node (lf 1368103) (lf 132506789159081) (lf 1368103) (lf 1368103)) (node (lf 133602945163411) (lf 139104933028053) (lf 133602945163411) (lf 133602945163411)) (node (lf 2072765) (lf 3227941) (lf 2072765) (lf 2072765))) (node (node (lf 11745222791) (lf 104576584825608357357961290) (lf 126456320278586) (lf 11745222791)) (node (lf 15637881001) (lf 68727060930667) (lf 15637881001) (lf 15637881001)) (node (lf 93696104730989123407855638) (lf 113643749955258445950943320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 56630687948871) (lf 3359035) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 118209782145171) (lf 1135028616763703500) (lf 133055269191766) (lf 118209782145171)) (node (lf 15906218155) (lf 1892559) (lf 15906218155) (lf 15906218155)) (node (lf 16711622839) (lf 8255266907) (lf 16711622839) (lf 16711622839)) (node (lf 1053955576194228362) (lf 3391835) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 14698111115) (lf 13208400238713586106406) (lf 131956831289446) (lf 14698111115)) (node (lf 1450033) (lf 134706483585203) (lf 1450033) (lf 1450033)) (node (lf 103366643826858) (lf 1007735) (lf 103366643826858) (lf 103366643826858)) (node (lf 1728595) (lf 3482023) (lf 1728595) (lf 1728595)))) (node (node (node (lf 13355901063) (lf 118761685926038) (lf 136351119769646) (lf 13355901063)) (node (lf 56628540137479) (lf 1117024664621220008) (lf 56628540137479) (lf 56628540137479)) (node (lf 1089971177462849682) (lf 1135041812513849524) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12685090993) (lf 3326247) (lf 12685090993) (lf 12685090993))) (node (node (lf 3422773267) (lf 121510733439131) (lf 138550948364346) (lf 3422773267)) (node (lf 96218878664843) (lf 139104396091627) (lf 96218878664843) (lf 96218878664843)) (node (lf 101717107859607) (lf 136904835801273) (lf 101717107859607) (lf 101717107859607)) (node (lf 1035941177416278150) (lf 3522875) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 118209782145159) (lf 1859683) (lf 126458467762266) (lf 118209782145159)) (node (lf 15906349229) (lf 70926084186217) (lf 15906349229) (lf 15906349229)) (node (lf 1116994424628740264) (lf 114852675792889672658288700) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14832771277) (lf 3514795) (lf 14832771277) (lf 14832771277))) (node (node (lf 120958896783500) (lf 128108608413863) (lf 131957099724906) (lf 120958896783500)) (node (lf 11879702697) (lf 134156727763122) (lf 11879702697) (lf 11879702697)) (node (lf 1548349) (lf 778303) (lf 1548349) (lf 1548349)) (node (lf 133605092909203) (lf 3252619) (lf 133605092909203) (lf 133605092909203)))) (node (node (node (lf 11476787339) (lf 1777753) (lf 1490998) (lf 11476787339)) (node (lf 127005875364007) (lf 13355992207350703931434) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058227) (lf 8121147479) (lf 12685058227) (lf 12685058227)) (node (lf 1507504) (lf 3457327) (lf 1507504) (lf 1507504))) (node (node (lf 12013756563) (lf 990912328639266970) (lf 126457662455886) (lf 12013756563)) (node (lf 129205167055019) (lf 1080994218401956012) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352037526) (lf 136904768684216) (lf 101167352037526) (lf 101167352037526)) (node (lf 14564335817) (lf 3244363) (lf 14564335817) (lf 14564335817))) (node (node (lf 50031738707979) (lf 133606435250403) (lf 138553095848026) (lf 50031738707979)) (node (lf 11142112670088899674126) (lf 13577380161131920359472) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 94905178124558541550665770) (lf 139104597410012) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12322848423588720623630) (lf 3457383) (lf 12322848423588720623630) (lf 12322848423588720623630))) (node (node (lf 1228942) (lf 1908841) (lf 138554572243056) (lf 1228942)) (node (lf 1080961229026328744) (lf 68727597867123) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1548475) (lf 8658034801) (lf 1548475) (lf 1548475)) (node (lf 14564368595) (lf 3375485) (lf 14564368595) (lf 14564368595))))) (node (node (node (node (lf 1204363) (lf 16443482325) (lf 3408255) (lf 1204363)) (node (lf 1482921) (lf 136904835915977) (lf 1482921) (lf 1482921)) (node (lf 133602945179827) (lf 136905641320629) (lf 133602945179827) (lf 133602945179827)) (node (lf 16980091061) (lf 3547567) (lf 16980091061) (lf 16980091061))) (node (node (lf 5301985295) (lf 136903762043081) (lf 117660227125306) (lf 5301985295)) (node (lf 15637749927) (lf 15772442795) (lf 15637749927) (lf 15637749927)) (node (lf 16443220149) (lf 7986798679) (lf 16443220149) (lf 16443220149)) (node (lf 14228750536) (lf 3424567) (lf 14228750536) (lf 14228750536))) (node (node (lf 5838921751) (lf 16980353243) (lf 126458199326806) (lf 5838921751)) (node (lf 1417261) (lf 1925351) (lf 1417261) (lf 1417261)) (node (lf 12416639157) (lf 8255332459) (lf 12416639157) (lf 12416639157)) (node (lf 129207314784459) (lf 3424599) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 12550627475) (lf 65427989127267) (lf 2031736) (lf 12550627475)) (node (lf 11879702695) (lf 111830139851395719213367346) (lf 11879702695) (lf 11879702695)) (node (lf 103916399648923) (lf 1056887) (lf 103916399648923) (lf 103916399648923)) (node (lf 1712209) (lf 3539307) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11208351879) (lf 103367511432038939215052822) (lf 3539327) (lf 11208351879)) (node (lf 56628003282983) (lf 136904835670185) (lf 56628003282983) (lf 56628003282983)) (node (lf 133603213598867) (lf 139104933028021) (lf 133603213598867) (lf 133603213598867)) (node (lf 4228341815) (lf 3309861) (lf 4228341815) (lf 4228341815))) (node (node (lf 13892706439) (lf 104576584825608357357961242) (lf 128655343566906) (lf 13892706439)) (node (lf 1400875) (lf 62129722712109) (lf 1400875) (lf 1400875)) (node (lf 93696104730989123407757334) (lf 113643749955258445950943288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 127008023109831) (lf 3391803) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 12282159239) (lf 6376087639) (lf 136353804124246) (lf 12282159239)) (node (lf 12685025453) (lf 1892527) (lf 12685025453) (lf 12685025453)) (node (lf 136901614297257) (lf 8255266875) (lf 136901614297257) (lf 136901614297257)) (node (lf 5436448843) (lf 3490139) (lf 5436448843) (lf 5436448843))) (node (node (lf 14698373275) (lf 13208400238163494748198) (lf 133056342933606) (lf 14698373275)) (node (lf 62125695688745) (lf 133605898215603) (lf 62125695688745) (lf 62125695688745)) (node (lf 103366643826842) (lf 1007711) (lf 103366643826842) (lf 103366643826842)) (node (lf 63228026216531) (lf 3539313) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 13356032135) (lf 972895731106496662) (lf 102266795671606) (lf 13356032135)) (node (lf 10847144912192706764806) (lf 1925227) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1089973376486105234) (lf 1135043461982617780) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12617973936) (lf 3359023) (lf 12617973936) (lf 12617973936))) (node (node (lf 10403111059) (lf 120960977617098) (lf 117661569302606) (lf 10403111059)) (node (lf 102815948431499) (lf 139104127639757) (lf 102815948431499) (lf 102815948431499)) (node (lf 100617327796375) (lf 136905574121688) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027399367) (lf 3547567) (lf 14027399367) (lf 14027399367))) (node (node (lf 963870385950048390) (lf 63229100089443) (lf 128657491050586) (lf 963870385950048390)) (node (lf 1433647) (lf 13577380161132188991568) (lf 1433647) (lf 1433647)) (node (lf 1531963) (lf 114852675792889672121417788) (lf 1531963) (lf 1531963)) (node (lf 15906611405) (lf 3309923) (lf 15906611405) (lf 15906611405))) (node (node (lf 10335993998) (lf 15504007367) (lf 136355146301546) (lf 10335993998)) (node (lf 16174686383) (lf 1099011914909499570) (lf 16174686383) (lf 16174686383)) (node (lf 68723570860085) (lf 14093889000144529768510) (lf 68723570860085) (lf 68723570860085)) (node (lf 981902380739747986) (lf 3375481) (lf 981902380739747986) (lf 981902380739747986)))) (node (node (node (lf 13624270987) (lf 8120901719) (lf 126456051843126) (lf 13624270987)) (node (lf 127005875298439) (lf 15906726115) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443154611) (lf 8121147447) (lf 16443154611) (lf 16443154611)) (node (lf 178126521466952) (lf 3506479) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 14161240211) (lf 120410617757850) (lf 131955220676686) (lf 14161240211)) (node (lf 129205167022219) (lf 1974507) (lf 129205167022219) (lf 129205167022219)) (node (lf 100617260679318) (lf 8389615731) (lf 100617260679318) (lf 100617260679318)) (node (lf 15638143177) (lf 3359055) (lf 15638143177) (lf 15638143177))) (node (node (lf 1269907) (lf 15705358563) (lf 1884262) (lf 1269907)) (node (lf 11142112670088899641358) (lf 16175177905) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 94905178124558541550665754) (lf 139104597409980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12322848423588720590862) (lf 3539303) (lf 12322848423588720590862) (lf 12322848423588720590862))) (node (node (lf 10335993998) (lf 66528037642343) (lf 136355683172466) (lf 10335993998)) (node (lf 1466419) (lf 66528306159669) (lf 1466419) (lf 1466419)) (node (lf 16980091067) (lf 3293443) (lf 16980091067) (lf 16980091067)) (node (lf 14832804051) (lf 3391869) (lf 14832804051) (lf 14832804051))))))
set_option maxRecDepth 65536 in
private def p2404417 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69a241c0f10825 0xfe41cd4485837a 0x119a244c3db090f 0xe5a245c45f04fe) (w 0xc6c1964397880a 0x100c1bb432d84fe 0x101420143898712 0xeb620283ac891b)) (q (w 0x4ea1eec38507b9 0x12341fb448f814a 0xfa2248c377091b 0x100e2018493880a) (w 0xfa224ac09301b5 0x10341bb4497872e 0xd341a78428881b 0xc6c18e84468933))) (q (q (w 0x11c4193844e888f 0x93c2294447888e 0xc7c20f449b888a 0xca4238441f8636) (w 0x37220fc41f084a 0x43c00444258162 0xe2c1fd83a2821f 0x1fa081c0830206)) (q (w 0x49418b43a380a6 0xc0c0bb8352893b 0xa0c16c417786f2 0x6f410c40ef81de) (w 0x46c08841b7836e 0x127e18282f4837b 0x22250c03100f5 0xf02251c4110052)))) (q (q (q (w 0xddc0ef840b07da 0xf0e1ea83c28783 0xe0c1d344a5873e 0xf2e20283ca8707) (w 0x10a621483430869 0xeea253c401075d 0xe440cf84a98702 0x102620483768957)) (q (w 0x10ea256c3850739 0x1112257c0090056 0xc420944b184a6 0xfe41e344b38876) (w 0xf1620283c4878f 0xc7424044b587ee 0xfb4205445188a2 0xe7606f8377073a))) (q (q (w 0x66a1d0c3870741 0x12e60c584b781e6 0xffa25dc245034d 0xc7423343ff8802) (w 0xac03d44bd888a 0x22a260c06b097f 0x62c0cd44c381e6 0x109c18e8432898b)) (q (w 0x20c1c08390884f 0xe46014807a8703 0x130a263c3050675 0xc7c23344c981ea) (w 0xc1417944cb883a 0x133e0348078899b 0x119a1e6c4010799 0xdf423344d186f2))))) (q (q (q (q (w 0x22c26484c489a7 0xe9a262c4690826 0x3e40cd43a7890e 0x39c08e8138890f) (w 0xd4422b44d58992 0x9b224cc499085e 0x95c23044d784fe 0x134e269846289b3)) (q (w 0x136e0bc810502d9 0xf821c2c38507d5 0x87c23343e1880a 0x214044815487d7) (w 0x1376032807a880b 0x5ba199c3f70665 0x4aa26fc11b0242 0x382270c0e1074e))) (q (q (w 0x2c427043a7874e 0x114a270c3750202 0x12ba271c43b04a2 0x12403c44e5805e) (w 0x13a60a2841c89cf 0x51620e814508cd 0xe62275c0690011 0xebe1d784ed8802)) (q (w 0x105621980b10829 0xed2277c09301c1 0x11403f4387870e 0x13c61d683fc876b) (w 0x10aa279c02f00f9 0x13d607f810102e6 0x10ea27bc03b00f1 0x124c1df44f98962)))) (q (q (q (w 0x8400e807a877f 0x90e12184ba8927 0x138225dc37509dd 0x13b41f844e18126) (w 0x8d611a817087e3 0xf92277c0b10855 0x10041f143e587da 0x10060a5819687db)) (q (w 0x37227dc38702b9 0x13b41f14497892e 0x138c0ed84e487c7 0x13b6049812a89cb) (w 0x10aa27ec04b00f1 0x81c1b144ff80ce 0x140e15683568a03 0x8fa282c31705e5))) (q (q (w 0xab416d450783e6 0xf6e1fc83da8a13 0x69a1fcc48f0141 0x1a403f448f8406) (w 0x142e0ff81a680ff 0x4fc286c03d00f1 0xcec05682908a1f 0xfe409f4511866e)) (q (w 0x144e0ff821287f3 0x14560ce81210335 0x145e043808901fa 0x6f4088811d0331) (w 0xb3c165825e8a33 0xd6409383168a37 0xd6628d82f2862f 0x66c0cc80a902a9)))))) (q (q (q (q (q (w 0x1476085813e82ab 0x147e03d803700f9 0x5c2290c14b0331 0x12ac041452382f6) (w 0x67406781988957 0x6ce0dc81b28a4b 0x149e12281c70475 0xcea294c20705e1)) (q (w 0x8e2295c337015a 0xbe211cc23f03a2 0x1234198452d8216 0xf34203433186ee) (w 0x5ba246c377045a 0x6bc10d452f80de 0x14c605180a0835f 0x672299c18d0331))) (q (q (w 0x14de07d85358296 0x67a203c40706ed 0xff41a943bb8776 0xf261ea83c88a73) (w 0xeaa29dc387081d 0x4b420783ab876e 0x5410a43b786ee 0x5040ce40158426)) (q (w 0x14fe056819c8a7b 0x4c22a0c0fb0335 0x6d410945438756 0x4c0504213802a) (w 0xdda2a2c1390276 0x52c09c44038806 0x152601d813a8a8f 0xa422a5c30506b9)))) (q (q (q (w 0x11403e40a7814e 0xee61dc819e8a9b 0x67e0cf84a90729 0x8fa1cac3d5079d) (w 0x14ec1bb407180e2 0x6c03e415f82be 0xf5625a820a879f 0xc5a254c14d0675)) (q (w 0xdf41964317840e 0x5de1a28176865b 0x1382077c37d01dd 0xdfc00044b58652) (w 0xdfe1c580828003 0x20a1c5c38d0105 0x103c1bb4083871e 0xdde2058376871b))) (q (q (w 0xe2a1c7c3fb0725 0xf4c000438b87ea 0xe4e1e983b88003 0x13521dcc4b10965) (w 0xf5419643d3832a 0x4cc0de43d5864e 0xd4e278835287eb 0xbc40fb804105e5)) (q (w 0x102e01080c287f7 0x103e002803b07f1 0x14a2201c40305b5 0x80417c44b183fe) (w 0x6240cd420185e6 0x7de01d81f68967 0xbd226ac25505f1 0x7b426a44e183da))))) (q (q (q (q (w 0xab420144d581fe 0x13c60d8821a8807 0x14f2294c1410331 0x942a6453b81da) (w 0xacc15884aa8a7b 0x66406780fc8957 0x11403c454d833a 0x5ec0cd454f80b2)) (q (w 0x6b41e0455181f2 0x154e0a580fc8783 0x86a207c041081d 0x70c24645558022) (w 0x92412581a6891b 0xc240f882f08493 0xc2618582f283e3 0x5c2278c05509e1))) (q (q (w 0x6c410c455782fe 0x5c408e81148ab3 0x324205417382e6 0xac416b455b82de) (w 0x42c09c41e983d2 0x1576028855885af 0x4fc09e811b022d 0x1586027809f0abf)) (q (w 0x8961138225034d 0x12122b1c0210181 0xd8a0eac20303aa 0xaa2242c2b90302) (w 0x149c15b836302d2 0xf408a4169838e 0x9822b2c16d02e2 0x53c19e4567858e)))) (q (q (q (w 0x90c2a5414f8512 0x75c0e982368ad3 0x8de122854a83a7 0x8dc0f981d30449) (w 0xaec1af41d3844a 0x15ae0bd8196846f 0xa422b6c10b0a89 0xc34288456f8156)) (q (w 0xae41af45718346 0x40e08c81028ae7 0x4660fa804d0429 0x4422bac1f50429) (w 0x7442854577823a 0x7ee0fe81fa8a17 0x15e601f8037035d 0x8320d2c1a50579))) (q (q (w 0x3fc09c420d83de 0x15f6187833a8af7 0x15fe1ae81d5066d 0xd7a2c0c0ab0339) (w 0x34c1af45838616 0x161e07681968b0b 0xce42c4c2050629 0xc0c18084aa8b17)) (q (w 0x163602f80088957 0x1842c6458f8036 0x140e1a085028b1b 0x164610281fd05e1) (w 0x7da2c9c11d06c1 0x6140cc41f783fa 0x1f400882188b2b 0x836191820c8b2f))))))) (q (q (q (q (q (q (w 0xcfc215810b08c9 0x5d40b04599868a 0x45608f81148b37 0xb6a1c5c38b0779) (w 0x3400442db8556 0x2c424b43bd8072 0x12c26744978a12 0xc41dc800909c6)) (q (w 0xee606b8029005a 0x138a03fc04b00fd 0xee4267c07b00ca 0x16760fd82188773) (w 0x1ac24d80510011 0x1f403d806f09fe 0xe400444ff8856 0x16860dc81b48b3f))) (q (q (w 0xbe22d1c21b042a 0xb441dc41f383e6 0x1b603684ea8773 0x3b406c859b0335) (w 0x58206cc36f06ea 0x118405880db075e 0x66407681750592 0x138c1b78375033a)) (q (w 0x16427f83b90826 0x36425d44eb80f6 0xb2423080b101b6 0xea41d284ad094e) (w 0x1642758141025e 0x12c257807b09fe 0x126c1b9837500a2 0x104c04984e303b6)))) (q (q (q (w 0x78c10d40d98772 0x1f403c84e5007e 0x36624d84e301b2 0x13920f1c2c908c1) (w 0x11403e807900be 0x14403e40d981b2 0x138a1d4c009074b 0xf41fc44af859a)) (q (w 0x1f403c84e5005e 0x126c27183b900a6 0x36420e43f9895e 0x366257845f07f2) (w 0x37c04982c708bd 0xee42098375072e 0xaa40f582da87f3 0xb1c15f826108c6))) (q (q (w 0xb6e1fc83e906d2 0xda627c85070876 0x3741d7c3af02b9 0xdd41b484610162) (w 0x13d41dc841306de 0x5d427c850708ca 0x118425a845e86d3 0x67415f82c10282)) (q (w 0x104c076848308c6 0x119420e80250772 0x7c28381730856 0x133c0288009003a) (w 0x13e403c80530096 0x14a4096436f81b2 0x3741cd838307f3 0xdcc1ba84610162))))) (q (q (q (q (w 0x13d402283b90826 0x10ac1b7836908ca 0x7c00e850702e6 0x1074028804b0012) (w 0x9427c807900a6 0xdbc16d80d9099e 0x141c20e80250876 0x144004801d003e)) (q (w 0x1e4029804b099e 0x36403280d909f2 0xb6e26e80d882e7 0x1e401d81e1047d) (w 0xac017800900da 0xae06c817305b6 0x21c05281170275 0xba2017c55f0142))) (q (q (w 0xe8406d403b8202 0x366080812a80db 0x4ae0df81bb0431 0x16820b9c02701bd) (w 0x78610d82150022 0xbe017800f0abd 0x8ea16dc3af01c1 0x1c603881f903fe)) (q (w 0x15e001800700ad 0x36c0ae808d0af5 0x167a0fcc3a1070e 0xba609e8139009e) (w 0x4ea1b4c09308bd 0x4421b7c0490a1a 0x74408e82a902ca 0xdce15b835d06be)))) (q (q (q (w 0xd7c11981650551 0xd6c11a416586ba 0xd840b3823a846b 0x59415082a3046a) (w 0x6fc1fd8339037a 0x1041b981a7044a 0x164418282f305e2 0xae40c0835e82cb)) (q (w 0x14ac0de811b0116 0xbc402081650676 0x10720b2c30505e6 0x13b4209416786d2) (w 0x8ee27d838c846b 0xa861af82070625 0xa8e17982010939 0xd76014802d0011))) (q (q (w 0xda600780310141 0x12121b9c12102d9 0x6060c082b90542 0xdca150c5010625) (w 0x29407543738236 0xa8418843758152 0x1ac03380088543 0x13c40f043118856)) (q (w 0xee6029807c875f 0x7860f0809d0065 0x2940f081af06d1 0xfc01e813f0772) (w 0x14c1e780530012 0x2960958292807f 0xfe029803f00f1 0xb420981910855)))))) (q (q (q (q (q (w 0xfe029803f00fa 0x1632095c58f00f1 0x6be03e807b00a2 0xb4251804b0255) (w 0xfc0c88411035e 0xf6412c403f831e 0x17c27e412b8702 0xdd401080c4835f)) (q (w 0xfc21540c580f6 0x19e03384fc807f 0x73611f82390399 0x5440f0c1530115) (w 0x1ec00e81708473 0xb0412f423f80d6 0x18c03c4259857e 0xfa1b4c03f00a2))) (q (q (w 0x1ec00e817102fa 0x19c1b4800900d6 0x18c26f403f807e 0x1ec1de816a86d3) (w 0x2a404580c900c6 0xef40b7416b8336 0x15c0b5437580f6 0xd7a02bc369007e)) (q (w 0x5f402b416b860a 0xdd202bc06300f2 0x5f40cc423f847e 0x5e40cc405780ae) (w 0xaf60eb82bc86d3 0xdcc1b0835f017a 0xbec27040bd824a 0x1c27b81cc86eb)))) (q (q (q (w 0xef60a9819c839b 0xaf61af82bd06c1 0x2f60bc80bd0331 0x29a1e7c31b0711) (w 0xce419d83d9837e 0x68c053833c8823 0x8162088315040a 0x65a18ac27f05b1)) (q (w 0x9241b1448582fe 0xb8c16082928937 0x8c60e182308527 0xcd405681bf0529) (w 0xa560588298815b 0xdda19ac4a501bd 0x5342b5449d868a 0x129626884688947))) (q (q (w 0x3aa0c7c18f0839 0x2d605a819d026a 0x51c075c3d30331 0xf4e0a6833c826b) (w 0x22c03e80f30169 0x3d429a40b58052 0x12d6024850e895f 0x47c1768041022d)) (q (w 0xfae1f584448977 0x133e079818b032d 0x45a0e2c38b0389 0xe2e09e81390072) (w 0xfaa268c1510115 0x167a26ec21d067a 0x2ee0b781710176 0xf3e19683cf07ed))))) (q (q (q (q (w 0x3ec270c0f90115 0x7de10881f689c7 0x1422108c21f0889 0xdec281421f86f6) (w 0x836127820c89cb 0xa520c0c0890301 0x142b0424f869e 0x2f604480bc852b)) (q (w 0x7321d7c00d075d 0xdf41e7406980d2 0xf3e1a6848c839b 0x7a20fcc19103f1) (w 0x9140b441e986f6 0x91612883ce82d3 0x14121e7c37b092d 0x342aa42018402))) (q (q (w 0x125e12b826a891b 0x9b2275c147032d 0x51c045426d835a 0x64420944ed8296) (w 0x66c0c484ec8323 0x1405044f1833a 0x13c40c74117822e 0x13de006813c89eb)) (q (w 0x104202fc05f09cd 0x9fc24044f9813a 0x165404544fb88e6 0x3f227fc4ed09fb) (w 0x22280c0870112 0x39601680e5096a 0x1f428f804f0011 0x64427a818f01ca)))) (q (q (q (w 0x140e093833881cb 0x3d40c781350169 0x2d627a819101ca 0x4ea072c1eb0875) (w 0x66209ac339023e 0x51c264418f830e 0x114c10684448323 0x644075420d88ca)) (q (w 0x13d60a3819881d7 0x5ba251c0f90945 0x5e404484db0816 0x13d60bc84f48a0b) (w 0xa8a200c0fb0801 0x26c12f45098216 0xa8411b450d8402 0x28c16b42378576))) (q (q (w 0x414045450f8ada 0x136c07181968a3f 0x3d40cb40e382f2 0x159c15444db82a6) (w 0x14d6085816c8a53 0x42c16b80130275 0x15560a681988027 0x66a2afc2a106bd)) (q (w 0x6e424745618192 0x602247c2150436 0x6060bd80b90a6a 0xc4a2b3c1eb043d) (w 0x69615e855f034a 0x157a189c00f09ed 0xd520d2c1a501a6 0xe541fe822f06ea)))))))) (q (q (q (q (q (q (q (w 0xdd61a1840d0712 0xa2c1e9c58b07a5 0x15ee0a9833889ef 0x1342096c1010259) (w 0x22a268c3390af6 0xfc406d457b8296 0xe8421242e785ce 0x162e0c5808a87e3)) (q (w 0x163e0cc858d830e 0x114a2cdc3050671 0xef22cfc43b0386 0x163e2c785a181f6) (w 0x163a2d2c17f02d9 0x62c243458f8472 0x3622c7c58f0b4f 0x1b41c640d9816a))) (q (q (w 0xfc61f8838c80db 0x127605a837b0939 0x14d20afc0b502bd 0x53409c40b98172) (w 0xee0f7803a8b53 0x14d2127c2ad049d 0x158a05bc17b016e 0x5a615481690596)) (q (w 0x100a0efc1ad03bd 0xcba201c37b03d6 0x1e2248c33f0922 0x2c04b423f847e) (w 0xe3c005c0db01ba 0xa1419c409786fe 0xe3e0c4808a86ff 0x158e18381510675)))) (q (q (q (w 0xcc22d5c0d100e5 0xd822d6c02b07d6 0x5440cc45af860a 0x96e12d826a8b63) (w 0x8ee05a80b10475 0x3f22d9c25d02c9 0x6640cd80a9080a 0x25e0588096880b)) (q (w 0x40a2dac0b102b9 0x2d40b0815d006a 0x104408f8204806b 0x494090835e8207) (w 0x113618c844c8b6f 0x131c2cd81bf0add 0x16bc0df82488adf 0xc222dcc4c70b36))) (q (q (w 0x97612e85bb820e 0x4e608e81210271 0x15122dec26705b1 0x16fe0a6828501ee) (w 0xd0e1a0834308ad 0x115e18e832308fd 0x17060d3828f0679 0x118a2e1c34108c1)) (q (w 0x24c1ce45c586f6 0x6d410b439d8652 0x24c19a81de842f 0x57e07f815e866b) (w 0xe2a2e3c34508b9 0xa1419e45c98136 0x173628f85448b97 0x11da2e3c3510b8d))))) (q (q (q (q (w 0x11342274415882a 0x24c136444d88ae 0x11741a6847884db 0x17400043438686) (w 0x15c42e0400180b6 0x113e183833880b7 0x125a22bc0c90115 0x61c045445d8126)) (q (w 0x116c18f841a892f 0x2240c382bc863f 0x170609382f28ae3 0x10d2217c345085d) (w 0xf3a21ac34f0682 0x173e21d80e5004e 0x10a216dc0b105b5 0xc7422044298b8e))) (q (q (w 0xd1419383c08b8f 0x11a422f80e506f6 0x10ec2158463088a 0x106c1a884168783) (w 0x8c61a68230882f 0x28c05582d707a5 0x10da1a6c14b010e 0x9c21c45c78b8e)) (q (w 0x10e407880de8873 0x4e41c540df88b2 0x1d4104804288b3 0x10d4217407580e6) (w 0x164414782288413 0x2e2114c59b098e 0x82423c40b982f6 0x6242d54209886a)))) (q (q (q (w 0x21c2868546851f 0x142413c825e885f 0x42c09d851d029a 0xc6418d846e88f3) (w 0xc86190847e8633 0x4d60a6813507a5 0x1732237c0870b91 0x11c223fc14d0946)) (q (w 0x141218cc3190642 0x21c27b4321820a 0x6dc24d44a38296 0x62c15d80f905c6) (w 0x29412c85bb0116 0xcca052c2c10b1e 0x7c411541b78712 0x85410d81b904ee))) (q (q (w 0x7c62c282bc8373 0x6da10ac18b0ae5 0xa8410a427784fe 0x22150c18b0572) (w 0x22c207814b0026 0x2e415385bb0a5a 0x42c0b7802105a6 0x147a009c17f0a6a)) (q (w 0x121409d813d0146 0x5fc2b08534854f 0x103e06980fc8667 0xe2a00bc0170141) (w 0x22a08bc545022e 0x9e41004485820e 0xb1c08582d70642 0x126e03084be84f3)))))) (q (q (q (q (q (w 0x22060c4930181 0x1e403e80610626 0x9ea189c05f00a6 0x15e400442ef85de) (w 0x12d2249c01b0066 0x121a050c0050142 0xbc03e44b58312 0x58225fc0530142)) (q (w 0x2d40b14161816a 0x57605a815c82c7 0x362212c0b50849 0x94c0ef40d9864a) (w 0x94e04482a083bf 0x16fa096c3250259 0xdf418a428b8516 0xc561a785b48543))) (q (q (w 0x8da192c58f0945 0x2d41e742378112 0xee1a4803a879f 0xe7211dc34f0475) (w 0x5341e943498326 0x8d61948234873b 0x173a062c0850189 0x2d409643d3816a)) (q (w 0x8c61288230825b 0xea128c0b50629 0xc9c136403b8656 0x38e0a380e284db) (w 0x5a216dc34f05b5 0xd042014169856e 0xcd60c98334862b 0x148a00fc01f00e1)))) (q (q (q (w 0x22038c56b0192 0x1e4273800d003e 0x3f200fc06f00f6 0x17c03a819b01a2) (w 0x51c0a5806302fa 0x1234008859c81a3 0x336066808a81fb 0x100e0c3850109d5)) (q (w 0x1092251c0270b8d 0x112422584e781e2 0x11ec273847689d7 0x109c25184eb063a) (w 0x139e06480c28947 0x66a0c7c147031d 0x15ec15342df85be 0x2140528236854f))) (q (q (w 0xafc0bf8321054e 0x66c0698552854f 0x63c0bf855f0332 0xbc0a5836e81a7) (w 0xbe029807d097e 0x34c01782950925 0x34e029807900fa 0x6341af840f0335)) (q (w 0x1234007813f05da 0x1e403e801b0012 0x3e189814b00a6 0x3c0fa81b90141) (w 0xc4c0a5805301a6 0x52c16084be8037 0x6c15380a50626 0x6e189814b00a6))))) (q (q (q (q (w 0xd2069c2ad08c1 0xaac157835f02ea 0x23c15081b705f6 0xb3422f848b039a) (w 0xe1c21280270876 0xddc1c683e9095a 0x2c41a7806d0712 0x77a01ac0b508ce)) (q (w 0x122c01382dd077e 0xb1c21d80e508be 0x120c01a84610592 0x3c42b3403581ae) (w 0xb04166844b086e 0x30a0dcc2c70892 0x9c21d40c38666 0xafc16382c90782))) (q (q (w 0xc42153c42b016a 0x834022807909e6 0xfdc0d683c50876 0x114c0f7832d07aa) (w 0x7c1f58465088a 0x7e231846702ae 0x10ac05a83eb0399 0x11a417e833f003e)) (q (w 0x7e231846708ca 0x35c0be80d10331 0x504237854c81a3 0xbf419f844d0b5a) (w 0x117c233846508d2 0x10ac05a80d7003e 0x13d4045401f81a2 0x13f2068c5370aa2)))) (q (q (q (w 0x664106c19d019e 0xbf419f85ad0282 0x2d429b846708d2 0x119422680d10856) (w 0x5e4045401f803e 0x614045417b82f6 0x5e41a6808a855f 0x2ac1ce4179819e)) (q (w 0x35c2a642dd810e 0x7c0a6819d05ba 0x49c14583388623 0x45a145c14d023a) (w 0xc44145839d050a 0x15540ce817905ba 0x7e06b801f029a 0x147c2d241178a66))) (q (q (w 0x157c0d282b9019a 0xa0c13f8096819b 0x6dc23082ff095a 0x31c12985ad06ee) (w 0x22c1f580b50696 0x119c23284630856 0x66c07680cd089a 0x4a408b81410296)) (q (w 0x7c0c6801f031e 0x14dc2d3808a812f 0x25c129c18f022f 0x28c0454097803e) (w 0x6740bf818b0716 0x63c04b814d0aaa 0x324276401f803e 0xb341e940978a6a))))))) (q (q (q (q (q (q (w 0xa9c0db84610916 0xfac21580b5068a 0x119c25e846908c6 0x73c0cf428581da) (w 0x2c410f829b0016 0xc04005c0b5055a 0x13ec141827f0502 0xe241f481b70662)) (q (w 0xddc256840707da 0x3bc0bb812a833f 0xa12077c2ad049e 0x66c0cc8141012e) (w 0x7ac1e74097803e 0x66c0a384e08257 0x25e29080970332 0x10aa0bbc2790a1d))) (q (q (w 0x151c07f84610476 0x7c0ca81770146 0x153404b817501ae 0x6de04b80d7032a) (w 0x5740dc831d0829 0xe641cb84a707d2 0x151c07f82cd0946 0x109c22380d70146)) (q (w 0x8240db8451055e 0x6540bb80cf02ea 0x6de06b801f012e 0x25c0ca8177054d) (w 0x65600f81b701ae 0x67428a814b071d 0x25a0cac097032a 0x25e0ca8537041a)))) (q (q (q (w 0x25c0a384b50115 0x14ca04bc1950a6e 0x66a0cac0970296 0x63c0bf853508ae) (w 0x10ac1088034836f 0x4a4233844508c6 0x7c0ca81b705ca 0x63c08b84bd012e)) (q (w 0x3ac278401f812e 0x104a01ac01f0826 0x5dc0ce4097858a 0x80407182d681d7) (w 0x45e05a842a81c7 0x66407a80f3055d 0x62425b4177833a 0x6e62418462832b))) (q (q (w 0x12420e7c3130069 0x119c23482fd0916 0xfc18c846508c6 0x7ae0e78141006a) (w 0x42c12f83210401 0x2e427680ea841b 0x38a05cc1eb041a 0x97c0f585090216)) (q (w 0x7e205cc0b90596 0x3ae20980e38162 0xfa415080d308d1 0x20400541f98712) (w 0x67c07782230442 0x7e4239842d08d6 0xe841f483fd07da 0xfc1c68389080e))))) (q (q (q (q (w 0xd409484c90826 0x7ac17280b90412 0x73c07681470282 0x2c18d845e8017) (w 0x52c0a3808b0966 0x941dc400b839e 0x3cc20984250103 0xe840c4819b01da)) (q (w 0x22c18d80b5071a 0x2c23a846d0862 0xd40e781470296 0x3aa005c0b90412) (w 0x6740bb817501da 0x10cc05a838d0332 0x93c134806c81d7 0x3cc16c8413082a))) (q (q (w 0x22c0c4819b01da 0xf9407581470296 0x2d4104849d070a 0x11ec23b82ad0866) (w 0x99c12740eb8902 0x3b40c882d90826 0x16f412740ef855a 0x104c07183e707de)) (q (w 0x6740bb817501da 0x11ec15684330332 0xfa407740e38902 0x10941cc839707da) (w 0x3b40c884130102 0x52c04581890336 0x11dc07580e3028e 0x120423d84710866)))) (q (q (q (w 0x2e401a82090016 0xf5c047825a8017 0xc0c1dd83930702 0xf741fb81e9065e) (w 0xe241118221070a 0xc6c13b80c7093a 0x117c045848b0876 0x3cc0cb4081868a)) (q (w 0x204215408f8312 0x51c0a5803f08c6 0xb9414b83130282 0xb2c20980350592) (w 0x11a405c800b03d6 0x3c4095400b88ce 0x2060a5846e807f 0x13404580b70011))) (q (q (w 0x11e4217832100aa 0x136163810b059e 0x124c1d781fb0ab1 0x19c03c807d00de) (w 0xd402682cd00a6 0x184004404d8016 0xa54029805f00f2 0x19e1d0842480ab)) (q (w 0x2c02680550069 0x2b4177813e809b 0x12342ac809f0362 0x1e4030807d0012) (w 0x156029831300be 0x17e21583d308c1 0x13401a80550015 0x13fa005c00b059e)))))) (q (q (q (q (q (w 0x2c01ac537096a 0x6640a580cc8017 0x2c0bf819b09ea 0x8416480c2809b) (w 0x42c29a801302de 0x4e005817f009a 0x100411b818f0115 0x4c20081b702fe)) (q (w 0x692009c00b02fe 0xb2c0bf819b09ea 0x22a026c00b0026 0xc2407480b30a8e) (w 0xb2c085853504be 0x5fc00982c5009a 0xbc00f40138016 0x1152009c0130826))) (q (q (w 0x3a017c42d06a2 0xc4c00f404d8142 0x52c02640558826 0x104c00f801300aa) (w 0xd2c23240138016 0x12bc045404d8856 0x2c0c780130972 0x10ac1a784608027)) (q (w 0x4c129800a80ab 0x1be01384248027 0x6640d2814b036d 0x2860c7817f0336) (w 0x2c209801b003d 0x8fa005c013059e 0x424004401380c6 0x7e02085488037)))) (q (q (q (w 0x3f2056c11f0b25 0x161c16c40b3800a 0xfe013803e816f 0x11f205cc04b0ae9) (w 0x862061c37d06f2 0x11ea008c011001a 0x6d2063c37906f6 0x14c1d182190022)) (q (w 0xf441d0806e8023 0x1be01581c3045a 0x1bc18f843907e1 0xac05a843b08c2) (w 0x3360c285b080df 0xa6c118815b09c9 0xe241f2839507fa 0xdec05a849d081a))) (q (q (w 0xdd2071c02b055a 0x3a601580b502be 0x3ae0d081a30499 0x94414e84d50459) (w 0xf2c1d681c30162 0x1452077c02b07c2 0x1464037820101da 0x104c21484a50016)) (q (w 0x1be015825f02ae 0x1bc06685a10115 0xb0416284b50172 0xb0410981ed057e) (w 0x22a037c0eb0482 0x3f62d084b5019a 0x6f40028039042d 0x81c17a84a90676))))) (q (q (q (q (w 0x70c071411f83fe 0x4a62cb81b481c7 0x10ec23080e308c5 0x132a071c1570852) (w 0xac063812b8016 0x114c037824101c6 0x107404a84d681c7 0x12ac04181ab0002)) (q (w 0x7b411681c508be 0x17402c80110426 0xac15882b30606 0x460fa81108003) (w 0x10740a18091025d 0xd5c1aa800108be 0xffc1e6838d0756 0x2d420483db080e))) (q (q (w 0x145a000c02b008a 0x40ba807506ba 0xa5c03d807908c6 0x7b411780590016) (w 0x31c20383cd0426 0x9340ec802b016a 0x90410981f503fe 0x1bc07182c701d6)) (q (w 0x623381570852 0xb1c000800b083d 0xac071806f018e 0x104c04980de8003) (w 0x106c22a80b50596 0xe341d082c70016 0x55c21480b500de 0x1bc06380e30056)))) (q (q (q (w 0xb1c22a831b0002 0x6071800108b6 0xff202ec30700e9 0x1062041c4e501de) (w 0x1082048c43d0652 0xfd204ac46b0652 0x4a410c40df8072 0x32c06040e380a6)) (q (w 0x25415482cb00ba 0xcda02ec0590386 0x25610384b104e2 0x30616981950471) (w 0xcdc28c827105e5 0x3bc23040cb8952 0x22077c35507fa 0x5d403a80610aba))) (q (q (w 0x76406582fb01de 0x254209843b049a 0x10a412082cf058e 0x25606680b902ae) (w 0x8bc116805d0121 0x2d412083cb0712 0xac17581ed02ae 0x30422b82a880bb)) (q (w 0x5d40cc819b02a6 0x76402e83fd06aa 0x934175850b03ae 0x47c071821305f6) (w 0x3ac06680950a22 0x55c21482410172 0x42000c00100de 0xcec17882f302a2))))))))) (q (q (q (q (q (q (q (q (w 0x171400040118952 0x1202000c45300de 0x4234405d8186 0x1be06984628003) (w 0x20e231808308c1 0x5d40cd80ed00bd 0x118c21d81570106 0x3d41de408381fa)) (q (w 0x20c20981950116 0x4aa041c22b019a 0x90404140918056 0x55c21484530406) (w 0x534189408381d6 0x20e0418000812b 0x7dc025851905e9 0x3a417d805900f2))) (q (q (w 0x101c1ff815706aa 0x8d205cc02b016a 0x3b40a080db02b2 0x2e40ba819b0332) (w 0x24c1c683a10756 0x114c05a841d0652 0xdec04a802b0826 0x117c07e82cb08c6)) (q (w 0xb1c11581570852 0x410180eb0106 0x10fa000c4690482 0xb7a041c44106fa) (w 0x6341af8095831a 0x7c40cd40b98002 0x2e600080b9031a 0x4185831702a9)))) (q (q (q (w 0x3e417140c18172 0x100402980a48187 0xc5c060800b09a6 0x29601580010172) (w 0xb2c15f818d0809 0x3a05cc0a50002 0xb2c05c8119057e 0x66a007c001014a)) (q (w 0x144c0d340a581ee 0x97c0eb828704e6 0x22c2c6821502d6 0xcdc295801102a2) (w 0x55c0078305098e 0xedc20e400f8002 0xbd4022805301fe 0xcc40f682fb091e))) (q (q (w 0xd4405a8241048a 0x13a401584610876 0xac233800b0122 0x2542db81548023) (w 0x30a048c18d0a66 0x16ec04540958576 0xb04048825f0802 0x7540df8095031a)) (q (w 0x3c101824b034e 0x92c00840918002 0x3c10e809109a6 0xaac05b40118002) (w 0xbec0a083e906be 0xc6c0e682770712 0x634163845f0916 0x119c15f84d308c6))))) (q (q (q (q (w 0x3c10e80b50022 0x114c01583510002 0x24614484d08023 0x4411382490001) (w 0x14fc1714001801e 0x31c02e400f8526 0x4e0be80128023 0x10aa02ec06f08d1)) (q (w 0x24c21140018002 0x1714234406f88da 0x60098000816f 0x82a05cc0a90add) (w 0xac11640c18056 0x31e015820e8187 0xe22065c02b03b9 0xac1c640d38056))) (q (q (w 0x3a6015840881c7 0xc52075c02b0819 0xac24e40ef8056 0x47e015823a8233) (w 0xd22036c02b00d9 0xac19a41298056 0x2e015800a8257 0x31a015c54307bd)) (q (w 0x3405940c78792 0x53c0d9827a801b 0xd8204dc09b0512 0x7440e540b38242) (w 0x24c08082e6827f 0x50e1b5836706ca 0x51e232834708c1 0x140a050c5550141)))) (q (q (q (w 0x544227414f8242 0xdec069853882af 0xaf20acc341055a 0x172a0adc089061e) (w 0x5b20afc37f0b12 0x115a0b6c16f0816 0x5de0cd81990152 0x31e0d680c701d5)) (q (w 0x5342aa81790339 0x14cc26f817682f3 0x60e031818302e2 0x117a0c2c32508fd) (w 0xc8c232418989b2 0x6e027801a8323 0x4140af82c50309 0x13e2c7810b0266))) (q (q (w 0x22a0afc4c10035 0x1ac099810500e2 0x2ec16940718036 0x1ac027817902fe) (w 0x6c00180710136 0x57c029810b04c6 0x2fc2ab8178809f 0x6e00d806b009e)) (q (w 0x672027c0e508c5 0x2e41c5406b8146 0x5342a640718146 0x2e61a884528137) (w 0x5e205dc1270aa9 0x23a05fc55502fe 0x22a082c00b029a 0x53404c84f90176)))))) (q (q (q (q (q (w 0x1552082c1050016 0x67400584c90272 0x416005814d020a 0x28c04580cf0aa9) (w 0x2c0a6819d0016 0x21c04d800a8217 0x9440f1409b8216 0x7c2085c42b02ea)) (q (w 0x1741a94127860a 0x16a407f810b08d2 0x2c164820902ea 0x2ac19c859b05f6) (w 0x15540ce854d08b2 0x104c005814d0136 0x674051854c8137 0x41404d843a8217))) (q (q (w 0x52c04c810a8137 0xe2c2c0859a820b 0x2dc0a58087020a 0x41604d84d30136) (w 0x149204dc4d30135 0x26c08284ff029a 0x41618785708137 0x158c0ab83d90b51)) (q (w 0x12940054107820e 0x4ce161809a8217 0x110209cc2530135 0x13820abc00b06f2) (w 0x14dc2aa819d0516 0x4e42218157029a 0x20a04dc1330136 0x26c05f800b05a2)))) (q (q (q (w 0x22c0c080a08107 0x44201817f0296 0x440bf81990016 0x20e041809b0016) (w 0x4f2050c275014d 0x6e0a685a90036 0x20e04d80bf0105 0x20e04180d10135)) (q (w 0x139c0bb80f70179 0x16940cd816f0042 0x152010c05502fe 0x841a1852f02fa) (w 0xc14178402180aa 0x29e0c984948137 0x5a205ec0b505b5 0xc9c06340d1838e))) (q (q (w 0x4611c8010818f 0x11a2099c32908b9 0xf8c07041398b86 0x94c085414b8536) (w 0x42c269800a8217 0x1d600c80748017 0x21c005814d00e1 0xa242cd808080e3)) (q (w 0x22c038800b029a 0x282038c19d031e 0x53403840818376 0x28c27f40718016) (w 0x2c0a6819d0a4a 0x65c207816a8143 0x2140c584cf0716 0x2c00d814d0112))))) (q (q (q (q (w 0x28e00d807180e2 0x28400d8071016d 0x28405140718016 0x2fc00540a18016) (w 0x12b424181728147 0x2d4193810b8232 0x4dc10d842b088a 0x151400b856d05da)) (q (w 0x20c0448085040a 0x104c22f846908c6 0x534208808d0142 0x121408140178016) (w 0x284005814d0a8a 0x2c0a6801700d6 0x5e005814d05d2 0x1ae005814d05d1))) (q (q (w 0x86c22281910215 0x4d42158081016a 0x20c09b810d0212 0x284209846908c6) (w 0x2c0a6801f011a 0x7c024813a803f 0x5c035809f0012 0x22a00bc00b029a)) (q (w 0x2c0a68107011e 0x5c167806b0132 0x7c05d8204803f 0xb3c0a684110142) (w 0x5e00b806b0016 0x4f42d184bb0821 0x20c0ed80530276 0x5c001800b029a)))) (q (q (q (w 0x137405a80c6803f 0x2ac215845f088a 0xe4403c854d008a 0x5340418061033a) (w 0x7c00b80710016 0x11a41a2842a803f 0xc07385308093 0x11a42cc801e8007)) (q (w 0x2fc0ce80030b52 0x5c050800b029a 0x120c163805e8007 0x76c209846308d2) (w 0xc05080178106 0xc167800b0036 0x2c04e80168017 0xd405180a10006))) (q (q (w 0x16bc06a854a8007 0x5e07280ca8017 0x30200dc18d02a9 0xb2c209401f835a) (w 0xa4412e85b2806b 0x592029c087029e 0x13424c8149053e 0xc142dc852b0116)) (q (w 0x5ac12384990572 0xa7c1fd405f809a 0x91c24c805f044e 0x68c026830502d6) (w 0x16dc0f0405f8492 0x17e02f818b06b6 0x166c035c1bf098d 0x124026824900be))))))) (q (q (q (q (q (q (w 0x24c015826a80bf 0x8f40178417008e 0xdb41b88111007a 0x97c114402b81fe) (w 0x14ac0e9859b0512 0x2c01080ad0116 0x124182805f0932 0x2b40458153009a)) (q (w 0x17c026800b0042 0xac01a402f8092 0xa2413e8445010e 0x69c0fe849f04aa) (w 0x8a4152859b037e 0xadc295822502a6 0x134182854b005e 0xae001804900be))) (q (q (w 0x4840a7806b00a5 0xbc15a802b0116 0x124005854b0b5e 0x4aa005c04d00be) (w 0x32a015c02701e2 0xc00d402f8386 0x11e09280b28037 0x29a026c15106d1)) (q (w 0x2e421540538162 0x144025800880bf 0x146160845e8097 0x15c08b406b8652) (w 0x1ca040c00300e3 0x1841c840738246 0x21617d81588107 0x10ea03ac07500f5)))) (q (q (q (w 0x117c20e84630056 0x1182015c04f0826 0x134045404f89de 0x22a026c5510b42) (w 0x6640cd83730152 0x154402684a502fe 0x66c0938564810f 0x2dc269817f02b6)) (q (w 0x2bc001804f010e 0x4c401283b4809f 0x29c2448132810f 0x23e001841c811b) (w 0x2660cc811b09c5 0x1404089409d816e 0x45400384e6813f 0xc0f8815b0aca))) (q (q (w 0x134c093809f024e 0x27404c80d70006 0x24404540998336 0x104182809b04be) (w 0x5fc0c585770226 0x47400184d3016e 0x24c04380bc8083 0xec41c182c108be)) (q (w 0x1074215803d02ba 0xd9c1b2817f0aee 0x5d407f800306d6 0x2f40128076810f) (w 0x15dc2158039007a 0x1340ba80ff0006 0x23c160845f0126 0x11840208087094a))))) (q (q (q (q (w 0x129201cc04f0132 0x14ec06c403d8b42 0xec42568383014e 0xd94080815d0766) (w 0x14f409740418126 0xec4256838301c2 0x1361b583670766 0x11401283a7025d)) (q (w 0x58402c807900f6 0xd940ce8141009a 0x10ac049836b06ce 0x23c0ba803d02f6) (w 0x1704045404d809e 0x104232804d019e 0x5d40478039009e 0x5ec215826504be))) (q (q (w 0x1292026c051007a 0x22a03bc04d0b62 0x1dc026803d090e 0x1361518464807b) (w 0x114a03bc2c30875 0x16422281c10a0e 0x5840ef80cb005e 0xe641cf84a70786)) (q (w 0xd940f3802701c2 0xc20e809306d6 0xb8c146800e805f 0xb0422f80fb005e) (w 0x15040bf842b02ea 0x163c027807708c2 0x10420e400f807a 0x3c232402f8006)))) (q (q (q (w 0x5d4160845f005e 0x13c2a0817f0856 0xfac00f400f807a 0x111417c801f83da) (w 0x70c1e3845303e6 0x9c070814b0736 0x13c1b5836706ca 0xaac23080770072)) (q (w 0x163c20e8093001e 0x99412f8003007a 0xf8c14c402f80a2 0xd94049825701c2) (w 0x9c028804186d6 0x3c155802f08ca 0x10742308077009e 0xb840cd400f8006))) (q (q (w 0xbe01e800f0b1a 0x22c185801f05ed 0x1114136827d012a 0xf1c1ed845303e6) (w 0x52c232839b0386 0x117c049804101c2 0xdac1b3836504be 0x118403b8039009e)) (q (w 0x163c0078003083a 0x7e160802f007a 0xbec0b681430855 0xb0422f825706be) (w 0x1074230803901ae 0x119402780ed0006 0xaac07c808b0b06 0x163403b8027003e)))))) (q (q (q (q (q (w 0x66a00fc03d001e 0xf4007801f0b1a 0x7e2ad85a4801f 0xe6c1c1836707f1) (w 0xdac06e8003083a 0x4040b1854f009e 0x107409384650856 0x3c001836509a6)) (q (w 0x3b406e8399094e 0x66c00f804f06d6 0x1192017c0d70072 0xbc05b403d824e) (w 0x3c05b402f801e 0x134a017c02f031a 0x162c0cd4041801e 0xa62028c0b7077a))) (q (q (w 0x62404683ed05aa 0x133405384650732 0x10ec166825f08be 0x35c1b28483004e) (w 0x11840178039009e 0x10405b8003083a 0x4140284059801e 0x1de0078041016e)) (q (w 0x50c218817f003d 0x6a40f2857f05f6 0xa6413781c10556 0x9f41f683db053a) (w 0x36c04683990736 0x119412b807701da 0x97c037846d099a 0x164013843f059a)))) (q (q (q (w 0x104230841d016e 0xd9c1b2802f004a 0x13c06b800306d6 0x142007c00f0072) (w 0x67200fc0fd0112 0x152a00fc01f0472 0x2ac045402f8002 0x89401cc57d067a)) (q (w 0x3c15c82b70472 0x2da020c0fd016e 0x2da01cc2390072 0x8e40cc80fd031a) (w 0x8c021828e809f 0xc34294813f000e 0x62c10a80c906c6 0x104017804f0112))) (q (q (w 0x3c05b82c9003e 0x344293401f81fa 0xbe112805a8047 0xadc011856904c1) (w 0x8e4045802f0342 0x3f405b818b030e 0x8e00f800f058e 0x54019807f0011)) (q (w 0x32429482330392 0x5ac12182270072 0x8c0cd804106c6 0x2dc06b801f0592) (w 0xd8a00ac00f01fa 0x3c0c582b9048e 0x14a200fc0fd016e 0x30c0e0819b0192))))) (q (q (q (q (w 0x7bc01d83f3072a 0x1194120801f08a6 0xae417d830506c6 0x10741b2818b042a) (w 0x10ac0018445001e 0x3f405b80150306 0x5411c8532802b 0x134a00ac0fd016e)) (q (w 0x3e0078015057e 0x3c20980a509a5 0x334261819a802b 0x54007841309b6) (w 0x442ca4015831a 0x3dc07a80f30116 0x7e00a800f0826 0x104c0ce81950021))) (q (q (w 0x25a008c015001e 0x3e00f8011001e 0x14010810f028d 0x3c16c4005800e) (w 0x5600780d28023 0x3a200fc00f01c5 0x3c0754021801e 0xbe1ac84648047)) (q (w 0x47a019c30908c9 0x3c0364039801e 0x3e00781288077 0x1192006c2e50019) (w 0xb41d240018002 0x10e029845e8083 0x2c401d82c102cd 0x118407680f70826)))) (q (q (q (w 0x107403580b500aa 0x13201dc42b0006 0xe407f810104b2 0x3f40ce8175031a) (w 0x1ac23084130336 0xec1628003083a 0x1a42cf40398856 0xb400b8009009b)) (q (w 0x8c1e180250052 0x10ac05a846100aa 0x214262404f8876 0x3140ba812d005e) (w 0x6740cd804501be 0x107406b807d0a2a 0x2d401083830006 0xbe23080550856))) (q (q (w 0x4b428c803308d1 0x10ec022803701de 0x1074168851b00fa 0x22c21580b50006) (w 0x3b407a80f30706 0x2d4231802f0042 0x118402a842b0072 0x118c018804e8043)) (q (w 0x8603180390042 0x128401c804f08c5 0x13400b402f8042 0x1401184630786) (w 0x240178057058a 0x11840128029005a 0x84250843b0006 0x22002c02100f6)))))))) (q (q (q (q (w 0x111402081af0106 0x5e001841d0656 0x3d424b4005800a 0x504267819d0332) (w 0xc0a24021800a 0x9f42814023800a 0x3d407980110116 0x8c0ce819901da)) (q (w 0x174038801507d2 0x8409c82c508c6 0xc00b80050282 0x46040801e800b) (w 0x6a003c00700e9 0x2200ac533008e 0x6bc24d804b09e6 0x640398006802f))) (q (q (w 0x14cc03c807b0096 0x400a4007831a 0xb1c006803b007a 0x66c076800f08be) (w 0x9402f8017031a 0x118a000c02d0826 0x10ac2308039007e 0x120c15f8462801b)) (q (w 0xb1c007c45f001e 0x104c0008469001a 0x241d4802d004a 0x18c032806100be) (w 0x10ec0d78003083a 0x3c20e4001802e 0x3416384130006 0x1c23480250092)))) (q (q (q (w 0x12c041841300f6 0x5c21d800100f2 0x1c0be8170800f 0x1e403d804b003a) (w 0x19c00840018002 0x1e23080550856 0x10a002c0050825 0x118421580390372)) (q (w 0x9c00340098826 0xaa003c4130372 0x35c003400d81ae 0x2606b8008800f) (w 0x52000c0010889 0xc006400f848e 0xafc01a82c90002 0x2200ac005001b))) (q (q (w 0x10d4004c0110742 0x54000832b001e 0x22007c00d08c2 0x3400a800f0932) (w 0x22007c0010656 0x4195800f0016 0xb1c004c00d002a 0x22002c0050017)) (w 0x1c21d400d859a 0x2c00482c1001a 0x1074000832b000a 0x130006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2404417 : (runProg 5 (evenMask 217) (s2404417,get4 s2404417 0) p2404417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h12 h16 h95 h111 h112 h114 h123 h125 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R (R (R Z3952 u14 14) u48 48) u112 112)
  have u79 := (R (R (R Z3972 u15 15) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4070 u32 32) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z2151 98),Z3875,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u18 Z890 18),Z2664,Z4167,(R u18 Z890 18)⟩,⟨Z1248,Z2977,Z1248,Z1248⟩,⟨Z1535,Z3328,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z237 65),(R u12 Z2239 12),Z4045,(R u65 Z237 65)⟩,⟨(R Z966 u81 81),(R u119 Z2729 119),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u82 Z1325 82),(R u63 Z3029 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1735 98),Z3543,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2329,Z4112,(R u65 Z452 65)⟩,⟨(R Z1070 u81 81),(R u127 (R u119 Z2837 119) 127),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1394,(R u63 Z3126 63),Z1394,Z1394⟩,⟨Z1852,Z3684,Z1852,Z1852⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4136 u48 48) u112 112),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1155 u55 55),(R u119 Z2895 119),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨Z1471,(R (R Z3226 u125 125) u128 128),Z1471,Z1471⟩,⟨(R u119 Z2000 119),Z3801,(R u119 Z2000 119),(R u119 Z2000 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z2161 98),Z3883,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u82 Z910 82),Z2682,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1273,Z2997,Z1273,Z1273⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3341,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2271 u76 76) u112 112),Z4055,(R u79 Z340 79)⟩,⟨(R u82 Z1007 82),(R Z2751 u125 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1341,(R u63 Z3036 63),Z1341,Z1341⟩,⟨Z1746,Z3577,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z550 79),(R u78 Z2374 78),Z4119,(R u79 Z550 79)⟩,⟨(R u82 Z1103 82),(R u127 (R u119 Z2846 119) 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1424,(R u63 Z3136 63),Z1424,Z1424⟩,⟨Z1898,Z3722,Z1898,Z1898⟩⟩,⟨⟨(R u79 Z657 79),Z2598,(R (R Z4140 u48 48) u112 112),(R u79 Z657 79)⟩,⟨(R u119 Z1168 119),Z2935,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨Z1481,(R u63 Z3235 63),Z1481,Z1481⟩,⟨Z2014,Z3826,Z2014,Z2014⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2200,Z4017,(R u65 Z127 65)⟩,⟨Z926,(R Z2696 u114 114),Z926,Z926⟩,⟨(R Z1282 u81 81),(R Z3013 u114 114),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u63 Z1568 63),Z3496,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z346 79),Z2300,Z4061,(R u79 Z346 79)⟩,⟨Z1038,Z2767,Z1038,Z1038⟩,⟨Z1367,Z3094,Z1367,Z1367⟩,⟨Z1792,Z3593,Z1792,Z1792⟩⟩,⟨⟨(R u79 Z556 79),(R u63 Z2396 63),Z4123,(R u79 Z556 79)⟩,⟨(R u82 Z1114 82),(R u127 (R u119 Z2852 119) 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u96 Z1433 96),(R u63 Z3140 63),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u98 Z1936 98),Z3741,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z664,(R u119 Z2621 119),Z4156,Z664⟩,⟨(R u8 Z1192 8),(R (R Z2959 u123 123) u125 125),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3240 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2093,Z3835,Z2093,Z2093⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z2221 u111 111) u123 123),Z4038,(R u65 Z221 65)⟩,⟨Z948,(R Z2722 u55 55),Z948,Z948⟩,⟨(R u18 Z1290 18),(R u63 Z3019 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3538,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2325 u111 111) u125 125),Z4104,(R u65 Z446 65)⟩,⟨Z1058,Z2788,Z1058,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),Z3639,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z618,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4129,Z618⟩,⟨Z1132,(R Z2881 u55 55),Z1132,Z1132⟩,⟨Z1452,Z3222,Z1452,Z1452⟩,⟨(R u98 Z1949 98),Z3774,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u119 Z2633 119),Z4161,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1223 96),(R (R Z2964 u123 123) u125 125),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u96 Z1527 96),(R u63 Z3265 63),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2114 u97 97),Z3861,(R Z2114 u97 97),(R Z2114 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z2154 98),Z3880,(R u65 Z24 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2665,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1259 u17 17),Z2978,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u78 Z1536 78),Z3333,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R u65 Z238 65),(R u12 Z2243 12),Z4046,(R u65 Z238 65)⟩,⟨(R u82 Z997 82),(R u119 Z2730 119),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),(R u63 Z3030 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1736 98),Z3553,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z2361,Z4113,(R (R Z509 u66 66) u76 76)⟩,⟨(R Z1072 u81 81),(R u127 (R u119 Z2840 119) 127),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1403,(R u63 Z3127 63),Z1403,Z1403⟩,⟨Z1866,Z3686,Z1866,Z1866⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4137 u48 48) u112 112),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1156,(R Z2911 u128 128),Z1156,Z1156⟩,⟨Z1473,(R (R Z3227 u125 125) u128 128),Z1473,Z1473⟩,⟨(R u119 Z2003 119),Z3803,(R u119 Z2003 119),(R u119 Z2003 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2191,Z3884,(R u1 Z100 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2691,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1274,Z2998,Z1274,Z1274⟩,⟨(R u96 Z1541 96),Z3488,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2275 u76 76) u112 112),(R (R Z4056 u48 48) u112 112),(R u79 Z341 79)⟩,⟨(R u82 Z1009 82),Z2753,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1363,(R u63 Z3037 63),Z1363,Z1363⟩,⟨Z1752,Z3579,Z1752,Z1752⟩⟩,⟨⟨(R u79 Z551 79),(R u78 Z2375 78),Z4120,(R u79 Z551 79)⟩,⟨(R u82 Z1107 82),(R u127 (R u119 Z2847 119) 127),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u96 Z1425 96),(R u63 Z3137 63),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z1900 u97 97),Z3733,(R Z1900 u97 97),(R Z1900 u97 97)⟩⟩,⟨⟨(R u79 Z658 79),(R Z2616 u55 55),Z4153,(R u79 Z658 79)⟩,⟨(R Z1176 u95 95),Z2946,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1494 u95 95),(R u63 Z3236 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u8 Z2021 8),Z3829,(R u8 Z2021 8),(R u8 Z2021 8)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2217 u111 111) u123 123),(R (R Z4025 u48 48) u112 112),(R u65 Z128 65)⟩,⟨Z935,(R Z2697 u114 114),Z935,Z935⟩,⟨(R Z1283 u81 81),(R Z3015 u114 114),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u63 Z1571 63),Z3498,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R Z349 u72 72),Z2307,Z4063,(R Z349 u72 72)⟩,⟨Z1051,Z2768,Z1051,Z1051⟩,⟨Z1370,Z3096,Z1370,Z1370⟩,⟨(R Z1794 u97 97),Z3594,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u79 Z557 79),(R u63 Z2399 63),(R (R Z4124 u48 48) u112 112),(R u79 Z557 79)⟩,⟨(R u82 Z1115 82),(R u119 Z2855 119),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 Z1438 96),Z3199,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u98 Z1937 98),Z3756,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z2623,Z4157,(R (R u78 Z718 78) u80 80)⟩,⟨(R u96 Z1210 96),(R (R Z2960 u123 123) u125 125),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3242 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2102,Z3840,Z2102,Z2102⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2222 u111 111) u123 123),Z4040,(R u65 Z231 65)⟩,⟨Z952,(R Z2724 u55 55),Z952,Z952⟩,⟨(R u82 Z1316 82),(R u63 Z3023 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3539,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2326 u111 111) u125 125),(R (R Z4105 u48 48) u112 112),(R u65 Z447 65)⟩,⟨Z1063,Z2794,Z1063,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3641,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z637,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4131,Z637⟩,⟨(R Z1151 u55 55),(R Z2883 u55 55),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z1455,Z3223,Z1455,Z1455⟩,⟨Z1958,Z3787,Z1958,Z1958⟩⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z2644 u123 123),Z4163,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1226 96),Z2965,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u96 Z1528 96),(R u63 Z3266 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2115 u97 97),Z3866,(R Z2115 u97 97),(R Z2115 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z2157 98),Z3881,(R u65 Z25 65)⟩,⟨(R u82 Z906 82),Z2678,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1262,Z2992,Z1262,Z1262⟩,⟨(R u96 (R u78 Z1538 78) 96),Z3335,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩,⟨⟨Z300,Z2252,Z4048,Z300⟩,⟨(R u82 Z998 82),Z2732,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),(R u63 Z3031 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1739 98),Z3574,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z512,Z2363,(R (R Z4115 u48 48) u112 112),Z512⟩,⟨(R Z1074 u81 81),(R u127 (R u119 Z2841 119) 127),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u12 Z1404 12),(R u63 Z3128 63),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z1875 u33 33),Z3716,(R Z1875 u33 33),(R Z1875 u33 33)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z2594,(R (R Z4138 u48 48) u112 112),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1161,Z2912,Z1161,Z1161⟩,⟨Z1478,(R u63 Z3232 63),Z1478,Z1478⟩,⟨(R Z2006 u111 111),Z3806,(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2193,Z3885,(R u65 Z125 65)⟩,⟨Z917,Z2692,Z917,Z917⟩,⟨Z1277,Z3003,Z1277,Z1277⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3491,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩⟩,⟨⟨(R u79 Z343 79),Z2297,Z4059,(R u79 Z343 79)⟩,⟨(R u82 Z1011 82),Z2755,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1364,Z3092,Z1364,Z1364⟩,⟨Z1763,Z3589,Z1763,Z1763⟩⟩,⟨⟨Z554,(R Z2376 u112 112),Z4121,Z554⟩,⟨(R u82 Z1109 82),(R u127 (R u119 Z2849 119) 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u96 Z1427 96),(R u63 Z3138 63),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z1901 u97 97),Z3735,(R Z1901 u97 97),(R Z1901 u97 97)⟩⟩,⟨⟨(R u79 Z659 79),(R Z2619 u55 55),Z4154,(R u79 Z659 79)⟩,⟨Z1182,Z2948,Z1182,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3237 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2064,Z3830,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2219 u111 111) u123 123),Z4032,(R u65 Z129 65)⟩,⟨Z937,(R Z2699 u114 114),Z937,Z937⟩,⟨(R Z1285 u81 81),(R Z3016 u114 114),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u96 Z1643 96),Z3506,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u1 Z423 1),Z2309,Z4064,(R u1 Z423 1)⟩,⟨Z1052,Z2781,Z1052,Z1052⟩,⟨Z1375,Z3117,Z1375,Z1375⟩,⟨(R Z1795 u97 97),Z3596,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z558,Z2488,Z4127,Z558⟩,⟨(R u82 Z1120 82),Z2870,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1444 u76 76),Z3200,(R Z1444 u76 76),(R Z1444 u76 76)⟩,⟨(R u98 Z1942 98),Z3763,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z2630,Z4158,(R (R u78 Z721 78) u80 80)⟩,⟨(R u96 Z1213 96),(R (R Z2961 u123 123) u125 125),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1500,(R u63 Z3246 63),Z1500,Z1500⟩,⟨Z2106,Z3854,Z2106,Z2106⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2223,(R (R Z4041 u48 48) u112 112),(R u65 Z232 65)⟩,⟨Z961,(R Z2726 u55 55),Z961,Z961⟩,⟨(R u82 Z1319 82),(R u63 Z3024 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3540,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2327 u125 125),Z4108,(R u65 Z449 65)⟩,⟨Z1064,(R Z2802 u114 114),Z1064,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3122 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z3665,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z638,Z2525,Z4132,Z638⟩,⟨(R Z1153 u55 55),(R Z2884 u55 55),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z1469,(R (R Z3224 u125 125) u128 128),Z1469,Z1469⟩,⟨(R Z1982 u55 55),Z3789,(R Z1982 u55 55),(R Z1982 u55 55)⟩⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2647,Z4164,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R Z1231 u72 72),Z2966,(R Z1231 u72 72),(R Z1231 u72 72)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R u63 Z3269 63),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u98 Z2145 98),Z3873,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z2160 98),Z3882,(R u65 Z28 65)⟩,⟨(R u82 Z907 82),Z2681,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1265,Z2995,Z1265,Z1265⟩,⟨(R u96 Z1539 96),Z3339,(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R u8 Z310 8),Z2257,Z4054,(R u8 Z310 8)⟩,⟨(R u82 Z1000 82),(R u119 Z2739 119),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3035 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3575,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u12 Z522 12),(R u78 Z2365 78),Z4118,(R u12 Z522 12)⟩,⟨Z1076,(R u127 (R u119 Z2843 119) 127),Z1076,Z1076⟩,⟨(R u96 Z1421 96),(R u63 Z3135 63),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z1886,Z3719,Z1886,Z1886⟩⟩,⟨⟨(R u79 Z656 79),Z2596,(R (R Z4139 u48 48) u112 112),(R u79 Z656 79)⟩,⟨(R u119 Z1162 119),Z2934,(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨Z1479,(R u63 Z3233 63),Z1479,Z1479⟩,⟨Z2011,Z3809,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2195,Z3886,(R u65 Z126 65)⟩,⟨Z924,Z2693,Z924,Z924⟩,⟨Z1280,Z3004,Z1280,Z1280⟩,⟨(R u63 Z1566 63),Z3495,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u79 Z344 79),Z2299,Z4060,(R u79 Z344 79)⟩,⟨Z1023,Z2757,Z1023,Z1023⟩,⟨Z1366,Z3093,Z1366,Z1366⟩,⟨Z1789,Z3591,Z1789,Z1789⟩⟩,⟨⟨(R u79 Z555 79),(R u63 Z2394 63),Z4122,(R u79 Z555 79)⟩,⟨(R u82 Z1113 82),(R u127 (R u119 Z2850 119) 127),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1429,(R u63 Z3139 63),Z1429,Z1429⟩,⟨(R u34 Z1906 34),Z3739,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u79 Z660 79),(R Z2620 u55 55),Z4155,(R u79 Z660 79)⟩,⟨Z1189,Z2958,Z1189,Z1189⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3239 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2076,Z3832,Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2220 u123 123),Z4034,(R u65 Z130 65)⟩,⟨(R Z941 u17 17),Z2700,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1286 u81 81),(R Z3017 u114 114),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3536,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2323 u111 111) u125 125),Z4103,(R u65 Z443 65)⟩,⟨Z1057,Z2787,Z1057,Z1057⟩,⟨Z1381,(R (R Z3118 u123 123) u128 128),Z1381,Z1381⟩,⟨(R u98 Z1826 98),Z3620,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R Z562 u76 76),Z2499,Z4128,(R Z562 u76 76)⟩,⟨Z1129,(R Z2880 u55 55),Z1129,Z1129⟩,⟨Z1447,Z3201,Z1447,Z1447⟩,⟨(R u98 Z1948 98),Z3773,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u119 Z2632 119),Z4160,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u96 Z1217 96),(R Z2963 u125 125),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1507,(R u63 (R Z3247 u55 55) 63),Z1507,Z1507⟩,⟨(R Z2112 u97 97),Z3858,(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u12 Z2233 12),Z4044,(R u65 Z233 65)⟩,⟨Z963,(R u119 Z2727 119),Z963,Z963⟩,⟨(R u82 Z1323 82),(R u63 Z3025 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3542,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2328 u111 111) u125 125),Z4110,(R u65 Z450 65)⟩,⟨Z1069,(R u127 (R u119 Z2834 119) 127),Z1069,Z1069⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3125 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3680,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4135 u48 48) u112 112),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1154 u55 55),(R u119 Z2889 119),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1470,(R (R Z3225 u125 125) u128 128),Z1470,Z1470⟩,⟨(R Z1983 u55 55),Z3792,(R Z1983 u55 55),(R Z1983 u55 55)⟩⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2652,Z4165,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1235,Z2969,Z1235,Z1235⟩,⟨(R u96 Z1530 96),Z3325,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u98 Z2148 98),Z3874,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2404417 ok2404417)
