import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218677297294) (lf 14832836821) (lf 3506491)) (node (lf 113811198697607) (lf 101717107974297) (lf 6510321749) (lf 3285391)) (node (lf 963853893275631750) (lf 47834057990151) (lf 136904835915945) (lf 136349643374616)) (node (lf 6509830175) (lf 15906611405) (lf 1990891) (lf 14362722390))) (node (node (node (lf 4764917767) (lf 15436914790) (lf 4764917767) (lf 4764917767)) (lf 100617462112403) (lf 119311441649815) (lf 3211591)) (node (lf 5570224147) (lf 1414163272302936090) (lf 6376087583) (lf 3449251)) (node (lf 7969822186296669536392) (lf 1646665) (lf 7315742797) (lf 136349911810076)) (node (lf 160535408967714) (lf 114363102445710) (lf 3195139) (lf 12214640694))) (node (node (lf 2885804043) (lf 12148170901) (lf 53332287332377) (lf 3424599)) (node (lf 99516071190675) (lf 103916399665309) (lf 106994141370980030466244642) (lf 10201727000)) (node (lf 120407060603027) (lf 8560262142083443769480) (lf 1099011914909499570) (lf 16241279006)) (node (lf 127005338443943) (lf 50033618231379) (lf 3211543) (lf 133053390143546))) (node (node (lf 112709673787531) (lf 1396146124410372118) (lf 51133398278171) (lf 3514795)) (node (lf 30238650327059) (lf 1859779) (lf 1612345848116068390) (lf 16644178040)) (node (lf 8117414157133615939724) (lf 129207314800843) (lf 66528306077785) (lf 786467)) (node (lf 58827831861259) (lf 8929206034056162730178) (lf 3309863) (lf 16643981379)))) (node (node (node (node (lf 1597575) (lf 15369715802) (lf 1597575) (lf 1597575)) (lf 11745411214) (lf 9003002018649834406036) (lf 3408193)) (node (lf 79724190736521) (lf 136901614297241) (lf 6510321693) (lf 3457393)) (node (lf 1253401) (lf 98531217821732469624815622) (lf 1925227) (lf 100066027552796)) (node (lf 88521223381137) (lf 44535523139599) (lf 1925307) (lf 1876142))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 133602945163411) (lf 972895731106496662) (lf 3195211)) (node (lf 10134659219) (lf 12550824107) (lf 53332690018385) (lf 3391869)) (node (lf 32437673631771) (lf 5973352521) (lf 893009) (lf 12214255646)) (node (lf 1417385) (lf 5436465229) (lf 3293443) (lf 133053121708086))) (node (node (lf 5033517067) (lf 16443187381) (lf 103971162662587912732344344) (lf 3359067)) (node (lf 99516339658901) (lf 499769) (lf 8929278099347788546210) (lf 1425552)) (node (lf 120409073868947) (lf 58829979623499) (lf 66528306159669) (lf 12214255651)) (node (lf 127005338427527) (lf 50033618214931) (lf 3408159) (lf 14362894422))) (node (node (lf 112711552966797) (lf 101167352135846) (lf 12765570287955624935450) (lf 3359079)) (node (lf 47830836371463) (lf 1745091) (lf 127558852821190) (lf 11678187544)) (node (lf 18144022454287) (lf 8634058123378647646346) (lf 1693419988130267192) (lf 15436374118)) (node (lf 96218878664843) (lf 8929206034056095482002) (lf 3326251) (lf 13825212494)))) (node (node (node (node (lf 1335443) (lf 136354072559706) (lf 1335443) (lf 1335443)) (lf 63225878454323) (lf 48934106488855) (lf 3522881)) (node (lf 720655664502898824) (lf 1116994424628740264) (lf 121510666338508) (lf 3359091)) (node (lf 101715094462601) (lf 118210990497927) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 319523) (lf 12322848423588720623630) (lf 7852499005) (lf 16644423800))) (node (node (node (lf 145137145552902) (lf 136354877866086) (lf 145137145552902) (lf 145137145552902)) (lf 3825639475) (lf 53332287348821) (lf 3457359)) (node (lf 10403111059) (lf 1548349) (lf 12986944728738600517712) (lf 3539325)) (node (lf 50029859659795) (lf 14027399367) (lf 64329148555347) (lf 13825064990)) (node (lf 1876141) (lf 6510223437) (lf 3482023) (lf 113262180548666))) (node (node (lf 10403045515) (lf 9002857885867424759956) (lf 136903762043081) (lf 3539291)) (node (lf 810733705035423890) (lf 175925887434784) (lf 893029) (lf 13825605710)) (node (lf 1286173) (lf 58829979607051) (lf 8121131061) (lf 1597475)) (node (lf 8486322021408760414342) (lf 102158438020455122562727954) (lf 3522847) (lf 1876035))) (node (node (lf 43432789794823) (lf 1515577) (lf 1810525) (lf 3211625)) (node (lf 100615582834835) (lf 1745101) (lf 127008761233574) (lf 113259898847256)) (node (lf 10551960966121102983182) (lf 6241755211) (lf 136905641238713) (lf 16241680498)) (node (lf 129205167055019) (lf 7852433491) (lf 3359031) (lf 133054732320846)))) (node (node (node (node (lf 1543626759) (lf 15704342624) (lf 1543626759) (lf 1543626759)) (lf 92484965266054652776169490) (lf 12617996333166656798742) (lf 3227973)) (node (lf 936836693155233928) (lf 33539064422427) (lf 6510338127) (lf 3342709)) (node (lf 119309428007049) (lf 127008023044231) (lf 15772442795) (lf 10469810204)) (node (lf 1368227) (lf 113813078204559) (lf 208914457788476) (lf 113261912113206))) (node (node (lf 110511187435657) (lf 7852204085) (lf 53332287348761) (lf 3162451)) (node (lf 14161240211) (lf 4094124085) (lf 1859683) (lf 3441023)) (node (lf 85231410240267290920763402) (lf 14564335817) (lf 1666395641519816786) (lf 827422)) (node (lf 56628540137479) (lf 114912858284177) (lf 3178761) (lf 12483076154))) (node (node (lf 13624369291) (lf 31339772698647) (lf 136903761928345) (lf 3375457)) (node (lf 17044108140551) (lf 811075) (lf 2007269) (lf 1179749)) (node (lf 121508719730837) (lf 120410416455883) (lf 136905641074869) (lf 14362001443)) (node (lf 15637749927) (lf 133605361361107) (lf 3309861) (lf 15704342595))) (node (node (lf 96216999387271) (lf 66524279136281) (lf 53332555816989) (lf 3391851)) (node (lf 118209782161559) (lf 56630151028807) (lf 66527500755017) (lf 10201374744)) (node (lf 2214846493) (lf 14027432139) (lf 136905574121656) (lf 12483674170)) (node (lf 12684992683) (lf 14564368595) (lf 3506487) (lf 14362124374))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 11745444006) (lf 16443449557) (lf 3522875)) (node (lf 783705509597364358) (lf 136901614297269) (lf 53332555767837) (lf 3375473)) (node (lf 963870386017198226) (lf 56630151012359) (lf 136904835670185) (lf 10469228572)) (node (lf 53328528777241) (lf 14832738445) (lf 1990875) (lf 14631157850))) (node (node (node (lf 10134610055) (lf 15704342629) (lf 10134610055) (lf 10134610055)) (lf 133602945179827) (lf 118211661586583) (lf 3342663)) (node (lf 3422773267) (lf 1414162721943142426) (lf 6376054863) (lf 3187075)) (node (lf 7969822190145161576584) (lf 5436416071) (lf 893005) (lf 286750)) (node (lf 1384611) (lf 113813011087502) (lf 3227907) (lf 15369420854))) (node (node (lf 5033287691) (lf 16443154611) (lf 66526963769417) (lf 3490135)) (node (lf 117108257235091) (lf 103916399599773) (lf 133606435250403) (lf 10470162460)) (node (lf 102814874558603) (lf 1663051) (lf 2007157) (lf 16643981342)) (node (lf 127005875314855) (lf 63227757764691) (lf 3244315) (lf 136351925076026))) (node (node (lf 112710479093899) (lf 101717107957911) (lf 51133398212635) (lf 3539297)) (node (lf 47830836371475) (lf 630857) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 120410416439435) (lf 66528305946681) (lf 1335392)) (node (lf 1342104577679573002) (lf 8043744303020015894674) (lf 3162411) (lf 16644595832)))) (node (node (node (node (lf 1204363) (lf 126458467762266) (lf 1204363) (lf 1204363)) (lf 96218677297294) (lf 1761367) (lf 3440961)) (node (lf 114908697059469) (lf 136901614280857) (lf 105180088500219139439820828) (lf 3482023)) (node (lf 84122774184073) (lf 118211393167559) (lf 59930565173323) (lf 102265050841116)) (node (lf 10805805208) (lf 44535523106831) (lf 1794235) (lf 15436464230))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 8929043885775664726162) (lf 118761685827734) (lf 3342667)) (node (lf 10403094675) (lf 12550824091) (lf 53332555800657) (lf 3416479)) (node (lf 50029859676187) (lf 7047094345) (lf 860241) (lf 12482723870)) (node (lf 1482921) (lf 53331750412361) (lf 3326211) (lf 136351656640566))) (node (node (lf 10403029131) (lf 12685058197) (lf 103972048106303450790821912) (lf 3391835)) (node (lf 117108525703317) (lf 4094107681) (lf 1876069) (lf 12214992950)) (node (lf 981886983818403986) (lf 58829979639883) (lf 7852679253) (lf 12215148598)) (node (lf 127005875298439) (lf 63227757748243) (lf 3440927) (lf 14630469699))) (node (node (lf 918828891648401546) (lf 101167352135830) (lf 12765570287405265141786) (lf 3408231)) (node (lf 47832447049751) (lf 1679561) (lf 127558852821158) (lf 100065759117336)) (node (lf 18144022421519) (lf 8634058124478159274122) (lf 1693419988130136120) (lf 15704342563)) (node (lf 129204361732267) (lf 1744981) (lf 3162419) (lf 13825253454)))) (node (node (node (node (lf 1597587) (lf 827488) (lf 1597587) (lf 1597587)) (lf 32439284424723) (lf 47834326425623) (lf 3547567)) (node (lf 7674566190327676371080) (lf 1116994424494424216) (lf 53332690034767) (lf 3391859)) (node (lf 119307280507017) (lf 127008023109831) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 352291) (lf 12322848423588720590862) (lf 208914994790492) (lf 102266795671606))) (node (node (node (lf 84122371432583) (lf 133056611369066) (lf 84122371432583) (lf 84122371432583)) (lf 4094074931) (lf 66526426882133) (lf 3490127)) (node (lf 12013723795) (lf 4094124085) (lf 12986944728738600517664) (lf 3359103)) (node (lf 32437673615371) (lf 14564270279) (lf 64329148555315) (lf 14362001438)) (node (lf 1876149) (lf 6510223433) (lf 3514795) (lf 117660227125306))) (node (node (lf 11476787339) (lf 1499191) (lf 119311441666201) (lf 3244381)) (node (lf 954862087519248530) (lf 581699) (lf 958565) (lf 14362476630)) (node (lf 86322065875085) (lf 99739700883462732043010058) (lf 112434528969722038816768052) (lf 1597603)) (node (lf 8486322024707295297670) (lf 120410953392339) (lf 3178789) (lf 1597541))) (node (node (lf 1216014781350232070) (lf 3825655861) (lf 53332555817045) (lf 3309929)) (node (lf 118207768879251) (lf 1026937276964864194) (lf 1908841) (lf 117657945423896)) (node (lf 10551960966121102950414) (lf 6241787981) (lf 136905641107641) (lf 16643981347)) (node (lf 129204361715851) (lf 6241853525) (lf 3408183) (lf 136353267253326)))) (node (node (node (node (lf 2617368583) (lf 16241279072) (lf 2617368583) (lf 2617368583)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3293509)) (node (lf 936836693155217544) (lf 32439015923739) (lf 6510338079) (lf 3252619)) (node (lf 6789122479188201341064) (lf 7896134315035445444742) (lf 1062978719843958954) (lf 15369207836)) (node (lf 1400995) (lf 114363102478534) (lf 3129438) (lf 117659958689846))) (node (node (lf 900812294652502150) (lf 7852236853) (lf 66526426882121) (lf 3277139)) (node (lf 14161436819) (lf 4094124061) (lf 63229100089443) (lf 3473791)) (node (lf 85232590831888008332066826) (lf 15638077641) (lf 1666395641519816754) (lf 1875998)) (node (lf 1324114368157466630) (lf 114912791199944) (lf 3162383) (lf 15369453626))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 977398781112287384) (lf 3408225)) (node (lf 30238650343447) (lf 1630403) (lf 1892455) (lf 15436218470)) (node (lf 6936696433977169445004) (lf 129206509478091) (lf 1103514964915290292) (lf 14362632278)) (node (lf 15637881001) (lf 133605361377491) (lf 3326245) (lf 15705071722))) (node (node (lf 113809185431687) (lf 3825639449) (lf 6241869909) (lf 3441003)) (node (lf 118209782145171) (lf 56630687899719) (lf 8121032777) (lf 126454038577176)) (node (lf 53328528793629) (lf 14832738507) (lf 136905573990584) (lf 1425475)) (node (lf 12684992653) (lf 14832804051) (lf 3522871) (lf 15369683030))))) (node (node (node (node (node (lf 1204359) (lf 14630518874) (lf 1204359) (lf 1204359)) (lf 96218677297294) (lf 16443482325) (lf 3350935)) (node (lf 927820697673220230) (lf 101717107875993) (lf 6510321741) (lf 3408241)) (node (lf 963870386017198214) (lf 56630687883271) (lf 1049465172316979368) (lf 10469269532)) (node (lf 6509830173) (lf 8707854109071898132620) (lf 1990843) (lf 1425504))) (node (node (node (lf 11208351879) (lf 15705350250) (lf 11208351879) (lf 11208351879)) (lf 102816485367955) (lf 118761685926086) (lf 3424585)) (node (lf 5570256915) (lf 103916399583387) (lf 6376054815) (lf 3219847)) (node (lf 7969822190145161560200) (lf 5973286983) (lf 7315726417) (lf 1335326)) (node (lf 1417379) (lf 1712209) (lf 3260675) (lf 126456051843126))) (node (node (lf 2885902347) (lf 12685090997) (lf 53332287234073) (lf 3211609)) (node (lf 99516339626131) (lf 103916332548268) (lf 8634112179769926238370) (lf 1179678)) (node (lf 120407060603019) (lf 50033081294923) (lf 8121131123) (lf 1425443)) (node (lf 100617059360903) (lf 63228026200147) (lf 3277083) (lf 13826023502))) (node (node (lf 95118293082253) (lf 101717107859607) (lf 12765570287955625001034) (lf 3309923)) (node (lf 47832446984211) (lf 11953940565911115726914) (lf 128108608643271) (lf 10200793112)) (node (lf 8117414157133615890572) (lf 129206509461643) (lf 66527500640313) (lf 1876003)) (node (lf 1342130965958639626) (lf 8929188018558074372242) (lf 3244331) (lf 117661569302606)))) (node (node (node (node (lf 1335435) (lf 128657491050586) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 48934106587207) (lf 3473729)) (node (lf 88520417992841) (lf 136901614182553) (lf 121510733455517) (lf 3506545)) (node (lf 101715094462613) (lf 127007486189767) (lf 59930564976683) (lf 10469531676)) (node (lf 10805772432) (lf 43435743043599) (lf 133056612221114) (lf 15704899690))) (node (node (node (lf 13356032135) (lf 128658296356966) (lf 13356032135) (lf 13356032135)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3359055)) (node (lf 12013707411) (lf 12550758555) (lf 53332555800609) (lf 3473789)) (node (lf 50031738724379) (lf 7047159881) (lf 202317388120144) (lf 548894)) (node (lf 1876137) (lf 5436465225) (lf 3350935) (lf 12482797626))) (node (node (lf 11476770955) (lf 16443220149) (lf 136903762043093) (lf 3440987)) (node (lf 117110136316053) (lf 499745) (lf 827491) (lf 12483428410)) (node (lf 981886983818403978) (lf 50033081278475) (lf 7852679221) (lf 12482723875)) (node (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 3473695) (lf 14631329882))) (node (node (lf 1171471) (lf 101167352037526) (lf 14698569931) (lf 3424615)) (node (lf 47832446984199) (lf 1745097) (lf 1044962122311188646) (lf 102264782405656)) (node (lf 17044242358287) (lf 1679437) (lf 1693419987324829752) (lf 15704809578)) (node (lf 102815948431499) (lf 5973385299) (lf 3277107) (lf 126457662455886)))) (node (node (node (node (lf 873787397950750854) (lf 1876064) (lf 873787397950750854) (lf 873787397950750854)) (lf 63225878470707) (lf 12617996333166656897094) (lf 3178821)) (node (lf 936828446616682632) (lf 1531963) (lf 6510338139) (lf 3424627)) (node (lf 101715094446217) (lf 118211393151111) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 417827) (lf 12322848423038629232654) (lf 208914994790460) (lf 12214362166))) (node (node (node (lf 92919001325703) (lf 136355146301546) (lf 92919001325703) (lf 92919001325703)) (lf 7852171315) (lf 53332287348809) (lf 3539279)) (node (lf 14161207443) (lf 4094124061) (lf 12986944728738600452128) (lf 3383707)) (node (lf 50029859659787) (lf 15638012103) (lf 64329148424243) (lf 14630469662)) (node (lf 1026919682631073954) (lf 12396644407632502292552) (lf 3547567) (lf 119859250413626))) (node (node (lf 13624270987) (lf 31339772796967) (lf 136903762043033) (lf 3342685)) (node (lf 1237015) (lf 614467) (lf 1876195) (lf 14630912090)) (node (lf 103914386186389) (lf 99740291179273090748661770) (lf 136905641320661) (lf 13825064995)) (node (lf 12416524455) (lf 133605092925651) (lf 3227941) (lf 1876163))) (node (node (lf 96216999387275) (lf 3825655833) (lf 53332555817037) (lf 3342697)) (node (lf 100615582834823) (lf 1630279) (lf 8121032807) (lf 119856968712216)) (node (lf 10551960965571011592206) (lf 7315529805) (lf 136904835801273) (lf 16644333688)) (node (lf 8633913990596238000266) (lf 7852466261) (lf 3424567) (lf 119861129461846)))) (node (node (node (node (lf 4764852231) (lf 16643981408) (lf 4764852231) (lf 4764852231)) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3342661)) (node (lf 1204243) (lf 1414163272303001642) (lf 6376087639) (lf 3375481)) (node (lf 7969714099905612644488) (lf 8486430125394151096454) (lf 1941613) (lf 126454307012636)) (node (lf 1466531) (lf 936862535504150670) (lf 3162371) (lf 119858981978166))) (node (node (lf 1138699) (lf 12416622771) (lf 66526426882073) (lf 3293523)) (node (lf 7748434236364146507923) (lf 499765) (lf 106993846205060452603936802) (lf 3506559)) (node (lf 85232590957988797898440714) (lf 14027399305) (lf 1666395641519685682) (lf 15435874334)) (node (lf 100617059377319) (lf 114912656949392) (lf 3211535) (lf 126456320278586))) (node (node (lf 7453250302387237781643) (lf 1396146674501828630) (lf 1794139) (lf 3440993)) (node (lf 47830836387863) (lf 1663171) (lf 1612345848116297798) (lf 15704653930)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 1117027413064843444) (lf 14630469667)) (node (lf 1044936279962468488) (lf 120410953375891) (lf 3162407) (lf 16241279043))) (node (node (lf 113811198713999) (lf 8120639541) (lf 6241869901) (lf 3457387)) (node (lf 118209782145159) (lf 56629748359175) (lf 13282196222757368004680) (lf 128653061865496)) (node (lf 2214846489) (lf 14832771277) (lf 1121530463204868280) (lf 1597614)) (node (lf 1062952877763674252) (lf 16443416787) (lf 3359035) (lf 126458199326806))))) (node (node (node (node (node (lf 1335431) (lf 14630559834) (lf 1335431) (lf 1335431)) (lf 11745443982) (lf 14832803989) (lf 3375425)) (node (lf 927837190347636870) (lf 136901614297257) (lf 53332555702301) (lf 3441009)) (node (lf 963870385950048390) (lf 98531217785703672605851654) (lf 1117020815994978472) (lf 10940022812)) (node (lf 6509830169) (lf 1695823) (lf 1925339) (lf 1425509))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 102816619585683) (lf 118761685926038) (lf 3162443)) (node (lf 5570453523) (lf 12685107371) (lf 6375989279) (lf 3375485)) (node (lf 1269787) (lf 7047028807) (lf 893033) (lf 1425438)) (node (lf 1482915) (lf 53331750412365) (lf 3285391) (lf 128655075131446))) (node (node (lf 5033385995) (lf 12416622741) (lf 66526963769369) (lf 3342681)) (node (lf 117110136283283) (lf 103915929829532) (lf 8929260084949279064226) (lf 1335440)) (node (lf 120409073885339) (lf 58829174317131) (lf 66528306159701) (lf 1425571)) (node (lf 127005875364007) (lf 63228026216531) (lf 3359007) (lf 14362001475))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 12765570287955625000986) (lf 3342691)) (node (lf 30238650327047) (lf 1646787) (lf 128108608413863) (lf 10200834072)) (node (lf 18144022454295) (lf 8634004080183119200394) (lf 1693419988130267224) (lf 15435874339)) (node (lf 102816082665643) (lf 8929206032956583854226) (lf 3309867) (lf 119860592590926)))) (node (node (node (node (lf 1597579) (lf 133055537627226) (lf 1597579) (lf 1597579)) (lf 32439284441139) (lf 48934106587159) (lf 3506497)) (node (lf 114909770817673) (lf 833265998702641304) (lf 121510733389981) (lf 3539313)) (node (lf 119307280507029) (lf 127008023060679) (lf 58830516477995) (lf 13087506460)) (node (lf 1335331) (lf 12322848423588720623686) (lf 7852630109) (lf 16241770610))) (node (node (node (lf 7305658333200028598407) (lf 133056342933606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482805) (lf 1777753) (lf 3408207)) (node (lf 14161191059) (lf 846779546229620890) (lf 53332287299617) (lf 3506557)) (node (lf 32437673615379) (lf 99135754527527676485877768) (lf 1990771) (lf 1597470)) (node (lf 1482925) (lf 6510223439) (lf 3449251) (lf 13087752250))) (node (node (lf 13624254603) (lf 16443154581) (lf 119311441764505) (lf 3490139)) (node (lf 117110136348821) (lf 466977) (lf 860261) (lf 1597584)) (node (lf 981886983751221386) (lf 58829174300683) (lf 8121131093) (lf 12483584058)) (node (lf 8486285992611741450374) (lf 102158438002440724053245970) (lf 3490079) (lf 1597536))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 990912328639266970) (lf 3457383)) (node (lf 84023517546404981246148614) (lf 1876169) (lf 127558852591782) (lf 10201096216)) (node (lf 10551960966121102983190) (lf 5436448843) (lf 136905641238745) (lf 16241279011)) (node (lf 102816082649227) (lf 6241820755) (lf 3309875) (lf 128656685744206)))) (node (node (node (node (lf 1105927) (lf 15435874400) (lf 1105927) (lf 1105927)) (lf 63225610002451) (lf 12617996333166656897046) (lf 3195205)) (node (lf 936836693155233932) (lf 33539064487963) (lf 6510338135) (lf 3309941)) (node (lf 119309428007061) (lf 127007486173319) (lf 1630361895557480490) (lf 10469769244)) (node (lf 811043) (lf 114912858300615) (lf 208914994659388) (lf 13087719478))) (node (node (node (lf 92919001391241) (lf 136355683172466) (lf 92919001391241) (lf 92919001391241)) (lf 4094107701) (lf 66526963769431) (lf 3244369)) (node (lf 12013756563) (lf 499771) (lf 12986944728738332016672) (lf 3408255)) (node (lf 50031738740763) (lf 13490512009) (lf 63228563054643) (lf 786462)) (node (lf 1368103) (lf 114912858316945) (lf 3383707) (lf 12483035194))) (node (node (lf 11476885643) (lf 31339772796951) (lf 136903762026649) (lf 3318163)) (node (lf 17044108140563) (lf 680003) (lf 1908965) (lf 1179744)) (node (lf 103914386186381) (lf 99740291233316286277107722) (lf 136905641320629) (lf 13825761358)) (node (lf 11342766217) (lf 118211795902611) (lf 3260709) (lf 15436636262))) (node (node (lf 113809185431691) (lf 8120639543) (lf 6510321755) (lf 3359083)) (node (lf 118207768879239) (lf 47834058006599) (lf 7047274569) (lf 10201333784)) (node (lf 1318945) (lf 7315628109) (lf 136905574121688) (lf 12215238710)) (node (lf 8633913991695749628042) (lf 7852499029) (lf 3473719) (lf 14362083414)))) (node (node (node (node (lf 2617434119) (lf 15435874405) (lf 2617434119) (lf 2617434119)) (lf 102816619602099) (lf 119311441748119) (lf 3162439)) (node (lf 3422740499) (lf 1414163272303001626) (lf 6376087631) (lf 3424633)) (node (lf 7969822190145161576596) (lf 8486466154191170060422) (lf 893035) (lf 128653330300956)) (node (lf 1859747) (lf 114363102478478) (lf 3187075) (lf 12214599734))) (node (node (lf 1812062219) (lf 12685058227) (lf 66526963769429) (lf 3342675)) (node (lf 86321931657363) (lf 499741) (lf 106994141352965631956762658) (lf 3539327)) (node (lf 102814874558611) (lf 15638143177) (lf 1666395090623021106) (lf 15704342558)) (node (lf 96218610196615) (lf 1728595) (lf 3244303) (lf 128655343566906))) (node (node (lf 86321394720907) (lf 1396146674501730326) (lf 51133398278219) (lf 3490145)) (node (lf 47832447000599) (lf 1728707) (lf 1612345848116297766) (lf 16241524850)) (node (lf 8117414157133615939732) (lf 120410282221707) (lf 2039929) (lf 14631067738)) (node (lf 1400875) (lf 133605092909203) (lf 3211559) (lf 16241942642))) (node (node (lf 113811198697611) (lf 8120639513) (lf 6241869853) (lf 3506539)) (node (lf 819738705199775878) (lf 56630687948871) (lf 136904835915977) (lf 133051108442136)) (node (lf 53328528793625) (lf 14027432077) (lf 136904768684216) (lf 13825851470)) (node (lf 96218744414351) (lf 14295916693) (lf 3391803) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fcc24983af071d 0xe3a249c81d1022 0x137241cc3af0932 0x137a41dc2d305b2) (w 0xbca41ec191032e 0xcc41cf483f8672 0x1ad433448418746 0x171e35a85c69087)) (q (w 0x211e0b788458c0e 0x212640b84f51039 0x13d4425c4470df5 0x213e09b816e909b) (w 0x1d0c3e184950302 0xedc1cf48519022 0x184242ac07d10a7 0x212c40b46118b6a))) (q (q (w 0x1a8434f484b9062 0x182e2b4860b10af 0x1a1e34f86a10d0d 0x1eda42cc3b90dad) (w 0x114c179485b826e 0x20403d86c890bb 0x1a7c350865c90bf 0x60424d84b68cbb)) (q (w 0x218627a85668d3f 0x218e40581370f79 0x166a432c5c70cb1 0x1a72433c5b70d66) (w 0x1ad432c48698d6a 0x21b635a86b290d7 0x21c62cd886f8cb2 0x210c34e4873896e)))) (q (q (q (w 0x210e27a886109ba 0x19ba2fec6b50bf9 0x21d6271866f8b62 0x166c436c86d0d39) (w 0x21a42f8487790c2 0x21e6138826a90d3 0xe8243dc1d90a0d 0xde441f487d8046)) (q (w 0x1a0a440c3a110ff 0x221635988838d6a 0x221e1db83b905e5 0x82a444c5b50ba1) (w 0x1af42cd488b83e2 0x166c2da86be911b 0xad438a45d18ba2 0x7c4395488f85a2))) (q (q (w 0x35413548918e4e 0x225607b842a9127 0xe8a44bc13702e1 0x126c39a48819102) (w 0x128439b4899892a 0x1b5a44cc899100a 0x1a8c2f5489b8302 0x68410d85d30bd7)) (q (w 0x227e13b825a913b 0x16522aec2490ab9 0x10aa450c5510572 0x19a2451c3310672) (w 0x36c0b946699106 0x17f4303417f82fe 0x229e34d8618914b 0x194e24582e50ca6))))) (q (q (q (q (w 0x15fa454c1c709d5 0x1aac32d48ab88aa 0x1d6c00a48ad8d52 0x198432f48af8f92) (w 0x18c634586309163 0x17d2319c6610c65 0x219425a45af8b5e 0x1aa435586088beb)) (q (w 0x22ce24e873490cb 0x22d60a081450029 0x1964324c6b50c91 0x22e62d98600916f) (w 0x193a2ffc6ab0bfd 0x22d43da48b99172 0x5245ac7af0e9e 0x50c3afc7cd0ebe))) (q (q (w 0x22d645a8147027e 0x22ee3b187cf0029 0x1d3e3d7874f0029 0x176c17285ad0c39) (w 0x22fe189839a917b 0x217235cc6b90b35 0x2c0a5485d889e 0x1ad42f8414b829a)) (q (w 0x19022f8c607029b 0x16bc2e546418d42 0x1e5c3a580148b97 0x1e6c13b88028e97) (w 0x230e0e3826e9183 0x1e7c3cd84370f55 0x231e35586a8918b 0x15ea2e7c5b30b9d)))) (q (q (q (w 0x9dc40e48c988aa 0x197c25a48cb8f3e 0x169c2f645b38b66 0x6d22d3c5d7043a) (w 0xb922f6c7fb0eb6 0x16b42ed475b8c2a 0x125c39b45ad8342 0xf7421345db894a)) (q (w 0x6640ce826e919b 0x23460f88202919f 0x234e16d82df0859 0x18b246ac1c70411) (w 0x236632c88d78d6a 0xe8246dc6ab0c95 0x14dc27148dd8616 0x173631885cc91bf))) (q (q (w 0x92c203815901a5 0x56616d831e81a7 0x1fd2203c8b30e65 0x101e20384a50942) (w 0x13c2459c1c70415 0x1382470c2db05c2 0x1df400a48e389ea 0x233c00a47478e8e)) (q (w 0x1d5c00a48cf91a6 0x126c39947578f8a 0x1cf2472c5db0fee 0x1cfa473c8170936) (w 0x23ae3a088e98976 0x206c476c4bb1031 0x2052477c8eb0936 0x1c92478c73b0936)))))) (q (q (q (q (q (w 0x20123b1c7630936 0x81a479c7170256 0x109a47ac07f03de 0x23e622788f787ae) (w 0x1af20e7c199039d 0x17440b946bd8cc2 0x135c26c85788ba3 0x3c4113826a91f7)) (q (w 0x16c62d8868891fb 0x1a263c084370f21 0x23fe38b847f1009 0x240617682f10779) (w 0x1a74481c6b50ced 0x241e18b83a0920b 0x24234ac6a10d29 0x1a42484c04d00a6))) (q (q (w 0x1f436246918d6a 0x243628f85989217 0xafc2cb886505a1 0x20439348658912) (w 0x21960c28864921f 0x244634986ab0be5 0x15b21a0c1db0681 0xe941d049138d3a)) (q (w 0x245e0f38206922b 0x246616888a5053d 0x174c48dc6a30b39 0x1d0a48ec1a10002) (w 0x2194381491f8a8a 0x2486355869290cb 0x244629d891104b9 0x1a4e34986ab0cd5)))) (q (q (q (w 0x2491c2771069 0x5622cec59f0b3a 0x19dc28a459f8662 0xac1d045b78b6e) (w 0x24962a2853c8cef 0x21a612f88690ad9 0x167e1d1859f073d 0x1c02493c6a71219)) (q (w 0x164a494c27504ee 0x147c288492b8a3e 0x16d62da8602925b 0x131a301c2770fe5) (w 0x1a9a263c19f09aa 0x13d42b6492f8bfa 0x18b6441862c9263 0x220e24c849b0e61))) (q (q (w 0x220c3f484a70e6d 0x24ce44c83611107 0x1bda49ac1df0415 0x1ca249bc6e50936) (w 0x1cba49cc79f0936 0x1d8c00a88bb0936 0x18e435185d28ec7 0x126c3c2493b8342)) (q (w 0x24fe03f893d8e4e 0x250640c849b0e7d 0x81a33ec68b0cf9 0x85414f468b83f2) (w 0x19e635586789287 0x18e24a2c5b50539 0x251e30a86398d46 0x1854313c6a30c4d))))) (q (q (q (q (w 0x19b24a4c2e506a6 0xc4c1d1466d8d42 0x253620082f29297 0x253e1be88a3084e) (w 0x10b24a8c057040d 0x8341374953862a 0x15fc124855a92ab 0x76c28249578aee)) (q (w 0x14524acc5770af6 0x7540e7495b8cfa 0x18520e7c26f04d6 0x185617280011236) (w 0x84e10782131239 0x255a0d1c1a30029 0xbca48dc57709b2 0x22f40d0495d8676))) (q (q (w 0x131626a84c4917b 0x1a324afc3330635 0x217444a468d8cc2 0x15dc0ed857a912b) (w 0x169e2d381a092c3 0x258e25280dd02dd 0x17224b2c22104d5 0x21b42b549678d56)) (q (w 0x25a62a2886d8b36 0x1ada438c8710965 0x166c232896b91b6 0x25be24a847712db) (w 0x25c61a2834d0c29 0x25ce12e85cb02e5 0x12c24bac2bf05a1 0x23661d7839111b2)))) (q (q (q (w 0x18da325c9670c95 0xed61da82e5114e 0xf061e483c10c29 0x18de1a5812b08d1) (w 0x70400a81e90369 0xc4c21648a78392 0x25de23b846892cf 0x25e602c8051073d)) (q (w 0xd542d586050c55 0x1a3432f497b8002 0x17662ec81a08cbf 0x1a3627b83b30a59) (w 0x1372498c69d1261 0xebc296497d89ea 0x260602f805c92ff 0x12da4c1c3ab096d))) (q (q (w 0x1acc35a8659075e 0x1af432149858b36 0x261e20c86bd8b36 0x21c24c4c6b70b35) (w 0x11dc438498b8912 0x263e0c08726931b 0x1aa635486ab0d6d 0x1ade2c986ab8b36)) (q (w 0xb924c8c3af0969 0x1a9c2ca461d8c3a 0x265603681729327 0x1b224cbc3a50969) (w 0x21ac258499980ee 0x19a426e486b8d66 0x198432146698a5a 0x166c35485988c87))))))) (q (q (q (q (q (q (w 0x261e07589868d53 0xa8c4cdc5b50d7d 0x1a1c296499d8b36 0x17ea343c4f510c2) (w 0x97435f85fb8c26 0xac21346138b36 0x61c438499f884a 0xe7c013839a9343)) (q (w 0x269601183a29347 0x10924d3c953062a 0xc7a4d4c99f063a 0x5ba18fc39b1346) (w 0x22142cd49a381d6 0x13ac0ea857e910b 0x70c27549ab8a02 0x186630c82e4935b))) (q (q (w 0x13a4275802d0635 0x26c618b84f0935f 0x21ee274887b09e1 0xc7a4d9c4f30a59) (w 0x12d218fc3a50686 0x1acc35a86590302 0x138a359c4770b36 0x76428246b58036)) (q (w 0x26de09b8468936b 0x166a30dc61b05c9 0x19742b349b98942 0x21ae435859a8cbb) (w 0x15ea4a3c94705c9 0x198432749bb88ae 0x19864cd859a8c9f 0x9724cdc4f309b9)))) (q (q (q (w 0x32c20449bd81d6 0x1986330829e937f 0x11dc4dc886f0969 0x166c4b5846690df) (w 0x26e617f838e92d7 0x109241cc2ff1071 0x24bc2cb49c18626 0x131e17084c6925f)) (q (w 0x8b2262c19f0989 0x6640e6422d833a 0x74e0cc81d2839b 0x156a1f1c2df07c5) (w 0x67c264455b89b2 0xc6e16d831a8993 0xf9a115c19d0455 0x66c0fa43e785be))) (q (q (w 0xf8616f83e083eb 0xfa21f2c2df07c9 0x6640e843e985be 0xc7616d831c83a3) (w 0x7da2aec4d90ab9 0xb741b441f78336 0xd9e16e836686d3 0x21fa1b5c2dd06d5)) (q (w 0x135c282487f85ba 0x141e26b85068a0b 0x7924afc2db12bd 0xb4c18441e58326) (w 0xd5e16a83568613 0xd4a1aac2d506a9 0x133c27e435385aa 0x154e269855289fb))))) (q (q (q (q (w 0x86a10ec1950439 0x65410c421b832a 0xf4616b83d08433 0xf3a1e6c2d70799) (w 0x64c0f143cf85ae 0x6ee0c881ba83c7 0x12fa183c2d3060d 0x65c25e44bf832e)) (q (w 0x13060cb84c0897b 0x23e20bfc49b02fd 0x128442748f981e6 0x25de24a8976909f) (w 0x253a44ec1951139 0x66c453494f91a6 0x25ee16a897a914f 0x26324b8c2d512e1))) (q (q (w 0xb5c1e0498d892a 0x21be24d886e8783 0x22d4c5a90001 0x168400045ab8b56) (w 0x168e2d180008b43 0x682000c5a50001 0x17540d045a58ba6 0x6862eb81a08ba7)) (q (w 0xcba172c61705c9 0x1afc2cd432f8c4a 0x166e35d859a8bab 0x187a197c6a1065d) (w 0x1a8c2dd45d78d46 0x177635185dc8b77 0x18a22f1c6a30bc5 0x1a942d046178d4a)))) (q (q (q (w 0xb9635282e48b43 0x174a2d1c69b0b45 0x1a6c30c45d38d36 0x634080008c33) (w 0x18f20d0c6810341 0x195c2d4461f8cae 0x186e32b861a8b53 0x16aa2f4c6050bd1)) (q (w 0x66400a45ab8c0a 0x69e0d380148333 0x520cfc19f0029 0x66c00a418f831e) (w 0x6760ce80148337 0x520d2c1a50029 0x1da400a46058e4a 0x18a63b880148c4b))) (q (q (w 0x5231ec7070029 0x1db400a46578eea 0x5636380148d03 0x6d2003c0070369) (w 0x440da400d801a 0x6d63a981b48023 0x12f225fc2d9097d 0xb6426044bd85b2)) (q (w 0x12fe26684be8983 0x130225ec4cd0979 0xb8426244c1899a 0x132626a84c8898b) (w 0x63a0cfc2e1033d 0x1f540da418f8ea2 0x18163978604836b 0x18a2312c7d70c49)))))) (q (q (q (q (q (w 0x1c3c31e46298fbe 0x195e3f186568c7b 0x52340c7db0d01 0x12944d140158d9e) (w 0x1a8624c88d88d37 0x186a351c4a5130d 0xe6a352c43b0866 0x5b41ca46bb85ea)) (q (w 0x1904318846b0836 0x262435c859b11b6 0x1b1e1a589b88d7f 0x15a2383c51f0a59) (w 0x231c34e85950592 0x672387c98910ce 0x24c2392c00d000e 0xad4168475390ce))) (q (q (w 0x1db619488bc8ed3 0x17ba3b8c8670c0d 0x17340b847758b52 0x19f449645cd872a) (w 0x1541b447d58b36 0x1e323f1c3a10736 0x38c2d547d58faa 0x261e0b988d981d2)) (q (w 0x18524d1c649124d 0x1aa24dcc30105ee 0x13ec45e46a98a3e 0x18de23f86369387) (w 0x18fa4e2c0b507c5 0x1aa43c649c78b56 0x272609b87268d53 0xd4a43cc20d10f1)))) (q (q (q (w 0xfdc45e49cb8092 0x273e2c18782939b 0x5ba4e8c3190859 0xb424e9c88d0b9e) (w 0x1a9c2cb49d58c22 0x1dc63b882d093af 0x270a4ecc0df082d 0x1a0c353852d1142)) (q (w 0x276e01281989387 0x19ca449c20d1125 0x38c4b846738c36 0x277e02a874693bb) (w 0x12ec43089051259 0x148c45e49058a8a 0x2216442852c93c3 0x188e2d58623060d))) (q (q (w 0x15ea4f1c3bf084d 0x279e13889e58a86 0x27a6095847f08cd 0x25b24a3c947079d) (w 0x74184496d8696 0x27ae45884b08613 0x1442435c3af10d5 0x5a439349ed8976)) (q (w 0x22c42348391096a 0x262444688db0c66 0x188418441698696 0x12ac1728391071e) (w 0x13d425e46218886 0x8cc11b853b0ad2 0x148c30d86650bb2 0x110c21f85930b2e))))) (q (q (q (q (w 0x21ac34a8857118e 0x24ac2a286b91312 0x262446384770a8a 0x1e1c3bd87450f22) (w 0xbd41df842493df 0x2d41f349f188ca 0x7324f9c42b084a 0x13a24fac02901f2)) (q (w 0x16043c649f7861e 0x27bc3c7816913f3 0x187c3324169875e 0xe3a30fc4bf079e) (w 0x10aa184c3910612 0x11dc0b449ef81f2 0xdcc1b8838e82d3 0x10c00c85aa93f7))) (q (q (w 0x1e3a4fec393071e 0x8c42ec49ff8b02 0x186c33284bd0a76 0x15144b4856709f6) (w 0x280635c88570d2a 0x163e296858f0acd 0x1e1c2848a0113fd 0x25a24ffc7450ef6)) (q (w 0x22840f14a01859e 0x1f54289834f0bb2 0x1e3428f8a01097e 0x19e43a2878713fe) (w 0x13d43328989118e 0x13ec30c861b0bca 0x1e1c24284810b1e 0x16c435c88570ef6)))) (q (q (q (w 0x223445884b70b36 0x163e3c88689075e 0x14ec29c80a70799 0xe3c0218356814f) (w 0x280425b46198726 0x1e442c1878f075e 0x223445881690f06 0x22862c3878c8d13)) (q (w 0x142c2c589c30ef1 0x102c3a28621097a 0x121430d86650956 0x110c21f877b0f0e) (w 0x142c25d88a08a17 0x219c34a8633014e 0x1d6c31c86b9111a 0x1dec3c384850a8a))) (q (q (w 0x10fc221840b0f06 0x5a42c787910d12 0xddc1b885108a17 0x160c285878e86ef) (w 0x19d2285c1690f06 0x22b4259458f8b5a 0x19d62c387828c43 0x1514495468982d2)) (q (w 0x1e3c344878d1143 0x1e442858989118e 0x5a60b487830b06 0x142e278833509d5) (w 0xb422fac5f502dd 0x149c2b4460b8c16 0x15442a789e08d13 0x27fe2cc85971387)))))))) (q (q (q (q (q (q (q (w 0x1052500c0e912e1 0x148c2964a0385fe 0x27ca503c3a9140b 0x278a187c2ed061e) (w 0x5a43c24a0981aa 0x282e2d6869882d3 0x2836247848d05e5 0x17962e985e503c9)) (q (w 0x283e30c86270eb5 0x13f22d9c5b31119 0xcb424084850ce6 0x22c429684b5096e) (w 0x19ce2cd888d0b62 0x12d4456c8ad0b31 0x732508c4890576 0x284e27584e9005a))) (q (q (w 0x9bc136823d0459 0x21fe1fc887e942b 0x285e1e580e30835 0x2866228844d05e5) (w 0x27da50dc4ff09d1 0x10c425849f789fe 0xccc4d74a1d8902 0x115c17949af89d2)) (q (w 0x10144ab445988b2 0x10041be883e943f 0x1e1c0c08672907f 0x288626d855f0ef6) (w 0x2882511c2b705a1 0x1e3428f8169075e 0x1534108853a9443 0x1e1c2f485ad03c6)))) (q (q (q (w 0x152c2c94a258e8a 0x144c512861d0902 0x147c1a783470d1a 0x12ec3bd87870faa) (w 0x1a5443386a70d06 0x1e344c486790d72 0x1e143c78a210f16 0x6ea510c6750e4e)) (q (w 0x14a42cc45df8bbe 0x1c42d5862a944b 0x285c1c9861900de 0x178c0f14a2785fe) (w 0x147c4d94a298b4a 0x1ae434a85389367 0x28b627984e89457 0x15ea517c3af0d65))) (q (q (w 0x9342ad4a318506 0x288451787269467 0xdc0914a218f0a 0x14140d5855a945f) (w 0x15dc2a1892a8a0b 0x28de1138746946b 0x21aa51cc187096d 0xf1c5014a3b88ee)) (q (w 0x155c51846bd8d7a 0x26ae4d58a129407 0xa2437484391471 0x28c651d87849427) (w 0x28e651089cf085e 0x27e451dc3af0e0d 0x288427988670d06 0xc941c749f98f0a))))) (q (q (q (q (w 0xfb405289470756 0xd2c4b6852112ee 0x150c2c985810f1a 0x1a9c319864f0aee) (w 0x1dec3c38867111a 0x28e40b48a210a5e 0x27e4518878508ee 0x28e42bb81688a43)) (q (w 0x10d415e89e082d3 0x1e1c1d7886b143a 0x165c32c87450ef6 0x27e40b485430b26) (w 0x1e1423b88670d4e 0x5a651089cf0a42 0x242290c2bd0b59 0xd0c35d494780ca))) (q (q (w 0x21c416686a8939f 0x287618984e893f3 0x2886217898f10e1 0x1e124a4c0491291) (w 0xe944e74a219442 0x193c258841508ca 0x219c44686590c86 0x273e1e381690efe)) (q (w 0x1372518c98f1319 0x28e617a878b0976 0x109251ec39b117e 0x25bc1df89c11472) (w 0x1c9a51cca3d0686 0x1dfc1cf806d112e 0x27244bb4a3f82d2 0x1acc39349c98686)))) (q (q (q (w 0x1de44e48a3f095e 0x223432785cf0b12 0x1dfc51c878d0d67 0x19b451884f302d2) (w 0x22f24e4c78f0d72 0x21f42154a398a9a 0x1acc518487d862a 0x1a9c2c9851f0f1a)) (q (w 0x27242bb854310ce 0x272603b83a28d67 0x1964518c98f0969 0x288443386b3074a) (w 0x27d427846b38f0a 0xc4c50e85010856 0x1ec03b874693eb 0x1d6c3138354947f))) (q (q (w 0x29041b78a309483 0x11c3bd87870a12 0x1b44c387269487 0x1d143bd839f131e) (w 0x26aa522c1690efe 0x26ae4d9857f1426 0x1674279830509b9 0x14fc2a180a30aee)) (q (w 0x1e2a182c4bb0a72 0x29141d283051356 0x13241a4875b0c3a 0x1e1c3be8a430f1a) (w 0x10d40b487450ef6 0x219c34186590862 0x1ae434a866d0b9e 0x119c0238343139e)))))) (q (q (q (q (q (w 0xf1c446864f08ca 0x1e1435987810f1e 0x28fc36443059442 0x5a43bf83610746) (w 0xd644cb8a3c8d67 0x13cc32c866d030e 0x219c35c86e905e6 0x13244fa89f7143a)) (q (w 0xf741e986b30f1a 0x1df43c089c10626 0x5a43bf878f0f12 0x1ba621c89d88d67) (w 0x1aa233ac3050ce9 0x28e42c946a9856e 0x10d4218851f0762 0x1a9c3a2877b0f0e))) (q (q (w 0x219c32c86831356 0x19d426489f90f1a 0x1e3c3c2877d0d66 0x19d618287831442) (w 0x1f52359ca350f19 0x137417a839b0686 0x5a43bf86b309e6 0x19b443386a70976)) (q (w 0x161c3c7878d0d72 0x28c2359c7830f16 0x219c32c86b3074a 0x28843c283050cea) (w 0x21f44ef83a0860b 0x15f233ac313117e 0xc1a359c54304e2 0x265e20b84150042)))) (q (q (q (w 0xc4c33a80b50855 0xadc2cb46759382 0x231c2c487790a8a 0xc143c8878f1312) (w 0xbb418589f29357 0x273e029839e9367 0x259a4ecc33f10f5 0x1d1c0e683d301f6)) (q (w 0xd641b1802505e6 0x19d445f83a1067e 0x76418987890efa 0x219c35388a08ceb) (w 0x30c05e47478f1a 0x1d1e3a3878e8187 0x1e423c4c5450b2d 0xc164d583050e8e))) (q (q (w 0x15b23a3c0eb02e5 0x8c444e49ab8a56 0x277e1a1839e913b 0x1a5e30d86970aa5) (w 0x1de2183c01d060d 0x1aa62c285810d52 0x27d61d883b31179 0x154a182c6a90609)) (q (w 0xfd434b46a99416 0xd941cf49f98476 0xf7c07d84269417 0x16644fc85929427) (w 0x214e1ad885293f3 0x28862d280a30b39 0xe94296865f096d 0x287427884f30cea))))) (q (q (q (q (w 0x1a344a4465f8626 0x1f5433c85b10a26 0x1e1c25d89890b36 0x1e3428f81690ef6) (w 0xe8c44489948ceb 0x14b423680d50d1e 0x10bc25584250856 0xc4c50e865f09e6)) (q (w 0x5a43bf83050f0a 0x106418385d08cbf 0x5c2183c6b90c82 0x78409985150086) (w 0x175c46c83068eff 0x12ac1d9861d0eb6 0x12da183c4850902 0x1dfc1838673086e))) (q (q (w 0x219c33c88890cb2 0x197c3c089890baa 0x1e1c28f86750f16 0x12040b487450ef6) (w 0x1e342c58779090a 0xc1423b87830b0e 0xe6423741698f0a 0x13240b44307885a)) (q (w 0x11dc3c1877d0b0e 0x5a63c78785060a 0x1c9a32fc1e10a2d 0x11dc3c1858302d2) (w 0xf9a0b4c785060a 0x2d44e0430587f2 0x259a339c3130856 0x13a233ac0b90162)))) (q (q (q (w 0x1a742b3472793b2 0x197632e84b68e8b 0x1de6280828d0afd 0x12da3bdc30d1435) (w 0x1ae445888571356 0x263c0b4477d911a 0xf1c20b41698f0a 0x1e0e02f80968eff)) (q (w 0x27fa3c2c3c70829 0x22e415047878d4e 0x19fe319867e8f17 0x119a3c6c5b50541) (w 0x2d40cc47d5825a 0xc5421548b98052 0x252602d820691b3 0x1eaa4c7c3af0f31))) (q (q (w 0xedc1b4499584fe 0x77c10349ab8746 0x10ac1fc888093b3 0x27824a9c953062a) (w 0x4cc2d54a1b89f6 0xaf41684a31825e 0x8e42cb4a3584fa 0xb4251cc2bd05a2)) (q (w 0x215251ec2b304f6 0x343a5435b86b6 0x290e00387a30022 0x822516c4b91459) (w 0x1fc1d14a4580f2 0x29262c387a6948f 0x2712525c04312f5 0xde41b449c587f2))))))) (q (q (q (q (q (q (w 0x293e0148208949b 0x57a521c7a31485 0x1f41044a51827e 0x29460628a5094a7) (w 0x2ae0b080ab02c9 0x80a52ac1d903a1 0xc341794a578382 0x24fe49f8762861b)) (q (w 0x9d446584550ded 0x144487876294b3 0x239433a83130746 0x812487c49b1106) (w 0x24144734a5b836e 0x10bc50c874310f6 0x220c1a18397084a 0x239447882f307a6))) (q (q (w 0x160c26487411282 0xe5e39788990b0e 0x247c487868711cd 0x20fc50c846f0e86) (w 0x226447288f1085e 0x1a1e1d287370e5e 0x2c43b1814510c9 0x150c202827108de)) (q (w 0x13d43a189590afe 0x239c477866909e6 0x109421389c105ea 0x147c1cb89a70d0e) (w 0x161c2c189410e82 0xedc1dc82f307a6 0x220c47288f1074a 0xe5e39b872f1132)))) (q (q (q (w 0x1a1e23780b10ec5 0x25641cf840500ee 0x220c45f889911e2 0x21964728427133e) (w 0x247c42184a90cd1 0x12a63a184f50976 0x12a4334c5830e81 0x161c4a044a98a3e)) (q (w 0x239c39b88990952 0x23941cb8883117e 0x2394212886505ea 0x1cbc47882f3072e) (w 0x250435d84a890cb 0x1cdc4328a190b0e 0xe5c44188bf11ce 0x23c444c872f11ca))) (q (q (w 0x12a442a893c8953 0xc2c1cd44a99106 0xe5c44188e50952 0x220c03b839e8953) (w 0x1ec1ce46bb872e 0xf742544865862a 0x1d8a254c8e51132 0x239443284a90d76)) (q (w 0xe82254c3971106 0x1d8a35dc31500f6 0x219647280fb01fa 0x24f2487c6bb0ec5) (w 0x19b427181b70412 0x160c477892d0cf6 0xbd4189839911ce 0x220c44c834311ca))))) (q (q (q (q (w 0xe6625489331282 0x28643a189050cd1 0x1cbc1ee8425085e 0x19ee33684de8cd3) (w 0x23944788669121d 0xd8c1ac8343072e 0x24cc4a088831132 0x1322334c3990952)) (q (w 0x286439389058b06 0x23c435d87630ce6 0x19ce44c888311ca 0xe64339866911cd) (w 0x12a4499835906c6 0x1cbc44c8883072e 0x23944d38686872f 0x11ba1ccc8991106))) (q (q (w 0xe6c1d1883f00a2 0x20fc1cc44a986c6 0x19a650f85768733 0x14164ab850512b1) (w 0x19ce03f80810ec5 0x1b12343c5430af9 0x22e42154397872e 0x6dc43446bb884a)) (q (w 0x241427484f109e6 0x113449b881d04f2 0x10bc06a8587089e 0x270425488651272) (w 0xe5c24d87cf0626 0x23944b388f11132 0x160c44c48699106 0xd641cc88be920b)))) (q (q (q (w 0x1324274833f05e6 0x161c2548869120a 0x23c418989671382 0x1f3c44c888311ca) (w 0xe6a434c3970936 0x1094254842d0732 0xe5c24d87cf11ca 0xe6647888831132)) (q (w 0x97410a858b0f6d 0x286440e827901aa 0x10b425488651272 0xe641ac885d126e) (w 0x1f3c47888991106 0x239421283970936 0x10bc0a68930921f 0x286440e8279121e))) (q (q (w 0x10b425488651272 0xe641ac885d126e 0x126c3e7881b084a 0x23944418899072e) (w 0x160c43488e711e2 0x151442143999132 0x109c2178a19103a 0x206c17a87cf11e2)) (q (w 0x239c48288ef05e2 0x126c472839910d2 0x9e448844a9872e 0x19bc4cd42798a8a) (w 0x9742a185f70aee 0x1a4c29d45f79222 0x15ec279854309ba 0x20742fb82710afe)))))) (q (q (q (q (q (w 0x219449c821504f2 0x1edc25480d50842 0x1d8c47c89370b16 0xe6418a82f51132) (w 0x126c40d888311ca 0x239c48288ef072e 0xaec38b427990d2 0x12a6238848d0b2e)) (q (w 0x85449c89b504d1 0xc2c40d853b041a 0x126c47888e51106 0x13743358921072e) (w 0xbd448288ef09e6 0x279443488e70732 0x17de472844d0afe 0x4a4237848d0e2d))) (q (q (w 0x23c44ac4693824e 0x81c49e48438a86 0x2196237805100ae 0xd8c22689050cd2) (w 0x23c444c88e51106 0x434068466984f2 0x11bc2048145048e 0x137433588c70952)) (q (w 0x19a427985711086 0x241447782f50bee 0xd8c005886911ce 0x220c1cc830b04f2) (w 0x109c1cb849b1132 0x24ea068c8e5089a 0x1a4414f80a70422 0x1ac435382bb0b6a)))) (q (q (q (w 0x176c24684a90e2e 0x1d84409889908ba 0x15141f583970936 0x1a4c068881d10ca) (w 0x9e41b1858b0f6e 0x21a4473889911de 0x126c482881b1106 0x34644c8587072e)) (q (w 0xbcc1ac88550dad 0x23941cc830b01a2 0x220c44c87cf11e2 0x34649e83970936) (w 0x220c47886731101 0xf741cb849b0f9e 0x239420e889907a6 0x1b5a13cc93d01a2))) (q (q (w 0xf4c1798883076e 0x23c444c88e501a2 0xe661cb849b0f9e 0xe6443e893f073d) (w 0x226406883dd1106 0x24fa1ccc27911ca 0xc2c21583a30046 0x3441ee88830732)) (q (w 0xe6613c889911ca 0xf4c1ac885905e5 0x126c3e788f101a2 0x22641cc88e5072e) (w 0xd8c3b1887d1106 0xf7444182790732 0x346472889901a2 0x10aa13cc1b70411))))) (q (q (q (q (w 0x2cc0ce4397860a 0x102652683a08733 0x12a61d0887f0855 0x10b421383330639) (w 0x11ba2edc3dd0ae3 0x71c13645f786ce 0x66c0cc820a8cd3 0x13c40ec81cc8cd7)) (q (w 0x61c37a41cd89d2 0x1a4652c879e8ce7 0x732349c31309e1 0xe5c21647638626) (w 0x210e10a853c872f 0x14f242cc37d0779 0x85412d48659242 0x135c50e882090d3))) (q (q (w 0x12a44b3487f89aa 0x2202254c3131296 0x2472441c3f9083a 0x13c244cc2d9099a) (w 0x15a2472c025004e 0xe944ef48e78a8a 0x83c15c829c91df 0x23c60db89548573)) (q (w 0x14ea482c33302b1 0xebc368490f8976 0x244607584168da3 0x1c5a48ec2bf0e2d) (w 0x72410449318252 0xebc1c8493391ca 0xadc4a285d4926f 0x78c2d485e69273)))) (q (q (q (w 0x24f60fc81f48bcf 0x1eec00680070e9d 0x66c0cc8202927f 0x25060da800d000e) (w 0x81c101805113b5 0x24fe008893e928b 0x255615785850455 0x18124a0c0111281)) (q (w 0x4439d8007001a 0x142c18d49578e76 0x267e0ea82029337 0xf8a4d3c2f509e1) (w 0x111c37a49db87f6 0x199c25f49e59022 0xd2c1c74a1f8b5a 0x29661a58390949b))) (q (q (w 0x9ba52ec3df0ae1 0x122438a4a5f838a 0x15143f84a6188ee 0xe5e2c2839694c7) (w 0x299615780b312a9 0xf02533c4bb0f49 0x1aa534c34d068a 0x298447f406b8706)) (q (w 0x298628f873e91ff 0x66c4ab81bf1489 0x291639781e703de 0x80c03c80750331) (w 0x29163978a45040e 0x29ae03c80750c09 0x16242c284c909d5 0x293e0118a4e94db))))))))) (q (q (q (q (q (q (q (q (w 0x15e42bd833f1369 0xbb44da857e94df 0x29c6537855b0806 0x14b411b83730ed9) (w 0x7d23b6c5950b26 0x472539c20900a6 0x1a5429f4a758072 0x29e61a5873494ef)) (q (w 0xe6253dc34b08d1 0x9a4136807f0102 0x1418e4a7d8412 0x221253fc3e713e6) (w 0xcfc28348858a3e 0x1cd219fc57503b6 0x1404275457588ee 0xc6c00283e29503))) (q (q (w 0x2a0e1b0839e8637 0x21d625d88750b35 0x1bda542c33b0a0d 0x207221ec437087a) (w 0x10f621e87010872 0x2a1e3fb84470de5 0x200a544c0bb0459 0x22ba543c43d150e)) (q (w 0xcd44d448cf919e 0x14c1014a8b884a 0x9a4059822c80a7 0x14c1044a8d84da) (w 0x2a3e2c0874080a7 0x2102548c1d90411 0x1b12549c2eb06d2 0x324092489b9136)))) (q (q (q (w 0x116a54ac4590516 0x132222dc2eb05e2 0xb7c45c44c985c2 0x271620f89c49173) (w 0x26d254bc4051465 0x1f451f49b589ae 0x26de25089b6947f 0x1c92528c2c114a1)) (q (w 0x129448847258022 0x1dfe24e877e9223 0x1b1a52fc0fd14bd 0x12844f446c7893e) (w 0x18de24f863693d3 0xc3a44bc4a1112d 0x129450b4a9988a2 0x1d1e2528746942f))) (q (q (w 0x226254dc49b1119 0x2444a4899832e 0x1a5e2698696912b 0x1af2520c2d51481) (w 0x64c2f346bd893e 0x220e16f88828bcf 0x2a52537c8fb14dd 0x13444f04a958366)) (q (w 0x286e2678a1a93c3 0x254a4e1c4d11385 0x12944c349538012 0x1afe25386be894b) (w 0x4124c3c4a7144d 0x1c92081c103000a 0x125c3744105836a 0x127624e8784892f))))) (q (q (q (q (w 0x24da228c4511365 0x162c1cb46e98932 0x1c9624c8990872f 0x25b23c2c49910d5) (w 0x16fc039486b893e 0x1eec49f49378b46 0x25b60e28a14927f 0x137a04ac3370129)) (q (w 0x139c52a49918976 0x199c26049b3805a 0x295618e842a944f 0x2a7632d88c71219) (w 0x132254fc1c714dd 0x142c28345198a32 0x163c27e450b89d6 0x20403f86048b1f))) (q (q (w 0x20bc27a88369543 0x20b427a88349547 0x2a9e008866a954b 0x1c00680110cad) (w 0x266c278482b9056 0xc1b2859e9337 0x2aae1a585169553 0x14e2556c0f904d5)) (q (w 0x71c2854aaf878e 0x41610f81049563 0x1412559c0110331 0x13d42b44ab5880a) (w 0x2a7654e8724956f 0x243255cc0d90b55 0x1d41034abb857e 0xaba55fc1ef157b)))) (q (q (q (w 0x253210fc2c1043e 0x109c21688d30666 0x94011826c8667 0x87e0a1821e929b) (w 0x14ea560c1c700a5 0x3ec1354ac39242 0x2b1e0e38268958b 0x2512355c6ab0f11)) (q (w 0xbfc39847898292 0x275e43389d69593 0x278450d843b0acd 0x2b3610a825c9597) (w 0x2b3e44686330729 0x4400680070d01 0x1c0cd4ad1904a 0x8841344ad38022))) (q (q (w 0x2b5e094871495ab 0x201256cc4bb1015 0x2b5a56dc7e90696 0x36c3794ad7826e) (w 0x3743cd4add81d6 0x1e6256ecadd0dd6 0x189252cc7a714b2 0x20840068011000e)) (q (w 0x129e25385cc9043 0x16b22e6c0eb04bd 0x100c2ae4adf8566 0x9d40be82d08807) (w 0xa7c02281e48abb 0x8e42ec41e5853a 0x3dc0cd4ae189a6 0x19c2484ae381e6)))))) (q (q (q (q (q (w 0x210a572c15f02b6 0x135c2bb4843878e 0xbfc1c94ae789b2 0x1e2e3c5846895d3) (w 0x2102575c1bf0411 0x173c3f2889700da 0x1e2c30083430696 0x120430d478b8542)) (q (w 0x2bbe256859695db 0x16ca502c3b11409 0x120430e4a25944a 0x8e43544af1890a) (w 0x260e22189828d53 0x2a32576c48515d9 0x7244d84af38a5e 0x2bd627d861c9363))) (q (q (w 0x142a00fc01f0375 0x22ba548c4eb1522 0x1ec4834af7827e 0x241e1b9852c80f7) (w 0x6ea344c6890b29 0x16ca57cc5a50bba 0x19f42894afb88f2 0x2bfe03f820695fb)) (q (w 0x110c4f04b0183e6 0x2041044b03887e 0x2c1e1b188b8960b 0x2a02584c1330b39) (w 0x2bf42cd4a818382 0x1e342ea4b0b8a3e 0x126c0c087708f1b 0x2c361b7861c8ee3)))) (q (q (q (w 0x6842a5863b0799 0x4bc09b853b0a7e 0xadc4c486611242 0xadc3b887f68343) (w 0x1742587c7330c77 0x226407382610036 0x6042fd81e1025e 0x175449c86610342)) (q (w 0x1d643fc80d10fee 0x1fda588c215056e 0x95c4e94b138302 0x4dc31d8b130cc2) (w 0x1e6c2c187f5080e 0x1fd231dc733056e 0x198258ac1370b0e 0x1ccc3fa8407026e))) (q (q (w 0x161c58887fe880f 0x8545878273080e 0x1e6c399863b1002 0x1c92203c7b3056e) (w 0x11dc486463b9162 0x16642868468961f 0xa8403689d88a1b 0x1b410449d982e2)) (q (w 0x2c5e0db82029623 0x276644485b513b1 0x17d258cc0e70b39 0x2c6e24d813708ee) (w 0x187258ec5830fe9 0x2c7e2d683b1087e 0x1f52590c9d90ba9 0x17742d247d588f2))))) (q (q (q (q (w 0x2c8e10a86608bbb 0x21664208859073d 0x2c62584c12f1611 0x130426f4b1981c2) (w 0x12f42a4853a89bf 0x1cca592c6650bb2 0x14341504b2795ba 0x18242fe8649118e)) (q (w 0x1e2c18f4b298c0e 0x71c28689b7096a 0x29f432886630d62 0x2ca4168827113b2) (w 0x1ffc3fa8477026e 0x3443e485810b06 0x1fdc0c087b3056e 0xd2c4db431f880e))) (q (q (w 0x16044ec87ff0ca2 0x34423b87b3026e 0x1fdc0c087b3056e 0xc7e58e831f0fca) (w 0x143617286450895 0xc7e3c0831f0e65 0xd5c17c83ab071d 0x79217cc62b0c3a)) (q (w 0x7962f485ad0422 0xadc0688b151641 0xd5e39987b30f02 0x1ecc15b82710ee1) (w 0x14c52783988bd3 0xe660e3866904d2 0xa6c2ca854d0341 0x219c5858b210d4e)))) (q (q (q (w 0x17a41cc87fd0976 0x3443e487590ff2 0x20043d982b70fee 0x147c18f84070f02) (w 0x68639983570ffe 0xc7e537824314e1 0x1fdc0d081810e65 0xd5e25d853e8343)) (q (w 0x145a2f4c1db1359 0x1e2e25d89890cf2 0x200626e83250acd 0x1cca4d6c1bd1519) (w 0x9dc16849d99626 0x1dd63ba821c94fb 0x4f2589c4771021 0x5a209ec5a30b86))) (q (q (w 0x2c5603681b70412 0x1dd60ca80a30ee9 0x1b5258ec20702d1 0xdd42c94b2188ee) (w 0x2ca607586ca86eb 0x1692595c4770b2d 0x1c409e4b2d84e6 0x2041054b2f80de)) (q (w 0x2cce28084ee9663 0x1baa4ebc47713ad 0x1b92494c929132a 0x37e2058add01be) (w 0x2b4a4cac1bd0411 0x119a569c1b5001a 0x127259ac64f081e 0x2cd44e94b3785ea))))))) (q (q (q (q (q (q (w 0x105a59ac871111a 0x21c44e9864308c2 0x9dc3654b39911a 0x6641344b3b8dc2) (w 0x121c241861c967b 0x121e09b8b348907 0x2a3259fc13713a5 0x133c2b341c38386)) (q (w 0x8345564b4189a6 0x3ac3ce4b4384e2 0x4c430a4b458fea 0xb8416d84e8968f) (w 0x236c1b784689693 0xdbe23a89890b66 0x26a57bc14315ed 0x14845784b4b874a))) (q (q (w 0x2d3e09b8792969b 0x5725a8c06702b9 0x46a5a9c48d0196 0x67459e4b558192) (w 0x2d5e5188af0967b 0x3ba142c285145d 0x8e42ca40ef8b82 0x28be02f80928b83)) (q (w 0x4e62d185c30271 0x138a2e1c0f10c09 0x1042d44b5985fe 0xb0c160895696b7) (w 0x2d7e28f87ee96bb 0x17b25b0c83f02b9 0x180c3cc4b638582 0x290c13b882a8c07)))) (q (q (q (w 0x1c008863c9487 0xeac439463d801a 0xf1c29f4b65886a 0x1f2c45e4b67842a) (w 0x20325b4c8070eba 0x7ec0ae4b6b88ee 0xf0c30a41fb858a 0x2cde2178b3696db)) (q (w 0x2dbe09a835108d5 0x2dc64168ab71069 0x2dce3de8ab70f85 0x61e0c081870dc9) (w 0x2ce621c80dd1671 0x4400680070ebd 0x111c3e14b759012 0x12243904b778dda))) (q (q (w 0x1bc40c1871096f3 0x2dee5af85988307 0x9b4216802d0ae1 0x2dfe1bd805c96fb) (w 0x11ba5c0c7270855 0x21fc5c04b83828a 0xd944e44b818626 0xc3c58388be9393)) (q (w 0x1c9c43d8a851382 0x136c189887f143a 0x110430e4a858a16 0x2e02583c3b10766) (w 0x6ac0e14b8189b6 0x2e16158815e8387 0x10aa5c3c4d709d1 0x1c5594b898626))))) (q (q (q (q (w 0x244a559c00d036a 0xb74440491390ce 0x8b6121822c9103 0x257e015842112bd) (w 0x1ed2440c8810745 0x25925c5c70b0256 0x29c4546496581e2 0x147c35b4a8d91f6)) (q (w 0x18f638d863c971b 0x1c6e37684390f65 0x60a5c7c54510ed 0xea0c1c8710f0a) (w 0xee0488097067a 0x37a19ec19115c1 0x128c57440df84a6 0x1e1624f8a4c8947))) (q (q (w 0x2dba3eac4950fa9 0x12644c144a18942 0x163e267858e9307 0x17d2514c1931451) (w 0x654109449b8936 0x17d647d8a708427 0xc7a526c49f159d 0x127c53d431f91f6)) (q (w 0x125624a89d6893f 0x218217cc49905f1 0x2df224cc7ed14c6 0x2062430c26b1512) (w 0x2b2439e48fb8a3e 0x29c61fc846e93af 0x1ece3d984370f6d 0x29ee48989691545)))) (q (q (q (w 0x2a260e388e10731 0x81a564c07f1551 0x6ac4d64acf83d6 0x2b864f0876c935b) (w 0x1a4c5c081d91509 0x4a414f41d9943a 0x10bc4f142bb8576 0x29ce5398202943b)) (q (w 0x138a3d9c7b30f85 0xefc17a853f11e2 0x25f2271c4270856 0x28fc1d048f185ea) (w 0x1ef45c787c0950b 0x2dbe1148ac495d3 0x1a7437f84f511cd 0x29ec43384471096))) (q (q (w 0x233607d88cc96fb 0x1bfa5c0c3af0945 0x2df413f86fb171e 0x1bf428f876c9723) (w 0x212c41d883d0df2 0x15942b18447087e 0x2e4434186a70cda 0x1db643386b916fa)) (q (w 0x1252425c5850b12 0x279437f82b70a8a 0x161c5c8844716ee 0x9fc3a946ff8eda) (w 0x160c23b880b0dea 0x212c37f818710e2 0x12b451a85ac8dff 0x1a9c50289ff0c3a)))))) (q (q (q (q (q (w 0xadc43385b10c0e 0x1be437386ef0b36 0x10fc2218b77109a 0x111e42586ff088e) (w 0x18a63148b8f0c49 0x1b9e39e8b8f0e81 0x261434e88f50931 0x9c453d449990ce)) (q (w 0x111c24c862911fa 0x604373449982d2 0x278224cc4990c53 0x22f2373c76b0fb2) (w 0x1514502876f0fba 0x110c21f84d30ac2 0x1bbe28f870e8ac3 0x1be63fe87ff09ea))) (q (q (w 0x1bbe55186ef1065 0x2dc42d68af11141 0x13341068aad04e2 0x14e429e819705b2) (w 0x3e421383bf0dde 0x10bc51a85610df2 0x1a0c3038443086e 0x248443386a70d3a)) (q (w 0x1be62c486ef9312 0x27822b0c5510ac1 0x2dc43b587d9046e 0x15845c685930b2e) (w 0x1a743418443087e 0x162425688670d4e 0x161422384990df2 0x151429485948933)))) (q (q (q (w 0x21da2b0c82f056e 0x13d441d883d139a 0xec41d98b410ac2 0x1a74353866d04fa) (w 0x1ae453d887310e2 0x1264574862910ce 0x11dc3108b2a8ac3 0xb4415b87c08b27)) (q (w 0x18a62b185450c43 0x1f045b98b430a79 0x165c2428b688a7b 0x18a429e82b7092a) (w 0x10fc3778a350b0e 0x10bc21383bf0886 0x181c21b81a101f2 0x248443386a70d3a))) (q (q (w 0x2ec50a453d9312 0x1514577462984de 0x1ef4417853d056e 0x1ae4353866d11c6) (w 0x6dc21582f510ce 0x3e421784270c52 0x158422384370342 0x1dc554453d8932)) (q (w 0x28d42c18b688ac3 0x181c24284810766 0x219c4388873131a 0x1cf416787528ddf) (w 0x1bbe29e86ef0302 0x137450284cd1179 0x28d427a883b107a 0x20b415b8b0e8df3))))) (q (q (q (q (w 0x1cfa37fc7bd1016 0x1be42578181110a 0x1a9c33686ff09ea 0x219c35c86070d06) (w 0x10ac17a8443087e 0x10dc0d080f9085e 0x3e421383db0b02 0x1bbc21784370342)) (q (w 0xf6e22384990a7a 0x46a223c0771415 0x68224cc0bf0312 0x12be2178437084e) (w 0xecc03985bb0eb5 0x2c00789448a7b 0x6240ad45bb80ae 0x6140c087028ddf))) (q (q (w 0x1bfe0c087308df3 0x18123b6c1810e79 0xe404947fd8302 0x176400c8b5a9077) (w 0x21361ed87909097 0xf6c0f78abd0dc1 0x162c40848fd909a 0xafc4f08598939b)) (q (w 0xd0c117846507da 0x245c4ca839f1056 0xecc3f986e100fa 0x21c42d98725074a) (w 0x19643f0877308f2 0x223432788670d4e 0x200c07d80bc93c3 0x31423283c7077e)))) (q (q (q (w 0x16144158343106e 0x1f448b8995073e 0x1c9437083a50fe6 0x278439084770b66) (w 0x219c32c8657044e 0x23f44e6888d0c9e 0x22f247ec84d07b6 0x19841d983ed0462)) (q (w 0x1f54168887106de 0xad423c812d15f6 0x223432788670c0e 0xadc23b8a24825b) (w 0x20aa3eac8670d4e 0x16fc0f485d3045e 0xe1c0398995040e 0x1d401e88290ee6))) (q (q (w 0x277441c45d38dc2 0x11cc446863316ca 0x20ae43386590e4a 0x10ac18e88a30129) (w 0x2614217882b0342 0x35400c85d30fe6 0x17c3a18851112e 0x4b439086e100ea)) (q (w 0x20a43f087731022 0x1f0c44685cf109a 0x2561ed883111fa 0x11c4271842308dd) (w 0x21cc2d984bb085e 0x161c1d28837106a 0x167c1cf83a30b06 0x2484426807f06c6)))))))) (q (q (q (q (q (q (q (w 0x20c435c866d1312 0xb422e9c09507b6 0x147c2d685c18b82 0x27ec30e8a0f056e) (w 0x1a9c3038b6505fe 0xfcc1d7888d0c66 0x261443386590e4a 0x1c42228b569057)) (q (w 0x3e42e889d30e02 0x20a43f0877301aa 0x8fc12081629147 0x228c2c1826b10c2) (w 0x181c15b82d104e2 0x11c43f987c310ce 0x684370805f0e86 0x26143928b791056))) (q (q (w 0x25422e85d30fe6 0x1f843b988670cb2 0x23f43e188311052 0x62c01d409587b6) (w 0x2f411488368317 0xd0c23583bf078e 0x1c0403680bf0b3e 0x2ce409b889701aa)) (q (w 0x25432b874310a2 0x223432785cf1006 0x1f0c408812d0e42 0x1dcc3f0882911fa) (w 0x6420d412d87b6 0x1c94218845f12e2 0x2d9417f84a31072 0x4b43f983af130a)))) (q (q (q (w 0x27441487731022 0x196440180950cae 0x2234321863310ce 0x20da096c3db1062) (w 0xbd40db88750b06 0x2a0c1d088350412 0x174e1d286e100fa 0x16b2380c8310b66)) (q (w 0x120c3b886610462 0x24f2430c2b50252 0x167c103815f06c2 0x2fc370807d0312) (w 0x2a1c21a88610e42 0x1c0423885d310e6 0x20a43f087730e86 0x200c04a8657109a))) (q (q (w 0xf6c41888fd0f86 0x20ac3f94361825a 0x200c096845d06c2 0x20c441487e10ee6) (w 0x4b61ed88fd0f86 0x193c4388a1d08cd 0x2b7c3c64361911a 0xecc29e861d0082)) (q (w 0x11ac25d8a4a8a7b 0x109c41b83bf09c6 0x14f4439842f1426 0x225c00c836108e6) (w 0x173c32789210cda 0x262435c8b3f06de 0x20a43f08773111a 0x138e09b80fb013a))))) (q (q (q (q (w 0x6f412381170525 0x2dbc509826f017a 0x45e07d822907be 0x20d41a1852913d9) (w 0x21cc238858708de 0xf74213842f10e2 0xe1c3a184e31022 0x19e408b883701f6)) (q (w 0x1c44b842939312 0x1d0c1c984930642 0x20444f982f5063a 0xf741eb842f07e6) (w 0x15c41d789850e4a 0x196431982930fe6 0x3ec08b8867111a 0x25432b809d025a))) (q (q (w 0x1dcc42688fd0f86 0x2561ed88311052 0x45e4e980d506c1 0x4b61d9843510e5) (w 0x1e4208bc1170e85 0x25402b8051040e 0x35443c405787b6 0x1d0c4e987710cc2)) (q (w 0xa4e3e18721056a 0x45c1b0cb351005 0x1d0c390881108f2 0x195c093813f0292) (w 0x45e04a83db00ae 0x26741e382b30435 0x10c020846b0f1a 0x186c30e85ef0b56)))) (q (q (q (w 0xd8444b80e908e6 0x173c327874310a2 0x200c446836f025a 0x49c41487e10ee6) (w 0x4b640887c3013a 0x1d0a0a4c4030a81 0x4b42b8838709c6 0x2c441882531022)) (q (w 0x25402b86570172 0x4b61ed81170f86 0x45c09681410525 0x49c1ed80570cae) (w 0x6043a14057812a 0x15e1ed8057012b 0xf9c17683f914a9 0x4b623a861c822f))) (q (q (w 0x86e0ca81970a7d 0xd5a149c05b139d 0x45c2b84357878e 0x5260a48ac4822f) (w 0xd8639f849f0e61 0x2db21edc1810e75 0x21e414f44038796 0x124e307860105a2)) (q (w 0x2662271c1c51609 0xb242ca453d80fe 0xb6c16e839a8ba7 0xb7c16d84248737) (w 0x176e07d85da8bdf 0x1c9a300c3350639 0x17a40e14657970e 0x2c05885f68387)))))) (q (q (q (q (q (w 0x17a625c86568163 0x1b222dbc1df0b6d 0x37c59345f7840a 0x195e55a895881bf) (w 0x142a364c51f0dcd 0x1452373c1990346 0x2aec3ff47018a3e 0x162420347278e26)) (q (w 0x20ae0688b1c8f23 0x2434406483783be 0x231c46d8467109b 0x134c49d485181a2) (w 0x165c1f883cf1472 0x9c011842a8b2f 0x21e659d82d090c3 0x119a361c1790d85))) (q (q (w 0x192c451c0d1026e 0xadc49348fd909e 0x19244f88784924f 0x24ee068834b11ae) (w 0x206237fc6ff0fd1 0x5f437b493d8302 0x1c9449d86589333 0xebc49d8926939b)) (q (w 0x1fa43ea87e6924f 0x268c4db47d581a2 0x206456d8737056e 0xadc45649a3900a) (w 0x26de39288ad8a3e 0x196c06a89e310a1 0xadc1d787250936 0x26dc39f880d026e)))) (q (q (q (w 0x21462c089a30faa 0x1cfa4dbc1810e69 0x26dc493893d927a 0x11c44d188510dfe) (w 0xb3448648518b02 0xebc4e6893b0d4e 0x1edc3da87b10f7e 0x16142c0847110a2)) (q (w 0x160423889a290a3 0x1cd40bc8714924f 0x1b8e0be86e28e2b 0x22b606888ad0965) (w 0x1aba49dc2b71099 0x24ec1d786af93d6 0x1bfc3ea493b81a2 0xadc05085968fab))) (q (q (w 0x1cfc3b5884f1146 0x222432488c7115a 0x198c32c865b0c22 0x24322cbc0d10966) (w 0x34415b83af0d5e 0x1f5449d8597127a 0x160429784710816 0x165e4938851085e)) (q (w 0x1b432c85b7040d 0x604350872502d2 0x11c4395851f0f6e 0x1ed41a58851085e) (w 0x165c3d885810f7e 0x211a2cbc0d10b0a 0x1576068855d01b6 0x28b22dbc9b71009))))) (q (q (q (q (w 0x1e142888a3b05ea 0x1ab446b89030b62 0x243428f83af0d4e 0x2b9c4ac46a18696) (w 0x1abe0bc86e28d5b 0x24b2371c3af0fcd 0xc4444a47d58696 0x1c5c0bc8736908f)) (q (w 0x3cc08e46f98df2 0xebc3984851817e 0x1c444f48730912b 0x5a606881688e23) (w 0x2cca0fec1e703f9 0x72427848ad8382 0xebc1c948d78632 0x4fc3ab490381a2))) (q (q (w 0x7bc0cd49278286 0xfec20089a89277 0x268e20286ac92b3 0x1ca204ac0951039) (w 0x1cda4e6c79f0302 0x25aa0c3c1871332 0x29e439f496b81a2 0x27164e2826a9333)) (q (w 0x29fa361c6c30d89 0x273e2cb89a912b2 0x9bc138820d1231 0x5ba137c1c70cd2) (w 0x3440b9416f81a2 0x1056068841482e7 0x12ca25bc0d1096d 0x3440b844b381a2)))) (q (q (q (w 0x5d6068817482e3 0x119a234c0d108d1 0x344232446781a2 0x12d606884b488cb) (w 0x1062258c0d10961 0x34420d441981a2 0x105e06884168837 0xe42235c0d108d5)) (q (w 0x3441c9439181a2 0xe3e068838e8727 0x17421cac0d10729 0x3444b945d181a2) (w 0x21c606888709233 0x184a4b4c0d112d1 0x344433461381a2 0x21b6068886c90cf))) (q (q (w 0x1752387c0d10e1d 0x34435c45d581a2 0x25ce06889888d73 0x166a446c0d11119) (w 0x34430c459b81a2 0xc2606883088c33 0x26724c4c0d113f9 0x3444e9499d81a2)) (q (w 0x277606889fa93a7 0x265a4f0c0d11421 0x344439499781a2 0x24e6068893890e7) (w 0x21d2442c0d11109 0x344515487581a2 0x1976068865c93c7 0x16ca4d0c0d11341))))))) (q (q (q (q (q (q (w 0x34443b45b381a2 0x27a60688a5890ef 0x1aaa35bc0d10d6d 0x34433046ab81a2) (w 0x27ae0688b0a8cc3 0x121a3c5c0d10f15 0x34458a448781a2 0xdbe068836e93db)) (q (w 0x2c8a3c6c0d10f19 0x3443a949f181a2 0x27ee0688b8c8ea7 0x262a489c0d11225) (w 0x3440c1498b81a2 0x15e06880568307 0x26122c9c0d10b25 0x3443be498581a2))) (q (q (w 0x3460688b3e8efb 0x18dc4fec64f1119 0x281632184188c6f 0x37e56e80df0e51) (w 0x1c424e2c9c50a81 0x1c463f287e7078e 0x572505c20502d1 0x111430e4a0f80be)) (q (w 0x162431044418882 0x926124828e8c43 0x5a2147c8451445 0xe62508c2710732) (w 0xb421ccc7a90fbe 0x1dc1d047df9422 0x28761108ac49423 0x236247bc0fb11ed)))) (q (q (q (w 0x11d425a48d981fa 0x1940fe4a25874e 0x29430a4a2b8586 0x14842e04a2d87de) (w 0x1d022e0caf10b5a 0x22c42584a558302 0x49252cc437111a 0x20fc04d4a79907e)) (q (w 0x22242ea4a7b823a 0x1e1a543c1751507 0x28ba3c3c2b710ce 0x295440d4a2f80ee) (w 0x2a8e463897294ab 0x122a554c5fb0b99 0x14841684ab58caa 0x2af61d784b69577))) (q (q (w 0xe4a56ec4090745 0x71c278462d8c5a 0xb60168adc95bf 0x1272574c3c712d5) (w 0xf1c2354aef8c86 0x2c2e25d883495f7 0x2a9a325c64b08d5 0x2b4a553c00d000e)) (q (w 0xf82587c28d0516 0xf1c2334a7f94fe 0x2c761e3841a962b 0x2c8e3db87690e2d) (w 0x1e7c37b88f30ab9 0x2c9e13b85cc8abb 0x106a599c2150c25 0x190c4464b358c86))))) (q (q (q (q (w 0x5d420983949673 0x21944b944138c66 0x11ac2508b4690cb 0xbdc46d847d08f6) (w 0x1afc4b9886b0602 0x13344f142f78696 0x65c28b44a189a6 0xb4c17b4b3b8326)) (q (w 0x2cec1e386bf0942 0xb4e1a589730cf2 0x11ac0ba838d0835 0xe364ea85d485ef) (w 0x128603c80330131 0x26a4adc95b0b35 0x5a24eac03302ee 0x19c04d4b3f949e))) (q (q (w 0x46c4cf87809687 0x8c04885f6933f 0x17b401a899f0052 0xb040aa82a502ae) (w 0x12ca0aacaf70586 0x54c048415788ee 0x8c5758168854b 0x1e022fbc1a115ee)) (q (w 0x55c3fb499f95d6 0x2bae32c89d9085e 0x12d4586c5211619 0xb44401843f0886) (w 0xa340ab847712ee 0x2bac09187f704e2 0x171c46d86070cb2 0x1f1c3ac87f90b92)))) (q (q (q (w 0x51c3fa812713b2 0x17dc0d08af7006a 0x5c4036899e806b 0xd44ec81270e66) (w 0x1e0201ac1a115ee 0x2c642d245f780f2 0x184446380431472 0x196c0b8816f08d2)) (q (w 0x55c2e386490cc6 0x1fe4217847715d6 0x1ccc4ec87c70eb2 0x1e6c0a387f5024e) (w 0x47232dc7f70342 0x5bc03680d5054a 0xa9609389d902e2 0x12d41f683291619))) (q (q (w 0x11a4233859902ae 0x8c08e499f88ee 0xcc04d809902a6 0x231c32c899e95d7) (w 0xa942e485c711b6 0x1d643fc851d0cb6 0x49c39989d90f8e 0x2bdc01981470fea)) (q (w 0x1e02152c7f70342 0x3240a985ed03fa 0xe9423b849a82a7 0x196c08e8aeb01aa) (w 0x1ccc4ec82a502a6 0x5540a387f5024e 0x68457b8033006a 0xb0c5b140358fee)))))) (q (q (q (q (q (w 0x54e0c48034828f 0x1872045c08b16c1 0x110c21f854506ea 0x17ac25984b5043a) (w 0x57c2d285ad08e2 0x196416882b10466 0x171c04e88c70c0e 0x5cc48c81070b92)) (q (w 0xa3406a80231006 0x1fe4092811d04e2 0x1e6c4ec87c70eb2 0x1b43998407052a) (w 0x7f603a878082ab 0x2fc3e4821d8346 0x1fdc01b815302aa 0x1df20aac5f70312))) (q (q (w 0x116440188c113b2 0x1fdc3fd87c900ce 0x872152c155085e 0xa9404d808b017e) (w 0xdc0c487fb0f92 0x22e0aa85f702a6 0x7720aac0bf02b9 0xcc40df802f021a)) (q (w 0x2fc17981a30676 0x1df440141bf8196 0x494138828d043b 0x1fec3e48169037e) (w 0x2e1416841bf93b2 0x116417988c10196 0x18440df883f0672 0x17c033869f0cc6)))) (q (q (q (w 0x1f2404c8091074a 0x1fdc0c489d90ff6 0x22c3998153006e 0xfc1198a20837f) (w 0x5cc12e825f0036 0x126c33188890bf6 0xac40af8471096a 0x16ac09642a585a2)) (q (w 0x6c01f80a3027a 0x5bc12e825f096a 0x171c0a688b102e6 0xe9415286070c1e) (w 0x200c04c8443087e 0x474138828d01aa 0x1f1c3ac87f9024a 0x54414a879b13b2))) (q (q (w 0x101c01b87f70312 0x10bc045873302a6 0xcc4017412d837e 0x17c03381a305e6) (w 0x62408681d50122 0xbe05f80cb006e 0x2440ee806712b9 0xbc09181070052)) (q (w 0xdc0c487fb0f92 0x32c0df842f0116 0x22c04c812d017e 0x472017c0370312) (w 0x57c5728401149e 0x162c48b85ed0192 0x101c01781470066 0x262045c189006a))))) (q (q (q (q (w 0x944088886f074a 0xfec4578225017a 0x56c572805f080a 0x1fd42f680c902be) (w 0x1fdc4ec858b122e 0x101c01781470e66 0x1e040458189006a 0x12d42218b1e806b)) (q (w 0x8bc54a88030966 0xe0c03280890bda 0x19640af815b08e2 0x2bdc08385c7017e) (w 0x1f2406a802302e6 0x27643e387590ff2 0x51c39987f70312 0xd40368407005e))) (q (q (w 0x10bc138821c8117 0x17b408e811b152a 0x56c1c180650112 0x6244ec87c902be) (w 0x101c01781470fee 0x22ba017c08b006a 0xbc05f85f703fa 0x15fa017c03502a6)) (q (w 0x166a01ac5770492 0x219c4c940898cfa 0x2c1c25a408b8a3e 0xe841ac830c821b) (w 0x8aa088c887073e 0x8cc2d3411b8176 0x4f60f88206825b 0x147c2bd85430ba5)))) (q (q (q (w 0x230413887910ffe 0x1fd20a3c8670d4e 0x10bc3fb81570b16 0x19644ec8407028e) (w 0x724598414790ce 0x97c01780de829b 0x25d42fd87130da6 0x51c43386070baa)) (q (w 0x1c9a0a3c79b13b2 0x26820a9c7130912 0x111425b410d821a 0x2aec08685c10766) (w 0x1b4c01786f304ea 0x1d643fc81530a3e 0x14243cd89d90f8e 0x1fdc35386590c0e))) (q (q (w 0x23443ff402f90ce 0x1e040a381b7005e 0x18cc446402f880e 0x256a0a3c391021b) (w 0xb044a041538696 0xd2c23541a38586 0x1e9c0eec3c7037f 0x1d020fec79d0f32)) (q (w 0x1cc439a873f03ba 0x2b342b18842843b 0x19442fd80eb1222 0xf1c32686950c82) (w 0xa9655185988493 0x274c0b8884b0541 0x25cc2ff888d0b9e 0x10c421a861c861b)))))))))) (q (q (q (q (q (w 0xdd608686c68677 0xe0e1d683a90c39 0x2232203c4890b65 0x166617f849b940a) (w 0x1ada152c2b70549 0x5e43b445a78a8a 0x174e23f871e8b83 0x1cd228bc0890a2d)) (q (w 0x17b624e8419168a 0x223a2fbc2770f85 0x1672307c7b50e2a 0x8544ce464d8086) (w 0x2b342f88a228ca3 0xef619c83bc8be3 0xa942ca83f70aa5 0x196e43386a7056e))) (q (q (w 0x2c6414f82b30b49 0x2c24596466382da 0x84c33189d30c26 0x29d2331c5d50b6a) (w 0xebc3d846c78312 0x484046811e8de7 0x1c4e09f815a811b 0x181233dc67b0d71)) (q (w 0x99c02947278ba2 0x1da63fe87ce8eb3 0x89c0ce80d50e4e 0xaa4105422780da) (w 0x89c1338a370417 0x1fb41ab87e4844f 0x1c9e3f387f10fde 0x1cc23c0c8ed102d)))) (q (q (q (w 0x5a23c8c73f1476 0x98c4a682670416 0xbfc58e420b844e 0x98e487880c844f) (w 0xf9a105c7590415 0x82c0b4426787fa 0xc14133857a8417 0x1d662ba873684cf)) (q (w 0x1be444d8143141d 0xf6c40a479b82ee 0x1b4636886d687b7 0x1f1e0bb80911135) (w 0x25ca3fbc9d30e6d 0x1d0439e88eb1586 0x200e54188968ff7 0x280a421c477090d))) (q (q (w 0xa0c1118557138a 0x155e2c28a628447 0x212e4a081bd14e5 0x21be16d82dd0745) (w 0xde61d183790741 0x2caa447c12702b9 0xa7c451c8a30a6a 0x17242ff88db118e)) (q (w 0x22be23b8897026e 0x224e4e988930cc1 0x26d2460c07d0741 0x82c13648d189ce) (w 0xf7c07d842c8417 0xd641d140fb8626 0x12ca475c081062a 0x82c13448ed886e))))) (q (q (q (w 0x243e32c8abc8417 0x25922e1c0f50b85 0x142ed49118502 0x1aee2f786ba8bb7) (w 0x14a423c2eb108d 0x17bc4d4491983aa 0x25365a489ae9283 0x2c24adc5ef1515)) (q (w 0xbb44ac40b1816a 0x6d60da8aa685db 0x273a2f2c1930bc9 0xb5c51649598bde) (w 0x17b620585ec92bb 0x1412201c2d70805 0x2b9c32b450595ce 0x25962af80568caf))) (q (q (w 0xbb2177c2ef108d 0x11dc35042e985d2 0x1a8617a841a85db 0x211e40b88cb156d) (w 0x24924bac2770e51 0xcd44684993878e 0x234628f89e0866b 0x205c40d87810cf5)) (w 0x10e423b86f48cf7 0x21cc4b7096a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(15,161635054706711),(22,70730204160208885702017159),(23,14362787926),(26,9187523502580377649304),(29,50780788066544879878111366),(41,11745411211),(43,1117019163707097185),(53,995390085313699978),(61,1040445877024596103),(68,363),(69,7785504828),(70,65288783350142316842197135),(74,16643981345),(83,916177787583101432530488442964),(85,8117414157133615882380),(88,70730278001249820706267283),(97,64383048328715367900954771),(104,409860003831472150),(105,121508719665298),(111,117659959230487),(119,118477903405421912725274630),(125,8966158069548157690003),(129,117659959230615),(130,8412557571359201657000),(134,335),(136,571997215002192502084613578894),(139,599232500292500697545736077446),(141,1089987120515678387),(150,34458075482583139919085586),(156,1338782645162543749576811622776838),(158,129205167054990),(163,43985767317518),(164,5030639288877022623496438497558675),(165,119859250954395),(166,1040445325121503367),(169,486447589735653418),(170,66496823744058005826723980),(171,1585320401255989280),(172,1035945575462789254),(180,174),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(186,1288046537603203086),(191,10551974489564368805902),(193,7600761203479599087704),(195,1245217),(197,50780640492592290201698438),(199,80273610948643),(204,873790146729820294),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,14362820694),(209,8412566580757211185309),(210,873793445264703622),(211,873797843311214726),(218,8412526041763293757582),(221,161635054706694),(223,12765628834200420999194),(225,8929264587446643253417),(230,8523413684433464967302),(231,8486326530506415587462),(232,1035927981128999046),(233,1035927981531652230),(236,9150675058678522634447),(238,104576326629737570555781146),(241,163831125205002),(242,1012729857055509386751004598306),(250,1053944578930204810),(251,1053944579064422538),(253,544750745893543643508466991252),(254,7018293144695921571928420030791706),(261,102816686727334),(265,30225580726326077035724806),(268,11289668611578937106450),(269,203417369329699),(270,856727655831627959765636988954),(271,6899906541816393212043),(273,9187573047676252905653),(275,103367400792108542871592982),(277,1089971177462849682),(278,1103514962096447634),(292,859166961513258265664530341919),(305,916146359274931756155043266610),(307,9187568539678109270162),(311,571983612963129055019895357466),(316,11745214503),(322,65288746528717261354746001),(327,157783878467616),(329,114363102224523),(338,7248511035),(348,1414162722278776874),(349,1414162721943052317),(361,4243233072146943696927),(370,14499591248083033849922),(372,1035949424760234190),(374,8522877700546362990652),(375,118210990121095),(379,57496048109911269118111202800784588822),(380,4549806655356813774617112663118893514687528970),(386,1089990971155439762),(387,544759813907237043329574289551),(388,827042477460455760500823244872),(390,16616688734915927710245041187701604370),(391,8929264583050610270409),(397,65894353330339971014918343),(398,1035941177416278150),(399,9187568546273367056551),(407,127243279833567804797796360),(409,8412710711340798935190),(410,15637995687),(413,123314123386405015691821122),(414,222109201014823),(415,15638143161),(416,65289669010057027776749704),(425,12175256455500821782538),(426,12175328513094859710474),(427,111829881547431942942285874),(429,1058459725644292241),(432,104580717400684026562592794),(435,1053955576194228362),(436,1053962173263995018),(437,1053962173398212746),(439,436899196801646618),(442,3948067152569081397327),(443,1630361895557636173),(444,113813212414094),(449,15052993570294656000066),(454,4026990624),(455,1504246261309063238),(456,1504246261309063182),(457,1504246261309030414),(458,1504245711217672206),(459,968382784086392978),(460,8929264564356160307254),(461,13960339651),(474,247617025176164644919093821506),(478,119311039037584),(480,2028466291749516060052333485178886),(486,12470404365078758055954),(487,12470512451469814947858),(488,12470512453668838203410),(493,1876001),(496,1089990970954121427),(497,981902380739747986),(498,1089988771796639890),(499,1089990970819895442),(500,1089990970954113170),(513,2332724718724998253256490438705158),(515,53331682918429),(516,70730204160228680669446282),(521,8701861847966236941350088009269262),(522,1540279456911474758),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(540,106393515591103980252037152),(542,136349643120727),(544,123314123386405014953541657),(547,1058460275534078091),(552,9187568539678377894089),(556,9187505488733100589209),(557,119311374590104),(562,1558296054712647754),(563,1558296054712647706),(564,1558296054712582170),(565,1558295504352788506),(577,123314123386407213708361757),(579,29319845736439718850330655),(585,129361814882669232803545114),(586,63778184716348),(587,12618009843415447429145),(588,55616380669045303061651592),(589,48384350666774),(590,12618090910408166268998),(591,12765628834750780792858),(592,7674633752569162375303),(593,12322888959833724805134),(594,8296213655892576140887563882840074),(595,23879015370781403396653070),(596,8523422700980246069390),(599,7748470262960195641433),(600,1585320401323098192),(601,1585320401323098144),(602,1585320401323032608),(603,1585320401054597152),(606,194620672491619),(607,194621209362531),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(623,108211921663782136115421222),(625,113811735830663),(638,1621361843598311496),(642,9187568546275514810568),(643,136355079848104),(645,1117019716348870822),(646,2434136767347830231678982132613144),(651,58830449360938),(652,16242204843),(656,224856839266338),(670,13892706443),(681,13724918087124272185396),(683,927844335696650318),(685,134706416484532),(686,539796869009287016404792639519),(688,8671005660219421368459),(696,8486470663288824971398),(698,119853277749278),(711,4427691511731091570722),(713,4280081524298156048416),(715,1094496220117393614),(716,463919145969901590),(717,424),(718,14351864145614343323654),(719,8486466158039661658246),(720,14499438098204019736582),(721,14647012050793696149510),(722,213311967100962),(723,66528171884636),(724,14942159955973048975366),(725,15089733908562725388294),(726,224856839192610),(727,3449143),(728,3481969),(729,53332488618016),(730,3547451),(731,14630469665),(733,11745321099),(736,1441184320109928477),(737,824242854582894622),(739,3383583),(741,2547999),(742,11437373169657520111647),(743,3514655),(744,17594266599438),(745,1053928081825964123),(746,432),(747,3187015),(748,222108060123170),(749,8486488680436113793171),(750,162184676409378),(751,215511124467718),(753,3186987),(754,477436539572674570),(755,2435231450148756340742),(756,1117019715745136739),(757,3186995),(758,103371201177185291808202822),(759,14497276099),(760,4243016880121228558358),(762,9187568546273367064743),(763,1116994966062047287),(765,3547447),(766,3383611),(767,3416379),(768,1049465170840576134),(769,1117005969499996217),(770,80273610948638),(773,4464634540573118103584),(775,11806898094157930905656),(776,3547457),(777,30790016974870),(778,2028448957264014187361744988487686),(779,3219787),(780,827043686533867342118183862342),(781,14942313105852063088706),(782,15052993570294320398402),(783,34458149440711615975153682),(784,11807006207484203827232),(785,2068998919981883390543564107759622),(786,1035908187906162790),(787,3187019),(788,8929174493463661822102),(790,1661872248266997774),(792,3481935),(793,3514703),(795,481935193209561117),(796,3187027),(797,1932097572630552608),(798,810742502202245148),(800,3449175),(801,3514711),(804,3383643),(805,1292583126337929242),(806,117570803266390011985125382),(807,3514715),(808,517946396431958042),(809,2028478672963555933725056765018140),(811,9187568546275850387656),(813,13724918085474601885748),(814,36574286156395326617550880),(815,13355924648406880313355),(816,32989308665882),(817,16616688732438838041762871605100363782),(820,1040432681274695830),(821,7158124910807975280774),(822,3449191),(823,3481959),(825,981868288160776225),(826,1040449725315375251),(827,936862532081139847),(828,3416427),(829,8929278100439044980774),(830,3481963),(831,2974031),(832,1053922586415644778),(835,1121523865061097589),(836,14021218916007389134904),(837,103915594293390),(838,1657384043413250121),(840,977399328853983289),(841,1040455773166624934),(842,3449203),(843,297140974714950986839901093940),(845,10551929453568162258970),(847,1585320401054597151),(848,1540340479806816278),(849,396364600662482975),(850,122408203798455938494070850),(852,36272091640017462015500322),(853,66528171753532),(854,1121530463070650568),(855,85772107784223),(857,1121523865060548665),(858,13208332681418425622535),(859,7785513052),(860,420),(861,972895730300936330),(862,4243215057748501389391),(863,27506272499040244306853919),(865,10470162465),(867,65289410557456870878118033),(868,1053902241826144308),(872,13825605713),(881,981897974974726225),(883,74961924229789240857280646),(884,1504255607157899278),(887,56825306493165181198278796),(889,927843784329928762),(892,1277985),(895,13825064993),(896,199018785882154),(899,202317321011280),(903,66528238993512),(904,104580127140965141401460814),(905,56826413324833400558870668),(906,119857237147681),(909,7896044216647773003834),(914,1585320401323024416),(915,7505090787060779112545627602010162),(930,1855549574715605080),(931,10551929453568162258958),(933,819735405792378934),(935,837749804301860922),(937,66527366414392),(939,927821796849270862),(940,14630494238),(941,14315123807345938333762),(943,981864992377716826),(945,69823804979453883109982342),(948,878282200948195361),(950,126450683093025),(952,53330340937759),(954,282270278373146871828672757766),(956,1121523315305160857),(957,1121523315976560841),(958,544988887131815968),(959,12618090910408166268950),(960,1053968764360220768),(961,7674566196924947480715),(962,12322906976431257542726),(963,36573695806528027011538978),(964,8080547705428576125083),(965,517972787932512298),(966,32989308600346),(968,13577857593819712462878),(973,990894732291956769),(985,1117010367815032890),(995,78074721927201),(1002,1630361895557619791),(1007,11806956645352944926752),(1009,8634058125577939419334),(1019,52778705829910),(1021,8929278100439849910302),(1022,657601420891791393),(1024,931039112868096016611281748041),(1025,409860003831472142),(1040,1035926881885814886),(1045,1392782),(1051,1163307),(1052,12322888965331752706122),(1053,62871558931738411075223692),(1054,196819561537571),(1055,1026942225639678146),(1056,113813011112078),(1057,3579078225698459222047),(1058,2629919),(1059,113648177664763680334446688),(1060,136354877743200),(1061,70730573000523566361731244),(1062,14020579458185006104636),(1063,10551947470165694996502),(1064,65289927079803932852248712),(1065,1058459725644046478),(1066,932357836364963985),(1067,3449209),(1068,995409330659524750),(1069,837722313356206107),(1070,8412692696941886718105),(1071,13892706439),(1072,118761685377159),(1073,8486484160886587252763),(1074,63779392602162),(1075,413),(1076,11437499272096421175334),(1077,481935743771099215),(1078,66528238829624),(1079,13893132430),(1080,53332488683552),(1081,53332220182560),(1082,517972787932479526),(1083,66528238952536),(1084,11807033199946923212832),(1085,9150625517433353994438),(1086,972895730972352647),(1087,125908511481958),(1088,8412692695292820635790),(1089,8412692696942356586638),(1090,7181500496),(1091,8412670175645416308881),(1092,3547423),(1093,1058448728514674830),(1094,428),(1095,8117288054694178029595),(1096,129204092354590),(1097,55617339480852335115362330),(1098,113256207884318),(1099,10551947470165694996494),(1100,445884951620042758),(1101,1179681),(1102,4206308040108220506130),(1103,1396182408629731366),(1104,1711434386572664924),(1105,63145347798261896322271409214503411743),(1106,2629947),(1107,571997214079711165617330774162),(1108,1044962122311065775),(1109,1121523864993988761),(1110,1121523314097250473),(1111,284755528844340787814806577166),(1112,3514721),(1113,1040432130981970062),(1114,707150362641645626),(1115,2892123),(1116,116009685147786),(1117,80273610948704),(1118,30226244885683271100694562),(1119,1040449725382910154),(1120,936862535235526801),(1121,1040432131183337622),(1122,1117010367546597430),(1123,3416445),(1124,1121530462063755417),(1125,136351656443961),(1126,986407080079843475),(1127,6752183951195412414550),(1128,3948040124922123780125),(1129,14430003350),(1130,127005875363982),(1131,1040455773166362759),(1132,972895730905047175),(1133,3416411),(1134,968388282987126926),(1135,108203104070562660382826534),(1136,15503745190),(1137,1612355193964904486),(1138,127008760782983),(1139,1693419988063158328),(1140,1053905541636317214),(1141,8080642292017880490119),(1142,12987052816778924843040),(1143,113808983597131),(1144,1612398076126617698),(1145,981870487116439579),(1146,113812004266123),(1147,972895731307700371),(1148,118211795427475),(1149,15704367200),(1150,27808651527885493341773846),(1151,14631010397),(1152,14295900304),(1153,1504255607157866510),(1154,1035947225669755014),(1155,1657384043480326221),(1156,770203506942501000),(1157,113811198697502),(1158,208914390679612),(1159,1855536378696818720),(1160,100617461899411),(1161,66527433523256),(1162,113812742193233),(1163,102816082665614),(1164,101716571005067),(1165,1121529363693240532),(1166,10469769277),(1167,136347294523422),(1168,3416435),(1169,1117021357562339383),(1170,1666398390298755122),(1171,7600900817820719300686),(1172,136351656902713),(1173,208914994782300),(1174,199018786078794),(1175,173180866756668),(1176,702614322387607579),(1177,127008761045127),(1178,96218408665131),(1179,23576488605835282509545478),(1180,3959832618),(1181,7158178969948368552070),(1182,15704342561),(1183,837768498281513018),(1184,8486475169637500305608),(1185,11585073225236054728730),(1186,873794546387083410),(1187,6383294111765278867592),(1188,111612175433867),(1189,1040449725315760270),(1190,8560329705974532849870),(1191,8412710711340798976150),(1192,96217670467723),(1193,8412683685340961161351),(1194,56826413423925238221193362),(1195,98967590600734),(1196,69521389070625237620080840),(1197,8597218685024632193230),(1198,2028471242300489109506482273075206),(1199,119310837670039),(1200,136905573990569),(1201,10551929440923711389721),(1202,1035928528602734689),(1203,1040449725517127830),(1204,66528171720760),(1205,50583642456090),(1206,73146875099735434166681735),(1207,53332421525578),(1208,2028466290842674116885172300431366),(1209,416),(1210,100063678767134),(1211,1558298803491651610),(1212,114363102093451),(1213,262466865186225991416331452422),(1214,1612355193965133894),(1215,1657384043480358991),(1216,61057026490673648194666635),(1217,12987052816778052313120),(1218,53332220174368),(1219,31243321878943707634555287773012210295862385197087),(1220,8296332496021207130562548075782162),(1221,53332219789341),(1222,53332421574688),(1223,927841585306673206),(1224,13208386729564038815782),(1225,13651135613328006242354),(1226,100617059377294),(1227,846849518089030855946956030024),(1228,1053962164874338334),(1229,8523413693231168536710),(1233,9187514498132184047816),(1234,932356186828890247),(1235,127008760971335),(1237,579421832554398342737652990090),(1238,8929061902373466005673),(1240,1040455772629491847),(1241,128106460790951),(1242,128108541313191),(1243,119853277724705),(1244,16617114724944771795730637837180223498),(1245,1121530461929537689),(1246,11437373169657520209951),(1247,73752592536779443454320793),(1248,1040450275608510671),(1249,4464639046922329931810),(1251,12507189738243388162054),(1252,1058459725174284427),(1253,12175256455500821782571),(1254,12214255649),(1256,1040449725516660871),(1257,17594266632214),(1258,7674534665130150518817),(1259,1035941169831927838),(1260,14362001441),(1261,995415378779332754),(1262,1504253408134668358),(1263,114363101986891),(1265,63779392733266),(1266,9150566928848098377817),(1267,136903694131257),(1268,827014676003959742973000204302),(1269,7181451306),(1270,319503),(1271,972895730301067417),(1272,517946946456313882),(1273,8929206035155875692742),(1274,30226724537062932370325538),(1275,1121523315976626377),(1276,63140763971218915807341201539184787522),(1277,7785504860),(1278,347),(1279,940871003552695536950345957410),(1280,136128068501605072126751667825461470355474),(1283,202317119479885),(1284,118761684885527),(1285,11409866894),(1286,8412710713539151020189),(1287,66496823744058005491163275),(1288,936862535235281035),(1289,1094493471136735379),(1290,8929061901822569136274),(1291,12618090908207934595091),(1292,9187505488733838868674),(1293,36574027906474746008993826),(1294,968375087236817043),(1295,4206317070949995151394),(1297,175925820325920),(1298,12986944727088460570656),(1299,224308023345251),(1300,450391852064268298),(1301,8707705472140105195665),(1303,62871780292669494613074056),(1304,123615100291544634567647238),(1305,134706416484541),(1306,175929981050912),(1308,1711543786435682336),(1309,1657383493724545103),(1310,1441184319908610073),(1311,113809252556943),(1312,262473514573395310948597170186),(1313,9150404814659709632569),(1314,6899893027717365506078),(1315,932356186829086859),(1316,120408737923126),(1317,262466865186225991416331493382),(1318,409871001766641678),(1319,11745288327),(1320,8117409665079062012051),(1321,113811198886033),(1322,16241279009),(1323,127005338452137),(1324,544988887400505424),(1325,96218677100583),(1326,73450730012249808406995078),(1327,968374537145409671),(1328,15704367134),(1330,56826413423925238221193367),(1331,8486321992267675230262),(1332,2028466291749516073564784185065478),(1333,788210208870621214),(1334,1044962120163614886),(1335,1121530463070388391),(1336,8117553800061904306330),(1339,1896078671618916402),(1340,4624936622303477235056755025805448),(1341,37887480772761607317813633261193232520),(1342,1441218405239021600),(1343,599232500292505204447992463560),(1344,1121523315976298665),(1346,936862535235289233),(1347,17044175241230),(1348,127005942538415),(1350,75264561531072522774569140),(1351,15771516958),(1352,9150625516330419536014),(1353,8634058125027780444298),(1355,134706416558269),(1356,9187568546825404866761),(1357,28723388447),(1358,3948040131520535953440),(1359,9187577528183787217063),(1360,932341339932188702),(1361,381),(1362,1117021365884239977),(1364,15975272211790069809183),(1365,13355924648408021327914),(1366,968375087236792473),(1367,13651113095330339184727),(1368,9150625516330956480680),(1369,1026919682631073959),(1370,123313975794438577060413468),(1371,1693419988130259000),(1372,1012654900665982928595003260938),(1374,1585320401054588960),(1375,102816082436235),(1376,127005875363979),(1378,968375087236792467),(1379,1040432681274720431),(1380,8671005660219421614219),(1381,7626485627525405692322358319546402),(1382,11437499272096421175318),(1383,129204361732238),(1384,1053941280395296874),(1385,1026919682631098536),(1386,828762948898177171),(1387,981870484633411611),(1388,8486484121854260568154),(1389,981897975645864011),(1390,8634058125027579117706),(1391,1040455772025577647),(1392,4237642502640841575404974045994401460189036578),(1393,7932973744041330139274),(1394,539805937133561809179447034001),(1396,517964540790104090),(1398,14942313113000029519938),(1399,15827824379233628250182),(1400,15052993577442286829634),(1401,6863017558368784269427),(1402,123314898185690955624579138),(1404,3763586179589405425670),(1405,12765664862997775466522),(1406,1914089222441812010),(1407,113811198918795),(1408,129206509232267),(1409,36574027870448697769099298),(1410,113811198886023),(1412,117570471193471488694116358),(1413,9150638968851158327395),(1415,9187505471138766872729),(1416,11745411087),(1417,1117012562409168989),(1418,12765664863547799822362),(1419,11745443879),(1420,117570471175457090184601610),(1421,29319808793396580555415574),(1424,119856431898717),(1425,11806753962473153822752),(1426,8195009592078595304595242908794914),(1427,11437526309087280939039),(1428,819734302857355287),(1431,14955417426364607916704153666395979791),(1433,517946396499173398),(1434,1932092074401251350),(1435,12618550336945597931607),(1436,343),(1437,199018785882147),(1438,7158165463545855164550),(1439,1237127),(1440,206716307021912),(1441,7674768860558251925640),(1442,8043744286519219970071),(1445,720655664368648273),(1446,30226724577590381214408738),(1447,6863008500583537827867),(1448,66498483964537087903039633),(1449,66196547657538609962229900),(1450,55617266144289887205113992),(1452,13208332681419566997542),(1454,851283145185796126),(1455,128656685768782),(1459,111829881506892948957519927),(1461,1053962166686457949),(1463,1094492919300546707),(1466,981883686357368922),(1469,14020579451587936239676),(1471,66800715464475091397607563),(1472,12322888965331752706062),(1473,8117553796212875042955),(1476,1040450275608486038),(1477,8043618171433854951451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x592233c3bf08cd 0x12e0a7814b0096 0x1ec20a5c1fb02bd 0x7ee39887e7026e) (w 0x142a0dfc137037d 0x1440a741db83b6 0x26764f4879c80a3 0x54a4cfc7590b65)) (q (w 0x20143f4881911f6 0x26a659085b29343 0x20720a3c34b028d 0x25d43a14847908e) (w 0x17de2fb8792935f 0x271639e8ab70e85 0x20444e7c2771445 0x144433f839093c3))) (q (q (w 0x27a607984988cff 0x1cda501c85d10a1 0x1b40bf4a05933e 0x28b607980bc9443) (w 0x1c2e15b82bf0e15 0x1f9a025c04b02bd 0xbfc20a4a3788ee 0x14fc10688c294c7)) (q (w 0x29ce29784b9098e 0x29d63d280eb0e79 0x2bc2200c4011345 0x268e25984b70756) (w 0xa7c14e80450bc9 0x16b457a89129507 0x231c4868485095a 0x22c4b985510a9e)))) (q (q (q (w 0x1ce4391872d0e7e 0x2a2c44882029517 0x9c414681d50e86 0x26bc5454891852a) (w 0x166439e88ad0e86 0x170c4af8733085e 0x12644f4812501aa 0x2c39b80371122)) (q (w 0x1cc40bb86f9017e 0x26bc3a9449980fa 0x70422c873d0e86 0x244104842f06fe) (w 0x126409289950132 0x1cbc39d8a45017e 0x22442c486f9006e 0x22460bb87370562))) (q (q (w 0x1d430282cd0931 0x57a24cc58900f2 0x4fc05f81d514f2 0x1cbc39d8a450412) (w 0x224424c80370132 0x56a24cc1770df2 0x7bc02f82af0482 0x2a8c48642418286)) (q (w 0x1cd44f4c47f1123 0x162439f82bf0b16 0x6ac24c42bf8e06 0x2fc3894499830e) (w 0x255c52280650e27 0x247c4fd495796ba 0x2b9420282510516 0x1cfc09f8a51044a))))) (q (q (q (q (w 0x162c3ac85850e82 0x20fc0af44058192 0x293c103811d055a 0x181403c80330942) (w 0x1624397873b080a 0x61c4ab82410192 0x126415f8b5d02ee 0x1e401989468483)) (q (w 0x2dbc2b9854080f3 0x13140a48a130452 0x284c11483df01f6 0xafe48581688293) (w 0xe42202c9fd093d 0x12ec4be44998696 0x91c08e44a185fe 0x2b5c5c545738246))) (q (q (w 0x104e2e784128e77 0x1d0603780710781 0x1e72485c2750de9 0x12844054947969e) (w 0x1fd6408880d0fea 0x120a4abcb1702d1 0x120e25a869f086a 0x1ef24fec00514b9)) (q (w 0x1e9a509c7bf0976 0x10dc4394a4594ce 0xa8649782a0949f 0x291a497c6330729) (w 0x11dc52c4a5d86ca 0x299e09b846a94b3 0x138c0b44a79878e 0x20643c0892c9517)))) (q (q (q (w 0x209c55787f8952b 0x1fe626984cd100e 0x264e36a89930dc1 0x21165118845109d) (w 0x19da4b6c00512d9 0xa045aa46778046 0x2a8e45981688503 0x5a2553ca4702d1)) (q (w 0xa4c02e4aaf80fa 0x1dc4bc835d00c2 0x16cc29482a480bb 0xa4e196858e80c3) (w 0x2a424bcc8f502d1 0x13aa472c8e50392 0x159457041db83b6 0x3d44b6456584fa))) (q (q (w 0x12c429285a69577 0x16b2258c8670cb2 0x2c9211bc595046e 0x8dc28f8a1b0462) (w 0x159c27d8af115da 0x1c34382871910ee 0x1a9c34e84810a8a 0x8c635c869510ce)) (q (w 0x1a9c11884430ac9 0x1c1438c88670d06 0x8c624085450e1a 0x22a11bc9690e41) (w 0x1a5405384bd0a42 0x219c34e8ab70d72 0x2bb43ad86650c72 0x8dc21b844315e2)))))) (q (q (q (q (q (w 0x11dc24084850462 0x151438687050e32 0x2c92053c7170e42 0x15a455b8a1b0466) (w 0x148c30d85650a8a 0x169c34186a70d2a 0x1c6443386b90d56 0x15144fd870d0e0a)) (q (w 0x10fc22188670d3a 0x8c605387170e42 0x8c443384b10e89 0x1c842a28717014e) (w 0x21fc1bc82f2814f 0x22dc23242318626 0x8de4af80348467 0x64c0cb8aab0ed5))) (q (q (w 0x206420287e886f3 0x12f634c865a8963 0x144c49c85ad0a66 0x166c33e851f0572) (w 0xadc04585d50b6a 0x12f62d684bc8573 0x288c330816704b9 0x17ec3088273041e)) (q (w 0x122a0b3c2b70baa 0x250c1d982bb026e 0x12f432a861d042a 0xadc2ea85b50b5a) (w 0xaee0b382a506e6 0x10543f981d90341 0x18cc2878531071e 0x106220ac52f0c86)))) (q (q (q (w 0xf342d483930032 0x24b422f80a506a6 0x13dc41884150a7e 0x1dcc30e8327065a) (w 0x190c31988290fc2 0x24842cd867d111a 0xadc04583f712e6 0x1f0c0f0851f054a)) (q (w 0x163a193c63f0c56 0xc9c17183770976 0xa942cd867d0a56 0x1f0c28f84bd0b5a) (w 0xb8e41487730bb2 0xb8c44282bb0e85 0x14bc10a89430992 0x1f843b982b9097a))) (q (q (w 0xfdc2ea85b51052 0x147c15282b70116 0x1d0a15cc7c3106a 0x59e3e182b902ce) (w 0xae60c981970a25 0x149c2948b030cb9 0x11cc1d5861c8577 0x2894220887110e6)) (q (w 0x11aa171c88d1162 0x193c09889d30142 0x8c4454327911a 0x9d41c644158052) (w 0x143e28f81528917 0xe3413882770731 0xe663e082b70f1e 0x942203c3af080d))))) (q (q (q (q (w 0xa2413545238516 0xf2407182f68a4b 0xebc208839285ef 0x16c56e4393930a) (w 0x16c54945338746 0x16ca0acc1590b3e 0x186e52a858f88ee 0x148404582390719)) (q (w 0xcb457882398b5a 0x1f743b78833110a 0x29542d98873104e 0x186e30d880f0b0e) (w 0x1df2310ca550c41 0x7144b24655886e 0x1b7a32dca8904da 0x1e3c1d787f11182))) (q (q (w 0x71c4b2465d874a 0xe6425e470d838a 0x16243d482730f82 0x20bc41981c70c42) (w 0x6dc0ef84e10a2a 0xe7c10482070686 0x1fc436f82f500fa 0xebc294852b0cba)) (q (w 0x29543c788270ede 0x219c30386b90cda 0x186c1d2859b0cfa 0x43608687848733) (w 0x1f7a1ccc3991035 0x9c41c6461b856e 0xe3414b86128c43 0x16041cc465d93a6)))) (q (q (q (w 0x160e2c183988b03 0x2b1a36fc5450115 0xb3c2b44717841a 0x1c8620a81688e33) (w 0x21923a2c4bb0fa9 0x85435589f108c2 0xd421e476f8a8a 0x28c29f443d885e)) (q (w 0x11cc23a875a8f1f 0x1ea62c2839888eb 0x1b823e0c2130539 0x1f7610386e180fa) (w 0x51e41a81471021 0x204441a867d0e89 0x1fcc2c585890b36 0x16141cc88310fba))) (q (q (w 0x51c1d7881c8b0b 0x16242c587f300da 0x1f864fe8398828f 0x29420a3c6e1028d) (w 0xb04062815b00d6 0x5dc36181af027e 0x13ec167891280d7 0x1b86120889a89f7)) (q (w 0x1fc61e3854513c5 0x203e09b82b7053d 0x206e09a834d08d5 0x2a0a17bc13105ed) (w 0x2602413c21504e6 0x5ec468482f80ea 0xd8c5068b8282f7 0x15062a083989067))))))) (q (q (q (q (q (q (w 0x156a261c4c30731 0x14bc264455b8a5e 0x8ae297822a8993 0xe621f3c52f07cd) (w 0xf641cc43d587aa 0xf8629783e087b3 0xfa21f2c52f07c9 0xf7c1cc43e98a5e)) (q (w 0x1636297858c87bf 0xe622aac5550731 0x14bc26342298452 0x21fe297891a898f) (w 0xc3a45bc52f13e5 0x14bc54c430f8a5e 0x114629784509183 0x1412468c52f1429))) (q (q (w 0x14bc51945058a5e 0x26062978a969237 0x14622fac52f0be9 0x14bc18f45198a5e) (w 0x27ce2978a8c863f 0x26b20ecc52f03b1 0x14bc31449ad8a5e 0x45e29781168c53)) (q (w 0xe620e1c52f0385 0x14bc32b45978b2e 0x27f62978a7e8caf 0x99a10ec52f0439) (w 0x14bc39342678a5e 0xc1629783048e4f 0x1fea33dc52f0cf5 0x88c1cc47fb8a5e)))) (q (q (q (w 0x3ee07d83988447 0x1fe20a4c1490731 0x14bc4b643998a5e 0x25b62978aba8ff3) (w 0x46a116c52f0459 0x12ec555411b8a5e 0x101623f84048a5f 0x285621383d710fd)) (q (w 0x2bf250dc42f0af9 0x1fbc519c59b0976 0x2b642894a518fda 0x144e2cd867d02a6) (w 0x295640284371021 0x29fe06a88c31689 0x1c7638f88750e39 0x2a363df88750f79))) (q (q (w 0x582549c8670d05 0x2642055c0ab029e 0x1b448a499189ea 0x1edc4c287b0922b) (w 0x2a660388174952f 0x1c2421781851315 0x2ce43bf498b8f3e 0x2ade0218afa8eff)) (q (w 0x11d42ce813502e2 0x3a443988710646 0x193c2e7877f01c6 0x6043cf4abb911a) (w 0x1ca43cf842f131a 0x27d2561c58b0f3a 0x15b42b3827d0a8e 0x1eac3ca87490f42))))) (q (q (q (q (w 0x1964217869f0d3a 0x14ac3cf872910ce 0x10bc43386590d3e 0x26a295c7290f3e) (w 0x1b42e8454780be 0x1734434872a8adb 0x7a60f48afe8d3f 0x182a56bc8cb1645)) (q (w 0x7c12d460b84ee 0x3c3b4401f84ba 0x4c50147698012 0x2b661d288729407) (w 0x2b863cf842f139a 0x14c44b182990115 0xd0c49685150e52 0x265c3a5814108de))) (q (q (w 0x2b8428f84db00f6 0x1e9c44686430b9e 0x1b2c4b986790b0e 0x12041d9875b0bae) (w 0x1e543d0887306e6 0x11643758a19005e 0xfe42c587931066 0x262c3cb87a305e6)) (q (w 0x10bc3cf887108e2 0xd4a28ac387139a 0x2914519851103c2 0x162c3c985150f4a) (w 0x161c3d3851f08ba 0x1d6c31389730cf2 0x21c41b984810766 0xe1c21789cd10e6)))) (q (q (q (w 0xd4e3ca87a10f3e 0x291451989cb0a21 0x189c28f87a70f4a 0x1e84190877b0eb6) (w 0x13243d387990f2a 0xdcc3cc858706a6 0x12044b9867910e6 0x1e7c4c6879d10e2)) (q (w 0x21cc1d789cd085e 0xd4e3cf842f139a 0xf0e1e183f713c5 0xcae19582fb09b9) (w 0x14aa28ac3c7132d 0x27344c2435386a6 0x5040a2874a8a63 0x14c621785308c4f))) (q (q (w 0x1e641ac88550d95 0x1e7c1a987770a62 0x1d6c3268afa8a63 0x4dc191802101c6) (w 0x17b43bf880308e6 0x190446d85310f3a 0x21c435c897310e6 0x1d243d0842f005e)) (q (w 0xdb43cf89cd0f2a 0x2b0c3c9872906a6 0x14dc28b87a68043 0x1e64151846b10a6) (w 0x1bc02080430d96 0x25cc46d85ff026e 0xa8e4e6880300da 0xa8c2d582e3126d)))))) (q (q (q (q (q (w 0x200c06880d901ae 0x27343ca87490f42 0x1e4c39483530f3e 0x8422a86eb1586) (w 0x1e641ac88548043 0x1e7436589cd130a 0xd4c3cf842f0042 0xf82010c52b0eee)) (q (w 0x26143cf40d987f2 0x25c2151c9cd0f32 0x242c2f842e3886a 0x2c4c40e43538ce6) (w 0x14ae59a888c87f3 0x2192298c34b1021 0xf1c4f88ae90b22 0x147c5194537842a))) (q (q (w 0x193615b838c8b23 0x2592339c5871049 0x9dc32a46eb89c6 0x1dde07e87f88cab) (w 0x27d42d9479580ae 0x214e27180568ff3 0x147c11c868d15e1 0x20543e887650996)) (q (w 0x18423b88090ce6 0x1a0c1ed87bb102a 0x6c40d6882110ce 0x15e452146738366) (w 0x17542fd825b04e2 0x6cc0d881ad09b2 0x135426b84eb036e 0x22a43d182150f46)))) (q (q (q (w 0x1eec26b84d502d2 0x160c40441ad8ce6 0xadc40a889108ee 0x20920d8c1ad0f76) (w 0x6b60d681b10b02 0x205423b858b1011 0x16240d641b1835a 0xfd411d89f4835b)) (q (w 0x27ec44888710b66 0x1d9426581ad104a 0xf6c0d888150fa2 0x6c63fe88ba835b) (w 0xfa20d9c89b00ee 0x22121edc7a90b16 0x221c1fe857d09e6 0x10bc17a8a11074a))) (q (q (w 0x1ae432084170836 0xefc16f85610e7e 0xa2436281ad0e66 0x35439b89650e86) (w 0x4021f4c5c301ea 0x2d41f481019516 0x40605a810087d3 0xfa405a8aa111a9)) (q (w 0x8cc25a43e982d2 0x5a44a48a468467 0x181421186c500ee 0x2d41f4841f11b2) (w 0x1dc443839c87d3 0x22e40cd8202873b 0x236405a82df00fe 0x132e1d18169083e))))) (q (q (q (q (w 0x135642781370c95 0x236416f89490cd5 0x132c0b480b5083e 0x66c101808289af) (w 0xb7c26b80551172 0x132c20f88d9016a 0x135e33581688107 0x2d420f88d905be)) (q (w 0x136604180b5147e 0x20c03b82651415 0x132c26c805b09b2 0x205c27a867a84cb) (w 0x26d42be8057103a 0x23645058aa3036e 0xee41ea83fd083e 0x99416f83a1110e))) (q (q (w 0x16c1b2808300ee 0x99459e81ad0996 0x2d416f841f11b2 0x15b433540838202) (w 0x35404180f502d2 0x20e1f480b505be 0x6040c380f51175 0x20e1f480b50106)) (q (w 0x406027805902b9 0x99640284d50f6d 0x5a4041805b15fd 0xe7202dc083154e) (w 0x70c5584083835a 0xe760c48a0e8387 0xf6c0d083bf0a55 0x108c05a82f501aa)))) (q (q (q (w 0xa4582405b80b6 0x2d459f810687b7 0x2c8425a43e980b6 0xd0c11943fd8dae) (w 0xac33b83a3074a 0x221c542402b8046 0xf5421180b505be 0x52119c1ad07d2)) (q (w 0x8cc0b480b500fe 0x52265c3e901ee 0x3dc26583a306ca 0x8cc1f48423016a) (w 0xd9623b802a8467 0x8cc07f83db02d1 0xaa119c0b500b6 0xae39b87350aea))) (q (q (w 0x16c07f890110f9 0x108c11988b7016a 0xe821edc3e9083e 0x22dc48084cb8ada) (w 0x181452e816889ab 0xf6c07b889b09aa 0x108c11980b501aa 0x1d3a1edc3e9083e)) (q (w 0x1d7c23b88fd0b12 0x35407b86051176 0x13561f480b5077e 0x3541b2872104c9) (w 0x10541a987b486cb 0xd943ce880502d2 0x8cc1df80d50056 0x3fc01183a30686)))))))) (q (q (q (q (q (q (q (w 0x108c05a805b09aa 0x3dc0d8402b87d2 0xaa1a9c1870467 0x61c05a83e90466) (w 0x108c1ed89c90056 0x5ca015c58707d2 0x8c30288bb0ffa 0xe8c05a80d500da)) (q (w 0xfa4211888d0b9e 0x11b41f48423154e 0xd962ba89fa8467 0x1814011c02315b9) (w 0xfa41198423016a 0xd0c1d143db8056 0x108c1df857508ca 0x223432787350e6e))) (q (q (w 0xf6c29e83e90466 0x105639d89d287b7 0xa447a876303a5 0x74c37c841483a7) (w 0x1dc1d18059073a 0xa407f87e31202 0xf6c02d80d50d76 0xbc401584c9016a)) (q (w 0x108c45b83fb07fe 0xa611983e9083e 0x1fc02cc5330409 0xa4119842302d2) (w 0x29da0e9c02b07d2 0x1d3c25d86b9042a 0x26943a586810c4a 0x2d41df81d306d2)))) (q (q (q (w 0x107c21188b705e2 0xfa401486930466 0xa602d802b0992 0x3542e8806d0745) (w 0x22dc178836907b6 0x8cc1f4841f0846 0xfa405a83530056 0x132a014c02912f2)) (q (w 0x26a413241d381aa 0x221c1df8a470686 0x6b41ea82df074a 0x3544bc81d302d2) (w 0x108c01483db0466 0x20ec17941d387d2 0x1dc041835d009e 0x5dc44d81ad110e))) (q (q (w 0xb7c00180ff03a6 0xf54211805b016a 0x52014c3e90052 0x8cc21180b50046) (w 0x8e1f480290056 0x8c0b4807d15b9 0x108c01582330052 0x1f400a402387d2)) (q (w 0xf8c1f285828053 0x13e58281688057 0x220202dc2151249 0x1de0d68421089e) (w 0x20e2c084c50a81 0x58205ac3e70b2d 0xbca031c06316fe 0x6b442e41d3835a))))) (q (q (q (q (w 0x8ce0d6894e840b 0x21ea132c1ad114d 0x6b444042df835a 0x460d6801085e7) (w 0x1a006c1ad0019 0x6b450c4007835a 0xd760d6883e86a7 0x11621b4c1ad1419)) (q (w 0x6b44a943db835a 0xf960d684a887c7 0x4121f4c1ad1105 0x6b41994105835a) (w 0x10560d68ad28667 0x29ea20fc1ad161d 0x6b40da4421835a 0x68e0d681a2836b))) (q (q (w 0x212a211c1ad110d 0x6b45594459835a 0x4460d6811088db 0x280a254c1ad1065) (w 0x271c1e841ad835a 0x166429583ed014a 0x274c01f807105fe 0x232c4de40a58ba2)) (q (w 0xe341fb86a887a3 0x24121f6c08b1122 0x8c5c443f7883a 0x13561a984cb9382) (w 0x13661b4814102bd 0x1cb416b82d514cd 0x22fa16bc88d0c9e 0x5ca275c4cb06ba)))) (q (q (q (w 0x2c422a0c8891622 0x22449645c3838e 0x22616c82d50fb2 0x2242c382d70f95) (w 0x162404442d58f5a 0x107418d408985aa 0x1bc09a817085ab 0x22406b8ab885af)) (q (w 0x1ea42c484c881af 0xbd41df842885b3 0x74a18dc4dd0a7e 0x1b426b44298ab2) (w 0x10b418587e08c97 0xf5c061430b87be 0x12441fd83328187 0x19ce00987688cd7))) (q (q (w 0x1fe233bc98d0f3d 0xba33dc089059a 0x1aa617a83130d46 0xf920f9c1f302d1) (w 0x74311472181aa 0x14ac21a803f0262 0xf1c3bf85d113a6 0x13e440046238112)) (q (w 0xfc4ee861489f3 0x25c4526846508d6 0x2241e3843b0866 0x65c5ac87668c2b) (w 0xc94086472d8322 0x12ae04484ab08ea 0x2bca399c0891371 0x172c0b7473b95aa)))))) (q (q (q (q (q (w 0x10244a545cb84ba 0x132c22a81d88813 0x1bbe03386ee8ec7 0xe2e24d838b10e5) (w 0x98419e81b90b51 0xcf604480eb137a 0x9d406d817d0be1 0x17c6079842682fb)) (q (w 0x168a352c0890d49 0x22400045a38112 0x16a604485a88003 0x12922d5c0890b55) (w 0x2243ad44a58112 0x1876044861c8eb7 0x1672172c08905c9 0x2242d0459d8112))) (q (q (w 0x1d9604489888b43 0x1a5a3bfc08913f1 0x2244ff46978112 0x1eb604489868f47) (w 0x270a329c0890ca5 0x22451847bb8112 0x179e04485e68f97 0x2bb23e8c0891595)) (q (w 0x22457847d98112 0xbe604482f88fc7 0x84a3fcc0891631 0x22458442138112) (w 0x1dd604487748ffb 0x4e2400c089165d 0x22422041398112 0x1e1e04487868883)))) (q (q (q (w 0x198a186c0890619 0x2241da46638112 0x1436044850c876b 0xe0a19dc0890675) (w 0x22449b43838112 0x205604489f49013 0x120a410c0891345 0x2242b244838112)) (q (w 0xaee04482ba8acb 0x1f02412c0891699 0x22423a47c18112 0x20ce04488bc88eb) (w 0x29241dc0891575 0x2d44ed40898112 0x2d6357855c814b 0x259a035c00b00d5))) (q (q (w 0x1eda2aec4cb060a 0x1abe39b87f71262 0x1e323fbc5bb02d1 0x1c7454686c50252) (w 0xbd40ef8053036e 0xd8c5238ac115fe 0x1c2c0b485830b0e 0xd8c001859e8e3b)) (q (w 0x100402b86ae907f 0xf4c237833301aa 0x74c1b18003107e 0x21544208ac1001e) (w 0x1be429e871d02d2 0x1b5a199c3630fee 0xf4c211850500ae 0x18a40e3883f07ee))))) (q (q (q (q (w 0x21041cf84a90046 0x3c001807f148e 0x5a4199858306c6 0x1fc4a843338b16) (w 0x5dc2d98ad687ef 0x12a4237809108e2 0xe9442083d31202 0x17d40eb804d073e)) (q (w 0x18440e881ab03aa 0xc10380530baa 0x23d41fb8583001e 0xccc03f83631296) (w 0x1754308887883af 0x108c44d8a8d056e 0x7540d585f503ae 0x161c02981b703a2))) (q (q (w 0xbd400780030b06 0x252c47a839f148e 0x6ae199807f06c6 0x1e4c384817b0f3d) (w 0xac237417b8f4e 0xe7c005890110b2 0x16ec0d5836300fe 0x7461ae8a708057)) (q (w 0x5dc01d8b530df1 0x37c21e849a8077 0x3c1b480cf073a 0x23c08f40cf805e) (w 0x41c0c580cd0242 0x33c385838d04e2 0x210421181d10076 0x26cc2c5839f05ea)))) (q (q (q (w 0x9940e08a470666 0x6ac2cf800b00a6 0x16ec103804d0006 0xee007807f06c6) (w 0xaa026c0eb0a55 0x273c41a402b8076 0x5a201dc7a70f7e 0xa24544402b8056)) (q (w 0x3362e3890e811f 0x2aaa040c08107c5 0x7c40b440cf8bce 0x48609e8168820f) (w 0x5a209ec1c502d1 0x277419d418b83de 0xc8c1b9895c8357 0x15ac29a825c838b))) (q (q (w 0x3340b941d184ee 0x2ce420b40cd8716 0x75e104816883ab 0x89c17f8a171001) (w 0x81e1a7865e83df 0x82614e8045053d 0x996330825713a5 0x169214ec3e50341)) (q (w 0x36405e43338b3a 0xdce0c0872a86c7 0x47a1c5c9f11399 0x7c40e643e38512) (w 0x1006287875687ef 0x1a043af81ff10de 0x16042c181cd09e2 0x66c16d819f03be))))))) (q (q (q (q (q (q (w 0x12a6075872e887b 0x35425488d30341 0x85435c85af04c2 0xb6c27881b70e9e) (w 0x5a2254c19f0336 0x12a43cb850f95be 0x12a60cd82db033e 0x10f456f858103ed)) (q (w 0x66c16d819f0952 0x10f616d850e83ef 0xb7a254c19f0336 0x7da173c2db05ce) (w 0x2b74200456b8b16 0x734278868103fe 0xb6c0cf81df07ee 0x1d7c25481f70336))) (q (q (w 0x35411341cd8ad6 0x66c014886e83ef 0xa60cd87c502d2 0x1e321fbc5910d01) (w 0x1d3c09b8401856e 0x19f429787db03e2 0x5a40cd81df0b36 0x1d7c0e686250052)) (q (w 0x4dc3d487ae8053 0x10043a741f18336 0x1d7c0ef81f10f52 0xa60cd872f0052) (w 0xfda0cdc1b710e9 0x18940ef85830b0e 0x2232014c1cd0052 0x163a0e6c2ff125e)))) (q (q (q (w 0x229453e41f1875e 0x13444bf43f79286 0x23540b44401899e 0x15ae54481688953) (w 0xe522ddcacf02d1 0x11d22e3c0710606 0xe4400e83250b3a 0xb5c0988463071e)) (q (w 0x1c42d080ee871f 0x3be16b8897109e 0x15ca1c8c4770b4d 0x60a2b9c0f70066) (w 0x1d40b4418391fe 0x1abe10a88648cbf 0x1de1f280770995 0x2422ecc7d90bb1))) (q (q (w 0xd0204cc09906fe 0x1940e980070622 0x226a003c00900ce 0x1a188c18713aa) (w 0x15cc091811d0196 0x61c07b889b0066 0x1e37c81770622 0x1eda091c76d102d)) (q (w 0xcc5a1431186e6 0x5dc10286f91136 0x1e0c380070012 0xd0644d8033030d) (w 0x2184177809903a5 0xd0407b811d0196 0x226c00486f9030e 0x9c04c411d82ee))))) (q (q (q (q (w 0x474102834102ee 0x9e004889b030e 0xbbe0c380f70859 0x10bc1b9c2cf0ea5) (w 0x61c08e8455012a 0x2b6c1a589b68ae7 0x141c27684b90cfe 0x2640d4806d004a)) (q (w 0x24f4064851f058a 0xf9c0a7858102ba 0x1be41a083a502ee 0x1bfc1bf84550672) (w 0xc44d844f0846 0x1c1ae85730246 0x81401382ef000a 0x960c38009023a))) (q (q (w 0x160c2a285e913c5 0xefc2b98123004a 0x115404a802705de 0x1ea4012c187023a) (w 0x48c18289d0804f 0x942c58373004e 0x25421780f7000a 0x960c3811d08aa)) (q (w 0xc6421683e70f51 0x142c583730246 0x115404a842f01ee 0x9e0c3811d089e) (w 0xefc4e686af0bed 0xc6427782ef0396 0xdcc2b3812309e6 0x219c34e89690a8a)))) (q (q (q (w 0x9401380ab0b06 0x1154102809506fe 0x1be408e842f06ba 0xc0048007030e) (w 0xac436f400782ee 0x161c0a2893d02c2 0x226c37c817700be 0xf740a0846e804b)) (q (w 0x4545a58884804f 0x115443f88c909e6 0x58448d8025012a 0x51449e839d16a6) (w 0x9c0d8805f0b0e 0x61c00381770b06 0x2cca013c89b0df2 0x24244174099859e))) (q (q (w 0x1c0d8817702d2 0x226c0c380390df2 0x514013876906d2 0x2ae37c80070362) (w 0x2fc1b482050d8d 0x123c055801301e6 0x226c37c8187004e 0x74c01c8090804f)) (q (w 0x17c02a835f16a6 0x226c37c818702ee 0xe40d6405585ba 0x52a055c48f06d2) (w 0x28b4055815f047e 0x1540d880bf07ba 0x1be40c3800702ee 0x6c202ac2dd1136)))))) (q (q (q (q (q (w 0x9c02a81450282 0x132a013c0070df2 0xb2c5994055885e 0x1d6423240ab93e2) (w 0xd2c31788db037e 0x5541f340f78f0a 0x456178837d06fe 0x23dc065839d0361)) (q (w 0x5dc08a81d30cd6 0x3e444d86f9000e 0xbc41dd411d830e 0x160408e80b907ce) (w 0xc441d280f7127a 0xbd437f80270b6e 0x10741df833105b6 0x16dc1d2810c823b))) (q (q (w 0x50617a86ff004e 0x24f42c082cf12d1 0x10bc22a80950282 0x61c07c811d084e) (w 0x24f43b78580823b 0xe9422a8095021a 0x50617a86ff030e 0x16020a2c0cb0739)) (q (w 0x4744e680d50132 0x2e41f340998622 0xeec1788115822a 0x5dc04c84270b02) (w 0x50419886f9030e 0x16dc08e89cd056e 0x84a04cc311004e 0xa7c40987371532)))) (q (q (q (w 0x53e1a582b712ee 0xf40a784611219 0x109c06a80f30362 0x22242da88db118e) (w 0x3dc31a862f077e 0x50404c893d0f0a 0xc440c383a5056e 0xbd437f80270b6e)) (q (w 0x26608e89cd000e 0x19f449e82b91065 0x134c2a8854f0a4e 0x244c2cd84fb0b02) (w 0x10bc13b876f10da 0xadc0c38455012a 0x6c4560816881ef 0x3dc4e6800707be))) (q (q (w 0x10bc2db83730246 0x4760c38455012a 0x25421783730245 0x10b408a811c8283) (w 0xdb422786f902ee 0x1f1a08ac187040a 0x3cc087815d00a2 0x9c0bb81150226)) (q (w 0xd7404c83110df2 0x43e0c3820506fe 0x2aa08ac3d50849 0x109406a83fb111e) (w 0x45608a81770856 0xd2c08ec5811279 0x42c0ae812708d6 0x61c0bb80750122))))) (q (q (q (q (w 0x226c37c805f0dfe 0x16dc446864f02d2 0xefc21580070362 0x43c21280a5116e) (w 0x1d601380990ce6 0x17c03a80cb0229 0x226c37c80070362 0x43c4f789cd0622)) (q (w 0x1d60c380990ce6 0x43c03a80f30855 0x1d633981870132 0x244c25684430f0d) (w 0x25402b89af09ea 0x48c0c087230e72 0x2662a186ac8123 0x1c04882b7092a))) (q (q (w 0x20a048c4cb0b6e 0xf8a041c3d50aaa 0x20c4f889cd01f2 0x5dc15b880f041a) (w 0x17fc09b86f90196 0x20e0c384cb12e6 0x6dc224832511c5 0x77c2d682010c8e)) (q (w 0x19843c68913046a 0x1c6403e82cd059e 0x20c04a884902d2 0x219c35c869d0cda) (w 0x1d844098737026e 0xfac26581230122 0xedc1dc8423040a 0xc442db86730212)))) (q (q (q (w 0x9c20581871136 0x6cc3c1407580ea 0x294c44d40838362 0xe8417a88e3036e) (w 0x226c35c866d00fa 0x246091809500ea 0x5a2052c3df084d 0x151c0d840918122)) (q (w 0x5dc1758039035a 0x226c37c8075000e 0xefc02d89cc821f 0x43c18e894113de) (w 0x25cc4908187000e 0x16e18880950122 0x151402d842f10ed 0x1f8202dc123012a))) (q (q (w 0xcdc04d410f81e6 0x50408ac42b063a 0x6c402f807502ee 0x1c0488187021e) (w 0x50644d805b0df2 0x42e02f810b0135 0x147442483890a59 0x1d641c28477150e)) (q (w 0xf54235896b03a6 0x193c33985b7077e 0x53e4338683111a 0xe40a781131281) (w 0x40409380510126 0x50406a810b02ba 0x226c37f81b100be 0x1be403a800702ee))))))))) (q (q (q (q (q (q (q (q (w 0x16c08780270b2e 0x27ea02dc091030e 0x24f401c86ad0a86 0x61c0bb8447145e) (w 0x246238889b0df2 0x2440d880f30149 0x61c22a80070b2e 0x115422886568123)) (q (w 0x2732049c091030e 0x35407c82711666 0x6b430081170afe 0xba41758039116e) (w 0x1c048809312b2 0x61c22a889b0df2 0x256c455403982ee 0x2734599827104ce))) (q (q (w 0x1c08b80d501f2 0x1b1c4fe409188aa 0x3cc05f88f90ae2 0x226c37c80070122) (w 0x2d42048c18708aa 0x23e421381d30172 0x20c049c0f3017e 0x1be4003809108a2)) (q (w 0x61c22a86731136 0x16c0bb83110072 0x20a048c02700ea 0x20e44d86f902ee) (w 0x296079830b0125 0x17c1ce8051012d 0x4540bb810a80a3 0x6c4041805f00a2)))) (q (q (q (w 0x1c01c8091014a 0xc4444d86f9004e 0x1d40c384550ce6 0x285201cc05b02ee) (w 0x21ac49e851b09ca 0x25c04388c30522 0x56c122801103f2 0xdc1df80b90176)) (q (w 0x2144213842b023e 0xe403a800702ee 0x16dc05f80f30016 0x26a028c6ff004e) (w 0x273202dc1770232 0x16c0b4866901ee 0xdec275859700a2 0x16dc1b680670702))) (q (q (w 0x1d401381d30622 0xe447c80f30026 0x114c363405188e2 0x14441f7861e80b7) (w 0x193c33c846908d6 0xe1428e888d12e6 0x160449e836b0696 0x49c04e800b09b6)) (q (w 0xe2a041c6ff0b6e 0xc4404181691186 0x49c05b86750562 0x144033815d02ca) (w 0x5dc205805b03a6 0x3cc0098075004e 0x226c05f803911f2 0xcd446840278df2))))) (q (q (q (q (w 0x3e44f782890afe 0x9c32f81b08073 0x17c04b889b000e 0x9c37c889b0362) (w 0x61c03a800702ee 0x56a028c7a9004f 0x293202dc0c90582 0xbd437f806d0696)) (q (w 0x24f4119805d00c6 0x16dc1f38491072e 0x25542c580f90b12 0x7b40b0815b0196) (w 0xb0c38981b10286 0x1c0bb81af00ca 0x226c37c8187004e 0xd7404d405d80a2))) (q (q (w 0x5844aa80f9050a 0xdc0bb802700b6 0x1b7c2c4893c80c7 0x14422a809500cb) (w 0x1d601382b1030e 0x14403289610129 0x196013805d001a 0x192041c0f90509)) (q (w 0x19602882f10ab6 0x26042ad80cb0f35 0x5a2043c6f9030e 0xdc0bb81251232) (w 0x211a048c89b030e 0x1aac2db830f08ee 0x1442af8545004a 0xa34281857c804b)))) (q (q (q (w 0x219c34e8025012a 0x24406580d303a6 0x1d40418065010e 0x19cc44d80630562) (w 0x16c006800b00a2 0x9c0c386f90286 0xdc484805d02ee 0x5dc0a1805b001a)) (q (w 0x226c37c8187004e 0xdc210400d80ba 0x2fc02d815d0022 0x340d8813f01e6) (w 0x61c013800702ee 0x174339889b0df2 0x4411280c2801b 0x2fc363803703a6))) (q (q (w 0x8140d6813f01e6 0x3402f80670362 0x1be444d867300ba 0x9c0038177030e) (w 0x361208168800f 0x9621583e90859 0xc03d83171355 0x274c504896a804f)) (q (w 0x106419184b6806f 0x14624287e30676 0x98202dc0710f95 0x17442fd806d04f2) (w 0x7443a405d8baa 0x11c28b405f8036 0x3ac1304063808a 0x19e10a826080cb)))))) (q (q (q (q (q (w 0x1d607184110ec9 0x223203dc0d50925 0x79c0b440838c76 0x2464568168810f) (w 0x5a204bc2b70915 0x23940b4409b838e 0x16ac513832a814b 0x74420b40b994d2)) (q (w 0x30e42b85af0c82 0x32654d883b15dd 0x712065cac702d1 0x21c443987eb0eaa) (w 0x174401f801d019a 0x2234321841713a6 0x20aa079c49b01a7 0x181c3ef40f780da))) (q (q (w 0x42e0de81688203 0x1062087c1c102d1 0x166432187e901a6 0x33440b40d3911a) (w 0x97a069c0d30fda 0x744044113836e 0x45e412848a822b 0xc8c28a85d708e9)) (q (w 0x21c44398643093a 0x11c44384119911a 0x49631c875a823f 0x34e06989d70935) (w 0x1bc0b880470399 0x27741d58a630806 0x3a444486410c62 0x1ae42cd887110e6)))) (q (q (q (w 0x50617f85990baa 0x6ec0a7c5a90bc1 0x57642d880482ab 0x20220afc2c9104d) (w 0xcea0b0c12f0266 0x3ac03341658b5a 0xebc1b887ac80cf 0x1df20d4c8390e4a)) (q (w 0x1820d6c743135e 0x3a42d541b38eb2 0x188c1b7833b01c6 0x5043cc41198232) (w 0x3ac3d080eb0e92 0x202c53a86228377 0x100a0dec73d0ece 0xbfc038852b13ba))) (q (q (w 0x1fcc3b988290e4a 0x223431988670cb2 0x274c01f8435086e 0x26143f641c18ba2) (w 0x1d40d58724838b 0x20a41d780758822 0x19640e087f30ee6 0x10dc446863310ce)) (q (w 0x7060dd80d28357 0x13742ce84cf0eb5 0xd3c25184bb00e2 0xebc0d489dd142e) (w 0x1cb439282ff1072 0x7461d988728397 0x34e06981bb0389 0x219c303815f1445))))) (q (q (q (q (w 0x1e720ddc9730bfe 0x200a0f3c7a705a6 0x1e4c4a38119156e 0x86c446864f0f3e) (w 0x4661e389731242 0x3ac34d862302b9 0x24841cc821b0232 0xf1c44689730b9e)) (q (w 0x1a6c0fe4119805e 0x7e615b83ec83db 0x1d8440981fd9032 0x1d6415b8890840b) (w 0x1e4c0fc87a68427 0x1fca119c7a10e92 0x7a11fc72511da 0x2dc0a542418bba))) (q (q (w 0x52e5a08828816f 0x11a2133c1350781 0x5c213cc5b30712 0xa1644685cf0b86) (w 0x173c0b8847704f1 0xe2452c4279911a 0x177c12f428d92ee 0xa343b088cb0b42)) (q (w 0x3ac5438a9900de 0x17542fd8137139a 0x173c4b988db05ee 0x276404a888d0c86) (w 0x354137425f800e 0xa3631484ae84df 0x211440782710e2d 0xa4642785c90bfe)))) (q (q (q (w 0xa4215cc2b707ed 0x9be09b82b704de 0x5a2148c06d0e41 0x1540d0426f84de) (w 0x1fcc4e7879880ab 0xa4440142c58f62 0x14cc459429181a2 0x8a40ce407f80fe)) (q (w 0x150406a88c300a6 0x1ecc0ab4053838e 0x1fc0cf41578f6e 0x1e7a03fc4e315be) (w 0x3ec03f419d9086 0xe3c142407f8626 0x16cc2e7863302d2 0x1edc1d78985111a))) (q (q (w 0x1ed43dc874d0f62 0xa16142816881f7 0x68407c81c70519 0x261452789e502d2) (w 0x1f9c4088805075e 0x1eda07dc0fb04de 0x1692146c7b103e2 0xffc02542c98ff2)) (q (w 0x109c187809307ce 0x193c13c404b8312 0x1e62049c137111a 0x4dc04987f30572) (w 0x198a049c0fb051a 0x39c401818980de 0x204c10a85cb04f3 0x1fa43cf88cb0ec2))))))) (q (q (q (q (q (q (w 0x3ec14681370126 0x354158804a8127 0x183c0d086d508e2 0x10bc4f28613071a) (w 0x9dc32a86110b66 0x17541d78985042a 0x1ed440888050f3a 0x3ec04987cd0fce)) (q (w 0x1ed43e6861a8097 0x2352049c5d50c22 0x1b3407dc16900fa 0x10bc26587b2851b) (w 0x9bc146804a8597 0x12c07d86d4851b 0x1df43db428d851a 0xa44166c7c30bee))) (q (q (w 0x136c08c84cb085e 0xa46146804b070e 0x1df2165c2cb0599 0x1e7432a827700aa) (w 0x12c1488811100a 0x1ccc295404b851a 0x12e453983c301aa 0x5a400389d90386)) (q (w 0x1560c088130ec2 0x1544e680eb0155 0xbdc235881b068a 0x2224321864f1242) (w 0x1754446897315d2 0xc442db815d078e 0x1c0c089d90dfe 0x3ec44d40558096)))) (q (q (q (w 0x1f435083a2851b 0x17e40b483430c86 0x3ac1248acd08d6 0xf1c14689cd1196) (w 0x2542db889b02ba 0x1c0c089d90622 0x1da025c0550096 0x5a202ac80300da)) (q (w 0x9bc3e142498b86 0xb360fd82848523 0x1e7413b864d0f69 0x28d450f42d39022) (w 0x1ee43df834b125a 0x136c1428379026e 0xb342c085d50c22 0x12c4b982910cf2))) (q (q (w 0x39c0a740938126 0xc9c0968613003e 0x17dc3df8a7d0696 0x18443dc87c30f26) (w 0x175444482d70bf6 0x7e4b9867906f2 0x16ac33384bf0fa9 0x1c401d834b064e)) (q (w 0xb5c1bc801f1006 0x19e42ea88890c22 0x24c169401f92e6 0xec00f82c48077) (w 0x160404985d50c22 0x5a200fc04b09b6 0x12c2c0403b80fe 0xecc239883280ff))))) (q (q (q (q (w 0x14e27180528127 0x7c0b487af0baa 0x5a20a7c26f0096 0x7c02585d500a6) (w 0x3fa029c14f0f9a 0xf9403b84090016 0x5a4005c07d004e 0x1e7c462877c804f)) (q (w 0x14c165801e80ef 0x354075829c829f 0x1eac40180d100da 0x15602a8928850b) (w 0x1df40b4800b0dad 0x132c189842f00aa 0x293c1b780928017 0x9f43d08749090e))) (q (q (w 0x15609b82771196 0x15403b80eb01a1 0x7c142800b0342 0x2e0a7807f00a6) (w 0x2d1436a807d07c9 0x9dc32e816901aa 0x2c3da88110f3a 0xc44005c01f00a6)) (q (w 0x5a42e18412803f 0x1bfc49e834b037e 0x193c09b800713b2 0x12c00f8581111a) (w 0x7e00585b70016 0x7c37f825f0621 0x2c2db84db0016 0x7c146800a803f)))) (q (q (q (w 0x17ec4f685cc803f 0x5744658a870baa 0x27644e680eb0302 0x2e005801f000e) (w 0x7e1d384850969 0x9ec2d684411041 0x1d242b2404b803e 0x14e13b85630f42)) (q (w 0x5a202ac2b30481 0x15453e407f8386 0x24e3cf88cb042a 0x19643e5801f0675) (w 0x33443389d300e2 0x9cc0b240cd8ba2 0x1bc0388662829f 0x3ac06141658ba2))) (q (q (w 0x6fe2c3800a8187 0x70e3d880830f6d 0x6fc12fc4c900fd 0x59e0b387aa84f7) (w 0x70c4c1882514f9 0x1d343d887b70f26 0x219c32c86070f72 0xfcc0298a228387)) (q (w 0x181c4c18725130a 0x219c35386830cb2 0x1dc410a805480a7 0x1fac3aa86030f32) (w 0x136c35c85af00a6 0x1d84409809280a7 0x16bc0b381c300a6 0x9ec43386b90c0e)))))) (q (q (q (q (q (w 0x2cca029c1bf09b6 0x27644e688cb01d6 0x1fc02ac0070622 0x6fc26480530302) (w 0x24e1f5881480a7 0x1a7421b814b0222 0x293c1d2839b10ce 0x1dc13e86cb155e)) (q (w 0x1ae421b80c30e92 0x232c10a89bc80ef 0xb2c0b380770f3e 0x68435c85af04f6) (w 0x6fc264800b03b2 0x1cec59e407780a6 0x3ec02a40c3838e 0x14c03b889b0302))) (q (q (w 0xad413285c080a7 0x1de43386070252 0x2e00580530b05 0x274a029c0e702e5) (w 0x40202dc5d100b6 0x1f408840fb90ce 0x52e25888048203 0x5a20b3c51314a1)) (q (w 0x296c0b441c3926a 0x16f430b835484f7 0xa164048073064e 0x4dc3fe88070b49) (w 0xbd44f688e28523 0x1ae43368025053b 0xdc4525402580da 0x645748a7901c6)))) (q (q (q (w 0xb160378170856b 0xacc2d287f90ffa 0x5940af80e7071a 0x5a40d087950f56) (w 0x1dcc41487f30352 0x219c32c87c31062 0x223432186330b9e 0x15a0afc5d50b6a)) (q (w 0xc9c40442cb9516 0x2b741d1803d0686 0x203a166c06d070e 0x17f432488c71146) (w 0xb4e15b86070c12 0x1e840208a350bc9 0x22bc15c82a105a6 0xadc2a2813708ee))) (q (q (w 0x110c2b285688543 0x1a0c34e86a7087e 0x13d42a2886710ee 0x1ee43a687c30f7a) (w 0x1eac429815e8573 0x1840dd847702d2 0x21dc405415f9052 0x1e540b442e98b26)) (q (w 0x6ec3ce42eb8016 0xbac15082ef900e 0xadc17484370342 0x161c005815f0a8a) (w 0x57e284800b0572 0x1bdc1068aad0341 0x9f413f8a830fa2 0x1a742da83f304e2))))) (q (q (q (q (w 0x1754355838d0f3e 0xadc387860b10ce 0x205c2a2887709ea 0x1edc3b08813103a) (w 0x57e005850902be 0x1f8a150c6eb02d1 0x8e428f82e98d1a 0x20c441a890d05d7)) (q (w 0x1a9c34188290ee6 0x1dac15d430b90ce 0x151451a85950dbe 0x181c35382b70616) (w 0x57c00582b910ce 0xddc1f788328573 0x19e43558a3509f2 0x278c303869d0cda))) (q (q (w 0x219c35c8973056e 0x204c40e88170a8a 0x1e0440c87b70ec2 0x57e005815f0572) (w 0x198404f82110619 0x23644b2421193a6 0x3f607e89648573 0xaee21188dd03a5)) (q (w 0x224a040c08102d1 0x16ac31f430b84e2 0x27c44e430d879e 0xc660af8580862f) (w 0xae615c842f1319 0x572185c30b0719 0xadc18542a18542 0x4d40dc8774863b)))) (q (q (q (w 0x17dc34d85cd137a 0x2c3de87b50f26 0x28a40a9432382be 0x28d43df87b90a3e) (w 0x4d43e188670c0e 0xae40ae432b8f6a 0x1ed43e1832b03f6 0x11ac23d830c8573)) (q (w 0x1bc1a5849f064e 0x173c0b880190c9e 0x1ec2186c9d3111a 0x5c406a830d004a) (w 0x22342e782b913a6 0x1f0c3de87b50f7e 0x57c18c800b0e9a 0x196c0b440258816))) (q (q (w 0x9fc37a80f902ba 0x4dc408838d04e2 0x9415b830b056e 0x19640ab87b4804b) (w 0x3a414840f990ce 0x28d43ae880b0112 0x22609b88670c0e 0x204404482a103f5)) (q (w 0x3e415b830b026e 0x57c00580250342 0xb24096825c804b 0xda044c1350262) (w 0xde23b898d085e 0x28d453e80890f6e 0x1f0c3da87930bee 0x1ae42d787b90e9a)))))))) (q (q (q (q (q (q (w 0x57c01288670c0e 0x251c09b89e08113 0x2024077879c81f3 0x65404f80410032) (w 0x19843c6817104ca 0x24a408480f913a6 0x102c04482b71446 0x219c303888d0b9e)) (q (w 0x28d41914089804a 0x6743ce40ef8f86 0x68407780f90d36 0x181c2e785af0112) (w 0x94433888d0d72 0x1652012c15f0b06 0x2002044c4d309a2 0x28e30985d10146))) (q (q (w 0xbdc11380e90c29 0x18cc2e786bd05fe 0x3be446864f0c86 0x3c40e78911016d) (w 0x167c0d8807d017e 0x61c00381770ac2 0x2de545889b0df2 0x1bfc05b87810fe1)) (q (w 0x11c457d834301de 0x1544468ae90c9e 0x1d8404a800b0246 0x1c4ec81811026) (w 0x6042db815d004a 0x10ec1e04055804a 0x5ac038806f0b32 0x1c4ec846b039a)))) (q (q (q (w 0x14ac21d8a00816f 0x11ec05b845f14c6 0x173c32182f708fa 0x276417f888d0c9e) (w 0x277405b40bf800e 0x276417f849f0696 0x1a9427d40b7800e 0xadc05f8a070f46)) (q (w 0x25f405b84c10cca 0x27643f482ff09ea 0x204c3b085b7000e 0x219c35386830302) (w 0x19b4446864f0c66 0x130435a40f98d72 0x1d6c33280410b3a 0x10ec352840d02ea))) (q (q (w 0x6c4714109881e 0x10ec20681750782 0xed4442412d881e 0x11f41b9843b0212) (w 0x11ac23483ef0792 0x173c0c0800713b2 0x1ae4336888d0c9e 0x224408e410989ea)) (q (w 0xed44428a40823b 0x11f423d83730876 0x1e340848049023a 0x3e41c384f5056e) (w 0x16dc02a800713b2 0x2543db800b0246 0x6040ae88130ec2 0x15443444049804a))))) (q (q (q (q (w 0x2e4251405584fa 0x16641a6816b01d2 0x193c319872d016e 0xf2435c866d111a) (w 0xd34096800713b2 0x1a0c00389d9140e 0x13d441e85cf10ce 0x11a44b586b90cda)) (q (w 0x23ea05bc88d0c9e 0x1a9c2a285950b0e 0x1edc04a82b710ce 0x160c02480250302) (w 0x9e40b240258092 0x204c3f488050f3e 0x1052024c7b70ec2 0x2a4c20040b983d6))) (q (q (w 0xadc16987de81f3 0xebc3e287b1146e 0x9bc40241098dc6 0xa0c05c411d8f6e) (w 0x1c1c3df8a890406 0x2e60e384f30a02 0x1f7c2c782b70f69 0x219c0e3860711c2)) (q (w 0x42608e810902d2 0x16d43d88215101d 0x263c37185d5075e 0x4b62c787b4823b) (w 0x1964213864908cd 0x68425a80d50042 0x210c23b8b1b13e2 0x9cc1484157826e)))) (q (q (q (w 0x27c40b2838d01ce 0xadc0ab875d0f3a 0x55a0afc12d01f2 0x4b40af87e7056e) (w 0x4260848049023a 0xc9419687070c31 0x3ea08ec61705ca 0x28dc03040fb856e)) (q (w 0x14a0abc6f3075e 0x55c2c7405380e2 0x57e0fc880c82af 0x1d74012855f0b02) (w 0x55c0b5c7b5100e 0x16040fe41578212 0x55c3db87611026 0x426012855f0212))) (q (q (w 0x163a0abc2831439 0x22c403d41758de6 0x11dc1d787251636 0x1ee0ba8137056e) (w 0x5d40cec137006d 0xc9c16b859c838f 0xd2c2e784ab0606 0x2234439810d0b66)) (q (w 0x1ef43d886f30f7e 0x12720e7c7b90e9a 0xad439985ab0676 0x11cc021801901c6) (w 0x29e4068880306de 0x14240ba8137090e 0x86c446864f0c86 0x7ee1e386b90d2a)))))) (q (q (q (q (q (w 0xcec0e282fb0939 0x6407185ab0c3a 0x200c1b784730086 0x4dc2438a7901a2) (w 0xe6410d81fb039e 0x1ae4321864f0d2a 0x71c0d083c7111a 0x1d9402d41c78212)) (q (w 0x12c22582f9064a 0xc2c3228133025e 0xadc511801f023a 0xfcc403875d0abe) (w 0x223431988730b66 0x181c28481a90a12 0x18cc43386830cb2 0x12e3ae888d0c86))) (q (q (w 0x22c51184f30d65 0x72a02dc2b7110a 0x20320d4c1a1086a 0x181c217804b00b6) (w 0x1b8c3f3886710e6 0x4240e387b51016 0x71e2c0804b804a 0x288c4278317101d)) (q (w 0x1ac430888890b6a 0x1fac51b82b7121a 0x5d4129807b0fde 0x5d642181a080f7) (w 0x1ee02581c700f5 0x71e56789950369 0x12e025807b02d5 0x12c0ae831d0f6d)))) (q (q (q (w 0x1ee379812c8097 0x38c10d82e30f31 0x3ac57d80d30862 0x640d08399078e) (w 0x3444018137033a 0x193c34a807b05de 0x12c084888d0d72 0x68200cc5810a12)) (q (w 0x173c09b81ed006e 0xc6a068c88d0c9e 0x2d14075850d09ee 0x10bc1f9837701aa) (w 0x8540b280db0976 0x1e7417788730b66 0x1d7440386e30fce 0x19e403d80d11016))) (q (q (w 0x1ae44b9866d0d2a 0x12c08480250abe 0x67403d40d18032 0x57a069c07b02ea) (w 0x1ec069875d100e 0x942af801901a2 0x161c00cc04b0092 0x2e417a862c8093)) (q (w 0x12e0b488a915be 0x12a05cc47108dd 0x9402484c90492 0x5a2025c6f30f62) (w 0x12c2c1408f811e 0x10f407d404b8032 0x12602580490992 0x12e240854d1029))))) (q (q (q (q (w 0x12600c80490b05 0x3461e9844d1281 0xadc066816d0615 0x1ae4336872d103e) (w 0x36e19d814081a7 0x1c44ae878f0b55 0x110406b817313a6 0x11143df8a1306ee)) (q (w 0x1d3c376803d0b0e 0x1ee42ed87770072 0x21cc21785b30e9a 0x1a5444685cf0de6) (w 0x19b433c81a90d72 0xfcc32c86330c86 0x223435c897302d2 0x1bcc2d9887310ce))) (q (q (w 0x35e22e80250f7a 0x176207dc2871359 0x1dac37e8a3d088a 0x1004217803900b6) (w 0x1a0c30383af130a 0x176c2c3808310ce 0x9400c804901ae 0x18cc1c985d08073)) (q (w 0x34e0698083911a 0xadc00f808901b5 0x20c038806f0b56 0x1a9c32c82ff142e) (w 0x34c446864310ce 0x68435c866d0e5a 0x12400c80d70072 0xa5c310826a8073)))) (q (q (w 0x15c41df853f041a 0x173c2e8817101aa 0x20e35c8695111a 0xadc185812f1011) (w 0x1fbc25d808300be 0x1ddc3ab803d0b0e 0x176c3aa87b10fda 0xcba01ec01902d2)) (q (w 0xcec17d84f70766 0x18424287e30062 0x3743fe87cb0b72 0x1fb42e8817101d2) (w 0x1ae43aa87b10fd6 0x18c88d0b9e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,1761313),(5,136354945515551),(6,102814068252702),(8,98967590600851),(10,80274013634694),(12,981897980946939935),(15,1585320400450592800),(16,119309226369078),(17,14161666199),(18,16644522015),(19,579425761895389517357621100689),(20,94018043199622),(21,14698537099),(22,70730204160208885702017159),(23,14362787926),(24,4665464296354699446467733194268686),(26,9187523502580377649304),(27,7932536850888888934426),(28,510087517988215051781522325535),(29,70730683825120790692946034),(30,4665486585323319634196855831920671),(36,69823066979073345689223199),(37,35365323425278151849812002),(38,391858252256043039),(39,13892894855),(40,8276094731444385803449840840212502),(41,10551893424771143294983),(42,1711574574707474485),(43,1117019163707097185),(44,70730204160225930347069582),(45,96723253020555390086504480),(46,6456608151267786874902),(47,517972787932028935),(48,53332488445984),(49,58830448975883),(50,11437373169107428753439),(51,93695994163116321102151711),(53,842272645986779169),(58,3925385788800913608120100188999513578792017943),(59,265742616732360733),(60,52896887902251792209158279),(61,8043708259921694244896),(63,9150625516331157872755),(64,118211392749703),(65,313095504748279610910269634777950405779470),(67,12550774955),(68,25502195772),(69,7785504828),(70,65288783350142316842197135),(71,136904701304985),(72,136904701427881),(73,7858763388694756229154),(74,16643981345),(75,32439284269081),(76,1121522765549600885),(77,15503646887),(81,122514779394514645811241173380281888104470),(82,136354945843335),(83,136349911769116),(85,4243016879569996300310),(88,70730278001249820706267283),(90,65893172486485231494725663),(91,313079884453149373929805626731920300957722),(92,986403780672307293),(95,20106662772052147439769067941372616730),(97,4685716995400618433632805984452723),(100,2332724721747608004249684594130975),(101,127005942538418),(102,2028481147029839834080958077984790),(103,7342497225312352008643820904333318),(104,75264118759691102709203144),(108,981904030141407347),(109,555359932556746787041540696226421193048095),(111,117659959230487),(119,2454456319384417372527687511588895),(121,62263258774868300262531094),(123,1392655),(124,6778789967),(125,9187316318855106994291),(126,8486470648441726771297),(128,69823546711526053099462801),(129,117659959230615),(130,842273747646120104),(131,15772115115),(133,12282306727),(134,481935193277063238),(135,15503532199),(136,69823546711526053099217038),(137,1396207697464320022),(138,2878011849765139111946),(139,247617327739620396859310473241),(140,36225803781362843976263949142540419103),(141,950359589014364275),(142,65305790046642308780054723606140805196),(143,121502545149984),(144,15772115086),(145,15435874337),(146,1526775254897754184),(150,8043618138999738548256),(156,143611321533501596293037899782),(158,12282290311),(162,66498779098929819039178891),(163,1116995523670302840),(164,8634044614227690414194),(165,8634058124470977789978),(166,1040445325121503367),(167,247617327592114009810460401698),(169,486447589735653418),(170,3763311450115121692678),(171,1121514516997644435),(172,4746653365566915461945483857084550),(174,981886979790856219),(176,23576230351425398206750726),(178,247611886318976961277103169558),(179,579425459663894030720105799722),(180,174),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(189,70729023455992126131060767),(190,517946396431867929),(191,10551974489564368805902),(193,8043708243432711135320),(195,1245217),(196,2028436572725059266782029164961798),(197,12550758539),(199,80273610948643),(204,873790146729820294),(205,752164366870962246),(207,124804368777350),(208,14362820694),(209,851283145655648413),(210,873793445264703622),(211,873797843311214726),(213,5030547647762217621910047659655199),(214,9150404769024338821150),(216,80273610948641),(217,981838049040400414),(218,810744151738220686),(221,4243228573493239406624),(222,4665494005707380626330798604795936),(223,1117021915707818015),(224,38219483505839618307750303501251772447),(225,11141234731),(226,8486430071511235362848),(227,1058446529827037326),(230,463918595677175822),(232,53332220125216),(233,116561924391106),(234,48384350765078),(235,1360014),(236,9150625516333104226419),(237,1117019716349010086),(238,104576326629737570555781146),(241,163831125205002),(242,1012729857055509386751004598306),(243,579421831557859770564293869599),(244,113811198943371),(246,470998320466051795553780915749505871372314),(247,3813583975953095399874167421898407295639011343),(248,53332421500960),(249,15771984011),(250,1053944578930204810),(251,103368729011731642826022991),(252,36271980928027820688687136),(258,8633616721129960333344),(259,13355924648407215857675),(260,1414163272303001611),(261,102816686727334),(264,284756434395002848873172688922),(265,119853948559390),(268,11289668611578937106450),(269,203417369329699),(270,856725237389638826925274415130),(271,6899906541816393212043),(273,9187496482082192269426),(275,103367400792108542871592982),(276,100617327632498),(277,819754100241612915),(278,1103484175300837491),(280,571993285735001815661434486886),(281,70729023455972337203462176),(283,616564264862611900152912478359),(284,1842031078177783840),(287,106394622638942783038742560),(288,767553655654936990042514931746),(303,9150639029878819053683),(305,916146359274931756155043266610),(307,16617195862012035563948715911994892294),(317,11409670183),(320,55315034689386229911437448),(322,17614116836565684591598752830926700550),(326,127007486042145),(327,157783878467616),(329,4427691511732232421410),(334,1612398076126617615),(337,113261912195126),(338,7248511035),(349,64987585156130857062375566),(351,13892706334),(354,10551893412126692425739),(356,30225174866419711819833354),(357,1117019165318111329),(358,38884340954569406796267696363101347846),(362,65894464010804413272228039),(363,10551947481160811274251),(364,1859771),(367,1117019716349132998),(371,136354945843395),(372,123324010890775817366544477),(373,911156211480194266135638851616),(374,8522877700546362990652),(377,977397681265098894),(379,856757880895007686586643243027),(386,981904029939548275),(387,544759813907237043329574289551),(388,827042477460455760500823244872),(389,6751778579393078878234),(391,8523377665534265466995),(392,12482723873),(397,61484056442545548688442607980019204146),(398,824191169549557786),(399,9187514477788735529075),(403,409868250168680467),(409,3689583020615439302662),(413,15052993577442018517068),(414,51509958133631061579194127011230662666),(415,15638143161),(425,1121515618656944322),(427,111829881547431942942285874),(429,1058459725644292241),(432,104580717400684026562592794),(433,4422102624257213091369524367876211),(434,981848497622622238),(435,1053955576194228362),(436,995415927595483293),(442,3948067152569081397327),(443,1630361895557636173),(444,1630431714076123171),(449,1837523629186359375),(454,4026990624),(455,30512035821975053840924863109280808301809214152731),(456,544998784078979163),(458,1504245711217672206),(459,968382784086392978),(460,1666451723256750181),(478,119311039037584),(481,517967839459205205),(486,12470404365078758055954),(488,767597784472799113673240363039),(492,120410819158130),(493,1121515617918664857),(496,981902380739747955),(502,36271980928027820755796000),(508,136354072559709),(510,1585386925266173984),(512,202316918300751),(513,2332724718724998253256490438705158),(514,481935193209544730),(515,53331615809565),(522,98967590625448),(525,1540278906820018198),(527,1121498023584948377),(532,9187582042779671871669),(540,106393515591103980252037152),(552,9187460451637516640371),(556,8633913996644156039340),(557,119311374590104),(562,1558296054712647754),(566,98967590600871),(577,8276094658304262991257186722897949),(587,12618009843415447429145),(588,12322906976431257542670),(592,108203325485547936780312655),(594,1012721393541430119660534218762),(595,23879015370781403396653070),(596,15503646862),(597,960673812940915499691307376719),(601,1585320401323098144),(602,1585320401323032608),(606,36271980932531420316205090),(609,129208120270962),(610,15705358563),(611,15436898419),(612,15705333875),(613,127008090284239),(618,9187518998432672481474),(619,873778601589293190),(620,542278190656160757165270925459),(623,108211921663782136115421222),(638,1621361843598311496),(642,9187514495383136436339),(645,1117019716348870822),(646,297135835857889432578000748568),(647,127008761233591),(652,15235113075),(656,224856839266338),(657,75264635128894884081246356),(658,1121496924475826326),(661,47834259308566),(663,109412029908202684592807978),(664,9150566911256583331915),(665,8634058125027579355278),(667,4243161012352003268634),(670,13892706443),(681,13724918087124272185396),(682,136905641074802),(683,927844335696650318),(686,69823509831548701609443443),(693,15503655095),(694,78617229123606),(698,119853277749278),(704,1925234),(705,1794162),(706,9150620991290315456632),(710,128657491705971),(711,53332421509152),(712,63229100089386),(716,463919145969901590),(717,424),(718,1751918947952836614),(719,8486466158039661658246),(721,1787947744971800582),(723,66528171884636),(725,1841990940500246534),(726,224856839192610),(727,3449143),(728,3481969),(729,53332488618016),(730,3547451),(731,14630469665),(733,15772000398),(739,12322888955435275247623),(743,3514655),(744,17594266599438),(745,1053928081825964123),(746,432),(747,3187015),(748,3689785715037888217122),(753,3186987),(754,477436539572674570),(755,261232419095527430),(757,3186995),(758,103371201177185291808202822),(759,14497276099),(760,972895731106128019),(762,9187514477788802637939),(765,3547447),(767,3416379),(769,1117005969499996217),(770,80273610948638),(776,3547457),(777,30790016974870),(780,827043686533867342118183862342),(782,1837523629186318408),(785,19109721485375612037220243545558081558),(786,1035908187906162790),(787,8080493645739030790198),(792,3481935),(793,3514703),(795,481935193209561117),(798,810742502202245148),(801,3514711),(805,873778601320824847),(806,3959881760),(807,3514715),(808,517946396431958042),(809,247617025508246573941046968348),(815,9731956875),(816,32989308665882),(817,2028387053913787259697558139781126),(822,3449191),(823,3481959),(826,1040449725315375251),(827,819705165866516512),(828,3416427),(829,30226724573093378321186850),(830,3481963),(832,1053922586415644778),(835,1121523865061097589),(837,103915594293390),(838,1657384043413250121),(840,977399328853983289),(841,1040455773166624934),(842,3449203),(843,36272091640008665385730100),(845,10551929453568162258970),(847,93698613726890970654892070),(849,396364600662482975),(852,69823103931107737904537631),(859,7785513052),(860,420),(861,972895730300936330),(863,27506272499040244306853919),(865,10470162465),(868,1053902241826144308),(872,13825605713),(879,66528171876412),(880,102816081518622),(883,74961924229789240857280646),(884,1504255607157899278),(887,61964384938171274156474513),(889,927843784329928762),(892,1277985),(895,13825064993),(896,199018785882154),(899,202317321011280),(902,824254950284402785),(904,104580127140965141401460814),(906,119857237147681),(909,7896044216647773003834),(914,1585320401323024416),(915,7505070978810781986970028349177906),(918,1612415116274950179),(921,2028456387322359838346022978994186),(925,6863017558367844589683),(928,16617195862012035674647215643683971087),(930,13355960682153648021583),(931,10551929453568162258958),(933,819735405792378934),(935,837749804301860922),(937,66527366414392),(940,14630494238),(941,1747451636638908488),(945,8523413693780991352947),(946,1012735900393213761052850970642),(952,53330340937759),(955,7932937721842857205875),(956,1121523315305160857),(957,1121523315976560841),(958,544988887131815968),(959,7707612789455434058513330266013768),(960,1053968764360220768),(963,4464562476382815739938),(964,8080547705428576125083),(965,517972787932512298),(968,13577857593819712462878),(980,1532018),(989,544999883657510946),(992,777456570030584209828567138310),(997,15089702383366206349318),(1002,1630361895557619791),(1006,1117006518786801784),(1007,11806956645352944926752),(1009,1837523630058872904),(1018,7261716727097430492021553269260367),(1021,8634112118189757710366),(1025,409860003831472142),(1028,2877845207782632013830),(1031,1414180314733232159),(1034,3689785710090689871906),(1042,3689785715037888290850),(1045,1392782),(1049,3689727158896883564578),(1051,1163307),(1059,13873068562593222656096),(1062,14020579458185006104636),(1066,932357836364963985),(1071,13892706439),(1073,8486484160886587252763),(1074,63779392602162),(1075,413),(1076,11437499272096421175334),(1077,481935743771099215),(1078,66528238829624),(1079,13893132430),(1080,53332488683552),(1081,53332220182560),(1082,517972787932479526),(1087,1121523865061326963),(1090,7181500496),(1092,3547423),(1093,1058448728514674830),(1094,428),(1096,7181402172),(1098,113256207884318),(1100,445884951620042758),(1101,1179681),(1103,1396182408629731366),(1104,1711434386572664924),(1108,1044962122311065775),(1112,3514721),(1114,707150362641645626),(1115,8043753311868605218931),(1117,80273610948704),(1119,1040449725382910154),(1120,9187519000082476769395),(1121,1040432131183337622),(1122,1117010367546597430),(1123,3416445),(1124,1121530462063755417),(1125,136351656443961),(1126,986407080079843475),(1127,6752183951195412414550),(1129,14430003350),(1131,1040455773166362759),(1133,3416411),(1135,108203104070562660382826534),(1136,15503745190),(1137,1612355193964904486),(1139,1693419988063158328),(1140,1053905541636317214),(1141,8080642292017880490119),(1143,113808983597131),(1144,1612398076126617698),(1145,981870487116439579),(1149,15704367200),(1151,14631010397),(1153,1504255607157866510),(1155,1657384043480326221),(1158,208914390679612),(1160,100617461899411),(1162,113812741693455),(1163,102816082665614),(1166,10469769277),(1167,136347294523422),(1168,3416435),(1169,1117021357562339383),(1170,1666398390298755122),(1171,7600900817820719300686),(1173,208914994782300),(1174,199018786078794),(1177,127008761045127),(1180,3959832618),(1181,7158178969948368552070),(1182,15704342561),(1183,837768498281513018),(1186,873794546387083410),(1189,1040449725315760270),(1190,8560329705974532849870),(1194,56826413423925238221193362),(1195,1392679),(1197,8597218685024632193230),(1199,119310837670039),(1203,1040449725517127830),(1206,6863013050369298194547),(1207,53332421525578),(1209,416),(1210,100063678767134),(1212,13893066891),(1213,262466865186225991416331452422),(1214,1612355193965133894),(1218,53332220174368),(1222,53332421574688),(1223,927841585306673206),(1224,13208413755560050876454),(1225,111834788881277649920122930),(1226,100617059377294),(1228,1053962164874338334),(1229,8523413693231168536710),(1230,827014676446789737160865398798),(1231,981838050449686558),(1232,1053962173397336106),(1235,127008760971335),(1239,136351656124446),(1240,1040455772629491847),(1245,1121530461929537689),(1246,11437373169657520209951),(1247,73752592536779443454320793),(1250,13873068562588792979486),(1254,12214255649),(1257,17594266632214),(1260,14362001441),(1263,114363101986891),(1267,136903694131257),(1268,58829979484189),(1269,7181451306),(1273,75264118611055270562267251),(1275,1121523315976626377),(1277,7785504860),(1282,119852136398878),(1285,11409866894),(1289,8634112156672665083962),(1291,12618090908207934595091),(1293,1121530463204606041),(1296,10552181678238582693913),(1297,175925820325920),(1298,12986944727088460570656),(1300,450391852064268298),(1301,8707705472140105195665),(1305,517973337956999210),(1307,981897974974750798),(1308,1711543786435682336),(1309,1657383493724545103),(1314,8634112154473641828406),(1316,120408737923126),(1318,409871001766641678),(1320,70730646877534465519370282),(1322,1117012560395837527),(1323,127005338452137),(1327,968374537145409671),(1328,15704367134),(1330,56826413423925238221193367),(1333,788210208870621214),(1334,1044962120163614886),(1335,1121530463070388391),(1340,104576326557677776622018591),(1342,1441218405239021600),(1343,571994192503022884788084400151),(1344,1121523315976298665),(1347,17044175241230),(1349,13893034119),(1351,15771516958),(1352,9150625516330419536014),(1354,13356496678130075566154),(1355,927843783725760544),(1358,3948040131520535953440),(1359,9187577528183787217063),(1362,1117021365884239977),(1364,15975272211790069809183),(1367,13892722831),(1370,123313975794438577060413468),(1374,1585320401054588960),(1375,102816082436235),(1378,968375087236792467),(1380,8671005660219421614219),(1382,11437499272096421175318),(1384,1053941280395296874),(1388,114905475383328),(1389,981897975645864011),(1390,8634058125027579117706),(1393,7932973744041330139274),(1394,539805937133561809179447034001),(1396,517964540790104090),(1404,3763586179589405425670),(1405,12765664862997775466522),(1408,129206509232267),(1413,9150638968851158327395),(1418,12765664863547799822362),(1424,119856431898717),(1427,11437526309087280939039),(1428,819734302857355287),(1435,12618550336945597931607),(1436,343),(1437,199018785882147),(1438,7158165463545855164550),(1442,8043744286519219970071),(1455,128656685768782),(1459,111829881506892948957519927),(1461,1053962166686457949),(1466,981883686357368922),(1469,14020579451587936239676),(1472,12322888965331752706062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2024028805f03c9 0xc2c099812f02da 0x1fac01882b700c2 0x1fb443386590eaa) (w 0x16d444686430f62 0xe401e81a10baa 0xc600c85830092 0xe0a01cc95b0aed)) (q (w 0x152c2a687070b5a 0x23ec454859509e6 0x1d842c388190992 0x182446387e91026) (w 0xadc3ef860d0b62 0xc43e787b70032 0x2a7c100403d82d2 0x165413881df0a86))) (q (q (w 0x23ec15b8a230b22 0x20643c0808300da 0x640b487770b0e 0x1edc43386a70c0e) (w 0x94018803d102e 0xf0c27b86528093 0x2a5448684dd068e 0x4a42c388190f02)) (q (w 0x68417f82b70616 0x25cc33686790092 0x205c43386a70d72 0x1edc00c845d007a) (w 0x160c01887e91026 0x28c4e940318032 0x100c1d38482807b 0x14ac03781ef0b56)))) (q (q (q (w 0x1a6c0298435142e 0x70417f80eb0e8e 0x1d343de87b10f26 0x173c43386590f72) (w 0x6ea024c88d0c86 0x115407f40519046 0x2400988d30bde 0xadc04480cc8107)) (q (w 0x28e43386a701d6 0x3a43e582c50b55 0x7c066833b142e 0x1e943d081c105fe) (w 0x219c32c872d0146 0x19b444686430b9e 0x1f2c0b840d38d72 0x22342e780530312))) (q (q (w 0x35e2c384c880a7 0x2c407f814506cd 0x74c1e9842708de 0x279c2ca40b186d2) (w 0x1a1430888c71446 0x21fc2798a3b0d1e 0x2c4178851f056e 0x161c3d3817b0c4e)) (q (w 0x5a406b89f711ae 0x1e4c010898f0d96 0xc404180190f32 0xcb427e40b1804a) (w 0x19c42c387bf110a 0x7c3928481023a 0x157c3dc8a970de6 0x1a0c32c84db08ba))))) (q (q (q (q (w 0x64446863310ce 0x3e40dd40d7804a 0x16c02840dd8a12 0x3e61d788670c0e) (w 0x64c0cb89eb0ed5 0x261421780f88213 0x2c406b80dd81ba 0x205402d40d7804a)) (q (w 0x1204378827308aa 0x5f40dd80611446 0x35c3f587b10eaa 0x9405888670c0e) (w 0x263c03a80cc8163 0x1e843c987490546 0x18cc43386590f32 0x53c01e4075911a))) (q (q (w 0x1ee43a68407003e 0xf607588670cb2 0xf403381910145 0x3ac07986b90b5e) (w 0x4bc00d8808807b 0xf43d8875500ce 0x1d43a3869b007e 0x223435c85cf0b5e)) (q (w 0x6422e80b10342 0x16c524403d8062 0x181c3c98021131e 0x45c28640a390ce) (w 0x34428240b187e6 0x10bc39280b10642 0x1ee43a68a97003e 0x102c43386590abe)))) (q (q (q (w 0x16c0dd40cd8146 0x261421788670c0e 0x28c06e80cc81a3 0x35e11c82e8819b) (w 0x6ec06ec2eb00c1 0x1fb43f587b10eaa 0x219c34180a3019a 0x1d5400d81608147)) (q (w 0x34c03387470d36 0x28c0d0804900ea 0x223435c85cf0b5e 0xc400c8025007a) (w 0x1262c18018807b 0x6440aa4075807a 0x33610a812f04c2 0x1aa42e8891510e5))) (q (q (w 0x132c226823081a7 0xef2079c86f09b6 0x132c4a588bf00fa 0x3e611d869680fb) (w 0xb9a08bc2f50bd9 0xefc05c411d85c2 0xa641a1853f121a 0x29142c8892d0536)) (q (w 0xcca05cc1270f4a 0x14fc29d80a10476 0x16d435c8695053e 0xec43bf41298baa) (w 0xf3424281248283 0xa641f8833d121a 0x12ec2c882630a7e 0x1a542d786a7042a)))))) (q (q (q (q (q (w 0x1d7409781330d72 0x147c3468137100e 0x202a092c8670d06 0x134c094412f806e) (w 0x194425d81e10a76 0x39c35c8695042a 0x1c94039412993a6 0x168c2d585bf0fc6)) (q (w 0x174400e88e280e7 0x1ae433680e70372 0x53e22181d0828b 0x1d3402e82171011) (w 0x174402f8a1300c6 0x18e1c387bd0f7e 0x1bc0b880470dd1 0x1be217811e808f))) (q (q (w 0x261208fc895133d 0x8fc51b83f9086e 0x57e1ee85f082ab 0x2e0421a805f0805) (w 0x150c1df80390342 0x81c1bb853b0a7e 0x261439288e9085e 0x1cac398873d042a)) (q (w 0x22c431987390e46 0x19e435c8695111a 0x175c184403992e6 0x35418d41618956) (w 0x17ec4748215159a 0x1ae434a866d0baa 0x5d60cf86e682d7 0x5a20bdc1eb02d1)))) (q (q (q (w 0x80c0b4417d8392 0x65e0ff81688313 0x5a20cec68b02d1 0xd6c0b4419f90aa) (w 0x70652b81688353 0x5a20e4c94502d1 0x297c0b441cb9116 0x7463c48168839f)) (q (w 0x5a20f0c99502d1 0x2c040b441eb922e 0x7ee564816883df 0x5a20feca8102d1) (w 0x6d40b441ff91ae 0x68e0d18168836b 0x5a2100c8c302d1 0x11640b4414d829a))) (q (q (w 0x81e47581688407 0x5a210bcabf02d1 0x1e40b4423194d6 0x8fe499816880f3) (w 0x5a2124c96d02d1 0x51c0b4425d8b0a 0x98e3ee8168828f 0x5a2132c70d02d1)) (q (w 0x29fc0b4426f9276 0x9f6548816884f3 0x5a213fc9b102d1 0x28ac0b441e983d2) (w 0xa5e37081688523 0x5a202ec05d02d1 0x71c0b4406380c6 0x3ee07d8168838f))))) (q (q (q (q (w 0x5a202cc05902d1 0x1f40b440c38186 0x406080816880fb 0x130a0b4c00713b1) (w 0x1caa14cc4b916ce 0x94c01289af0c9a 0x1eec48388328537 0x1a743c389c500aa)) (q (w 0x10cc21d85b1118e 0x1d4c2cd897310ce 0x1cf439c872309ea 0x5a412989af056e) (w 0x156012872b0536 0x15602a80250e85 0x4c41e381150a55 0x3ac01f85870f6a))) (q (q (w 0x1d34395869b0e8e 0xbc1c385d51112 0x133429d429f84a6 0x24c15d42a189a6) (w 0x161c0d48aaf025a 0x1d343b882bd0d9a 0xa12049c7af0f72 0x161c09687b50762)) (q (w 0x6e42e889d3007e 0x1ef43a6850904b2 0x13cc3434259870e 0xbd41df84e110ca) (w 0x98406a842b084e 0x1ae433685d50bf6 0x26341f5850c850b 0xecc1d881a90576)))) (q (q (q (w 0x161c09686cd0f6a 0xa1412b85d100da 0x9d4376845504b2 0xa7c205809304e2) (w 0x1ee42af872b007a 0x1ef402a87b70f5e 0x1a5415081ba80ab 0x24e10a85090d72)) (q (w 0x147428d405580aa 0x25bc15281df0686 0x4dc39b87591272 0x5a42db83c70a6e) (w 0xc442c38137842a 0x1cda02ac055098e 0x1542c04257823e 0x4ec00085c480ab))) (q (q (w 0x198410480e501da 0x62ea85b50c26 0x1d0c39b84370359 0x4ee0d6873681cb) (w 0x142439587390375 0x9020d6c055037e 0xe3443482b30322 0x1a5415085d50bf6)) (q (w 0x1a7a0ddc2150d72 0x17ec076854915f2 0x8542ea861310da 0x248420789248483) (w 0x5a44b986130482 0x1ce4391825312ea 0x136c3a1872b042a 0x16040d68055037e))))))) (q (q (q (q (q (q (w 0x24459b8778835b 0x1edc01e872a837f 0x96627f84288483 0x16da142c3110481) (w 0x24c09bc1370532 0xa6635c869500aa 0xa2c2bf82590af5 0x1bb41ed81bf127e)) (q (w 0x135401783c7092e 0x94c3d787b70f6a 0x6fe2c38055035a 0x1f626a82dd00f9) (w 0x223414c8643037d 0x6b403e802f0b0e 0x1eda0dfc05504a6 0x161c03dc09300f6))) (q (q (w 0x5a2145c1bf04b3 0x15435c8695026e 0xa2c1428587026f 0x24c36641bf837e) (w 0x6a444d81bf0352 0x4dc14241bf837e 0x161c0df807b80f6 0x1f408c872a826f)) (q (w 0x94c3da86cd0352 0xe1c0d6805509b6 0x186202ac0930b0e 0x1f6315861d064a) (w 0x20aa02ac05504b1 0x6a644d8093955e 0x15602a813702f6 0x160402a858700f5)))) (q (q (q (w 0x10bc27a816a80ab 0x26bc072813b005e 0x943a1873d0e56 0x1cfa03dc05504a6) (w 0x1ec02a87370072 0x8c1a984248073 0x8e0408315040e 0x16440ef80930d99)) (q (w 0x154040c7bd0f7e 0x63c06e86808127 0x219c34188bb0c4a 0x4ee22a815e826f) (w 0xa9437d80d70ded 0x1a0c028851f012e 0x1a5410a82a110ce 0x4dc09d81090d72))) (q (q (w 0x8c04982150542 0x1ae434a82530106 0x8e015807b00aa 0x1cac07580630d35) (w 0xbc02a85d51112 0x198a031c2530046 0x1a6c03381330036 0x17542fd88890e8e)) (q (w 0x8541508253005e 0x1762049c6b90d2a 0x2984030854d0d1a 0x24c39e87370ff6) (w 0xa8443386830212 0x18c35c8695042a 0x2ad2011c0550046 0x14c29f834707de))))) (q (q (q (q (w 0x1fa43c08a95054a 0x28c03b876111f6 0x11744b9867904a6 0x1ae434a82150542) (w 0x13dc058405380aa 0x1e440308985003e 0x1cf439b87230e62 0x1a0c32c840b00a6)) (q (w 0xa8403d855f10ce 0xa1435c8695042a 0x5943f4405380aa 0xa8401e80eb0ec2) (w 0x18e35c8695042a 0x1cdc398889501a1 0x144029802f00c6 0x8c14282150542))) (q (q (w 0x15435c869504a6 0x2abc477402380f6 0x1b340968053925a 0x19e450987bf0f6e) (w 0x18e011805512e6 0x15408481250251 0x1dc431812e80ef 0x1ee407880480ef)) (q (w 0x42403d80770125 0x1542ea85b500a2 0x1de03182150046 0x1dc03dc1b30e6d) (w 0xe2031c02300c6 0x6601180630032 0x64419e81330155 0x17542fd80eb00ce)))) (q (q (q (w 0x2011c21502d2 0x8c39182b7059e 0x14fc1e5853b16ce 0x85435c86950976) (w 0xc4437c815102d2 0x15400c893d0246 0x8e15e8a288033 0x64c3ae852f0ea9)) (q (w 0x4cc00d80cc8073 0x19c07587470d36 0x3cc51086ec80c7 0x132439582410ec6) (w 0x1542ea88890032 0x2c4d740678f6e 0x2e26d81bb04a6 0x1d8c0798aaf0d81))) (q (q (w 0x2094045407793ee 0x984295853513f6 0x274404801b003a 0x1ed421a802b0e9e) (w 0x1a6c31180d3007e 0x19c01780eb0e8e 0xa141c3877b04fe 0x136c26482530f6e)) (q (w 0x1d342ea85fb1112 0x9402a87bf0f72 0x1f8a00dc0190e56 0x8241644067865a) (w 0x1d843f482b702ca 0xa842ea85b500ea 0x1d635c8695042a 0x1cc43c882931579)))))) (q (q (q (q (q (w 0x136c03a87370e46 0x219c34186590032 0x1d6139827700aa 0x165408885431375) (w 0x147c55780610aea 0x1cdc372872f056e 0x1dc01780630d8a 0x1a9c264825300ea)) (q (w 0x17542fd888910ce 0x9d4138805500a2 0x6c00584db0376 0x1174109400b8032) (w 0x5a416789bd0002 0x1be40a885d50bf6 0x85449c8193056e 0x2c1888055127a))) (q (q (w 0x66012872a8017 0x27ec43883f50aa5 0x21cc19688848037 0x1a6400d88250766) (w 0x157c1f682bd0a42 0x1ee43a687b70032 0xc4402a87bf0016 0x6e2c189988033)) (q (w 0x84a028c4550995 0x9414d893d0b06 0x18e02a800b0032 0x123422b83d9137d) (w 0x138203ac1010aaa 0x149c41681b905fa 0x12042f287c10d92 0x42403084bd03f2)))) (q (q (q (w 0x1ae433685d50b6a 0x9cc35382b70112 0x1de43386071446 0x199c416825509bd) (w 0x16b40fc82090a4e 0x16d40848077097a 0x22435c866d0baa 0x288c13986a7056e)) (q (w 0x6400588670c0e 0x1de031855f00aa 0x21cc03a807d16bd 0x2dac38f86fd0dba) (w 0x11dc24285290fb6 0x16b40fc84890902 0x157c0848061097a 0x1a9c044888d0c66))) (q (q (w 0xe3413982b710ce 0x18c02a800b012e 0x1d600c82b700ee 0x1de54e85830eb1) (w 0x6400580750409 0x1d6031855f00aa 0xb3c25e820f0001 0x42428f889108ee)) (q (w 0xadc04481850302 0x24f40b488670d4e 0x83c4de87368003 0x204c47d84bd04e6) (w 0x17542fd80010ec2 0x18c2af807502d2 0x600c800b00aa 0x439482cb0e6d))))) (q (q (q (q (w 0x1ec395400b804a 0x1e7423b80608033 0x15600087930f3e 0x1ca404d82bf03ad) (w 0x18e012800b0002 0x1c6a03ac58700a9 0x24441418221158a 0x1d3c4c68aaf038e)) (q (w 0x1ee54587b50d9a 0x135c0ab85bb0021 0x1b52049ca8b10de 0x25e0368aaf1006) (w 0x10e2049c1ef0125 0x12041178911102a 0x29e43ae8061038e 0x6841cc859f0686))) (q (q (w 0x25c43784d70126 0x236c490865900f6 0x2a2c4b988670032 0x18c0f7858701f6) (w 0x57418e401980ea 0x161c00c87b70e6e 0x2e4108401980ea 0x1d243948055056e)) (q (w 0x219c35387a70f42 0x1ae434a80010f26 0x15600c89730cf2 0x67c1cf8ad90dad) (w 0x2334217835306b2 0x18c545802b09ae 0x18203ac86f00aa 0x1d42c6407b96d6)))) (q (q (q (w 0x1bc18340758032 0x233c04b83dd119a 0x5c436b80d5024e 0x1b4557853d0ba2) (w 0x2224545840b00ea 0x6402a80810baa 0x7d40d789f280df 0x181c51182711056)) (q (w 0x2042c6802b10ce 0xae031801900aa 0xadc030808905d1 0x129436d86dd0a3e) (w 0x219c35386830212 0x175444481710266 0xac0368aaf0dae 0x64040806f0342))) (q (q (w 0x1cdc06e873e8057 0xac39e87230e72 0x6443386830102 0x8cc015c5810033) (w 0x400c80630abe 0x2634346814080ab 0x1ed428f84770b1e 0x1ee43df87bd0f6e)) (q (w 0x1be43386a70d06 0x52426b81e90405 0x2a2c2c1822310de 0x18c00c802b098a) (w 0xadc044407580aa 0x2cec43386a703f2 0x81403d89730cf2 0x1d42cf834300de)))))))) (q (q (q (q (q (q (q (w 0x2a2c2af802b0b06 0x156031801900aa 0x5629e8aaf0029 0x1b14015809700dd) (w 0x157c02a8aaf0b06 0x22a00cc0630032 0xadc030805b0096 0x161c3d388670c0e)) (q (w 0x843cf87a10e92 0xac08c879c8057 0x1e4c01087290996 0x136c03183870002) (w 0x9c4326402b8032 0x2abc29e86cd0186 0x2a2c04d88e10952 0x8ca015c0190056))) (q (q (w 0x18c01585810abe 0x10c407c404b8002 0xfb44fd83290762 0x1ed423b858f131a) (w 0x1d343dc87bf0f6e 0x64254804a80ab 0x354147817280b7 0x8a4065820104e2)) (q (w 0x1b455786c5002a 0x2a2c2af805500b6 0x16042c1803b0342 0x6402580630056) (w 0x2abc48881c6802b 0x2a2c44d81870362 0x544e6800703f6 0x20dc3c540198002)))) (q (q (q (w 0x48c557859f0686 0xae54580071136 0xee415815915b9 0x160c11181b503d2) (w 0x226c55781e10056 0x6449e800b098a 0x544e68a8b000e 0xa344e6400b8002)) (q (w 0x2e00a800b0002 0x1e7a00ac0490e51 0x2c0008729007a 0x12140f2807c8033) (w 0x163c31885ff07e6 0x166c4b988730b66 0x1cc439b82b7075e 0x90401887230e72))) (q (q (w 0xae00c85090016 0x5600580010029 0x19a015c02b0b01 0x1c8c4c288850472) (w 0xadc54e83af0e72 0x1cdc398873f0482 0x64005802b0062 0x5400580308033)) (q (w 0xadc03b40158032 0x1cac39887370e7e 0x64005802b002a 0x662c7879c802b) (w 0x282a015c06d04f5 0x99403c81c703ea 0xa0400280030462 0x44e680f50066))))) (q (q (q (q (w 0x1be444d805702ee 0x44e68737030e 0xe0128743002a 0x273404d85190311) (w 0x44e6807f0002 0x540128003151e 0x12e400d85108063 0x97c2b581db14c2)) (q (w 0x44e687310136 0x542cd867d0e7e 0xc01880250016 0x16dc0fb85248007) (w 0x7cc2c38a0b063e 0x48c0c382890cbe 0x24442fa401b82d2 0x1bfc00d81b10e76))) (q (q (w 0x2c44686430512 0x44e680030492 0x166200dc015030e 0x13cc06a822d1436) (w 0x137413682690e76 0x24f443a84bb036e 0xbfc0c382890036 0x48c2cd866f0dfe)) (q (w 0x2734001800b02d2 0x9b2005c001002a 0x24e200dc0f5027a 0x197c134820d0386) (w 0xadc045854314de 0xa2400d83110362 0x27342c0893d030e 0x9aa00dc0150002)))) (q (q (q (w 0x2c00d80f10452 0x544e681870512 0x52005c0030002 0x23c005401b9136) (w 0x544e681870036 0xa54000c0030002 0x2e2c480008007 0x20c200ac58b0001)) (q (w 0x248c473401b8b22 0x1a743d38835154a 0x23ec519402590ce 0x2018c819102e) (w 0xb040004033844a 0x1260838000807b 0x2025c2ab0001 0xab400040558286))) (q (q (w 0x18609f800080b7 0x862031c2af0001 0xc0f140678006 0x1d63d4800080df) (w 0x203bc2a70001 0x62c0004079810e 0x1f6154800080f7 0x22d203fc2c30001)) (q (w 0x25e400040818006 0x22e00185e6810f 0x2047c3970001 0x72c000409394ca) (w 0x28e5368000812f 0x28a2055c1050001 0x87c00040b18006 0x30e0e880008173)))))) (q (q (q (q (q (w 0x4e2065c1eb0001 0x249c00040cd8006 0x34e0d1800081a3 0x206bc1210001) (w 0x155c00040dd8416 0x3ce10b800081e3 0x2006c00d0001 0x51c00040f584ba)) (q (w 0x1ae035800081f3 0x207dc26f0001 0xa5c00041018522 0x41e16c8000820b) (w 0x2067c003019d 0xc011400192aa 0x284522853e8007 0x20d2011c0e1013e))) (q (q (w 0xac130409f8e02 0x17ec44480eb0e8e 0xa1c08580dc8057 0x386465838c8143) (w 0x13a084cb0b1061 0x1e92016c85f005a 0x2282027c991113e 0x147c1c8410b9642)) (q (w 0x75c0db89911016 0x6c353810b155e 0x166c3378867004a 0x2c0ef8031002a) (w 0x9428f81668037 0x2c0ef801b0217 0x255c027401b802a 0x1b7c1588063041a)))) (q (q (q (w 0x3d433785d50bf6 0x6c00580250b36 0xc9c11d88988037 0x1e7c070814505ae) (w 0x17544448817103a 0x386557839e809f 0x6207ac4010fd5 0x14c441a4019931e)) (q (w 0x268204fc09f0fe6 0x1d2088c1df0092 0x23c456e401b8036 0x5c4097806d0976) (w 0x166c33785d51112 0x48648f83648233 0x4660438119005d 0x46456e8437022d))) (q (q (w 0x21c090817100da 0x223432185d51112 0x46602d801a822f 0x5400581170049) (w 0x464131801b024e 0x9608c81a900ea 0x39c02080230115 0x6408589d302e2)) (q (w 0x222434a800b023e 0x49c00a85d50d72 0x8e03a80250036 0x10dc17f86a30019) (w 0x25409186ff1136 0x9401189cd02d2 0x35c14e8adc8047 0x2224337817100da))))) (q (q (q (q (w 0x49c00a85d50b36 0x21c40b881d0e6e 0x44a012c0230036 0x1063cf80971196) (w 0x104016c02d0075 0x175454385fb00da 0x94003816901d6 0x1e7c00d8127010e)) (q (w 0x9600a80230e6e 0xb5c423804f019d 0xc9c444869d0cfa 0x1754433859b028a) (w 0x20743cf881915b6 0x2c3f48805102e 0x2fc07780b68083 0x943f4804102d2))) (q (q (w 0x205c4098761100a 0x49c0118737103a 0x174200dc0150036 0x2bec5a240239652) (w 0xbc44689d30c9e 0x1d1c036802c804b 0x2022016c5d51112 0x10c07180e90e92)) (q (w 0x940b7869b02e2 0x962ea8889005e 0x26143928379071d 0x19642ea8889075e) (w 0x19f4446863310ce 0x1a0c07a80418b36 0x2abc36a404390ce 0x20342c881df1056)))) (q (q (q (w 0x1642027c00b1016 0x25bc10d897b0116 0xec42178427077e 0x354073858f131a) (w 0x1ae434a83870ba2 0x98204bc1350262 0xd0c0dc896f11be 0x1dac411839f00e6)) (q (w 0x163c2c883a50766 0x2b7417a882b03be 0x21c04b806d02da 0x219c32c85d50bf6) (w 0x4c4005859b0cde 0x262039c04f026a 0x263423b86b7085e 0x1b2a04bc82d0a3e))) (q (q (w 0x163c1a183a501c2 0x1cc3d38a45125a 0x2c2cd867d012e 0x13c01b8451009e) (w 0xd242f5875a80e7 0x10d4218823500ce 0x19dc1ab892d0a72 0xb409887a7148a)) (q (w 0xe6401281bd078e 0xe1c0278073005e 0x1a542cd867d010e 0x277a012c00b0d72) (w 0x23a41d28511155e 0x281439f8a610d8a 0x2c2cd867d0e7a 0x1d400d8015004a))))))) (q (q (q (q (q (q (w 0x9619380ce8037 0x1a343ad85e300dd 0x11c2c8851f0902 0x202c406801f0e4a) (w 0x175444487e7100e 0x18cc43386830cb2 0x2d7c528401f911a 0x2c2027c3af005b)) (q (w 0x2d7c5bd86b70476 0x1a0c00580f50086 0x4d423b88670d4e 0xe2408a4037806e) (w 0x4c409a84650836 0x7b41e380eb0e8e 0x13c0c98037005e 0x193c00f858f08ee))) (q (q (w 0x223400c88890c86 0x1d408f800b0baa 0x41200dc0150036 0x5c200dc01b0302) (w 0xc036890d08c6 0x2a540ef83511056 0x1d440c88130062 0x1a9c44488050e6e)) (q (w 0x17542cd867d10ce 0xc600d80150016 0xbd429583c700e9 0x5a40438aaf15ba) (w 0xca41d48740809f 0xdd42cc81cd0d7e 0x13c3f48adb05fe 0x3ac00588191136)))) (q (q (q (w 0x1d84402803102d2 0x1e7c39b88171026 0x66a00dc0150036 0x2abc36b403185ea) (w 0x264417a81b700b2 0x20642cd866f12fa 0xb2c40b881d0f02 0x13e00d80150016)) (q (w 0x73c217820d0635 0x261425d84f501fa 0x1f9c408880b0fea 0x1ae434a859b0cde) (w 0xc14216405980ae 0x322033c0fd0856 0x22a037c7e50356 0xd2c2978047064e))) (q (q (w 0x25f417a806700de 0x175444484bb0072 0x19f4337888d0c66 0x219c34180f50b36) (w 0xe602b8017000a 0x1c941d7843702c1 0xe43f681c50696 0x22343198659029e)) (q (w 0xe6433868301ea 0x4241a580470049 0x175444480390fe6 0x166c33e888d0c66) (w 0x5e02c8057002e 0x963f78b6b0e49 0x219c32c811f002e 0x1bfc2508094802f))))) (q (q (q (q (w 0x5c0b4893d0246 0x6c00a859b0cde 0x293200bc04f0016 0xb5c06780710606) (w 0x1fa40778169064e 0x206440e878115b6 0x205c4098761100a 0x222433e80170e6e)) (q (w 0x2c02785d50b36 0x282a00bc075002a 0xd0c0ef83a30062 0x1b544968591155e) (w 0xc6405880d0976 0xd0c4b783c51029 0x28e455783a5073e 0x208c5b586dd0b66))) (q (q (w 0x1a9c2ea86110ed6 0x219c2cd867d0062 0x1c1416640398016 0x274c17a805f0256) (w 0x35405c88750ba2 0x9ac59e80fb036e 0x2ac141815701ba 0x28455780cb036a)) (q (w 0xd4400140479516 0x11dc49685911122 0xe25d859b0cfa 0x20aa027c0470db2) (w 0x2a2c557803b00f6 0xac409380628077 0xe64001405783be 0xc435c8695009e)))) (q (q (q (w 0xe4005859b0cfa 0x28e42a588148007 0x207c23b858f1256 0xc401c80030ece) (w 0x166c30886a70cfa 0xe00585d510ce 0x12d2018caaf0195 0x23a4362857500a6)) (q (w 0xc32c867d0e7a 0x2c433859b0072 0x1c01d889a8007 0x105414180dc8073) (w 0x13e0508079032e 0x5c00580390005 0xea001c0150036 0x206436b800b008e))) (q (q (w 0xc39b8817100a 0x5c00580150072 0xbdc3b240038036 0x289417f822701b6) (w 0x20343f787ff075e 0x1754444876b105a 0x193c32186330cb2 0x219c34180f5111a)) (q (w 0x1f5401b802c802f 0x7c2cd867d0976 0x6e4338659004a 0x6c3f68043025d) (w 0x2c5200dc11f003e 0xb41068b7b00ae 0x963f28727146e 0xc9c1bc801d0b39)))))) (q (q (q (q (q (w 0xb5c39284990956 0xebc4c2834b021a 0x19f434a80f5004a 0x1a0c35386330c9e) (w 0x5c00f88890cb2 0x22342cd86b90036 0x5408f85d510ce 0x33a00bc00b0006)) (q (w 0x6e1a584bb0b8e 0xbfc1e3834b0d7d 0x48c2db86ff020a 0x6a00ec169127a) (w 0x173c319867d05ae 0x1fa444683270b36 0x205c402881915b6 0xc00e80170e6e))) (q (q (w 0xe03a80150016 0x54a00bc47915d1 0x1cfc398873514c2 0x1eac36f87a68037) (w 0x7e03081c8803b 0x9636181790019 0xae2ea802b0d95 0x2ba457d834b0ba5)) (q (w 0xde4c986d2805b 0x13201cc0f702e1 0x17b452a88c5078e 0xee4468643005e) (w 0xbd4299819709e1 0x76401780e50076 0x14ca021c00b0992 0x34557803b05ea)))) (q (q (q (w 0x76400a80431136 0x1d400584c90006 0xc05280fa8077 0x2042021c00b0992) (w 0x29f4301892305da 0x642ea8611071a 0x15a448180f0808f 0x28c13e84f300da)) (q (w 0x209433d404d8006 0x11b444f822f032a 0xbd402681b7021e 0x10bc21f830f05be) (w 0xc07a814f0efa 0x17ec44686330992 0x219c34e86830baa 0x2042026c277002a))) (q (q (w 0x11c02687f303e2 0x4440aa8019005e 0x22c403c8003002a 0x11e005803b111a) (w 0x6c04f81b7164d 0x5a44e680151336 0x10c0028047000e 0x17542cd85fb0cfa)) (q (w 0xec0ef80030992 0x20aa002c0750016 0xee1c6827701f2 0x10e03f803d08d9) (w 0x10c012c025014d 0x70400e850b0076 0x18c08380750562 0x76001800b000a))))) (q (q (q (q (w 0x7201dc3d10f3d 0x21c0ba404780fa 0x248401b404d8006 0x1b1407582610be6) (w 0x1b2c26481d9005e 0x13401980110062 0x540e0850b036e 0x741068003029a)) (q (w 0xde00584c9008e 0x3e4368889f1339 0x18cc41580f300da 0x6dc2ea85fb111a) (w 0x5d426480030a16 0x132400180a5041a 0x180c4c288ca809b 0x109c217802104b6))) (q (q (w 0x83402680bb0166 0x142c0db85d50bf6 0xea010c4c90006 0x26ba01dc0e502aa) (w 0x13612d826101d6 0x834010803b005d 0x22c40238015003a 0xdc2ea85fb111a)) (q (w 0x11c00181c10016 0x142c0db804c8043 0x2c26485d50bf6 0x5a400e820d0006) (w 0xc0e08021139a 0x14ca00ec075008e 0x1241898693032e 0x75c27385328043)))) (q (q (q (w 0x79c3cc40378092 0x1e7431b87088077 0x11e39487a70f32 0x13639a847f15d1) (w 0x1e7a029c0eb13a5 0x3ac13c8709002e 0x7200bc02f13a6 0xba02bc0050186)) (q (w 0x7643a5860500a6 0x18402a84c9029a 0x11fc2d34059824e 0x14c3d3879d0a3e) (w 0xbc02c80a7009a 0x49c001826303b2 0x2c2648005003a 0x1540ba405380ae))) (q (q (w 0xe202cc00300c2 0x173c002801d024e 0x164381405f911a 0x874017840503fe) (w 0x17c39f87350e62 0x15c029888d0c9e 0x49c001800b0992 0x7c0124053803a)) (q (w 0x160298005003a 0x20406881dd0d01 0x76093806100aa 0x15aa002c00500e9) (w 0x14083809b03b6 0x2ce42f640058006 0xbc2bf801f885e 0x40c1b18034804b))))))))) (q (q (q (q (q (q (w 0xbd4012841f048e 0xcc03d803715ba 0x8403c81fd082a 0x13240018005002a) (w 0x15641f040258092 0xd60198251017a 0xd201bc5d10d89 0x35406f841f0182)) (q (w 0x940368aaf006e 0x105403b80150042 0xc02484c903fa 0x942010c00500f2) (w 0x10ac216856f015e 0x116c2bd40258066 0x31c060824f03a6 0x13a427f8025006a))) (q (q (w 0x12426481fd082a 0x1403b801500f2 0x107405e40258006 0x15e42bf824f129a) (w 0x1054019802509ce 0x1402484c903fa 0xff2012c0790006 0x223445886ef0da2)) (q (w 0x1c440388332806b 0x65401f8399006a 0x274c2e8864f0d2a 0x223435c803b00ba) (w 0x22dc01781030036 0x13a427f856f03a6 0x5404e822f03be 0x2a406a802100ee)))) (q (q (q (w 0x13240fe84150ab2 0x1403c80030092 0x139c4af857e806b 0x940548251006a) (w 0x7f420a80770066 0x1403c80030992 0xea012c0490042 0xd600d85d51552)) (q (w 0xde274833f0855 0xdc27382d510fd 0xde46080bd07ae 0xfe274833f0d75) (w 0xdc01f84e7046d 0x107c1238035005e 0x77c0db802504e2 0x105400a803300f6))) (q (q (w 0xc02484c903fa 0x96010800500f2 0x640bf89030de1 0x223408885cf0c66) (w 0x6602481df0036 0x10542bd824f011a 0x1e402484c903fa 0x1b40018005002a)) (q (w 0xde22a8018806b 0x1ec01a8ae30031 0x6201ac06d002a 0x21401b8035083e) (w 0x75c4cd82f500da 0x54010802509e2 0x12426480fb00f6 0x6603c8003000a))))) (q (q (q (q (w 0xa00fc01f005d 0x8602484c9047e 0x136457285590a45 0x61c44d80c5007a) (w 0xc002877b0df2 0x442012c1770066 0x1ac00680150302 0x8407d8019004a)) (q (w 0x12426481fd082a 0x3603c8003000a 0x6601780170099 0x3fa006c05b0019) (w 0x692010c55d0ec6 0x18f2012c19d0a7a 0x945688b7513d2 0x2c00082b101a6))) (q (q (w 0xc00a800d0382 0x9404381a6804b 0x24c08d8966804b 0x244008807f00c6) (w 0xac36240358626 0x34c031820d0062 0x704008802f0382 0x340018005006a)) (q (w 0x247405a402b804a 0x23fc21786c510e2 0xc00284cb00a2 0x8c36240358062) (w 0xc4415806d0047 0x7040088035005e 0x540158003001a 0x21c405a402b804a)))) (q (q (q (w 0x14447f80270d8a 0x9e00180050626 0xbcc0368aaf0045 0x40c22b801f05ea) (w 0x9c01780d9017a 0x914126857b085e 0x18c158803d0496 0x9401580330016)) (q (w 0x7e00a800d000a 0x632000c0d30001 0x56c0b183810202 0x109c22a835300d2) (w 0xea011c07f000a 0x3b4066402580ca 0x6c10e8261008a 0x17ec01287230e52))) (q (q (w 0x6dc44685d50c9e 0x2b4011802f1336 0x18c049820d0236 0x404e801100fe) (w 0x54400584c90382 0x7c00a800d0006 0x1b442d986d68003 0xb1c0d2819d0cbe)) (q (w 0x104479402391fe 0x1b40b8884d0112 0x2dec0118011033a 0x1a9c44685cf0562) (w 0x4612b88ff10ce 0x12cc011c8f30295 0x24c08d8427085e 0x23fc12b801100c6)))))) (q (q (q (q (q (w 0x3400181c10002 0x7c005888d1162 0x440314027802a 0x70400f80150002) (w 0x4600680030016 0x6c10e80450115 0x984012809d01da 0x6dc008820d0456)) (q (w 0x193c2fd802f1336 0x11c44685d5004e 0xc000800b0992 0x622000c01f002a) (w 0x232407f808f09ce 0x4600180050af2 0x266c0db802504ad 0x17542fd8011005e))) (q (q (w 0x8340198243047a 0x54001803d00c6 0x34000800b020e 0x60c3484011803e) (w 0x2c2013c42f1192 0x1d1c00d821d008a 0x1b4013802f0732 0x9342bd82d11056)) (q (w 0x11c11782b1048a 0x1844446864f0b9e 0x6e35c86950baa 0x23fc12b88710045) (w 0x90c11e857b085e 0x44005801b00c6 0x1400a801f0002 0x3ac2b64001801a)))) (q (q (q (w 0x1d2c26b8605005e 0xc03080550042 0x400a800b0992 0x6e33a80208023) (w 0x12c00c80170e05 0x132400a80110036 0x409380030016 0xd2c4d384a68023)) (q (w 0x66430286810c96 0x18402a808101a2 0xe200bc1270006 0xd8200cc88d0b9e) (w 0x6439a870308fe 0x132400b888d0c9e 0x5400881270016 0x622000c00d0002))) (q (q (w 0x94082401182fa 0x6dc0218063041a 0x1be40b485d50bf6 0x70400a81a91336) (w 0x4003800b0992 0x5e001800d0022 0x74388802d0e29 0x2c0d4888d0c9e)) (q (w 0x1c00b8127002a 0x34008800102d2 0x622000c0750006 0x404d81d7009e) (w 0x24000c003000a 0x1616d80008007 0x2003c00f0001 0xb7400040098026))))) (q (q (q (w 0x3e3a88000801b 0xa2008c7d30001 0xe00380030012 0x428780830239) (w 0x752003c005020e 0x1ccc133886b07e6 0x4d41d683a90602 0xd2c5438499072a)) (q (w 0x173c17b863301d6 0x3c446864f0c86 0x1e5c3e480f70022 0x2c28780070fb6) (w 0x1f1439780150f9a 0x41c00280030002 0x1f343a280748007 0x1f6c4b98679002a))) (q (w 0xc3eb87c50016 0x141d180038002 0x2abc0014005801a 0x1b3c0004003800a) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h24 h31 h32 h55 h56 h59 h62 h79 h112 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1176 u88 88) u95 95),(R u98 Z2154 98),Z3595⟩,⟨Z345,Z1423,(R u62 Z2341 62),Z3823⟩,⟨(R Z560 u79 79),Z1764,Z2682,Z3938⟩,⟨(R u32 Z787 32),(R u98 Z1948 98),(R u127 (R u125 Z3161 125) 127),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1264,Z2205,Z3644⟩,⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3861⟩,⟨Z615,Z1799,(R u62 Z2761 62),Z3959⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R (R Z2009 u111 111) u119 119),Z3319,Z4042⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1322 82),Z2236,Z3719⟩,⟨Z488,Z1532,Z2513,(R Z3895 u8 8)⟩,⟨Z651,Z1850,(R Z2962 u123 123),(R Z3978 u79 79)⟩,⟨Z950,Z2065,Z3424,Z4062⟩⟩,⟨⟨Z277,(R (R Z1367 u31 31) u59 59),Z2283,Z3763⟩,⟨Z524,(R u98 (R u65 Z1695 65) 98),(R (R Z2619 u55 55) u59 59),(R Z3916 u8 8)⟩,⟨Z721,Z1892,Z3085,(R Z3999 u112 112)⟩,⟨Z1043,Z2111,Z3505,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2166,Z3615⟩,⟨Z380,Z1430,(R u62 Z2345 62),Z3829⟩,⟨Z565,Z1770,Z2700,Z3944⟩,⟨Z814,Z1962,(R u127 (R u125 Z3165 125) 127),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1277,(R Z2220 u123 123),Z3663⟩,⟨(R u65 Z434 65),(R u125 Z1491 125),Z2440,Z3874⟩,⟨Z621,(R u34 Z1810 34),(R u56 (R u24 Z2875 24) 56),(R Z3964 u79 79)⟩,⟨(R u82 Z906 82),(R u56 Z2014 56),Z3325,Z4047⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1329 82),Z2245,Z3733⟩,⟨Z497,(R u32 (R u24 Z1617 24) 32),Z2539,(R (R Z3900 u8 8) u23 23)⟩,⟨Z663,Z1860,Z2969,Z3983⟩,⟨Z962,Z2077,Z3462,Z4082⟩⟩,⟨⟨Z293,(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3784⟩,⟨Z530,(R u98 Z1732 98),(R (R Z2641 u119 119) u123 123),(R Z3922 u23 23)⟩,⟨Z726,Z1903,(R (R Z3093 u59 59) u64 64),Z4006⟩,⟨Z1052,Z2116,Z3525,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1242,Z2179,Z3619⟩,⟨(R Z400 u88 88),(R Z1442 u96 96),(R (R Z2376 u112 112) u126 126),Z3833⟩,⟨Z599,Z1781,(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u55 55),(R u62 Z3196 62),(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u20 20),Z4156,(R (R (R Z162 u2 2) u8 8) u20 20),(R (R (R Z162 u2 2) u8 8) u20 20)⟩,(R u18 Z1290 18),Z2224,Z3684⟩,⟨(R u65 Z443 65),Z1500,(R Z2456 u64 64),Z3879⟩,⟨Z631,(R u98 Z1826 98),Z2920,(R Z3969 u79 79)⟩,⟨(R u82 Z912 82),(R u56 Z2025 56),Z3335,Z4053⟩⟩,⟨⟨(R u65 Z231 65),Z1337,Z2257,Z3741⟩,⟨(R Z506 u66 66),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u34 (R u18 Z2560 18) 34),(R Z3906 u8 8)⟩,⟨Z671,Z1872,(R u62 Z2978 62),Z3990⟩,⟨Z967,Z2089,Z3467,Z4088⟩⟩,⟨⟨Z318,Z1394,Z2329,Z3794⟩,⟨Z541,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨(R Z748 u31 31),(R u34 Z1910 34),Z3112,Z4012⟩,⟨Z1064,(R u34 Z2125 34),Z3572,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4136 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1256,(R Z2195 u59 59),Z3635⟩,⟨(R Z404 u88 88),Z1455,(R u63 Z2390 63),Z3849⟩,⟨Z611,Z1792,(R u125 Z2744 125),Z3953⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4038⟩⟩,⟨⟨Z185,(R u18 Z1303 18),Z2230,Z3697⟩,⟨(R u65 Z450 65),(R u62 Z1507 62),Z2488,Z3883⟩,⟨Z639,(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),(R Z3973 u79 79)⟩,⟨Z937,Z2044,Z3351,Z4057⟩⟩,⟨⟨(R u65 Z238 65),Z1349,Z2269,Z3758⟩,⟨Z517,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),(R Z3910 u8 8)⟩,⟨Z716,Z1880,Z3007,Z3995⟩,⟨(R u82 Z1000 82),Z2096,Z3495,Z4093⟩⟩,⟨⟨Z332,Z1404,Z2333,Z3803⟩,⟨Z548,Z1752,Z2655,Z3932⟩,⟨(R u32 Z780 32),(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128),(R Z4018 u23 23)⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3578,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2157 98),Z3596⟩,⟨(R Z347 u79 79),Z1424,Z2342,Z3826⟩,⟨(R Z561 u79 79),Z1765,Z2693,(R Z3940 u79 79)⟩,⟨Z790,(R u98 Z1949 98),(R u127 (R u125 Z3162 125) 127),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4143,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1265,Z2211,Z3651⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),(R u63 Z2399 63),Z3866⟩,⟨Z616,(R u34 Z1800 34),(R u62 (R u56 Z2767 56) 62),(R Z3961 u79 79)⟩,⟨(R u82 Z901 82),(R (R Z2010 u111 111) u119 119),Z3321,Z4043⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),Z2240,Z3722⟩,⟨Z489,Z1534,Z2525,(R Z3896 u8 8)⟩,⟨Z652,Z1852,Z2965,(R Z3979 u79 79)⟩,⟨Z952,Z2067,Z3445,Z4063⟩⟩,⟨⟨Z282,Z1370,Z2285,Z3764⟩,⟨Z525,(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨Z722,Z1893,Z3087,(R Z4000 u112 112)⟩,⟨(R (R Z1044 u22 22) u23 23),Z2112,Z3517,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4127,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1181 u95 95) u119 119),Z2170,Z3616⟩,⟨Z383,Z1436,Z2351,Z3830⟩,⟨Z593,Z1777,Z2706,Z3945⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1965,(R u127 (R u125 Z3166 125) 127),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1285,(R (R Z2221 u111 111) u123 123),Z3670⟩,⟨(R u65 Z437 65),(R u125 Z1492 125),Z2446,Z3875⟩,⟨Z622,(R u34 Z1811 34),(R u56 (R u24 Z2878 24) 56),(R Z3965 u79 79)⟩,⟨(R u82 Z907 82),Z2016,Z3327,Z4048⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1331 82),Z2247,Z3735⟩,⟨Z498,(R u32 Z1618 32),Z2541,(R Z3901 u8 8)⟩,⟨(R Z667 u79 79),Z1866,(R u62 Z2971 62),Z3984⟩,⟨Z963,Z2080,Z3463,Z4083⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3786⟩,⟨Z531,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨Z729,Z1904,(R (R Z3094 u59 59) u64 64),Z4007⟩,⟨Z1053,Z2117,Z3553,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4133 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1247,Z2185,Z3620⟩,⟨Z401,(R Z1446 u96 96),Z2384,Z3835⟩,⟨Z600,Z1789,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u55 55),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4034⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,(R u18 Z1293 18),Z2226,Z3686⟩,⟨(R u65 Z446 65),(R u32 Z1501 32),(R Z2458 u64 64),Z3880⟩,⟨Z632,(R u98 Z1827 98),Z2921,(R Z3970 u79 79)⟩,⟨(R u82 Z914 82),(R u56 Z2028 56),Z3337,Z4054⟩⟩,⟨⟨(R u65 Z232 65),Z1341,Z2258,Z3745⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2561 18) 34),(R Z3907 u8 8)⟩,⟨Z702,Z1874,Z2989,Z3992⟩,⟨Z969,Z2091,Z3488,Z4089⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u32 Z1395 32),Z2330,Z3799⟩,⟨Z542,(R u98 (R Z1745 u66 66) 98),Z2647,Z3929⟩,⟨(R Z749 u31 31),(R u34 Z1916 34),Z3113,Z4013⟩,⟨Z1065,(R u34 Z2128 34),Z3574,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4138 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1259,(R Z2196 u59 59),Z3639⟩,⟨(R Z405 u88 88),Z1464,(R u63 Z2392 63),Z3854⟩,⟨Z612,Z1794,(R Z2749 u119 119),Z3954⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2005 u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4039⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1306 18),Z2231,Z3703⟩,⟨(R u65 Z452 65),(R u62 Z1510 62),Z2499,Z3884⟩,⟨Z640,(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),(R Z3974 u79 79)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z2058 u112 112) u120 120),Z3382,Z4058⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),(R Z2271 u112 112),Z3759⟩,⟨Z518,(R u98 (R u65 Z1689 65) 98),Z2594,(R Z3912 u8 8)⟩,⟨Z718,Z1881,(R Z3016 u126 126),Z3996⟩,⟨(R u82 Z1011 82),Z2102,Z3496,Z4094⟩⟩,⟨⟨Z333,(R u32 Z1406 32),(R u62 Z2335 62),Z3805⟩,⟨Z554,Z1754,(R u56 Z2664 56),Z3934⟩,⟨Z781,(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),(R Z4020 u23 23)⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3579,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1178 u88 88) u119 119),(R u98 Z2160 98),Z3613⟩,⟨(R Z348 u79 79),Z1428,(R u62 Z2343 62),Z3827⟩,⟨(R Z563 u79 79),Z1766,(R Z2696 u120 120),Z3941⟩,⟨(R u32 Z793 32),Z1955,(R u127 (R u125 Z3163 125) 127),(R (R Z4025 u23 23) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1267,(R (R Z2217 u111 111) u123 123),Z3654⟩,⟨(R u1 Z424 1),Z1481,(R u63 Z2401 63),Z3868⟩,⟨Z617,(R u34 Z1801 34),(R u56 Z2871 56),(R Z3962 u79 79)⟩,⟨(R u82 Z902 82),Z2011,Z3323,Z4044⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),Z2241,Z3726⟩,⟨Z491,(R (R Z1548 u96 96) u126 126),Z2537,(R (R Z3897 u8 8) u79 79)⟩,⟨Z653,Z1854,(R u62 Z2966 62),(R Z3981 u23 23)⟩,⟨Z960,Z2070,Z3446,Z4080⟩⟩,⟨⟨Z287,Z1375,(R Z2297 u61 61),Z3773⟩,⟨Z528,(R u34 (R Z1729 u2 2) 34),Z2623,(R Z3919 u79 79)⟩,⟨Z723,Z1894,Z3091,Z4002⟩,⟨(R (R Z1046 u22 22) u23 23),Z2114,Z3521,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4128,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1235,Z2172,Z3617⟩,⟨Z384,Z1440,Z2362,Z3831⟩,⟨Z594,Z1778,Z2710,Z3947⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1971,(R (R u125 Z3175 125) u126 126),(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨(R u65 Z440 65),(R u125 Z1493 125),Z2448,Z3877⟩,⟨Z628,(R u34 Z1813 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3967 u79 79)⟩,⟨(R u82 Z909 82),(R u56 Z2017 56),Z3328,Z4051⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1332 82),Z2252,Z3737⟩,⟨Z501,(R u32 (R u24 Z1620 24) 32),(R u34 (R u18 Z2551 18) 34),(R Z3902 u8 8)⟩,⟨(R Z668 u79 79),Z1867,(R u62 Z2972 62),Z3985⟩,⟨Z964,Z2086,Z3464,Z4084⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),(R u125 Z2319 125),Z3787⟩,⟨Z532,(R u98 Z1736 98),(R Z2644 u123 123),Z3924⟩,⟨Z735,Z1905,(R (R Z3096 u59 59) u64 64),Z4008⟩,⟨Z1057,(R u34 Z2119 34),Z3559,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4134 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1248,(R Z2191 u59 59),Z3632⟩,⟨(R Z402 u88 88),Z1447,(R u63 Z2385 63),Z3837⟩,⟨Z605,Z1790,(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u55 55),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4036⟩⟩,⟨⟨⟨Z175,Z4160,Z175,Z175⟩,(R u18 Z1297 18),Z2228,Z3688⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),(R Z2459 u64 64),Z3881⟩,⟨Z633,(R u98 Z1828 98),Z2922,(R Z3971 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2033 u8 8),Z3339,Z4055⟩⟩,⟨⟨(R u65 Z233 65),Z1343,Z2259,Z3749⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2577 82) 98),(R Z3908 u8 8)⟩,⟨Z703,Z1875,Z2994,Z3993⟩,⟨(R u82 Z998 82),Z2093,Z3491,Z4090⟩⟩,⟨⟨Z329,(R u32 Z1400 32),Z2331,Z3800⟩,⟨Z546,Z1746,(R u56 Z2652 56),Z3930⟩,⟨(R Z750 u31 31),(R u34 Z1917 34),Z3117,Z4014⟩,⟨Z1074,(R u34 Z2131 34),Z3575,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4139 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1260,Z2198,Z3641⟩,⟨Z406,(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3858⟩,⟨Z613,Z1795,Z2753,Z3955⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2006 u111 111),Z3317,Z4040⟩⟩,⟨⟨Z194,(R u82 Z1316 82),Z2233,Z3704⟩,⟨Z455,(R u62 (R u32 Z1513 32) 62),Z2511,Z3885⟩,⟨Z643,(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨Z948,(R (R Z2063 u112 112) u120 120),Z3384,Z4059⟩⟩,⟨⟨Z244,(R (R Z1364 u31 31) u59 59),Z2276,Z3760⟩,⟨Z519,(R u98 (R u65 Z1692 65) 98),(R (R Z2615 u55 55) u59 59),(R Z3913 u8 8)⟩,⟨Z719,Z1882,(R Z3017 u126 126),Z3997⟩,⟨(R Z1021 u88 88),Z2103,Z3498,Z4097⟩⟩,⟨⟨Z336,(R u32 Z1407 32),(R u62 Z2337 62),Z3806⟩,⟨Z558,Z1756,(R Z2671 u20 20),Z3935⟩,⟨(R u32 Z783 32),(R u98 Z1942 98),(R Z3121 u123 123),(R Z4021 u23 23)⟩,⟨(R Z1126 u88 88),(R u98 Z2151 98),Z3589,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2161 98),Z3614⟩,⟨(R Z352 u79 79),Z1429,Z2344,Z3828⟩,⟨(R Z564 u79 79),Z1769,(R Z2699 u120 120),Z3942⟩,⟨(R u32 Z796 32),Z1958,(R u127 (R u125 Z3164 125) 127),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨(R u1 Z426 1),(R u125 Z1482 125),(R u63 Z2402 63),Z3873⟩,⟨Z618,(R u34 Z1802 34),(R u56 (R u24 Z2872 24) 56),(R (R Z3963 u23 23) u79 79)⟩,⟨(R u82 Z903 82),Z2013,Z3324,Z4045⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1328 82),Z2242,Z3732⟩,⟨Z495,(R (R Z1552 u96 96) u126 126),Z2538,(R Z3899 u8 8)⟩,⟨Z654,Z1855,Z2968,(R Z3982 u23 23)⟩,⟨Z961,Z2076,Z3460,Z4081⟩⟩,⟨⟨Z288,Z1381,(R Z2299 u61 61),Z3774⟩,⟨Z529,(R u98 Z1730 98),Z2630,Z3920⟩,⟨Z725,Z1901,(R (R Z3092 u59 59) u64 64),Z4005⟩,⟨Z1051,Z2115,Z3524,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1236,Z2174,Z3618⟩,⟨Z397,(R Z1441 u96 96),Z2364,Z3832⟩,⟨Z595,Z1780,Z2719,Z3948⟩,⟨Z830,(R Z1979 u55 55),(R u62 Z3194 62),(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z139,Z4155,Z139,Z139⟩,Z1288,Z2223,Z3682⟩,⟨(R u65 Z441 65),(R Z1494 u95 95),Z2453,Z3878⟩,⟨Z630,Z1824,Z2912,(R Z3968 u79 79)⟩,⟨(R u82 Z910 82),(R u56 Z2019 56),Z3333,Z4052⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1334 82),Z2253,Z3739⟩,⟨Z504,(R u32 (R u24 Z1623 24) 32),(R u34 (R u18 Z2557 18) 34),(R Z3905 u8 8)⟩,⟨(R Z670 u79 79),Z1868,(R u62 Z2977 62),Z3986⟩,⟨Z966,Z2088,Z3465,(R Z4086 u112 112)⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3789⟩,⟨Z536,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨(R Z747 u31 31),(R u34 Z1906 34),Z3111,Z4011⟩,⟨Z1063,(R u34 Z2122 34),Z3560,Z4109⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4135 u112 112),Z88,Z88⟩,Z1251,(R Z2193 u59 59),Z3633⟩,⟨(R Z403 u88 88),Z1453,(R u63 Z2388 63),Z3848⟩,⟨Z607,Z1791,(R (R Z2726 u55 55) u61 61),(R Z3952 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4037⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,(R u18 Z1299 18),Z2229,Z3691⟩,⟨(R u65 Z449 65),(R u62 (R u32 Z1504 32) 62),(R Z2460 u64 64),Z3882⟩,⟨Z634,(R u98 Z1829 98),Z2932,(R (R Z3972 u79 79) u112 112)⟩,⟨Z917,Z2041,Z3341,(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),Z1344,Z2265,Z3756⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2583 82) 98),(R (R Z3909 u8 8) u112 112)⟩,⟨Z705,Z1877,Z2995,Z3994⟩,⟨(R u82 Z999 82),Z2094,Z3493,Z4092⟩⟩,⟨⟨Z330,(R u32 Z1401 32),(R u62 Z2332 62),Z3801⟩,⟨Z547,Z1751,(R u56 Z2653 56),(R Z3931 u112 112)⟩,⟨Z777,(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),(R Z4017 u23 23)⟩,⟨Z1075,(R u34 Z2134 34),Z3577,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1262,Z2200,Z3642⟩,⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),(R u63 Z2396 63),Z3860⟩,⟨Z614,Z1796,(R u62 (R u56 Z2755 56) 62),Z3956⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2008 u111 111) u119 119),Z3318,(R Z4041 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1319 82),Z2235,Z3706⟩,⟨Z486,(R u62 (R u32 Z1516 32) 62),Z2512,Z3886⟩,⟨Z650,(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),(R Z3976 u79 79)⟩,⟨Z949,Z2064,Z3385,Z4060⟩⟩,⟨⟨Z275,(R (R Z1366 u31 31) u59 59),Z2281,Z3762⟩,⟨Z522,(R u98 (R u65 Z1694 65) 98),(R (R Z2616 u55 55) u59 59),(R Z3915 u8 8)⟩,⟨Z720,Z1887,Z3071,Z3998⟩,⟨Z1023,Z2106,Z3500,Z4098⟩⟩,⟨⟨Z342,(R u32 Z1413 32),(R u62 Z2339 62),Z3808⟩,⟨(R Z559 u79 79),Z1763,Z2681,Z3937⟩,⟨Z784,(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),(R Z4022 u23 23)⟩,⟨Z1167,(R u98 Z2152 98),Z3591,Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
