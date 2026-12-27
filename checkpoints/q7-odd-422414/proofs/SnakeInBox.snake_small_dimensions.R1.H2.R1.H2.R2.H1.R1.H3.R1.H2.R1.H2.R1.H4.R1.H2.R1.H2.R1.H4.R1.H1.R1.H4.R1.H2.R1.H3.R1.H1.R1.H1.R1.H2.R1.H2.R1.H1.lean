import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3457387) (lf 155659) (lf 155659)) (lf 123708011454623) (lf 5973352521) (lf 128108608643271)) (node (node (lf 113809185431691) (lf 126454038577176) (lf 113809185431691) (lf 113809185431691)) (lf 129204227498123) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 17044108140563) (lf 16644333688) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827497320592) (lf 5973401623) (lf 8120901689)) (node (node (lf 85835946946058649289785356) (lf 138552290541646) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570860061) (lf 123709890978005) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 417827) (lf 99740291233316286277107722) (lf 136904835915945)) (node (node (lf 1187857) (lf 10469810204) (lf 1187857) (lf 1187857)) (lf 7315365933) (lf 114912858316945) (lf 7852679219)) (node (node (lf 48932092846101) (lf 16644423800) (lf 48932092846101) (lf 48932092846101)) (lf 3825639475) (lf 66526963769369) (lf 16846250171)) (node (node (lf 8117414155484147122316) (lf 133055537627226) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 9298167940976811344076) (lf 3375425))) (node (node (node (lf 900812294652559497) (lf 9663963152) (lf 900812294652559497) (lf 900812294652559497)) (lf 11745435815) (lf 7315497035) (lf 130307900334251)) (node (node (lf 7674638256168252833928) (lf 119857371365406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96218744414351) (lf 8855378520966094717072) (lf 2007157)) (node (node (lf 17044376608779) (lf 12885450816) (lf 17044376608779) (lf 17044376608779)) (lf 1458342) (lf 1558296054712582170) (lf 1139548161054572732)) (node (node (lf 999887088878010510) (lf 16242221170) (lf 999887088878010510) (lf 999887088878010510)) (lf 106115557105825) (lf 123710025212121) (lf 3359055))) (node (node (node (lf 7453250302387237781643) (lf 136349106503696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653543) (lf 1504246261309063238) (lf 110016382146554406048989228)) (node (node (lf 14161207443) (lf 13825064995) (lf 14161207443) (lf 14161207443)) (lf 97318524526737) (lf 5973385299) (lf 9150688575524852891828)) (node (node (lf 120407060603027) (lf 15435874371) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 1810525) (lf 3457297)) (node (node (lf 35736342732817) (lf 138554572243056) (lf 35736342732817) (lf 35736342732817)) (lf 1876181) (lf 106994141352965631956762658) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 14564270279) (lf 127558852821158)) (node (node (lf 96217938927759) (lf 136349643374616) (lf 96217938927759) (lf 96217938927759)) (lf 129205167022219) (lf 62127843434569) (lf 1657386792527921200)) (node (node (lf 47830836371463) (lf 12886327360) (lf 47830836371463) (lf 47830836371463)) (lf 32439150206995) (lf 12617969311018801217558) (lf 16712106200)) (node (node (lf 86322065875085) (lf 1876054) (lf 86322065875085) (lf 86322065875085)) (lf 68723839311901) (lf 139103053766869) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 114908697059465) (lf 131951865233436) (lf 114908697059465) (lf 114908697059465)) (lf 11611234445) (lf 132506252353743) (lf 138005152948403)) (node (node (lf 119307280507029) (lf 113262180548666) (lf 119307280507029) (lf 119307280507029)) (lf 3825639445) (lf 136903762026649) (lf 1711436585663037532)) (node (node (lf 1288047087694594062) (lf 15369764960) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 139100905906333) (lf 15101321423) (lf 3522881))) (node (node (node (lf 2885902347) (lf 105562780467216) (lf 2885902347) (lf 2885902347)) (lf 15503532199) (lf 7315628109) (lf 138004481728683)) (node (node (lf 3422724115) (lf 126454441230366) (lf 3422724115) (lf 3422724115)) (lf 96768768655502) (lf 1728595) (lf 112434528969722038816768052)) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542169) (lf 122610379350171) (lf 2056415)) (node (node (lf 18144022470673) (lf 16913309820) (lf 18144022470673) (lf 18144022470673)) (lf 12953452704) (lf 123710025179297) (lf 3539279))) (node (node (node (lf 95118293049483) (lf 10200834072) (lf 95118293049483) (lf 95118293049483)) (lf 15637815465) (lf 114912858300615) (lf 132507057873069)) (node (node (lf 15944596496403) (lf 14630469667) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 14564368595) (lf 991335)) (node (node (lf 102815008776339) (lf 16643981379) (lf 102815008776339) (lf 102815008776339)) (lf 138001260109995) (lf 53332555816989) (lf 3375389)) (node (lf 53328528744465) (lf 56630151028807) (lf 1089999767986790562) (lf 3490145)))) (node (node (node (node (lf 89070240874630) (lf 3457393) (lf 89070240874630) (lf 89070240874630)) (lf 123705863905425) (lf 14027399305) (lf 62129454243913)) (node (node (lf 113810124955787) (lf 11678220316) (lf 113810124955787) (lf 113810124955787)) (lf 8633913990596238000266) (lf 62127843434513) (lf 132507057856689)) (node (node (lf 10671562903) (lf 14631157850) (lf 10671562903) (lf 10671562903)) (lf 16308936883) (lf 53332287348809) (lf 16980599027)) (node (node (lf 103914654638221) (lf 16241279062) (lf 103914654638221) (lf 103914654638221)) (lf 139101174472891) (lf 139103053766813) (lf 3195187))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (lf 1482915) (lf 129206509461643) (lf 1925227)) (node (node (lf 114910844559501) (lf 10603487262) (lf 114910844559501) (lf 114910844559501)) (lf 15906250925) (lf 123709085556881) (lf 138005018599635)) (node (node (lf 720660063086346376) (lf 12483076154) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685058227) (lf 136903761928345) (lf 139105067245789)) (node (node (lf 88521357615247) (lf 133055940280416) (lf 88521357615247) (lf 88521357615247)) (lf 9298023808194401632412) (lf 14966972575) (lf 3227973))) (node (node (node (lf 11476770955) (lf 119856431841296) (lf 11476770955) (lf 11476770955)) (lf 127005338427527) (lf 13758980237) (lf 1126029664987136170)) (node (node (lf 5570256915) (lf 136350046027806) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 102158438002440724053245970) (lf 139104664576213)) (node (node (lf 50031738707987) (lf 131954281152576) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023577) (lf 122610245066955) (lf 3227907)) (node (node (lf 35736342749209) (lf 136354877866086) (lf 35736342749209) (lf 35736342749209)) (lf 811075) (lf 123709890896033) (lf 3539287))) (node (node (node (lf 918828891648401546) (lf 105563317338136) (lf 918828891648401546) (lf 918828891648401546)) (lf 58827831877675) (lf 113813078204559) (lf 139104396091597)) (node (node (lf 99516071190675) (lf 1876131) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 14832836821) (lf 843863)) (node (node (lf 120409073868947) (lf 123159127523406) (lf 120409073868947) (lf 120409073868947)) (lf 1126003273486385306) (lf 51133398229021) (lf 3359007)) (node (lf 88521357631633) (lf 113812943986823) (lf 958565) (lf 3195235)))) (node (node (node (node (lf 4764852231) (lf 3178869) (lf 4764852231) (lf 4764852231)) (lf 8265006124671624773776) (lf 1663051) (lf 136905372803303)) (node (node (lf 113811198697607) (lf 113260167282716) (lf 113811198697607) (lf 113811198697607)) (lf 7315234859) (lf 53331750363153) (lf 132506990739632)) (node (node (lf 711652314142883974) (lf 15436464230) (lf 711652314142883974) (lf 711652314142883974)) (lf 16308920467) (lf 66526426882073) (lf 16846315755)) (node (node (lf 6936696433977169445004) (lf 14630559834) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021037) (lf 123709890863261) (lf 3391803))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 1482925) (lf 1053955576194228362) (lf 1630362445917274154)) (node (node (lf 6493974569610265067656) (lf 105563719991326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8707709976289488486540) (lf 132505178546321) (lf 1126034063570518194)) (node (node (lf 972865490711134344) (lf 131953878499386) (lf 972865490711134344) (lf 972865490711134344)) (lf 16443220149) (lf 51133398278219) (lf 139104664527037)) (node (node (lf 122606218076311) (lf 15436914790) (lf 122606218076311) (lf 122606218076311)) (lf 1441187618913452080) (lf 1585320401323098192) (lf 3408201))) (node (node (node (lf 13624270987) (lf 126453501706256) (lf 13624270987) (lf 13624270987)) (lf 3288670217) (lf 15906611405) (lf 1941613)) (node (node (lf 12013707411) (lf 12482723875) (lf 12013707411) (lf 12013707411)) (lf 62125695639569) (lf 119860996235410) (lf 139104933028021)) (node (node (lf 87421711769739) (lf 13825065027) (lf 87421711769739) (lf 87421711769739)) (lf 1414163272303001642) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 53330676293663) (lf 136355146301546) (lf 53330676293663) (lf 53330676293663)) (lf 1745097) (lf 1013431976714698912) (lf 3473755))) (node (node (node (lf 43432789794827) (lf 119856968712216) (lf 43432789794827) (lf 43432789794827)) (lf 96218878664843) (lf 936862535504150670) (lf 9298240007368016167116)) (node (node (lf 117110136348821) (lf 16107462768) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 14832803989) (lf 8121131097)) (node (node (lf 8043618172539944263826) (lf 128656685744206) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35738222026797) (lf 68725987057741) (lf 3490079)) (node (lf 106113677910169) (lf 126457260597382) (lf 2007269) (lf 3342697))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506539) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521223381137) (lf 7047159881) (lf 128108608643239)) (node (node (lf 87420906365063) (lf 128653061865496) (lf 87420906365063) (lf 87420906365063)) (lf 102816082649227) (lf 53331750412365) (lf 1974385)) (node (node (lf 17044108140551) (lf 16912449571) (lf 17044108140551) (lf 17044108140551)) (lf 8855301943827497287824) (lf 5839151175) (lf 136905641238745)) (node (node (lf 85837127663781805736280084) (lf 14630469718) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 123709890977997) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3277175) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 120410416455883) (lf 136905372803273)) (node (node (lf 26940249612303) (lf 15369207836) (lf 26940249612303) (lf 26940249612303)) (lf 7315234829) (lf 123709085573321) (lf 64329148424243)) (node (node (lf 84628054252200188107210772) (lf 16912859260) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3557187605) (lf 103972048106303450790821912) (lf 16846119099)) (node (node (lf 8117414157133615890572) (lf 136354072559706) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 8265136760400524181660) (lf 3408193))) (node (node (node (lf 1006739467) (lf 10939924496) (lf 1006739467) (lf 1006739467)) (lf 96218610196615) (lf 6241787981) (lf 138004616011947)) (node (node (lf 1204243) (lf 123155906297886) (lf 1204243) (lf 1204243)) (lf 792729753094504590) (lf 8855446076609906966672) (lf 68727597867123)) (node (node (lf 32437673631771) (lf 113262583201856) (lf 32437673631771) (lf 32437673631771)) (lf 1458326) (lf 1558295504352788506) (lf 1139548160517701820)) (node (node (lf 999886538786652302) (lf 16643981413) (lf 999886538786652302) (lf 999886538786652302)) (lf 12953551024) (lf 123710025212113) (lf 3408207))) (node (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (lf 11342766217) (lf 1504246261309063182) (lf 110016824881924623227781164)) (node (node (lf 12013756563) (lf 13825761358) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 7852433491) (lf 9298262528114529304756)) (node (node (lf 102814874558603) (lf 15704342595) (lf 102814874558603) (lf 102814874558603)) (lf 103916399648923) (lf 53332555817045) (lf 3277077)) (node (node (lf 53328528777233) (lf 136355683172466) (lf 53328528777233) (lf 53328528777233)) (lf 125358554317000) (lf 133606435250403) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (lf 123705863938193) (lf 15638012103) (lf 127558852591782)) (node (node (lf 113810124972175) (lf 138548666662936) (lf 113810124972175) (lf 113810124972175)) (lf 6862972516324592599178) (lf 44535523123217) (lf 1657386792527724592)) (node (node (lf 87421443301523) (lf 1425475) (lf 87421443301523) (lf 87421443301523)) (lf 11289920812058490978322) (lf 1777753) (lf 136905574121688)) (node (node (lf 103914386186389) (lf 15435874390) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187765) (lf 121510733455517) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1859747) (lf 129206375243915) (lf 8855486620552901755048)) (node (node (lf 114909770817679) (lf 133051376877596) (lf 114909770817679) (lf 114909770817679)) (lf 15906218155) (lf 123709085573265) (lf 134706483716307)) (node (node (lf 119307817394327) (lf 12482953274) (lf 119307817394327) (lf 119307817394327)) (lf 7852204085) (lf 136904298930377) (lf 1711436585663037500)) (node (node (lf 1288047087694561294) (lf 126458870415456) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 7084401006900703232156) (lf 15101321375) (lf 3547567))) (node (node (node (lf 5033517067) (lf 9664225296) (lf 5033517067) (lf 5033517067)) (lf 127004935774343) (lf 14027432139) (lf 129207851638955)) (node (node (lf 5570207763) (lf 128653464518686) (lf 5570207763) (lf 5570207763)) (lf 96218677297294) (lf 50033618231379) (lf 139104933028083)) (node (node (lf 32437673615379) (lf 15369502784) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023605) (lf 121510733439179) (lf 2048222)) (node (node (lf 35736342749213) (lf 128658296356966) (lf 35736342749213) (lf 35736342749213)) (lf 581699) (lf 123710025113761) (lf 3342675))) (node (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (lf 15637749897) (lf 114912858300559) (lf 139104127639757)) (node (node (lf 46731190542357) (lf 14631067738) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 14832804051) (lf 991319)) (node (node (lf 120407194820755) (lf 16912449603) (lf 120407194820755) (lf 120407194820755)) (lf 846779546229620890) (lf 68725718605909) (lf 3391773)) (node (lf 53330676293657) (lf 56630687948871) (lf 827491) (lf 3514795)))) (node (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 123708011454617) (lf 15638143177) (lf 66528037642313)) (node (node (lf 113811198697611) (lf 102265050841116) (lf 113811198697611) (lf 113811198697611)) (lf 1417261) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 10268893319) (lf 15033811040) (lf 10268893319) (lf 10268893319)) (lf 133603213615283) (lf 66526963769431) (lf 16980599019)) (node (node (lf 121506572181645) (lf 16643981398) (lf 121506572181645) (lf 121506572181645)) (lf 103916399665309) (lf 139103322218709) (lf 3326259))) (node (node (node (lf 110511187370119) (lf 3473789) (lf 110511187370119) (lf 110511187370119)) (lf 1417385) (lf 129207314768011) (lf 59930564976683)) (node (node (lf 114909770817673) (lf 10940039198) (lf 114909770817673) (lf 114909770817673)) (lf 12684992653) (lf 132505178579089) (lf 138005018599603)) (node (node (lf 7969714099905612644488) (lf 15369453626) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170901) (lf 1117015867454554312) (lf 139105067245757)) (node (node (lf 88521357582479) (lf 136354475212896) (lf 88521357582479) (lf 88521357582479)) (lf 9298010295745849426076) (lf 1008928926708908190) (lf 3260741))) (node (node (node (lf 13624254603) (lf 123154966773776) (lf 13624254603) (lf 13624254603)) (lf 15503515783) (lf 14832771277) (lf 1062978719843958954)) (node (node (lf 5570453523) (lf 138549069316126) (lf 5570453523) (lf 5570453523)) (lf 62125695672337) (lf 133605361361107) (lf 139104664576181)) (node (node (lf 50031738707979) (lf 133053792796736) (lf 50031738707979) (lf 50031738707979)) (lf 11511308765289616048152) (lf 122610245066907) (lf 3293443)) (node (node (lf 53328528793625) (lf 138553901154406) (lf 53328528793625) (lf 53328528793625)) (lf 696393) (lf 123709622460577) (lf 3211609))) (node (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (lf 10994520700901422022666) (lf 122609439694991) (lf 139104396091565)) (node (node (lf 99516339658901) (lf 15435874339) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 16443449557) (lf 1684412238985478230)) (node (node (lf 120409073868939) (lf 13825253454) (lf 120409073868939) (lf 120409073868939)) (lf 1126002723126591642) (lf 68725718605853) (lf 3408159)) (node (lf 106113677910173) (lf 127007083520135) (lf 1876195) (lf 3309923)))) (node (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (lf 8265006124671624741008) (lf 50033081294923) (lf 132506789404873)) (node (node (lf 113811198828687) (lf 10469687324) (lf 113811198828687) (lf 113811198828687)) (lf 4094042157) (lf 62128917192721) (lf 132506990543024)) (node (node (lf 1253401) (lf 15704899690) (lf 1253401) (lf 1253401)) (lf 133603213598867) (lf 53332287332377) (lf 16846315739)) (node (node (lf 8117288054694580748428) (lf 15369715802) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021021) (lf 139103322218653) (lf 3506491))) (node (node (node (lf 110512261243017) (lf 83572547584016) (lf 110512261243017) (lf 110512261243017)) (lf 1876141) (lf 1053962173263995018) (lf 1630361895557480490)) (node (node (lf 7674566190327676371080) (lf 10603749406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524510375) (lf 132506252353681) (lf 1126034063570387122)) (node (node (lf 972865490711117960) (lf 133053390143546) (lf 972865490711117960) (lf 972865490711117960)) (lf 16443154581) (lf 50033349713947) (lf 139104664395965)) (node (node (lf 720663361889681550) (lf 16107044965) (lf 720663361889681550) (lf 720663361889681550)) (lf 1441187618913452064) (lf 1585320401323098144) (lf 3162443))) (node (node (node (lf 11476885643) (lf 128652524994576) (lf 11476885643) (lf 11476885643)) (lf 7046832169) (lf 15906480269) (lf 68727060930667)) (node (node (lf 14161191059) (lf 12483584058) (lf 14161191059) (lf 14161191059)) (lf 62126769446929) (lf 133055135768722) (lf 136905641074869)) (node (node (lf 102815008792731) (lf 704579) (lf 102815008792731) (lf 102815008792731)) (lf 1414163272303001626) (lf 9224371956933029609626) (lf 3514795)) (node (node (lf 18143888220177) (lf 138554169589866) (lf 18143888220177) (lf 18143888220177)) (lf 1876169) (lf 1013431976446263456) (lf 3490139))) (node (node (node (lf 43432789794823) (lf 123155503644696) (lf 43432789794823) (lf 43432789794823)) (lf 129204361732267) (lf 999913480378728590) (lf 9298240007368016167084)) (node (node (lf 954862087250813074) (lf 16241279011) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030800529) (lf 16443416725) (lf 8121131065)) (node (node (lf 8043618172539944263818) (lf 131955220676686) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 35738222026781) (lf 53332555702301) (lf 3522847)) (node (lf 123705863954585) (lf 126457663250566) (lf 1892455) (lf 3359083))))) (node (node (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (lf 106113677893785) (lf 99135754527527676485877768) (lf 128108608413863)) (node (node (lf 96216999387271) (lf 131951596797976) (lf 96216999387271) (lf 96216999387271)) (lf 129205167055019) (lf 44535523155985) (lf 62129722499121)) (node (node (lf 47830836387863) (lf 16912769148) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827363070096) (lf 5839151127) (lf 136905574121688)) (node (node (lf 85837127663781805736280076) (lf 15033172054) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 139103322218715) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3342711) (lf 11208417415) (lf 11208417415)) (lf 1368227) (lf 129206509478091) (lf 136905372803241)) (node (node (lf 44533509398541) (lf 126454307012636) (lf 44533509398541) (lf 44533509398541)) (lf 11879686315) (lf 132505178595529) (lf 7718199347)) (node (node (lf 84628054252200188107210760) (lf 105565599039546) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7852171315) (lf 136904298930389) (lf 9298289549712696230074)) (node (node (lf 1302559) (lf 138553095848026) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 9298154428528259072156) (lf 3473729))) (node (node (node (lf 1812062219) (lf 11678122000) (lf 1812062219) (lf 1812062219)) (lf 127005338443943) (lf 7315529805) (lf 130307900137643)) (node (node (lf 1543675923) (lf 10604027934) (lf 1543675923) (lf 1543675923)) (lf 96768768688294) (lf 8855446076609906933904) (lf 68727597867093)) (node (node (lf 50029859676187) (lf 12885606464) (lf 50029859676187) (lf 50029859676187)) (lf 1360022) (lf 122610379350227) (lf 9335178535360133824700)) (node (node (lf 1318945) (lf 16644874360) (lf 1318945) (lf 1318945)) (lf 12953551008) (lf 123710025212065) (lf 3457359))) (node (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 1504246261309030414) (lf 139104396091627)) (node (node (lf 14161240211) (lf 704547) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 5973385237) (lf 9298276040562678857908)) (node (node (lf 120407060603019) (lf 16107044931) (lf 120407060603019) (lf 120407060603019)) (lf 138001394393267) (lf 53332555817037) (lf 3522841)) (node (node (lf 53330676293661) (lf 138554706460786) (lf 53330676293661) (lf 53330676293661)) (lf 1630279) (lf 1053968771944571042) (lf 3408225)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (lf 123708011454621) (lf 14564335817) (lf 127008761233574)) (node (node (lf 113811198713999) (lf 86871887822876) (lf 113811198713999) (lf 113811198713999)) (lf 8633913991695816810658) (lf 62128917192783) (lf 1657386792259289136)) (node (node (lf 10268893331) (lf 13825851470) (lf 10268893331) (lf 10268893331)) (lf 12550840499) (lf 53332287348821) (lf 16712007896)) (node (node (lf 121506572230797) (lf 15704342614) (lf 121506572230797) (lf 121506572230797)) (lf 106115557187757) (lf 139103053766861) (lf 3244337))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 10773348927599370633250) (lf 129207314800843) (lf 9150634525732254580904)) (node (node (lf 114910844559503) (lf 136349911810076) (lf 114910844559503) (lf 114910844559503)) (lf 12685025453) (lf 132505178595473) (lf 134706483716275)) (node (node (lf 119307280507017) (lf 119859250413626) (lf 119307280507017) (lf 119307280507017)) (lf 4094074901) (lf 123709622395033) (lf 1711436585662906428)) (node (node (lf 1288046537603203086) (lf 128657893703776) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 9298023808194401697964) (lf 14967070927) (lf 3178821))) (node (node (node (lf 9597722763) (lf 113259361976336) (lf 9597722763) (lf 9597722763)) (lf 11745419399) (lf 14832738507) (lf 138004481532075)) (node (node (lf 5570224147) (lf 131951999451166) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 63228026216531) (lf 136905641320661)) (node (node (lf 32437673615371) (lf 126456722931776) (lf 32437673615371) (lf 32437673615371)) (lf 35737953443865) (lf 138003542139091) (lf 3162371)) (node (node (lf 53328528793629) (lf 131956831289446) (lf 53328528793629) (lf 53328528793629)) (lf 614467) (lf 123709890961617) (lf 3359063))) (node (node (node (lf 112710479126669) (lf 11678187544) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915957384) (lf 114912858267791) (lf 139104127639725)) (node (node (lf 10182981059645284720658) (lf 15033172003) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132504104607919) (lf 16443416787) (lf 942183)) (node (node (lf 102815008776331) (lf 13825130574) (lf 102815008776331) (lf 102815008776331)) (lf 1126003273486450858) (lf 51133398294557) (lf 3490077)) (node (lf 53330676293649) (lf 56630151012359) (lf 860261) (lf 3539297)))) (node (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (lf 123708011454609) (lf 15638012041) (lf 66528037642281)) (node (node (lf 96217938911367) (lf 105563585773596) (lf 96217938911367) (lf 96217938911367)) (lf 3288703019) (lf 53331750395921) (lf 132506789224625)) (node (node (lf 10671546515) (lf 1425509) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 53332287348761) (lf 16980599003)) (node (node (lf 121508719730837) (lf 16912449622) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021045) (lf 123709890928797) (lf 3211577))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (lf 1482921) (lf 1053962173398221003) (lf 1630362445917470794)) (node (node (lf 114910844559497) (lf 11678236702) (lf 114910844559497) (lf 114910844559497)) (lf 15906349229) (lf 132506252353737) (lf 133605898215603)) (node (node (lf 972865490711134356) (lf 126456320278586) (lf 972865490711134356) (lf 972865490711134356)) (lf 16443154611) (lf 1008925627771322520) (lf 139105067180221)) (node (node (lf 122606352326807) (lf 138553498501216) (lf 122606352326807) (lf 122606352326807)) (lf 9298023808193998979228) (lf 1843297) (lf 3293509))) (node (node (node (lf 10403045515) (lf 9664503824) (lf 10403045515) (lf 10403045515)) (lf 8486285992611741450374) (lf 15906513101) (lf 1126029664986939562)) (node (node (lf 10134659219) (lf 1425443) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 133604958691475) (lf 134706483601589)) (node (node (lf 85232590957988797898440714) (lf 136352327729216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1531963) (lf 9224371956933029675210) (lf 3326211)) (node (node (lf 35736342749201) (lf 131957099724906) (lf 35736342749201) (lf 35736342749201)) (lf 11953940565911115726914) (lf 1013431976714764496) (lf 3359067))) (node (node (node (lf 43431850270727) (lf 113259898847256) (lf 43431850270727) (lf 43431850270727)) (lf 10994736873683535806474) (lf 122609439662223) (lf 132507057627309)) (node (node (lf 117108525703317) (lf 15436374118) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 14564368533) (lf 2039929)) (node (node (lf 6862900449933387776138) (lf 15369617486) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1548349) (lf 68725987057749) (lf 3440927)) (node (lf 123705863954589) (lf 127007486173319) (lf 1908965) (lf 3342691)))) (node (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (lf 8265006124671490523280) (lf 58829979639883) (lf 132506789404841)) (node (node (lf 6420178585566483398790) (lf 119857237147676) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288702989) (lf 123709085573325) (lf 132506722107568)) (node (node (lf 48930482233367) (lf 16107552880) (lf 48930482233367) (lf 48930482233367)) (lf 8929061900174174208146) (lf 66526963769417) (lf 16846315707)) (node (node (lf 8117414157133615939732) (lf 126458467762266) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 139103053717661) (lf 3522875))) (node (node (node (lf 900812294115631238) (lf 85771570872336) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876149) (lf 1679437) (lf 138004616012003)) (node (node (lf 7674638256168252850316) (lf 113260301500446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524510351) (lf 8855446076609906966728) (lf 1099011914909499570)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (lf 1098981675319574676) (lf 1558296054712647754) (lf 1139548161054703836)) (node (node (lf 999887088878043286) (lf 16108003440) (lf 999887088878043286) (lf 999887088878043286)) (lf 1441187618913386528) (lf 1585320401323032608) (lf 3195211))) (node (node (node (lf 13624369291) (lf 131951059927056) (lf 13624369291) (lf 13624369291)) (lf 7046897705) (lf 8707854109071898132620) (lf 62129722712141)) (node (node (lf 10403111059) (lf 12886237248) (lf 10403111059) (lf 10403111059)) (lf 11216124826914660876304) (lf 133055538421906) (lf 139104664330421)) (node (node (lf 120407194837147) (lf 14630469699) (lf 120407194837147) (lf 120407194837147)) (lf 1414163272302936090) (lf 9224362949183415074970) (lf 3547567)) (node (node (lf 35736342732825) (lf 133057014022256) (lf 35736342732825) (lf 35736342732825)) (lf 1745101) (lf 1013430876934635680) (lf 3539291))) (node (node (node (lf 87420906365067) (lf 10201374744) (lf 87420906365067) (lf 87420906365067)) (lf 102815948431499) (lf 999913480378695822) (lf 8855504637150434525356)) (node (node (lf 954862087519248530) (lf 16241680498) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607889) (lf 5973401683) (lf 8121032793)) (node (node (lf 8043618172539877081226) (lf 133054732320846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 68723839311931) (lf 68725987057693) (lf 3178789)) (node (lf 106113677910161) (lf 1646665) (lf 7047274567) (lf 3391851))))) (node (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 14027399367) (lf 127558852821190)) (node (node (lf 113809185431687) (lf 133051108442136) (lf 113809185431687) (lf 113809185431687)) (lf 129204361715851) (lf 53331750412361) (lf 1657386792527921232)) (node (node (lf 47830836371475) (lf 12483674170) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 5839052823) (lf 16712106216)) (node (node (lf 103914654638235) (lf 827478) (lf 103914654638235) (lf 103914654638235)) (lf 35738221912093) (lf 123709890977949) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (lf 1400995) (lf 113813212455051) (lf 132506789159081)) (node (node (lf 82209907429036952849072136) (lf 128653330300956) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992683) (lf 114912858284177) (lf 138005152948451)) (node (node (lf 88520954929301) (lf 12482797626) (lf 88520954929301) (lf 88520954929301)) (lf 4094107701) (lf 123709622493337) (lf 2072701)) (node (node (lf 1288047087694594070) (lf 15033213024) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 139100905971869) (lf 15101321435) (lf 3506497))) (node (node (node (lf 5033287691) (lf 102264245534736) (lf 5033287691) (lf 5033287691)) (lf 11342766215) (lf 5436448781) (lf 138004481728715)) (node (node (lf 1812111379) (lf 15369224222) (lf 1812111379) (lf 1812111379)) (lf 96768768688270) (lf 8855446076609772716176) (lf 68727597867061)) (node (node (lf 50029725442067) (lf 119859653066816) (lf 50029725442067) (lf 50029725442067)) (lf 11946737814) (lf 122610379350219) (lf 1139544861982818492)) (node (node (lf 18144022470681) (lf 16912449637) (lf 18144022470681) (lf 18144022470681)) (lf 106115489988768) (lf 123710025179345) (lf 3490127))) (node (node (node (lf 95117487743115) (lf 86871619387416) (lf 95117487743115) (lf 95117487743115)) (lf 11879653513) (lf 1504245711217672206) (lf 132507057873101)) (node (node (lf 14161436819) (lf 1335382) (lf 14161436819) (lf 14161436819)) (lf 97318524493969) (lf 7852433429) (lf 991347)) (node (node (lf 120409073885339) (lf 16241279043) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 68725987057755) (lf 3244315)) (node (node (lf 35736342700049) (lf 138555109113976) (lf 35736342700049) (lf 35736342700049)) (lf 47834058006599) (lf 1089997568963535010) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 15638077641) (lf 1908841)) (node (node (lf 96217938911371) (lf 10469269532) (lf 96217938911371) (lf 96217938911371)) (lf 8633859947400709554314) (lf 53331750412305) (lf 132507057856721)) (node (node (lf 87421443301511) (lf 1425494) (lf 87421443301511) (lf 87421443301511)) (lf 12148170899) (lf 48934106603545) (lf 136905574121688)) (node (node (lf 121506840682645) (lf 16107044950) (lf 121506840682645) (lf 121506840682645)) (lf 106115557187741) (lf 121510733389981) (lf 3162419))) (node (node (node (lf 84122371432583) (lf 3391869) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 120410416439435) (lf 9150666052578913616040)) (node (node (lf 114908697043081) (lf 138548935098396) (lf 114908697043081) (lf 114908697043081)) (lf 11879686285) (lf 132506252353741) (lf 134706483585203)) (node (node (lf 119307280490633) (lf 123157785346106) (lf 119307280490633) (lf 119307280490633)) (lf 7852236853) (lf 136904298930329) (lf 1711436585126035516)) (node (node (lf 88521357615255) (lf 131956428636256) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401697948) (lf 14967070879) (lf 3195205))) (node (node (node (lf 10403029131) (lf 9664380944) (lf 10403029131) (lf 10403029131)) (lf 15503581351) (lf 15906480331) (lf 1126029664987136202)) (node (node (lf 3422773267) (lf 133051511095326) (lf 3422773267) (lf 3422773267)) (lf 35737416605713) (lf 50033618214931) (lf 136905641320629)) (node (node (lf 50031738740763) (lf 128655746220096) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 121510733439131) (lf 3187075)) (node (node (lf 18144022437905) (lf 133056342933606) (lf 18144022437905) (lf 18144022437905)) (lf 680003) (lf 123709890961569) (lf 3424599))) (node (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 122609573945487) (lf 130307900154029)) (node (node (lf 86321931657363) (lf 15033720928) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 14295916693) (lf 942167)) (node (node (lf 120407194820747) (lf 119860592590926) (lf 120407194820747) (lf 120407194820747)) (lf 1126003273486450842) (lf 68725718605901) (lf 3522845)) (node (lf 88521357631641) (lf 127007486189767) (lf 893029) (lf 3162467)))) (node (node (node (node (lf 1543626759) (lf 3539313) (lf 1543626759) (lf 1543626759)) (lf 8264866511433774596240) (lf 8560262142083443769480) (lf 108807751456828358694338600)) (node (node (lf 113810124955783) (lf 10469531676) (lf 113810124955783) (lf 113810124955783)) (lf 3020251149) (lf 62128917192777) (lf 132506990739664)) (node (node (lf 10671546503) (lf 1876142) (lf 10671546503) (lf 10671546503)) (lf 16308986035) (lf 48934106505241) (lf 16980598971)) (node (node (lf 121508719730829) (lf 123159932829786) (lf 121508719730829) (lf 121508719730829)) (lf 103916399599773) (lf 139103322218701) (lf 3359035))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 1876137) (lf 981897982156300426) (lf 1630362445917470762)) (node (node (lf 114910844690577) (lf 102265185058846) (lf 114910844690577) (lf 114910844690577)) (lf 15906218125) (lf 123709085524113) (lf 1126034063570518226)) (node (node (lf 972861642219094152) (lf 128655343566906) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685058197) (lf 1794139) (lf 139104664527069)) (node (node (lf 122606352326799) (lf 15435874405) (lf 122606352326799) (lf 122606352326799)) (lf 1581121) (lf 53332555800657) (lf 3342661))) (node (node (node (lf 11476787339) (lf 15369109520) (lf 11476787339) (lf 11476787339)) (lf 3825606697) (lf 14027432077) (lf 1126029114627145898)) (node (node (lf 10403094675) (lf 1425571) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 133605361344659) (lf 139104933028053)) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (lf 33539064487979) (lf 8191345281055680184474) (lf 3350935)) (node (node (lf 53328528793617) (lf 133056611369066) (lf 53328528793617) (lf 53328528793617)) (lf 1679561) (lf 1013431976714764448) (lf 3391835))) (node (node (node (lf 43432789811215) (lf 10201251864) (lf 43432789811215) (lf 43432789811215)) (lf 102816082665643) (lf 999913480378728646) (lf 139104127393965)) (node (node (lf 117110136316053) (lf 16107044899) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 16443482325) (lf 8121131113)) (node (node (lf 8043492070650799079562) (lf 126457662455886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 35738222026805) (lf 53332555767837) (lf 3473695)) (node (lf 88521357598865) (lf 113263121064070) (lf 1941733) (lf 3309929)))) (node (node (node (node (lf 10134610055) (lf 3211639) (lf 10134610055) (lf 10134610055)) (lf 352291) (lf 99740291179273090748661770) (lf 136904835915977)) (node (node (lf 7600770206283894702214) (lf 123155772080156) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7315267629) (lf 132505178595533) (lf 1990771)) (node (node (lf 48932092846103) (lf 16241770610) (lf 48932092846103) (lf 48932092846103)) (lf 1482805) (lf 53332287234073) (lf 16846250203)) (node (node (lf 8117414157133615939724) (lf 131956025983066) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 900812294652502150) (lf 86871082516496) (lf 900812294652502150) (lf 900812294652502150)) (lf 1026919682631073954) (lf 6241755211) (lf 130307900334283)) (node (node (lf 7674638256168252850312) (lf 10603905054) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524477583) (lf 8265082710607389065360) (lf 1126033512673722546)) (node (node (lf 17044376608787) (lf 138550948364346) (lf 17044376608787) (lf 17044376608787)) (lf 12013854871) (lf 1558296054712647706) (lf 1139548161054703804)) (node (node (lf 999887088878043278) (lf 16241279077) (lf 999887088878043278) (lf 999887088878043278)) (lf 1441187618644951072) (lf 1585320401054597152) (lf 3342667))) (node (node (node (lf 13624500363) (lf 133050571571216) (lf 13624500363) (lf 13624500363)) (lf 7046766601) (lf 1695823) (lf 68726792478765)) (node (node (lf 12013723795) (lf 1335363) (lf 12013723795) (lf 12013723795)) (lf 106114751783085) (lf 1744981) (lf 9298276040563618513076)) (node (node (lf 102814874558611) (lf 15033172035) (lf 102814874558611) (lf 102814874558611)) (lf 1414162721943142426) (lf 9224371956382669815962) (lf 3383707)) (node (node (lf 53328528777241) (lf 136355548954736) (lf 53328528777241) (lf 53328528777241)) (lf 1876173) (lf 1859683) (lf 3244381))) (node (node (node (lf 96216999387275) (lf 15369175064) (lf 96216999387275) (lf 96216999387275)) (lf 129205167038635) (lf 999912930287337614) (lf 9298226494919463764140)) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 5973401671) (lf 8121032761)) (node (node (lf 1286173) (lf 136353267253326) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 105181121531399715324264476) (lf 3195173)) (node (lf 123705863954577) (lf 5973286983) (lf 6913024071) (lf 3441003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27a642282db1211 0xf8a4f5c48d08c1 0x101c23d49ed881a 0x1bc44c949ef88fe) (w 0x27ce41c877093e3 0x20e43d049f58f42 0x27e64fa83bc93ef 0x7644fdc14f034d)) (q (w 0x27f64d188d1127a 0x27fe04684a108f5 0x181a3d4c75d0f51 0x7642df4a018bc6) (w 0x28164f987e29407 0x20e43cb4a078356 0x273424d88589413 0x233424d883e9417))) (q (q (w 0x1ed43f08784941b 0x18ba507c3d5045a 0x112c4f64a1184ca 0x203250ac47d1427) (w 0x129c1f14a179072 0x1d743bd44a78942 0x286614282ca8ef7 0xd1250dc26f06e1)) (q (w 0x287e0898a1d849a 0xd0a510c37b1151 0x1bac4c54a2381fe 0x27c44e84a258dd2) (w 0x53c0d449f1944a 0x28a6375890e944f 0x285423f4a2b9242 0x7640ea8852942b)))) (q (q (q (w 0x8a418d8010945b 0x28be0ff81c08637 0xc2c3be88290f1d 0x1814316478f845a) (w 0xdf41dc4a318816 0x1b1c1bf872a9467 0x1a7422a869886ff 0x28d600e803e8d8f)) (q (w 0x28de16380590ca9 0x28e615382ab0e7d 0xd6451dca090f41 0x28f60ec837d0776) (w 0x182251fc6650d2d 0x253430c8a41849e 0x290e4aa89511212 0x6aa522c6cb0d75))) (q (q (w 0x176a523c3bd13ea 0x20c43f24a498a5a 0x12a42ed4a4b905e 0x293e3118704949b) (w 0x6fa528c1110379 0x239c0084a538136 0x20b252bc08f14ab 0x1fac3f44a598ebe)) (q (w 0x16f452ec7a714b7 0x1f12530c3bd14bf 0x14bc38747c59026 0x1c3e2fa85f9138a) (w 0x176a531c2f90791 0x1fac3e34a65896a 0x1dc652c87708f8f 0x1e8a52cca050b79))))) (q (q (q (q (w 0x1f52533c82f1062 0x29ae3f18a699072 0x1e62536c75b0f35 0x29c63b98a6f9062) (w 0x42536ca6d0fb5 0x29a441648eb91d6 0x2416482801094e7 0x4246ec8dd0021)) (q (w 0x236c00848ef91de 0x1d8c405878291b7 0xeca076c0ed045a 0x1d8e1e283c9055a) (w 0x1e0e2cb859307c5 0xe8c3a182b1078d 0x29de12782c494eb 0x29e6477809112e1))) (q (q (w 0x5e60bd800b02f1 0x420bdc49d07c5 0xd6a478c3e311e2 0x17e439e4a7b860e) (w 0x209c3e74a7d8bee 0x1f3641c87cc8f9f 0x209e4ca86eb13cd 0xb1a53fc1110261)) (q (w 0xb7c1e34a8184f2 0x2a1612783469507 0x1f8a2c6c58d07c5 0x20c44174a878f9a) (w 0x1d6e3ad8778905f 0x230a3bcc265047d 0x1dfa544c8b914c2 0x1dfe11687951056)))) (q (q (q (w 0x2a2e4c286eb1365 0xb1a546c2df047d 0x239c11f4a8f8136 0x1eb41ea48e79312) (w 0x17dc2fc873e9523 0x2a562d5874a9527 0x2a5e49586eb1279 0x2a6645f86eb11a1)) (q (w 0x1d5e11687570f0d 0x6fa3c3c0550595 0x42c0de4a9b811e 0x1c2254fc169153b) (w 0x1c5c3a54aa18d96 0x2a361728a8c9547 0xe341e182a506d9 0x17e43678778954b))) (q (q (w 0x1de611287090e1a 0x2a9e1b7805b06d9 0x5b40df805706e5 0x2aae52e83bc9553) (w 0xd1a556c09111b9 0xb12557c2250452 0x23c0e14ab1850a 0x2ab44a14ab382da)) (q (w 0x1c841428654955b 0x26c2d881c2956b 0x25143778952956f 0x2aee17683c29573) (w 0x194255ec6cb0d71 0x1c543a54abf8bc6 0x2b0e2d4874a9583 0x1f02562c24f0591)))))) (q (q (q (q (q (w 0x2b263f18ac79072 0x20c43eb4acb88ca 0x274c30c89e0959b 0x2b463658704959f) (w 0x1194569c7c50eed 0x263c30c898a95ab 0x91430e860a95af 0xce4134823e95b3)) (q (w 0x2b6e15687090e1a 0xd0256ec2f3078d 0x2b6c56fc2250452 0xf2437a852f0e1e) (w 0x3f2387c213078a 0x2b6e19b84f9032a 0x11f423b80590139 0x2b8e198834095c3))) (q (q (w 0x175c56dc0d515b5 0x2a32572c13b0272 0x2a3656f824f15c6 0x2b7e4e286eb1311) (w 0xcdc06b818b01f9 0x29fc57281bd09ea 0x84c1e285ab0222 0x29fe127860a8317)) (q (w 0x17c572c24f0595 0x24c23e847b07f2 0xdf41bd88ae95cf 0x22ac1bd893a95d3) (w 0x1dfe3bf835295d7 0x1d24141878706e1 0x2bb646b80108f0f 0x42557caaf0021)))) (q (q (q (w 0xccc07e48e391c6 0x17cc2fc86b695df 0x2bce14182c695e3 0x109413d866f0ca5) (w 0x956112825495eb 0x18b257bc2650d39 0x2be634d8699081e 0x2bee19a86a90639)) (q (w 0x2bf612082e50591 0x2bfe37886ed1321 0x24d446481431149 0xe2c186836c9603) (w 0x17d42fc87069607 0x2c1e18a8342960b 0x104c34e4b09821a 0x112c2634b0b881a))) (q (q (w 0x2c3623e847f081a 0x2482587c7591021 0x265a588c90f0a26 0x2c4e44f89b50ae6) (w 0x2c5615382b50ca9 0x2c5e1ec83dd098d 0xc1258cc8390ff5 0xfd423e4b1b854a)) (q (w 0x2c7e225843a963b 0x2c8602880570171 0xeec3fdc9f70ff5 0x2c8e53383ba93ef) (w 0x1d32592c5f70cfd 0xc3be8b279052 0x1d340014b29845a 0x101c1fc474d8e9e))))) (q (q (q (q (w 0x2cae417880e8e9f 0x11ea596c02708f9 0xa423a7c47f0e9e 0x28ec1ae4b2f854a) (w 0x2cc61d983c29477 0x2cce119823505f2 0x1e7259ac4a507c5 0x17cc2f3475d8eba)) (q (w 0x282441645e78456 0x2cde04b81c08f3b 0x2ce602d805d0cad 0x12fa59dc42d08fd) (w 0x2cf634c869b081e 0x2cfe02b80590cad 0x1e923e0ca170f81 0x1cf23acc8110eb2))) (q (q (w 0x16242c648118cca 0x285e27986e08b1b 0x1cf2400c8131001 0xb1a5a0c7430672) (w 0xb1a5a1c2a7055a 0x20c43fe4b4584c2 0x2d1e349867c8ffb 0x1a5a5a4c6590e85)) (q (w 0x13dc3a14b4b8c36 0x1eee41487ba969b 0x2bb25a7c4a90ba9 0x24725a8c0970136) (w 0x196c39749e993d2 0x2d5632d868a96a7 0x22525abc58307c5 0x13c41f14b598702)))) (q (q (q (w 0x2d7604d847a96b7 0x2ab64a180971559 0xeaa5afc2390609 0x12a434d4b61855a) (w 0x2d9629583e296c7 0x1d2a5b3c58116ad 0x8cc1804b698e46 0x9a438643018606)) (q (w 0xb2c13c83050607 0xa1c1654b6b8592 0x5ee251817a96db 0x42251c09b08fd) (w 0x20b4397486b90d6 0xfc05d475f8ebe 0x2dbe03e80bd05ee 0xf540018b270f59))) (q (q (w 0x2dc625a83e2964f 0x1ae25b9c07d037d 0xc5c1a34b758bbe 0x176c22985d696ef) (w 0x2dee18b837296f3 0x2df62ec840d0bad 0xd6a5bfc4f30e79 0x52444d4b818eba)) (q (w 0x7fc0df4b839306 0x17cc2f24b8580fa 0x8dc01c83e28bcb 0x2e1e20483f68073) (w 0x16fa555caab0b75 0x1fac40a4b898936 0x2e3618b83429717 0x2a7a5c7c4f70d6d))))))) (q (q (q (q (q (q (w 0x11da54fc5ab03f6 0x28142dd4b91885a 0x69a5cac1a71727 0xc5c35f4b97820a) (w 0xc3c1a14b998e3a 0x2e7641887729737 0x7541ad8a710351 0x101c3054b9f86fa)) (q (w 0x29c41ae4ba1881e 0x2e960a18b971747 0x10e25d3c2b50e79 0x2ea62ac855500ba) (w 0x19fa5d5c3890775 0x1d7c3ea467f88b2 0xbe434c475f8a7a 0x2eb632d86348fab))) (q (q (w 0xf125d7c6190d39 0x2e743eb4bb1840a 0x53c2a089fb0faf 0x133c2658b26973b) (w 0x14b429383e29767 0x2d962928b64976b 0x15025b8c4af16e1 0x19fa5dbc41d028a)) (q (w 0x19fe34e86970562 0x1a645dcc67507c5 0xce41b64bbb9616 0x28142df4bbd866a) (w 0x1dc24781a9177f 0x2f0e0a181a69783 0x1cf25e2c71d0e95 0x6c01f4bc78e22)))) (q (q (q (w 0xb2a5e4c0c1017a 0x845704b45968a 0x15423d4ae188fa 0x29ac2dd4bcb80ba) (w 0x7dc0e04bcd8a7e 0x1fa65c587e8979f 0x1b925c5c3170d71 0x8fc3868bd18cda)) (q (w 0x1adc35f83350492 0xf6420584d90c12 0x1c6432883f7170e 0x19a43174bd38bc6) (w 0x1b54366823f17ab 0x8fc3848bd497af 0x1adc35c84e90622 0x99438c83e317ae))) (q (q (w 0xcd45e8823e97ab 0x187c26c86b70d7e 0x18341328bd507b2 0x1c6448b88d70c0e) (w 0x10cc2158bd30bc6 0x235c32b86510862 0x2c2f18719122e 0x1f40fb81ba97a3)) (q (w 0x16fc564846097a7 0x2f661ba837097ab 0x1a1a5dfcbbf034d 0x18743044bdb891a) (w 0x1a045efc24917bb 0xa0436a86d1047e 0x235c2f18bd10d6e 0x2f461ee8719122e))))) (q (q (q (q (w 0x9525f0c4870b7d 0xe941e24be384c2 0x2464378890e97cb 0x24825e8cbd117cf) (w 0xa2a5f4c6cd0dd2 0x1afc32b831b0556 0x2fa435d4beb8e32 0x2fac2f189190632)) (q (w 0x235c5e880110e32 0x2fae18c801097d3 0x1c6431f86bf11ae 0x224231fcbd117d2) (w 0x91c1a24bd18736 0x1ede3db83d497d3 0x2f725f6c3a51761 0x92e11f86810496))) (q (q (w 0x2f5c30380290c11 0x1b54368824b0466 0xf7438c85e30d6e 0x245c46b863f17ce) (w 0x18fe35683408497 0x1cba5ebc7190e95 0x1cc0d54a6794ce 0x2fbe10885da97bb)) (q (w 0x2eaa5f8ca05034d 0x11da5f9c7ed0f52 0x24625fac47b0046 0xe041ad4bf78de2) (w 0x1a1c3f485b897f3 0x2ff6013847e97f7 0x241a5ffc2130789 0xdd41c08c0186da)))) (q (q (q (w 0xb3405e88449807 0x28e03980a3038a 0x301623b8bf507f1 0xd12603c14f177d) (w 0x302e0148c09804e 0xd041a1802504a9 0x303e0fd88b4981b 0x304631082490c11)) (q (w 0x1afc19a823f0dca 0x19bc5f385e30d6e 0x235c12583e30cd6 0x3002125c719122e) (w 0x21b2600c37506fa 0x20a43d64c138422 0x21b23d6c3d50fde 0x9c1a347ef981e))) (q (q (w 0x188438648298c1a 0xf8c337823e981f 0x303c38484ed0d9e 0x2c1458656982b) (w 0xf8c26c844f0cde 0x305c0708b8c982f 0x305e2f1871909b2 0x305660b84e91829)) (q (w 0x1b3c60bc3110d71 0x19bc608823f1833 0x245c46b84d307c6 0x2f9c2f1824b0e32) (w 0x10dc00283f69837 0x306c60a8be6983b 0x92e46b89170496 0x1ca23d8c7b107a9)))))) (q (q (q (q (q (w 0xfda60ac6871656 0x181c60dc6090052 0x1832610c60f183f 0x28443064c2387ea) (w 0x92c5154a118c0e 0x309630c87048497 0x309e24084191809 0x3012614c6cb178d)) (q (w 0x160c2aa4c2b884a 0x9943154c2d8852 0x1cb2618c70d185f 0x82c4224c338d82) (w 0x1b3c18886ba986b 0x30e60a78540986f 0x12042488c350bb9 0x1ed63da83d4986b))) (q (q (w 0x1adc35f83350dc9 0x30f656485bc9877 0x123c0eb807708c6 0x5145e88906987f) (w 0x2b2c2df4bd1829e 0x2112620c0771597 0x7640eb890905fa 0x311629487089887)) (q (w 0x157a3edc7eb0fb5 0x2fcc2dd4c4782e6 0x193c02f843697e7 0x164c5e34c498ca2) (w 0x248a626c6d11897 0x313e2b085670e7a 0x2f1a628c64b08fd 0x18bc60f4c538f06)))) (q (q (q (w 0x15641b3828b0466 0x315602f84370b4e 0x284462a83f517d5 0x1adc1ee84f70d9a) (w 0xa2a62ac05f0d7e 0x1d2a62bc361054e 0x316602f84370b4e 0x31645a7c5a9169d)) (q (w 0xf7427984f718aa 0x315635b891711ae 0x31662ea8703183d 0x2e5c30c8c1313d1) (w 0x20c43d08773077a 0xd7c3cb87991072 0x241c484814f06fa 0xa9413f81c50786))) (q (q (w 0x1884381823f0bba 0x16ac4878c1f116a 0x1d0c4918c3b18b2 0x1134212844b1222) (w 0x245c62a83e30852 0x1adc19a830704de 0x1afc327805f18ae 0x1c645f38abf0bc6)) (q (w 0x28aa3cbc8d70496 0x1c642f186b70d9a 0x1e74396479997ce 0x241c484837d06b2) (w 0x8fc152827f0786 0x9bc48b88d70c42 0x1e7619a83070d82 0x181c304802917d5))))) (q (q (q (q (w 0x248c61d85670f3a 0x17c62b86b70e86 0x244c46b8abf0d7e 0x10a4488844d0f2e) (w 0x193c48b879907c6 0x2f9c38c824b0bc6 0x1e7630c86968f2f 0x119241cc0770351)) (q (w 0x941a048d787ca 0x2b540d449e98686 0x1dc4224ad580ee 0x28d61318a3497d7) (w 0x179206cc0d915dd 0x8a418e45e58456 0x1b862fc86e0863b 0x17a2371c5f90dc5))) (q (q (w 0x89c14545e98456 0xa36113828c8517 0xa3a148c2270521 0x17d4518428f844e) (w 0x1b7e2fc86de9463 0x19f2372c5f90dc9 0x17d4315467d8bee 0x18be2fa862e8c57)) (q (w 0x19e2340c5f70d01 0x17dc33d46798bee 0x18b62fa862c8cf7 0x2d72577c22915f5) (w 0x2445a84afb8b62 0x285e2fc8a1696a3 0x128a597c227165d 0x1c6455f44a38b62)))) (q (q (q (w 0x9d610f8274957f 0x107a210c3cd0841 0x17b430b441f879a 0x1b262f886c88c2f) (w 0x198a185c2210615 0x17bc33046638bde 0x13461e784d08cc3 0x1782139c21f04e5)) (q (w 0x17dc5a342238446 0x2d1e2d58b848bc3 0x2fa25aec08f16d9 0x8843c74b858226) (w 0x1e3e1e78bb28443 0x27ea5b5c08f16d5 0x1d4c0014bb3839e 0x1d563aa80028ea7))) (q (q (w 0x8b2001c7510005 0x1e0411647518efa 0x8b63c2822c8efb 0xf523c0c7af07a9) (w 0x1ee420243d58f66 0x1e1641186f2880b 0x1bca3d7c81f0de5 0x20c43b546f3904a)) (q (w 0x1d8640987608ed7 0x1d923b6c7eb0ed9 0x1eac3b747658f56 0x1eae41587f08edf) (w 0x1ef23c8c82b0f21 0x20ac3c047b39056 0xe41080028f03 0x1ec23bec8210ef9)))))))) (q (q (q (q (q (q (q (w 0x202c1ea47b19042 0x1d4e3f0875287ab 0x1e4a3dac7e10f69 0x1e7c3aa47938f3e) (w 0x89611280108eab 0x42118c2310021 0x89c008422b8456 0x8a61148010844f)) (q (w 0x42117c22f0021 0x22cc008479f91be 0x1ef647a80108f73 0x423f0c8fd0021) (w 0x240400847eb91f2 0x4642180108fe3 0x8fa004c009047d 0x3c11f400d801a))) (q (q (w 0x17ac1e88222801f 0x8fe2f985e88447 0x17822f4c2651461 0x1457345e188aa) (w 0x202e0e38ba48bd7 0x1362409c1d71781 0x39c1a1481f81ce 0xf7426c882181c2)) (q (w 0x2f5c2d485a7086e 0x178c55f864f00be 0x1c64125879717ce 0x20960a48bf89047) (w 0x20ae40b877b1765 0x952418c7110e95 0x241144843803a 0x53c5cb48b3801a)))) (q (q (q (w 0x7d443688b511bf 0xeea47ac1c5040e 0x116434d48f986f6 0x240602d828e91fb) (w 0xdcc1b782a7051d 0xef43ac868a9463 0x2e963eb81a895cf 0x1afa5c7c4eb171d)) (q (w 0x22425d9c6b909da 0x24342b08599176e 0x24442d588b50b52 0x2b4c0d44bc18b4e) (w 0x10ea5fcc46717d3 0x304e23e847700b2 0x2c9262acb651455 0x315e34b869d0562))) (q (q (w 0x31663a082b50cf9 0x56c1b74c5b9896 0x317e028819a98bb 0x6ac08481070ea9) (w 0x1cbc539854098c3 0x318e1c085730292 0x21b42b981051739 0x8041098891116a)) (q (w 0x3092632c1c5041a 0x1340cd4c678d9a 0xf1a634c159037e 0x1dc43974c6b8742) (w 0xdf43ac83bc98db 0x18543098a0e98df 0x185636687088c27 0x31c648b83e31456))))) (q (q (q (q (w 0x2eda5f5cbeb08c5 0x31546384c738ae6 0x2b843054c71922e 0x31d653383bc95c3) (w 0x1cbc13783171805 0x200441689070c72 0x300e3ec8a6918c6 0x15842cc8bc11122)) (q (w 0x2f062d4890d083a 0x10742b98c03176d 0x1a1c2ef8c209807 0x2b1c3fe880d175a) (w 0x1772610c65b0f86 0x1dc42284b10416 0x224461a8c2108c6 0x2f9c32d8bc11806))) (q (q (w 0x10742d588b518e2 0x246c3a585a9121a 0x38426c4bc19046 0x1a5c30c8a2a986b) (w 0x1c3263bcc030cb2 0x24745158c798c32 0x3ea5e0cbe71782 0x66c0cf80d5066e)) (q (w 0x94c1a24c7b837a 0x88c3aa87f498fb 0x12c410585d88feb 0x2cac3954c7f8b32) (w 0xdd409e819e9903 0x1ec244878e9907 0x6b42a1868b00f2 0x1ff43bd87db101e)))) (q (q (q (w 0x1ada244c8051006 0x3044381800f09b2 0x12245d685df183e 0xe3c1ce8907029e) (w 0xf241e282cd055a 0x10f446a8915122e 0x224420e85c90a6e 0x246c48e865b1806)) (q (w 0x28ac297886d020a 0x31c41ee85a9121a 0x243c5e0882317ce 0x12263a585ab116a) (w 0x2f43c7c2cd0779 0xdbc422837500da 0x6ac09e807300ee 0x4143d4877b172e))) (q (q (w 0x1c0c35c4c8583a2 0x20145d685df183e 0x24344878317190a 0x321e12b8220990b) (w 0xeec069832504e2 0xd742a1872b077a 0x2b3441787a106b6 0x27ec3b989f314de)) (q (w 0x3214483814f06fa 0x414244890903a2 0x2244515852f10da 0x243445a841d1806) (w 0x16ac2e385c9121e 0x247432d874b0b52 0x31c45f3869f122a 0x12265e088231236)))))) (q (q (q (q (q (w 0x134626887550f95 0x1f2e007800915d9 0x132435d4c03801a 0x6aa644c307190b) (w 0x73c03b88050ef6 0x177c42281050c6a 0x307c17e886d0cb2 0x18645d7852f0d2e)) (q (w 0x243420e890f1456 0x31c42578bc10b52 0x12243a585ab116a 0x322e411891b17ce) (w 0x1dec1de8c83172d 0x74431a88050f52 0x21b432c845b0bbe 0x14bc34b8c1f059a))) (q (q (w 0x24245158619175e 0x107463b88911916 0x1704487890d116a 0x1d2c2d485ab0b92) (w 0x2f9c5e08489095e 0x1226411891b18e2 0x1dc5e0cbe908c5 0x1dc2488bc097d3)) (q (w 0x12042588bea9783 0x31de0a28b9697d7 0xd6c31a830716e9 0x2e5c3b98a6f0ffa) (w 0xe944838891038e 0x2f221d2c3750722 0x1c1c1de8621059a 0x2f044f988450f42)))) (q (q (q (w 0xe9448481d1172e 0x2f9c2ee852f10da 0x16a4486841d121e 0x116c32c88231236) (w 0x1d045e8837508aa 0x1d2c2d588b50d96 0x28ac6148671123a 0x12244918c710b2e)) (q (w 0x2dd62e48708874b 0x1d2c51586cb074a 0x2f021d2c4891246 0x320e0a78489839e) (w 0x322e18c81150685 0x1c1c646c6030681 0x37408b8aec991f 0x1cc63d81c102b2))) (q (q (w 0x30845f58463116a 0x28ac1ee8b790a5e 0x114c2408be70e92 0x1074631889108ae) (w 0x1c74483849d121a 0x31c4257891d0cb6 0x246c1d287111246 0x320c4364beb9046)) (q (w 0x2fac0fa8207116a 0x196c20e8c631122 0x1274422891d121a 0x208c48d84b1095e) (w 0x1c4438e89071246 0x31b25f5cc71074a 0x71c40581a90c66 0x186433f4c218702))))) (q (q (q (q (w 0x22d46458b508cff 0x243423d80731842 0x318c636c149083a 0x224433f891d0cb6) (w 0x11342cc886d121e 0x2de42ec852f0ac2 0x320e491891b122e 0x1dec63681a90fdd)) (q (w 0xe0432d872f106e 0x19fc448891d0292 0x248c48b85610b32 0x1cc4878c83038a) (w 0x246c20e890d08f6 0xc1c1a147ef8832 0x2c5cf81191923 0x834422809d1212))) (q (q (w 0x14e4610889118fe 0x6a43ba87cf0a12 0x71445a814f020a 0x2764368073121e) (w 0x1a7432c82cd18e9 0x31b229cc6190d2e 0x2740fa88910ae6 0x1754285852f10da)) (q (w 0x11dc5fa83e50fde 0x1074486890f08f6 0x320c491891b0832 0x247432d8c62813b) (w 0x245c2cc867f1122 0x24723f7c9231236 0x15cc63185390cb6 0xd341104c2186fa)))) (q (q (q (w 0xeec13884cf0692 0x1e841ae835b0a86 0x27cc0a78a6f159a 0x7d447a88b50ee6) (w 0x24241be8c211122 0x14bc487886d18ca 0x71404e87ef0baa 0x241c5158beb1906)) (q (w 0x1d24388871d1246 0x246c34f8915074a 0x2766388be71046 0xd041d2c25315d9) (w 0x208e1c887428fdf 0x169c47ac71b0e95 0x27604e891117d7 0x319a610c2610681))) (q (q (w 0x20bc3964c658a4a 0x1d41f6846498db 0x31b6636877280eb 0x1d7e32d841d0ebd) (w 0x247c638c6ef121d 0x14fa641c09d18eb 0xfe423e4c938fae 0x14fa64ac059000a)) (q (w 0x325e39688250d46 0x326634387c108c1 0x1a0264dc4ed0e81 0x327e32b8c9d8556) (w 0x19643434ca18c9e 0x841124ca38e7a 0x329e1838a22994b 0x2022654c7b50fed))))))) (q (q (q (q (q (q (w 0x702655c6610f6a 0x12042ec4cad8106 0x32c60e78b96995f 0xbdc156839d0f95) (w 0x1f2e48b83c9078a 0xf241e282ad05fd 0x32d632d86869967 0x1cf265bc6d70e11)) (q (w 0x1cf262cc6d718b2 0x10b46504cb98dae 0x32ee30c8c1e9943 0x325e2b98149192d) (w 0x32f60a285730a7d 0x3ea65fc3390e85 0x33060d1819f01ae 0x2422661c1ad1169))) (q (q (w 0x193a662c1d917ca 0x300a663cc49089a 0x7945554c03922e 0x332e20e853c9993) (w 0x33362ce859f07c5 0x132432784190a79 0xd12667c7970bc6 0x13c45bf4cd18492)) (q (w 0x334e32d872896ff 0x224266ac7210e95 0x33160e281cd198a 0x335e34d840f0d31) (w 0x30ea66cc2fd0d39 0x1fd266dc7190bc6 0x18d4022801901a2 0x118423185410a7a)))) (q (q (q (w 0x1f8c5638a691632 0xd0a00cc41d0b72 0x286c48340d18622 0x286e2f1864e8feb) (w 0x118266ec6d30d71 0x1e5a221c443087e 0x337e48b83e309a6 0x300a670c39d1805)) (q (w 0xf241cf8ce385ee 0x24244228a75078a 0x29d60e281e503c6 0x339633384290c9d) (w 0x339e10482fd0791 0x119423080470841 0x112421f86348843 0x33ae3ab87f899d3))) (q (q (w 0x1d2a66fc42919bd 0x15405d4ced8e3e 0x1cb452585ba99df 0xeec52e85ba99e3) (w 0x245c3cc8cda94bb 0x9b601a826c8f33 0x1cc679c41908c5 0xaac1eb868099eb)) (q (w 0x178c50d86570496 0x94c1f9860c99ef 0x33e62f1831915da 0x33ee306840b0c11) (w 0xdba67ec39106e1 0x332267fc6bb0e76 0xce43724d0186f6 0x286c2268c489a07))))) (q (q (q (q (w 0x29640d34d058bc6 0x10342098a3e9a0f 0x342e0b183709a13 0x30b42ad80e509b5) (w 0x169c1ee85830852 0x34360718342985b 0x1362687cb710bb1 0x4ea688c4370016)) (q (w 0x2b6e1e2813915b6 0x315a689c27f06e1 0xd0268ac3d70c36 0x35407e4d17862e) (w 0x118a07ec1390276 0x324c0d34d1995a6 0x346e3ab881c9927 0x162e2c7858b07c5))) (q (q (w 0x193c32b84591939 0x34763608706993b 0x16f43f2882f0e5a 0x9d229cc5390902) (w 0x14e268fc77d0f12 0x1eec54845398c32 0x32a430b4d218842 0x118c3e0868a9953)) (q (w 0x16f4525872e8f83 0x1cf2691c57d0702 0x45c63e4d258ce2 0x34a628587089a4f) (w 0x3392695c6670c9d 0x188c1f14ce58e3e 0x34be30f86069a5b 0x34c62ba850d0b71)))) (q (q (q (w 0x34ce3038409183d 0x34d6298852907c5 0x4f40e98105177d 0x13a4294855d10da) (w 0xe746714d378a16 0x338e5d883c90742 0x27b6278845313d9 0x1d0a69cc6670d2d)) (q (w 0xeea69dc66d162a 0x5842ac4d3d86fa 0x35061be83bc9a7f 0x328e30787031945) (w 0x1d0a6a1c6d90e0d 0x1d026a2c66d0732 0x30b26a3c6d9072a 0x1b6c3844c2d8e3e))) (q (q (w 0x352e19c86e29a93 0x19b46a6c3a90e85 0x1c4c3a54d4f8e26 0x354e312870c9aa3) (w 0x320a6aac0350271 0x31bc3464d5787b2 0x18ac11a86e298df 0x356e5b88a3e9ab3)) (q (w 0x35761d383a91805 0x2aaa6afc6030689 0x9c5c34d6186fa 0x34e65b88d389ac7) (w 0x2b3424687e50b71 0x1c6430c8ccf123a 0x159c6b2cbe70496 0x24626b3c4130a16)))))) (q (q (q (q (q (w 0x10a448786f11436 0x13a41f18d671222 0x245c20987970496 0x178c6994d678e32) (w 0x28ac6b38d6997ce 0x16f26b3c45f18ea 0x1f94231868d0146 0x114422587c5161e)) (q (w 0x106462487d9159a 0x33dc1258ccf091a 0x178c30c861f123a 0x159c29b871908be) (w 0x1c22051c60f1246 0x28c5f34d6b8d9e 0x1cb2051cc751456 0x28c3864b239646))) (q (q (w 0x28e4918d671456 0x186430f8cdf19ed 0x1c6448786f11232 0x359c05189110e1a) (w 0x31d44898a2b1246 0x92c6278d648147 0x35a428587190826 0x30a2627c6cb08be)) (q (w 0x1c6430f824b1a0a 0x14dc627870517ce 0x313e365891308be 0x92c66fc58d1851) (w 0x28045f34d65922e 0x2f9a6b3c4090826 0x359c3828d698c3e 0x1b2c62789111aca)))) (q (q (q (w 0x28e5158c750146 0x313e246865b17f5 0x313c48e861917cd 0x142c48d8a2b0c1e) (w 0x196c00c4be78ace 0x14e200cc567091a 0x1a9c3834d6586fa 0x28aa6b6ca2b18ea)) (q (w 0x103468a4d6f8e0e 0xd0c08885351ae3 0x1b34356874b0b66 0x34cc29b8d6d1ade) (w 0x246c2858019123a 0x2f9c48588d50d3e 0x1bc448c8a2b18ea 0x244c0518923121e))) (q (q (w 0x3574448401988be 0x2f9e2b085690e82 0x29a44f585030a79 0x12342dc87e3158e) (w 0x188448e8be71adb 0x1c1c37889190c32 0x643658711121e 0x244c5158c750a16)) (q (w 0x66051891b083a 0x196c6b684ff1931 0x183c30c891d091a 0x1bc448c8567083a) (w 0x35b43868a2a9adb 0x246c5158923121e 0x28ac63a80191542 0x185a00cc0a31226))))) (q (q (q (q (w 0x24721e9c6c907a6 0x313e3078619189e 0x1f944178d1d0e51 0x142c246865b0b72) (w 0x24246008aaa9adb 0xb3417982a51886 0x22d41248c031776 0x1ab43a585af0682)) (q (w 0x34cc38386cd0d9e 0x117c48b8d6d123a 0x248c6278c750e36 0x244448786f11232) (w 0x28c48d850b0032 0x2fea600ca2b1226 0x2474614848d0cb2 0x183c20986190b1a))) (q (q (w 0x1b2c383850b122e 0x243c37889191802 0x6448889131456 0x44c29a4bfb98ea) (w 0x357c45a8aed1a6e 0x15542ae85af02ca 0xc642ef8bad0832 0x1c6c48986bb0d6e)) (q (w 0x30063818413121e 0x2eb41f387ad0445 0x31f23d6c65b1932 0x313e5768c438226) (w 0xe846704c7d82ca 0x22d450189091762 0x106463e855b0b5e 0x13a426b85350f5a)))) (q (q (q (w 0x205458c8a5b1802 0x104c3108687101a 0x1a7c48589150c1e 0x15e42ba850b0e36) (w 0x224448786f11232 0x24445fd85610afa 0x12345158c750032 0x28c48d865b1226)) (q (w 0x58462785349803 0x2ea42ac83d702ca 0x15725d4c6cd0e36 0xf5c00581610872) (w 0x66a21cc5350232 0xf8c576806f02ca 0x14c408681290256 0x9241298c030872))) (q (q (w 0x34cc35683430682 0x35bc3668ba90b5e 0x1c6c22f8917186e 0x224448786f11232) (w 0x24445fd85610afa 0x28ac63a80a30032 0x34ca627cc011226 0x117c62787070d56)) (q (w 0x31d448786f11232 0x68a600cc011456 0x4a409582ad055e 0x94c60184391776) (w 0x16bc1a183410492 0x35bc3668ba90d5a 0x34cc38d8917186e 0x2464600891d0c32))))))))) (q (q (q (q (q (q (q (q (w 0x15f4448890f0de2 0x644888bfb0ac2 0x28ac63a89130146 0x1c1a21cc92308be) (w 0x186469984390d56 0x1bc448c8c01123a 0x31d422f8923121e 0x296c2df44399456)) (q (w 0x328c448881514ea 0x188448e8d5d091a 0x2464383850b0c32 0x1b2c3a0890f0de2) (w 0x28ac5fd85610872 0x64488871b1226 0x114c1f1443998ea 0x29d636087088d57))) (q (q (w 0x196c246860f182a 0x18325d4c619123a 0xd141a080270d5a 0x58457682530e12) (w 0x158438d855d02ca 0x15e444887ad0832 0x242c48a8ba90afa 0x203458c8c750d3e)) (q (w 0x1a1c40a8a5b1a62 0x2474246860f0cb6 0x1eb648c8a2b0c32 0xd0a3f7c1650fdd) (w 0x6840cf80fb024e 0x1abc39583750fde 0x224403787090d82 0x2ea460185610afa)))) (q (q (q (w 0x203c41786211ad6 0x187c26983e309ae 0x183c32d8687122e 0x1eb430c891d091a) (w 0x1be48c8c751456 0x241c3d6c31706dd 0x1bc4037870c8fdf 0x246c4918a2b121e)) (q (w 0x6448884391542 0x244c5158c750146 0x1be2468cb48033 0x28e36783130d75) (w 0x1cfa21cc06b0171 0x19c46144ba98ce6 0x2fee269858d07c6 0x207e35b881f0d71))) (q (q (w 0x31d400c8d690139 0xe341e14c019456 0x31f618b8c0c989f 0x2742958c010e19) (w 0x665158c750032 0x6fa600c381192d 0x224464bc08b03e2 0x4f40a78149116a)) (q (w 0x328e134862a9933 0x22444228c690f95 0x13c427a88b51212 0x74c0f581df03d2) (w 0x714489886d0a6a 0x31a633383e28f97 0x11de23b84091809 0xf8a670c2ab0515))))) (q (q (q (q (w 0x186412a4d3189da 0x19b439f4d378c4a 0x357e50385bc9abb 0xf8a62ccc5907c5) (w 0x32e638a858d1972 0x1a2a6b4c0df06dd 0x15c23d4d6d8fd2 0x35ce07f81aa9adf)) (q (w 0x1cb2695c4251a55 0xb5c3ab46c38d86 0x92c66742d185a2 0xb5e19082208497) (w 0x1afa667cbd718e9 0x14f4264879719f2 0x106421684311222 0x1bc448c85e319ee))) (q (q (w 0x13541f14cf98e32 0xfbc57687971aeb 0x1a22576c91707ea 0x20741e94d77859a) (w 0x96c14d87570ff2 0x96e19786870d16 0x242444882090789 0x1c74483837d0702)) (q (w 0x21143a583d386ea 0x243c378825b0936 0x2c3c34f88d5122a 0x20bc39787290fce) (w 0x248c48d865b0fca 0x1cc0458cc28ff3 0x1504282841908f6 0x20b43bd8a690a7e)))) (q (q (q (w 0x32641e9872f106e 0x1c6c488871d120e 0x1b221e9c019121a 0xf4a64cc7b51036) (w 0x243c48e891b0cb6 0x120424d88450e96 0x248c66787f90b72 0x20c448e8c751226)) (q (w 0x11345ad45b998ea 0x16e651485b88ff3 0x120424d83d31089 0x1c34360860f182a) (w 0x1c6448d865b0e12 0xf4e285891d121e 0x96c19784931931 0x246c32d872f0e52))) (q (q (w 0x2354485891519f2 0x247434f8019121a 0x2c3c3f18a691246 0xcbe3f2882f0fce) (w 0x1e5c1f184d50749 0x2bb4500860d0c3e 0x178c67b84250862 0xf4c3a543a5922e)) (q (w 0x1b221e9c9211246 0xf4c2dc4aed9a36 0x1ada1e9c91318ea 0x20c41e94b5b8d9a) (w 0x1bd458843d398ea 0xf4e1e989130b72 0xd0c1ba812b0789 0x1b34354872d0a6a)))))) (q (q (q (q (q (w 0x359448487070d82 0x244c2dd87e5105e 0xac460145b98c32 0x1b3c35386971822) (w 0xf8c383849f0d8e 0x35c42dc87cb0a52 0x246430c89170e32 0x243c5e289070de2)) (q (w 0x31d400c890d1246 0x14e448445b987a6 0x16e62dc874a8d8f 0x2cd23e5c703103d) (w 0x31e448c4b35893e 0xf5c6154cc38de2 0x333e661890e9857 0x333a2dcc3d30b72))) (q (q (w 0xf4c49085b90a16 0x34245bf83e287a7 0x20c41e945b98cca 0x7401e43d398ea) (w 0xf4e51483d2999f 0x1c64609840b18ad 0x28a625283d70e36 0x2432609c7d70359)) (q (w 0x1d245fb8019074a 0x1fd431b43a5921e 0x2f342ef813d029e 0xcbc26f84e3103e) (w 0xdd4360825b092e 0x2c3c417872f0e52 0x1f9c3f286f11632 0x235448a85bb0fc6)))) (q (q (q (w 0x196c34f8911121e 0x9ca12dc923123a 0x27ec0d38637008a 0x1dec58c82230356) (w 0x20dc41687f30f16 0x300c39487b50526 0x303c6b586c10926 0x246419787090b7a)) (q (w 0x242c48a86f10a02 0x247432d86f50d3e 0x1434288850b1246 0x1bd41d2891b04b6) (w 0x16c445a890f0e92 0x6448685ad1222 0x92c48c40459456 0x29a43788cc31ace))) (q (q (w 0x330a125c5bb0fc6 0x92e125825b8a16 0xdcc2ef826f0c75 0x4f429d83171732) (w 0x14144fd81a7120e 0x2c643f6877b0992 0xe3c36342738fc6 0x241c18b836f06ea)) (q (w 0x32f409e814f1122 0x1bc448c8273179a 0x248c2dd87e314d2 0x31d4022824b1236) (w 0x16c445a85ad1222 0x1d2400c890d121e 0x243c12d891307a6 0x244c1e98c75008a))))) (q (q (q (q (w 0x338c44840459456 0x73443688451212 0x7140e981d703b2 0x16c445a8913008a) (w 0x11600c890d07a6 0x32da125c61f0e09 0x178c35b881f09d2 0x28ac37886cb1232)) (q (w 0x24342d68c75121e 0xf4c02287490032 0x2f440a787ee84b7 0x16ec1398bcd027a) (w 0xcbe18386b884e7 0x9cc2858aa11621 0x243c3a4825b1236 0x16b448885b1116a))) (q (q (w 0x11463a8019121a 0x114662891307a6 0x24341e985b1116a 0x16fa022c9130032) (w 0x2f7212dc6870fd2 0x144c2df42738ef6 0xf4e1298c22874b 0x125e38d84d71a7d)) (q (w 0x137e12983f50c15 0x24342d688f518e9 0x248c2b389110032 0x34ba29dc0451226) (w 0x16b43a546c787de 0x1fbe22a83e28f17 0x1c1a3fac83118e9 0x1b2c5f388458c42)))) (q (q (q (w 0x14ec63a87111456 0x243c5fb8913008a 0x20c429d40459222 0x6448680450b5a) (w 0x1fa4346404598ea 0x1fa624d8b890a77 0x31523c5c71b0f15 0x5ec2d485db18fe)) (q (w 0x245c00c890d1aae 0xdba448c0450416 0x14ac51548d58636 0x31c448f809d120f) (w 0x5ec2d485d5008a 0x6448680451aae 0x4540de4915922e 0x16a462a85da923b))) (q (q (w 0x644868d5702f6 0x11448a8599122e 0xfbc30f8ae0922b 0x243c3788a2b1232) (w 0x16a4641891503ea 0x24340228d5702f6 0x224644889170032 0x175248aca6d06b9)) (q (w 0x5ec2d485a5120e 0x245c00c890d1aae 0x247c04e83d71122 0x247c47a804518e2) (w 0x6448685a918e2 0xc1c1a0409d808a 0x24342d487f49123 0x6604e80450032))))))) (q (q (q (q (q (q (w 0x1d02022c6d90e11 0x1b643a3409d8db2 0x241e27b83e28feb 0x176c2ec852b0f05) (w 0x2466335873c922f 0x1a5a515c6d30e81 0x2d92570c3e308b2 0x1c0c34b4b11893a)) (q (w 0x1cfa5e8c6710e7a 0x13cc3714bdd8562 0x2e225fbc70717cf 0x33c262ac49b1ada) (w 0x70262bc57d03c6 0x22c0e04c718222 0x320e228807098eb 0x1a32661c1490a7d))) (q (q (w 0x33163868b0f0c1e 0x338e01280e10449 0x3b267bc5671ac1 0x48427283290196) (w 0x60c29f8257053a 0x29a41dd83bd030a 0x1fb43f187a90ede 0x15f45f940ed86f6)) (q (w 0xa7614283728243 0x13962b38a5f1a81 0x1cba52fc5e30cad 0x9bc1634bf38702) (w 0x346e144837299f3 0x29723acc75916a9 0x1d52697c52106a2 0x1cb269fc14b029a)))) (q (q (q (w 0xe161c283bb0656 0x28ee1be8a3b1a81 0x355e2cc859507c5 0xeea222c4450cc5) (w 0xdc2331c3770692 0xbb41624d618726 0x35e62b48bcc9acf 0x35ee27984e90d6d)) (q (w 0x1826bec0850591 0xbbc1634d7f850e 0x360e2f18d7a9b03 0x361630186950591) (w 0x11fa6c3c2e3058d 0x13a426c4d898126 0x36363f18a029b17 0x8826c7c3310e81))) (q (q (w 0x13c45ab4d9181a6 0xb2459782ca96af 0x156c07285549b27 0x365e38b87429b2b) (w 0x34e62928d3916c9 0x1caa6ccc2ef0591 0x1822525c5bf1496 0x190c3a54d9b848a)) (q (w 0x7d40df46438d36 0x367e2d5815b1b3b 0x14f26d0c4e91869 0x10da6d1c5bb14d6) (w 0x369632b8651089e 0x1762564cac908c5 0xe741e24da78956 0x31ae1788c6a9b53))))) (q (q (q (q (w 0x35e0cf80d70345 0x327e50d85e3193d 0x36ae18986cf0d71 0xb126d6c1fd0791) (w 0x38c1b64daf848a 0xab434d4db186e2 0x36d60a281a89b67 0x15626dbc1e31119)) (q (w 0x1afa6dcc7150b1a 0x196422e4dbb8e36 0x3564384406380c6 0xb8c57c4d598e1a) (w 0x1c8c6234dbd8466 0x36fe22584be988f 0x1aaa6e0c0df0451 0x1aae2af855b09d6))) (q (q (w 0x128c58fcb1f08f9 0xb2c02d8d928947 0xb6c3ac8d409b87 0x371612783448eb3) (w 0xb2a6e3c4530aad 0x1a626e4c227044a 0x7ac43c4dcb8556 0xdec0f083bc9b9b)) (q (w 0x195c670864e9b9f 0x11ec20386aa99c3 0x5bc0df46ab88fe 0x3206640868882df) (w 0x1c34384860f0d82 0x374e58289c49ba3 0x131a6eac50b0e09 0xbcc6274dd788a6)))) (q (q (q (w 0x2ce059804085e7 0x18326ecc73b1a95 0x29526edc0210046 0x18326eec117022a) (w 0x13ac2ad4ddf804e 0x3702623cc4709b6 0x37861a28341022e 0xf642c48c9b1b71)) (q (w 0x326e30c86088b13 0x1d0a04bc0971639 0x2c2c6344db98cee 0x1c44625881e98d3) (w 0x102c1fc4c4b8d96 0x379632d872a9bc7 0x60a6f3c40907f1 0x2b0a074c14701d2))) (q (q (w 0x113c32b41478e26 0x12443464de98ca2 0x96e246825a9bd7 0x2b262468ac90b7d) (w 0x252445c81d71091 0x22f40a188989bdb 0x15f42dd4def9252 0x37ce33486509be3)) (q (w 0x254a6fac48d08c5 0x208a6fbc85f05d6 0x243f048238e2e 0x226fcc9c1001a) (w 0x37e26fdc2e505be 0x22ca6fec2e505be 0xa426ffc2e505be 0x380e1628e01854e)))))) (q (q (q (q (q (w 0x24cc006800911b5 0x381e04a81c09c0b 0x8941624e09821e 0x382e0068009044e) (w 0xb1c16280551949 0x38160078e04994b 0x329259bc5b1166d 0x3c7054e0d9b62)) (q (w 0x383670683709c17 0x343dc4e0f84ee 0x231c00788c70012 0x1cfc27b86e09c23) (w 0x3400788dc9c27 0xd1a70ac94b0012 0x237270bc24d0226 0x11545924e19812a))) (q (q (w 0x8c270dc6990d3a 0x386270ec08f012a 0xa9c1b74e19811e 0xfd40154e1f86e6) (w 0x388e67d83f69c43 0x1822712c5e30c19 0x384c6a24e278bc6 0x384e1cc866d0e26)) (q (w 0x1362714c1f71959 0x2d343704e2b89d6 0xb2c13d8d92969b 0x36f63398dbc9c5b) (w 0x1c4c13d866d0ca1 0x9dc5a183709c5f 0x1b7e5a686de9c63 0x2d36247849b12f5)))) (q (q (q (w 0x38ce2b38569115d 0x24bc0b6816911dd 0x38de5b8869c9c6b 0x1a6271cc5570e49) (w 0x10742304e3b8cca 0x176422b81a29c7b 0x23c0084e3f8b32 0x16fa720c0950112)) (q (w 0x39162858e43891e 0x2692723c7211b49 0x3926719889d0afa 0x392e2eb8b790b49) (w 0x1cfa726c721051d 0xe2c1e24e4f8d96 0x394e22c867c9ca3 0x3722723c2851c8d))) (q (q (w 0x1b046424b5196a2 0xf5c1ec85a4990b 0x2c4e7248b128b4b 0x232a5bec5a516f9) (w 0x394c3a04e498cb6 0x169c26c4e538e7e 0x376c12882c89cab 0x90e1218d7c9caf)) (q (w 0x3966042807f0f71 0x2a643778c29119d 0x12dc1f14e5b917e 0x1a3c25e4e5d8962) (w 0xb2225ec455081e 0x384272fc01f004a 0x397c6e04e618556 0x39961a283411cc7))))) (q (q (q (q (w 0x399e17482e31c21 0x1e0c2d1c58d0b45 0x39a627b8ccd08a6 0x195432987190bcd) (w 0x39b613d8df29cd7 0xc64187800f0bce 0x1c242098c2e9cdf 0xf646184e718e0e)) (q (w 0x30c673886e309e6 0x130e26183d70989 0xdba262c3dd097d 0xcd419c8bbd00b6) (w 0xac41624e738e92 0x12342de4e758556 0xb2402b82909cef 0x39ee1c883c29cf3))) (q (q (w 0x34561ec8b711a29 0x20463328cbf1021 0x335c65fc2e31169 0x39a43a14e7d8ce6) (w 0x1a941104e698e7e 0xd6c12b83290196 0x1d745e683bb0306 0x1fb407687a90ede)) (q (w 0x15a40a485bd1512 0x230c0f288c51162 0x186434c40cb9172 0x1bb446888c901db) (w 0x32c46043298dce 0x39a439d8e5a8197 0x163406546a5918e 0x233c352873d18a6)))) (q (q (q (w 0xe8c45b888d0652 0xdd41cc83a9055a 0xa4c46384811cd2 0x19cc6d940cb8ce6) (w 0x32c65f869a8653 0xb1a065ce7d0ce6 0x1740ba46a580e6 0x2a2673388b482eb)) (q (w 0x1c1a65fcb710ba9 0x1bbc45f4db38c4a 0x1b2c733c8cf1cb7 0x22fa6d9ce111b66) (w 0x186473ec8c90de2 0x39fc6a18db29cff 0x39fe20e85409b67 0x3702740c4b907c5))) (q (q (w 0xd041a280930132 0x13dc7254e838592 0x1d02742c7490bae 0x159c4604e87874e) (w 0x104c2048a009d13 0x1b3c1248e109d17 0x3a362f187190d6e 0x188430482451169)) (q (w 0x178c3678e8f9c22 0x1ae41888e8e9d23 0x3a3e2f187191d22 0x286c3dc84251ae9) (w 0x231c74782ab0502 0x35d61f783f50e32 0x10c41f184d50f71 0x231c6ba86571bd2)))))))) (q (q (q (q (q (q (q (w 0xfbc1fa85e30e32 0x3a3e31086089aeb 0x286c3378e8d1c22 0x1b3436783e3084a) (w 0x1c644638d750d6e 0x22d26bac3ef0bc6 0x35d454c4e8d850e 0xfdc00384d89aeb)) (q (w 0x1ee2748c3e30852 0x344668884d70866 0x195c1558c0f1c21 0x10241f98d111436) (w 0x35d42f1871907ae 0x3a4e54c86cf0d9a 0x37a450d86211cc1 0x3a4c1f18e91183e))) (q (q (w 0x35d42f18719118e 0x398654c86cf0d9a 0xa4749c3190f71 0x30241fb4e958c12) (w 0x35d474a86051813 0x3a562f187190d7e 0x1afc74a83f31d25 0x39862f187191cc2)) (q (w 0x305e38c85e3182d 0x3a442a883dd086d 0x1adc716874b19c2 0x384418b85e30e32) (w 0xa460f8621182e 0x39c3dc83f31bb6 0x231c73086b70d72 0x2a646ba85e30e32)))) (q (q (q (w 0x2cfc16388b487e7 0xfcc14086510562 0x304470885e30e32 0x305e2f18a990622) (w 0x35d432b8de91a21 0x2ecc35f83f3000a 0x3a342f18719182e 0x93c45a43f387e6)) (q (w 0xfce2f183f30c1a 0x5f245ac61f07c5 0x23423d4c1780ba 0xec2688c5a90956) (w 0x1d1a1d7c3af0472 0x2af21d8cccd0752 0x14644374abd8e22 0x103c3174d75927a))) (q (q (w 0x8ec15a8af89cc3 0x144c28c887a9d1b 0x222428a89b29d23 0x148443b4e939d22) (w 0xb941e44e95930a 0x175c20789069d2f 0x241e2d585db16f2 0xcd435780e70639)) (q (w 0x18ac34a82c681cf 0xf742604e99881e 0x3a544c94e9b87b2 0x10744ed4e9d9d26) (w 0x21d428a896c9d3f 0x3a8e19a83409d43 0x220a752c0e70685 0x26c2753c9ad0a2a))))) (q (q (q (q (w 0xf0a754c8870a2a 0xb12755c2df0746 0x37c18e4ead80ae 0x1d1a757c3450682) (w 0x3842758c5d50bc2 0x28da759c3a1073a 0x3ab41644a37850e 0x3ad622d80709d5b)) (q (w 0x6740d18743009e 0xf5c5da8a649d6f 0x3aee1f988ce9d73 0x3af637486e71192) (w 0x386c38384f318d1 0xd941a04c698e1a 0x99416443659d5e 0x3a6423e4ebf84d2))) (q (q (w 0x10ec4f74de39bc6 0x189470d4ec187ae 0x393e3888e4e9d87 0x382a583c115160d) (w 0x3b162f985e5048a 0xdbc1b882831b81 0xe3e1c783c49d8f 0x28b441f81ed1185)) (q (w 0x2d265a4868a945b 0x2982764c0f30275 0x14d2530c37b03ca 0x3b361eb8ecb87ba) (w 0x37622f0c2b10bc1 0x14c6414dd989ee 0x30be2fa8c2e9907 0x351a50dc7191435)))) (q (q (q (w 0x1c646c14d478e2e 0x28b65168dec9b07 0x25a6f6c2051b51 0x3a4474a40978b62) (w 0xe3e102838e9d23 0x325a6a2c7131a89 0x3c4594c978b62 0x36ae38e8daa9167)) (q (w 0x36f2714c10f1c51 0x1c4c4084dbd8476 0x34ee3898d3a9023 0x28a263bc1c718ed) (w 0x8e47094a298e92 0x2bc65788c3a9c27 0x16e261dc71f1941 0x17c464c45b98e26))) (q (q (w 0x326638c8c9e8be3 0x241a2c4c3e10b11 0x2c1473849078bea 0xec611d83b0993f) (w 0x3b0a650c2650689 0x145b74e718466 0x2eee11d8bba96df 0x33fa682c7191a09)) (q (w 0x16c42514cff8e2e 0x1aae2d686aa8947 0x2e4262dc71118b5 0x1c5c67e4b918b5a) (w 0x162638a858899fb 0x34ba5b7c1fd16dd 0x26c2514d2f83d6 0x378e5a28de28947)))))) (q (q (q (q (q (w 0x1ae2702c9331c09 0x1d4274acbb30dca 0xe1e3a68387069a 0x702700ce010585) (w 0x178c60d4ec3804a 0x382c6014c1b9402 0x3b4652d85ba9d9f 0x382c769c39f0785)) (q (w 0x260424788629dab 0x20f424788989daf 0x3ab415582909db3 0x1c6c4604edb858a) (w 0x3b7e5b287089dbb 0x2e465c885a5197d 0x318a65fc3d71649 0x4545cd4ee1883a))) (q (q (w 0x3b9622584369dc7 0xd0a765cecb097d 0x17dc6244ee78662 0x3bae2f98ee987be) (w 0x95618e800704a9 0x3bb62fa85f70d31 0x3bbe127824115f1 0x18b2778c01f0689)) (q (w 0x20bc5a94cbf997e 0x55c48e4ef38fca 0x3bde1278c9e9deb 0x3be608a8319068d) (w 0x3b041fc4efb9c32 0x17c3a744a38946 0x3bfe77b83449dfb 0x3292780c1df1129)))) (q (q (q (w 0x192411f4f0380b6 0x182467d862e9e0b 0x3c261f589849e0f 0x3c2e4618215107d) (w 0x2472786cee3001d 0x6fa787c1151a1a 0x3c4e0478f1182b2 0xa2a78ac5af11e9)) (q (w 0x3c5e328864f00be 0x2f92075c0eb141d 0x33ac30b4a0f83e6 0x3c6627d80fa99d7) (w 0x3c6e6f0824d0449 0x3c7608a81171b91 0x1c1a78fcf0d1e35 0x12444b84f218672))) (q (q (w 0x2245174f2390a6 0x26404987b8945f 0x3c9e2cd87409e4b 0x8fa759ceb30789) (w 0xc441a04f298622 0x3ac438987409e57 0xf142e985d10b96 0x3bdc1a045d1873e)) (q (w 0x1a02758c3110d9e 0x3722796c6511bd2 0x37ec0068f2f801e 0x1ef2798c2df05ca) (w 0xb7c6fd800d001e 0x3c3f84f3385ca 0x3cd64e28009001a 0x3432711ce230c19))))) (q (q (q (q (w 0x10c43a74d0d822a 0x343455b4f37800a 0x343604d8f1b1e3a 0x157a79ccc110609) (w 0x157e11f86b30d6a 0x26c479dc6ef1309 0x3cfe38c85e49e7b 0x14d27a0c41d0a85)) (q (w 0x1a5457d4f43962e 0x18ea7a2c6091c46 0x1c4466e4f47883a 0x1b5636a86bc99bb) (w 0x5da7a4c56712ad 0x9ec1624f4b81ba 0x346620e8d189e9b 0x156a7a7c415007d))) (q (q (w 0x12a410b4f518b4e 0xe2c7054f53895a 0x39341b74f55871a 0x393600580dd06d6) (w 0x8e4581890106dd 0xbe41e14f578716 0x3d6e32086989eb3 0x17927aec71d06d9)) (q (w 0xc5c68b8e950492 0x19cc36f8ba89d2b 0x3d7e155836c9753 0x3d8663e82611a2d) (w 0x24006800f0455 0xc344594f638be6 0x3d9e00782249ecb 0xb7c6274f69801a)))) (q (q (q (w 0x3db627686e29ed7 0xf0a7aac2411ea9 0x3dbe1c58b030576 0x38327b8c2e50785) (w 0x39da7b9c721050a 0x2cac5aa4ef39de6 0xc341b54b2b96a6 0x2141654f758726)) (q (w 0xbc417b8f649eef 0x3d7618b8f5c85e3 0xc5c68b80250685 0x3dee7b283429ef3) (w 0x8fa7bec025048e 0x1c5c39f4ab5956a 0x3e0639086509eff 0x2b9236fc6df1efd))) (q (q (w 0x153c26c4f8380aa 0x3e1e2cd81769f0b 0x3e2636b84f10e11 0x1c32778c0211de1) (w 0x11e2206c40f081a 0x14bc08c4f8b87e2 0xc5c18686e29f1b 0xdcc02a8b429f1f)) (q (w 0x3e4e12682ca9f23 0xdb27bac1631ee9 0xab47564f919f22 0x3e5e06e83429f2b) (w 0x19427ccc31506d6 0x3c1a7cdcf2d0562 0x32fc70d4f9d84d2 0x3e7e1278340997f))))))) (q (q (q (q (q (q (w 0xd0c1a282491ec9 0x3e8e1248e229f43 0x321629f8c850e59 0x1c327d2c4a90d39) (w 0x3e9e3128bf797ee 0x233c7d4c3f31195 0x3eb63108bf69f57 0xf242eb826715b5)) (q (w 0x84c1e44adb8426 0x364c02f8f449f5f 0x388c04d8ae50592 0x3d1611f8d27049e) (w 0x3ec638b839506dd 0x21aa7d9c5ad07ed 0x21aa7dac115022e 0x2443f800d001e))) (q (q (w 0x141c0d5487f90fe 0x2e9c38a87409f6f 0x9041a24ba78e2a 0x36c613b8db09f73) (w 0x3eee0078009044d 0x3c006800911c5 0xc3c1a048e392ea 0x3efe0a1889c9f7b)) (q (w 0x627e0c1a9144e 0x183c68e4fc39576 0x89c6b38c029a3b 0x3c0068009044a) (w 0xe7c1d186f51ba6 0x1ce43ea4c039f86 0x300c7e186250e0e 0x1f5636587068e73)))) (q (q (q (w 0x300e4b8841d132d 0x2e726b3c14f1f7d 0x244774b9d883a 0x20ea7dfc00d001e) (w 0x627e2c1e303be 0x53c4464fc785da 0x5144494fc98292 0x22dc082892a9f97)) (q (w 0x1cd434c4fcd90de 0x73c0e988528e6b 0x3f4600680109f9f 0x1ef27dfc9a91f7d) (w 0x26e4006800f0012 0x1cd639a83c29fa7 0x37e27eac39f0789 0x3f1c39a4df9801e))) (q (q (w 0x3f5e13f8f5c8e6b 0xd641ad804904e9 0x3f6622d86808093 0x8e47398e4d0449) (w 0xd041a180250672 0x1e4c40e4e73866a 0x1e4e192830b0d92 0x14bc38489070e19)) (q (w 0x34a27edc1fb120f 0x34a639685bb0d82 0x3f7620880a90079 0x3f7e2fc85f50e09) (w 0x118c1f5841d1395 0x1cc47424fe188ca 0x28ca398c7490bae 0x16645da4a6794ce))))) (q (q (q (q (w 0x2322742c9891136 0x1aea7f1c88103a2 0x3ab46f04fe5862e 0x3fa60448d809fcf) (w 0x29227f5c3eb08c9 0x24542a041fb83f6 0x29263758982922b 0xdec4ca8f271135)) (q (w 0x39d2793c74906fa 0xac405e4fed849e 0x15840cf4fef856e 0xef42de837b1136) (w 0x205c40a87a914b6 0x260c38a8b489fe3 0x29842be89950ad2 0xf94303898a9693))) (q (q (w 0x18d423085df0bfe 0x20e425c884e8bff 0x13b445f83e30286 0x10642ad855d0b5e) (w 0x17fe24089890bfe 0x16b4252858907c5 0x19944c685ff12da 0x1d0432c84550d1e)) (q (w 0x1c545a4898f0e86 0x26544f98ac71632 0x15a42be87a11306 0x226c1bd8a61077a) (w 0x12047f88989033e 0x16ac10081be894b 0x289c03989ee8b13 0x106420e875b12da)))) (q (q (q (w 0x17fe1ae89150f36 0x2952530cddd0379 0x3fc67048b4982b2 0x243a5a4cb49037d) (w 0xb4440e4ff385d6 0xb8417388e69feb 0x15e42ba87b69fef 0xcac7fa86c89ff3)) (q (w 0x20bc2de872b0aea 0x1a1c40a880f14b6 0xcbe360832e901f 0x2f8240ac4330cad) (w 0xc44473451d8a3a 0x3fd6089834497c3 0x308a7fdc69f1d5d 0x93c7ce4c2384a2))) (q (q (w 0x2246cf4f9d9482 0x182475f8f069b3f 0x3ffe12088e69ffb 0x184a7c8c2831f21) (w 0xdfc34482710d8a 0x2c3c31b8ce90e56 0x1e8c3d28b19105e 0xdf45198a670f42)) (q (w 0x57c52a437f8cb6 0x1bfc37d8c808c27 0x320667d83e28d8b 0x69a54ec1571539) (w 0x178c4c84ce981fe 0x40064c989f10dce 0x296c34686fd0b7d 0x1bf63d287a7161e)))))) (q (q (q (q (q (w 0xdf432d86c506fd 0x1b162f58d9286ff 0xb1a801c089037d 0x159c2de5005850e) (w 0x402604982c6a00f 0x226a805cddb1c45 0x53c45f500d8afa 0x2646c9500f9306)) (q (w 0x404e0ac8b72a023 0x3b425fac42d17e9 0x1cb459188350e02 0x1bec37c8a5c906b) (w 0x10bc23d46f9906a 0x20d60a6874c8df7 0x1a6a52ec6190e0d 0x2d94295862b095e))) (q (q (w 0x3d42591c7070e12 0x199c34d4ed18b0e 0x405e2978708a02b 0x81c0cd8e850269) (w 0x914747501982fe 0x239c80dc5e31d1f 0x407e0a1889aa03b 0x408607682ab1c35)) (q (w 0x239a811cb350d35 0x1952812c2e905c6 0x176a813c6670852 0x122814c5a90956) (w 0x3972024c77d0f12 0x2ed42ed85d70b2a 0x213c44d902b98fe 0x7640ea81cb130a)))) (q (q (q (w 0x74443b8989038a 0x4f46ce8b82a05b 0x40be16d8dea9b3b 0x78443b8a9d1135) (w 0x23c4278a5503ce 0x2a760e28089012a 0x6ea818c05b14a9 0x1362819c10b02ae)) (q (w 0x40c281ac6bf1766 0x40c606e82c71cbe 0x40de39786330a81 0x78443b8ff11135) (w 0x7040df80dd03ce 0x2d527f8ca9d038a 0x159c5878985195e 0x28cc53387a50ac2))) (q (q (w 0x17c2533c65b06fa 0x2dc2270c4e10802 0x2b34642503998ca 0xe844734c85905e) (w 0xd740398cf8a077 0x8141e44cf98352 0x39e673c8daea07b 0x40fe3bd875d19f1)) (q (w 0x239a820c4a9175d 0x40f46f682e505be 0x40ee1ce903aa07b 0x401a821ca710359) (w 0x16ac4c250078936 0x411e72e85daa08b 0x40c224ec49d1769 0x6fc0e0884f05de))))) (q (q (q (q (w 0x2f5a824ca9d1fe2 0x2c9a825c98d0b62 0x139c06280170802 0x16f439684470086) (w 0x60c0d481a70b76 0x1d6c52d882d030a 0xd6c3cd8a090eda 0x5e1c081430afa)) (q (w 0x10e0a785671a0d 0x2aea062c71b1305 0xea447344478662 0x282467c476d874e) (w 0x335c6664b2793e6 0x1832826c6730e86 0x1a72827c2c908ea 0x2eda828c4150822))) (q (q (w 0x2dc434d4bb78fae 0x415633688e6a0a7 0x239a82bc5450d75 0x28ae388876d1456) (w 0x330a82cc17b0ba9 0x1b64473505b8ad2 0x417e1558742a0bb 0x1fb2830c14306b5)) (q (w 0x188c71b4b819702 0x419602c8a54a0c7 0x6f40df810b14ad 0x343c29285d694af) (w 0x7b48228ff0a0cf 0x40cc7048b489fe3 0x411681881be9693 0x295c047815714a9)))) (q (q (q (w 0x295e0f78e091692 0x68a5a4d0450381 0x149c72e504589ea 0x1d02834c5d70bb2) (w 0x11ea835c7110d96 0x213a6ebc9ef1bae 0x16c44b6506d9782 0x41c61d188e6a0df)) (q (w 0x280c32c84810f39 0x1c34360850b0e56 0x262c4c78ad714ba 0x1c342798bbaa0e7) (w 0x2b5c0768a5d18d2 0x2eee4c58989131e 0x1a6c585845907c5 0x297e38c8a5ea0eb))) (q (q (w 0x1d4441ac14b1069 0x196c5b1898e8ea3 0x16a45264b638cb2 0x29965b28a64949b) (w 0x16640bd8b650bb5 0x16645b250778b2a 0x41c283cc5d90bb6 0x2e845a55071873e)) (q (w 0x10b46fa896ca0f7 0x2e3c62c4df58832 0x316638883d907ba 0x1a6a83ec6d10e81) (w 0x1b44640507f8cca 0x13c483a4c818bc6 0x41ac2cd889aa0eb 0x3ea840c37506f6)))))))))) (q (q (q (q (q (w 0x115406b87470db2 0x14bc2928e3f08ae 0x7d483c85d716ca 0xdd41bd889b0b36) (w 0x32123a3c5ab1312 0x28ea71fc567029e 0x20d4166908384de 0x376c0098e5715ca)) (q (w 0x24ac472895b1c46 0x1ec69f4e57849e 0x1572842c1a70356 0x2b94009856120ca) (w 0xd6c137813d1a7e 0xc1c18c86b5147a 0x395c84280ff068e 0x25b428e8ff91522))) (q (q (w 0x260c38d874b0b5a 0x93c2b385790aea 0x282452d89f10df2 0xeec3d087a713e6) (w 0x23944c3895b03b2 0x264c495837d130a 0x71454e8c708a3b 0x159c69786f910ee)) (q (w 0xdf44c28f151306 0x147445f89931256 0x395e6e289f0947b 0x34bc43b90658222) (w 0x28f42d789830ace 0xdf44c2851d117e 0x295228ec9931256 0x20e0dd8bd30106)))) (q (q (q (w 0x14764ca851d121d 0x264251ec6e71325 0x16bc4c14bd38dce 0x28f651e8990a10f) (w 0x159c062451d8a3a 0x24ac1be86f90e96 0x3164c281d91326 0x2b92844c5e31c45)) (q (w 0x1ad42ae805f00b2 0x44c6e08e2302ca 0x27c41278dc51f3e 0x15f44c1889b0b5a) (w 0x1d2437c85610ace 0x21dc495837d018a 0x22fc0ec899306a2 0x16c35540c5930a))) (q (q (w 0x243a845c657167e 0x31628e8995018a 0x574846c1ef14a1 0x159c2be89831136) (w 0x314832890ea11f 0x264c28e835110ee 0x159c843908e818b 0x264c0628bd28a3b)) (q (w 0x53c53d8e3e818b 0x20bc81b835c9c7f 0x1e8c5048a6920cb 0x17fc61350878f42) (w 0x93c81b8c390b7a 0x3a0c3ee87ed106e 0x421c6a082cd207e 0x26344c18567029e))))) (q (q (q (w 0xdf43a58bd70e36 0x26140ec892b132a 0x1e8c5048e3e8bff 0x11042704c278f42) (w 0x16f4396872f070a 0x20dc61c853f0b76 0xb3481f87dd0fda 0x159c0a78c271a82)) (q (w 0x17fc3a485ad1306 0x24ac4ca837d12b6 0x76434f80c50dea 0x1c644c64441930a) (w 0x53c2b39087184e 0x1f7420e8c3889c3 0x53c5eb903f131a 0x350416685ff9256))) (q (w 0x26541be856709c2 0x25b44c281d91256 0x183c6ea44e18882 0x1cac5ed85bf0d82) (w 0x1e9c4178b0f14b6 0x309e24687a30f4a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,20771215915279992755492794126762762269),(12,174),(28,954875282531164297),(33,309514329630138465305336471574),(34,139104932790453),(36,52174349017582079009859655311179448354),(49,8117504253868194504717),(55,111225787599529900205940815),(58,12322888955985366491143),(65,396188873054937677396115071062),(75,1040445877024710791),(78,9335178538107838890165),(81,9224493566766748229813),(89,7711639835105849180297),(98,9298276029014987161665),(101,9335178533706638016542),(104,16308936854),(107,8117414157133615882380),(108,116560246309013),(115,134704335896755),(116,703177750965524787600633831443),(117,136125575894832257351907518491613175422997),(118,1121528814205984944),(126,65289816489413132611166344),(144,37782510927659966457446429),(163,139103993340111),(183,8191340745017036750987),(186,7490215850328657715346),(188,981886983952629915),(189,1026944424327389391),(197,1013416029702004872),(253,8302034746649273950361),(272,34458075442046894512341010),(273,194621209362531),(274,91819019944070),(275,94018043199622),(276,98416089710726),(277,124804368777350),(278,14905419600110310195234),(279,95117554827398),(280,99515601338502),(287,16242262243),(289,792729753027223687),(293,1121530463137759433),(298,599232499111751435999570624679),(301,34156139369260888915304480),(310,8560081976655523029137),(313,1950137255880548374),(314,1342130966025822218),(325,837765199746654346),(326,1053944579064430763),(327,1053937981860438154),(328,1053944578930204810),(334,9224430485583491883162),(360,123616834470152191827386402),(363,34458075464564892649193490),(376,8412584595155989176465),(377,132504104689837),(384,1080969475564880016),(385,136903694622889),(389,1378164161628233746),(397,1094477525801844870),(398,1089973376486105234),(404,1139543210836074669),(407,1126033512672960563),(434,1130536560062005414),(447,170161290326082713192072152560028587786274),(450,114859759342597481028821024),(451,1115127105272613118710286232465629873531076614),(455,106115422724249),(466,12987052816778589241376),(471,1135012671898730652),(472,9335151509361906786461),(489,127008761307271),(490,14794739153262386675778),(505,1094503917570736158),(514,125732122559049518329413640),(518,16711819465),(527,12175328513094859710474),(528,827043686533867342118183862342),(540,53199119357155448965939336),(544,5111768926686797329879801566601247),(545,1504253408134668358),(546,13429788193594314203180),(547,1085473625216540847),(571,8486502192334641946826),(580,34155069322960336895287313),(587,8966117539901095518355),(590,8412728726838752960665),(593,38884584380628900704251967597477707910),(594,2453366479137217917934339754309762496416055328),(595,1026937277300465809),(606,1067481219825541326),(609,1080987069898670224),(610,8265100726655300206736),(616,2312407645893552182416986062536710),(623,127558852665479),(624,41875611047422777198198892043191197727),(626,309514329630138468605683433504),(654,5866753734908612157526),(668,5050916748228279694518374927663136),(669,1589832797848731696),(687,70730536269184798213693594),(708,1013416029702013070),(709,1026942225773822109),(710,1139536064883155144),(721,626466576915257210063367504028),(722,1135028616763613340),(732,9335137998015148269772),(744,626471412655375103085052829868),(752,130307833077937),(754,15705358563),(755,16242229475),(756,136355079839911),(757,8191291231262410662027),(760,297140974714950986839901093940),(767,2709842743271417544448504387215311304432812063),(777,6899789433930282745942),(778,136905506881749),(779,13282196222757367775272),(789,1080992019110232232),(790,1117020816129196200),(791,1117024664621220008),(799,134706483716262),(801,8892389111500186714283),(816,13429734148749316948012),(817,11806208973589042167833),(828,1135039063399416012),(829,1135039063399415980),(830,1080994218401956012),(831,623997044324487282064988283088),(832,1135039063399170220),(850,96768768688143),(853,75566276427614066379538574),(865,14020088512500852293692),(866,4746633555503714060875136652066958),(867,1121523315976560841),(868,13724918087124272185396),(874,8966135550450710519986),(879,626473226892803394847127330996),(880,1117027414004367540),(881,1135041812513849524),(882,1135043461982617780),(889,1837534626316075094),(892,37783396411922745173442592),(893,8191340771408537043083),(894,97020761645099918557577248),(903,136904298733721),(920,75869135098843875815719068),(922,1139548710609158337),(924,139104932995265),(931,626472923812424382558495023163),(934,14351864145614343323654),(935,8486502186836680622214),(936,16616688732437931716369072554770653190),(937,14942159955973048975366),(938,15089733908562725388294),(939,15089887040847405711394),(940,309519165923712737481087778833),(941,3514655),(942,3547451),(943,309519165923766794971811274812),(944,3481873),(945,9298028310144358809756),(946,3547417),(949,3416349),(950,1139514620849135702),(951,3547421),(952,3121439),(956,1121529912374952103),(957,3547423),(958,14647165183078376472610),(959,297135834677144667480610062360),(960,14499591248083033849922),(961,1139536065151606984),(962,1801505829297111126),(963,8228094636420488282251),(965,16309248207),(967,1441249191900184608),(968,3219763),(969,4427745561524495081490),(971,1094503916161794222),(972,76171477315286115515252910),(974,1121528814205984976),(975,80273610948675),(980,3547457),(981,3219811),(982,1126033510123397274),(983,1765477032278147158),(984,14647165200672710262850),(985,3219787),(986,14942313105852063088706),(987,15052993570294320398402),(988,711649014735487006),(989,3187019),(990,1035908187906162790),(992,34156139261164601313984526),(994,3481935),(995,3514703),(997,619045284241128230911152431316),(998,3383639),(999,3449175),(1002,139104933011688),(1003,2842911),(1005,3514715),(1008,1089951383434608754),(1012,34155991763778151360233489),(1013,1080944184179867760),(1015,1067478470241165512),(1016,1116972981198831736),(1018,9335174027361385939125),(1020,1026942225639629000),(1021,2974017),(1022,3416427),(1024,3481963),(1029,26296350451642499535708185),(1031,766337575508001344960132722651792917652743708906667393056),(1032,1139543212648267957),(1033,3579064710499651502097),(1034,9224430507026720047243),(1039,9224471048769685373140),(1040,1728659),(1041,1139540462862344379),(1042,11585118278274758623261),(1043,16913465468),(1044,1040455770683261063),(1045,111526764432600378628030481),(1047,3416445),(1048,16980533470),(1050,117570471193471488694116358),(1052,10551893412126692425745),(1057,1035923583082487945),(1058,136905574113449),(1077,684627416971264024),(1087,810742502202212376),(1096,1359923),(1113,1026919683100868776),(1114,9187528014429429596364),(1130,75566829690313690879967366),(1131,1504311682318065678),(1133,837749804301860922),(1134,864771402066083904),(1135,86441553801713006451875865),(1137,927840490828922958),(1139,98967590600790),(1141,981864992377716826),(1143,1008886590141939808),(1144,7822338331537795268742),(1146,16309272795),(1148,11806208973589243494429),(1150,1085489020191482032),(1152,1053937981860438171),(1154,1134987379708313724),(1155,1121520013012099225),(1162,27808651491857247890653210),(1163,76473745596118427655340192),(1164,9335178535360066715853),(1166,999887088878043283),(1268,1458311),(1269,12322934001327489499206),(1270,125359158403281),(1271,999912930287362190),(1272,2031846),(1273,3383583),(1274,2629919),(1275,1634842402890383392),(1276,1292568831210160160),(1277,10551947470165694996502),(1278,5801383230797183359292692140400662),(1279,8191286726563405881489),(1280,1094503917638443206),(1281,12986944725439260139551),(1282,2892063),(1283,1589788262728384526),(1284,3383611),(1285,8855473062466563088465),(1286,8855148803293056737310),(1287,139101174227101),(1288,74962256293719262832951494),(1289,1026940026280878283),(1290,68916963049800271264268430),(1291,1117027414004408500),(1292,1058448728514674830),(1293,1094504467595583690),(1294,11745280135),(1295,11745304711),(1296,8855139778499468304443),(1297,1458199),(1298,1884281),(1299,10551947470165694996494),(1300,9298289550262921715913),(1301,76473524199131605439324246),(1302,1008911880251637793),(1303,8302034728504513446033),(1304,75566497644411818020651146),(1305,11806479192865622130736),(1306,109962371203209),(1307,9224435015571264102539),(1308,1139548161054187691),(1309,37781330205425513064038426),(1310,16644980822),(1311,1139543212648366288),(1312,127558852821167),(1313,8338793078423387160640),(1314,9335178538109382574258),(1315,19647258394216945615552526),(1316,14630723674),(1317,309520072655047510439846445088),(1318,1085491219751624864),(1319,1121530463808848073),(1320,999887088878043289),(1321,8191286710067912761498),(1322,80273610948694),(1323,8191142586083542507606),(1324,1292586425543950368),(1325,3514721),(1326,136905574195431),(1327,1094503917571096746),(1328,8191075032088930500694),(1329,132504104542368),(1330,616566985757479887894736347296),(1331,302197328921290061120395395934200994922544),(1332,3383643),(1333,2892123),(1334,2842939),(1335,3416379),(1336,2580767),(1337,3121499),(1338,16711876725),(1339,127005405601962),(1340,67705712620638843091812430),(1341,1414228693312036890),(1342,139105000005852),(1343,127558852591791),(1344,792729753295634571),(1345,869298093920985248),(1346,127005539819670),(1347,2892119),(1348,1085466478122352670),(1349,16644833376),(1350,8523422688884410425519),(1351,932341891634380959),(1352,14315123807345938333762),(1353,139105000005820),(1354,16779059359),(1355,16644522042),(1356,16644292638),(1357,8191142586633432547467),(1358,67101840065188679144448033),(1359,1013412731167121555),(1360,139104933011672),(1361,16980361403),(1362,1126006022265520301),(1363,1126003273486450827),(1364,75566054922554048051929227),(1365,29319845722916825407553568),(1366,7084265876919165763648),(1367,82473171107974),(1368,1058448728581857446),(1369,8191196638075298168971),(1370,8929287105995609694383),(1371,932341340804694166),(1372,16241918016),(1373,132504104698031),(1374,1139547611231699122),(1375,1094504467595583658),(1376,16980361435),(1377,16779059407),(1378,127005405601934),(1379,3383631),(1380,34155733468823776722681870),(1381,29319698112943135964528654),(1382,3416411),(1383,9298280537558256320614),(1384,1139547611231748312),(1385,2744607),(1386,24181431293125797785845777),(1387,1121524407836917846),(1388,1085494517078286505),(1389,8302034751046783672473),(1390,1085473625686253728),(1391,2031845),(1392,72846340947973834312122568),(1393,12685058214),(1394,127005338452110),(1395,34156139261156903793066016),(1396,1134992872366907451),(1397,8929061886975671803965),(1398,2434178864865468816020628893401122),(1399,1130538209128112274),(1400,76171551124784806201295058),(1401,842269899086741643),(1402,8670987641972487217325),(1403,1085481871218122919),(1404,74962293209726508034556072),(1405,936862535503962271),(1406,106114617516174),(1407,1982567),(1408,8486340030308973068315),(1409,1126006022265544874),(1410,2040037),(1411,12550660243),(1412,12550611091),(1413,132505715417264),(1414,594278926894212714844285698190),(1415,3481969),(1416,9187505493132019638479),(1417,1135030266030686301),(1418,1126029113016426669),(1419,1080987070167130256),(1420,3383659),(1421,8855301943827295961232),(1422,8523395675534191083655),(1423,579423041812259353445935464586),(1424,6494024117452704669832),(1425,616567892747015025344051019944),(1426,1135037413930401964),(1427,1022591671642417824964089733146),(1428,2028404384168011861222355525255174),(1429,37783101309053563100954672),(1430,8191291231259122057351),(1431,1053944579265749130),(1432,76169447916702588443394204),(1433,9298244486775166017692),(1434,1085492868750647503),(1435,932333094467453063),(1436,1126029114626760843),(1437,8670969634171181908110),(1438,72846488503903778604712080),(1439,1126029114626662539),(1440,1139548160517701813),(1441,103915594293390),(1442,96218677321870),(1443,1013397337668722827),(1444,67101877030743771349893206),(1445,1085497268072218825),(1446,1080977166776803345),(1447,1085491220020134095),(1448,7637740263871517638790),(1449,14020088508102268911676),(1450,13577366650333239574576),(1451,8412728729038447386824),(1452,7084252354570109820987),(1453,9224493566767822184658),(1454,1058442130840871051),(1455,8855301946026721869968),(1456,7084401006900703273116),(1457,68009715098071668041277526),(1458,1121521666642092236),(1459,1026944424931451080),(1460,14899962043),(1461,5050914267817201515230301978230923),(1462,1058442130840731787),(1463,515043509754858294182025461899),(1464,1085492869623087313),(1465,8191075032088930558091),(1466,1121530462735163553),(1467,133603213492374),(1468,1013431976446238880),(1469,1126033510056149146),(1470,76170628670473784838586524),(1471,1139548160517677269),(1472,1589803657770450970),(1473,981870486445580315),(1474,11342651527),(1475,119310837670022),(1476,12987016787981636993041),(1477,1126034063570518203),(1478,16308986006),(1479,1126033512673812693),(1480,23021338347661456369450488416168370944172988350620),(1481,1292586425544015904),(1482,29319845722898681519357974),(1483,10551929440923711389721),(1484,133605831098555),(1485,12147933331),(1486,264946977058585753522872246294),(1487,309504657042854804172140847118),(1488,127007620407462),(1489,1292566082363932698),(1490,1562766664964194318),(1491,1139544860909068461),(1492,626473226892803397595906343085),(1493,11806479192865420607517),(1494,13356005721448725102666),(1495,1121528813870252208),(1496,106115489833113),(1497,1126033512673747122),(1498,1026944424662892697),(1499,86744375574962615928217629),(1500,8892398121998244970669),(1501,9298280506221369540694),(1502,1126034609567867050),(1503,29319698112917294823981078),(1504,34155069322960886986653713),(1505,10551803340134145040406),(1506,16309272763),(1507,1139544862452711644),(1508,515043509127709532471063355532),(1509,999913480378343563),(1510,29319845736440270149648410),(1511,8191070525190499868814),(1512,626473226929692370600772370637),(1513,16241336406),(1514,29319698112943136233275424),(1515,16309379294),(1516,1126002722589589565),(1517,13577312604388730871887),(1518,9335178535356912246957),(1519,132506655146153),(1520,1094473127285817430),(1521,1035925232752582790),(1522,139101174235293),(1523,1135041812513890484),(1524,24181431311140196295327761),(1525,16309297371),(1526,139101174210713),(1527,8302034751047790174353),(1528,1589788262728417302),(1529,14020088505352482938909),(1530,8670969634171249090695),(1531,1135044011537268916),(1532,23879015370781403396653070),(1533,626472924476876542457144828104),(1534,8191286724910715617415),(1535,123708011675801),(1536,940939013525403965817992208413),(1537,8265123242997524987979),(1538,8486502187386772472008),(1539,240187873930747283524966146070),(1540,113263121064102),(1541,1630343),(1542,126455783997608),(1543,136904701575337),(1544,136904701657257),(1545,1562766114872803342),(1546,37783212016548400826384464),(1547,8043694749126906568850),(1548,1126036812349587637),(1549,8966176093294126809288),(1550,8043708269824413597895),(1551,1044962122311254216),(1552,11946827945),(1553,1040455772629491847),(1554,1121530463808970968),(1555,6511270014694851639023878866960416),(1556,1139547611231781084),(1557,8671005664617535496397),(1558,1090000317541212365),(1559,1080992019110232231),(1560,623997044361407791260415459495),(1561,1711502556964552764),(1562,119860996235415),(1563,1126036812349456565),(1564,12765561280205473407007),(1565,76171182131347190535807180),(1566,1508759207657734176),(1567,3579082724901046706193),(1568,240186966941230169821418872849),(1569,15503401095),(1570,136905573965977),(1571,5071201630995395302386007379427467),(1572,75566571647587286204924108),(1573,76473745663678469648425178),(1574,1139544312227045589),(1575,106115422879917),(1576,71032767724081858169102478),(1577,76473561196237732687126728),(1578,34156139337730741036646417),(1579,37783211944479808718872593),(1580,626472924476872042156656443605),(1581,5132053817914142915542930924675276),(1582,9224218816401005338781),(1583,66497229585940075653529739),(1584,8296213655892576140887563882840074),(1585,4612172457219889520669),(1586,9187573055923462873301),(1587,9187573055923462799573),(1588,623997044324500793413625839788),(1589,869289846577012881),(1590,1292601820317450300),(1591,309519165813032273038830600224),(1592,999887088878035086),(1593,104576695564619044209549341),(1594,8191286701821508370577),(1595,10551947485558790660121),(1596,136905372786904),(1597,4503239689706928515274841466798220),(1598,1094501165839007912),(1599,1013431975707648145),(1600,626471715551029907880077263014),(1601,111611974123661),(1602,8458383848191200402402953375744026),(1603,282280554205720108030715330578),(1604,1126034063569346611),(1605,16308756627),(1606,128108608643250),(1607,1121530463137849522),(1608,1228851),(1609,27808651527870649867649046),(1610,69521425919072440157798539),(1611,932332544577454225),(1612,76171292834334579537576138),(1613,1121528813870399654),(1614,76171551088751611135893706),(1615,1121530463741853863),(1616,15637749910),(1617,1080992019110232241),(1618,792729753094414482),(1619,417815),(1620,2434149150677748508063339809095720),(1621,2271899778577775247328590166507564),(1622,8191075032088662122631),(1623,1013431976714305617),(1624,10551929440373620023313),(1625,8855306445777454497936),(1626,13577366650333239771216),(1627,139104932790485),(1628,76473745632148873740386504),(1629,9187564043226314293448),(1630,12765709898993713274909),(1631,5111781311226231937892171847663784),(1632,544757697290793403921059741836),(1633,12765561280206010277917),(1634,15680853977715173883952),(1635,75566571647587286406349006),(1636,29319845722916825407553565),(1637,12765628834750780817487),(1638,1139536064882999453),(1639,900812295659192457),(1640,15503532182),(1641,14020088509751939129436),(1642,15772401851),(1643,132506990485680),(1644,1085495067505336465),(1645,623996742166823858302160109778),(1646,1139544311555596466),(1647,76473745663678469782593736),(1648,75566534713553545852207242),(1649,116009685147786),(1650,1085496717980950733),(1651,132504104444049),(1652,1288112508703596570),(1653,2434149150677748454006948261855266),(1654,15772401883),(1655,62870046276201970373058696),(1656,37783211944482009621430304),(1657,1504313881341321230),(1658,1504313885569187919),(1659,309514329630174497402702397472),(1660,6369384770448288444354576615989274),(1661,127008761258150),(1662,1139516821147566234),(1663,76473524203656097062863002),(1664,29319845722916825340444701),(1665,1135043461982617789),(1666,73450951463264434129682638),(1667,29319845686869884500394006),(1668,1139543212648243401),(1669,9224218816400468451467),(1670,113811198828682),(1671,72846193360510996046315680),(1672,1013423729169260689),(1673,9224430486133851660442),(1674,76171219020334487710736585),(1675,16308986022),(1676,10588913033502559690766),(1677,9224430485583491711115),(1678,16711065705),(1679,262473513392650549699564290058),(1680,454634856505781752285016908601761049657410),(1681,37782916796570231252451357),(1682,9335178535360469369037),(1683,15503450247),(1684,940940824516056648283975024672),(1685,9224457533572756660429),(1686,9187564044325960188108),(1687,4464548965583463874585),(1688,1103507267192979656),(1689,1044962122311344334),(1690,1121521666105114777),(1691,9187564044322335940742),(1692,75264524660127665212891353),(1693,1139539913106604205),(1694,11806479192865622130720),(1695,123615100291544634567647238),(1696,11806479192865622065184),(1697,139104932921525),(1698,1139539913106481325),(1699,1139547609687875765),(1700,136903694917813),(1701,1135041812513849533),(1702,9335178530961013186717),(1703,1139539913106366621),(1704,16980467934),(1705,136905372663977),(1706,7969754636150751019153),(1707,1026944424931295389),(1708,623997044361407791259610415304),(1709,76473450479742294387597524),(1710,9335178535360066453677),(1711,29319845686869884500361230),(1712,9224214309502306197658),(1713,119310837670039),(1714,5050916748228279694518374927654944),(1715,981870484633411611),(1716,9224218816399394660499),(1717,136905506881717),(1718,1589832798117167152),(1719,8191291231262544846987),(1720,9298244509318174679241),(1721,1288112508703596558),(1722,9150422813659485626426),(1723,1657421977235587176),(1724,29319808829438021958082586),(1725,1126033512673779925),(1726,792729752825897095),(1727,71031845175179849388621963),(1728,1085463728873414798),(1729,1094503917571219669),(1730,72846377854976078946623630),(1731,1085463729074946190),(1732,8191286724913870004363),(1733,119861331779730),(1734,15200554014284406333471),(1735,9335178535359059763379),(1736,34458075581659033186435112),(1737,8633913992245169733770),(1738,9224371956933029609619),(1739,1139540462862303419),(1740,1085463728604979342),(1741,1044962122311000233),(1742,557140121104906302173015924763),(1743,8301877102517555536017),(1744,119861331779735),(1745,29319845736440270149992480),(1746,75566534713562343287373962),(1747,8302034753246746378385),(1748,106115020095645),(1749,1121529913046163637),(1750,106114684543121),(1751,1040428282691272873),(1752,9224218816400804126867),(1753,9335174030106943537182),(1754,10551947455322220896270),(1755,5829873742162616893457),(1756,9335178522163913654445),(1757,1094498968963530930),(1758,9335169526511208620205),(1759,8265082710607321956496),(1760,98416425255046),(1761,8633913992245169840270),(1762,15503581334),(1763,67103463608387038451679386),(1764,788210208669253766),(1765,1085495065357689003),(1766,8043465016613079097377),(1767,11806208973588706598929),(1768,75263601827462591728287792),(1769,1876088),(1770,136905574121561),(1771,594278926894230729243063615630),(1772,134706416558269),(1773,127008760782983),(1774,87421308977238),(1775,1040455769877831815),(1776,11141374090),(1777,576949579732901759349121204358),(1778,14020088509751939129404),(1779,126458401448070),(1780,1126029114627170474),(1781,13577312602188029493265),(1782,106115020071065),(1783,7600896314770914394139),(1784,12987070831177165439005),(1785,9224457533572756381866),(1786,827014978715124580234686021646),(1787,8929021365024385925136),(1788,8929251051358054056050),(1789,8412584591307564245127),(1790,73147133340642768407642226),(1791,68915892971992665942253714),(1792,579413066993516285054074077322),(1793,70729134154481968390389898),(1794,837768498281513018),(1795,8191142586633432514695),(1796,8191142586633432539271),(1797,8412526042313250930856),(1798,9224218816400871252138),(1799,9224218816400871252141),(1800,810742502202261534),(1801,9335169527061300076717),(1802,864790096045736000),(1803,97868280176775),(1804,7084337941660231131200),(1805,9298244509318241452204),(1806,815247750492995727),(1807,1126002723126616218),(1808,69823103782471361639809159),(1809,1040455772562309254),(1810,1094503917571063974),(1811,1094503917638443174),(1812,999886538719502471),(1813,121510666330258),(1814,6862977020473640075402),(1815,1139539913509036205),(1816,9224214306203972616334),(1817,1134992874514653275),(1818,8264857502583775559738),(1819,8892375604000980631728),(1820,41875773351269075931663118124140937370),(1821,1139543212648366256),(1822,12322906976431257542726),(1824,788217355763310608),(1825,12986944725439192760337),(1826,12987485162342279544849),(1827,71032730812578761746538634),(1828,8633787863964255625246),(1829,623989790068521253647527706780),(1830,56826413405907541311021203),(1831,1139547611231781052),(1832,106115422920864),(1833,76473782561672416254722220),(1834,1013432525933666450),(1835,16644432022),(1836,6457072074813548388382),(1837,10604142622),(1838,1026944424327389329),(1839,96768768532615),(1840,1117024664621293736),(1841,806241102067851402),(1842,96768768655498),(1843,16241639454),(1844,76473782525637020488368316),(1845,1062978720112394410),(1846,9224457533572756398253),(1847,5071199159044731590831817683697811),(1848,9298280541963685331113),(1849,1103504516803109038),(1850,130303873360038),(1851,12987016787981905813536),(1852,579425760714622238660811366566),(1853,139101174456496),(1854,15436333086),(1855,12765628834750780792858),(1856,8892357580805304320145),(1857,113811266068646),(1858,8302030247994227081244),(1859,9335178535359059763357),(1860,8043492053604476100638),(1861,1094503917571219657),(1862,74962293182682366792278184),(1863,1121523315976298665),(1864,123155503849561),(1865,1117015863091470423),(1866,623997346814237136797377659049),(1867,106114617516192),(1868,70428415436174596618125454),(1869,1080981022584717456),(1870,136354475475033),(1871,9298212923638247186507),(1872,927825092632322126),(1873,16443154598),(1874,134704335896726),(1875,8634085116382599127127),(1876,8929233021562488823895),(1877,139101174358189),(1878,96768768655499),(1879,133053390684326),(1880,1121529913985638575),(1881,7121199905160819875870),(1882,1067447679351627914),(1883,5132068666241372136679530912972944),(1884,72846193360510994770821273),(1885,1058472916629209118),(1886,129203220455454),(1887,128104850071694),(1888,70730351783723065471516810),(1889,8191106557836413485191),(1890,70730536080009972552138919),(1891,75564800543955386132258950),(1892,7969808679346547925128),(1893,67707852726712808970059920),(1894,123159866613912),(1895,1026919682899542184),(1896,9224385467181014687898),(1897,139101174407344),(1898,76472970675214403706912936),(1899,9298086833846011830353),(1900,7600761199081552486428),(1901,8744810635517526139046),(1902,1130537107736707102),(1903,1121530462936506572),(1904,37782916841612276182507549),(1905,12148007059),(1906,981899631557959818),(1907,12685058198),(1908,9224430508676457644238),(1909,1126029114828603598),(1910,16175112368),(1911,74962293209725405033259175),(1912,1171591),(1913,309519165923789313519502458912),(1914,999887088878067859),(1915,1121530463741403303),(1916,133601804148883),(1917,73449327879534231757643840),(1918,69521425914549045226987654),(1919,1121530463741403286),(1920,7084252339176946802713),(1921,792729752087707787),(1922,138004951490731),(1923,9150666051479267508390),(1924,1008862947822919751),(1925,7121168378859754864656),(1926,1026915284316053651),(1927,122056529404051),(1928,8191075032089131860107),(1929,8191142586633432572043),(1930,16309248159),(1931,75566571647587284057178284),(1932,1103480874954039442),(1933,96217938935946),(1934,788217356098846858),(1935,8412503522115620954250),(1936,136904768463029),(1937,8265069165717538734161),(1938,7637740263321761865758),(1939,604182749476713477929618087995),(1940,128658095644851),(1941,16308936870),(1942,76171551088751611135492266),(1943,564555066033151200969620537478),(1944,8412584591307564245134),(1945,69521647212432485109850214),(1946,1116991675178483832),(1947,8671005664617467854987),(1948,616566683636709935784840757392),(1949,15033327712),(1950,16242180192),(1951,138005018624227),(1952,12765628834200420999194),(1953,72543814295618803889012880),(1954,73148904471297911954989215),(1955,13355924648408021327914),(1956,9298023757610624966720),(1957,8043492070650799120522),(1958,1058442681200779430),(1959,1049431082355728518),(1960,9224385467731911721114),(1961,72845492303137862524829848),(1962,68915893012529460567990439),(1963,75566497671438364057157806),(1964,132504104698025),(1965,8892389116999019921579),(1966,133603280773290),(1967,9224439493333106442413),(1968,1094501165839032494),(1969,124806650757288),(1970,1026923531391565992),(1971,68915413320611904489603206),(1972,8412526040113757872262),(1973,106115422871725),(1974,1135041812513841332),(1975,9224241334399343648935),(1976,106115489980585),(1977,1058449279075877039),(1978,842272647530389643),(1979,788223404419457159),(1980,16308985991),(1981,1026923530921771158),(1982,1026923530921762951),(1983,1139544861982556347),(1984,1062978719843836074),(1985,1040427732599791755),(1986,995412080042664082),(1987,626465670110198494160244326538),(1988,139104932831445),(1989,7674777890850203615367),(1990,75263934283211826116313222),(1991,1135041810500378803),(1992,9224214307853374431371),(1993,96218677100679),(1994,851276548451647627),(1995,11946647699),(1996,103366643761299),(1997,76171551088751611135533226),(1998,9150666051479267582127),(1999,15503605935),(2000,1040456870798917782),(2001,1040455772562333830),(2002,1085495068646301872),(2003,9298280542513910939817),(2004,1094501713648107550),(2005,1040418382992457758),(2006,9298280542513239851177),(2007,123708011577497),(2008,1139513522210095258),(2009,1004423126850265222),(2010,716155913770188824),(2011,10551929462364255281166),(2012,11745435798),(2013,8412526040113959207050),(2014,12148064403),(2015,1008905284121591904),(2016,86446239585456102966550542),(2017,16174817468),(2018,684626314707345437),(2019,16174817457),(2020,711654509138894875),(2021,6862891406993494630427),(2022,837756402310529047),(2023,1008885483583037465),(2024,564555065922452710034360025104),(2025,1035926881885814886),(2026,139101174407328),(2027,1094503914685292717),(2028,1135039063398908045),(2029,136904298455193),(2030,941344690694856838),(2031,16711983320),(2032,827014676888993628745944915982),(2033,8486213926217247629345),(2034,1126034063570387131),(2035,96768768655519),(2036,1085463728873529489),(2037,12322888959833724805134),(2038,130307631472813),(2039,8744693534779314937998),(2040,6457076545422457315345),(2041,106114751537238),(2042,11141324935),(2043,810745251450986582),(2044,123315045737123898500644930),(2045,102266662338675),(2046,74962256293718159898493070),(2047,810744151738212438),(2048,136355214286934),(2049,8191142586633432547473),(2050,1058442681200525451),(2051,106390084321065885076029457),(2052,932341891634380939),(2053,1040455772562309263),(2054,702630267856855126),(2055,981871585957208091),(2056,70729798237268071574225031),(2057,8191075032089131884683),(2058,1085496716772876464),(2059,136905574064281),(2060,557120473699127305818548043862),(2061,9187573052624927580329),(2062,616567590478671110747331067990),(2063,702608824829468699),(2064,623997044324487282614945054891),(2065,8892393618398617657520),(2066,1085466478122491990),(2067,9224457533572286881962),(2068,1013428677307007121),(2069,68917073752754121000296593),(2070,999846400638591007),(2071,13577312602188029632529),(2072,6494042129102837760086),(2073,5903674262249740066958),(2074,9224466535823671967890),(2076,75264598474125008059506897),(2077,869298643206905942),(2078,869290945887281238),(2079,1072109273213833035960054702106),(2080,9187564043226247192752),(2081,1418650926796947470),(2082,66498926925102680015872140),(2083,68917073752784911016919185),(2084,596754200775622993576242716705),(2085,1094488519575683158),(2086,626473226634485901031325933725),(2087,69823805015482679726301350),(2088,132504641470601),(2089,8892393618399490113712),(2090,9335119983613417160790),(2091,75566866831519613510705330),(2092,68917073752787110309036239),(2093,12765583798204147130397),(2094,9335174032305966874710),(2095,9335178522162772680875),(2096,11584825526706189361181),(2097,75264524628598618456662192),(2098,69293027771475730904177011535785713690),(2099,75264524628598619127906464),(2100,68917073752787106550456465),(2101,1139547611231649980),(2102,356560886641789438177816338458),(2103,122606217510990),(2104,1139516821281767510),(2105,517287688802270510935510973335631225651231),(2106,8892357585753643548848),(2107,616563056637872164559224307869),(2108,75264044999740253589995677),(2109,1085497268072161446),(2110,9335178534809304211644),(2111,1139543212648169648),(2112,626472924476804406787445334075),(2113,51686190767310239200182298),(2114,8296213653474724614249395796566038),(2115,794795288101094706618315530266),(2116,8966176092742692946054),(2117,619041052447325728451333800075),(2118,999886538988011673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138627088f51305 0x196442782ef0d35 0x1cbc4c78481091e 0x1e8c4178e770b7a) (w 0x33d271fc7a714b6 0x1a6c16386550902 0x33d6171866904f6 0x239c4278e451ad5)) (q (w 0x17c2722c2e905de 0x189439588e7063e 0x121c34d869d0cb2 0xc7e37a895b0902) (w 0x35ac386862511cd 0xc7c2df850b206f 0x2b1c34f8cf51c8a 0x296c3d1882f0f42))) (q (q (w 0x38fc2ba85790f4e 0x18442fe8d20a11f 0x19540398df48c23 0x1de47324d21858e) (w 0x1d2451b8d2104f6 0x18441ea87849beb 0x37d4166868d0806 0x309c2df86590a16)) (q (w 0x18c4847898f091a 0x1a7c37a898712b6 0x1e8456385370e92 0x1e9c52d87a5161e) (w 0x184671f85750af2 0x21da722c2e31c89 0x34fc0cf81030406 0x213c03582b5210a)))) (q (q (q (w 0x123c18f869b1ff2 0x261c4ad8481090e 0x15d42bc856111ca 0xc7e09e857d1136) (w 0x3fe484281031a7d 0x35cc1a141038a3e 0x157442780e700ee 0x196434d844b0966)) (q (w 0x1b34311872b07c6 0x142c384870d0d82 0x33e409e831f0b7e 0x27cc34f89891c8a) (w 0x1e8c41787a11412 0x38fc2b087a714b6 0x196c613431f9256 0x18444c6831f131e))) (q (q (w 0x26541be83bb063f 0x26140ec80c51256 0x13843a4844112da 0xc7e3a4831e8a3f) (w 0xf8c47384d3186d 0x19a433386250c46 0x18464c4869b0d3a 0x10a4613c27b0ca9)) (q (w 0x189434783e311ce 0x35ac384870d0d9a 0x122722c40d1312 0x1cbc1c2829f0442) (w 0x1082024cd4106fa 0x201c1f487bb8f76 0xa7e14f86611956 0x1b241f487bb1031))))) (q (q (q (q (w 0xa7c395832b0be2 0x52c02485790aea 0x1d7481f8ac7105e 0x16fc3f687e30fca) (w 0x18442408e450a16 0x23944c3895b0c62 0x14dc3a4869f0dea 0x147c3418bbb04ae)) (q (w 0x138418f8d41059a 0x26541be844112da 0x314495898503b2 0x1de43668bb88093) (w 0x19d45f0429f8e12 0x35ec38183e30d72 0x1a7476d8623053e 0x2e7a14fc9890d36))) (q (q (w 0x3fe43ab8d3f0642 0x1dc03a846507d2 0x3fc752855c8657 0x1dec81f81ab027a) (w 0x213c03b832b0f92 0xa4c1f1844b0966 0x35ac38488e70d9a 0x16f42df85610a16)) (q (w 0x23944c4898712b6 0xa7c206848104ae 0x1a0c5dd85fb0bca 0x350416680491ce2) (w 0xdf4220896d063e 0x24ac4c281d9132a 0x31428f84e10e92 0x1e3403a82dc87d3)))) (q (q (q (w 0x197c116877d0ea6 0x1c2203ac72f070a 0x12cc1f186cd1af6 0x239c149832b109e) (w 0x5340a580751832 0x1f9481f8ac7105e 0x10341f487ed0fc6 0x39c42f2829f0902)) (q (w 0x2eec2fd8049131a 0x26244c3895b0d06 0x95c166874911ca 0x25b4270831f1a82) (w 0x26541be80c50882 0x147c495898503b2 0x1e043e985228093 0x1dec81f83fd0206))) (q (q (w 0x39943e4824f185e 0x203c32c8a371bea 0x15d4285870d0c1e 0x256c2de85bf0af2) (w 0x1a7c37a88e5130e 0x3504166851f0e92 0xdf406284e1063e 0x123449581d9132a)) (q (w 0x25b44c28049131e 0x9ec7ff40758882 0x1d2451b8d211cca 0xa7e68e872a8207) (w 0x20bc081865917b6 0x1f9c3f28ac7161e 0x350416680750fc6 0x11044b684e1063e)))))) (q (q (q (q (q (w 0x26140ec899506fa 0x124758898f1256 0x1b045254075818a 0x183c38687070a16) (w 0x1d44c6865b101e 0x3504024898f091a 0x13842d9851f063e 0x23944c3844112da)) (q (w 0x1bd4495899506fa 0x22fc0ec869f018a 0xac432a4049930a 0x19d46964075854a) (w 0x3a02081c69b0d3a 0xc7e08182dd8966 0x4012024c049121d 0xb346458f1b011e))) (q (q (w 0x16c44b68e3f1a82 0x24ac1be87190e96 0x12478a89830ace 0x35aa195c995130a) (w 0xba467b88e70a16 0xfa649582cd05c6 0x110619f8da10d79 0x239c3bc86cf01a2)) (q (w 0x3f9c73882c704f2 0x322c78d808f07d2 0x159c6b2832b0bca 0x26140248f151306) (w 0x243c49580c5132a 0xbec17a88e68657 0xd6406782d687d3 0x13d418f40cf86ba)))) (q (q (q (w 0x239c09c813105ea 0x56452a8b85005e 0x322c1a180830622 0x226c43b884f0222) (w 0x7140f281eb03da 0x3144c289890656 0x2f5c4c642d78092 0x25b45a9904a8657)) (q (w 0x13863d18e3f105e 0x904163827911cd 0x322c7f38f1b1c82 0x350416682db1d62) (w 0x263c495837d09c2 0x3c544c1856705ae 0x26544c280c50092 0x56478d44e1921e))) (q (q (w 0x20b46198c9e89eb 0xd6c52a8a0904a6 0x20c183813d02b2 0x14746458343068a) (w 0x226c43b884f0222 0x7140f281eb03da 0x261402482d709c2 0x314495899506fa)) (q (w 0x296c37690728093 0xef43d187a7105e 0x26541be8985059a 0x1244c880c51256) (w 0x2bfc5dd40838d06 0x1a0c02480c50106 0xb5e376898a8107 0x3c3478d8b5d049e))))) (q (q (q (q (w 0x26444c482e305d2 0x26c6df44e18092 0x3b434d8cd71cd6 0x9ec3348fe9058e) (w 0x38748028f1a8a3b 0x3f9c12088e71e1a 0x3144c484e10a3a 0x26447a282d6818b)) (q (w 0x20c45f80c50092 0x3fc4fd4083921e 0x1cc1378ae4818b 0xc1c523835905af) (w 0x93c6e2834101fe 0x1e8450486ed1316 0x24ac4ca837d077a 0x2952270c0491322))) (q (q (w 0x3abc7568fbd1cbe 0x2bfc4c5824f1b8a 0x243c02484e1059a 0x147e2d78cec89c3) (w 0x25b457d84311a19 0xef42728e3f0902 0x260c2b3892b06fa 0x147e4ca89850a3e)) (q (w 0x93c291caff1315 0x22fc28f82cd1fce 0x1386487804909c2 0x1a2428fc60f1481) (w 0x1e943768b0f1316 0x2644495837d077a 0x196c024823f121e 0x263c4ca84e1131a)))) (q (q (q (w 0x3ab473140838106 0x13861278dc50682 0x12448785f18a46 0x1264a28083059a) (w 0x22481984f50375 0xcd461840838222 0x20c48744f5993e 0x22fc44d8877109e)) (q (w 0x7640f281eb03da 0x25140248611838a 0xb5c1ae4049930a 0xd6a32fc14f144e) (w 0x27cc50489fb194e 0x19860a783bd0f42 0x19d67778a371cc9 0xb8c13d8eef0589))) (q (q (w 0x15142758c348efb 0xc4436986bb0686 0xba4473881117a6 0x354433286750efa) (w 0x19d64c989890e26 0xc4466e8f9f0bc9 0x1e367568e648efb 0x1f4e47387bb8482)) (q (w 0x1df481284e11b7a 0x203e7ff8eae900f 0x19d4403c80717a5 0xa4416246759326) (w 0x19d44c748199d5a 0x340444d46758092 0x1c242b08ccd0a16 0x350c36c88110c46))))))) (q (q (q (q (q (q (w 0x24ac4c482cd204a 0x179c6728cb89497 0x142c2b48aa11306 0xd0c07f8bbf1a0e) (w 0x295444d8e6f0286 0x3994734824d0eda 0x28dc66b84810c4a 0x292c270907f1c76)) (q (w 0x24ac4c487130cca 0x2eee60c8afe9773 0x2eec5edc71115fd 0x350c56b86190bca) (w 0x13625ddc98f204a 0x35ec18c8b0b17f6 0x1b2c35c8aa10d6e 0x262c2f28aff1312))) (q (q (w 0x13844c58bdb09c2 0x263c5dc8bbb9776 0x14743128f1e9773 0x19945258699146e) (w 0x2eec4c289890e26 0x263c33a8bb9117e 0x14760248945130a 0x3e7233ac10d14a9)) (q (w 0x243c4f884e12002 0x1c043f44a4b8d06 0x126c37e83bf0dfe 0x8fc3be8ff7109e) (w 0x1a0c27082cd1f3a 0x251452589f11326 0x243c28e8049130a 0x28dc23984368dfb)))) (q (q (q (w 0xab45a18547089a 0x9ec32a8e4f1852 0x328a380c7130cda 0x1df655087d50826) (w 0x292e4c5868315fe 0x90464f827b20b9 0x19425dcc2c9058e 0x327c16086d920aa)) (q (w 0x1c4c59f8e650482 0x327c3c64bb99772 0x2ee42f38bbb8d96 0x40725dcc6831496) (w 0x1c4c3a58eb10e02 0x3e2466685a28e03 0x187c39f87410cd6 0x3abc6a186d90662))) (q (q (w 0x2ee41278f9f0e02 0x168e34189890e26 0x1b6431584130e11 0x2eec29147019a86) (w 0x213a525c6831496 0x3fdc285860f0fd2 0x1a0c7588aa10faa 0x27b42524bb9859a)) (q (w 0x394c3a485eb016e 0x234572805b00a2 0xfdc18287091b82 0x8e436c8331004e) (w 0x3abc6088cfb0c1a 0xd041668bb9047e 0x292c1278dc509c2 0x147434186fd0b46))))) (q (q (q (q (w 0x26144958989121e 0x3202024c049128a 0x12e434e44a58cd6 0x1bfc344451d8c36) (w 0x187c298870c8b47 0x261430880488dfb 0x53c67c4049928a 0x16ac2d388bf1306)) (q (w 0x1bfe1888f9e8c23 0x1c645ef8e6d11ce 0xb342704a4b8bc6 0x18425edcd411773) (w 0x26445eb8a4b1f3a 0x264c49586e72002 0x18463d08a0913e6 0x1b16254809b0d89))) (q (q (w 0x24ac6ce908315c9 0xd1a525c049128a 0x2546ee8e230d66 0x22fc3628a4b011e) (w 0x1d2c38d89830cbe 0x27cc127837d0092 0x25145ed87a11412 0x197c4c146c59256)) (q (w 0x24ac2d585a7117e 0x34545dc86c49497 0x184437389911312 0x27cc5048a4b1326) (w 0xdf44f88bdb0f42 0x1244958995128a 0x7d465786868d8b 0x197c44d86f7117e)))) (q (q (q (w 0x260c2b085730e56 0x263c38d8b530cb6 0x264452586c50e96 0x2c3c308898d0dce) (w 0x1e944f98a09105e 0x27c45ed87a10f46 0x24ac4ca837d0092 0x18464878993128a)) (q (w 0x1b162d585a7201d 0x2f86495837d0cc1 0x40dc5b285c72029 0xb3481f87c919ea) (w 0x26541be898917c2 0x25b449586c5128a 0x22fc30887191586 0x2f5c2d389830b56))) (q (q (w 0x33cc32a4be18092 0xb1c32c868500e6 0x239c360827b0e56 0x3ac43c682411dee) (w 0xb3481f87c9106e 0x263c38c892b06fa 0x22fc4c18be10cc2 0x16ac2d386c512da)) (q (w 0x12438c8bd71586 0x2514495899506fa 0x2d7452a46858c22 0x22fc0fa8ef51a4e) (w 0x260c600865f1136 0x20bc525874b0e3e 0x1e8c4f98a0914d2 0x262c1278bdb0f42)))))) (q (q (q (q (q (w 0x124342899115fe 0x2514495899506fa 0x1a1610590788cbf 0x198232fc65f121d) (w 0x1e845938a4b859a 0x2f86495814f06fa 0x14ac588844f1809 0x1b04591870916ca)) (q (w 0x2d8c741872b0482 0xc846c8444f9312 0x9c61ae835b04e2 0x1e403d80cd09a1) (w 0x1e6c3ad8a2713f6 0x17fc2a1856b04e2 0x1f74227896d083a 0x95c593903f105a))) (q (q (w 0x35041dd8bdb059a 0x261c4ad814f17c2 0x26541be804911ca 0x263430889451256) (w 0x2982066c69f0cbe 0x2e0c6ce81f5011e 0x2d52227c92b027a 0x12c44c7884f05b6)) (q (w 0x175c2408b65095e 0x15cc44d81f520f2 0x1e948438b0f0ac2 0x1102268c37d1312) (w 0x239c3bc81c30d9e 0x23c163827900b6 0x322c7f38f1b0482 0x35045ed82cd0bca)))) (q (q (q (w 0x33445f844f09a2 0x2654024874b0e4a 0x263430889451256 0x33648789830cbe) (w 0x1a1c42784810d09 0x2b5c32d868905b6 0x1bb44c58a410c1e 0x1244c487a5161e)) (q (w 0x26343088945132a 0x33447a823f1322 0x2f6c29141c38cbe 0x50c44d81c30883) (w 0x23d44a2892b132a 0x262a0e1c0cd121e 0x1bb40d4835d05ae 0xb5e49589f31412))) (q (q (w 0x134616b87a10881 0x24ac4ca837d0386 0x243c47a8991128a 0x35dc16441c3819a) (w 0x183c56b809b0cb6 0x93c6938a411c46 0x1e943768b0f1316 0x26444c68611132a)) (q (w 0x22fc220865f047e 0x265448788f50386 0x33606689451256 0x295451382790d49) (w 0x1afc3cd83190eb6 0x239c2a184c904e2 0x30643ee824d0482 0x95c2f2903f0f1a))))) (q (q (q (q (w 0x35041dd8bdb059a 0xdf44c3869f17c2 0x70e3a4898d1256 0xdf40e184d11321) (w 0x25b420e890f1256 0x16a436288bf1306 0x12406685ab0b4e 0x18444a2892b132a)) (q (w 0x2f4a066c65f131a 0x70e4c980cd1062 0xd12138c62707c5 0x2b92220c9fb01fe) (w 0xd74711826f0136 0x22fc3a3844f1a4e 0x1bb44c5824f0882 0x25144188991047e))) (q (q (w 0x35444958a0913e6 0x12406681c31306 0x11060668ac1121e 0x17c2227cd510199) (w 0x3aba268c3bd059a 0x2ee434486590fea 0x93c520860f15ae 0x226c2cd8aff1316)) (q (w 0x2514268837506f6 0x8fc495880d0092 0x1e8422780cd1062 0x2d2a0e1c1c30882) (w 0x312c62985e5096a 0x243a220c9890d96 0x395c48741c38386 0x260c4f989fb01fe)))) (q (q (q (w 0x13844f8444f9256 0xef4166890f0be3 0x22fc4a2844f0f42 0x70c02485a70b56) (w 0x264c3328806889f 0x1074173906c8bff 0x28ac252898d1db6 0x3fb45e9824f1312)) (q (w 0x17fc4c786e91316 0x22fc4c9898312da 0x169c2d486c50b56 0x226c2cd87431e4e) (w 0x1244a2892b06f6 0x1d242278375019a 0x356a227c90f0386 0x314c62684410c46))) (q (q (w 0x2b5a220c9890d96 0xef4166869915fe 0x11044c882d70f42 0x1b1406689450d06) (w 0x70c2d385ab117e 0x1106227892b0092 0x312c2f1877d1775 0x1b6475745ff8b4e)) (q (w 0x16421b46118e7a 0x239c13d865515ca 0x170430f8c0f1a86 0x93c30887830b2e) (w 0x1d244c485ff0a46 0x92a2ffc5a70b52 0x30a462985e50b82 0x169c4c486cb1896)))))))) (q (q (q (q (q (q (q (w 0xb5c3d084d08497 0x11042ff824b1322 0x22fc36280cd128a 0x24ac02481c30b56) (w 0x1b5c696424b889e 0x19c45b287090e1a 0x1b643e942d79312 0x2d943308709059a)) (q (w 0x25144c4866d0cd6 0x260c2d588bf019a 0x24ac02481c30b4e 0x207a220c24b089e) (w 0x1346365898918b2 0x24ac1278a4b1db5 0x17942688afe8bff 0xb5c22085ff1316))) (q (q (w 0x1d2406689450496 0x169c4c185ab117e 0x92e22780490386 0x148a16bc2411d5d) (w 0x166c3a1880f1fda 0x4204793889b0db2 0x24ac125837506f6 0x70c3a480cd128a)) (q (w 0x336487844f0092 0x41a20e1cb650bad 0x714824424b8422 0x334487902d117e) (w 0x13843164441928a 0xbbc34e80c104d6 0x2ed4296806d121e 0x226c0e289890a5e)))) (q (q (q (w 0x12ec0e888770396 0x16ac45f81d5109e 0x113e02480cd128a 0xfa4831851d13e1) (w 0x16641f180371d92 0x12ec22785dd0b2a 0x74444d884f10ee 0x16ac45f81cb03aa)) (q (w 0x71402489890882 0x226a1f4c945019a 0x377443b815903ba 0x213c0e081bf0496) (w 0x7144c48ff1153a 0x2514487902d117e 0x243a220c0cd0092 0x40b4227c8bf1fe2))) (q (q (w 0x243a268c0cd128a 0x22fc0248111145e 0x14760668945205a 0x20bc5eb86c31321) (w 0x28cc53387a3131a 0x213c28e887706a2 0xfa44c781c509a2 0x3344a2892b06fa)) (q (w 0x41e2268c9830ac2 0x213c44d85951cba 0x3f6c43b81e703ba 0x40b445f81c51312) (w 0x213c72e81fa8a3b 0xf8c0ee81e110ee 0x161c2c085831136 0x148e81688bf1312))))) (q (q (q (q (w 0xb344878a9d1691 0x14744c9852309a2 0x251481688bf0882 0x265406681c50092) (w 0xd0c09680ba89a3 0x68c5718331057e 0x295228ecff701e6 0x1fc1a1901901c6)) (q (w 0x2f4017812d025e 0x2ed4036851d0182 0x3b22097c9890bba 0x66a28ecff7016a) (w 0x4ec05480af2062 0x397407a851d026a 0x7144c4812f0b8e 0x75442781cb1136))) (q (q (w 0x16ac45f81d110ee 0x2514066804909a2 0xdfc4c640a9921e 0x27c440f85e30bbe) (w 0x264c37286e71322 0x2654472898712b6 0x2ec02c807486ff 0x239c4c68a550182)) (q (w 0x196c07781930226 0x374409d81390c52 0x26541be837f0e1a 0x263c2d387491256) (w 0xdc76485c307d2 0x26242cc859507c6 0x2a42e081d5109e 0x72c44d81d110ee)))) (q (q (q (w 0x12426885ab117e 0xdfe06681c5128a 0xb3406081930275 0x16641f1803706fe) (w 0x2a42e085c30b2a 0x74444d884f10ee 0x16ac45f81cb03aa 0x1244a2898909a2)) (q (w 0x68a054c0cd038a 0x4ec01a80af0eda 0x26242e38e5d01ea 0xdfc097890e86ff) (w 0x74444d884f10ee 0x16ac45f81cb03aa 0x71402489450882 0x7ea097c0a9019a))) (q (q (w 0x21dc42785ab096e 0x72c0ee81e1117e 0x4bc2cd87831136 0x1244a289890152) (w 0x31a434c4049819a 0x1bac37789e28153 0x279c2b389a2819b 0x7ee75a81a0825f)) (q (w 0x342a1bfc24d0f19 0x1bac43043e98506 0xdcc15383b48883 0x14763a484d186de) (w 0x556001876702a9 0x2552291c2ab06e1 0x26416445818dd6 0x17fe1278e228b0f)))))) (q (q (q (q (q (w 0x1f8c3b9882f1a51 0xb2400c461193e6 0x1a1626d855c8cbf 0x62352cca50031) (w 0xb541df46c3858a 0x1d1e16580188d8b 0x2f342dd850517e1 0x13f42808c928ecf)) (q (w 0x3edc23247678ece 0x1fb43f1877b158e 0x1f4e50f80188edb 0x19523fac0931689) (w 0x3946c548078cde 0x1e403d8154901f 0x5561428f7680f3 0x239644685af1139))) (q (q (w 0x3b2515ce330afa 0x22aa519c2b5055a 0x2b9400c4a4b8dde 0x299e04c82ca94c3) (w 0x217254ec4cd13c5 0x21765a6884d091a 0x62560c6ef1341 0x1bbc4f24ad79bfe)) (q (w 0x2c9e0a28b949647 0x182a553c749154d 0x104c29a4b498c42 0x1c2438384f11697) (w 0x2d8e17082c6969b 0x8b25c1c1190689 0x9041644b95869a 0x347dd4bb985ce)))) (q (q (q (w 0x17e42fb8f7e9777 0x2f4e365881e979b 0x2f6e007800d02ed 0x2f8655383990019) (w 0x2fc61cc83951f7d 0x2fee4ef866513b1 0x30063a483991ebd 0xdc2593c569164d)) (q (w 0xe641558ba70a92 0x415c61445498e92 0x37e25d3c7490d96 0x2eec3284c339382) (w 0x344a61ac7491ec6 0x148a625c7490732 0xd02291c7490732 0x240068c53844a))) (q (q (w 0xc5c29186de98b3 0x1d245e6836f1166 0x39da291c2330732 0x214229dc48d0a76) (w 0x234a36fc8630ace 0x5144cf4c699d12 0x2eec1b94c819152 0x2edc6da4ca39166)) (q (w 0x2eec5ed8372976f 0x15dc3db4cab8e92 0x53c3b345778af6 0x32e0658db28af7) (w 0x3aba3b3c3210efd 0x107442d477f8492 0x3de4115903490b7 0xdc2657c749062e))))) (q (q (q (q (w 0x94c7104cb984fa 0x33360178113010e 0x67a309c1630c25 0x1c0bb4cf380d6) (w 0x3d947d84cf5800a 0x22cc6554cf9801a 0x1d241cb8cb89957 0x240078fd09973)) (q (w 0x342e3a48a449a03 0x5f2689c3351165 0x66a68ec005000e 0xea46794d2180da) (w 0x34a669a813a99e7 0x305a696c03d0275 0x3026bbc45d01ae 0x3cc0984d91806e))) (q (q (w 0x1d242cf8db89b3b 0x22cc62c459f8752 0x3cc1d3819c98b3 0x36e61148c529b67) (w 0xd120b0c16502c2 0x159c2bd4dbd84c6 0xf2c1e68bf89beb 0xd0c08690349bf3)) (q (w 0x178c7d14e1d8e92 0x38ce7c787089c43 0x23026bbcd77033d 0x25ba71dc5ad0b62) (w 0x38fe71d88bd0b5e 0x20f26d2c7491b49 0x28f2722c1e503da 0x4343dc4a3d819a)))) (q (q (q (w 0x25e432d897a9cc7 0xea41d38e0492f3 0x262c37789ce9ccb 0x292c44d4e6995fe) (w 0x234437488c89497 0x2400787ea9cdf 0x98c4214e81801a 0xeb4159819a9087)) (q (w 0x19441538f168567 0x393c7344e838e92 0xdb43568f7e9d13 0x18ec31a826f0cb2) (w 0x3a963a485df047e 0x1c1a6decdbd0271 0x1ab43834eb18d9e 0x151e2a387429d6b))) (q (q (w 0x8a2764c1cd1129 0x29cc3944edb8632 0x3bbe1528bba8e53 0xe8c5d44f0d84d2) (w 0x10740a28bc09e2f 0x22cc00790349e3f 0x7340eb883c9e4f 0xe8c1cf8f349e8b)) (q (w 0x3dde45990349ebf 0x3dfe2d787491e4d 0x1d2419883390d71 0x24fc51388d29f13) (w 0x3dfe7b18f7e9f1f 0xbfa62cc00f18b1 0x20fa7cec2350472 0x24e26dbcf451b6e))))))) (q (q (q (q (q (q (w 0x7345e14f459bd6 0x36947748bba9f63 0x227a774cf630e92 0x1bac4bf4fb78392) (w 0x27a408682249f77 0x24aa7e8c3430682 0x1b4c7294fdba03e 0x5da7f8c7490472)) (q (w 0x1d027ffc36f154e 0x74c4385001969a 0x7ac433500f83b2 0x3d8c7bb501583b2) (w 0x244754f77801e 0x3aba80cc00f001a 0x407612486210faa 0x407e37581051111))) (q (q (w 0x40960e981cd10c9 0x409443381df1119 0x3a064de8e80a04b 0x40c643a852112fd) (w 0x20ea80cc99b2031 0x40c424788610a42 0x213a818c5bb0b7a 0x340281bc87703d2)) (q (w 0x7a441e4d0190ae 0x286a7e2cfc510ca 0x279a81fca5f0556 0x3a72290c88b0a42) (w 0x40344ca50498b6a 0x21d46f78b96a01b 0x22642be8980a097 0x16ec2b38ed6a0ab)))) (q (q (q (w 0x10ec7c550578b7e 0x40c42b385209f17 0x222c28a89948a43 0x14862909056a063) (w 0x239a82bcf530d35 0x8241e4505d8dd6 0x345c5fb506985ee 0x41b611a826104d2)) (q (w 0x41ce0eb81e910cd 0x41cc41f81d31075 0x42067dd896ca0e7 0x420e4c186f11339) (w 0x2654842c6f113a5 0x423e28a8880a10f 0x226a524ca491345 0x30ca848c8ad0dd6))) (q (q (w 0x1bac4ef50938dce 0x2b8c7575095931e 0x107481f894ea12f 0x13e407d50998832) (w 0x211227cc199033e 0x924608863f8c7e 0x1bac3788955129a 0x374c459509b9572)) (q (w 0x427e4598abca13b 0x2a846bd86290a69 0x8e478b50a18faa 0x428e00f8b769e2f) (w 0x2692850c7112141 0x53c4d24f8f9f1e 0x82463550a5927e 0x24d4374893c98d7))))) (q (q (q (q (w 0x1b9c37489cea14f 0x42a637689e2939f 0x42ae4be848f10bd 0x270c4f380171159) (w 0x42b649e896911fe 0x1dfa857c6e713b9 0x42a44e8477f846a 0x3d5a858c9cf2153)) (q (w 0x42bc4ef4f57861a 0x9241b2874aa15f 0xd9617c83c3046a 0x2732859c2351f4d) (w 0x25f285ac9dd0dda 0x37aa85bc9770dda 0x247b350b9961e 0x2f747294f67801a))) (q (q (w 0x35761d18d5c97bb 0xf0a85dc6cb193d 0x42f61a08c0d04c2 0x314a85fc3350639) (w 0xe8462c4c53801e 0xac417f50c19bda 0x224c0a2892c85ff 0x43161d083c4a187)) (q (w 0xf0a5cdc10d1735 0x3aba863cf9d0672 0x3aba864cb051862 0x2d5212acc0d04aa) (w 0x27ec44e50cb8936 0x9a430450cd9786 0x89c32b50cf8492 0x272c378898ca1a3)))) (q (q (q (w 0x43562798534a1a7 0x3b6286bc42f1b71 0x263286cced70afa 0x14544c750db8dd6) (w 0x3a9c4c650dd910a 0x2734378898e9d4f 0x2294378889aa1bf 0x21bc28a892aa1c3)) (q (w 0x219428a889aa1c7 0x5ba873c57d21cb 0x94c6f0416f80fa 0x11547f74de19b72) (w 0x32b233cc67b0cf2 0x36f401e467b822e 0x104401f4cad8272 0x2b72208c0b9017a))) (q (q (w 0x9ac7a74add8742 0x3f7600d8fdc9e9f 0x28a27ecc2b71fb1 0x26c7924a298e22) (w 0x3f9638e8fe49e4b 0x32e27dac1111f69 0xe6c7324cb982c6 0x35763898d5c9ccb)) (q (w 0x2cea68ac3db1a29 0x26e47994b3b8b5a 0x2e2e38e8b8a9e67 0x40ca051c71d0145) (w 0x1c9c5154fef83de 0x3c5e39c8f169457 0x5ba809c1f12025 0x37c726416f8b5e)))))) (q (q (q (q (q (w 0x3eb611a8fac9c9b 0x42ca291c2390a45 0x3bb457c50338e72 0x316e2c98c5a95f3) (w 0x2ea22f6c5ed19d5 0xf648314ba98472 0x12962fc84a499d7 0x3c7a815c2032055)) (q (w 0x8e42e84f1f8392 0x5e0e680168ba3 0x20a831c5a920ed 0x8ec081408383ee) (w 0x7de11d831e8207 0x3a5218fcb051861 0x2c1427a4c31846a 0x3a5611d904c89eb))) (q (q (w 0x2a2752c6311d49 0x16c425140a99dda 0x178c38c86b68947 0x28be2d58a2ea09b) (w 0x316a75cc3db1d71 0x8d480e4c5b8da2 0x41d67769074a03b 0x2c9a0fbc2f503ed)) (q (w 0x7940904b27839a 0x30c638e8c308243 0x131274ac3a91d29 0xaac5dd44c587b2) (w 0x35e60a48d78a0ef 0xf0a859c6730d35 0x27627cec39f1f3a 0xf9420b50dba1b6)))) (q (q (q (w 0x1106220884ea1d3 0xf2282ed05d1e69 0x196c4d642f785ee 0x43b62c2881ea1d7) (w 0x202a877c1051785 0x3c3c6f050f18702 0x43d608b8b36a1e7 0x32ca6bacd751255)) (q (w 0x71c45450f78efe 0xe2c61950f9919a 0x71c5e150fb871a 0x175c2938d0ea1fb) (w 0x240068c528a4f 0x1bd41c5906d213a 0x2fda629c2ad160a 0x2672687c23504d2))) (q (q (w 0x12447f543eb87d6 0x43fe15a8f2ca0db 0x3400782251c45 0x220a880cf630012) (w 0x2672881c98d0a32 0x29f2882c8a50292 0x1c442fc83e121da 0x441e18a8228a1db)) (q (w 0x462884c24f1e0d 0x43bc454510b81be 0x62886c885119a 0x32fc57c510f89c2) (w 0x44464178bf2997f 0xf1201ed0510079 0xb9488485f3151a 0x214c7db88c2a0a3))))) (q (q (q (q (w 0x24c79b4fb79b6e 0x6417683c89e6f 0x44563598340a227 0x27c43a59109049e) (w 0x445e51e801905ca 0x220445290ef1191 0x24e288cc98b126a 0x16ea886c98f221a)) (q (w 0x445c2f8511b8ace 0xe8454145f18032 0xf1c7568e029507 0x32fa701d051049e) (w 0xbb455d8b331d1a 0x414613288189d1b 0x3a341d08e1b197e 0x2f1400c82ed1576))) (q (q (w 0xbb42704e1b97ae 0x28f42f88e1b0032 0x3a3687c88849c37 0x25f287cc1c7113d) (w 0x2f14858511780ee 0x447e37489cca23b 0x330a856d0ad1365 0x2824534835b1912)) (q (w 0xb5e11a82d69913 0xe861d082df0785 0x22aa890c38120c1 0x1382891c887038e) (w 0x2174603512585ca 0x30866108c0ca24f 0x42c2894d04b1179 0x277a895ce1b1062)))) (q (q (q (w 0x29ac73f511fa23e 0x29ae0a485691cee 0x44b67e48d671181 0x44be4648bc31149) (w 0x42cc011846d07ed 0x3b4c705860d0592 0x186c00c82ed049e 0x1cd41b2823f0bea)) (q (w 0x35442f8874b1062 0x2e221b2ce1b2256 0x374763446d83ae 0xdb22f8c3430232) (w 0x1cd67b283410576 0x138418a830d1bfd 0x289a895c24f0682 0x3ab2803d007140a))) (q (q (w 0x1fc80251318482 0x44ce1138f2ca00b 0x8bc034816509f1 0xb1c154841082cb) (w 0x403c80a88b8a26b 0x44e60f48848a26f 0x386670c81ed1c81 0x247289dc1eb10d5)) (q (w 0x38640e0513d83e2 0x2f3a89fc1c50222 0x1c7c6ca4bcf8112 0xe6467c5141885a) (w 0x33e28a1c71706e2 0x398a67cd14304fa 0x44e44384e638222 0x1ee473181bca273))))))))) (q (q (q (q (q (q (q (q (w 0x77c438514390d6 0x5640e088950222 0x22e20efc055038a 0x4444324ec99d92) (w 0xa1c40a514582b2 0x451e1018198902b 0x3b240f281d91119 0x25340ec88c89d93)) (q (w 0x2a6c8a5c6e92293 0x7ac8a1514d838a 0x7148a688dd03b2 0x450c48e914aa287) (w 0x24760e2801906ca 0x253c4a38f411285 0x23740ec87b8a287 0x237489f913a8f73))) (q (q (w 0x44fe01b80baa277 0x36ea5bdc71d16f5 0x42c26ddc31909ae 0x17c6b7514d91ea) (w 0x360603f8d809adf 0xdcc8a7c2830031 0x454e374899ca2a3 0x6721a7c34f0d89)) (q (w 0xdf437c46c58436 0x1ba44a689d30ace 0x44741b28831214e 0xba489846f9a162) (w 0x447612082c4a14f 0x1be48a9513185d2 0x205638f88148df3 0xc746c7c3351b1d)))) (q (q (q (w 0x1be68a686f8a2a7 0x453602e80550e9d 0x455607180e50d7d 0x455e0f681eb1075) (w 0x45664658e7f1179 0x7040f281eb2289 0x77e0e2805503be 0x1be28adc4e907c5)) (q (w 0x78c424491d923a 0x224722ce45112a 0x44ec06e81570382 0x24748a581c503be) (w 0x77e00c86f906ca 0x1be646381d91295 0x24763cd8c9106b5 0x4042211c42316c9))) (q (q (w 0x74443a4c91849a 0x44ee4bc872aa023 0x1c328a5c28306e5 0x2a04006515d8c52) (w 0xc4436a515f9e62 0x458607d81a08dab 0x311e0058173188d 0x458e2fa85f70d2d)) (q (w 0x2264494857317e5 0x24a28b2c97912de 0x459e45e88992242 0x1d62623c42f188d) (w 0x78441d51698922 0x7740f3883ca2d7 0x45ae8b58864a2db 0x44ce115822f2265))))) (q (q (q (q (w 0x45be27584f70d79 0x193a8b8c16d168d 0xb1c00c517388aa 0x45ae8b6916aa2eb) (w 0x10d28b6cdc90031 0x2a6c00c4435889a 0x45e66c98018a2ef 0x250c4ab865b1dc1)) (q (w 0x254444a8947129e 0x45ee03b883c9dc3 0xd928becead0031 0x72c41e517f8e92) (w 0x53c29f518183aa 0x461603b8862a307 0x461e4fd87d72305 0x40c8c4c2e30031))) (q (q (w 0x21ec7e788c28207 0xbbc00c5073a0e6 0x45de0ac9176a317 0x22728c6c0890031) (w 0x22e28c7c8c10396 0x464644a8871038e 0x24528c9c1d110c9 0x107448ac1490702)) (q (w 0x37366e68946a32b 0x214a8cbc6cf1849 0x455e8ab887b03ce 0x20e28ccc7d71cfd) (w 0x23f252cc48f14b2 0xcbc39648fd88a6 0x93c00c432f86b6 0x196c3948e7ea337)))) (q (q (q (w 0x2d4c5398e7e8e53 0x2d4e72488cc94e7 0x464a724c3030791 0x371400c51938396) (w 0x43ae87589aea33b 0x267a665cccb1195 0x2eb28cfc96f091a 0x12dc5f751a1883a)) (q (w 0x227c0e588c297df 0x332a764cec91292 0x93c6cc4ccba306 0x469653f8018a347) (w 0x469e45e848d1199 0x44e68ab91391291 0x304e665814f1825 0xd6a665c7370d75))) (q (q (w 0x28844a851a99f92 0x32260a48c889443 0x464c43381dd1119 0x72c4ab5191a322) (w 0x71c43a51ab915e 0xfa446a51ad9132 0x19fe8b1867e91ab 0x6a2128c2511af9)) (q (w 0xc6c5184d7da332 0x16c0af8226a333 0x8aa8d7cf5d0f5a 0x404c43551b182be) (w 0x2d261228b48a367 0xc6c0af822706d9 0x46c21f4c3e911aa 0x468446648d582c6)))))) (q (q (q (q (q (w 0x26d28d8c8d31196 0x32e400651b5a1d6 0x46e613482c4a36f 0x46ee0028e2d0031) (w 0x46f625b81ff0bb5 0x46fe44681e1107d 0x47064d981d911a1 0x3a963f18b191d49)) (q (w 0x6284fcf63213d 0x16c7ae51c39692 0x36841a151c58f5a 0x46068c091bea38f) (w 0x3dea856d0ad11a1 0x7c16551bf9f72 0x472618a833f0452 0x1e1a7c9c01f1f25))) (q (q (w 0x1cc8ba4f959f2a 0x11dc8b18422a397 0x4272211c5a70952 0x471c35e44778622) (w 0x24562b98914a38f 0x473640f86cf1e4d 0x24d28e7ca370031 0x2b728e8c8a50702)) (q (w 0x2edc4494add841a 0x2ede4968929126e 0x41042118b67169d 0x43c4494442399d6) (w 0x260444c88bd10ea 0x232440588a499d7 0x330a820c881126a 0x3f844c64a6d94da)))) (q (q (q (w 0x29c46da4fe1883a 0x226c45f892b104a 0x3f2a8e9c9951306 0x328a7e5c1a713f6) (w 0x1dc0d54bdb97b6 0x475615085ec9947 0x1cb28ebc09b123d 0x9dc15c51d98712)) (q (w 0x4776032819aa3b7 0x477e03b82db148d 0x34e411f8a41123d 0x34e630c89c118f2) (w 0x289c8f0c9f51a79 0x34e669c8e68a3c7 0x5ec2eb84f70e11 0x47962d489c11622))) (q (q (w 0x291c8f3c2cd221d 0x1e4c89051e98712 0xdd487d872d1276 0x47a44a983c51f5a) (w 0x20bc65e84cb099e 0x1cc3b98a6f159a 0x11ec4d0810518ee 0x1fe45ab88872246)) (q (w 0x1584295852f1156 0x17642ed907913ca 0x1bd44e091e5122e 0x10640314b578b52) (w 0x15cc2a081850e5e 0x20bc566876b028a 0x93c6e0834080c7 0x3bc448f80931b8a))))) (q (q (q (q (w 0x9bc8784c779cd2 0x27048958ae51276 0x31dc48f8e691322 0x3eb6467888713ca) (w 0x3abc2f586d90ba1 0x6412782c91b26 0x51c11f8c770d8e 0x16a43878fad1546)) (q (w 0x2bac33045d19cd2 0x1c5438b89a11276 0xda45e1893a8e2b 0x1cc3d08ae513e6) (w 0x27941c48a47077a 0x3fc1a082cd0e2a 0x2b0c6e2824f09c2 0x2d5c0e2891f1156))) (q (q (w 0x254c4678e691322 0xef21b4c8ab0ba2 0x3c1479c45d1a3ce 0x2b941648715854a) (w 0x640398ac3049e 0x3e647574c77948e 0x2b9404987e11f7a 0x138279cc24f14ce)) (q (w 0xdd45618f390e2a 0x217c4ee82db18ee 0x41448f8d3912a6 0x834103820b110e) (w 0x39a45ab81c506d2 0x1c221b4c8cf1322 0x28ec4f24b579d46 0x19244d0873f029e)))) (q (q (q (w 0x9bc3068c2d0c82 0x147c98027165e 0xc3419a81191276 0xd042978b65059a) (w 0x2b8c5ab8dc509c2 0x93c46789c11f7a 0x9c1fb4a3b8032 0x303c5a4852b1b8a)) (q (w 0x16455a8e22965f 0xac45728f932392 0x13841a08eaf054a 0x30cc55ac24f1b8a) (w 0x641b48a3b165e 0x2d5c1708c329477 0x217c2978c0f09c2 0x28ec0e881d5110e))) (q (q (w 0x28ee4678019049e 0x6ac30790b90eed 0xcd403b81cf0e0e 0xd0407f82cd1bee) (w 0x93c6e284e11d5e 0x30b64a989c12256 0xf141e482ad1865 0x314a63bc21505ee)) (q (w 0x3ce61e090f70722 0x1c3c4438c2d123d 0x34e44ee8a3b12a6 0x39a41b4897d119e) (w 0x221e6e2891e86d3 0x132c3c94a3b9cd2 0x3eb6572891e985b 0x39a45a3807d00b6))))))) (q (q (q (q (q (q (w 0xda408b81150fc2 0x3ab458d8ae4a173 0x641278b2f011e 0x39a469c83b72172) (w 0x28ec08b81150fc2 0x12c45b74b1b86d2 0xce41cf8b7d1dbe 0x2d1c63b816f009e)) (q (w 0xf245468f392026 0x2c6c4a98201078a 0x45c08a81110fc2 0x16ac69c89c11476) (w 0x2f2a0b7ce6906d2 0x24479c85890956 0xf141e490f3151a 0x16262d589c10402))) (q (q (w 0x7fc04590b90381 0x22e1b4816f0b56 0x467251dc23f0c19 0x2c6e1b48e69022a) (w 0x93c756871515c9 0x349c58d87e1123e 0x2b0c2c4808b23ae 0x34e41b48e6902de)) (q (w 0x373c4fa81a88117 0x22c51e416f8286 0xda683a85da8117 0x16260d38cc50eed) (w 0x303c619905f06e1 0x279402287170736 0x22c4d885610ace 0xc9c12e91d48e2b)))) (q (q (q (w 0xefc1de868b0d1a 0x1fb43f387a9161e 0xe3c4a987150b7a 0x53c0a2893b1156) (w 0x75c47d8589027a 0x31e44ee849b23ce 0x1f821c7c08b1362 0x16b423d8b1d085e)) (q (w 0x112412f8ca88b13 0x1a2c34680a70b7a 0x27cc58787610fc6 0x126c0eb81ab0eee) (w 0x131c86b8dc684bf 0x162458b84db1742 0x445c734808b0b5a 0xd040898dc100b6))) (q (q (w 0x641278ae51b8a 0xe3c4d0825f00e6 0x259c4df885f23ce 0x31e44ee808b1362) (w 0xa1c11f425f9cd2 0xd040898dc11c46 0x641278ae51b8a 0x2bbc1a0438f9cd2)) (q (w 0x1c8c38687090c0a 0x16b4217847f0e96 0x167c23d44499cd2 0x33cc1f1805d0942) (w 0x303c37e8c330dae 0x279410180450e12 0x15842b485671156 0x162604589b11382))))) (q (q (q (q (w 0xa0c2cfcb571d5d 0x11e400c860515ca 0x17c7d646058e1a 0xa047d647158fc2) (w 0x279460a865b13ae 0xf8c36d86d71866 0x1c5430284810942 0x303c37e860f0d82)) (q (w 0x27744e0870d0e12 0x33343f0858918f2 0x33343f084491342 0x1434280825f1cd2) (w 0x26c428880cd1d52 0x233c37886eb0116 0xbdc86042818a16 0x7344a988ab1762))) (q (q (w 0x26c44e081c503b2 0x2a3400c42f78116 0x112610783c50792 0x11449d8d4113c9) (w 0xb841738c331eca 0x93c2708341059a 0x247c4e0844912a6 0xbdc0d589f30f42)) (q (w 0x1cc140838e85ef 0x233c285825f05ee 0x143428886eb0de2 0x3aa473485011362) (w 0x221a066c0cd0116 0x3aa473480cd021a 0x188c69840cd8116 0x476a12fc70d0e12)))) (q (q (q (w 0x167a140c39700d6 0xbde734824f2256 0x714383860f0fd1 0x2a3475783c5066a) (w 0x44ac1a082cd1bee 0x644e0824f09c2 0x39a44a9808b1362 0x270417b438f8a16)) (q (w 0x28f41c789530032 0xe3e2708e6885ef 0x6417b89dd05da 0x371473442f792a6) (w 0xc1405b81be8893 0x388c57d86190b62 0x16c02f8a411d1e 0x2d74165823f054a))) (q (q (w 0x39a43f0824f011e 0xedc2248115022e 0x34a2250c38f05ee 0x17ac4ff80b5016e) (w 0x268467b89e48b13 0x16243a485ad1ca6 0x46452e80cd060a 0xcd41998cfb1322)) (q (w 0x1dfc18e9097047e 0xa0c143805f1276 0x93c5728341054a 0xe3c16683b71382) (w 0xbdc25088cf03b2 0x2c002808b1362 0x301a2c4ce690126 0x11e449d89a10902)))))) (q (q (q (q (q (w 0x8fc3258f651676 0x3e4c5a4860d054a 0xd046e08ef107ea 0x264473480cd049e) (w 0x7641c789c10b12 0x26c417b84a1119e 0x27922c4c0ff0116 0x12342b08c6f0e8a)) (q (w 0x2b8c19a893b0a76 0x247b289dd0c82 0x183c30c823f1e0a 0x29fc5a4860d054a) (w 0xd046e080271f26 0xb344e08e69049e 0x128446781d9071e 0x25f404589b105ee))) (q (q (w 0x27cc6c6438f8b12 0x1cc03f81ab2156 0x388c11f828715ca 0x264473480cd049e) (w 0x26c417b88cf03b2 0x16241c780050116 0x22e22484a101fe 0x6a2066c24f1cd1)) (q (w 0x22c51e42f78286 0x1834325823e8117 0x2c08c438f88f2 0xcec5a64449800a) (w 0x128627c819f0332 0x9b2045c08b123d 0x3092136c2490c3a 0xac45d745898dae)))) (q (q (q (w 0x19a4076459f8f3a 0x17b612e85ec8c0b 0x40409180c7034d 0x40605881a2818f) (w 0x361a36bc70d06c9 0x1c8468d4715811e 0x33bc0cd474582da 0x3c0a096c129025a)) (q (w 0xa145a247e18016 0x221e14a875690bf 0x177247dc48d1595 0x386a48fc211176a) (w 0x11d416449678e1e 0xaf415d838e9323 0x1d41568546871f 0x45743c145478cda))) (q (q (w 0x159c29e49d78b82 0x27d61268a1893cb 0x8a24ffcad320d9 0x2b4e5338acb8126) (w 0xdce18a80dd06e5 0x119257dc1cf10e1 0xdcc1a14b1b8f8a 0x2b342a14b1d862a)) (q (w 0x2c763a48b1c968f 0x11fa5b7cf930231 0xc541124b1f963e 0x2ec61a28343049a) (w 0x1c740518cff09a1 0xa76390829c980f 0xa0c7188b450019 0x31be127860c968b))))) (q (q (q (q (w 0x20a2263c0b7098d 0xba400c482984a6 0x9c61388d5a98ef 0xf8c3138c771c6d) (w 0x3cd263bc6d10c4f 0xca434b869b04d2 0x32a620e89d88653 0x623ebc7d70a85)) (q (w 0x113421b4cc58136 0x340048f2e889b 0xb8c6e58d86999b 0x140498efc99df) (w 0x62146c28d0522 0x24c00c4ab7956e 0xa8414c835c99ff 0x7fc72e85d88543))) (q (q (w 0x2f4e3888bd29a37 0x62693c0dd11b9 0x34c630f8d299482 0x1d5a69ccb710d2d) (w 0x1f5c5134d8d859e 0xb8c4864dc7829e 0x303c471867301da 0x23c26e5cc250db2)) (q (w 0x3400486710d8e 0x167c3ce8f63001e 0x17e436c8dcb166a 0x16266128589181e) (w 0x458c33986911d9d 0x30ca6e5c70d0c4a 0x3f4c55e8df78dda 0x18948b18f631166)))) (q (q (q (w 0x372c34d91890e1a 0x386e8c4869a9b97 0x1bea6e5c0451b95 0x16246e546fb8122) (w 0x26ac37689b09b97 0x8ec65b8b349363 0x3f4c5508df69c63 0x354c2c48dcb1c62)) (q (w 0x43347e5892c9b97 0x372e0228dca9bef 0x38c6327844b1891 0x372c38486cb216d) (w 0x101c30345898b12 0x16a48404407983e 0x164c39b881e8c0f 0x169c2d487491a0a))) (q (q (w 0x1742264dcb8bc6 0x1d2403a8d451896 0x3aa616d868a80eb 0x1c24383852b0c55) (w 0x3bf6377897c9d9f 0xf1a781c5a912da 0x1b2c1d18d5d17ba 0xb7c00c4d5d8e92)) (q (w 0x3ce62b98c849e5f 0x2d8a7d6d06b1301 0xb943dd4b6384f6 0x238c82fc0191f97) (w 0x459285cc5a92157 0x26048d6904b0ee2 0x207c1cf839d0bc6 0x2dd47678525078a)))))))) (q (q (q (q (q (q (q (w 0x1d2411a86cf1ad6 0x16a445e896d0b4e 0x1dc678186070b56 0x35763658b751ab9) (w 0x3212767c20d2189 0x29bc8b3830706ae 0x15cc45e8929029e 0x1dcc82543579132)) (q (w 0x3b3c6758357235a 0x1dc485c8d5d1302 0x25b44b787490236 0x16a430385ab117a) (w 0x238a1abcf030b4e 0x1b3c1e48e49055a 0x405c297821317fe 0xd5c43a47718b52))) (q (q (w 0x3c0c30385a90ee2 0x1dc6378897686af 0x26042f1837d2275 0x1c1c3ea8d330d82) (w 0x180c7954ceb8e1a 0x1b3c3848525103e 0x1dc4675862111c6 0x7445cb8773105e)) (q (w 0x53c303896d0e92 0x25bc2d588bd1252 0xd5c4a18f030b4e 0x303c3b84ceb8b52) (w 0x405c29786cf11c6 0x181c4b68ceb10ea 0x25b2675c5a91e06 0x3b3e2d48d5d8ee2)))) (q (q (q (w 0x2e5c4f987a10ba1 0x2afc4bc50b983a2 0x138448650c18cb2 0x9bc8608dd1059a) (w 0x81c6bb490d92f6 0xa9c15488990896 0x43042b085731436 0x1cac396865912f2)) (q (w 0x24341ae8a09105a 0xf8c1be90b910ea 0x1b2c36687031302 0x53c4b689750d82) (w 0x25bc2d588bd1252 0xd5c4a18f030b4e 0x3b3c30f8ceb0b52 0xdf47d6490d8c0e))) (q (q (w 0x170443a90b906ea 0x3b3c4868709202e 0x24a40a7860712da 0x169c4b785ab117a) (w 0x16a41ab89431e06 0xdf485c8770921b 0x1f54297898110ea 0xd5c4a1890d0e1a)) (q (w 0x25bc494814f1e06 0x16a445e896d0b4e 0x2e5a1abc6070b56 0x3748cc490d83a2) (w 0x3e7c1a184490232 0x1d2460d86ad1ef2 0x14ac69986ef12fa 0x3b3c38687070a5e))))) (q (q (q (q (w 0x181c2d585a912da 0x180c68b497986ae 0xd5c4bc86f112ee 0x1f2a4bdc5a912da) (w 0x1f2e2d387490a4a 0x1b345cc88211ca9 0x181c4bd87cb0e12 0x25b477e897906ae)) (q (w 0x24645b243578b52 0x1f2e3a487090b82 0x1d0c09e85610a7d 0x1d241cc8c0106de) (w 0x25e63a48e1e9233 0x1f744bdc7a90ba1 0x255c20e81cb0a86 0xe3446989db115e))) (q (q (w 0x17941ba8399072e 0xc5c7cb8cae99d7 0x246474f85429a67 0x246a48cc979027a) (w 0x1f644008d779e8e 0xdb413782771232 0xd5c2d5874919d6 0x177c18b8979027a)) (q (w 0x9bc13b8d769233 0xd5c3a4839906da 0x33ae3ec8801062e 0x22bc4ab81cb0ba1) (w 0xdb41ba8397071a 0x234c4ed8f4704de 0x1f643d4880119d6 0xd5c2d587490fba)))) (q (q (q (w 0x33ae2f285df062e 0x27cc6bbc505034d 0x255c0e585d10f42 0xdd41cb838d115e) (w 0xdb413b89229c3f 0x25e409e87491c3e 0x17942d588d3132a 0x9dc73f891a9247)) (q (w 0x30043a1836d0ac2 0x246467589230732 0x25e409e83570e92 0x9dc4884919862e) (w 0x1d244d2839906da 0x40d2488c3170b4e 0x25e4488891922aa 0x24462d38749062e))) (q (q (w 0x24661cc8db10031 0x2c8c4ca491b8e92 0x1d0a48dc91b1247 0xe645f08c011f0e) (w 0x169c3a4891b1246 0x25e4488823b0b56 0x248e56089829237 0x166c0bb87e10031)) (q (w 0x28e43a08bdd06e2 0xe642d585a70e92 0x2b0630f870c82ef 0x1b842e08e690f06) (w 0xc540bb823b0b26 0x8e439389111236 0x3f8423141778466 0xce419886ba88c7)))))) (q (q (q (q (q (w 0x1cd41e149118e92 0x1cd67b587491ee2 0x2bf41208ead013d 0x8f41c587349237) (w 0x3ddc3778c329647 0x207c7344be191ce 0x17e41f085f5183e 0xf867b18be107b6)) (q (w 0x328a5f0c20d1b51 0x20f4675c865020a 0x36c60e282150426 0x28f270fcf9f0031) (w 0x3bdc00c4ecf808a 0xd146b1870c9dfb 0x1eb638e87ac9e07 0x2a7c714917114a9))) (q (q (w 0x2a7e4c288bf0b56 0xd402b8d6111cd 0x358603280c1017a 0x38a60e28ff30791) (w 0x7940e58a9f10ed 0x38a44a2804903ba 0x1246cf890e953f 0x367e54f889b1c52)) (q (w 0x3e1e2e08d211769 0x3642690c5991a41 0xe4c6ab85c31fee 0x36464c481990336) (w 0x65c01b8ec70265 0x2bc09d4fad9aae 0x1d246c88fad123e 0x40b44c48f870092)))) (q (q (q (w 0x21dc52a80ef1a42 0x25146cf88bf03a2 0x71454f889b1c52 0xdc09d40af921e) (w 0x26247c3819b1aae 0x1940e88877038a 0x22fc8168a9f1136 0x348671489451b3e)) (q (w 0x6542ee812d0689 0x99c05d805706e2 0x39744738d6104c2 0x32e469080f501e6) (w 0x7144c480af00ca 0x1d2454f889b0092 0x22fc81681d110ee 0x15e71489451b3e))) (q (q (w 0x2be05d8085121d 0x21dc07a8e5d005e 0x25146cf88bf03a2 0x262454f889b1c52) (w 0x247a096c057038a 0x3974096806d0326 0x2a7c44d898901ea 0x367c45f81d110ee)) (q (w 0x4ea096ce29128a 0x15c017812d1f0e 0x22fc81681d110ee 0x25140e289891b3e) (w 0x15e54f889b1c52 0x40b40e285c70275 0x22fc0e88877005e 0x15c309894502b6))))) (q (q (q (q (w 0x38a40248a9f1136 0x2ec00f8130825b 0x2624096891f00da 0x74443b802f038a) (w 0x184c4a2815b117e 0x12454f889b00ae 0x7c05d412d9c52 0x3a142e1818d0266)) (q (w 0xbc81681c5025a 0x56c45f81d110ee 0x226c02b8613128a 0x4b67148049153e) (w 0x3d40c48e5d015d 0x74443b802f025a 0x15c309815b117e 0x251402481c51312))) (q (q (w 0x15e54f889b1c52 0x295476383931689 0x1d240dd8fef021e 0x640ad8a570112) (w 0x7ac0ec8877117e 0x2a7c44d8057130a 0x26247148049128a 0x40f400c4057838a)) (q (w 0x25140f1889b015f 0x261481b884f03da 0x62c024412d80ae 0x7040de801b02b6) (w 0x6e09681c5021e 0x43e096852f06c9 0x22fc0ea80af1289 0x15c427801b0313)))) (q (q (q (w 0x6c2d581888037 0x6e0968057109e 0x22fc2d58e09121d 0x71400d889b0392) (w 0x6e0968057109e 0x16ac6ee8ef10381 0x6c43b81cf117e 0x15c42781c5000a)) (q (w 0x3a6c63d401b825a 0xd9483c870d0b9a 0x3c4402a804d0122 0x76c44d8ef514aa) (w 0x213c4c4818b10ee 0x298c00d812d00ae 0x7141e4826904ce 0x21dc0878ada8037))) (q (q (w 0x213c00d88bf039e 0x21da00dc12d00ae 0x41c444d81db12ce 0x15c427801b2076) (w 0x6e0e283c5025a 0x73c44d80af10ed 0x6c2d588bf0392 0x6e0968057109e)) (q (w 0x43e75c8d570a4d 0x6c4a281d5089d 0x12200dc057109e 0x44c0984057815e) (w 0x107461f40318062 0x230453588ca815f 0x22f445b88c3119a 0xb7c706412d911a))))))) (q (q (q (w 0xfda098c277071a 0x235c30541898046 0x36bc165826900e6 0x154c26c418b848a) (w 0xdbc35f8bb301ca 0x63638e83131f12 0x64e15a82b11ee5 0x16f20cacd351541)) (q (w 0x14b45f743718936 0x149e1258783089f 0x96a2e6c48d0b7d 0xb6c86548d78cb2) (w 0x164c30d8e36921f 0x81c087461b8f06 0x29745f38c78821f 0xdbc480836c92cf))) (q (w 0x1afc8aa8f849203 0x6221b7c71d06de 0x3b1456c82c91742 0x2d9c2eb41899c16) (w 0x178c1378e6a94ab 0x2fcc197835d0cb2 0x1eda197c7190702 0x52bc50d0a22))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,2535548817783202240660741470543901),(12,174),(13,704545),(24,761196308224704647),(28,954875282531164297),(30,8892123369431062618246),(33,309514329630138465305336471574),(34,139104932790453),(36,12886425686),(43,102265118728278),(49,69290471925446561645673534496610443293),(55,111225787599529900205940815),(58,626468692498534533418446102701),(60,14955417426364607916704153666395979791),(65,788217356501590161),(69,1982578),(75,1040445877024710791),(78,9335178538107838890165),(81,1121529911972421813),(84,9298280541963551113388),(87,32342344757422828875407377),(89,7711639835105849180297),(98,10552217703737335218207),(99,708186330525489717430808944659),(101,9335178538109247930398),(102,16241778855),(103,6368958896100940945220405467365416),(104,16308936854),(107,8117414157133615882380),(108,116560246309013),(115,134704335896755),(116,703177750965524787600633831443),(117,136125575894832257351907518491613175422997),(118,1121528814205984944),(126,65289816489413132611166344),(128,544756790596415182150296567953),(129,1121528812595183789),(135,8892357587953001930905),(144,4612122915974116999197),(150,39881586512057762335909090680954421278),(151,9298276025712023183453),(152,1126006022265495725),(163,139103993340111),(170,8670811983992216232071),(176,120407060603014),(178,4442313223062532302597888712786054),(183,160950038533970314825782403086),(186,7490215850328657715346),(187,626470204061668955872046833837),(188,981886983952629915),(189,1026944424327389391),(196,328071086316462575283677489251414158205100),(197,100953829121806994521063503),(198,1094498969231777973),(201,1067482316853862573),(202,9335174031210213638297),(225,75264044999740254395662496),(239,9150621010529017077857),(251,1121528812594897041),(253,4807475826508591366795195292188810),(272,34458075442046894512341010),(273,194621209362531),(274,91819019944070),(275,94018043199622),(276,98416089710726),(277,124804368777350),(278,14905419600110310195234),(279,95117554827398),(280,99515601338502),(287,16242262243),(289,792729753027223687),(293,8412728729588269785233),(296,1040428282691068039),(298,8929260061856380600488),(301,34156139369260888915304480),(303,9187564041576375804108),(310,8892371071810292359313),(312,626470506330030859574549512361),(313,1950137255880548374),(314,1342130966025822218),(320,71333523232276441975726225),(325,837765199746654346),(326,70730646949642642327437483),(327,1053937981860438154),(328,1053944578930204810),(334,1058448728716075162),(335,14020646961053199835196),(336,1414190210337841178),(345,41875144472763757057525538908229812372),(360,123616834470152191827386402),(363,133053390643369),(366,1085492868750647441),(376,8412584595155989176465),(377,132504104689837),(379,10551803340134145040398),(383,8855504605810728960144),(384,1080969475564880016),(385,136903694622889),(389,1378164161628233746),(397,1094477525801844870),(398,1089973376486105234),(399,76171514204273412018700455),(404,626472622171612133509746294904),(405,133605561811030),(407,63144699078108941525088734178783240218),(423,11806461178465904492561),(427,131956496654414),(434,16644817089),(436,72846082666535204345479328),(439,73450582465322117580153010),(440,12987016787981905428497),(441,1126002722589565075),(447,11812593799),(450,114859759342597481028821024),(451,1115127105272613118710286232465629873531076614),(455,599232802154984686535585423531),(464,106114617548957),(466,12987052816778589241376),(471,1135012671898730652),(472,9335151509361906786461),(489,127008761307271),(490,14794739153262386675778),(496,9224353934835321241768),(500,75566829690313692289409158),(501,8486484108109022879815),(505,1094503917570736158),(514,125732122559049518329413640),(515,1044962122311278798),(518,16711819465),(520,435805674616520401644369838214),(527,12175328513094859710474),(528,827043686533867342118183862342),(529,75264524628598618926473392),(538,1053963823470985419),(540,53199119357155448965939336),(544,16644177936),(545,1504253408134668358),(546,13429788193594314203180),(547,1085473625216540847),(548,86871620378763),(550,995415378242396298),(551,1013431975439179921),(561,100953940049925979601756174),(566,12987016787981636984849),(571,1094473127285817464),(580,34155069322960336895287313),(587,8966117539901095518355),(590,8412728726838752960665),(592,5050874645272282973066992739827852),(593,4746653365566657063391271668760710),(594,76473598089726430331855014),(595,1026937277300465809),(606,1067481219825541326),(609,1080987069898670224),(610,1008923428546789520),(611,72543814259587258091184289),(616,623997344747949569275357003930),(623,127558852665479),(624,15503589551),(626,309514329630138468605683433504),(634,76171514204273412018692263),(636,465519862336850895076083253388),(654,623989184498667170528427737242),(655,127008761045097),(656,7140032177226189380179673486155808),(657,9335169516612718272666),(659,9335079445722031136913),(668,5050916748228279694518374927663136),(669,34155991763780352463994912),(675,76473782521130672752828589),(676,76473561169208987493032109),(687,70730536269184798213693594),(699,123314123386407213708361757),(701,29319845736439718850330655),(704,136352327458880),(707,932341891634348167),(708,1139547611097399374),(709,1026942225773822109),(710,1139536064883155144),(719,1121528813870252205),(721,13577348635934797013040),(722,1135028616763613340),(732,9335137998015148269772),(742,12987016787981637378080),(744,1441278878714134560),(752,130307833077937),(754,15705358563),(755,16242229475),(756,136355079839911),(757,8191291231262410662027),(758,297137347494716231541116469282),(760,619026846056096045539689431174),(767,1040455772562382982),(770,9187564045425672847533),(771,136354543165518),(776,86749614598901636551639072),(777,842259452384034902),(778,136905506881749),(779,13282196222757367775272),(781,76473450461725696653500592),(787,8892357587952331227305),(789,1080992019110232232),(790,1117020816129196200),(791,1117024664621220008),(799,9187573050425635840166),(801,8892389111500186714283),(815,11812520078),(816,27505460743210812423012383),(817,11806208973589042167833),(826,689133765377704022),(828,76171182140358783877128334),(829,999887088877969543),(830,1080994218401956012),(831,76171514199766513923891408),(832,1135039063399170220),(834,619043167772330619827018481810),(850,96768433021074),(853,75566276427614066379538574),(865,11812552870),(866,37222846487516248237786056321920041104),(867,1121523315976560841),(868,13724918087124272185396),(874,1094498968560877749),(875,127558248759489),(879,9298140877039728304144),(880,1117027414004367540),(881,1135041812513849524),(882,1135043461982617780),(889,1837534626316075094),(892,1031429878388105249),(893,8191340771408537182347),(894,136904701452441),(895,133606166405295),(896,9335174029561080225960),(903,136904298733721),(906,8892118868581959327883),(916,309520072839559989372977274906),(920,75869135098843875815719068),(922,8412719706443949236399),(924,139104932995265),(930,1058448728715944075),(931,11409866894),(934,14351864145614343323654),(935,8486502186836680622214),(936,16616688732437931716369072554770653190),(937,14942159955973048975366),(938,15089733908562725388294),(939,15089887040847405711394),(940,309519165923712737481087778833),(941,3514655),(942,3547451),(943,309519165923766794971811274812),(944,3481873),(945,9298028310144358809756),(946,3547417),(947,297135834677140163880982691864),(949,3416349),(950,106690913674791253176475662),(951,3547421),(952,126457662333006),(956,1121529912374952103),(957,3547423),(958,9335174031211019157681),(959,133056410632361),(960,14499591248083033849922),(961,1139536065151606984),(962,1801505829297111126),(963,8228094636420488282251),(965,16309248207),(966,11812593830),(967,1441249191900184608),(968,3219763),(969,4427745561524495081490),(971,1094503916161794222),(972,76171477315286115515252910),(974,1121528814205984976),(975,80273610948675),(980,3547457),(981,3219811),(982,133603280773274),(983,1765477032278147158),(984,14647165200672710262850),(985,3219787),(986,14942313105852063088706),(987,15052993570294320398402),(988,58034269170230913495998497),(989,11812593833),(990,1035908187906162790),(992,34156139261164601313984526),(994,3481935),(995,3514703),(997,76473745668181519654199519),(998,3383639),(999,3449175),(1001,1253511),(1002,139104933011688),(1003,1292583126337929242),(1005,3514715),(1008,96768768565387),(1012,34155991763778151360233489),(1013,1080944184179867760),(1015,1067478470241165512),(1016,1116972981198831736),(1018,932341341543014539),(1020,1026942225639629000),(1021,2974017),(1022,3416427),(1024,3481963),(1027,9224430495480707129514),(1029,26296350451642499535708185),(1031,119861331779739),(1032,1139543212648267957),(1033,3579064710499651502097),(1034,1058470171944280203),(1036,8633913992795529773222),(1039,9224471048769685373140),(1040,1728659),(1041,1139540462862344379),(1042,11585118278274758623261),(1043,16913465468),(1044,127008761069703),(1045,111526764432600378628030481),(1047,3416445),(1048,16980533470),(1050,117570471193471488694116358),(1052,10551893412126692425745),(1057,126455515504777),(1058,136905574113449),(1069,8633724794875492786192),(1070,1080977169931051089),(1071,1058448728514699406),(1077,684627416971264024),(1087,810742502202212376),(1091,123616354638624696568184866),(1096,1359923),(1113,1026919683100868776),(1114,9187528014429429596364),(1130,1022419930287661190),(1131,71633024244755130426712096),(1133,837749804301860922),(1134,864771402066083904),(1135,86441553801713006451875865),(1137,927840490828922958),(1138,1004388484850630684),(1139,98967590600790),(1141,981864992377716826),(1143,1008886590141939808),(1144,7822338331537795268742),(1146,16309272795),(1148,11806208973589243494429),(1149,34155733468823776454246414),(1150,132505983885488),(1152,75566497648920365718945964),(1154,1134987379708313724),(1155,1121520013012099225),(1158,10551929459065653248025),(1159,111225787599529899735916561),(1160,1094497319091937461),(1162,4612095886679368613917),(1163,76473745596118427655340192),(1164,1139548157228982419),(1165,510089633350415215916007686278),(1166,1927623107913670682),(1167,68917073743773313178738833),(1169,16242131034),(1203,9298280542513911357620),(1212,1004405533187612826),(1213,1950185636607000608),(1224,8228180211410545270950),(1240,133056343834720),(1255,16242229369),(1259,76473745596118427722555561),(1266,12765709902292852555850),(1268,1458311),(1269,12322934001327489499206),(1270,125359158403281),(1271,999912930287362190),(1272,2031846),(1273,3383583),(1274,1058448728514478215),(1275,1634842402890383392),(1276,1292568831210160160),(1277,10551947470165694996502),(1278,5801383230797183359292692140400662),(1279,86744596985428897320542222),(1280,1094503917638443206),(1281,12986944725439260139551),(1282,2892063),(1283,1589788262728384526),(1284,3383611),(1285,8855473062466563088465),(1286,8855148803293056737310),(1287,139101174227101),(1288,74962256293719262832951494),(1289,1026940026280878283),(1290,68916963049800271264268430),(1291,1117027414004408500),(1292,1058448728514674830),(1293,1094504467595583690),(1294,11745280135),(1295,11745304711),(1296,8855301932278463569979),(1297,1458199),(1298,1884281),(1299,10551947470165694996494),(1300,1130537113307701449),(1301,8227950487142316875806),(1302,1008911880251637793),(1303,1013406134097330321),(1304,75566497644411818020651146),(1305,1121528813870096557),(1306,109962371203209),(1307,9224435015571264102539),(1308,1139548161054187691),(1309,1089999768187879590),(1310,2031858),(1311,1139543212648366288),(1312,127558852821167),(1313,8338793078423387160640),(1314,9335178538109382574258),(1315,19647258394216945615552526),(1316,16644784218),(1317,16241623068),(1318,1085491219751624864),(1319,1121530463808848073),(1320,999887088878043289),(1321,8191286710067912761498),(1322,68917073752786560553124000),(1323,123314123386405015691821122),(1324,29319845682366284873023505),(1325,3514721),(1326,136905574195431),(1327,1094503917571096746),(1328,15503540366),(1330,616566985757479887894736347296),(1331,932341341542989959),(1332,3383643),(1333,279806791223248854758038175773),(1334,11621863147636018077725),(1335,3416379),(1336,2580767),(1337,309519165923766794971609792538),(1338,16711876725),(1339,127005405601962),(1340,67705712620638843091812430),(1341,1414228693312036890),(1342,139105000005852),(1343,127558852591791),(1344,792729753295634571),(1345,869290946961080477),(1346,127005539819670),(1347,2892119),(1348,1085466478122352670),(1349,16644833376),(1350,8523422688884410425519),(1351,932341891634380959),(1352,14315123807345938333762),(1353,139105000005820),(1354,16779059359),(1355,16644522042),(1356,16644292638),(1357,8191142586633432547467),(1358,9150674997646566547539),(1360,139104933011672),(1361,16980361403),(1362,1126006022265520301),(1363,1004406083547447435),(1364,75566054922554048051929227),(1365,29319845722916825407553568),(1366,7084265876919165763648),(1367,82473171107974),(1368,1058448728581857446),(1369,8191196638075298168971),(1370,8929264576451124256941),(1371,113810125045910),(1372,16241918016),(1373,132504104698031),(1374,1139547611231699122),(1375,1094504467595583658),(1376,136904701575369),(1377,16779059407),(1378,127005405601934),(1379,3383631),(1380,34155733468823776722681870),(1381,7637758287066120183942),(1382,3416411),(1383,9298280537558256320614),(1384,1139547611231748312),(1385,62568515887658852229988495),(1386,24181431293125797785845777),(1387,8412584591307698479250),(1390,1085491218207842461),(1391,2031845),(1392,72846340947973834312122568),(1393,12685058214),(1394,127005338452110),(1395,34156139261156903793066016),(1396,1134992872366907451),(1397,8929061886975671803965),(1398,2434178864865468816020628893401122),(1399,1130538209128112274),(1400,76171551124784806201295058),(1401,842269899086741643),(1402,8670987641972487217325),(1403,1085481871218122919),(1404,9150670557827942449320),(1405,7084234306634415071249),(1406,106114617516174),(1407,1982567),(1408,8486340030308973068315),(1409,1126006022265544874),(1410,2040037),(1411,12550660243),(1412,12550611091),(1413,132505715417264),(1414,594278926894212714844285698190),(1415,3481969),(1416,9187505493132019638479),(1417,1135030266030686301),(1418,1126029113016426669),(1419,1080987070167130256),(1420,3383659),(1421,1914073827399745550),(1422,122608097247379),(1423,70730351783723065270190218),(1424,6494024117452704669832),(1425,1004408832326541487),(1426,1135037413930401964),(1427,3579078226246335963158),(1428,2028404384168011861222355525255174),(1429,37783101309053563100954672),(1430,8191291231259122057351),(1431,9187519003930163273897),(1432,76169447916702588443394204),(1433,9298244486775166017692),(1434,1085492868750647503),(1435,932333094467453063),(1436,1126029114626760843),(1437,1058466322848465038),(1438,72846488503903778604712080),(1439,1126029114626662539),(1440,1139548160517701813),(1441,103915594293390),(1442,619038935314301199030422716555),(1443,1878051077896093722),(1444,1121523314097250473),(1445,1049461873043996824),(1446,1121530462668038296),(1447,1085491220020134095),(1448,7637740263871517638790),(1449,8855491084563197567006),(1450,13577366650333239574576),(1451,136903694655654),(1452,7084252354570109820987),(1453,9224493566767822184658),(1454,1058442130840871051),(1455,8855301946026721869968),(1456,7084401006900703273116),(1457,1058442131310518414),(1458,1121521666642092236),(1459,1026944424931451080),(1460,14899962043),(1461,5050914267817201515230301978230923),(1462,1058442130840731787),(1463,6457126124606616428690),(1464,1085492869623087313),(1465,8191075032088930558091),(1466,1121530462735163553),(1467,133603213492374),(1468,1013431976446238880),(1469,133603213525146),(1470,76170628670473784838586524),(1471,1139548160517677269),(1472,1589803657770450970),(1473,747684409763840134),(1474,11342651527),(1475,119310837670022),(1476,12987016787981636993041),(1477,134156727894203),(1478,16308986006),(1479,1126033512673812693),(1480,23021338347661456369450488416168370944172988350620),(1481,1292586425544015904),(1482,1000285777286411091199117246489),(1483,10551929440923711389721),(1484,133605831098555),(1485,12147957907),(1486,264946977058585753522872246294),(1487,309504657042854804172140847118),(1488,127007620407462),(1489,1292566082363932698),(1490,1562766664964194318),(1491,76473745663678469447049394),(1492,76473782579687914745594029),(1493,11806479192865420607517),(1494,13356005721448725102666),(1495,1121528813870252208),(1496,102816082477194),(1497,1126033512673747122),(1498,1026944424662892697),(1499,38884340952089902338576044580126580750),(1500,96218610016398),(1501,1026919682631098536),(1502,1126034609567867050),(1503,29319698112917294823981078),(1504,34155069322960886986653713),(1505,10551803340134145040406),(1506,16309272763),(1507,1139544862452711644),(1508,515043509127709532471063355532),(1509,999913480378343563),(1510,139103590383803),(1511,8191142586083274047633),(1512,626473226929692370600772370637),(1513,9335174031210079535316),(1514,29319698112943136233275424),(1515,16309379294),(1516,1126002722589589565),(1517,5071166967464188801415526418202780),(1518,76473782561672416254722225),(1519,132506655146153),(1520,123708011618461),(1521,1035925232752582790),(1522,139101174235293),(1524,24181431311140196295327761),(1525,16309297371),(1526,139101174210713),(1528,9335061411529963667552),(1529,14020088505352482938909),(1530,8670969634171249090695),(1531,1135044011537268916),(1532,23879015370781403396653070),(1533,9335169524304802873450),(1534,8191286724910715617415),(1535,123708011675801),(1536,9335119977016817238189),(1537,8265123242997524987979),(1538,8486502187386772472008),(1539,5050921696969258661389631197773978),(1540,113263121064102),(1541,1630343),(1542,126455783997608),(1543,136904701575337),(1544,136904701657257),(1545,38883123725234639562891388470669000718),(1546,37783212016548400826384464),(1547,8043694749126906568850),(1548,1126036812349587637),(1549,8966176093294126809288),(1550,8043708269824413597895),(1551,1044962122311254216),(1552,126455784022190),(1553,1040455772629491847),(1554,1121530463808970968),(1555,9224435015573008933037),(1556,1139547611231781084),(1557,8671005664617535496397),(1558,297140974714982518085344714770),(1559,1080992019110232231),(1560,9298276039463569678505),(1561,1089970077414260850),(1562,71335294353921087464898728),(1563,1126036812349456565),(1564,12765561280205473407007),(1565,76171182131347190535807180),(1566,1508759207657734176),(1568,240186966941230169821418872849),(1569,15503401095),(1570,136905573965977),(1571,75566792949965526534676619),(1572,75566571647587286204924108),(1573,9335110969817562456218),(1574,1139544312227045589),(1575,106115422879917),(1576,71032767724081858169102478),(1577,9298280515572386455729),(1578,34156139337730741036646417),(1579,37783211944479808718872593),(1580,125356406571176),(1581,76473524289237686672859340),(1582,9224218816401005338781),(1583,66497229585940075653529739),(1584,8296213655892576140887563882840074),(1585,4612172457219889520669),(1586,9187573055923462873301),(1587,9187573055923462799573),(1588,9298140884736309698590),(1589,106114483200145),(1590,1292601820317450300),(1591,127008761233583),(1592,999887088878035086),(1593,104576695564619044209549341),(1594,8191286701821508370577),(1595,626471715551056927828372717737),(1596,136905372786904),(1597,4503239689706928515274841466798220),(1598,1094501165839007912),(1599,1013431975707648145),(1600,8855419025868774957083),(1601,111611974123661),(1602,8458383848191200402402953375744026),(1603,282280554205720108030715330578),(1604,8377254210081223103721064366563357),(1605,16308756627),(1606,128108608643250),(1607,1121530463137849522),(1608,8634008573885262413959),(1609,27808651527870649867649046),(1610,69521425919072440157798539),(1611,932332544577454225),(1612,76171292834334579537576138),(1613,1121528813870399654),(1614,76171551088751611135893706),(1615,1121530463741853863),(1616,15637749910),(1617,10551893412126692392977),(1618,792729753094414482),(1619,417815),(1620,9150638968849547518027),(1621,4624941576783459198285937898668188),(1622,65289373677479522341093510),(1623,8966122042399063687306),(1624,10551929440373620023313),(1625,8855306445777454497936),(1626,13577366650333239771216),(1627,139104932790485),(1629,9187564043226314293448),(1630,12765709898993713274909),(1631,623996742093032377854448730280),(1632,544757697290793403921059741836),(1633,12765561280206010277917),(1634,13892837519),(1635,75566571647587286406349006),(1636,29319845722916825407553565),(1637,76473782557167166487675058),(1638,8412526041763293757582),(1639,900812295659192457),(1640,15503532182),(1641,14020088509751939129436),(1642,15772401851),(1643,132506990485680),(1644,1085495067505336465),(1645,623996742166823858302160109778),(1646,1139544311555596466),(1647,76473745663678469782593736),(1648,75566534713553545852207242),(1649,116009685147786),(1650,1085496717980950733),(1651,132504104444049),(1652,1288112508703596570),(1653,5801155429879026014521381324292113),(1654,15772401883),(1655,1085495065290580110),(1656,37783211944482009621430304),(1657,76472675437228434505547921),(1658,981871590655615111),(1659,309514329630174497402702397472),(1660,9335079424827686338699),(1661,127008761258150),(1662,1139516821147566234),(1663,13892706443),(1664,810742502202146832),(1665,1135043461982617789),(1666,73450951463264434129682638),(1667,29319845686869884500394006),(1668,1139543212648243401),(1669,9335174031209878143154),(1670,113811198828682),(1671,1135044011536818345),(1672,1013423729169260689),(1673,1103507265045233832),(1674,9298244509318174744777),(1675,16308986022),(1676,10588913033502559690766),(1677,68917073752787110040166545),(1678,981886983952621703),(1679,262473513392650549699564290058),(1681,37782916796570231252451357),(1682,9335178535360469369037),(1683,7084247865269100265536),(1684,15571149026),(1685,9224457533572756660429),(1686,534850549461091679044518412422),(1687,4464548965583463874585),(1688,136904701657289),(1689,8966122042399063761034),(1690,1121521666105114777),(1691,9187564044322335940742),(1692,8892393620598714802388),(1693,1139539913106604205),(1694,11806479192865622130720),(1695,123615100291544634567647238),(1696,11806479192865622065184),(1697,139104932921525),(1698,1139539913106481325),(1699,1139547609687875765),(1700,136903694917813),(1701,1135041812513849533),(1702,9335178530961013186717),(1703,1139539913106366621),(1704,16980467934),(1705,136905372663977),(1706,7969754636150751019153),(1707,1026944424931295389),(1708,623997044361407791259610415304),(1709,76473450479742294387597524),(1710,15436726350),(1711,29319845686869884500361230),(1713,119310837670039),(1714,5050916748228279694518374927654944),(1715,981870484633411611),(1716,9224218816399394660499),(1717,136905506881717),(1718,1589832798117167152),(1719,999913480378474635),(1720,9298244509318174679241),(1721,1288112508703596558),(1722,1116994972370542650),(1723,10551929468961325047834),(1724,29319808829438023770046493),(1725,1126033512673779925),(1726,264946977058585738679398121486),(1727,71031845175179849388621963),(1728,1085463728873414795),(1729,1094503917571219669),(1730,72846377854976078946623630),(1731,1085463729074946190),(1732,8191286724913870004363),(1733,119861331779730),(1734,1012665177679242374300435759121),(1735,1139548159443640499),(1737,8633913992245169733770),(1738,9224371956933029609619),(1739,1139540462862303419),(1740,1085463728604979342),(1741,1044962122311000233),(1742,6678442016945168629896),(1744,119861331779735),(1745,29319845736440270149992480),(1746,71032730835103358228185226),(1747,8302034753246746378385),(1748,106115020095645),(1749,1121529913046163637),(1750,106114684543121),(1751,1040428282691272873),(1752,5801326277998667512979586556354588),(1753,76472675473257231524511897),(1754,10551947455322220896270),(1755,711654512695975969),(1756,9799024774),(1757,133605831172243),(1758,972870438983245974),(1759,8265082710607321956496),(1760,98416425255046),(1761,8633913992245169840270),(1762,15503581334),(1763,27506087995559712257204238),(1764,788210208669253766),(1765,76473524266718039268647133),(1766,8043645190835213647905),(1767,11806208973588706598929),(1768,75263601827462591728287792),(1769,1876088),(1770,136905574121561),(1771,594278926894230729243063615630),(1772,134706416558269),(1773,127008760782983),(1774,87421308977238),(1775,1040455769877831815),(1776,127004264513674),(1777,576949579732901759349121204358),(1778,14020088509751939129404),(1779,126458401448070),(1780,1126029114627170474),(1781,13577312602188029493265),(1782,106115020071065),(1783,7600896314770914394139),(1784,12987070831177165439005),(1785,9224457533572756381866),(1786,37782510941182860168790047),(1787,86446239720617418101612566),(1788,2914887322415409610766),(1789,8412584591307564245127),(1790,73147133340642768407642226),(1791,68915892971992665942253714),(1792,579413066993516285054074077322),(1793,614090803668842158225796489376),(1794,837768498281513018),(1795,8191142586633432514695),(1797,8412526042313250930856),(1799,9224218816400871252141),(1800,810742502202261534),(1801,9335169527061300076717),(1802,864790096045736000),(1803,97868280176775),(1804,58034896418080613427060769),(1805,132506990543021),(1806,8966135555948805505177),(1807,1892530),(1808,8966176092742692970630),(1809,1040455772562309254),(1810,1094503917571063974),(1811,1094503917638443174),(1813,121510666330258),(1814,6862977020473640075402),(1815,1139539913509036205),(1816,75566571647587286204948686),(1817,9298280528218313679027),(1818,8264857502583775559738),(1819,8892375604000980631728),(1820,41875773351269075931663118124140937370),(1821,122609438769182),(1822,12322906976431257542726),(1823,122601586933790),(1824,788217355763310608),(1825,12986944725439192760337),(1826,864776900026572833),(1827,71032730812578761746538634),(1828,1121515067424448672),(1829,623989790068521253647527706780),(1830,6936818040514165268627),(1831,1139547611231781052),(1832,106115422920864),(1833,76473782561672416254722220),(1834,1013432525933666450),(1835,16644432022),(1836,6457072074813548388382),(1837,10604142622),(1838,1026944424327389329),(1839,96768768532615),(1840,1117024664621293736),(1841,689133765377703966),(1842,1139514620849135674),(1843,16241639454),(1844,1982694),(1845,1062978720112394410),(1846,9224457533572756398253),(1847,136354878177310),(1848,9298280541963685331113),(1849,1103504516803109038),(1850,130303873360038),(1851,12987016787981905813536),(1852,579425760714622238660811366566),(1853,139101174456496),(1854,15436333086),(1855,12765628834750780792858),(1856,1080962878159519856),(1857,71335294344913888814252206),(1859,9335178535359059763357),(1860,1139547610761969852),(1861,1094503917571219657),(1862,8855148809893817745441),(1863,1121523315976298665),(1864,123155503849561),(1865,1117015863091470423),(1866,9335178533706839466141),(1867,106114617516192),(1868,70428415436174596618125454),(1869,1080981022584717456),(1870,136354475475033),(1871,9298212923638247186507),(1872,927825092632322126),(1873,16443154598),(1874,874062140669395314921765167178),(1875,1053965468308422745),(1876,13577312604387119996945),(1877,139101174358189),(1878,96768768655499),(1879,133053390684326),(1880,136905507012789),(1881,7121199905160819875870),(1882,1121529913449144499),(1883,5132068666241372136679530912972944),(1885,1058472916629209118),(1886,129203220455454),(1887,128104850071694),(1888,70730351783723065471516810),(1889,8191106557836413485191),(1890,70730536080009972552138919),(1891,75564800543955386132258950),(1892,1008911880251736097),(1893,67707852726712808970059920),(1894,123159866613912),(1895,139104463028405),(1896,9224385467181014687898),(1897,139101174407344),(1898,76472970675214403706912936),(1899,9298086833846011830353),(1900,7600761199081552486428),(1901,133602676392070),(1902,1130537107736707102),(1903,1121530462936506572),(1904,5111761502069282085085689812615227),(1905,12148007059),(1906,981899631557959818),(1907,12685058198),(1908,581899224122280501407271682186),(1909,1126029114828603598),(1910,16175112368),(1911,1026919682966642856),(1912,1171591),(1913,309519165923789313519502458912),(1914,999887088878067859),(1915,1121530463741403303),(1916,133601804148883),(1917,73449327879534231757643840),(1918,136905574187175),(1919,1121530463741403286),(1920,7084252339176946802713),(1921,1121523864390131878),(1922,138004951490731),(1923,9150666051479267508390),(1924,1008862947822919751),(1925,7121168378859754864656),(1926,1049464069583937707),(1927,122056529404051),(1928,8191075032089131860107),(1929,8191142586633432572043),(1930,16309248159),(1931,9335178534260957520045),(1932,1103480874954039442),(1933,96217938935946),(1934,788217356098846858),(1935,34156102417216046910119953),(1936,136904768463029),(1937,8265069165717538734161),(1938,932341339932188702),(1939,619043470298964957158115213480),(1940,128658095644851),(1941,16308936870),(1942,76171551088751611135492266),(1943,12953460909),(1944,8412584591307564245134),(1945,8486371567602402451558),(1946,1116991675178483832),(1947,8671005664617468125323),(1948,8458383848191200402402401539301402),(1949,15033327712),(1950,16242180192),(1951,138005018624227),(1952,12765628834200420999194),(1953,72543814295618803889012880),(1954,911196411325873973292039536657),(1955,13355924648408021327914),(1956,9298023757610624966720),(1957,8043492070650799120522),(1958,1058442681200779430),(1959,128103306305670),(1960,9224385467731911721114),(1961,72845492303137862524829848),(1962,68915893012529460567990439),(1963,9224425985283003424942),(1964,132504104698025),(1965,8892389116999019921579),(1966,133603280773290),(1967,9335169500120178032760),(1968,1094501165839032494),(1969,124806650757288),(1970,1026923531391565992),(1971,1026919682631073959),(1972,8412526040113757872262),(1973,106115422871725),(1974,1135041812513841332),(1975,9224241334399343648935),(1976,106115489980585),(1978,842272647530389643),(1979,75566829870474720150126760),(1980,16308985991),(1981,1026923530921771158),(1982,1026923530921762951),(1983,73450656261288018413158559),(1984,1062978719843836074),(1985,1040427732599791755),(1988,1094498969231794357),(1989,4746623651983399795855580090941575),(1990,75263934283211826116313222),(1991,708177872841491411418101317646),(1992,9224214307853374431371),(1993,96218677174407),(1994,8228090126223656927371),(1995,11946647699),(1996,103366643761299),(1997,76171551088751611135533226),(1998,9335133471322622247056),(1999,15503605935),(2000,1040456870798917782),(2001,1040455772562333830),(2002,1085495068646301872),(2003,9298280542513910939817),(2004,1094501713648107550),(2005,1040418382992457758),(2007,123708011577497),(2008,10551974491763392094230),(2009,1004423126850265222),(2010,87421308977176),(2011,1008893188419747873),(2012,11745435798),(2013,136353266982990),(2014,12148064403),(2015,1008905284121591904),(2016,86446239585456102966550542),(2017,16174817468),(2018,702645114417979425),(2019,16174817457),(2020,711654509138894875),(2021,12953444521),(2022,837756402310529047),(2023,1008885483583037465),(2024,11946631306),(2025,1035926881885814886),(2026,139101174407328),(2027,1094503914685292717),(2028,138554573168781),(2029,837755298369495067),(2030,114910240563337),(2031,16711983320),(2033,8486213926217247629345),(2034,134156727763131),(2035,96768768655519),(2036,1085463728873529489),(2037,12322888959833724805134),(2038,130307631472813),(2040,76473524289237686538436789),(2042,11141324935),(2044,123315045737123898500644930),(2045,102266662338675),(2046,74962256293718159898493070),(2047,5071154588063832872629420101435538),(2048,76473782584192612743741592),(2049,8191142586633432547473),(2050,1058442681200550027),(2051,2535581004225145997741678519263246),(2052,932341891634380939),(2053,1040455772562309263),(2054,1134992874514653270),(2055,864774697848676383),(2056,7600743148397011410975),(2057,999886538987937931),(2058,711652310518341665),(2059,136905574064281),(2060,981883686357368922),(2061,9187573052624927580329),(2062,1139547610426065065),(2063,1116976276310319127),(2064,623997044324487282614945054891),(2065,8892393618398617657520),(2066,711654513232846881),(2067,9224457533572286881962),(2068,1013428677307007121),(2069,8412728729584041926801),(2071,13577312602188029632529),(2072,1134990677303369817),(2073,1121529364297031849),(2074,9224466535823671967890),(2076,75264598474125008059506897),(2079,1094503917571096749),(2080,4665414770292824302502204343287850),(2081,1418650926796947470),(2082,66498926925102680015872140),(2083,68917073752784911016919185),(2084,136349643186265),(2085,47524079486250547640523421628393324575),(2086,1099011915513651410),(2087,69823805015482679726301350),(2088,70730757467960454830981289),(2089,8892393618399490113712),(2090,9298086840441269624910),(2091,596758433196655324194147631256),(2092,68917073752787110309036239),(2093,12765583798204147130397),(2094,136351522848936),(2095,1581225),(2096,11584825526706189361181),(2097,75264044999739703767072925),(2098,69293027771475730904177011535785713690),(2099,75264524628598619127906464),(2100,106114214764689),(2101,1139547611231649980),(2102,100949475365900790123339790),(2103,122606217510990),(2105,1008893188151312417),(2106,1085489020795486384),(2107,1067478468093370536),(2108,75264044999740253589995677),(2109,1085497268072161446),(2110,9335178534809304211644),(2111,1139543212648169648),(2112,16644685902),(2113,15436824666),(2114,138553901154391),(2115,16913318012),(2116,8966176092742692946054),(2117,619041052447325728451333800075),(2118,999886538988011673),(2119,8486186877131357364311),(2120,16644276252),(2121,1089970077414260857),(2122,16644964464),(2123,133053592060070),(2124,601708681643106455508897849408),(2125,105564458377280),(2126,810746350761476216),(2127,76473745663674068514472104),(2128,76473745663672971955609752),(2129,1094477524929470599),(2130,9298140900131283918875),(2131,132502896582795),(2132,136355684073592),(2133,927847638191407182),(2134,5111781306086415294320222111416352),(2135,136355684155504),(2136,16644980966),(2137,1139543210835968173),(2138,133057014972528),(2139,133056343687246),(2141,9335174031211019157671),(2142,1035934029785219246),(2143,1103514962096447634),(2145,8043618171433854951451),(2146,106114483224733),(2147,9039985566143269421200),(2148,76171514204273412018749620),(2150,86446239585456102966550550),(2151,127008761061545),(2152,75566534713553543167557766),(2153,15705358442),(2154,1103505068572344472),(2156,76169927396920719559073873),(2157,16644915306),(2158,1080947480969617497),(2159,16108011632),(2160,15436316700),(2161,837753100084912186),(2162,702645111263797276),(2163,5756068766866727477337),(2164,8560262142083443261511),(2165,8855491120847081283680),(2166,1139544311757291745),(2167,86441406101644783734988825),(2170,113810192195719),(2172,8264843959342521901081),(2174,10551803339584254976022),(2175,623997346519062210572633743530),(2176,8523422696030631985320),(2177,1053925883809448025),(2178,8486484144393913065499),(2179,102816350814342),(2180,9150666051479267565736),(2181,806231204919697542),(2182,708174244883314844925967597600),(2183,1892528),(2184,15385147566806989758493),(2185,16174817440),(2186,138005018599590),(2188,708171222568765808353030750240),(2189,12987070831177367224352),(2190,96768768688297),(2191,136355549855856),(2192,11585118260681968443421),(2194,127006546452649),(2195,39881018406481879554240489490697412630),(2196,5801279234161443803774831741747232),(2198,981871590654828571),(2199,708171221535739103332985470998),(2200,132502896591017),(2201,76171551088751605766504582),(2202,3570137421548684402711922130141318),(2203,864778000075071521),(2204,1008911879848984609),(2206,8191070527389791576209),(2207,62871558931738411075223692),(2208,8670969634721743102099),(2209,856725237389638869256136818714),(2210,5866762756404336099352),(2211,56825306493165181198278796),(2212,8486367051903113371681),(2213,9224214307853374275723),(2214,8486502186833526481030),(2215,12550758539),(2216,1126002723126460555),(2217,76473782552654218662404242),(2218,1126033512673271955),(2219,1008889889078911009),(2220,856725236946700783730016108570),(2221,1026940026213728456),(2223,68915892971990466314748043),(2224,4462655056206179551408873255616652),(2225,16175112400),(2228,309519165923708233881460408337),(2229,702645114417717281),(2230,80273879416966),(2231,1094498969097773234),(2233,9224430507026049245386),(2234,11812552846),(2235,999887088878067851),(2236,1053944578527314058),(2237,5756032712776511356943),(2238,11812520075),(2239,16846356673),(2240,711654512695713825),(2241,12765561280206010277919),(2242,9297807599670978142223),(2243,27808651527885493341773846),(2244,16174686381),(2245,16174686353),(2246,10671497359),(2247,8043492070646436339745),(2248,864778000343957537),(2249,702645109115854879),(2250,309517351981630540618521722909),(2251,9187573055923462799541),(2253,1892519),(2254,1892502),(2255,8855419053355559501905),(2256,109412398870107956041179215),(2257,1085494515534536846),(2258,15571148998),(2259,8855364983771751915550),(2260,94906506713487256108621874),(2261,9298023790048297885727),(2263,9224466514930870493318),(2264,7342856270845887489854323978526750),(2265,549693438037000790127145959448),(2266,9298240005718076661856),(2267,68916999808162835058630795),(2268,1049434931854647462),(2269,837764649587949703),(2270,8302034751047320461457),(2271,1026923531123130518),(2272,9150593953745940783137),(2273,136904701427881),(2274,1126033510123397259),(2275,9003105606939157668018),(2276,6899888524119348797578),(2277,11812552719),(2278,5071218968503138000183423285952680),(2279,1126029664986726539),(2280,8486340029207381065789),(2281,5111707018198229858450936409882638),(2284,14020088509750529499165),(2286,66496823744058005491163275),(2287,279798327561780294207553060881),(2288,10588994084000791724064),(2289,309512515282083774287235506190),(2291,1892401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5414d832d1651 0xefc063812304b2 0x1fe200ac1ab024a 0x48e23d847d0812) (w 0x4962aa81750ab1 0x1dcc5378acd20c9 0x275449c8381144e 0x2b020bac7190e3a)) (q (w 0x72c47c42598a56 0xcb67ae90b48537 0x102612089bd1ef5 0x42d22aac3630685) (w 0xa9c2aa855996f6 0x42d2204c24f0812 0x1556204824f0f5a 0x93c5d8805b0659))) (q (q (w 0x10261a285550812 0xc1200ac0150775 0x155675682cb00fe 0x93c88f4a638506) (w 0xc5c8574a9f8682 0x1548e44a9f953e 0x2e6256cc33f0596 0x345c1278ce30bca)) (q (w 0x1faa56dc283050a 0x1c747bc8adb06e6 0x1bbc4c74b298812 0x277659489dd1763) (w 0x2d22594c3391ded 0x42d45f3cc0f1ac6 0x277414184090fea 0x42d2204ca9f1a2e)))) (q (q (q (w 0x10247b282ad09c2 0x10261a08d17137a 0x2b947b280931569 0x8fc85a84e1219e) (w 0x26f4204878719aa 0xc3468b89dd0506 0x1542ac44098682 0x102412789dd0506)) (q (w 0x156457989dc8ab3 0xab45948e808ab3 0x10241208a9f0ab2 0x93c4ee8283065a) (w 0x463c4a3432d8812 0x23409190288813 0x12ac2ec85a90956 0x22b2091c0190b52))) (q (q (w 0x25222acc9550396 0x19cc57c49bda01e 0x314c1e449dd8466 0x29c48904a9f878a) (w 0x4c63a4813095e7 0x2ca689081432085 0x3cdc6f182830519 0x26c2d88d0d000a)) (q (w 0x18d44b14bef8472 0x18aa61fc3cd07a2 0x1c1c11a8c538826 0x13242a14cb9a192) (w 0x10c414386569a1b 0x3586216908a9a43 0x6826b4c0dd1ad1 0x9a451f4d9189de))))) (q (q (q (q (w 0x44c33a4d9fa0fe 0x36bc2f38e468ceb 0xa14173808d00fe 0xe6c62e4e0990be) (w 0x38a632c8c549c1b 0x4026b6cd6d0b79 0x14c2264101816e 0x19b46a282b90caa)) (q (w 0x13848434d4584fe 0x27e441c4e81855a 0x27b483a49f985b6 0x306438d91c69d0b) (w 0xeb46ff82c49d73 0x22cc120834501be 0x7548ef4f73960a 0xc5c8dc8bf69f0b))) (q (q (w 0x2c1445982411ee6 0x3e1e80b81189ee7 0xf0c1b08f730031 0xc3411982691cf6) (w 0x3dac00c4fad8e1a 0x2c141868fad1166 0x3f8609581189f5b 0x3dac17982f11966)) (q (w 0xc3418a88b3189e 0xbc67d68b05003e 0x3dc473d83611ee5 0xbc4119801905ca) (w 0x9a475642f1861a 0xcfc186831717ee 0x259c55a8a629967 0x104c71949678126)))) (q (q (q (w 0xc5c5fb862b07b2 0x2c144594a63861a 0x259c53182c505c6 0xcfc18683171966) (w 0xbc604782f10506 0xb144b3c2e31165 0x39a255ac30d2262 0x3e4c11f8eef219e)) (q (w 0xc3418b8a1906fe 0x2c148838ef1067e 0x7444de4cb38032 0x26f689b887b1186) (w 0x22a719c5151075 0x82c0e14f738dde 0x25120e1cd5718fe 0xa0c55a4fad8dde))) (q (q (w 0x32cc5828019156b 0x1c846f94fef867e 0x3fde69a81189fe7 0x2c3623e85d31619) (w 0x2322807d0dd135d 0x1e1c551502d95fe 0x1e1e00c8cb3067e 0x2b94161826914c5)) (q (w 0xc3418b8bf705e2 0x32cc1418fef067e 0x3fbe00c878705e3 0xd8c67c8be71cd1) (w 0x32cc58283171fde 0x19525f3c01905e2 0x149465b442b8856 0x31a663488c2996f)))))) (q (q (q (q (q (w 0x26ba37cc6f91351 0x11e24d4c85d1e46 0x1fd400c4fef88ae 0xd841b18b0519f2) (w 0xd8e6598be70f0e 0xd8e1b182f10031 0x24c3fa8ae514c5 0x33323c3c0190506)) (q (w 0x24c8538d87160a 0x1e1c00c830d0506 0x458c2e384be8f0f 0xf7e1ed83df1fbe) (w 0x36041ef80cd1569 0x1e1c18b80190506 0x3e54127831e819b 0xf7c58291be87bf))) (q (q (w 0xf7e1b1830d062e 0x623c3cfa109e9 0xd12066c0cd07be 0xc5c4598fa70f0e) (w 0x621efc363061a 0x3dc400c41318262 0xc341c88bcd1166 0x1b9c4e247878262)) (q (w 0xc5c00c87351bfa 0xc561e1830d062a 0x1cd661986e72139 0xc5c39a82e52239) (w 0xc541b08019061a 0xa147c043158262 0x1bd46e983de86c3 0x4c60988787062a)))) (q (q (q (w 0xc56591824118b1 0x3d5c1448e4d0461 0x1d2462c8b030716 0x1cd637a8dd3062a) (w 0x1d2455283150031 0xd0437a8dd3062b 0xc541a047878262 0x2e2c84943158262)) (q (w 0x8dc11e85f90be6 0xc543a48aa5138a 0x273a098c7870262 0x1cfc36983351f3e) (w 0x3aac62c43158e92 0x1d245498f71062a 0x1adc2a2881e862b 0x41723c3c749171e))) (q (q (w 0xc547e583a3073e 0xe7c7e58c58862b 0x28f24e2c5f70746 0x35b2549c3410622) (w 0x21746af4aa590ba 0x2ad65b6809300e6 0x35419e873703f5 0x2e6c1a1821701ba)) (q (w 0x7ee6dc830f1dc6 0x93c3358ff1139d 0x3dc462c8abb1526 0xc3e18a89c50bee) (w 0x179c40a8d210b65 0x6d43a487410da6 0x49c10b49cf8686 0x273c39b833d031e))))) (q (q (q (q (w 0x2a92093c343036a 0x363c2f385611a42 0xc3c33e81270622 0x93c16681c50e92) (w 0x2a4c1268abb03f6 0x31647ea8ed305d6 0x27142fb86591ee2 0x2a4c127911f062a)) (q (w 0x3dc42fb8c591576 0x27c2093c315138a 0x49e18a81271fda 0x63e12d85fd11f5) (w 0x16b446888df1345 0x69c46841fb8b62 0x96e0e280ff036a 0xd0c6e284772151))) (q (q (w 0xdc43f6877b04b6 0x2aec17589df10c2 0x3cd47ea8ed3038a 0x96e75581271ee2) (w 0x42c2187cfcb1ebd 0x363c3a08f9f0da6 0x3cd43a4825b0ac2 0x49c755830f1ee2)) (q (w 0x234450788ac84b7 0x24f412d814f0292 0x1d0a18ac1270262 0x37b42c890491c52) (w 0x50c12d43718e92 0x16bc4688371115a 0x277c43083151346 0x71455d82cd05d6)))) (q (q (q (w 0x3dc479a8fd51da6 0x49c49e8eab061e 0x28146f841278262 0x264c444904921de) (w 0x268c2d788d1039a 0x96c10783c884b7 0x73452c886105d6 0x16bc468857d0286)) (q (w 0x96e4d185ad12fe 0x36a474b8a831e69 0x41450385be861f 0x2224824848f00ee) (w 0x714104820510c2 0x264c12d88ad061e 0x16bc2d688d112fe 0x2e4c0fd425b9346))) (q (q (w 0x29644bf89931d3a 0x218444488d1029e 0x714104820503e6 0x24f412d8567061e) (w 0x7ee09389e70262 0x96c2b3857b1325 0x4c449e812713ce 0x32244f1430f838a)) (q (w 0x315c3f184cd0d82 0x264c74e85211af2 0xc3c46885b103f2 0x96c2b3874910c2) (w 0x24f40fd88ad0702 0x71409389e70262 0x138c3518792861f 0x159c6bc8cf101a6))))))) (q (q (q (q (q (q (w 0x42b474e80d38702 0x71418781fd041e 0x279c12d81fb115a 0x83e098893d024e) (w 0x264a187ca23230d 0xf143b18911153a 0x42b4183830f0992 0x24f44f3856711a2)) (q (w 0x3b9c3b1430f8262 0xc3c74e8111078a 0x34c5c0430f8262 0x279c1c0830f1be2) (w 0x4c449e88ad0292 0xc3e1758dac81a7 0x78c0e6886111a2 0x7ec456820f01a6))) (q (q (w 0x4c449e89e704b6 0x4446db40d3824e 0x1d8c17583310686 0x7360e283c50792) (w 0x7347e2830f2049 0x7ee7e5905c839b 0x2d0a107cf9f13e1 0xb7c1e483c3036e)) (q (w 0xb7c5a183c2836f 0xc3e37588be84b7 0xc5616f84e11449 0x7360e28a830399) (w 0x3a0218ac31501a5 0xe842d68b130c22 0x4c475581cd06ea 0x27821b8c2df0786)))) (q (q (q (w 0x1cb42de8981091a 0x43842be89d289c7 0x1b04271900d0de2 0x1192271c24f1dee) (w 0x403482a852189fe 0x1a6c24085bf0b7a 0x3a822fec073056a 0x138a351d00f091a)) (q (w 0x1f143b9882f0bfa 0xe844f987e30eee 0x4c475581cd06ea 0xf0c15382c51686) (w 0xc5618a837105be 0x24fc45782f711a5 0x120434d91a686e3 0x6dc17b8e7c89c7))) (q (q (w 0x3f6a2fecb4300e6 0x24d445b81a90de2 0x6dc5a180730bfa 0x93c1d090e10742) (w 0x3aac15381cd058a 0xc5416f81310786 0x26ac3788984836f 0x6dc16f84e1039b)) (q (w 0xc447cf81cc836f 0x6dc7e58fbf1e7a 0xc4411f9108862b 0x93c7cf8b5716da) (w 0x1d8e37889aa8bfb 0xcd41888eff2161 0x1e4e1a18dc5088e 0x237e18a8a2501a5))))) (q (q (q (q (w 0x134c47dc12b1695 0x1d2461b8d6b1d62 0x1e4c46f8aff138b 0x30dc6d08d6a939f) (w 0x278e3c9874915fe 0x278a057c567015d 0x40024e7c8df139e 0x1d2402286d90256)) (q (w 0x26744e28e6893c7 0x274c50588c90086 0x237c4f189cf126a 0x4c41e082ed05d6) (w 0x1e4c0da80ff062a 0x144c6f84043838a 0x27cc30887e301a6 0x2294897898b0afa))) (q (q (w 0xc54098893513a6 0x13a44888afe81a7 0x1c24311812b0a6a 0x34c4f88f21193e) (w 0x7143c981b501fe 0x2b8c1ce83751da6 0x10e02183c30672 0x1a041ee84590d09)) (q (w 0x16411f85b30caa 0x49c88482bd0126 0x8c45ab85fd00aa 0x6dc3a48a1f0256) (w 0x1e4c0da8235062a 0x93c27082ed1f7a 0x34e0218f9f0622 0xd7c4948f45108d)))) (q (q (q (w 0x1fb43f3875d161e 0x68442e813d0b7e 0xf7458b8071071e 0x2d3430f850b0a6a) (w 0x29fc3078a3d0e12 0x11245b7802704de 0xc540db81310232 0xb347de823d151a)) (q (w 0xccc19a830705da 0x34c10b8f9f0622 0xbac0e28793036a 0x10e021824f09c2) (w 0xce45468c9f11bd 0x444c1e483c515c6 0x3162021c23d0086 0x10c0db80d3960a))) (q (q (w 0x10c0db81fa824f 0x10c7e581268087 0x9843be8eae8087 0x43bc53891a8824f) (w 0x261444f88c3132e 0x620dac92f10f6 0x3f7c82341b78086 0x5146bb8cbc83f7)) (q (w 0x2d4a18aca6913e6 0x20bc397831507e6 0x15cc7b987a10f46 0x19642928d3886bf) (w 0x1cbc61286191186 0xe24360835f0a72 0x22e446388c923b2 0x1e8c18a882f11a2)))))) (q (q (q (q (q (w 0x15cc37586f10f42 0xe3e1c485d086bf 0x1cbc15184e715d9 0x6140c191d9070a) (w 0x51418a8769105a 0xe3c47988c9136e 0xe245d583bd04ae 0x15cc37586f10dde)) (q (w 0x2e2c48a89248547 0x286c2f1826f0832 0x29744a844e7957e 0x1b04273894f0cb6) (w 0x15cc397872d0cb2 0x3d2c1a144e792aa 0x1c7418b87ad238a 0x139c1ba8381124a))) (q (q (w 0x22e44a68315105a 0x3dcc0bf835f0546 0xa8e29b86eb0de2 0x21244a180af1291) (w 0x252c16e8b3516e2 0x3f942bd8924862b 0x319c4a484e90ace 0x1e7418a8c650d9a)) (q (w 0xc5632c865b12a2 0x13542758c170341 0x1c64826881f09de 0x14142a1435f8bc6) (w 0x62273c7db034e 0x3064289cf2704f6 0x1c6455f85e31822 0x3dcc32c8315129e)))) (q (q (q (w 0x252c37589550a6e 0xc56378894d1172 0x3064608894b0a25 0x14dc37589550bc6) (w 0x3dcc378894d0e32 0x1b3469883e28a27 0xadc15a8fd706be 0x40fc28986511bd2)) (q (w 0x178c6088c191e4e 0x255429b8f730e32 0x1bc44a6894b0dd6 0x200c3bd84e686bf) (w 0xc12273c639100a 0x17ac58884a9181e 0x250c2d48d1113de 0x9e402f84e7083a))) (q (q (w 0x2b946c982c904de 0x1bac4aa894f1296 0x139e378894d049e 0x24c46e83190681) (w 0x25341278f730132 0x140c23345138de2 0x144c4a19143083a 0x1dcc3bb8acd0f8a)) (q (w 0x242427380730352 0xd540a78df51292 0x345a273c94f0a6e 0x92468b4513849e) (w 0x24041c98e148a73 0xe5c7bc91ae8bfb 0xc5c28985390bfa 0xd7c27389250e3a))))) (q (q (q (q (w 0x225445c894d062a 0xc5615186f11ee6 0x167a1afc9f319d1 0x1192273c23b2072) (w 0x208481a45fd8922 0xc5c38e86119732 0x23548cd90e08c73 0x3dcc31c8f731ef2)) (q (w 0x6231ccf731a2e 0x18e45bd834315b6 0xa8c29b8f73062e 0x180c7588f628c73) (w 0x18fc7bb46858492 0x445434289331e56 0x24c6e0463f8d0a 0x2b9413988168ed3))) (q (q (w 0x138416682a50d12 0x1bc449a860f0032 0x24e407f8707116e 0x24d4375893d14ba) (w 0x24e432d919d0de2 0x24f41a086ad14ba 0x3dcc2f189370dd6 0x62139c6f1126a)) (q (w 0x9cc31f4793950a 0x1bc449a86eb127a 0x466c7b985370c72 0x9ce31c86f1126a) (w 0x2b9231fc6cf14b9 0xd041528dc10126 0x18341fa84e11b8a 0x1e763788935049e)))) (q (q (q (w 0xc443678eb91ad5 0x30447b9879d1c0a 0x1bc449a86eb127a 0x1b3c8e38d6a8f3b) (w 0x1c0c8e348178622 0x2406297870c91bf 0x24563788d291269 0x38b23cec79d0031)) (q (w 0x93c71180051bb6 0x1e744e7c019138b 0x205c48a86211c0a 0x18e449a893d04e6) (w 0x14dc37586f11ee6 0x85417583c884e7 0x3ccc3158eb08c73 0x1e761e48e9705da))) (q (q (w 0x43848e885d300c5 0x2d943ce85cf041a 0x1bc44dc8f730a56 0x15cc870406393e2) (w 0xf241ba820d0e5a 0x1c2479986c10786 0x1bc47b980631ad6 0x1cb2031c82f13e2)) (q (w 0x3a48908cbd185a 0xd5487091d10ae6 0x1dac37586f10dde 0x1dcc4178acd14de) (w 0x3082074c14f172e 0xf141e4837514f6 0x29bc03180e9041a 0x1c3c4408b970ee6)))))))) (q (q (q (q (q (q (q (w 0x37d44d5814f06aa 0x107a031c9f10de2 0x145c319850907ce 0x15bc36487b70e56) (w 0x133c8c185430ad6 0x8843df881d0002 0x198c12b82950eae 0x1f3c3d08d3d1a82)) (q (w 0x1dd44f98acd105e 0x1bbc0828b970ee6 0x61be814f0dd6 0x350415082570ecd) (w 0x20bc3d0872b1a7a 0x23cc375877313e6 0xa861be86f1136e 0x1b041508a2313f5))) (q (q (w 0xd740008881202e 0x26dc4b088f313e2 0xdf46fa89ab029e 0xc1c3788063129a) (w 0xc2c3c887948543 0x41c12b832106a6 0x27ec5cb8d3d1a82 0x1e6c504875b0f42)) (q (w 0x53c37586ef0542 0xa863788063129a 0xb424084050f6d 0x183c09c85dd0eaa) (w 0x15842b5856f008e 0x460c2a189010a5e 0x140408485051102 0x2e5c07f8507020e)))) (q (q (q (w 0x1d6c3ed8a2713f6 0xa841ad879b14de 0x53c4db896111e6 0xdf44f88df51356) (w 0x11e3788063129a 0x29bc1ae800106b5 0x81c4408b970ee6 0xa8c1be90e1008e)) (q (w 0x37d44d58063129a 0x23244b088f3029e 0x3ae2000c6f1136e 0x3f4c3678c371e7e) (w 0x1124120877919c6 0xa4c00c83430682 0xc1c4f889b70442 0x1bc4887832104ae))) (q (q (w 0x46c0d28f730dde 0x2dc429a4047859a 0x31e45d784f31616 0x702031ceed14ba) (w 0x26c2d88a5301ba 0xf141c88a9e820f 0x3cdc1438ae48213 0x46e04d85b11e3a)) (q (w 0x4532150cb650e19 0x2b948a6430b800a 0x378c36b432180b6 0x9412782bf1fc2) (w 0x2b0c021874a86a7 0x3dac1208f6487cf 0x3572202c3450686 0x3aac27a86a907ce))))) (q (q (q (q (w 0x37141208335213a 0x1bd41a283431dfe 0x13846ae441f86ca 0x2bfa279c2df099f) (w 0x3bdc4bb88e30d9e 0x13cc1b2824f0482 0x22f489389708a0b 0x3e4c4b781b31f1a)) (q (w 0x8fc782871f15ca 0x104c315860d0e96 0x142c6b18707038a 0x2b8c5ab8335078a) (w 0xbac1728dff08ee 0x37c07f8b050dea 0x141426783650682 0x13ce20f892909e6))) (q (q (w 0x141670582411031 0x15ae4ca8de51319 0x22fc8668773105e 0x274a2b7c1c501fe) (w 0x637890830002 0x5d22b7c1c50ade 0x320445489e10ae6 0x5d638d88cd133e)) (q (w 0x18ce49a86f11255 0x3bdc36081750ade 0x2d0c1628a8f00e6 0x205c28283a1054e) (w 0x2f5c418871b0bca 0x71427083e7160a 0xd941e183750792 0x1ccc19c90c88adf)))) (q (q (q (w 0xf0c2b790971dee 0x15be1f3836509c2 0x378c36b8de71429 0x432436d8365160a) (w 0x93c77b82bb057e 0x3d0a36bc365004a 0x89c7f08d6f0402 0x4ac1658b0d004e)) (q (w 0x1ccc00f8aca8e67 0x2d5c19a87070826 0x425c75780df078a 0xbac1b286d70682) (w 0x9c04d81188daf 0x104c315860d0e66 0xf145ab8d430256 0xd0484b8eaf01be))) (q (q (w 0xf9c389823f06ca 0xafc36c8f3087cf 0x2c1436b83e71dee 0xf9e17282eb06ca) (w 0x3bdc15f86cf1e61 0xb7c1f384770682 0x107c279856f05ca 0xf9e1b28b050dea)) (q (w 0x107e23f844b08f9 0x112e38886cb17b9 0x2f92279caf31785 0xf9c00c456f841a) (w 0x1b5e120801887cf 0x13ca399c2011f19 0xd041a2830701fe 0xd042098c2e8eab)))))) (q (q (q (q (q (w 0x1d9e1888d6b1d62 0x133a3bacae30789 0x133e1f3801905da 0x11f23c8ceab1da9) (w 0xfe47a98217011a 0x188c5f787090256 0xce41ce824d0686 0x2aec57184471e42)) (q (w 0xd9417684e10792 0x1c943668b348f2b 0x329406e81368f37 0x1b8c6ec855709f6) (w 0x1c243cd871b1eda 0x127c2358e6b1a6a 0x26434d9057007a 0x2d0c15a8a8f011a))) (q (q (w 0x1e5470583a1054e 0x3bb43c883650e96 0xbb41e484e11576 0x2f5c8198364826f) (w 0x4dc11a82330a0a 0x141209bc2ed1dda 0x3bb411a8b330cca 0x102c5c8446b85da)) (q (w 0x3b7c31683d91616 0x1a6c7d28eed0cce 0x237c392449f8952 0x32fc21187090e96) (w 0x111c19c849f0bca 0xad423587911c16 0x12a47d2820d0d36 0x2aec1e484e1026e)))) (q (q (q (w 0x641768eed099e 0x32144be413787ce 0x25fc82586e70ee6 0x2dd410983750ae6) (w 0xce44c08899038a 0x2f841e483c30662 0x53c4b687491da6 0x22f449485a712de)) (q (w 0xf9e09b85a90b56 0x4dc0db85cb0791 0x412c88887728847 0xad41e38bff038a) (w 0x15cc211869b0cb2 0x24a42d588bd1302 0x22644b685a712de 0x4dc0db85a915ba))) (q (q (w 0x19cc30d87428847 0x108c39c83a313ba 0x6dc2d489750e92 0x16a41f390ab026e) (w 0x20421f3c137036e 0x108e0db8fd50b8a 0x6da1f3cfc707cd 0x4de09b83e706ae)) (q (w 0xf9e38b81310e95 0x343c531446b826e 0x127e1e190bd1ec2 0xdac0d78353216d) (w 0xf0c3b382bb1f32 0x9341278f690716 0x10141ef83410482 0x2c1408480191ed6))))) (q (q (q (q (w 0x4dc098846b06ca 0xaec7cc8118835f 0x9347b4838b0786 0x8041b183410482) (w 0x4243878f6b080a 0xd8c1a24353960a 0x4c45e243638682 0x4ac86a446b826e)) (q (w 0x31e452e8d710e66 0x335455d8c211c9a 0x3da439a838b0786 0x3df41a1846b2066) (w 0x1ce41b182f307be 0x6bc09b8b050212 0x4c409b41af86ca 0x3ed459b4137835e))) (q (q (w 0x144248a2d03d2 0x9c5bb41af838a 0x93400c41e98052 0x8601090a288d7) (w 0x89a267d0111179 0x186e38e8f5d1ad2 0x1a72392d14f044d 0x189434e473585de)) (q (w 0x1e5612383628f23 0x41da3cdc0990031 0x6dc1b245f78bee 0x22e40e488488f3b) (w 0x398a0e4d181112a 0x1c748e247bf8226 0x20762d88a529023 0x3fca471c7171c19)))) (q (q (q (w 0xf7462d491584fe 0x71e0e390ee92eb 0x44f24bec5ad16d1 0x45147da49b982ae) (w 0x278e2d591bc93bb 0x9b22a3c7490a8d 0x9e438a426d85f6 0x1bee2d686fa8e2b)) (q (w 0x43b230dc8110c35 0x16b46234a058be6 0xfa638e83e8940f 0x4652505c71d235d) (w 0x151c03a4a0f8ae6 0x48e108812280eb 0x3a120c9c19306c1 0x325460243619dda))) (q (q (w 0x2856746910c8a8f 0x9c20ebc1d714b1 0x8dc4eb4271846e 0x288e2d58d1a93af) (w 0x5ba529c21f1a3d 0xd9c56c416f8396 0xc8602a832086cf 0x592251c09b0945)) (q (w 0x5b45a241658472 0xdbe8b7836e94b3 0x44d2531c3111d71 0x180c3294a718466) (w 0x361c02c8e6b0d32 0xb8c13d82c50cd2 0x2a0e14282c694f7 0x77a549c71f204d))))))) (q (q (q (q (q (q (w 0x1c8c50341df8dea 0xc860028320940f 0x298a52cc08f14b1 0xb845384a638d9e) (w 0x2a760d28c1294e3 0x6248dc2e51235 0x18640544a9f85ce 0x2a9631085e48153)) (q (w 0x3d8a565c58519e9 0x452a56cc399072a 0x11647274add82e6 0x187c56c83e30e82) (w 0x11ea56cc6cb0c42 0x227a3f7c9ef0fde 0x169c1b249ef8292 0x80454c4aed8f3a))) (q (q (w 0x36c444d4af38f3a 0x2c0e0e28db5041a 0x178c1978b99152d 0x106486d8a3d13e2) (w 0x31cc65e85410992 0x209c8488573028a 0x1dcc5378acd105e 0x292422080771606)) (q (w 0x8541068aed026e 0x1ed2197c79d15e6 0x11122b6c5710ada 0x30d214cc6350532) (w 0x108c3a18d9f0746 0x19946a885c50b96 0x11163898989131e 0x3f0a2b8c6ef11cd)))) (q (q (q (w 0x2bdc84b4b0b873e 0xbe67ac82f90722 0x118c23283eb1305 0x2fa4245856c87d7) (w 0x118e0a2841d1afa 0x2fec21183290e85 0xca6318874913be 0x208c50d877f1869)) (q (w 0x479c34586591682 0x41b420c89d11a76 0x1f1419484911782 0x5146da8777161e) (w 0x22b443089a31326 0x8340e28aed026e 0x29f42e58af3042a 0x1d24197879d0b8a))) (q (q (w 0x417c62c432986ca 0x171453e87430746 0xd943a4832f0f3a 0x178c6ef83448847) (w 0x3ddc4f882491c42 0x29f4576813708be 0xd943a4879d0b8a 0x28f419784230cda)) (q (w 0xaec2f38da48847 0xd047cf86d30892 0x3b4c6c787410686 0x1a0c211839f1f3a) (w 0x84c576813708be 0x1d2419782150402 0x84e3ce83650b8a 0xca410986eb0889))))) (q (q (q (q (w 0x3d1a109c32f0f3a 0x1ff437482230532 0x1dcc5f487f31012 0x2c0c0a2841d08c6) (w 0x213c4c3889b131a 0x4dc375895b1306 0x85410681c515da 0x1e74197872715e6)) (q (w 0xa66341869f0426 0x1dcc5fc8503168d 0x5146da841d0653 0x22b44d1899313b2) (w 0x1bac78f898c873f 0x292484a84412122 0x714106839f042a 0x84c1cf82990847))) (q (q (w 0x7143ce820d15e6 0x30ca14cc13715da 0x3c5c58582f90ae2 0x172c10982990846) (w 0x2bb409b83650e92 0x84e1978af30f3a 0x4dc10980770881 0x84e3ce821515e6)) (q (w 0xa667748eeb0019 0xf8217cc2132225 0x2bb409b845f22fe 0xe3479783c6865f) (w 0x3a5c00c43658426 0x39441b2832f073f 0x178c884432f8426 0x3a5c19782f91c06)))) (q (q (q (w 0x28f400c89f10426 0xa663a482988427 0x49e11a81270425 0x84a17cd01d0425) (w 0xbe409340d381a6 0xf247ea80d3024f 0x1b2c5ba8830865f 0xd961098ed31d5e)) (q (w 0xd121e3d18511a5 0x2a843ea8d7b11f6 0xb5c12085e50e22 0x3aac6a880d305f2) (w 0x358c51d43e18426 0x8d402287010622 0xd141a0813708be 0xce477e44238426))) (q (q (w 0xf2415680d30eea 0x11161cf8213078a 0x22944e984f31191 0x265427988be88c7) (w 0x118e23186f11136 0x39a44178bd70ad5 0x22fc1c090fd0ee6 0x15ae44d8877132a)) (q (w 0x3a420c85571339 0x2c0444088c90912 0x122637889d310b2 0x122464f86c10ad5) (w 0x11243998ce301ba 0xc1c1a18341004a 0x8040e2870f08c6 0x84c09b820d042a)))))) (q (q (q (q (q (w 0x118e22285c90b9e 0x213c45f807723a5 0x155e37888808913 0x1bc4464456b820a) (w 0x494244856b0adb 0x327c18c86a90d5e 0xd0c1a2830709ea 0x173c2e4846301fe)) (q (w 0x8040e282130e1e 0x4dc222820d042a 0x8cc1348b30824b 0x3564315876708c7) (w 0x4dc22f8e9b081e 0x4462244c2130e1a 0xdd437889d318da 0x8040e282130e1e))) (q (q (w 0x3cbc1e144f5841a 0x1d9c23180d309ea 0x84c38687090d82 0x83424485d50ac2) (w 0x118e0928445042a 0x39a423185a70001 0x118e2228201038a 0x294c3c483090005)) (q (w 0xd6c10f804b04ea 0x196c1e1837506ba 0xb3416c82d30bde 0x29bc5878deb0d0e) (w 0x2b543b9877707da 0x124441c8bc11bf2 0x3f6a001c13700ee 0xc4ca404b841a)))) (q (q (q (w 0x1c3430781c50096 0x118c4c5884f0426 0x22fc2228215024a 0xe222820108c6) (w 0x3f3449589ff1945 0x211c49a88b700ee 0x84c38781370006 0x111410a8201038a)) (q (w 0x466c3aa4003a1be 0x24e44f088cd0097 0x83410081c51152 0x3dca092c003088a) (w 0x87e10088bf07e6 0x399c2b98edd0e95 0x232c6e88b2b0b92 0xe048f3821f16a6))) (q (q (w 0x804109888d11a6 0x12440018445041a 0x2652092c137024a 0x11dc7b98a4b0eaa) (w 0x3e7c59784e105be 0x1bd409b845f049e 0x71409280190426 0x4960018445041a)) (q (w 0xb7c23b8f731255 0x647cf912509c2 0xc10986f5024a 0x18343248d92824b) (w 0x12c785421f9f26 0x49441e884710c6 0x8040e285b50006 0xe222820d042a))))) (q (q (q (q (w 0xc025d19b06c5 0xe2c06941258426 0x127a13acc4f0786 0x494001821306a6) (w 0x1c342e48bc485a7 0xe2c13a831f04ca 0xd8c09282d30782 0xe10984450006)) (q (w 0xe8c1b286d701a5 0xf0c1e48ed31cf6 0x3aac12a41258006 0x1df4093870101a6) (w 0x2b2c3a142558426 0x3aac1588cfd17c6 0x80436c80d31dde 0xe4438b8c9f04c2))) (q (q (w 0x49412a83630212 0xc2b786f51ba6 0x171455141258426 0x93c10a82ff0e86) (w 0x4241c8871704c2 0x494001821306c6 0x108c5ba8d50842b 0x93c19780d30db2)) (q (w 0x85409380191d56 0x85609280030426 0x39ec1d182f901a5 0x49410a83c31da6) (w 0xf8400c40038006 0xf247698e7b036e 0x108c06941258006 0x3aac12780431aa2)))) (q (q (q (w 0x49412a81270006 0x87a092c3e70032 0x1d2c6e08ef1004e 0x93c7cf8dc506c6) (w 0x32e45ab41278426 0x1d2c72f8f3115de 0x49437a8dd317ae 0x640018043024e)) (q (w 0xd041a280df06c6 0x1c1a10ac2131de2 0xb5c19a8b5718a6 0x10c09381252192) (w 0xd8c1a080190006 0x38041e1421f8426 0x374c77882151bf6 0x87c3b383630dea))) (q (q (w 0x640018043024e 0xd1406f8db90426 0x2b1c1f542158682 0x87e73b848d0fc6) (w 0x21ec4c280e9132d 0x43410f89b5125e 0x6cc6dc8175025a 0x1aa438d8b130686)) (q (w 0x714282831f0742 0xf0c1e482750672 0x374c03982bf0e96 0x4dc22f81250dea) (w 0x85464f824d0482 0x640018043024e 0x196c69140e98426 0x1d9c12d80d2825b))))))))) (q (q (q (q (q (q (q (q (w 0x49c10a82410426 0x3a400c80030086 0xc02181271cd2 0x2f5c73440e98032) (w 0x10c09380e902eb 0xcaa074c0190006 0x4dc4c2892b14d6 0x2f5c4e541278006)) (q (w 0x1bc44d5893514d6 0xc0db8137024e 0x7cc8bb4127a1be 0x420c09390e1042b) (w 0x49e00181b701d2 0x39a210ac21501d1 0x4b48434127824e 0x437c8708bd721a6))) (q (q (w 0x49442e86331cd2 0x49c2d7813708be 0x16bc10a8003039a 0x53c5f44127824e) (w 0x85622f89971806 0x2e0a10fc0030399 0x34c1e48241040a 0xe8473487671e66)) (q (w 0x84c4e9812d114a 0x64074800b000a 0x1de418f4205824a 0x1c241a18345066a) (w 0x15c1d0850b0232 0x4b432d889b031e 0x84c10286f1132a 0x49c074800b000a)))) (q (q (q (w 0x87c00c845f10ba 0x434c09b8077024a 0x289c841405799da 0x2f5c1f587c90ef6) (w 0x117c42e80571cd2 0x437c09b8077043e 0x2164378884e80af 0x18cc0938e7d00ae)) (q (w 0x305202bc003036e 0x14ec4da8f2321d6 0x2c4c095870d0c1e 0x3dd41668723042e) (w 0x90406982751ede 0xcb42028f6b19aa 0x1bd46e980190506 0x4dc22f80e9024a))) (q (q (w 0x1b0400181310212 0x84c02b8363193e 0xdac1e08274824f 0x2acc14182f10482) (w 0x84c0848363024a 0x426074816d0262 0x4248638bc5063d 0xd8c0988c9f024e)) (q (w 0x15e092821300ae 0x6412082eb04e9 0x42602b821306c6 0x904093c33922bd) (w 0x1fc37a8dd3193e 0x84c17583c301d2 0x9e41d9418f80ae 0x8240c78ae30586))))) (q (q (q (q (w 0xbac03f83c30792 0x42402b80e9024a 0x98409340578032 0x374c64f8be3057e) (w 0x2b5a084c0050dea 0xf2408483410eea 0x374c02b81c5078a 0x3a400582130dea)) (q (w 0x265c4158dea80af 0x24bc429887b1186 0x2ad44664109935e 0x11742b081090a76) (w 0x33b45b68ff7009a 0x8fc31e864716ba 0x4ac6b1860f0c1a 0x130c5ab8707038a))) (q (q (w 0x37fc5778477078a 0xb3416f8a8d05d6 0x10c27091250e96 0xd8c1a280ff0032) (w 0x374c09b845f0682 0x1400182130dea 0x466c02b80e90016 0x3d5455d400380ae)) (q (w 0xc37a8dd305da 0x64021c21306c6 0x15e51980a8809b 0x2f5c17684e11361) (w 0x2a600c8003036e 0x194c21b84b31b7d 0x19a413d8a7b0d36 0x117c5fb80d30c46)))) (q (q (q (w 0x40cc6768739026e 0x13840db8bd70bce 0x84c00c800305da 0x1c245318afe81d3) (w 0x17944d58abb0672 0xc17684e10152 0x38e2084c2130032 0x49611288210632)) (q (w 0x6cc38a81b10686 0xb1477881b70e96 0x12fc47e8dbf054e 0xad434d80ab19ae) (w 0x4240698b430792 0x2aec39c80a91ce2 0xbb409b845f0426 0x49e001804d0032))) (q (q (w 0x230c0a18f0915a9 0x12040558853024e 0x2d0c15a889f0d36 0x39c408480d30742) (w 0x4dc49789ab0152 0x7142708abb0e72 0x13400c82ed0792 0x75a054c2130006)) (q (w 0x226c0a181098afa 0x49e4ca88bf109e 0x232442c81091149 0x24aa084c9d31602) (w 0x2ac08486f1024e 0xe845a182b50d36 0xf2455d8739026e 0x13400c82ed09c2)))))) (q (q (q (q (q (w 0x42600180a90426 0x14d41ee81751649 0x4ac10b80ab0d36 0xce41a186230e12) (w 0x6dc1d984471e42 0xf2455d84e10e72 0x84c026801905da 0x34a055c1090006)) (q (w 0x2ac673839d1236 0x2aec09b845f1de2 0x2ae08480030032 0x1fb43bd8df72059) (w 0x2f5c6768b130b76 0x142c09584490522 0xce41a1870901fe 0x2bf45dd8447073a))) (q (q (w 0x374c08480ab058e 0x2aec0db87390dea 0xbb41e481c509c2 0x84c001804d0032) (w 0x2c9434d40a98152 0x14d41ee84c50c86 0x3c8419c86230e12 0x117c1638b431776)) (q (w 0x6dc37a8dd3026e 0x2ccc0fc81fd1576 0xbb41e480a903e6 0x84c39c804d0032) (w 0x23f409240ab8006 0x1a6c66b8dbf097e 0x111c06980e9056a 0x6c40478343068a)))) (q (q (q (w 0x2ccc0558ef10366 0xf2405481fd03e6 0x64176874b1576 0x4dc22f81b7009a) (w 0x13610980030e72 0x1a6c2e9861516e1 0x111c18e80d3056a 0x2aec02686f51ba6)) (q (w 0xc17683c90086 0x4641a140438426 0x246c04f800b0086 0xbb431c83c90402) (w 0x1c3c001813708be 0x10e1098ef1009a 0xa054d1130005 0x10c6c340ab9f8e))) (q (q (w 0x2ac1e182a70006 0x374c17983de81d3 0x84c00187390dea 0xecc07480188213) (w 0x1ce4198820d0212 0x13405480ab0786 0x1a72084c2130006 0x2a4001870d0ba6)) (q (w 0x49610980ab009a 0x174c00586430521 0xb1c3848b751f0e 0x9d406980430672) (w 0xc09286251a6e 0xf0c02680a90402 0xd0c1a080250156 0x3032021c2130212))))) (q (q (q (q (w 0x15c021823301d2 0x1ce405583c30212 0x30a2001c2130006 0x280a021caa106c2) (w 0x290c4d589770eda 0x13600186f11cfa 0x1c540248057945a 0x179435c83190452)) (q (w 0xc50982dd1cd6 0x28cc11d86f50d06 0x1c0c2858481054e 0x1a6c3a585c70d32) (w 0x3b6a054c2b5055a 0x13a426286bb00fe 0x1d2c2e3846f0152 0x1a6438180730d36))) (q (q (w 0x1ef2054c2b5055a 0x85442940ab8de2 0x1242f2805681a7 0x12bc5b240578006) (w 0x2ac6c0871500ae 0x1bd434180030092 0xb141268a330476 0x12041538d8700e6)) (q (w 0x142c15a82ad0d36 0x15c0498aae80af 0x179446f833f0632 0x28cc05487190e36) (w 0x361c162824d0d32 0xab415a8019054e 0x322c16e809e80af 0x93438486cd1b72)))) (q (q (q (w 0x1bc400089348153 0xc024871b01d3 0x1ddc58d89768213 0x6ac378804d09fe) (w 0x39c1a180ff0ada 0x4243a585b30aba 0x28b42f288fd0092 0x29ec02c83e316e2)) (q (w 0x2a46c087150fc2 0x15c38486cd2046 0x8ec37a86830006 0x1cc1628cd71466) (w 0x1a6c24082a71b0e 0xab415a80190086 0x8ac6718b988087 0x1c7458e83431f22))) (q (q (w 0x9340218bc5062e 0x6415682a7058a 0x10c5198e688087 0x2c7fb825e8087) (w 0x40c42b38878809b 0x15e2df85bd0a2a 0x2a681290f910f5 0x22ca073c0031171)) (q (w 0x3b9432a41099b1e 0x9ec53d82e30d36 0x2e9429f41258cd2 0x4de3408c48824f) (w 0x5d659f8f9b058d 0x38c434d8f0d0d2d 0x68a0c7cde90cce 0x5e60be8179009e))))))) (q (q (q (q (q (q (w 0x24f20d8c2b30339 0x383a0dbc86f06a2 0x75e1cc8d970562 0x7ce6cd82691b5d) (w 0x212443184e510a1 0x139445c41f9908e 0x7f646088b711a6 0x22f44b7814f1251)) (q (w 0x8160a78f408403 0x193a104ca770031 0x84e3a4845b08a2 0x8567e090c30351) (w 0x369210bcb3902f9 0xd120bac74902ea 0x1540be421f84c2 0x364c13c82ca82fb))) (q (q (w 0x276c20e8dc684ab 0x260446989a5127e 0x26b4069892e84b7 0x27a069c8c312e2) (w 0x269212fc0070016 0xad445942759d3e 0xace55e906b1852 0x3ffa15fd1c112a9)) (q (w 0x114421b42d38e92 0xb6615b804f1cd6 0x30a2175c1c52189 0x7e2176d06b056a) (w 0x620fcc85310ba 0x47c0d342f1824a 0x2b1400c411f8776 0xbe6170900485e7)))) (q (q (q (w 0xbfe46682db107d 0x7f60fe83099172 0x345a121c2e70485 0x9a475a431d8482) (w 0xc7e12087bb0682 0xcae34d82690d2d 0x2602196c0ff1719 0x3b1473c432f8ace)) (q (w 0x214a198c2330bca 0x24fa1a9cfcf1946 0xd8657488930712 0x6721b2c6d31d0d) (w 0xcbc4b7417982f2 0xdae1748966865f 0x19ea1c5cad30595 0xa1c1c5439d83e2))) (q (q (w 0x3e7c127810d1b82 0x17dc32b43a19b8a 0x3c4446e43a38c9e 0x16c422f8ef5155a) (w 0xf0e66385dc8783 0xf164a686f11289 0x28b40e281af0781 0x252442481e3112a)) (q (w 0x2e6c50f8db8835f 0x13c44f68ae08783 0x126001804887bf 0x227c4a481e110a5) (w 0x123449c41e19c8a 0x178c60783a287c3 0x71474b8a2c87cf 0xfb6174879087d7))))) (q (q (q (q (w 0x38e07280e31489 0x1b4c6c7915b0d75 0x3c5d988f081cb 0x3445980091ec6) (w 0xa1c2aa40e581ca 0x22341bd91a887e7 0x20441478f5c880b 0xe6c7bc8a0a851f)) (q (w 0x111617487ba8847 0x111e17082e71c21 0x70e83c84b70385 0x40a4125844f0ff1) (w 0xee2228c5a91a22 0x20cc3d48b0f0b46 0x3af446843b9906e 0x214017843888bb))) (q (q (w 0x118e7928018810b 0x132409e8317180d 0x318c3af8a73116e 0x223420e865b0712) (w 0x1e0c6ab88c111a6 0x22e42b088c716ce 0x11de7d482590006 0x7148c084512321)) (q (w 0x234c44682a30032 0x2d9c3c18d571182 0x22e423b88bd04b2 0x22fc73e8a990006) (w 0x1c3212cc8cd118e 0x231c12c861907be 0xf7e73e8a991cce 0x3aba23bc6f10035)))) (q (q (q (w 0xc0411c8e69049e 0x1c442eb8d97016e 0xac43a187490baa 0x12268c48f2f055a) (w 0x165c2c9823b1169 0xab41588e890912 0x1b2c7b944898e1a 0x12fe5508922893f)) (q (w 0x17f4307802d21d1 0x1d843e2902f014e 0xb616d8491161e 0xb4a053c4bf1491) (w 0x3f409d80d901e2 0x169c2e080a6897f 0x9bc6658654814f 0xd741838419119e))) (q (q (w 0x150426484cd22b2 0x330c0a4837b080a 0x158444688b71172 0xb4a202ca691412) (w 0x1fc00c44c39ad2 0x27043778988899b 0x2162272c783140a 0x213c37884410dfa)) (q (w 0x10143d08dce89eb 0x101645c888d116e 0x4ec07e8337097d 0x12fe3a484c2866f) (w 0x3c426c86bb1ee5 0x4ec07e833b01b2 0x17142c985a70e92 0xcdc024859b0b82)))))) (q (q (q (q (q (w 0x17042e285930b4e 0x24e206cc59b0b56 0x1ddc5db802d1ab6 0x224a078c83900ee) (w 0x1e0a07ec1451f92 0x228c3c143379296 0x28143c144c38b36 0x24cc3c1453f9ee6)) (q (w 0x14fe29f80488a83 0x105401b80f1108d 0x22dc4928541028a 0x16a449988931252) (w 0x164c2cd85610b4e 0x29c2d585c10b86 0xd2c6c640f181b2 0x23e40b787b7069e))) (q (q (w 0x22a44dd88f713be 0xb340b788a68697 0x106c1a5869d147e 0x1e841e784cb1872) (w 0x35f40938acd005a 0x1dc3b9877713e6 0x158427a83fd1072 0x29c7e485c10b86)) (q (w 0xdc20a859b0b56 0x32247b9402d81b2 0xb3439b8dcf0f42 0x21341bd869d0d2e) (w 0x1d24016889906ae 0x170c2cd85610b52 0x36401b8415014e 0xb3401e82fe805b)))) (q (q (q (w 0x1c34016883f080a 0xec20a80370066 0x166c2d485ab0e92 0x12406c80a70b82) (w 0x1602016c53f01e2 0xb419b84150e1a 0xb602480d90b82 0xf7c19b81cb0985)) (q (w 0xde2cd81c9006e 0xf6118822f17b5 0xcc01e891917b5 0xb427283db0076) (w 0x169c2cd80d9006e 0xf45cd87490b56 0xb42cd85a70e92 0xec1ed85ab006e))) (q (q (w 0xce06c84e50066 0x8e41ca8f6505a5 0x2ea47098176807b 0x10542e0870d1eba) (w 0xf45ed827d0732 0xec2d387490016 0xb427283db0b36 0xcc2d580d9006e)) (q (w 0x3f4496402d8006 0x3dcc02440339ace 0x12246a28176806f 0xe6451e8e690b3e) (w 0x1d2401b8f7311ce 0x169c2e085c30b52 0xec4eb8a3c8077 0x1d416c82b88077))))) (q (q (q (q (w 0x19b46e58c4b04fe 0xf61cc85a70b52 0x234203ac5ab061d 0x16ac2e080751542) (w 0xc5c1b740758076 0x34ca053c03b0732 0x3661cc85231022 0x179406c861f15a1)) (q (w 0xf43c185c1014e 0x28142d387491eee 0x19cc70d403d8076 0x28143a48f770b86) (w 0x2762053c5a70076 0x292480f8a97173a 0x1e0a06cc0490dd6 0x2b445e985e50c3e))) (q (q (w 0x1584053835701b2 0xc8c885c10b26 0xf401d8a05005a 0x16ac2d3859b00ea) (w 0x2d848e7844c814f 0x166c01e8003162a 0x169c5028f770cda 0x29c01d85a90e92)) (q (w 0xf472789f0807b 0x29c33683c30bc6 0x17042e285c30b52 0xec50287491eee) (w 0x3641ab403d8b4e 0x164c2b086270b4e 0xb400191910b2e 0x1d401e803b140a)))) (q (q (q (w 0x2dda016c5ab0b36 0x3f9412484d901c2 0xb43a4881f0bca 0xf455085a70b26) (w 0xd1a03ac5c10076 0xc5c14784bf0482 0x16ac01680750e76 0x2a84119859b0b4e)) (q (w 0xb62e0803b007a 0x27c40168dcb0075 0xb62e0803b1542 0xee01685c11d9d) (w 0x1aec26c80e10f25 0xc44369881f0bca 0x1d242c985a7005a 0x372c02289f0807b))) (q (q (w 0xec01685c1007a 0x27a40618db8805b 0xa5422483070442 0x202c48e83bd2352) (w 0x270c4d188ad06f6 0x1dcc537875b036e 0x1245cb89f30f42 0xd341a491910066)) (q (w 0x26fc110403b86a2 0x46467180c31a16 0x112418389e90682 0x24741de91a9052a) (w 0x29bc3ad837b1016 0x2e5c4f987a10ee6 0x2f44315403d8092 0x2d9429582650c06)))))))) (q (q (q (q (q (w 0x2f4c1d58ae30b8e 0xbb48358aa10faa 0x29f42d3893b00eb 0x29e65b8749005a) (w 0x29c01e80751155 0xcc3a4802d14fa 0x32dc1a683492322 0xf62d585a70076)) (q (w 0x24741d58da1186d 0xdec176906b1542 0x29c01e889d1342 0x1d6c01687490076) (w 0x169c0198049172e 0x24f201dc5ab2322 0x41ac37588ad0536 0xec1dd837515d6))) (q (q (w 0x2e5c4f987a1005a 0x46442d380330092 0xee02486ef0b56 0x2b8a01ec6ef0091) (w 0x1d684f8f890d0a 0x255484d906b05da 0x29e37886eb129a 0x29f401d803d12a6)) (q (w 0xee0248749005a 0x155c03ad01d00e9 0x1bac444906b05da 0x3dcc024874914fa) (w 0xee024802d0076 0x27c206cc52f18f1 0xbb415382b5157e 0x178c4f840f18756)))) (q (q (q (w 0x3c43698f89202e 0x3c601b803b005a 0xeac5b082a70411 0x24445cd84d881fb) (w 0x25d42d3803b01fa 0x27c207ec0f1006e 0x25d407e85e517a6 0x3c601b85a701e2)) (q (w 0x72407ece5d123d 0x5de1bd85d0824f 0x6de54b80a713e2 0x8544f987a12122) (w 0x29f42d38677024e 0x1d0c01d85ab0092 0x3c43a086d120d6 0x82601b8749005a))) (q (q (w 0x1d240168a7d036d 0x27cc3d090910092 0x3c42d3906b042a 0x3020dbc037005a) (w 0xd422d8221953e 0x7140e481270962 0x169c1048f77036e 0x1d0c01d85ab14fa)) (q (w 0x3c43a086d10da6 0x49e01b8749005a 0x110410882e70179 0x1dc835845508b6) (w 0x49c03983570032 0x1d2401680f10e86 0x11020dbc03b006e 0x41ac53e81b701fa))))) (q (q (q (q (w 0x1b44093835700ee 0x1d2401680f10e82 0x472a01dc03b006e 0x1d247bb85f70562) (w 0x1b4c093803b036f 0x169c07887430e82 0xdc3a4802d14fa 0x1d043388c768077)) (q (w 0x8d411983ab0e86 0xdc3a4802d14fa 0x387c2f240f18076 0x19cc7bb810919ba) (w 0x1d240168a7d0cca 0x3c401d80370b4e 0x31345b0905281e3 0xec07887431682))) (q (q (w 0x1d240168a7d006e 0x41ac17680748077 0x3c67338e7d1532 0xb43a48a7d0076) (w 0x29f4078403b8b56 0x49e2d5802d0e92 0xea104c6f10091 0xcec0ce403b8006)) (q (w 0x33cc80c83a70e82 0x2144039820b1772 0x74465181ab0032 0x8040a78003128e) (w 0x169c2d48749027a 0x80601d85ab005a 0xcec0bc8f970339 0x3852118c3a70e82)))) (q (q (w 0x29f408482310006 0x9f65dc80188463 0x353213fc0731092 0xc13f8231036e) (w 0x2e5c0d68cb1038a 0x169c0828201121a 0xd942d5804914fa 0xb401d8749006e)) (q (w 0x3fb449041b7824e 0x24842ef81f28403 0x2764148841d0c6a 0x92466884a50892) (w 0x29244f882011eee 0x1d0483586592102 0x1d241b28a7d0e86 0xf9c0490dd6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,76170813119867130424549408),(1,193),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,239478555724302879372056982676053456799775627191435274),(11,2535548817783202240660741470543901),(12,174),(13,704545),(16,133603213303943),(22,139103322235101),(24,761196308224704647),(25,8043618172539943247899),(27,1982650),(28,954875282531164297),(29,1139534415749660828),(30,1523827),(33,136905372442797),(34,139104932790453),(35,26296239735153108550098962),(36,1523798),(37,16711999675),(38,5050916747324758651709530873880710),(43,871585958027008451779867836448),(49,1121528813869990040),(55,111225787599529900205940815),(58,5132066197314203700929653787541676),(60,14955417426364607916704153666395979791),(65,788217356501590161),(66,435807790716356108556700885127),(69,1982578),(75,1040445877024710791),(78,9335178538107838890165),(81,1121529911972421813),(83,626471110534663729108944085056),(84,8264852999535111446559),(85,1035908187906162775),(87,37782879903088132489469969),(89,7711639835105849180297),(98,10552217703737335218207),(99,708186330525489717430808944659),(101,9335178538109247930398),(102,9298280532064926589067),(103,6368958896100940945220405467365416),(104,16308936854),(105,38884462676264130927647717288361721888),(107,8117414157133615882380),(108,1121528813870391449),(113,9335178538109382123667),(114,42041906570806653380146518273071349928),(115,10603724830),(116,76170813119882528352296992),(117,136125575894832257351907518491613175422997),(118,1121528814205984944),(120,76472970810346582521921566),(126,68917073743775512201994385),(128,66498631664601462463430801),(129,1121528812595183789),(131,932341340871843987),(132,76473782489603823409397928),(135,8892357587953001930905),(141,1058459723630895255),(143,6491079201772003606569015998365721),(144,4612122915974116999197),(145,1026944423991386257),(146,75566756115023624448368813),(147,1139534415749660702),(150,309519165923789306921090285597),(151,9298276025712023183453),(152,14966857915),(155,5111786262684083801497927237075116),(163,139103993340111),(170,8670811983992216232071),(176,120407060603014),(178,542274563103812559742776262790),(183,19647221500728248306376718),(186,5111761502371808764470017131929770),(187,11806956574426123206685),(188,4462669911486872350414054800654482),(189,1026944424327389391),(190,8043618172539877081231),(196,328071086316462575283677489251414158205100),(197,100953829121806994521063503),(198,1094498969231777973),(199,5071199159044657794869766148169908),(201,1058470169796796589),(202,9335174031210213638297),(215,8265073695707525283873),(216,5111711971772808855189187672096916),(218,37222805907832693445564009224830599200),(219,86447531168379807212199961),(225,75264044999740250368745617),(227,10551929455767118389273),(228,864778000343892001),(230,15436873824),(235,9335178522162705588397),(239,1035949969079476321),(240,1008911880117420065),(244,133604018970759),(249,4036779287069190672410935248051409684167631000),(251,1121528812594897041),(252,343044507239979073989135416893476788502544),(253,75263934305761714184126609),(254,343044507118220237439298888728319677956126),(258,104576031409769848825667615),(260,1523815),(263,16644456623),(265,1058470172212961421),(266,86446239720617418101612558),(267,619041052373502705214246051986),(271,11879653526),(272,7674606730970861240456),(273,194621209362531),(274,91819019944070),(275,94018043199622),(276,98416089710726),(277,124804368777350),(278,14905419600110310195234),(279,95117554827398),(287,16242262243),(289,96218610016391),(293,8412728729588269785233),(296,1040428282691068039),(298,8633913992245639692430),(300,8966198607443301482526),(301,41875428490876228158385511650449162254),(303,927828394523099279),(310,1085494515131949201),(312,76473450479738445022986409),(313,58034269075629479643529248),(314,9298212975317508284491),(318,11342585998),(320,71333523232276441975726225),(325,837765199746654346),(326,70730646949642642327437483),(328,1053944578930204810),(332,71032620132114319019442344),(333,11806208973589243486237),(334,1058448728716075162),(335,14020646961053199835196),(336,1121523865866739916),(337,58034269075629479643316253),(345,626472924476817994562544238760),(351,9150593972440189042721),(360,123616834470152191827386402),(363,133053390643369),(366,1085492868750647441),(373,106114483200033),(374,1139547611231649965),(376,9224457533572219781293),(377,15503589518),(379,10551803340134145040398),(380,1058442131310518411),(383,8855148803290908991518),(384,1080969475564880016),(385,136903694622889),(388,8855301933380122583070),(389,1035949973978701963),(394,58034269075629479643578400),(397,1094477525801844870),(398,133603213566121),(399,1121529913113174185),(400,999912928475046027),(404,5821276887632230846348690110758926),(405,132506990543017),(406,16308985879),(407,9298140911124588765262),(408,70730536107033769406750889),(425,708169407630230618701450911766),(427,131956496654414),(431,1860069661379649562),(432,1135009371148263485),(433,16711639206),(434,9335178534809303949469),(435,842271548354289815),(436,72846082666535204345479328),(437,8892357563211104788655),(440,708177871660773688811612012558),(441,1126002722589565075),(447,11812593799),(450,114859759342597481028821024),(451,1115127105272613118710286232465629873531076614),(453,7637758287067730985106),(455,11806956607411874693149),(462,999886538987937927),(463,12953395360),(464,8671010159968610623622),(465,9224430507025579278504),(466,12987052816778589241376),(471,1135012671898730652),(472,9335151509361906786461),(476,115154648939325402485588016),(480,99517547618442),(481,41543162098845213897417714585304678560),(482,15436611648),(483,9297870661063897899023),(489,127008761307271),(490,14794739153262386675778),(495,1013431425616298014),(496,8855274878243026100282),(499,619045284241137240859051901108),(500,8965964399368870273158),(501,8264929567876005888033),(502,1121528812326477993),(505,594282250333222840224126910603),(515,1044962122311278798),(516,8043645194137707954209),(518,16711819465),(520,435805674616520401644369838214),(527,999912930488664206),(528,827043686533867342118183862342),(529,139104529899677),(533,9224435015573210218635),(538,1053963823470985419),(540,53199119357155448965939336),(544,16644177936),(545,1504253408134668358),(546,16174669993),(547,6641625099887354978334),(548,86871620378763),(549,76473745663680669208248497),(550,995415378242396298),(551,1013431975439179921),(552,68917073685208373128274065),(558,136355213721630),(561,113809252540446),(565,1368199),(566,12987016787981636984849),(571,843809),(587,8966117539901095518355),(590,8412728726838752960665),(591,139104933027927),(592,5050874645272282973066992739827852),(593,579425459663898567308504809606),(595,1026937277300465809),(606,1067481219825541326),(607,552187150915266642607279931543),(610,1008923428546789520),(611,72543814259587258091184289),(614,9731956875),(615,7600770210677578539041),(616,623997344747949569275357003930),(623,127558852665479),(624,15503589551),(625,71334224208541891988955166),(627,9187573055923462873261),(633,37781108803955435071840278),(634,110511187427344),(636,465519862336850895076083253388),(642,70730573000521916825854124),(649,133606166454447),(654,623989184498667170528427737242),(655,127008761045097),(656,12322825909438941618190),(659,9335079445722031136913),(668,133606166454441),(669,34155991763780352463994912),(675,8486502187386772455563),(676,76473561169208987493032109),(683,126454038454296),(684,9150449837458353037343),(687,70730536269184798213693594),(699,123314123386407213708361757),(701,29319845736439718850330655),(704,136352327458880),(707,932341891634348167),(708,1139547611097399374),(709,1026942225773822109),(710,1139536064883155144),(719,1121528813870252205),(722,1135028616763613340),(732,9335137998015148269772),(742,12987016787981637378080),(744,1441278878714134560),(752,130307833077937),(754,15705358563),(755,16242229475),(756,136355079839911),(757,8191291231262410662027),(758,297137347494716231541116469282),(760,619026846056096045539689431174),(766,12322933991431280402446),(767,1040455772562382982),(770,9187564045425672847533),(771,136354543165518),(776,9224466535823672041650),(777,842259452384034902),(778,136905506881749),(779,13282196222757367775272),(781,1094478076094636166),(789,1080992019110232232),(790,1117020816129196200),(791,1117024664621220008),(793,15436562490),(799,1121529914053157045),(815,11812520078),(816,27505460743210812423012383),(817,11806208973589042167833),(826,84122774093910),(828,76171182140358783877128334),(829,999887088877969543),(830,1080994218401956012),(831,76171514199766513923891408),(832,1135039063399170220),(834,9187573050425635864743),(849,72543814246047864993816657),(850,96768433021074),(853,75566276427614066379538574),(865,11812552870),(866,37222846487516248237786056321920041104),(867,1121523315976560841),(868,13724918087124272185396),(874,1094498968560877749),(875,1384615),(879,9298140877039728304144),(880,1117027414004367540),(881,1135041812513849524),(882,1135043461982617780),(889,1837534626316075094),(892,1031447472856350753),(893,986402681496264843),(894,136904701452441),(895,133606166405295),(896,9335174029561080225960),(906,1085463729074856075),(914,102815814008966),(916,309520072839559989372977274906),(920,75869135098843875815719068),(922,1085495067505189009),(924,139104932995265),(930,1058448728715944075),(931,11409866894),(934,14351864145614343323654),(935,8486502186836680622214),(936,16616688732437931716369072554770653190),(937,14942159955973048975366),(939,15089887040847405711394),(940,309519165923712737481087778833),(941,3514655),(942,3547451),(945,126458870366295),(946,3547417),(948,7637758287066455728262),(949,3416349),(951,3547421),(952,126457662333006),(956,1121529912374952103),(957,3547423),(958,9335174031211019157681),(959,133056410632361),(960,14499591248083033849922),(962,1801505829297111126),(963,1099011914909606109),(965,16309248207),(966,11812593830),(967,1441249191900184608),(970,136901748400263),(971,1094503916161794222),(972,76171477315286115515252910),(973,13892706439),(975,80273610948675),(980,3547457),(981,3219811),(982,133603280773274),(983,1765477032278147158),(984,14647165200672710262850),(985,3219787),(986,14942313105852063088706),(987,15052993570294320398402),(988,58034269170230913495998497),(989,11812593833),(990,1035908187906162790),(991,84122774093854),(992,34156139261164601313984526),(994,3481935),(995,3514703),(997,76473745668181519654199519),(998,3383639),(999,3449175),(1001,1253511),(1002,139104933011688),(1003,1292583126337929242),(1005,3514715),(1012,34155991763778151360233489),(1013,1080944184179867760),(1015,71637267527380069558861966),(1016,1116972981198831736),(1018,932341341543014539),(1020,1026942225639629000),(1021,2974017),(1022,3416427),(1024,3481963),(1027,9224430495480707129514),(1029,26296350451642499535708185),(1031,119861331779739),(1032,133603280773259),(1033,3579064710499651502097),(1034,1058470171944280203),(1035,1121529913046417589),(1036,8633913992795529773222),(1038,932341340871843994),(1039,9224471048769685373140),(1040,1728659),(1042,11585118278274758623261),(1043,16913465468),(1044,127008761069703),(1047,3416445),(1048,16980533470),(1050,117570471193471488694116358),(1052,10551893412126692425745),(1057,126455515504777),(1058,136905574113449),(1069,8633724794875492786192),(1070,1080977169931051089),(1071,1058448728514699406),(1077,684627416971264024),(1087,810742502202212376),(1091,123616354638624696568184866),(1096,1359923),(1113,1026919683100868776),(1130,1022419930287661190),(1131,71633024244755130426712096),(1133,837749804301860922),(1134,864771402066083904),(1137,1139513522008613021),(1138,1004388484850630684),(1139,98967590600790),(1141,981864992377716826),(1143,1008886590141939808),(1146,16309272795),(1148,11806208973589243494429),(1152,136904768757913),(1154,1134987379708313724),(1155,1121520013012099225),(1159,111225787599529899735916561),(1162,1085496717980688557),(1163,76473745596118427655340192),(1166,1927623107913670682),(1167,68917073743773313178738833),(1210,9335147007963584798933),(1212,1004405533187612826),(1213,1950185636607000608),(1214,14698537147),(1224,8228180211410545270950),(1236,1080987069696835665),(1244,999886538987954321),(1246,1008911880251703329),(1250,8523413688831779922093),(1255,1040455772562473133),(1262,716157563036729368),(1265,1013428676904345745),(1266,12765709902292852555850),(1268,1458311),(1269,12322934001327489499206),(1271,8264843959346414444571),(1272,2031846),(1273,3383583),(1274,1058448728514478215),(1275,1634842402890383392),(1276,279798327561780294207553093649),(1277,10551947470165694996502),(1278,5801383230797183359292692140400662),(1280,1094503917638443206),(1281,12986944725439260139551),(1283,1089991520239968395),(1284,3383611),(1285,1094478076094685318),(1286,8855148803293056737310),(1287,37782879876059936313393181),(1288,74962256293719262832951494),(1290,86447051377357769156001904),(1291,1117027414004408500),(1292,1058448728514674830),(1293,1094504467595583690),(1294,11745280135),(1295,11745304711),(1296,8855301932278463569979),(1297,8412728728488221335697),(1298,1884281),(1300,1130537113307701449),(1301,8227950487142316875806),(1302,1008911880251637793),(1303,1013406134097330321),(1304,75566497644411818020651146),(1305,1121528813870096557),(1306,109962371203209),(1307,9224435015571264102539),(1308,1139548161054187691),(1310,2031858),(1312,127558852821167),(1314,9335178538109382574258),(1315,19647258394216945615552526),(1316,16644784218),(1318,1085491219751624864),(1319,1121530463808848073),(1320,999887088878043289),(1321,32040223802813787805122570),(1322,68917073752786560553124000),(1323,123314123386405015691821122),(1324,75566276283484033084809355),(1325,3514721),(1326,136905574195431),(1327,1094503917571096746),(1328,15503540366),(1330,616566985757479887894736347296),(1331,932341341542989959),(1332,3383643),(1334,11621863147636018077725),(1335,3416379),(1336,52896887902249042893193350),(1337,309519165923766794971609792538),(1338,16711876725),(1339,127005405601962),(1340,67705712620638843091812430),(1341,1085496714558021771),(1342,139105000005852),(1343,127558852591791),(1344,792729753295634571),(1345,1058448728581857422),(1346,127005539819670),(1347,2892119),(1348,1085466478122352670),(1349,16644833376),(1351,932341891634380959),(1352,14315123807345938333762),(1353,1085496717511073962),(1354,16779059359),(1355,16644522042),(1356,16644292638),(1357,8191142586633432547467),(1358,4746311655727807407251948566659086),(1359,11879653521),(1360,139104933011672),(1362,1121524965713928361),(1363,1004406083547447435),(1364,75566054922554048051929227),(1365,29319845722916825407553568),(1366,7084265876919165763648),(1368,1058448728581857446),(1371,113810125045910),(1372,16241918016),(1375,1094504467595583658),(1376,136904701575369),(1377,16779059407),(1379,3383631),(1380,34155733468823776722681870),(1382,3416411),(1383,9298280537558256320614),(1384,1139547611231748312),(1388,42041906585666467803073045938449318075),(1389,1094477525533679767),(1390,9224358427989453955211),(1391,2031845),(1393,12685058214),(1394,127005338452110),(1395,34156139261156903793066016),(1400,76171551124784806201295058),(1402,8670987641972487217325),(1404,9150670557827942449320),(1405,7084234306634415071249),(1408,8486340030308973068315),(1410,2040037),(1411,12550660243),(1412,12550611091),(1415,3481969),(1417,1135030266030686301),(1418,1126029113016426669),(1419,1080987070167130256),(1420,3383659),(1422,122608097247379),(1423,70730351783723065270190218),(1424,6494024117452704669832),(1427,3579078226246335963158),(1428,37781108803954885181751310),(1430,8191291231259122057351),(1431,9187519003930163273897),(1434,1085492868750647503),(1436,1126029114626760843),(1437,1058466322848465038),(1438,72846488503903778604712080),(1441,103915594293390),(1444,1121523314097250473),(1446,1121530462668038296),(1447,1085491220020134095),(1448,7637740263871517638790),(1449,8855491084563197567006),(1450,13577366650333239574576),(1451,136903694655654),(1452,7084252354570109820987),(1453,9224493566767822184658),(1454,1058442130840871051),(1455,8855301946026721869968),(1456,7084401006900703273116),(1457,1058442131310518414),(1458,1121521666642092236),(1459,1026944424931451080),(1461,5050914267817201515230301978230923),(1464,1085492869623087313),(1465,8191075032088930558091),(1466,1121530462735163553),(1467,133603213492374),(1468,1013431976446238880),(1469,133603213525146),(1470,76170628670473784838586524),(1471,1139548160517677269),(1474,11342651527),(1475,119310837670022),(1476,12987016787981636993041),(1477,134156727894203),(1478,16308986006),(1479,1126033512673812693),(1482,1000285777286411091199117246489),(1483,10551929440923711389721),(1484,133605831098555),(1485,12147957907),(1487,309504657042854804172140847118),(1488,127007620407462),(1489,1292566082363932698),(1491,76473745663678469447049394),(1494,13356005721448725102666),(1495,1121528813870252208),(1496,16107069552),(1497,1126033512673747122),(1498,1026944424662892697),(1500,96218610016398),(1501,1026919682631098536),(1502,1126034609567867050),(1503,29319698112917294823981078),(1506,16309272763),(1507,1139544862452711644),(1508,515043509127709532471063355532),(1509,999913480378343563),(1511,8191142586083274047633),(1512,626473226929692370600772370637),(1513,9335174031210079535316),(1514,29319698112943136233275424),(1515,16309379294),(1516,1126002722589589565),(1518,76473782561672416254722225),(1519,132506655146153),(1525,16309297371),(1526,139101174210713),(1528,9335061411529963667552),(1529,14020088505352482938909),(1530,8670969634171249090695),(1532,23879015370781403396653070),(1534,8191286724910715617415),(1536,9335119977016817238189),(1537,8265123242997524987979),(1540,113263121064102),(1541,1630343),(1543,136904701575337),(1544,136904701657257),(1548,1126036812349587637),(1549,8966176093294126809288),(1550,8043708269824413597895),(1551,1044962122311254216),(1553,1040455772629491847),(1554,1121530463808970968),(1555,9224435015573008933037),(1556,1139547611231781084),(1557,8671005664617535496397),(1559,1080992019110232231),(1560,9298276039463569678505),(1563,1126036812349456565),(1565,76171182131347190535807180),(1566,1508759207657734176),(1567,199027308986435),(1568,240186966941230169821418872849),(1569,15503401095),(1570,136905573965977),(1572,75566571647587286204924108),(1574,1139544312227045589),(1576,71032767724081858169102478),(1577,1080992019110371496),(1578,34156139337730741036646417),(1580,125356406571176),(1582,9224218816401005338781),(1583,66497229585940075653529739),(1584,8296213655892576140887563882840074),(1586,9187573055923462873301),(1587,9187573055923462799573),(1588,9298167939323516395550),(1589,106114483200145),(1591,127008761233583),(1592,999887088878035086),(1594,8191286701821508370577),(1596,136905372786904),(1597,4503239689706928515274841466798220),(1598,1094501165839007912),(1599,1013431975707648145),(1601,111611974123661),(1602,8458383848191200402402953375744026),(1603,282280554205720108030715330578),(1605,16308756627),(1606,128108608643250),(1607,1121530463137849522),(1608,8634008573885262413959),(1609,27808651527870649867649046),(1611,932332544577454225),(1612,76171292834334579537576138),(1613,1121528813870399654),(1614,76171551088751611135893706),(1616,15637749910),(1617,10551893412126692392977),(1619,417815),(1620,9150638968849547518027),(1621,4624941576783459198285937898668188),(1622,65289373677479522341093510),(1623,8966122042399063687306),(1626,13577366650333239771216),(1627,139104932864213),(1629,9187564043226314293448),(1632,544757697290793403921059741836),(1633,12765561280206010277917),(1634,13892837519),(1636,29319845722916825407553565),(1638,8412526041763293757582),(1639,900812295659192457),(1640,15503532182),(1641,14020088509751939129436),(1643,132506990485680),(1644,1085495067505336465),(1645,623996742166823858302160109778),(1647,76473745663678469782593736),(1648,75566534713553545852207242),(1649,116009685147786),(1650,1085496717980950733),(1653,5801155429879026014521381324292113),(1654,15772401883),(1655,1085495065290580110),(1658,981871590655615111),(1659,309514329630174497402702397472),(1661,127008761258150),(1663,13892706443),(1664,810742502202146832),(1665,1135043461982617789),(1666,73450951463264434129682638),(1667,29319845686869884500394006),(1668,1139543212648243401),(1669,9335174031209878143154),(1670,1558361475654434842),(1672,1013423729169260689),(1673,1103507265045233832),(1674,9298244509318174744777),(1675,16308986022),(1676,10588913033502559690766),(1678,981886983952621703),(1680,9224430507025914781835),(1681,37782916796570231252451357),(1682,9335178535360469369037),(1683,7084247865269100265536),(1684,15571149026),(1685,9224457533572756660429),(1686,534850549461091679044518412422),(1687,4464548965583463874585),(1689,8966122042399063761034),(1690,1121521666105114777),(1694,11806479192865622130720),(1695,123615100291544634567647238),(1696,11806479192865622065184),(1697,139104932921525),(1699,1139547609687875765),(1700,136903694917813),(1701,1135041812513849533),(1702,9335178530961013186717),(1703,1139539913106366621),(1704,16980467934),(1705,136905372663977),(1706,7969754636150751019153),(1707,1026944424931295389),(1712,75566534722573941461344395),(1713,119310837670039),(1714,5050916748228279694518374927654944),(1717,136905506881717),(1719,999913480378474635),(1720,9298244509318174679241),(1721,1288112508703596558),(1722,1116994972370542650),(1725,1126033512673779925),(1726,264946977058585738679398121486),(1727,71031845175179849388621963),(1728,1085463728873414795),(1729,1094503917571219669),(1730,72846377854976078946623630),(1731,1085463729074946190),(1732,8191286724913870004363),(1733,119861331779730),(1736,66498779342142890883367052),(1737,8633913992245169733770),(1738,9224371956933029609619),(1740,1085463728604979342),(1741,1044962122311000233),(1742,6678442016945168629896),(1744,119861331779735),(1745,29319845736440270149992480),(1746,71032730835103358228185226),(1747,8302034753246746378385),(1748,106115020095645),(1749,1121529913046163637),(1753,76472675473257231524511897),(1754,10551947455322220896270),(1756,9799024774),(1757,133605831172243),(1758,972870438983245974),(1759,8265082710607321956496),(1760,98416425255046),(1761,8633913992245169840270),(1762,15503581334),(1763,27506087995559712257204238),(1764,788210208669253766),(1766,8043645190835213647905),(1767,11806208973588706598929),(1770,136905574121561),(1771,594278926894230729243063615630),(1773,127008760782983),(1774,87421308977238),(1776,127004264513674),(1777,576949579732901759349121204358),(1780,1126029114627170474),(1783,7600896314770914394139),(1784,12987070831177165439005),(1785,9224457533572756381866),(1786,37782510941182860168790047),(1787,86446239720617418101612566),(1795,8191142586633432514695),(1796,73148683038287243408384145),(1797,8412526042313250930856),(1799,9224218816400871252141),(1800,810742502202261534),(1802,864790096045736000),(1803,97868280176775),(1804,58034896418080613427060769),(1806,8966135555948805505177),(1807,1892530),(1809,1040455772562309254),(1810,1094503917571063974),(1811,1094503917638443174),(1813,121510666330258),(1814,6862977020473640075402),(1815,1139539913509036205),(1817,5608458770086332391440),(1818,8264857502583775559738),(1819,8892375604000980631728),(1821,122609438769182),(1822,12322906976431257542726),(1823,122601586933790),(1824,788217355763310608),(1825,12986944725439192760337),(1827,71032730812578761746538634),(1828,1121515067424448672),(1829,623989790068521253647527706780),(1831,1139547611231781052),(1833,76473782561672416254722220),(1834,1013432525933666450),(1835,16644432022),(1836,6457072074813548388382),(1837,10604142622),(1838,1026944424327389329),(1839,96768768532615),(1840,1117024664621293736),(1842,1139514620849135674),(1844,1982694),(1846,9224457533572756398253),(1847,136354878177310),(1849,1103504516803109038),(1850,130303873360038),(1851,12987016787981905813536),(1854,15436333086),(1855,12765628834750780792858),(1857,71335294344913888814252206),(1861,1094503917571219657),(1863,1121523315976298665),(1864,123155503849561),(1865,1117015863091470423),(1866,9335178533706839466141),(1867,106114617516192),(1868,70428415436174596618125454),(1869,1080981022584717456),(1870,136354475475033),(1872,927825092632322126),(1873,16443154598),(1874,874062140669395314921765167178),(1875,1053965468308422745),(1876,13577312604387119996945),(1878,96768768655499),(1881,7121199905160819875870),(1883,5132068666241372136679530912972944),(1885,1058472916629209118),(1887,128104850071694),(1888,70730351783723065471516810),(1889,8191106557836413485191),(1891,75564800543955386132258950),(1892,1008911880251736097),(1893,67707852726712808970059920),(1894,123159866613912),(1896,9224385467181014687898),(1899,9298086833846011830353),(1900,7600761199081552486428),(1904,5111761502069282085085689812615227),(1909,1126029114828603598),(1911,1026919682966642856),(1912,1171591),(1913,309519165923789313519502458912),(1914,999887088878067859),(1916,133601804148883),(1917,73449327879534231757643840),(1919,1121530463741403286),(1920,7084252339176946802713),(1921,1121523864390131878),(1923,9150666051479267508390),(1927,122056529404051),(1929,8191142586633432572043),(1930,16309248159),(1932,1103480874954039442),(1933,96217938935946),(1934,788217356098846858),(1936,136904768463029),(1938,932341339932188702),(1940,128658095644851),(1941,16308936870),(1942,76171551088751611135492266),(1947,8671005664617468125323),(1948,8458383848191200402402401539301402),(1949,15033327712),(1955,13355924648408021327914),(1956,9298023757610624966720),(1958,1058442681200779430),(1959,128103306305670),(1960,9224385467731911721114),(1965,8892389116999019921579),(1966,133603280773290),(1969,124806650757288),(1970,1026923531391565992),(1971,1026919682631073959),(1976,106115489980585),(1977,1982551),(1979,75566829870474720150126760),(1980,16308985991),(1981,1026923530921771158),(1982,1026923530921762951),(1983,73450656261288018413158559),(1985,1040427732599791755),(1986,34155069282443883503075345),(1989,4746623651983399795855580090941575),(1990,75263934283211826116313222),(1991,708177872841491411418101317646),(1993,96218677174407),(1997,76171551088751611135533226),(1999,15503605935),(2001,1040455772562333830),(2005,1040418382992457758),(2006,12885844032),(2007,123708011577497),(2008,10551974491763392094230),(2009,1004423126850265222),(2010,87421308977176),(2011,1008893188419747873),(2012,11745435798),(2013,136353266982990),(2014,12148064403),(2015,1008905284121591904),(2022,837756402310529047),(2024,11946631306),(2025,1035926881885814886),(2027,1094503914685292717),(2028,138554573168781),(2030,114910240563337),(2031,16711983320),(2033,8486213926217247629345),(2034,134156727763131),(2035,96768768655519),(2036,1085463728873529489),(2037,12322888959833724805134),(2038,130307631472813),(2039,7637875395503328444557),(2042,11141324935),(2043,616563056342643159948204327046),(2044,123315045737123898500644930),(2045,102266662338675),(2046,74962256293718159898493070),(2049,8191142586633432547473),(2050,1058442681200550027),(2051,2535581004225145997741678519263246),(2052,932341891634380939),(2053,1040455772562309263),(2055,1080987066072694873),(2057,999886538987937931),(2058,711652310518341665),(2059,136905574064281),(2061,9187573052624927580329),(2062,1139547610426065065),(2064,623997044324487282614945054891),(2066,711654513232846881),(2068,1013428677307007121),(2069,8412728729584041926801),(2072,1134990677303369817),(2074,9224466535823671967890),(2079,1094503917571096749),(2080,4665414770292824302502204343287850),(2082,66498926925102680015872140),(2087,69823805015482679726301350),(2088,70730757467960454830981289),(2090,9298086840441269624910),(2092,68917073752787110309036239),(2093,12765583798204147130397),(2094,136351522848936),(2096,11584825526706189361181),(2097,75264044999739703767072925),(2099,75264524628598619127906464),(2100,106114214764689),(2101,1139547611231649980),(2103,122606217510990),(2105,1008893188151312417),(2108,75264044999740253589995677),(2109,1085497268072161446),(2110,9335178534809304211644),(2112,16644685902),(2113,15436824666),(2114,138553901154391),(2115,16913318012),(2116,8966176092742692946054),(2118,999886538988011673),(2119,8486186877131357364311),(2120,16644276252),(2122,16644964464),(2124,601708681643106455508897849408),(2127,76473745663674068514472104),(2128,76473745663672971955609752),(2130,9298140900131283918875),(2131,132502896582795),(2137,1139543210835968173),(2141,9335174031211019157671),(2143,1103514962096447634),(2151,127008761061545),(2152,75566534713553543167557766),(2153,15705358442),(2156,76169927396920719559073873),(2159,16108011632),(2160,15436316700),(2161,837753100084912186),(2162,702645111263797276),(2163,5756068766866727477337),(2170,113810192195719),(2175,623997346519062210572633743530),(2176,8523422696030631985320),(2177,1053925883809448025),(2178,8486484144393913065499),(2179,102816350814342),(2180,9150666051479267565736),(2181,806231204919697542),(2183,1892528),(2188,708171222568765808353030750240),(2189,12987070831177367224352),(2196,5801279234161443803774831741747232),(2198,981871590654828571),(2201,76171551088751605766504582),(2204,1008911879848984609),(2207,62871558931738411075223692),(2208,8670969634721743102099),(2211,56825306493165181198278796),(2212,8486367051903113371681),(2216,1126002723126460555),(2217,76473782552654218662404242),(2218,1126033512673271955),(2219,1008889889078911009),(2224,4462655056206179551408873255616652),(2228,309519165923708233881460408337),(2229,702645114417717281),(2230,80273879416966),(2233,9224430507026049245386),(2234,11812552846),(2235,999887088878067851),(2236,1053944578527314058),(2237,5756032712776511356943),(2238,11812520075),(2240,711654512695713825),(2243,27808651527885493341773846),(2244,16174686381),(2245,16174686353),(2246,10671497359),(2248,864778000343957537),(2249,702645109115854879),(2251,9187573055923462799541),(2253,1892519),(2254,1892502),(2255,8855419053355559501905),(2256,109412398870107956041179215),(2257,1085494515534536846),(2258,15571148998),(2259,8855364983771751915550),(2261,9298023790048297885727),(2264,7342856270845887489854323978526750),(2265,549693438037000790127145959448),(2266,9298240005718076661856),(2267,68916999808162835058630795),(2269,837764649587949703),(2273,136904701427881),(2278,5071218968503138000183423285952680),(2286,66496823744058005491163275),(2288,10588994084000791724064),(2289,309512515282083774287235506190),(2291,1892401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53c124889106b5 0x1792100ca4913e2 0x1f5440f86210f96 0x3ddc10086cb196e) (w 0x1ff40f983750752 0x16a40db877314de 0xec09383650b56 0xb43a48a7d006e)) (q (w 0xbb484f41278b4e 0x49c4408889203a 0x12453e86f10dd6 0xdc016874906ca) (w 0x313413841278076 0x17842ee41b78cca 0xbb403a893483e7 0x29f47b986f120d6))) (q (q (w 0x49c0248749005a 0x2fb403ac127152e 0xd400741278076 0x37415b80710266) (w 0x5e40ce81a30016 0x1b8450b83dd01ea 0x3adc03680fc8403 0x1d240168a7d0346)) (q (w 0x8c601d8075040e 0xaac0cf80d70d49 0x1d410382b1056e 0x1d2401687430076) (w 0x141409481f284e3 0x3ddc75b80191f72 0x1d0c3a0820104e2 0x29f401d8075040e)))) (q (q (q (w 0x16ac2d3802d0e92 0x1c4028865683e7 0x9fe10b819f1906 0x1ab4147c6d70681) (w 0x3bc0f9866b04fe 0x8041388f771d6e 0x1d410387430e82 0xb43a48a7d0076)) (q (w 0x5f2077c5ab0b4e 0x116c05d819f01ae 0x3bc01a80fd08aa 0x80436882711eee) (w 0x29f42d387430e82 0x81c2d58749005a 0x88206bc03b00ea 0xec103806d0962))) (q (q (w 0x4ea036c075006a 0x1b407e8bb501ea 0x81c0168a7d006a 0x1b63a4803b00ea) (w 0x3be7c280ff19a1 0x3bc4a340fd924a 0x29c0ea89f881df 0x12407e80ef029e)) (q (w 0x27c407890950882 0xb453e85a706ae 0x3be09385ab0e92 0x177419586711769) (w 0x81c3a4802d14fa 0x62078c03b00ea 0x1a4c4f884070312 0x12bc62681b70d1e))))) (q (q (q (q (w 0x1b407780f116e2 0x29f42d385a91eee 0xea41ba8749005a 0x1247b9803b01ae) (w 0x1d0436e823080db 0x1d2411c83a701e6 0xee01d8075005a 0x1b42978aa1006d)) (q (w 0xdb201bc0750076 0x32ac0848bbb1cca 0xee1aa874914fa 0x1c34036c6211cd1) (w 0xdc6a3803b1542 0x1d62d585a7005a 0x1f543e58ad90bc9 0x29f42d386cb17a6))) (q (q (w 0x35e01b8749005a 0x8fa077c5251cd2 0x3bc60f8b650cd6 0x1d240168a7d0b52) (w 0x149406b806d0a56 0x10ac011809e81df 0x9141658e091692 0x2d9411f8019050a)) (q (w 0x39a4036852b183e 0xb453e85a901de 0x35c2d580370e92 0xec03a85a70a4a) (w 0xb42d385ab1a8e 0x1b651e8023806e 0x27c203ac4450031 0x29c4a240d797be)))) (q (q (q (w 0x5141af87a0814f 0x29240e585d119a2 0x3be54c909113e2 0x3ba078c1e907ed) (w 0xec1cd83750046 0x16ac01b85a7072a 0x1d2453e80a7005a 0xdc1c8802d00da)) (q (w 0x23340e588a88047 0xc5c25f83428077 0x3be2488ea8814f 0x1b40118423014d) (w 0x8e01b85a70b56 0x1d2401681d7006d 0x3544011c0190046 0x234428c8866805b))) (q (q (w 0x28f41b18048806f 0x133c4a1406d9ee6 0x69c07f8e56814f 0x64456893d0286) (w 0x3241918c8681fb 0x60c1dd83bd052e 0x3263b787a9030a 0x7740f090171075)) (q (w 0x21240bf88550192 0x1cb436086a10882 0x29a43ae882d104a 0x283c0a48e7f0fba) (w 0xc42483890ae6 0x3b422a8bae8213 0x25240b7892e81db 0x4552093c89f1186)))))) (q (q (q (q (q (w 0x27c20bec5e30e32 0x328478341839bc2 0x94c30680271c4e 0x1c642f18b390fe2) (w 0x6164f88a3d02fa 0x1b544598e6d0031 0x33941f184d31766 0x60c10b818501ae)) (q (w 0x94c67d860d03d2 0x1c6459c817d0fe2 0x2b7c51e89f10bc6 0x1c442ce907c81af) (w 0x60e672818e82fb 0x219443d81e510e1 0x6260ee889e830b 0xa720c7c2c10031))) (q (q (w 0x318452b41b78636 0x2a845b28b4c83af 0x2bea0cac6cb032a 0x7a64a58849021e) (w 0x75441d8857021d 0xf8a087c1e903a2 0xaa0f4cd831d16 0x43d404b8c430166)) (q (w 0xc22f8aad022e 0xaa04bc3f504a6 0x2ce1fa82530f36 0x145472f82cd0fd1) (w 0x183c2d489490032 0x21c426f861912a2 0x253437589551886 0x10ea0f9c0030de2)))) (q (q (q (w 0x7cc23f841f11ea 0x1040e780b3003e 0x94c7128c4310e2 0x137c310861f07ea) (w 0x1bac4aa86f1129a 0x364a020c0031092 0x10404380190a26 0x187c31080971172)) (q (w 0x94c1fa84df1c4a 0x2ae43788955129a 0xc46e89450dd6 0xd045a691528083) (w 0x43d44de409786c6 0x150a059c003038a 0x2644fa41f3829e 0x103c7c542018032))) (q (q (w 0x28b2110c00507ae 0x8c600181c521ea 0x3d948c485870031 0x11ac5828795068e) (w 0x9fc012836284ff 0xb2413b8304804b 0xc04c824d14ce 0x963ca80250032)) (q (w 0x27c41e98f79047d 0x2342012c201004a 0x18ba100c88903a2 0x137c4f842218442) (w 0x5545dc8d990442 0x21c4be8019049a 0x9341b14025804a 0x22012c0250032))))) (q (q (q (q (w 0x140128e2d160a 0x6d20aac099049a 0x88658983611556 0x1241b086f12081) (w 0x320c7f7807084ff 0xeb468e827f09f2 0x302c3ea821b1676 0xb5c5dc84df1e36)) (q (w 0x104001815504d2 0x946c98e2d000e 0xb24533826f000a 0x1c1a038c099049a) (w 0x9340388341066a 0x2dc058819882ab 0x2d5c1e98c528163 0xc1405884790c96))) (q (q (w 0x2641648a670006 0xccc6058ae3046a 0x1b1213fc24d0682 0xc13f8d99169a) (w 0xccc19a8ae31c5a 0x302c59d8d1d0682 0x3c6c04c824d1b26 0x94002800700e2)) (q (w 0x438c279886684ff 0x6d481890e50a2a 0x55413f83610442 0xb2416680490082) (w 0x3fc0038f1b0166 0x2cec1a08307068a 0x9340128d931816 0x25a020c099000a)))) (q (q (q (w 0xc4419a80410e26 0x364c00380710682 0x1412680250132 0x10600c824d1fea) (w 0x2ff2038c0e90091 0x2b0c50e8d930c9a 0x1404c824d14ce 0x25e01280190b52)) (q (w 0x102074c01f1659 0x13c40804041812e 0x2ec25380f50266 0x25e21c806b055a) (w 0xac07a83f10a65 0x2412380311aaa 0x3b2437c8d9d012e 0x8c4043802f21ea))) (q (q (w 0x44c0208003038a 0xc60028c908057 0xac05940878032 0x25e2d68bf48057) (w 0x62059c3170c21 0x62080c55b0642 0x348400c41559b12 0x231c0e588a2836b)) (q (w 0x23400c42219296 0x3b2409181c88463 0x2952091c2212322 0x149a123c5a7089e) (w 0x405c848427f8046 0x7141258e4b09ee 0x46048c8822104fe 0x6214ac3b71d92))))))) (q (q (q (q (q (q (w 0x226445181c508a2 0xedc76491932302 0x23c00c4297911a 0xad611a8b5e854f) (w 0x3cb215bd0ff0ca1 0x12742eb41938326 0x3d8c64d42c18bb2 0xfb400c42d39ece)) (q (w 0x2144084883c85b3 0xc3e84789aa8213 0x364a141c28315c9 0x3bd218dc22b012a) (w 0x6fa191c1f50b56 0x368a195c1f50b56 0x7fc80143378a2a 0xd3e18890348697))) (q (q (w 0x1d421afcae513e1 0xa140c9436f8cc6 0x29945b341938e42 0xe462d390670b06) (w 0x2ef21b4c3690bb1 0x41421cac2850e42 0x1d2404e43a78466 0xb1c2398656813b)) (q (w 0x186420343ab8e92 0x4446e243db8b3e 0x1d3c02f8ec087e3 0x186481043f587f2) (w 0x10161278eac87fb 0x105613482610c15 0x349a20dc6cd1cb9 0xc55c442380aa)))) (q (q (q (w 0x38541588abe8857 0xc4427082691dde 0x93c001894b1c4e 0xc484842b1f3e) (w 0x10ee0e78ca28563 0x3e7a227c5811289 0x26404988dd0632 0x114621580031212)) (q (w 0x251222ac0031df5 0xc227445b8dd6 0x1384188836a88d7 0x24244a5836b9f3e) (w 0x3d42244c0030856 0x28b44ab89470b0a 0x6b46518b55029e 0x1f24563877b101a))) (q (q (w 0x253c867818b0d66 0x250c24888b90562 0x12244a891e71f3e 0xaf46e2842301fe) (w 0x16468b892509c2 0x115412f8ef11b72 0x2124228824f0856 0x1d2a0c5c0031212)) (q (w 0x6b6156871104e2 0x42644a3871b1da1 0x196c59487c1112a 0x25444a781ad12ae) (w 0x13fc4a241ad924a 0x1f143f185fd08da 0x28b4651877713e6 0x62c70a81ad1292))))) (q (q (q (q (w 0xc4407f842300b2 0x3bc46dc91e7060e 0x3e7c6e284e11a2e 0x97c24489510922) (w 0x11444a184551172 0x10ac1588909049e 0x113a0c5c0031092 0x6b622f8d630e16)) (q (w 0x142c12fc65b18a9 0x25543ea870b12ae 0x21244a481af0dd6 0x250c4a28ac30006) (w 0x3e7c35986ad035a 0x433c10f826914fe 0xac44a78951060a 0xb3457282a50856))) (q (q (w 0x2424127818b0592 0xc22d41ad8006 0x385431f844e835f 0x2b9415281ad05d2) (w 0x10ac127818b0592 0xc120c5c0031212 0x6b60018e150c7e 0x25540d6831f219d)) (q (w 0x2b94152842b035e 0x93c0c580730592 0x38520c5c0031212 0x242417082e70dfe) (w 0x13840c5842b0006 0x22a0c5c0031212 0xc1c7cf41ad91ea 0x9c62cd85d6835f)))) (q (q (q (w 0x6215ec24f06c5 0x1bdc34442838506 0xee43d2872b161e 0x3614624431f877a) (w 0x3d6c60f43b9897a 0xe4c76343b98772 0x55c0dd83b90522 0x944122886b10fe)) (q (w 0x12cc2d885af0e92 0x12e451a8b210872 0x3fa417780891b32 0xedc0e281850aae) (w 0x455c43d901510ee 0x2fc00e8f4e84a3 0xbbc6cc82510d3a 0x40548ab8089038a))) (q (q (w 0x4540dd425190f6 0x74032886b02ae 0x61416480bf017a 0x455c04483b7038a) (w 0x155a00ec87b202a 0xaec044887715ca 0x7443d901522ae 0x21ec78d90148523)) (q (w 0x22a1dcc007000a 0x55c11344239c4a 0x1bac444443982b2 0x2b8c02884a1089f) (w 0x10e40dd8fb5022a 0x21fc14882cb0772 0x61400e82e105ce 0x22443b81c5076e)))))) (q (q (q (q (q (w 0x7643d901522ae 0xcec2298e530b41 0x2b8c058819f01f2 0x1942d7874916ba) (w 0x2c412785568163 0x1945dc841110fe 0x21dc1db818510d6 0x714538801d04a2)) (q (w 0x40540dc91570112 0x21ec80a811510f6 0x5640ab886a803b 0x6140e2801d0376) (w 0x40548ab8089076e 0x14f200ec3b910f6 0x2c63e18acd09fa 0x46ca00ec01d10d9))) (q (q (w 0x71480a867b1dea 0x21ec1db8185003a 0xc438401da2ae 0x36a443f40f9803a) (w 0x25fa0c2d06918d6 0x41e2128c86100ee 0x22a148c59516e2 0x2f1404543b78e3a)) (q (w 0x10462fc8d128773 0x22a228c6bf0115 0x112c04544539062 0x115601188308897) (w 0xf0a22dca450115 0x39741f185e30cde 0x1b3477087311c2a 0x40a41238d6b181e)))) (q (q (q (w 0x14bc80b80d90dfa 0x1bc4375894d0ab2 0x22e40e283550092 0x46440e4822104fe) (w 0xf0e7d6808b1d92 0x3972123c52f048d 0x2a6429785dd0c2a 0x1342236c1c504b2)) (q (w 0x1ca409e8033062e 0xa543a48d05114e 0xa5c13f91ab0812 0x72c81482212322) (w 0x15840e28ec90392 0xf8c2ee8459048e 0x35ac36086cd1cba 0x438429786fd202e))) (q (q (w 0xec23681cb2122 0x46440e48221038a 0x465c169403b9d92 0x72c870427f8b3e) (w 0xf7c378827f129a 0x8c6a985a50036 0x14bc2ed85dd0b4e 0x12ec8c88221038a)) (q (w 0x15620e5c1c91d92 0xa5654c801b0dd6 0x180c1b141cb8396 0x1bc448080b3129a) (w 0x1c7414a82470036 0x72c01d83c3124a 0x46440e48221038a 0x62c4a6403b9d92))))) (q (q (q (q (w 0x8864a281cb8de2 0x25bc44c82a312d9 0x468c42742479302 0x1dc4c785e50032) (w 0x35f453980b300e6 0xe242b98049131a 0x3bba14ac1450546 0x93c57282c91e56)) (q (w 0x16a40398019165e 0xa5c1948db4852f 0x9d44ca86f113a6 0x51414a89c9104e) (w 0x51601185a70e92 0x27cc10a832d0355 0x269414b838f0f42 0x5144cd90831492))) (q (q (w 0x169c01182470442 0x2fe20a2c03b0b52 0x44b414b8dc70a06 0x22bc4538273083a) (w 0x4384848889b113a 0xec12381451146 0x51601185a70b52 0x22fc46082a311a5)) (q (w 0x169c01d8145111a 0x8d463e41458046 0x2dec18b82850a3a 0x17458a8778842b) (w 0x34cc06e861b1f1a 0x169c3a48d170686 0x1c410a8cf5062e 0x8c2d3803b13e2)))) (q (q (q (w 0xc44414405d828a 0x42248058ebf1eee 0x641278a41138a 0x169c2d48eeb0166) (w 0x51402e85e30e92 0x37613d817480bb 0x1d2448a861d1eed 0x21c210ac5e3031a)) (q (w 0x7ac1104247803a 0x74c7594295848e 0x40948399069030a 0xa520c2c5b5038a) (w 0x21620e9c0030b6a 0x20e73e90e10106 0xfc418884471459 0x7940418f9f09c2))) (q (q (w 0xc11081d903da 0x642da801b0de2 0xc44223408383a6 0x16ca0e9cf9f09c2) (w 0x333214ac019011a 0x2c8401a90170db6 0x172c00c82c704f2 0xca62e38fdf1cba)) (q (w 0x33321c7c6db202d 0x641e1c2e705c2 0xe3c2e38fdf015a 0x2b42668328815b) (w 0x2b62e38fdf1cba 0xb1c5a182a90345 0xaa67ee813a8347 0xaa400c81a31c15)))))))) (q (q (q (q (q (q (q (w 0x32ec73441a381ea 0x16a474d83d9047e 0xca40d181448653 0xe3c7ef85c30b56) (w 0x171c2d48e9b1aa6 0x25320d1c5cb0792 0xa62194c85903aa 0x169c3a481a305e2)) (q (w 0x16a474d8d53071e 0x361c66641a38b8e 0x1c1427d82a90032 0x354c0d186951dde) (w 0x172c2d4838f1d36 0x2dc20d1c5c71fbe 0x31ba14cc5c71fbe 0xfdc7cf86e30d5a))) (q (q (w 0x405c6218301056a 0x9a4207862b0006 0x8c2d482991202 0x1ab464642a98346) (w 0x1afc19f860c85e3 0x32b40868e5505e2 0x16a43a48c4307ee 0xc0620785cb0b8e)) (q (w 0x18ac1c7c7bb0031 0x68c01186e30602 0x240420790170552 0xcec4f48d2c8553) (w 0xaa2180c235066a 0x405c207830116e2 0x171c7ef85cb1202 0x3b8449241a38346)))) (q (q (q (w 0x2b46e08fd08553 0x13ec09a813b005e 0x68c2e580230dc6 0x3972017c5c7202e) (w 0x3f7c80b802f0db6 0x405a017c1a30b8e 0xbc0d18fdf0836 0xe3402e402f8b8e)) (q (w 0x3f8a056c5ab072e 0x1dc68c41358de2 0x16a488041a38876 0xa643668e688603) (w 0xa662e3870918f2 0xc641d680fb02f1 0xd0468b805d0d9a 0x39a411a82331c92))) (q (q (w 0x169c2d5862b185e 0xbc2e585c30046 0x10342e387090e1a 0x2cc4e7402f8532) (w 0x169c7bb85a905e2 0x18843678fdf0e92 0x171c384870d005e 0xcd602580488533)) (q (w 0xbe01782991ee6 0xa6615782ad1981 0x20ea157c315128d 0x219a18ac83f03a2) (w 0x79e18a81e703aa 0x2a6218ac75913b1 0x6219dc5ab005e 0x2e7c183820f841e))))) (q (q (q (q (w 0x53c524438d80ee 0xc02482af071a 0xabc0ea8580855f 0xd1a157c0030092) (w 0x4ce6de8133199e 0xcec41382af0881 0x169c01185ab005e 0x2a5c2d4802f2102)) (q (w 0xbc30342af805e 0x235462f8b7a868f 0x4cc089810d0456 0x170c25a8b7101ea) (w 0xc02e85cb0b8e 0x2cc2f983170b56 0x3d63a482af0b4e 0x4346818e551fc9))) (q (q (w 0x4ce0118b8d0f5a 0x3a6c09981631a65 0x16a42d5805d01ea 0xc157802f0b4e) (w 0x68a07ac02f147a 0x178c43b898d065a 0x28f441380b304e6 0x1104001835513e2)) (q (w 0x11ac0f382af0e92 0x8c240802f068e 0x292407a85ab0b4e 0x16ac54c802f0b4e) (w 0x2cc02440f5805e 0x28442f48c088267 0x16a44f88adf080e 0x3d425b84bb005e)))) (q (q (q (w 0x53c1be835a82c7 0x27c42f18a3c8347 0xcb60178163055f 0x3c429c8e612349) (w 0x3d425d84b70092 0x179411f85a9005e 0x3d8a1a3c163065a 0x94c50580ad0726)) (q (w 0x17429c8e610c16 0x16a42d5800301e2 0x3d425b84bb005e 0x2b60b185e5047e) (w 0x38f2078c6eb13b1 0x1f1c3ed85430a06 0x107454b8803029e 0x177c05680f12342))) (q (q (w 0x3d425d83570676 0x58c1968481005e 0x169c0178a49068e 0xbc07a84bb212a) (w 0xbe011802f104e 0x3d32056c37d06b9 0x2afc04540f185c6 0x1c642f18c1881eb)) (q (w 0xcb638d808a82c7 0x22a188c3110115 0x1b3c04543138626 0xd1e369808a8677) (w 0x22a1adc6b70115 0x1af4045435d8d76 0xf2638c808a871b 0x8fa204c5e30115)))))) (q (q (q (q (q (w 0x1ab4045423f8d3e 0x106e35a808a881f 0x22a21dc6b10115 0x1a9c04544478d66) (w 0x11ae388808a88b3 0x22a236c6cb0115 0x1354045448989a6 0x128634f84da893b)) (q (w 0x22a252c69f09b9 0xc5c04544af89ae 0x12c6366808a862f 0x22a18cc3190115) (w 0x1a7c2f344b58ef2 0x12e65cc808a896f 0x22a25ecaf10115 0x2f1c04544bf9852))) (q (q (w 0x132e5bb808a8987 0x22a266cc370115 0x336c04544cf92ea 0x134e633808a89a3) (w 0x22a26acc650115 0x322c04544d79402 0x13763cb808a89b7 0x22a26fc7990115)) (q (w 0x2ecc04544e5971e 0x13e650d808a89e7 0x22a27dc81f0115 0x35ec04545139ad6) (w 0x148e5eb808a8a3b 0x22a293ca290115 0x32640454497892e 0x14e66d5808a8a67)))) (q (q (q (w 0x22a29fc69f1a95 0x3c5404545419836 0x15667bc808a8aab 0x22a2adcb8b0115) (w 0x345c045456b9eba 0x15be618808a8adb 0x22a2b8ce4f0115 0x28c04545838faa)) (q (w 0x161e66f808a8147 0x22a2c9cfd70115 0x306404545979542 0x167681a808a8b37) (w 0x22a2d1cc850115 0x406c04545a594be 0x1716657808a8b87 0x22a2e3cba70115))) (q (q (w 0x1a7c51e45cb9a16 0x174e34f8e688b9f 0x22a2f0ce1d0115 0x3dfc04545e3a07e) (w 0x17a6850808a8bcf 0xb5a2f7d0bb0115 0x36ec04542d78d3e 0x17e634f877e8bef)) (q (w 0x281a303c6d50115 0x455404546118d3e 0xfa61f4808a8c2b 0x22a312c8110115) (w 0x1df404546279416 0x18e65bd808a8c63 0x22a31ecf770115 0x4734045464397a6))))) (q (q (q (q (w 0x1926568808a8c8f 0x22a0c6c18d0115 0x2b6c045464b9a66 0x193e713808a8c9b) (w 0x22a328c7ad0115 0x1a14045463f8c7e 0x19565f5808a8ca7 0x22a32bc7870115)) (q (w 0x2b6404544e789ce 0x19ae79c808a8ccf 0x22a337cb8d0115 0x84045461b8c36) (w 0x19c640b808a8043 0x1b2339cb5b0115 0x964045406d8d3e 0xbb6176808a84b3))) (q (q (w 0x22a071c0e30115 0xf9c0454677a13e 0xd961b2808a87cf 0x22a159c2b30115) (w 0xc7404540e581ca 0x5f60be808a863b 0x22a0cac1950115 0x7a4045434f869e)) (q (w 0x6de0db808a83d3 0x22a341c69f217d 0x3be404540b38166 0x10ae34f842a8d0b) (w 0x22a1b5c36b0115 0x1e2c0454687a112 0x115622a808a8d13 0x22a13fc27f0115)))) (q (q (q (w 0x344045403b8076 0xa5e14b808a81a3 0x22a0a2c1450115 0x1740454215842a) (w 0x74e0e9808a80bb 0x22a041c0830115 0x4cc04542f185e2 0x22e0b1808a8267)) (q (w 0x1a120b1ca211271 0x1a3e0e6824f1e76 0x1a4e17382e10019 0x19c234bca6d1049) (w 0x1a7631f86998bca 0x11aa34fc0ff1509 0x22b2350c717007a 0x1c02352c9b320b6))) (q (q (w 0x7ac00e46a7846a 0x1bb4001894c803b 0x385400e8fbe8d53 0x1abe2468bd48d5b) (w 0x92a358ca2f0031 0xeb2359c91f005e 0x14bc28943ad855a 0x1ade264835a8d6b)) (q (w 0x1e3a35ccd4104e5 0x1c5400c46bb8f42 0x1afe13c90088d7b 0x6a362c9ef132d) (w 0x1bac15f46cb8dde 0x1b3e2d88c748d9b 0x25220c4c1eb0311 0x62612381891e02))))))) (q (q (q (q (q (q (w 0x62368d0251185 0x36c22846d396ba 0x11b46848a4e81b7 0xa7a2c3c6650b0e) (w 0x1f9c587806f0cb6 0x2eba037c7e5105e 0x3afc666429f85de 0x25470c88ee85df)) (q (w 0x78c2de4095811e 0x78e4da88631dae 0x2782332c6ef10ed 0x120476b8acf0e6a) (w 0x1b661f880188dab 0x37247118287047d 0x1b7671988528db7 0x1b862408baf1351))) (q (q (w 0x1b8e00c824f00d9 0x1a8a374c12f1365 0x18a351c50b18f2 0x2d644ab42f585ea) (w 0x207400c46f786c2 0x17d42f98d288df3 0x3f4c37889888be7 0x8ec11b823d0be6)) (q (w 0x8ee1a58018846f 0x23ba11ec03103bd 0x28b4040834b8f72 0xee430884a48be7) (w 0xf740268b168beb 0x10454c404d846e 0x2a62308c0e10232 0x362c26c84ed0e12)))) (q (q (q (w 0x13237fc0e10b5a 0x2a643df811303a6 0x13641ec87bf0bd6 0x1bfc73e80e1094a) (w 0x396c196404d8032 0x134190805f0d56 0x3847928ae50f7e 0x13611b86ff1cfa)) (q (w 0x9c6118c510061 0x2b940268119004a 0x1bfc73e80e11e4a 0x12c482c404d8032) (w 0x3647c6901704b2 0x44c72d8a99009a 0x38437f8e7d0c22 0x10bc0aa404d846e))) (q (q (w 0x204253847881b3 0x27ec0a787d68c23 0x44c05586748dff 0x46402089f08ceb) (w 0x19d6070867501c2 0x942528423010d 0xf8a380c60d0456 0x107c11f8ba10912)) (q (w 0x18342d68b3b01d2 0x8ac3808237003e 0x338c07086750c1a 0x107e05a813a81d3) (w 0x10145dd85e5069d 0x107c80486bf200a 0x6404987491772 0x34b2202c2370892))))) (q (q (q (q (w 0x142028b17214e 0x136427783d91b16 0x112400c80e1094a 0x35fa202c0e90b52) (w 0xcf42f28191030e 0x33bc0068311069e 0x864853836b0c5a 0x1d241ec8003162e)) (q (w 0x17942ce4187846e 0x40142708191867e 0x1c240c380b71d5a 0x13bc6c58479080a) (w 0x38425284d909da 0x16a400c80930e92 0x644165418781d2 0x61c218805f15ca))) (q (q (w 0x3a43a480190126 0x24ba0c3c0e1094a 0x27c20c8c9970dfe 0x2b943fa8e990e16) (w 0x13b41ec8d8b0bd6 0x17c070818709b2 0x55400c80e900b2 0x18420aac0e9030e)) (q (w 0x16b406c4187846e 0x1aaa06cc0e902aa 0x153c196842f19fe 0x16b41968101046e) (w 0x17d402486ef085e 0x4772074c0e10b5a 0x1c9431c41018406 0x69c09e81011bee)))) (q (q (q (w 0x866141804882ab 0x2a5c02d81010d49 0x643848ae51346 0x19f219ec0810b52) (w 0xea439e80d7095a 0x40423d817d08d6 0x461c3528419025e 0x268c54b8a8b0dfe)) (q (w 0xf7426487090d66 0x8dc04084ed09de 0x12ac10885dc81af 0x1c2415f80d6825f) (w 0xa0c2768003067a 0x13bc6c5812f0dd6 0xfe404082190992 0x38ac25284d907b2))) (q (q (w 0x40402d8a6081af 0x1f743bd81550076 0x204277800301ae 0x129426c83d907f2) (w 0x7540c540d79c56 0xc2c041018882 0x42441038178825f 0x1e842e8837506f6)) (q (w 0x144572415593e6 0x1cc00c82070336 0x69c0d58df7027a 0x5e40aa8a9682f3) (w 0x17d40248101025e 0x13bc71585a9202e 0x62080c4d909da 0x106c7cf412f8bd6)))))) (q (q (q (q (q (w 0x6423a824f1ffa 0x4be1ec8b17025e 0x8dc097836b0031 0xfe406b81010e12) (w 0x136425283d909da 0x13407f80e91b16 0x36407080270232 0x38406c80271b72)) (q (w 0x1bdc1b08924804f 0x35e4fe8954809b 0x109c029913f07c5 0x8dc2538081030e) (w 0x3845a880188103 0x38ac2a68ac281b3 0x9c2d880e10baa 0x12841968ac281d3))) (q (q (w 0x3840748d8b09d2 0x1242fa8ddc81d3 0x40601385b101c2 0xb2435f824f0519) (w 0x17c384835e825f 0x372427484ed0e9e 0xb5c21d41558b62 0xb245b583051ffa)) (q (w 0x2b0c572824f04f2 0x646e485f502aa 0x13a427585d70366 0x3a4255817b0952) (w 0x16c40708003022e 0x2a3a074c237004e 0x4be04d85b1025e 0x1284217832d0d55)))) (q (q (q (w 0x17aa0aac23709b2 0x5541ec83dd098e 0x17d419081bf025e 0x38404d8dc90236) (w 0x9c08b80e90b62 0x16fc543850882f3 0x5e60bc801882fb 0x366013811701b1)) (q (w 0x1bc42208c2510b1 0x12b459a84e909da 0x325c36f4187846e 0x1f343f185bb1626) (w 0x151c6128e930a12 0x114c1ec84ed038a 0x129426c81bf07ca 0x1bec5e5847d1b42))) (q (q (w 0x38426480ff030e 0x40408880e90b62 0x9c06c809102f2 0x27c42528670830f) (w 0x11fc53f842f0bca 0x5f46128e9c8337 0x1a540cd83e507f2 0x13a427685eb0902)) (q (w 0x4bc666815507b2 0x46c85383210e2a 0x132407f81ed0032 0x40408b811101d2) (w 0x3642fa809102f2 0x61c07080270b62 0x3d2419b4155846e 0x10bc252894708a6))))) (q (q (q (q (w 0x66e00184c90832 0x11fc24083e502f9 0x21c428a819b08f6 0x61c05081552272) (w 0x132407f80d90122 0xc07485b101c2 0x24608080270222 0x64166811b025d)) (q (w 0xd443e887a9077e 0x309474989b30a12 0x1d3c59a84e909da 0x40426480ff08f6) (w 0x252422f8a7902f2 0x17d4088887b0006 0x3a408b809111de 0x8dc07080270b62))) (q (q (w 0xf642f5891281b3 0x16c4234842f09b2 0x45c070809111de 0x44e2080c0e9004e) (w 0x40423d80d9095a 0x44400185b107ca 0x45c0488a7902f2 0x3a422f802701c2)) (q (w 0x1c146f1801881b3 0x13a42768a8b184a 0x11f423f8b3500be 0x24453c88ef01b2) (w 0x38422f811702f2 0x8dc07480270b62 0x2462a58e2a804f 0x3661e485e50719)))) (q (q (q (w 0x60a070c2c30031 0xf8a074cd2b046e 0x8dc2c64101846e 0x55611b817a825f) (w 0x2d920bdc23716e1 0x8dc5da417d846e 0x61e11b84d08307 0x32007c237001d)) (q (w 0x8dc004400d846e 0x66e11b85b88013 0x245a0d9c2370b15 0x8dc69a41bf846e) (w 0x84611b86aa83db 0x397210cc2371165 0x8dc59a4283846e 0xafe11b87f8851b))) (q (q (w 0x382a161c2371c6d 0x8dc7be4337846e 0xd7e11b9062867b 0x41e2125c2370495) (w 0x8dc8154361846e 0xea611b8f7a871b 0x31621f1c2371775 0x8dc2f34405846e)) (q (w 0x10ee11b91b6883f 0x355a23cc23716cd 0x8dc16e447b846e 0x11f611b8ccc85bb) (w 0x288a23fc2370c79 0x8dc32344a1846e 0x12ae11b8a58894b 0x129a256c2371ddd))))))))) (q (q (q (q (q (q (q (q (w 0x8dc6b044a7846e 0x134611b8504898f 0x199a275c2371ecd 0x8dc7fb44ed846e) (w 0x151e11b87ee8a0b 0xaca2a5c2370ced 0x8dc15042b3846e 0x70e11b81c28543)) (q (w 0x652072c23701c9 0x8dc0f44195846e 0xb4e11b82d283d3 0xe42160c2370581) (w 0x8dc8334391846e 0x85611b82148a9b 0xf0a180c2370601 0x8dc14b43c3846e))) (q (q (w 0xdae11b836a852f 0xa4213fc23704fd 0x8dc3494291846e 0x161e11b85868a9f) (w 0x66211bc23705dd 0xf24074419981e6 0xa06170828081d3 0xbbe23584ed0bc9)) (q (w 0x8e419ec33d06c5 0x36606c835c89db 0x7ce1e783cd03e5 0x162e1e783cd13c9) (w 0x76442581c312bd 0x250445d803b03aa 0x79461e458d838a 0x257c44b89eb091a)))) (q (q (q (w 0xf2c2b085850b22 0xcac44b4585879a 0x89a195c13d0292 0x10b42d285f7098e) (w 0x1be2263c32d0812 0x163442586cf13ba 0x243c0e281e503d6 0x2c643d4880d0ba2)) (q (w 0xf341be8bad100a 0x2594001894107a2 0x794229896a83cb 0xee449384c712c6) (w 0x257c4ac85ad0082 0x258437589690caa 0x12fa0f2c95b0de2 0x18d44b586590b0a))) (q (q (w 0xc4a083d1175a 0x257c4f587c30ffa 0x131e1e583cd0caa 0x33ec08084890ce5) (w 0x10a4219879f04a6 0x17dc608859b0746 0x79426389630812 0x1bac378896912c2)) (q (w 0x7964b2832d12b6 0x2582219c669184d 0x256c48586f106d6 0x25a20f2c1e5098f) (w 0x94c21145858dd6 0x179e017874a8b73 0x256a2f5c51d09f5 0x2f522fac9610de2))))) (q (q (q (q (w 0x257c246801d0a2a 0xc4a083cd0796 0x183643984c712ca 0x257a1dac8d50769) (w 0x1f1c4f58467052e 0x10244b18bad1006 0xf341e586f112c2 0x1846263896507a2)) (q (w 0x18342d981110685 0x117c308896b08aa 0x794059895b062e 0xd0a22fc3b9076e) (w 0xedc18b845b02f2 0x5e6263845f12b2 0x7640bc827312d5 0xd5c2d8895f1176))) (q (q (w 0x256c1dc845f12b2 0x7944ae80031282 0x256c2c28355098e 0x11fc2388e2c82f3) (w 0x31bc2cd83a31a42 0x93c1e484090b86 0x22ec2c68dc688b7 0x364c342807308ea)) (q (w 0xc1e783cd0f3e 0x5e449381e512ba 0x9e4006445f8082 0x19c422f809315ca) (w 0x93c0f28c6f1822 0x142411b8dd488bf 0x1f3c07f8311081e 0x18ec3ff8dc51f3e)))) (q (q (q (w 0x24c572826f04f2 0xf3c1e883cd0796 0x212a238c6f112c2 0x23445d8dc703aa) (w 0x1e7c6c9868500e6 0x116c4b1845f08e2 0x25041e783cd049e 0x249c0f2895d0006)) (q (w 0x1bc44b0804102f2 0x1bac4b4890b12b6 0x25aa22fc95912b6 0x30fc5d686590ae2) (w 0x25941e883cd12c6 0x9bc05643d1898e 0x250422a8ae512d6 0x1f743ae814f0006))) (q (q (w 0x131c4b289eb12be 0x7cc3ec87c51216 0x5e449381e512ba 0x17d41e683cb08be) (w 0x7bc08881ba815b 0x4f444b895b0c1a 0x1f0c566854320b6 0xf341e5895f13d6)) (q (w 0x25740bc8927079e 0x131c4b2845f03ca 0x25720ddc0ad1176 0x5e449381e50656) (w 0xcae0dd80ad1176 0x6fc0e183af07a1 0x25a442581ff0a46 0x118437584810922)))))) (q (q (q (q (q (w 0x150c3ec87c51002 0x6ec2d5895b0656 0xf341e580ad1176 0x25740bc8003079e) (w 0x131c4b2845f03ca 0x45c8bb879e815b 0x16ac0fa81bd1dea 0x150c0a48897027a)) (q (w 0x2b340f988bb079e 0x2b403984670f86 0x25741e683cb08be 0x6ee0bc892703ca) (w 0x25a47dc82ed08fd 0x7bc0888db30032 0x15844ad860d0dd6 0x7cc45d813d0a7a))) (q (q (w 0xf3c2a18149112e 0x257c2c5896b08d6 0x25740bc89270376 0x119c3e18acd03ca) (w 0xf2c22f80ad00e6 0x2b64ad86ef079a 0x1a320a4c37b20c1 0x8c2914179891a)) (q (w 0x185406d81a08377 0x89c1098e830632 0x369421b844d0c8a 0x36e1e480b319c2) (w 0x24672a80911b21 0x67c0d082071e31 0x11ec30f86e4837f 0x2441ad81bf09ca)))) (q (q (q (w 0x14c02f8df3056e 0x2ce41a783a309d6 0x8c02e80db0016 0x10241e485ab0b52) (w 0xc2dc84d704ca 0x2462918423049e 0x36e27983190449 0x1044150866d030d)) (q (w 0x40467d80f50492 0x136420483c91bd2 0x10dc27d800b0b3a 0x169408083ef0816) (w 0x2441e484091bd2 0x148c0d0805c830f 0x3f640018a95042e 0xadc24e84ef0ab6))) (q (q (w 0x135433984b10b2e 0x13946f481e901ea 0x6fe20483c9030e 0xa411284310a81) (w 0x1a041198f070c5e 0x2d3c60e41e58812 0x169407a849d03ca 0xf640488de903d2)) (q (w 0x10241e4818709ca 0x366c26f41f3837e 0x13cc6f984110c3a 0xf24204835b030e) (w 0x3d40f281bf03e6 0xf640488de90b4a 0x6fc20483c9030e 0xf240c384f30632))))) (q (q (q (q (w 0x402016c02d0812 0xfda07ac3ef084a 0xf5c0c3c0911816 0x10241e480f51892) (w 0x175207ac4f90122 0x139462485a908d2 0x13e407a83dd0a3a 0x3d604884090792)) (q (w 0x1a4410a82c919c1 0x15040028ddb0052 0xf6404885d507ee 0x6ec1ee8533169e) (w 0x139401680f50c8a 0x179c20483c90a3a 0x2c14540298792 0xaec208859d0166))) (q (q (w 0x14cc16184fb04c2 0xf241eb8cfb0816 0x19140dd80910812 0xa401680f50556) (w 0x16a40c785468123 0x3d43228091030e 0x1b920c7c029005a 0x3c1a0dfc2350c42)) (q (w 0x13ec30481bf094a 0x4040c38d2b031e 0x3d415580290122 0xf24204802d0376) (w 0xb623d805c8053 0x1364003919b1c45 0x2462d385a909ca 0x12f40018ac10059)))) (q (q (q (w 0x13942d585c10122 0xe7480988dc805b 0x23542ce40919372 0xc5c1db816702be) (w 0xd9c5ec40f58ab2 0x1e841a08345077a 0x1cc16681a913e6 0x62c1428a19058a)) (q (w 0x45cc04b415f849e 0x69a04bcc3b085a 0x103c1a041879746 0x420c6088249108a) (w 0x265c2d588c0831f 0x251c43c8dcd03a2 0x1774314847a8377 0x16ac02e852f0e1a))) (q (q (w 0x7960e2839e837f 0x21c442481cf1171 0x12c429a41cf83ce 0x98c05f8707081a) (w 0xb9c0448ebf0592 0x7ce0e289bd2272 0x2d2409ac1350789 0x16a40e78243170e)) (q (w 0x79400d81f30b56 0xfa419841f38032 0xfec0cb85c31d1e 0xe431484170182) (w 0x73c2cc847b0486 0x16a402e85dd0606 0x8d40e285ab005e 0x1c3201cc7090962))))))) (q (q (q (q (q (q (w 0x26f489c80891d7e 0x79400c81f30072 0xa542f9809e8073 0x3ab41648e5f012a) (w 0xbc0df40898032 0x4ec09c80d50112 0x12d4386826b04d2 0xe40e282331c92)) (q (w 0x23425380be8113 0x16cc1f582e7006a 0x87a01ac019038a 0xd405fc38f0222) (w 0xe404485290a5e 0x9a417783a6806b 0x11b42c1852909f6 0x1c201cc7490b2e))) (q (q (w 0x22613080350ada 0x224747840f1f3d 0x2d22044c2690e0e 0x1c2060c2451322) (w 0xc5c26840d58166 0x8cc11a82410682 0x3562f280d4832f 0x1d2401c80890182)) (q (w 0x2fc2d98019006a 0x22650681fc8073 0x103c0db83b506d9 0xa140c980990126) (w 0x18c4383807110be 0xe3c17482e504d2 0x2fc2d980390b86 0x8cc11a87490032)))) (q (q (q (w 0x81c0df4039806a 0x1c341348faf00ba 0xe42d5802f0a5e 0xd43a480d48073) (w 0x182a05fc5ab0046 0x30631082491e06 0x421205fc5a9017e 0xa406ac00104e6)) (q (w 0xd42d58023017e 0xc7400c418f831e 0x2ac20c7c18f0092 0x8342e483b3096a) (w 0x8d41728e971ee2 0x63c00c80230466 0x2a942c140bf817e 0xe405f818f8bd2))) (q (q (w 0x1d2428e86428327 0x17bc16284dc836f 0xf642748b7f0c82 0x66c0f48631036e) (w 0xe405f8ecd0326 0x160a0c9c5970e92 0x165c0c985350826 0x17aa0c9c0bf0072)) (q (w 0x64c843419b8e92 0x17143a285e4836f 0x14120dfc0b3062e 0x16c4020834101be) (w 0x796060824919a2 0xe405f8ecd036e 0x46436b8344836f 0x16cc02080390632))))) (q (q (q (q (w 0x6fa0f9c28f017e 0x26aa0dfc4db0e92 0x1bc486f90d304be 0x65c16682e703f2) (w 0x8cc3a481370032 0xa3c20785b10a16 0x7940f981bf0092 0x64c0db80391d9a)) (q (w 0x1d401a80bf0006 0x3f9c00c40358e0e 0x7cc01a826904ca 0x1c34134838e806b) (w 0x77447c4035806a 0x1d658c8f468073 0x179420982bf100d 0x160c2cb8a39032a))) (q (q (w 0x1d2423682ed0cae 0x64e21e8100826f 0x2d0c0308435033d 0x16cc04781ef02b2) (w 0x18600c827900d2 0x189c1c9839708fd 0xb3435c40698e92 0x65600184e107e2)) (q (w 0x11fc73f80612209 0x19c44bb8db9126a 0x17942d884db037e 0x287c0ca90d301aa) (w 0x14dc01a87490032 0x16d411080830ace 0x1fb43d486f10006 0x35020cac7e314d2)))) (q (q (q (w 0x16c43514197a3ce 0x1cbc2dd805716a6 0x1e8c3d3882f14b6 0xdf42bd8d65032e) (w 0x88404185670a6e 0x15a0cfc0030b6a 0x15e2da85bb0d46 0x16d40c5801d0ba1)) (q (w 0x24e20dbc7ed0f52 0x1abc23f84810b3e 0x132428184cd1c7a 0xd4494841d0a7a) (w 0x438c1398a970b62 0x1240db837d126e 0x742b385370e92 0x2b1c2da80030316))) (q (q (w 0x19420dbc7e314d2 0x14dc1ba86250c96 0x1fb43d481b70ba2 0x6de2da818b003a) (w 0x1e1443b851b07a9 0x2b42da8e91130e 0x7740cf827283bb 0x16c420085fb0e4e)) (q (w 0x9fc80784930d46 0x142c29b80350902 0x6dc2de85bb1d3a 0x16d4001818b003a) (w 0x4f42d1401d8ace 0xc5c2c9897906ea 0xc3c4c5419f8e92 0x10cc2398d86836f)))))) (q (q (q (q (q (w 0x49613d8749024a 0xc6408084b106b9 0x89457c8cd7096e 0x10a42a8824f049a) (w 0x39b407882e3024a 0x19a41198a7b0866 0xb340b741258e92 0x26ac127818b0f1a)) (q (w 0x1dc02480190de2 0x16bc461889f125e 0x169c2d6897110a6 0x1f8c1d280fc82df) (w 0x3f63e48ac70ef6 0x14820eec6eb0091 0x50c247881301fa 0x2344456886104a2))) (q (q (w 0x3edc02485ad127a 0x1bac0b785a70b5e 0x3f62d690810092 0xc18381491285) (w 0x1d747d880ff0686 0x162482a41e58ef6 0x7be2df85bd0a16 0x78c1c08a750e59)) (q (w 0x7ce28585b70b12 0x15842c48bd103d9 0x7cc6f885bb1302 0x22643a481ef0902) (w 0x7ce377859683df 0x16fc2de850b20aa 0x1fb441b81ef1352 0x38fc494889903ca)))) (q (q (q (w 0x3edc02485ad0a6e 0x3f40b785a70b5e 0x15f48bd8a2a83cb 0x13fc23281ef878e) (w 0x16fc2de850b03e6 0x16bc7db85ad1352 0x16fa0fcc7c90b4e 0x43640fec7c90a42)) (q (w 0x34940f6420d83de 0x834377846d0b2e 0x3edc2d687490ac2 0x7940fc85a70b5e) (w 0x836024816f01fa 0x11468082e32165 0x1bbc36442139aa6 0xe0400b872d064a))) (q (q (w 0x1ed440d821303c6 0x211c41f884110aa 0x120476c848f0906 0x16f428585110a1a) (w 0x20dc0fc820d0b76 0x16bc7db80490b5a 0x1bd40b785a70032 0x78e05681e501fa)) (q (w 0x215400b8ca71f61 0x3b5c423883f1082 0x5e0568ed9091e 0x6a40a681d70b7d) (w 0x15e44508893111e 0x7bc1b8857d1456 0x1242d680170b7a 0x5bc2d385af1f6e))))) (q (q (q (q (w 0x2b40f1877b03ca 0x16fc28581f28353 0x169c2d78fb70092 0x75e0d480fd02de) (w 0x14c40f6812f17a1 0x2174247812f8426 0x1d240d481d70902 0x3f40b780190b5a)) (q (w 0x4bc00b41a983ca 0x1d24240885d091e 0x5bc00c85af0b5a 0x1fb43bd81e501fa) (w 0xc1c0a440178352 0x3fc00183431092 0x211c41f883d1f62 0x3fc6e28b0081fb))) (q (q (w 0x1dc41c8ca31fd6 0x13841668dce825f 0x22dc73e80190316 0x1ea40f28019025e) (w 0x3f400b87e3158e 0x6a43f6877b0eba 0x1242d38fb702de 0x4bc47241498b5e)) (q (w 0x2b1c00b80fd0292 0x1fb43f1877b0eba 0x640b781e50352 0x16bc7db80490a6e) (w 0x33ac47240178b4e 0x328c17b8fcc81fb 0xb34031412f80ee 0x44640738dcf05fe)))) (q (q (q (w 0x16fc3f687a90de2 0x22dc433848f0a2a 0x44a407e812f1186 0x3edc02485ad0a6e) (w 0x39e2d785a7002e 0x123c0a4c5150b7d 0x5be4618e3f10ce 0xb3416d8063135d)) (q (w 0x26ac0018949024e 0x12403b8feb0292 0xb54075818080c7 0x373c33180a5059e) (w 0x1e843b9876b06f6 0x2522052c0ad13e6 0x24bc0a180a50006 0x122c24288ed134e))) (q (q (w 0x1ddc3e28063091e 0x7f2031c9f30fc6 0x1dc031887b091e 0x27cc3f1816f0ef6) (w 0x1247db801701ce 0x18e29b85af0b4e 0x260405287391285 0x21746f884950932)) (q (w 0x23844948def0292 0x25c4750887512e6 0x3edc02485ad00c6 0x1f8c00b85a70b5e) (w 0x2192031c0e713e6 0x18c44f8ed90292 0x16b407389f30fc6 0x169c2d78fb70092)))))))) (q (q (q (q (q (q (w 0x5245454063802e 0x16bc2d38fb700c6 0x123c84040a58092 0x18c2d680a51516) (w 0x4bc54c40a58b4e 0x1fb43bd912901fa 0x3edc02485ad0a6e 0x169c00b80630b5e)) (q (w 0x21ec721887481cf 0x18c74e80e7014a 0x169c2d78fb70b5a 0x1e3c3704063802e) (w 0x1bc4424885906f6 0x16ec86c84410e72 0x27cc4d487a10fc6 0x50c08281c7177e))) (q (q (w 0x20ec423883f107a 0x5c03188530dba 0x169c2d785ad1f6e 0x3c8404e40638092) (w 0x2ebc30c82fb05a6 0xd34443409d8b3e 0xa6c331880b077a 0x25342bb837b014b)) (q (w 0x1ce404e88f3136e 0x255a073c0ad0ac2 0x3364166804d077a 0x39c4e98acf175e) (w 0x62c0b180a481cf 0x23dc4dd85770006 0x18c37880e7139a 0x1e84243848d0902)))) (q (q (q (w 0x27cc3f18df10b76 0x234a052c0ad0092 0x16b43a491a70196 0x27449f40cb8b5e) (w 0x29437889351272 0x16ec6f885610196 0x18c02489f30fc6 0x6204ec48d0902)) (q (w 0x1bc458080a5853e 0x39e02488b7172e 0xb3417e8cc91171 0x20bc5f9865909c6) (w 0x15f46f883810fca 0x285407381c70196 0x1242d785ad013a 0x276246848100c6))) (q (q (w 0x22a437880a51149 0x12040318049013a 0x2ebc2ab409d891a 0x123404e88852316) (w 0x18e03180490902 0xde403d87531729 0x52c0a68663002a 0x2efc0c585d10356)) (q (w 0x2284449888f020a 0x1ea4024853711ca 0x16fc3f687650ef6 0x5dc0c5409d815a) (w 0x541c183868197 0x174409f814100f6 0x3f345df81ab0316 0x32c49888b711b2))))) (q (q (q (q (w 0x44643b287a9013a 0x1dec2d780490de2 0x27605685bf0fda 0x27443780cb10c9) (w 0x1ea43bd86f12232 0x16bc03185bf0fda 0x9941b140638092 0x3ef47fd40cb8e1a)) (q (w 0xeec12b80ce81cf 0x33e3d4875d077a 0x11ea075ceff0031 0x11ac07140fd8a5a) (w 0x49e127868481c7 0x8ea097c1f12005 0x49c00c413f8b56 0x263c86f86ef024f))) (q (q (w 0x3f607e82c08283 0x176c2eb859502a9 0x3e7c86f40fd81fa 0x50e5d883190032) (w 0x369a07ec20701f9 0x2b43d8414b8b52 0x58e05687b482ab 0x1eda0b7c0ad1521)) (q (w 0x2b43c04177815a 0x6a6056874c8303 0x3fe20e3c0ad1a7d 0x2b441a41d7815a) (w 0x1e6056807883c7 0x295a00ac0ad0029 0x2b41b741e5815a 0x3d607a8638815b)))) (q (q (q (w 0x1220f7c0930fd5 0x184c02441f386aa 0x2a60d280a883f3 0x172019c1a50065) (w 0x2a4368405d8b56 0x83623583648153 0x242059c3b70165 0x8d419840918006)) (q (w 0x85611c82988427 0x7ca10bc2910a99 0x11ac07240018002 0x7ce378885881cb) (w 0x43e516810f0391 0x87e00182d70609 0x84211dc03d0d11 0x1c8c0b980190126))) (q (q (w 0x4342049c42f0476 0x24c2d6871f2282 0x16b46ca80930456 0xd5410442118e3e) (w 0x1bc436a80188477 0x1244c0848d104e 0x1bc48f389d284a3 0xd340568379077a)) (q (w 0x1d940d5801500f6 0x1fb40a687a90ef6 0x4141288a03177e 0x240c4e3888b2062) (w 0x7641aa80491302 0xc4200ac00312ae 0x387c08684ad0db6 0x3046218dc509c2)))))) (q (q (q (q (q (w 0x2b600c8ae5049e 0x2b46e280731ae5 0x8ec4e942518032 0x8940668adc8477) (w 0x287c3a483631612 0x5e456742578032 0x1ddc53f8b0f0c1e 0x13841288fb3059a)) (q (w 0x24fc11d85fb0dfa 0x255c50f81d904ae 0x16bc46989810006 0x5e600c85a7136a) (w 0x644ca82bd2109 0x234c0bc8015127e 0x169c4da85ad0b5e 0x42945fc4015904e))) (q (q (w 0x20846c5417984ea 0x6211dc513099a 0xc5c1a182518c9a 0xc0d2803b01ea) (w 0x156430d834284af 0x3e7c06a425f862e 0xee42d689a5132a 0x69418b80031302)) (q (w 0x343422840d58032 0xb3454185e504ea 0x269456687a1077a 0x2b7402a877313e6) (w 0xdcc09e8905034e 0x3fc32683750c72 0x15641a1825f1f3e 0xc4ab8317076e)))) (q (q (q (w 0x279a06ac0d50032 0x222c58986531a5e 0x4441ba806912f2 0x97c0df82490372) (w 0xc5c2b685590686 0x54059800312ae 0x45420dfc5ab136a 0x136c2ac890502da)) (q (w 0xc5c1db80d511a6 0x6fc554890481ab 0xc5c1db84db0ab2 0x35412b88d3038a) (w 0x185c0b187f681ab 0x1a34345825d0cba 0x19c33c82b8837f 0x9e438a82e105f2))) (q (q (w 0x92601489f080cf 0x169c2e7802922f1 0x27c41298ef1000a 0x174103813884af) (w 0xd1450f86831086 0x405c089852f13d2 0x95c00380031886 0x1704199819c800f)) (q (w 0x3a8c5ab8b7513d2 0x16ac2d38d1d15c6 0x3bc48dd411384ae 0x1bc47f180708273) (w 0x44c180419d8092 0xd40ce82530272 0x8c00186ef00ba 0x95c02485ab0b4e))))) (w 0xc02481cb000e 0xf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9298194960921280340000),(1,193),(3,123710024925319),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,138553432170620),(11,8228234247457905778832),(12,174),(13,704545),(14,579425762079573186232577695835),(16,102813934870642),(17,16980386015),(18,13893066887),(19,14161666199),(20,1058472921126355058),(21,123159194951713),(22,623997346186971272152201535602),(23,15101321425),(24,1053956124741853319),(25,981886983817388059),(26,1121518917392867442),(27,9150296712869919252510),(28,11806208973589243469849),(29,864778000343646241),(30,1523827),(32,16711803015),(33,136905372442797),(34,139104932790453),(35,26296239735153108550098962),(36,1523798),(37,16711999675),(38,1135012671697158205),(43,479159448357440566907901610592331643936800),(46,1013432524591038578),(48,4746638511797748881335166994423947),(49,41376744888421078880312927123663347744),(51,5111632738471880152070960578674827),(52,67405658066197213686579314),(54,1359987),(55,874060927979944468760570224700),(56,9298194960923160199200),(58,15237492543926395592746),(60,1825612476385536330874805383479311),(64,64080706283422559432220811),(65,7651205153),(66,435807790716356108556700885127),(67,128656753508487),(68,41875550185329618828039415127968317470),(69,1121525515335147634),(72,999886538987937856),(73,14698537099),(74,67706930236360894014677025),(75,623997346519053198425107062919),(78,303568262682776190995578839114330952433689),(81,1121511768487010418),(82,1121528813870252177),(83,7600923336368410181665),(84,1008893188419813409),(85,1035908187906162775),(86,1121523314633941134),(87,37782879903088132489469969),(88,12359732910584870133834),(89,124259445203058),(95,9187491981233692680306),(96,136904701493417),(98,10552217703737335218207),(99,708186330525489717430808944659),(100,589388003034474114749407659421529983393818),(101,136903694704809),(102,9298280532064926589067),(103,8782565638935674197615564604915744),(104,12147933298),(105,38884462676264130927647717288361721888),(106,138551015473266),(107,5801383230797404846343258486087702),(108,1099004767009914994),(109,75566202613594179249422450),(110,5111761502371808764470017131929773),(112,96768433111182),(113,1139547605325471858),(114,626464158805286995980201558130),(115,102265722658931),(116,8892389113699008675954),(117,136905574187158),(118,1121528813870227632),(119,13577312604387052888081),(120,1085496714558021798),(122,102815746990194),(124,123155503128600),(126,1013431975841865881),(128,14228750536),(129,1121528812595183789),(131,932341340871843987),(132,539789010548616072404778049552),(135,72845971850928134354640927),(141,1058459723630895255),(143,6491079201772003606569015998365721),(144,4612122915974116999197),(145,932350686586437665),(146,1085496717779263661),(147,127004264521842),(150,309519165923789306921090285597),(151,8191142586083542515857),(152,14966857915),(153,1126024166287229014),(154,8486367051906468732961),(155,9335174024063052259442),(159,123705729695889),(160,131952066846832),(161,16107331696),(162,70730462486697256642904178),(163,139103993340111),(164,12986944724889504055321),(165,1013430876330262673),(170,1787984033285242952),(175,619041052557830528307122397210),(176,120407060603014),(177,1824012830304206920),(178,542274563103812559742776262790),(183,1747451636638908488),(186,5111761502371808764470017131929770),(187,1837523629186318408),(188,41875428490870181241535359303859560462),(189,132506252378321),(190,136904298930380),(192,1769969634775760968),(193,123709622419609),(194,869281599702442017),(195,18136064199188913963876374),(196,1008911880117485601),(197,1892416),(198,1017936123883069554),(199,76473745623139472106520690),(200,4543799549293695357042302686322710),(201,14228717645),(202,480520577825131749911192619362337612849239),(203,11806956607411874914336),(204,56826191963904516446953612),(205,9003029044096224927858),(207,8458346703945725000505812899823707),(209,94905288935630121780789279),(212,1751918947952836614),(214,14899961970),(215,15503581235),(216,5111711971772808855189187672096916),(217,121510733349021),(218,1126029114627186827),(219,1035951069798907993),(221,8228229747156544340001),(223,500915584819735427168524935864474682204208),(225,9187491980680044454033),(227,15089702383366206349318),(228,864778000343892001),(230,15436873824),(231,864778000075456545),(233,8523183978859752996894),(235,15053106169082507141192),(238,1523833),(239,1035949969079476321),(240,1008911880117420065),(241,14351832620417824284678),(242,15052993577442018517068),(243,711652313672458273),(244,1058472920589369458),(246,136903761952921),(247,72543186917134474973069424),(249,126453501583376),(251,1121528812594897041),(252,86322065752150),(253,75263934305761714184126609),(254,1069686582993754852333218693134),(256,9150296712871999447073),(258,104576031409769848825667615),(260,1523815),(262,1139531664151781490),(263,2031794),(264,8670960626971927199878),(265,8634098645877877235881),(266,66498742295524109997809816),(267,9187564039927510597789),(268,98968060395688),(271,72542412162906523291484275),(272,1572928),(273,194621209362531),(274,91819019944070),(275,94018043199622),(276,98416089710726),(277,124804368777350),(278,14905419600110310195234),(279,95117554827398),(280,13892722831),(283,1049437680969285774),(285,1126036810671497330),(286,579425459811472525946568777825),(287,15705333875),(289,96218610016391),(291,1008911879848075288),(292,1117021915305427058),(293,1013431976714248337),(296,102815814049906),(298,8633913992245639692430),(300,8855450586803382140958),(301,41875428490876228158385511650449162254),(310,1085494515131949201),(312,9335065933273478987933),(313,58034269075629479643529248),(314,9298212975317508284491),(318,11342585998),(319,75264524642104469267742834),(320,8707705472140105195665),(321,123709286916241),(326,132505379938511),(330,8265145767596154560655),(331,9187519003931303624719),(334,1058448728716075162),(336,136904768757964),(337,58034269075629479643316253),(339,10671480971),(340,5111761502069282085085691826634816),(343,16644923619),(344,15772475456),(345,76473745587108476802629746),(346,1080969475833340048),(360,123616834470152191827386402),(361,9187564043223227007144),(363,102266326818931),(364,136905372598441),(366,132505379938449),(373,106114483200033),(374,1139547609687761010),(376,1103510017314414706),(377,15503589518),(378,9187564043222757081233),(380,1058442131310518411),(384,8523409194577598709928),(388,8855301933380122583070),(389,1035949973978701963),(392,12148170866),(393,102816485367922),(394,41210814262700928316155214492149743633),(395,12550824050),(396,12013690994),(397,579424551788798115483334361226),(399,309521583996838996413585424416),(400,999912928475046027),(401,123705729720467),(404,8486367044206531452959),(406,16846119026),(407,9298140911124588765262),(410,16711999574),(411,810744701695393960),(413,136905640812658),(414,136901748424839),(419,139104664068210),(421,67706930159792552986853409),(423,9224389970229476868210),(425,708169407630230618701450911766),(427,131956496654414),(430,1126034061355532402),(431,9187491980133442781341),(432,9187491980683265704093),(433,16711639206),(436,8892344075503913009312),(437,132506654728306),(447,11812593799),(450,114859759342597481028821024),(453,7637758287067730985106),(454,1013431972486389905),(456,1121528813467689120),(458,1103511113872875695),(464,8671010159968610623622),(465,9224430507025579278504),(468,102815881298070),(469,71032730835097308901007530),(470,9298023808194401697969),(472,9335151509361906786461),(476,14899699826),(480,99517547618442),(481,810745251450986638),(482,15436611648),(484,16846250098),(489,127008761307271),(493,9187564043226314293421),(495,1013431425616298014),(496,8855274878243026100282),(497,98967590625448),(499,619045283945971313033912680562),(502,1121528812326477993),(504,127005338362009),(505,594282250333222840224126910603),(506,4746653366775988855512702708203654),(510,76171514199766513923522731),(514,12081004712),(515,1044962122311278798),(516,129208120270962),(518,16711819465),(519,134705409581170),(522,127006882013353),(525,124808731189362),(527,8228058599376662290546),(528,827043686533867342118183862342),(533,942144),(540,770202957992124550),(541,8228090128972100378763),(544,16644177936),(545,1504253408134668358),(546,16174669993),(547,138003944464498),(548,86871620378763),(549,76473745650166568704155762),(551,136349643104280),(552,1126024165750882418),(553,16980361330),(554,16980385906),(556,138005152817266),(557,616565172479399396948294623346),(558,136355213721630),(561,113809252540446),(565,16980598898),(566,139104933027954),(571,843809),(572,123709890977992),(573,123709890822301),(574,810744151738220686),(575,9224353920541133176946),(580,120410819158130),(587,8191345281052122964082),(590,117112149532786),(591,139104933027927),(592,1013430876665798801),(593,579425459663898567308504809606),(594,619045283613871370710948315250),(595,116562259992721),(597,9224214308952885944459),(598,98967926169768),(599,120410684416114),(600,136905641074802),(603,15436898419),(604,124258908332146),(607,1139547610761887858),(609,1139544861982818418),(610,1008923428546789520),(613,102815478497394),(614,1126036810134626418),(615,9335133493865563725938),(616,8633913994994620162220),(617,9187564043225643262066),(618,9187564043226247241842),(621,10671513714),(624,15503589551),(627,9187564043226246914162),(629,98967590600871),(630,136901748498567),(634,110511187427344),(649,136903694655602),(655,127008761045097),(657,15772401778),(659,1130536011514323058),(668,1121520564580032626),(669,34155991763780352463994912),(671,1135041810500395123),(676,76473561169208987493032109),(677,9335173996571838972018),(678,9187564039927511089312),(679,810745251450986635),(682,14698143858),(683,126454038454296),(684,12550463602),(687,70730536269184798213693594),(693,103366643761266),(694,12550717554),(695,9298276034512613089394),(696,1139547610761625714),(701,29319845736439718850330655),(704,136352327458880),(705,139104932921458),(707,9335174030111171895410),(715,139104932790386),(717,1126036811208368242),(719,1121528813870252205),(737,9187537021625127215218),(739,76473745632146124961103986),(741,9335174020213889187954),(742,12987016787981637378080),(743,2031731),(744,1441278878714134560),(745,1884275),(752,8338932743892335009906),(753,1058472919582482546),(754,15705358563),(758,297137347494716231541116469282),(760,619026846056096045539689431174),(763,124259511984242),(764,127006076641395),(766,12322933991431280402446),(767,1040455772562382982),(770,9187564045425672847533),(771,1017930627868434546),(787,846779544820039794),(789,1080992019110232232),(793,15436562490),(796,102815746965618),(799,1121528813870030962),(801,9335174021863693779058),(804,1139547610493419634),(807,1058473471284396146),(815,11812520078),(816,27505460743210812423012383),(817,11806208973589042167833),(818,10201489432),(821,8458383828544200429253268336779290),(823,12550586482),(824,1121520566660407410),(825,9224493557421100908658),(829,999887088877969543),(830,1080994218401956012),(831,76171514199766513923891408),(835,8671010159418250674290),(839,1008902534469935200),(843,37782326473739374294351901),(844,9187532517478629810290),(846,9187564044875044659314),(847,127005539819543),(848,2072827),(849,616563963295271291849114591313),(851,1139547611030405301),(852,15435980864),(854,67706930258886040453578785),(855,34155733468823776722993184),(856,123705729663121),(858,1121520014421336178),(859,1126034062428749907),(861,1855580357618270240),(862,132502762283147),(863,932341891634405515),(865,11812552870),(866,8265123215508995792923),(867,1121523315976560841),(869,942113),(870,9150593972440188772385),(873,129203757637771),(875,1384615),(876,15503450265),(881,1892467),(884,9298276029017134923869),(889,1837534626316075094),(892,113810192195738),(894,136904701452441),(895,27506087995559712257204246),(906,1085463729074856075),(931,11409866894),(935,8486502186836680622214),(939,15089887040847405711394),(940,309519165923712737481087778833),(941,3514655),(945,126458870366295),(946,3547417),(948,7637758287066455728262),(952,126457662333006),(957,3547423),(966,11812593830),(980,3547457),(981,3219811),(983,1765477032278147158),(985,3219787),(989,11812593833),(990,1035908187906162790),(994,3481935),(1001,1253511),(1013,1080944184179867760),(1021,2974017),(1031,119861331779739),(1033,3579064710499651502097),(1034,1058470171944280203),(1036,8633913992795529773222),(1038,932341340871843994),(1043,16913465468),(1047,3416445),(1069,8633724794875492786192),(1077,684627416971264024),(1087,810742502202212376),(1130,1022419930287661190),(1131,71633024244755130426712096),(1133,837749804301860922),(1137,1139513522008613021),(1138,1004388484850630684),(1139,98967590600790),(1141,981864992377716826),(1143,1008886590141939808),(1152,136904768757913),(1154,1134987379708313724),(1155,1121520013012099225),(1159,111225787599529899735916561),(1166,1927623107913670682),(1212,1004405533187612826),(1213,1950185636607000608),(1236,1080987069696835665),(1244,999886538987954321),(1246,1008911880251703329),(1250,8523413688831779922093),(1255,1040455772562473133),(1265,1013428676904345745),(1269,12322934001327489499206),(1272,2031846),(1273,3383583),(1275,1634842402890383392),(1277,10551947470165694996502),(1281,12986944725439260139551),(1284,3383611),(1292,1058448728514674830),(1294,11745280135),(1295,11745304711),(1298,1884281),(1302,1008911880251637793),(1304,75566497644411818020651146),(1305,1121528813870096557),(1306,109962371203209),(1307,9224435015571264102539),(1308,1139548161054187691),(1315,19647258394216945615552526),(1316,16644784218),(1318,1085491219751624864),(1320,999887088878043289),(1321,32040223802813787805122570),(1325,3514721),(1326,136905574195431),(1328,15503540366),(1332,3383643),(1335,3416379),(1336,52896887902249042893193350),(1337,309519165923766794971609792538),(1339,127005405601962),(1344,792729753295634571),(1348,1085466478122352670),(1349,16644833376),(1353,1085496717511073962),(1355,16644522042),(1356,16644292638),(1357,8191142586633432547467),(1358,4746311655727807407251948566659086),(1359,11879653521),(1363,1004406083547447435),(1371,113810125045910),(1376,136904701575369),(1377,16779059407),(1379,3383631),(1380,34155733468823776722681870),(1382,3416411),(1390,9224358427989453955211),(1393,12685058214),(1394,127005338452110),(1395,34156139261156903793066016),(1402,8670987641972487217325),(1411,12550660243),(1415,3481969),(1417,1135030266030686301),(1418,1126029113016426669),(1419,1080987070167130256),(1420,3383659),(1422,122608097247379),(1423,70730351783723065270190218),(1427,3579078226246335963158),(1438,72846488503903778604712080),(1441,103915594293390),(1446,1121530462668038296),(1448,7637740263871517638790),(1449,8855491084563197567006),(1450,13577366650333239574576),(1456,7084401006900703273116),(1457,1058442131310518414),(1465,8191075032088930558091),(1468,1013431976446238880),(1470,76170628670473784838586524),(1474,11342651527),(1475,119310837670022),(1476,12987016787981636993041),(1483,10551929440923711389721),(1485,12147957907),(1487,309504657042854804172140847118),(1500,96218610016398),(1503,29319698112917294823981078),(1508,515043509127709532471063355532),(1511,8191142586083274047633),(1514,29319698112943136233275424),(1518,76473782561672416254722225),(1528,9335061411529963667552),(1536,9335119977016817238189),(1537,8265123242997524987979),(1543,136904701575337),(1544,136904701657257),(1554,1121530463808970968),(1557,8671005664617535496397),(1568,240186966941230169821418872849),(1569,15503401095),(1570,136905573965977),(1572,75566571647587286204924108),(1582,9224218816401005338781),(1588,9298167939323516395550),(1592,999887088878035086),(1596,136905372786904),(1597,4503239689706928515274841466798220),(1599,1013431975707648145),(1607,1121530463137849522),(1609,27808651527870649867649046),(1613,1121528813870399654),(1614,76171551088751611135893706),(1617,10551893412126692392977),(1620,9150638968849547518027),(1626,13577366650333239771216),(1633,12765561280206010277917),(1634,13892837519),(1640,15503532182),(1641,14020088509751939129436),(1654,15772401883),(1655,1085495065290580110),(1659,309514329630174497402702397472),(1663,13892706443),(1667,29319845686869884500394006),(1672,1013423729169260689),(1674,9298244509318174744777),(1681,37782916796570231252451357),(1684,15571149026),(1687,4464548965583463874585),(1694,11806479192865622130720),(1696,11806479192865622065184),(1697,139104932921525),(1700,136903694917813),(1702,9335178530961013186717),(1703,1139539913106366621),(1704,16980467934),(1714,5050916748228279694518374927654944),(1719,999913480378474635),(1720,9298244509318174679241),(1722,1116994972370542650),(1728,1085463728873414795),(1733,119861331779730),(1737,8633913992245169733770),(1741,1044962122311000233),(1745,29319845736440270149992480),(1756,9799024774),(1759,8265082710607321956496),(1761,8633913992245169840270),(1762,15503581334),(1771,594278926894230729243063615630),(1776,127004264513674),(1777,576949579732901759349121204358),(1786,37782510941182860168790047),(1795,8191142586633432514695),(1799,9224218816400871252141),(1800,810742502202261534),(1803,97868280176775),(1807,1892530),(1809,1040455772562309254),(1815,1139539913509036205),(1818,8264857502583775559738),(1821,122609438769182),(1822,12322906976431257542726),(1823,122601586933790),(1824,788217355763310608),(1827,71032730812578761746538634),(1828,1121515067424448672),(1836,6457072074813548388382),(1837,10604142622),(1847,136354878177310),(1849,1103504516803109038),(1850,130303873360038),(1851,12987016787981905813536),(1854,15436333086),(1865,1117015863091470423),(1866,9335178533706839466141),(1869,1080981022584717456),(1870,136354475475033),(1874,874062140669395314921765167178),(1875,1053965468308422745),(1878,96768768655499),(1885,1058472916629209118),(1888,70730351783723065471516810),(1889,8191106557836413485191),(1892,1008911880251736097),(1893,67707852726712808970059920),(1894,123159866613912),(1913,309519165923789313519502458912),(1914,999887088878067859),(1919,1121530463741403286),(1927,122056529404051),(1929,8191142586633432572043),(1933,96217938935946),(1934,788217356098846858),(1940,128658095644851),(1947,8671005664617468125323),(1949,15033327712),(1955,13355924648408021327914),(1959,128103306305670),(1969,124806650757288),(1985,1040427732599791755),(1986,34155069282443883503075345),(1991,708177872841491411418101317646),(1993,96218677174407),(1997,76171551088751611135533226),(1999,15503605935),(2001,1040455772562333830),(2005,1040418382992457758),(2009,1004423126850265222),(2012,11745435798),(2013,136353266982990),(2015,1008905284121591904),(2024,11946631306),(2025,1035926881885814886),(2038,130307631472813),(2049,8191142586633432547473),(2051,2535581004225145997741678519263246),(2052,932341891634380939),(2053,1040455772562309263),(2055,1080987066072694873),(2057,999886538987937931),(2059,136905574064281),(2072,1134990677303369817),(2082,66498926925102680015872140),(2087,69823805015482679726301350),(2094,136351522848936),(2103,122606217510990),(2109,1085497268072161446),(2112,16644685902),(2113,15436824666),(2115,16913318012),(2118,999886538988011673),(2122,16644964464),(2130,9298140900131283918875),(2131,132502896582795),(2151,127008761061545),(2153,15705358442),(2159,16108011632),(2160,15436316700),(2161,837753100084912186),(2162,702645111263797276),(2163,5756068766866727477337),(2177,1053925883809448025),(2179,102816350814342),(2180,9150666051479267565736),(2181,806231204919697542),(2183,1892528),(2189,12987070831177367224352),(2201,76171551088751605766504582),(2204,1008911879848984609),(2211,56825306493165181198278796),(2212,8486367051903113371681),(2224,4462655056206179551408873255616652),(2228,309519165923708233881460408337),(2229,702645114417717281),(2230,80273879416966),(2234,11812552846),(2236,1053944578527314058),(2238,11812520075),(2243,27808651527885493341773846),(2244,16174686381),(2245,16174686353),(2246,10671497359),(2248,864778000343957537),(2253,1892519),(2254,1892502),(2255,8855419053355559501905),(2256,109412398870107956041179215),(2258,15571148998),(2259,8855364983771751915550),(2264,7342856270845887489854323978526750),(2266,9298240005718076661856),(2273,136904701427881),(2288,10588994084000791724064),(2289,309512515282083774287235506190),(2291,1892401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b2036c25300d9 0x1b6036800704a6 0x1c2f285d30165 0x82089c5a700da) (w 0x44c7238a19096e 0x1c0368019049a 0x1e00285a70b52 0xf2010c01f1439)) (q (w 0x148c12680211432 0x1b0435b4021800e 0x153c079914680db 0x44e7618b5081e7) (w 0x17b209ccf630745 0xefc2e683270806 0x6763d087e3077a 0x1cfc53b839916c1))) (q (q (w 0xc3a48a390762 0x3720e5c24f1cea 0x3fc8ce40dd9c5e 0xb8416f8a2c849b) (w 0x76c44a42578032 0x26aa0edd16b1092 0x153c00c425da292 0x25604a801884bf)) (q (w 0x2ec05e8267007d 0x98625880d8807f 0x119a100c20112a9 0xc2131c5fd10b6) (w 0x1ec0e34031804a 0x1247398708838f 0x21dc24f8e9c84cb 0x62133c87b2062)))) (q (q (q (w 0x1c220e5c61f0396 0x99e2858e9d04ce 0x441a135c6f1036d 0x17c473940cd819a) (w 0x91a142c7490672 0xc1394185830a 0x21dc4338df50517 0xa3e133887b10f2)) (q (w 0x403c20c80b113d5 0x6dc6b2801d07ce 0x144c43884ff0de2 0x3a7428587490006) (w 0x21ec43c856710ee 0x16c443a866504ce 0x94c0db40b1851e 0x5b437884cb10d6))) (q (q (w 0x11fc4bc81690372 0x142c3a48513062e 0x3a74332803510ee 0x21ec05890e3051e) (w 0xa1438440b181f2 0x21ea07cc4ed061a 0x25ec3f6416d830a 0xa161be85bd030b)) (q (w 0x27cc0d581c7034d 0xa140eb85d10f42 0x1bc428081b70d46 0x21ec288886910fa) (w 0x219c2d6887510ee 0x3a7405885af02da 0x99c001887106fa 0x439c68341c790de))))) (q (q (q (q (w 0x21fc4bc813d02ce 0x14040db8c0f0d46 0x99c43d88770de2 0x16bc0b688670b5a) (w 0x3a7428585130162 0x2c60e38665062e 0x1c2429f8aa71e35 0x352418680f9160e)) (q (w 0x1160248265008a 0x145474e83350ba5 0x1b8c2e940f98162 0x5c40b9822e82cf) (w 0x3cea0b6c0cd12f2 0x1dcc08f40f981f2 0x43941c4866b0f46 0x16cc45f804100d2))) (q (q (w 0xc4a2801b0e92 0x144c4738979027a 0x40c402483170196 0x260c2858e9d0b2e) (w 0xd0a08fc0b10a2a 0x239c4bc811f0372 0x12418b80cb0a26 0x142c74e80b10a2a)) (q (w 0x5b62ac816c823f 0x32c4738597023e 0x142c28a80490a26 0x47e07c80b11d3a) (w 0x26d43ab834d1a79 0x10fc331859702ee 0x27cc64981910f42 0x4144fd814f09fa)))) (q (q (q (w 0x145c4d388ed0a16 0x5c649789970a1e 0x261437881cb036d 0x142c3248513023e) (w 0x5ce07c8e9d08da 0xd428585131f7e 0x64608f8e9d01f2 0x1a5c3ee80c9019d)) (q (w 0x227c3628b131986 0x26d41be8997134e 0x12c40c981628193 0x1c34384822d0c3e) (w 0x3a9a0b1c34d0692 0x64e20c8c030bc6 0x4c00c81f114e1 0x5bc13f81a91352))) (q (q (w 0x54c0a8848100e6 0x150c23084670886 0x2b1c53481930a7a 0x3240b18d3d0f42) (w 0x13fc27e86f1036e 0x143c28b89a711da 0x16c44b8892f132e 0x3efc14981711186)) (q (w 0x252401a850b0a26 0x2c407c89850006 0x47c0c889b51d3a 0x2fc460085708027) (w 0x6e412984ca8193 0x6dc13981519c6a 0xd544cb89850de2 0x3244da89790006)))))) (q (q (q (q (q (w 0xc5c28585131f7e 0x3a7407c80350026 0x93c12a4013823e 0x1cc00c8b630193) (w 0x1e844f981ab06a6 0x58c2cb80151a7a 0x3efc3788293036e 0x142c00185131292)) (q (w 0x269c47680f91d3a 0x16b44b8850f0a2e 0x4c2d788c3020a 0x47c49789850162) (w 0x2c4607826a8163 0x47c4c28e9d0a16 0x165c0b68fbe8163 0x3e40588513023e))) (q (q (w 0x32c2858e9d0026 0x4e74e850b0162 0x27145b180670635 0x1a3c720824f1686) (w 0x19e00c80a10b62 0x26143788173036e 0xd43569139038a 0x3a7407c850b0a26)) (q (w 0x47c0098003137a 0x1ab40ad89788143 0x144c18b89bd0312 0x142c01a80a10006) (w 0x28600980f91d3a 0x144c72482eb1f7d 0x2842d789bd0152 0x3e408f8013038a)))) (q (q (q (w 0x15fa009ce9d0a16 0x1f7c1a68d3d0072 0x5dc0aa86630eae 0x461c4f9843f0f42) (w 0xe608286ff13f6 0x29cc4c6815f0031 0x1243a4859f131e 0x251444d83890ae6)) (q (w 0x4f40fc85d30006 0x32c06688e712f2 0x260c4b688bf132a 0xbc2858049008a) (w 0x169c2d485ab0046 0x1bbc00980070b9e 0x2861ca8708808b 0x440a022c6cb0089))) (q (q (w 0xeec15787a100ea 0x189c1a8826f06ea 0x177c02e894501ea 0x4cc4b68003000e) (w 0x169c4c980491306 0x4c3a480450b52 0xa465486fe8153 0x1146ba89f109fa)) (q (w 0x16a44bf85ab006e 0x2c600985a71346 0x8c4f385ab0515 0xd542d385191346) (w 0x146401b81050162 0xde00985ab0152 0x2a6003806900b9 0x2c62d380490006))))) (q (q (q (q (w 0x13f40bc918704e5 0x8c14b802909fe 0x169c05f80b10b56 0x8c2b080710006) (w 0x4c2d380450b56 0x81413189d48197 0x5e456687c504e6 0x13fc27e87730eee)) (q (w 0xa5c13f80290356 0x16ac011802f0a16 0xc2d380bf0162 0x32c2ee820b00e2) (w 0x8c01785a70a16 0x4c001805d0b56 0x13f401c40cb808a 0x25cc47089291286))) (q (q (w 0x145c2d485b50196 0xc05881050a1e 0x142c289847f0526 0x11401b80bf0e92) (w 0x6aa01cc0130b4e 0x420c14b816323c2 0x26644d2892d128e 0x11fc149803911d2)) (q (w 0x142c3a480030a26 0x41428785170046 0x169c01b80bf0162 0x20fa01cc013008a) (w 0x1774587820b01de 0x2d4c69e82590f4a 0x9fc0148163119a 0x22f445888c5005e)))) (q (q (q (w 0xc45c805d0b52 0xa4c01185ab11a6 0x2fc3a4851308fe 0x8c2d380710b4e) (w 0x142c01c85ab116e 0x2fc058850f0a2e 0x4c02285a7006e 0x11fc46a89788073)) (q (w 0x144c18b80b300ba 0x2fc3a48003000e 0xdc01c80cd8b4e 0xde02280130a16) (w 0xdc01cc44f10ed 0x21dc28080ca81df 0x16ac43385a710f2 0x4c2d4803710ea))) (q (q (w 0x142c07780cd01de 0x80201bc0450026 0x146400985ab0006 0x2a72065c0370036) (w 0x1bc44a68029052e 0x249400185a709fa 0x16ac00180a70376 0x17742b0801b0b52)) (q (w 0x474285802f038a 0x32c02280130b4e 0x962053c03703a2 0x144c0e7847f03ee) (w 0x11405f87490006 0xf7c1ec85a70196 0xdc0e285dd014e 0x4c2d5850b005e))))))) (q (q (q (q (q (q (w 0x4c02280cb019a 0x113c00d40a78a16 0x21ba065c0a7006e 0x3340148297153a) (w 0x13f437885011102 0x17742b0801b008a 0x142c0178037038a 0x16ac43385a710f2)) (q (w 0x4c2d480a710ea 0xe6c31340138196 0x11607f866e806f 0x265401b889b164e) (w 0x9451282af003a 0x264c00985b3117e 0x1244c187490266 0xdd475240a78b9e))) (q (q (w 0x226c2b48d2f0b76 0x26344ca841d11c6 0x4c51282af003a 0xc5c00189451326) (w 0x260c053906f0092 0x29e2e787490266 0x353c82e90cf221d 0x32e10689f1055e)) (q (w 0x37147cf83190231 0x27c406580190062 0x15ec45688270ac2 0x292454b8b271bea) (w 0x173c2d980130dd6 0x22b2018c0a7020a 0x9cc59380d5006e 0xd5400186eb1492)))) (q (q (q (w 0x2a640828031004a 0x29c2e780130b66 0x1abc1f28414804b 0x277c188825507c6) (w 0x13847cf808f0596 0x136c6f0824f06d6 0xc64ec841d0032 0x14018919b0d0d)) (q (w 0x27c452484db1bc2 0x4c37585b12102 0x1601280a70b9e 0x173c0028317041d) (w 0x1bc41b589d0800b 0xc600c80259326 0x138443080730785 0x164465181ab041a))) (q (q (w 0x1fb400c809d0ef6 0xc44ef85cd091a 0x173c00986f113a2 0x234408285ad12fe) (w 0xc64c980050b5e 0x944ef81850b99 0xdf437889d10032 0x4c49e8031002a)) (q (w 0x25fc00189550b9e 0x164c980050b5a 0x64012c3171f3d 0x1437889d10063) (w 0x122002c5cf1326 0x1bac4f885cf0062 0x2532002ca8b000a 0xc6001818b08ee))))) (q (q (q (q (w 0x1401881eb1515 0xde37889d0800b 0x142d385cf0491 0x16ac09a801a813b) (w 0xdd44fb8f46814f 0x3d431385df04de 0xd443738133028a 0x26340018007128a)) (q (w 0x264c024898312da 0x16ac2d387490036 0x27437780cb8b52 0x479c33040cd800a) (w 0x15bc03440ef86fa 0x279c4d180ef127a 0x8c2d3800701f3 0x16ac0a2895511a2))) (q (q (w 0x16ac01b80cd0402 0xc002809d0196 0x3361f291a4806f 0x27406586eb006d) (w 0x12c002c039000a 0xde37780490ba6 0x2c9c02080691135 0xd405889850b66)) (q (w 0x69400280131306 0xcf408c40398092 0x171c25785490cde 0xc5c002846d0b96) (w 0x94458e404b8092 0x1419e83430232 0x5b40248317034a 0x69400280390096)))) (q (q (q (w 0xdc02480450092 0x1163a4823a8073 0x2d34176404b800a 0x14058c46d013b) (w 0x2974258828c8197 0x442c7cf411d8b3e 0x69402080191b8a 0x11fc0658071000a)) (q (w 0x6943a485b30096 0x47e0028037006a 0xd43a4823b0601 0x96c2818178826b) (w 0x30c08c4145834a 0x35041be8047123a 0x9cc8f1814f0346 0x1dcc537875b034a))) (q (q (w 0x4140d589f30f42 0x11c0cb892c808f 0x4140d589f30f42 0xd5c14b81450316) (w 0x1c4014813509ce 0x47c01185a9000e 0xe401b81a5000a 0x172c0718d8a808f)) (q (w 0x16ec4cb40c38b2e 0x30c06a8b1304e6 0x4f45cb89f30fc6 0x10423f806912f2) (w 0x4c3a485b30096 0x1401a8039034a 0xdc023831706aa 0x1401a80470152)))))) (q (q (q (q (q (w 0x104c0724047806e 0x13346a18ecd0a8a 0x143a4854b0a26 0x235c86f40a98b4e) (w 0x2d342c3860f097e 0x63c4d589770b06 0x169c2d680130182 0x2a2071c00508da)) (q (w 0x1423680e3013a 0xc44647409d8b4e 0x1d24202833b0b36 0x122420981008153) (w 0xcec2668ecd0e0e 0x1d240548fd30a26 0x7ca071c5a7000a 0x1eec86f82e71f0a))) (q (q (w 0x25dc1be8019088a 0x41400280c1126a 0x2b0408040e58de2 0x10a42a881e90ce6) (w 0x47e3a484090bc6 0x37c08c82a51f25 0x646e284e11f3e 0x236403c40df834a)) (q (w 0x34f40d580c71252 0x1fb43d4877b0eca 0x4840828149177e 0x1cc064801880f3) (w 0x86c13c8d80818f 0x10c1bf81650f7a 0x17dc17185a7000a 0xdc0d281250bca)))) (q (q (q (w 0x25dc00c800500c6 0x4c2d389ab0b5a 0xd240378a528087 0x1e4067814d069a) (w 0x173424687ed177e 0x26dc1be804321be 0x37c4d5893512ee 0x4c07280e30526)) (q (w 0x16b429b8105000a 0x27400a85a70442 0x11c01b80390de2 0x38c36b83628087) (w 0x10c0b686f1000a 0xdc0028047013a 0x9ca01cc0390de2 0x3b2a021c1a51bea))) (q (q (w 0x167c17a8c79081a 0x203c0504047800a 0x28c29c85e5053a 0x3c6c00c40638626) (w 0x1e62ef89ce80df 0x17443d08b192362 0x22fc139835506fa 0x139c46988bd1172)) (q (w 0x16cc011804b1c22 0xd401c8ebb1182 0x2652050c00502ce 0x10244bc801d0186) (w 0x4cc4c280a9062e 0xd43a480491306 0x59c02540a3800a 0x102405989ce8187))))) (q (q (q (q (w 0x2f5206fc167019f 0x18642cf8481019a 0x2b22066c0050026 0x9d406689e1018e) (w 0x32c06f801d01aa 0xd4061841f0026 0x2842d5800502ce 0x14f4036872c818f)) (q (w 0x1e48d0406d8e92 0xdf42e887a11632 0x5444bc4079925e 0x26bc03c8355062e) (w 0x26d406789ad008e 0x30c20f80c70196 0x8840028167006a 0x1b203cc0a10b56))) (q (q (w 0x20bc20c892906fa 0x10242f1819f14d2 0x15c00e87e30fca 0x25c4065832f1302) (w 0x30c20f80a300f2 0x8840028167006a 0x317202bc0a10b56 0xdf4472892d062e)) (q (w 0x1ea42e883750712 0x11c4cf85cd0fda 0x4c3a480cb134a 0x251c2d589971c7e) (w 0x284061841f00ae 0x59c01c8005006a 0x1e62d3804680af 0x239445b8fed0501)))) (q (q (q (w 0xe241be883f0032 0x1ea458785d1121e 0x23340a487ed0fce 0x2744698079234e) (w 0x14dc2fd80c101c6 0x22fc7d585a71186 0x16bc45c80050b5e 0x15e0b3803900ae)) (q (w 0x1e602b80391cf9 0xdf4534882f00d9 0x24d43f187e5083a 0x1bc42b3911b12ee) (w 0x2cc2f290d3210e 0x3c6a036c5e50266 0x136c32c8019146e 0xdf467b872f059a))) (q (q (w 0x67c02486f1126a 0x1f9441785670e92 0x1b400990872236 0x1d24022847f0026) (w 0x8848418005006a 0x11423f80570196 0x59c00280350e92 0x16ac0e680790b56)) (q (w 0x39f2036c05700f2 0xe403680798b5e 0x2c4469405780ae 0x3aec4618005003a) (w 0xd43a4804b08fe 0x16b471d85a9000a 0xe402b85b102ce 0xe402b85b11cfa)))))))) (q (q (q (q (q (q (q (w 0x2a202bc6cb0073 0x62a036c005006a 0x8545e440a183a2 0x1ac2ee852b0a4a) (w 0x28c05082588147 0x73c017806d0b3e 0xe40e289bd2322 0x2860028057006a)) (q (w 0x28cc26984f12089 0x2a2063c06b03ee 0x1401a85b1019e 0x44e40e28066819b) (w 0x10ec51840678b56 0x1d2418b8f9f02b6 0x7ac06580cd00ce 0xd40c580450152))) (q (q (w 0xe42d58189000a 0x26f202bc0570142 0xe402b85a70b5e 0xc40f5876280af) (w 0x29c01c80570036 0xc600180570072 0x14018811d10fd 0xdc01a85b30096)) (q (w 0x32c4454039800a 0xf6c204801d0097 0xe42d880c3083e 0xd4018887910f6) (w 0x2c200ec005006e 0x222a01cc005006e 0x21ec43b80390086 0x21fc0188879048e)))) (q (q (q (w 0xdc01a88670186 0x21ba01cc031000a 0x1744059888b06fa 0x107c43884090196) (w 0x1401b80350186 0x21d42e687ed0f52 0x221412380390b62 0x4c018887b003a)) (q (w 0x368c2b3804a8087 0x220c20e8e3d0a06 0x107c3f18ac70086 0x21d4061848d0b9a) (w 0x7444280390b62 0x91c43d88770026 0xdc01a803110f2 0xc443b8557000a))) (q (q (w 0x30402380a8803b 0x1401b801d0b5a 0x64707886e8073 0x2d541ba837d059a) (w 0x1f9c3d48b0f0ba2 0x221424685cd0fda 0x220c04e888b0072 0x1d2406080a9023e)) (q (w 0x21c443d80050026 0x16b443a8037048e 0x155c2fd8031003a 0x4e001803110ee) (w 0x21e443b80ef04e5 0x16ac43380231116 0xc443880130b4e 0x1b044168cd2803b))))) (q (q (q (q (w 0x187c8d087051632 0xb423d88850bbe 0x28c27385610b82 0x740e281cf00da) (w 0xbc3a480291106 0x8c44588790b56 0x2fc02e85a910ea 0x4c2d38031006e)) (q (w 0xc443b8557000a 0x17e488440058006 0x38bc7cd83aa8027 0x2c542398b42803b) (w 0x1d2413d801c805b 0x16a400385fe803b 0x242758e228063 0x260048e22806f))) (q (q (w 0x59c12783110681 0x10e2b4857a8073 0x2a2c49e89a3115a 0xe2a023c0490dd6) (w 0x138423f8319054a 0xe402380351f3e 0x640b38749049e 0x12e0b3863e808f)) (q (w 0x33ba02bc16706d5 0x19e2cf861908de 0x4022023c0470b65 0xa1c4f9804d0d76) (w 0x179411581a7068e 0x287c07f802706ba 0x2e6c0688311069e 0xcc0b380050e92)))) (q (q (q (w 0x1984166878c80db 0x4dc457409d8482 0x2860b3889d1bea 0x1d8c05080432105) (w 0x27c401a847f0c66 0x640b3874900da 0x8842d980470092 0x1d247f68d4c8087)) (q (w 0x433c2078bdc808f 0x3e7c27083a106ea 0x11c82e8b85013a 0x29242bd85610dd2) (w 0x59c3a486eb1516 0x6401c80570316 0x1b654b8049000a 0x371423f876904a9))) (q (q (w 0x10401a845b1f3e 0x1d24127803900da 0x27c4036c01902ce 0x1c204ec5b30086) (w 0x1242bd856105da 0x1143a4803508fe 0x10c036809d0c66 0x1243b181670b66)) (q (w 0x420c2d9804300da 0x10e2d9804300da 0x9146cd8269209d 0x1d24204801d08fe) (w 0x19c23f401d82ce 0x59c01a87490096 0xa540408d9280cf 0x180c40c82b50406)))))) (q (q (q (q (q (w 0x14a40cd87070c02 0x8e4289833b0116 0x640b385b300ce 0x36c253406d800a) (w 0x122040c0bd0bca 0x11fa04ec0430d9a 0x19c036801d0192 0xec2d980190e92)) (q (w 0xd40218a2d052a 0x11200ec167013a 0x1afc040406d82ce 0xb24042806b16c6) (w 0x7403683c308fe 0x28b414a809d006a 0x1d2402181c50076 0x59c2d980050032))) (q (q (w 0x62021ca99003b 0xab4225406b8072 0x3aec0e984e10112 0x19c0358e1102ce) (w 0x7446185b30032 0x39f40b38043006a 0x20c4614043803a 0xc0b38043003a)) (q (w 0x641f88004803b 0x19e4f88043803a 0x107a022c167008a 0xd400e8045026e) (w 0x1b6021816700ce 0x1450f84db0155 0x1c54040c04902ce 0xd4022841f0086)))) (q (q (q (w 0x19c0b38019003a 0x421c0ca85bc810b 0x20c17089a92106 0x9e42078175058e) (w 0x2041a18eff011e 0x12400280190222 0x19c01a8045083e 0x16c4021808502ce)) (q (w 0x1b60368b13003a 0x103c06e80610101 0x6408883431dfe 0xd4022841f000a) (w 0x10c042816700ce 0x1d8c036801d0b62 0x9200ec0490086 0x6400e802582ce))) (q (q (w 0xd7401383a88087 0x63418985e5072a 0x59c3a482350472 0x15ac01685e4808b) (w 0x9dc0b387490166 0x1140b3874908fe 0x11602189f0805b 0x385c31c81690455)) (q (w 0x59c00280b3062e 0x6401685b280c3 0x12ac030402d803a 0x18c23f8277005a) (w 0x59c3a48045006a 0x76021801d0032 0x59c20489c5006d 0xb600e85ad0032))))) (q (q (q (q (w 0x44247b182e10f19 0xda021c24f00ae 0xb8427040379ec6 0x16b400c806b006e) (w 0x11600e8005002e 0xb9c12186871031 0x640b38233048a 0x11402bc01d0b5a)) (q (w 0x5e00e8005002e 0x24f44688b9f10c1 0x106c2ae813d0dd6 0x5404f8e17060e) (w 0x3a54756858f1b7e 0xb8c59e869b20f6 0x1242d781670e92 0x742d689c50316))) (q (q (w 0x93c12a80731fda 0x11a022c0050032 0x11e00e80190b22 0x277c4ec875910c1) (w 0x11c00a86eb127a 0x10c51680451352 0x1242d780190316 0xb400e85ad006e)) (q (w 0x1572016c01700d6 0x8a420d816100b2 0x2b470f81b30632 0x1d2462186fd138a) (w 0x16b4002801902ce 0x1ac01b802d003a 0xb600b801d0b5a 0xde0b385910985)))) (q (q (q (w 0x21844ef837d1f09 0x3eec375893d11a2 0xf5c33e8037002a 0x1a1c20784151f66) (w 0x3e8c07f8e1f09c2 0x62c6688b85088a 0x742d785ad02ce 0x6412282330092)) (q (w 0xb400b8057000a 0x742d6802d0182 0x4e42a88450802b 0x59c3a48f630432) (w 0xb600a89f0802f 0x27cc3bd87e303f9 0x7cc2478ca300ee 0x1242d68771006f))) (q (q (w 0x18aa022c015003a 0x7b414387071526 0x144c1e0833b0a62 0x7400c8167046a) (w 0xc647e84047800a 0x287c0b382f9045e 0xb9c3dd4057800a 0x640238057002e)) (q (w 0x103c40a4059803a 0xc64092822501d6 0x3ee41a18345002e 0x6450f801d02ce) (w 0x1143b14017800a 0x28b400b80ff00f2 0x1242d7804700b2 0x5e00e802d002a))))))) (q (q (q (q (q (q (w 0x153c5dc8a8108f9 0x123c620404580fe 0xdc42c85010a0e 0x1bc44bb87bd008a) (w 0x1d242cd85ad0092 0x5400b85e50bee 0xb450f801d02ce 0x16bc73e80050032)) (q (w 0x1243b1801d002a 0x1bc412e4017802a 0x12400a8017005b 0x18e200ac01d0b5e) (w 0x8ac11384b90aa6 0x434337401782ce 0xc5c56e8e17002e 0x1400c81670e92))) (q (q (w 0x560018015003a 0x8c02486eb01f1 0x1c0b385a70052 0x59c02e818b002a) (w 0x542d58a99002a 0x10c1738212802f 0x166437e8100803b 0x5c29785dd0b2a)) (q (w 0x59c02e8207005e 0x8a200bc015000a 0x59c1888319008a 0x1c201bc015000e) (w 0x8c2d385ab002e 0x9400bc003002a 0x1a409a856e804b 0x2cc18b88d512f2)))) (q (q (q (w 0x169c0148023000e 0x62003c167002a 0xa247e84025804a 0x2cc18b80f50bca) (w 0x542d38167000a 0x59c00a805d0087 0x5c0988025002e 0x1e0038042802f)) (q (w 0x59c2d380290039 0x110401c80150062 0x7600b818b03aa 0x7480b82f11201) (w 0x540b380050062 0x964f8801d8032 0x6c02b86f10651 0xd423f8019002e))) (q (q (w 0x169c0b386b50e92 0x11ea018c005002a 0xbc29785dd0c46 0x144808017038a) (w 0x75427a4039802a 0xe43158037078a 0x240400b803500ba 0x7401885e50bc2)) (q (w 0x9400280150b4e 0x174003801902ce 0x2a64003c167002a 0x96200ec0150b56) (w 0x59c2d380290cfe 0x17742d580070046 0xbc002801d0a5e 0x39f400b81c5002a))))) (q (q (q (q (w 0xc00a85ab000e 0x148a003c453000b 0x3fc6e24015800a 0x761b58018802f) (w 0x6bc0d140238b9e 0x5c4fd877314de 0xa60028d50804b 0x2602017c0ef1369)) (q (w 0x3146e2403181de 0xd61df87a113e6 0x80201bc0050e95 0x8c84a4039871a) (w 0x12340ce868c8087 0xb440f286f2808b 0x17441bc8377008a 0x27cc2b28b0f0f42))) (q (q (w 0x27ec6838bbf0eee 0x116246814f0bf6 0x23fc4bf89b3049a 0x292454b81dd1386) (w 0x209a021c0430b9e 0x173c021802508aa 0x965248019152e 0x6fa021c5cf0029)) (q (w 0x126c5c480350a22 0x1ddc58785fb05b6 0x15ec2b189f30fc6 0x1440798448806b) (w 0x37141648d9300b6 0xd4430808d15ca 0x270c0d2824f0092 0xdec456837513b2)))) (q (q (q (w 0x644f987a10ba2 0xd412680d6806b 0x9484a8a971366 0x77402181a50046) (w 0x279c2358ac28047 0x3714490403586fa 0x1e844f989fb01fe 0x2a5c0ee80350ba2)) (q (w 0x292401285cf0046 0x9604c81ee8047 0x1102011c0230315 0x6c3758a8b0072) (w 0x7540ec81a50076 0x2b8c0cc4035800a 0x153c02d80650892 0xb246c98ae51b8a))) (q (q (w 0x173c01a4039849e 0x23401c40358046 0xe60e28a2d0032 0x8c00d80350b01) (w 0xd60028cec8047 0x10e24185790b79 0x3e0a023c0130031 0x4c010822b00b6)) (q (w 0x17c6c940138032 0x8fc023402195ca 0x93c0738db8808f 0xe476440578032) (w 0x173c0d680228073 0x140d64023800a 0x3f40a581ce80b3 0x8f202ec005038a)))))) (q (q (q (q (q (w 0x27c2030c019000a 0x429440940238046 0x18e4da898110c6 0x3124607866909d5) (w 0xf2432780e903d2 0x19630c808b0812 0xb4a033c33b0e0d 0x18642cf806705b2)) (q (w 0x1a622c874a80cf 0x101a033c0670045 0x19c30c8c2500d2 0x1a60028023007a) (w 0x24b449480af126d 0x1ea41668d41108e 0x280c08087ed01da 0x1a42858d7100c6))) (q (q (w 0x19c24084c501a6 0xf403281a5000e 0x29401140638046 0x12c4383406580c6) (w 0xf4031806505ba 0x265a031c0230c32 0x2782017c92f005e 0x5c5df406581de)) (q (w 0x19e1f08928802f 0x19c032848d0061 0x147c00c4031a33e 0x24dc16884090a76) (w 0x2c6441791a1070a 0x1f8c3f282230f52 0x1bcc2de87ab0fda 0x24e42b382730f5e)))) (q (q (q (w 0x24c446c893f1252 0x17ec01186f5034a 0x140400b801880cf 0x271c48180450092) (w 0x1940a780ef1302 0x5e01186f500ce 0xffc2018cb50841 0x69a022c7b30302)) (q (w 0x140403d816f03c6 0x1143d781fd0a22 0x280c2de80430aea 0x27cc5638b0f14b6) (w 0x1e843d287a70f52 0x26944cf837d0ba2 0x24b4474899912de 0x1bd40178031002e))) (q (q (w 0x18c01e80070bf6 0x7dc19b40178046 0x1c2017c01907da 0x5c2e98007034a) (w 0x4f40d88032802f 0x2d8c5dc847c8063 0x10e10489aa8067 0x5e00b803d00b1)) (q (w 0x370a022c4b11889 0x207404d81070226 0x175a031c019000a 0x142ec4065800a) (w 0x1a600281c080cf 0xee2035c0050379 0x145bc406d800a 0x1e60028c7e80ef))))) (q (q (q (q (w 0x30aa03dc00518f5 0x1424b407f800a 0x20e0028b7c8103 0x157a042c0051e1d) (w 0x14760408b800a 0x23e0028de2811b 0x3bd204cc0050e9d 0x146eb409b800a)) (q (w 0x286002824a813b 0x404a051c00506c1 0x1433d40a5800a 0x2a600281de814f) (w 0x2dca055c0051535 0x1452840ad800a 0x2c60028f36815f 0x26e2059c0051add))) (q (q (w 0x1484640bd800a 0x3060029002817f 0x7ea061c005163d 0x1419040c5800a) (w 0x32e002830a8193 0x70a066c005179d 0x1478940cf800a 0x34e0028c7081a3)) (q (w 0xfd206ac0050a99 0x141b440d7800a 0x376002821681b7 0x4ba048c0050121) (w 0x1408740df800a 0x3960028e0681c7 0xf7a002c00504e1 0x37406a83910106)))) (q (q (q (w 0x39e13c801881ab 0x62074caf50031 0x3c7400c40ed9a22 0x3d6251801881e7) (w 0x62047c08f0031 0x2ac00c40f98b86 0x2c605880188157 0x6207ed0a70031)) (q (w 0x11f400c40c18182 0x3260648018820b 0x62083c4d10031 0x46c00c40cd819a) (w 0x44e1d08018821f 0x6208cce590031 0xc6c00c411b87e6 0x3460688018823b))) (q (q (w 0x62078c0f10031 0x8dc00c411f8d3e 0x49635f80188243 0x62097cdc30031) (w 0x87c00c40df81be 0x39607280188263 0x62012c0250031 0xb5c00c40338066)) (q (w 0x6601080188267 0x1aa010c6230201 0x3d8c004406b8216 0x7840ab806a8217) (w 0x14365803a80d7 0x1e48c84005838a 0x14297817d039e 0x25c64e8210800b))))))))) (q (q (q (q (q (q (q (w 0x33a03cc71f085a 0xd7c02e40978416 0x84386405d838a 0x22da010c1ed008a) (w 0x4d60018925002e 0x230a09bc16b156d 0x1812044c0030112 0x1740914139a312)) (q (w 0x48e24e867280bb 0x48c25280e90201 0x3e41e981b52266 0x102436380790792) (w 0x254035913880f3 0x37a035d18d038a 0x462c06d409582ba 0x18446140db8976))) (q (q (w 0x186001802311a2 0x37e001802308b9 0x37c074c10f2339 0x37e4f8804713e2) (w 0xc091c0231531 0xd642df892e827b 0x1e843d38a0914b6 0x6841838375077a)) (q (w 0xad458b80fb1c3e 0x120405b821d013a 0x2cc37c82cd1d3a 0x197c088826f00a2) (w 0x29848bc812f0032 0x466c0c58127233a 0x37c00a813d198a 0x45b206fc00313e2)))) (q (q (q (w 0x331404980f3026e 0x5162e98014826f 0x24e04985f722d9 0x42083c125020d) (w 0x23ac48288ef200e 0x33fc1188073004a 0x1c02c80708023 0x16848b040258ba6)) (q (w 0xcfc06c821d0962 0x97c3a380270222 0x14c2138ab7075a 0x32c055810700be) (w 0x19c404c80f50016 0x1c09b80150bca 0x174c0128cc50082 0x4ea029c0df0006))) (q (q (w 0x3dc05a80b70a52 0x11242568131094e 0x45e432f80e70166 0x466c099919d14c2) (w 0x24fc139892c80e3 0x1340c340b58006 0x4a409580310342 0x22404e840f0e16)) (q (w 0x97c1d681211822 0x112470f83110432 0x9bc07380c900a2 0x197c8bc801901fe) (w 0x2d4001919d14c2 0x466c03c80590092 0x37c01e8053000e 0x32618c8e1e8063))))) (q (q (q (q (w 0xc411880890022 0x1640248041016a 0x14c06f803d000e 0x3ec1d681a08023) (w 0x2c5c15a809d043a 0x1be40598051016e 0x1d1c32f91790032 0x331436c8127025e)) (q (w 0x466c00380790022 0xc06f8053007a 0x8c45cd80328023 0xac51689bd0696) (w 0xce08780688063 0x2c4018805180d6 0xc600881c50006 0x71403180cb0155))) (q (q (w 0x45d406b80c280a7 0x19c40828257024a 0x8c413e86cb0126 0x27c402985e5145a) (w 0x4401580030062 0xac08989bc8063 0xe4028c1c500a2 0x4bc37c40398006)) (q (w 0x14401c806b00d3 0x440e280312336 0x8c73740118006 0xce66280328063) (w 0xfe2028c0030061 0x27c2044c0c3011a 0x17c213808f0542 0x331409b809901ea)))) (q (q (q (w 0x5140088087004a 0x14c02e803080bf 0x44001814500be 0x4f437780788063) (w 0xc40088049028e 0x197a02fc03101d2 0xc7c16683090462 0x11544698b5306fa)) (q (w 0x234445b88cd008e 0x466c00880030046 0x11e02f80310316 0x21c0388cff00ad) (w 0x15e018804700be 0x1ad42978c0f0209 0x29848bc844901ce 0x2412038d19b233a))) (q (q (w 0x47c52340798192 0x23ac428831905b6 0x1e4077837d133e 0x32423140798316) (w 0x1cc1188cff00f2 0x16422a80b500e2 0x44023804900ae 0x11e02f80870062)) (q (w 0x433c02bc4471c3d 0x3b40988305006e 0x45e432f801901ce 0x17c0238cc50e8e) (w 0xc400880032336 0xc02e8122808f 0x1a2008c0470022 0x17c0088069998a)))))) (q (q (q (q (q (w 0xc402381c52336 0x348c481068023 0x982018c01101fa 0xb640074047893a) (w 0xc64023828d0206 0x5401b832d0d3a 0x3c00088da801f 0x54196869d0062)) (q (w 0x1c0288041006e 0x402023c0110ba6 0x109c29380270c0e 0x32c04c834f156e) (w 0x4dc044800b0062 0x4400a80870bca 0x2e2e98047198a 0x326c1698139047d))) (q (q (w 0x442e7804b0266 0x2c00e800b2336 0x2a4461400b8022 0x60c0f340278056) (w 0x12a406d8a4d00fe 0xcc46888b9004e 0x14b41ef4027838a 0x36c526806703ce)) (q (w 0x14c03088b90952 0x2c0e28011004e 0x19a013c0030046 0x1b2c005402b87be) (w 0x12a468a802a8067 0x5400381c50072 0x9c01980030046 0x466c03480110016)))) (q (q (q (w 0x2c0e28027002a 0x3c1a540278066 0xc4031805d0072 0xdc00a832d0d3a) (w 0x71401980270082 0x2e00180110016 0x44e447780a5113d 0x4615886a8801f)) (q (w 0x296c73b803518d1 0x1bb446485d10f4e 0x233446188d306fa 0xc09a8017117a) (w 0x5400880290016 0x10ac00b8e5a8023 0x2532013c0030016 0xc015c18b0412))) (q (q (w 0xc00b802a8063 0xbcc73e402b8016 0x31a416680810232 0x2b9c446883f0ac2) (w 0xdf409687591de6 0x123400388d316a6 0x22f446688c31196 0xc01588b71172)) (q (w 0x46013800b0022 0x1f8a013c1110199 0x29242e689d900ea 0x298413790810dd6) (w 0x388c74982a70bbe 0x467408b81111b72 0x548cd812700b2 0x124008800b13e2))))) (q (q (q (q (w 0x11b4075402b807a 0x63c5a682b28067 0x1a9c2f280330222 0x52014c02908da) (w 0x25442c4033807a 0x1234691875921c2 0x421c49a89770cb6 0xc400586f121a6)) (q (w 0xf401580290092 0x3bca01ac0330022 0x24d44bb837d0ace 0x1bc486990872106) (w 0xc40058033006a 0xf401580290092 0x166c00440298022 0x102407c83c9139e))) (q (q (w 0x470a004d19b0016 0x12b4090870b170e 0x39c70f8311081e 0x474153917d14c2) (w 0x248ce81171c46 0xac014919b024e 0x2601e80110016 0x22c70f4029a1be)) (q (w 0x4bc1668cf7133e 0x388c153917d0032 0x45c80789e10fd6 0x466c8ce86d9000e) (w 0x254400580330052 0x440a089390006 0x10c004c03d0012 0x35043fd86368033)))) (q (q (q (w 0x9bc00389b5236a 0x26b42ef8a61059a 0x1a1c71182a722fa 0x466c8ce811711de) (w 0xc4a4892f024e 0xf400480110016 0x174c02c40098032 0x6626786428023)) (q (w 0x8c00a85e50002 0x4410488c9126a 0x62e980090006 0x36e4011c11701c9) (w 0x7d419180d10053 0xc68b481088057 0x6600a85e50031 0x20c05c8a3501c1))) (q (q (w 0x7fc013804f00b6 0x1ef2019c2a7027e 0xc8c06880230412 0x1bc000402383ea) (w 0xce12f8032806b 0x1bc44bb803121bd 0xcc02490d3210e 0xc15485e50ce2)) (q (w 0x8c00580190c66 0x444f880150002 0x25da019c0090ba6 0x421c35886f10062) (w 0x4540a1804921a6 0xaa43198033006a 0x2c00180230032 0x174c00a80110002))))))) (q (q (q (q (q (w 0x1a1a000c00913e2 0x45c08a812f0026 0x2c358813f231a 0x46000919b0012) (w 0xc04b86a10099 0xc52009c009006e 0x110441386eb0922 0x1c0249081152e)) (q (w 0x62c00885cf002a 0x425409e80010016 0x2304151888c8023 0x3fc03981ab1f1e) (w 0x27cc024919d00e2 0x25c00985d10f42 0x16400a818b0006 0x401e84550022))) (q (q (w 0x405c22440138012 0x7c805809f08b2 0x54009919d00e2 0x2c8cd8037007a) (w 0x2600480110002 0x7fc4f1847900c9 0x14ac23c84a08023 0x388a008c0110a4a)) (q (w 0x466c8ce811700ae 0x401e800b006e 0x10e40c440018012 0x1ac01380c114c2) (w 0x27c400181c5014e 0x4ba004c001027a 0x466c8c680f30da6 0x4f400486b1027e)))) (q (q (q (w 0x1b6489c400993e2 0x27c409e80010006 0x1b648b540138012 0x24009818b0056) (w 0x26000813d13e2 0x400d80030059 0x28427b80c48027 0x33c8c8852f202e)) (q (w 0x71400180130033 0x402009c0010012 0x14bc74d840d00ee 0x28b40e481cf0146) (w 0x240e2800b0006 0x46c794401b8002 0x2a7c08682290216 0x387c3e98e2304ae))) (q (q (w 0x2c8cd910f233a 0xc4de801b0026 0xc00d80190002 0x4e0008009038a) (w 0x34c04280551b71 0x7ac0074019815e 0x6240bf80bd0122 0x7140538019048e)) (q (w 0x2fc0ac806e801f 0x3c0f091390136 0x2007c1c50006 0xa0c05d401b8d96) (w 0x1c1c3848f4f0a4a 0xa0c041803e803f 0x13c00f84b108da 0x2146dc807d015a))))) (q (q (q (q (w 0x29c00c80cf0022 0x24009800f0036 0xa2008c001038a 0x11ec22b807b02b2) (w 0xc8c483840d0982 0x3c00580a31d36 0x440e280090026 0x76c43840198002)) (q (w 0x44483801922d6 0xc0048013001e 0x5a000c001038a 0x3d8a004c00b0006) (w 0x466c099823f01e2 0x62a005cd290096 0x2a004c0250012 0x9409e80010c32))) (q (q (w 0xb6431f82d28017 0x426a817b09ce 0x94004800b027a 0x1c1fe86c28013) (w 0x18fc75d919b1512 0x401280090016 0x263658007827a 0x28b4071800501a9)) (q (w 0x160e280010006 0x541968699005d 0xb4a005c0372316 0x2c31f80c704da) (w 0x26f401080450966 0x14004803b01ba 0xc09e8007038a 0xf400e40038002)))) (q (q (w 0x32002c00113e2 0x1ba003c6bd01fa 0x155434e800709b6 0xf40028003002a) (w 0xe03680018002 0xa000c3630001 0x173c00140058ba6 0xc8cd80008007)) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h91 h92 h95 h97 h107 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R u1 Z12 1),(R u1 Z12 1)⟩,Z813,(R u34 Z1810 34),Z2623⟩,⟨⟨Z330,Z3934,Z330,Z330⟩,Z1059,Z2011,Z2805⟩,⟨⟨Z513,Z4014,Z513,Z513⟩,Z1232,(R u59 Z2180 59),(R u59 Z3081 59)⟩,⟨⟨Z692,Z4113,Z692,Z692⟩,Z1510,Z2356,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z838 1) 18),Z1877,Z2682⟩,⟨⟨Z353,Z3953,Z353,Z353⟩,(R u18 Z1094 18),Z2041,(R u59 Z2916 59)⟩,⟨⟨Z581,(R Z4032 u23 23),Z581,Z581⟩,(R u18 Z1290 18),Z2242,(R u127 Z3165 127)⟩,⟨⟨Z722,Z4130,Z722,Z722⟩,Z1540,Z2376,Z3614⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3898,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u91 Z948 91),(R u34 Z1911 34),Z2733⟩,⟨⟨Z405,Z3971,Z405,Z405⟩,Z1167,Z2060,Z2965⟩,⟨⟨Z620,Z4065,Z620,Z620⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z2300 u47 47) u61 61),(R Z3226 u128 128)⟩,⟨⟨(R Z775 u95 95),Z4148,(R Z775 u95 95),(R Z775 u95 95)⟩,Z1646,Z2462,Z3680⟩⟩,⟨⟨⟨Z244,Z3916,Z244,Z244⟩,(R u82 Z997 82),(R (R Z1979 u47 47) u55 55),Z2776⟩,⟨⟨(R u65 Z447 65),Z3993,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1211,(R u34 Z2119 34),Z3015⟩,⟨⟨Z651,Z4091,Z651,Z651⟩,Z1478,Z2329,Z3395⟩,⟨⟨Z791,Z4164,Z791,Z791⟩,(R u98 Z1742 98),Z2512,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,Z817,(R u98 Z1827 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z334,Z3938,Z334,Z334⟩,Z1069,Z2017,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z530,(R Z4019 u23 23),Z530,Z530⟩,Z1241,(R Z2192 u47 47),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z702,(R Z4117 u107 107),Z702,Z702⟩,Z1516,Z2361,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z864 65) 82),Z1886,Z2693⟩,⟨⟨Z386,Z3957,Z386,Z386⟩,(R u82 Z1108 82),Z2045,Z2945⟩,⟨⟨Z595,Z4053,Z595,Z595⟩,(R u18 Z1302 18),Z2265,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4134,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1546,(R u127 Z2416 127),Z3619⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3903,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u91 Z952 91),(R u34 Z1922 34),Z2744⟩,⟨⟨(R u1 Z414 1),Z3975,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1180 u95 95) u119 119),Z2064,Z2989⟩,⟨⟨Z628,Z4070,Z628,Z628⟩,Z1406,Z2306,(R u127 Z3255 127)⟩,⟨⟨Z779,Z4152,Z779,Z779⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2468,Z3688⟩⟩,⟨⟨⟨Z281,Z3920,Z281,Z281⟩,(R u82 Z1009 82),Z1985,Z2783⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,Z1215,(R u98 Z2145 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z656,Z4099,Z656,Z656⟩,Z1491,Z2333,Z3451⟩,⟨Z795,Z1752,(R Z2539 u97 97),Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3829,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z821,(R u98 Z1838 98),Z2653⟩,⟨⟨Z341,(R Z3943 u23 23),Z341,Z341⟩,Z1074,Z2021,Z2898⟩,⟨⟨(R u91 Z544 91),(R Z4024 u23 23),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1265 91),Z2228,(R u127 Z3151 127)⟩,⟨⟨Z711,(R Z4121 u107 107),Z711,Z711⟩,Z1530,Z2365,Z3555⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,(R u82 Z903 82),Z1894,Z2700⟩,⟨⟨Z395,Z3961,Z395,Z395⟩,(R u82 Z1115 82),Z2052,Z2955⟩,⟨⟨(R Z612 u92 92),Z4057,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u82 Z1319 82),Z2269,Z3209⟩,⟨⟨Z752,Z4138,Z752,Z752⟩,Z1550,(R u127 Z2428 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3908,(R u65 Z226 65),(R u65 Z226 65)⟩,Z962,(R u98 Z1938 98),(R Z2748 u119 119)⟩,⟨⟨(R u1 Z424 1),Z3979,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1197,Z2088,Z2997⟩,⟨⟨Z637,Z4075,Z637,Z637⟩,Z1413,Z2313,Z3321⟩,⟨⟨Z783,Z4156,Z783,Z783⟩,(R u34 (R u1 Z1669 1) 34),Z2476,Z3724⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3925,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1032,Z1997,Z2793⟩,⟨⟨Z488,Z4004,Z488,Z488⟩,Z1222,(R u98 Z2154 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z663,Z4105,Z663,Z663⟩,(R Z1497 u95 95),Z2338,Z3460⟩,⟨Z805,Z1779,(R u34 (R u18 Z2561 18) 34),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3842,(R u1 Z101 1),(R u1 Z101 1)⟩,Z827,Z1852,Z2678⟩,⟨⟨Z345,Z3949,Z345,Z345⟩,(R u18 Z1083 18),Z2029,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z560 u107 107),(R Z4028 u23 23),(R Z560 u107 107),(R Z560 u107 107)⟩,(R u91 Z1277 91),Z2233,(R u127 Z3161 127)⟩,⟨⟨Z718,Z4125,Z718,Z718⟩,Z1535,Z2370,Z3591⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,(R u82 Z910 82),(R Z1901 u97 97),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z400,Z3966,Z400,Z400⟩,Z1126,Z2056,(R Z2960 u123 123)⟩,⟨⟨(R Z616 u92 92),Z4061,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u82 Z1332 82),Z2281,Z3221⟩,⟨⟨Z763,Z4142,Z763,Z763⟩,(R (R Z1628 u31 31) u64 64),(R (R Z2456 u47 47) u64 64),Z3653⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3912,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z982 18),(R u98 Z1948 98),Z2753⟩,⟨⟨(R u65 Z440 65),Z3985,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1201,(R (R Z2112 u97 97) u107 107),Z3004⟩,⟨⟨Z646,Z4079,Z646,Z646⟩,(R (R Z1469 u31 31) u61 61),Z2325,Z3335⟩,⟨⟨Z787,Z4160,Z787,Z787⟩,(R u98 Z1736 98),(R Z2485 u128 128),Z3738⟩⟩,⟨⟨⟨Z315,Z3930,Z315,Z315⟩,Z1052,(R Z2007 u119 119),Z2800⟩,⟨⟨Z504,Z4010,Z504,Z504⟩,Z1226,(R u98 Z2161 98),(R u59 Z3074 59)⟩,⟨⟨Z667,Z4109,Z667,Z667⟩,Z1502,Z2343,Z3465⟩,⟨Z809,(R (R Z1796 u97 97) u107 107),(R u98 (R u82 Z2587 82) 98),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3808,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z814,(R u34 Z1813 34),Z2624⟩,⟨⟨Z331,Z3935,Z331,Z331⟩,Z1063,Z2013,Z2859⟩,⟨⟨Z517,Z4015,Z517,Z517⟩,Z1233,(R u59 Z2184 59),Z3111⟩,⟨⟨Z694,(R Z4114 u107 107),Z694,Z694⟩,Z1512,Z2357,Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3855,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z840 1) 18),Z1880,Z2690⟩,⟨⟨Z361,Z3954,Z361,Z361⟩,(R u18 Z1095 18),Z2042,Z2922⟩,⟨⟨Z588,(R Z4033 u23 23),Z588,Z588⟩,(R u18 Z1296 18),Z2247,(R u127 Z3166 127)⟩,⟨⟨Z723,Z4131,Z723,Z723⟩,Z1541,Z2377,Z3615⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3899,(R u1 Z195 1),(R u1 Z195 1)⟩,Z949,(R u34 Z1916 34),Z2735⟩,⟨⟨Z406,Z3972,Z406,Z406⟩,(R Z1176 u95 95),Z2061,Z2966⟩,⟨⟨Z621,Z4067,Z621,Z621⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R Z2302 u47 47) u61 61),(R Z3227 u128 128)⟩,⟨⟨(R Z776 u95 95),Z4149,(R Z776 u95 95),(R Z776 u95 95)⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2463,Z3682⟩⟩,⟨⟨⟨Z247,Z3917,Z247,Z247⟩,(R u82 Z999 82),(R (R Z1982 u47 47) u55 55),Z2779⟩,⟨⟨(R u65 Z449 65),Z3994,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1212,(R u34 Z2125 34),Z3016⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,Z1479,Z2330,Z3417⟩,⟨⟨Z792,Z4165,Z792,Z792⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2525,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,Z818,(R u98 Z1828 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z335,Z3939,Z335,Z335⟩,Z1070,Z2018,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z539,(R Z4020 u23 23),Z539,Z539⟩,(R Z1259 u27 27),Z2223,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z703,(R Z4118 u107 107),Z703,Z703⟩,Z1527,Z2362,Z3524⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,(R u82 (R u65 Z866 65) 82),Z1888,Z2696⟩,⟨⟨Z388,Z3958,Z388,Z388⟩,(R u82 Z1109 82),Z2046,Z2946⟩,⟨⟨Z598,(R Z4054 u107 107),Z598,Z598⟩,(R u18 Z1303 18),Z2266,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4135,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1547,(R u127 Z2418 127),Z3620⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3904,(R u1 Z213 1),(R u1 Z213 1)⟩,Z953,(R u98 Z1932 98),Z2745⟩,⟨⟨(R u1 Z415 1),Z3976,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1181 u95 95) u119 119),Z2065,Z2992⟩,⟨⟨Z630,Z4072,Z630,Z630⟩,Z1407,Z2307,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z780,Z4153,Z780,Z780⟩,(R u34 (R u1 Z1663 1) 34),Z2470,Z3706⟩⟩,⟨⟨⟨Z287,Z3921,Z287,Z287⟩,(R u82 Z1012 82),Z1988,Z2787⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,Z1216,(R u98 Z2148 98),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z657,Z4101,Z657,Z657⟩,(R Z1494 u95 95),Z2335,Z3452⟩,⟨Z796,Z1763,(R u34 (R u18 Z2551 18) 34),Z3763⟩⟩⟩,⟨⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z822,(R u98 Z1839 98),Z2664⟩,⟨⟨Z342,Z3945,Z342,Z342⟩,Z1076,Z2025,Z2901⟩,⟨⟨(R u91 Z546 91),(R Z4025 u23 23),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1268,Z2229,(R u127 Z3152 127)⟩,⟨⟨Z715,(R Z4122 u107 107),Z715,Z715⟩,Z1532,Z2367,Z3561⟩⟩,⟨⟨⟨Z176,Z3877,Z176,Z176⟩,(R u82 Z906 82),Z1898,Z2710⟩,⟨⟨Z397,Z3962,Z397,Z397⟩,(R u82 Z1119 82),Z2053,Z2956⟩,⟨⟨Z613,Z4058,Z613,Z613⟩,(R u82 Z1322 82),(R Z2270 u107 107),Z3210⟩,⟨⟨Z755,Z4139,Z755,Z755⟩,Z1551,(R Z2430 u107 107),Z3637⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3909,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u91 Z963 91),(R u98 Z1942 98),(R Z2749 u119 119)⟩,⟨⟨(R u1 Z426 1),Z3980,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1198,Z2096,Z2998⟩,⟨⟨Z638,Z4076,Z638,Z638⟩,(R Z1418 u27 27),Z2315,Z3325⟩,⟨⟨Z784,Z4157,Z784,Z784⟩,(R u34 Z1720 34),Z2479,Z3726⟩⟩,⟨⟨⟨Z300,Z3926,Z300,Z300⟩,(R Z1044 u23 23),Z1999,Z2794⟩,⟨⟨Z497,Z4005,Z497,Z497⟩,Z1223,(R u98 Z2157 98),(R u59 (R Z3042 u27 27) 59)⟩,⟨⟨Z664,Z4106,Z664,Z664⟩,(R Z1499 u95 95),Z2339,Z3462⟩,⟨Z806,Z1782,(R u98 (R u82 Z2577 82) 98),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,Z828,Z1854,Z2679⟩,⟨⟨Z346,(R Z3950 u107 107),Z346,Z346⟩,(R u18 Z1087 18),Z2031,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z565,(R Z4029 u23 23),Z565,Z565⟩,Z1280,Z2236,(R u127 Z3162 127)⟩,⟨⟨Z719,Z4126,Z719,Z719⟩,Z1536,Z2371,Z3595⟩⟩,⟨⟨⟨Z187,Z3895,Z187,Z187⟩,(R u82 Z912 82),(R Z1903 u97 97),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z401,Z3967,Z401,Z401⟩,Z1156,Z2057,(R Z2961 u123 123)⟩,⟨⟨(R Z617 u92 92),Z4062,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u82 Z1334 82),Z2294,Z3222⟩,⟨⟨(R Z771 u95 95),Z4145,(R Z771 u95 95),(R Z771 u95 95)⟩,(R (R Z1629 u31 31) u64 64),(R (R Z2458 u47 47) u64 64),Z3661⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3913,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z983 18),(R u98 Z1950 98),Z2755⟩,⟨⟨(R u65 Z441 65),Z3986,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1202,(R (R Z2114 u97 97) u107 107),Z3007⟩,⟨⟨Z647,(R Z4081 u107 107),Z647,Z647⟩,(R (R Z1470 u31 31) u61 61),Z2326,Z3337⟩,⟨⟨Z788,Z4161,Z788,Z788⟩,(R u98 Z1737 98),(R Z2486 u128 128),Z3739⟩⟩,⟨⟨⟨Z318,Z3931,Z318,Z318⟩,Z1053,(R Z2008 u119 119),Z2801⟩,⟨⟨(R Z509 u66 66),Z4011,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1227,(R u98 Z2163 98),(R u59 Z3075 59)⟩,⟨⟨Z668,Z4110,Z668,Z668⟩,Z1503,Z2344,Z3467⟩,⟨Z810,(R (R Z1798 u97 97) u107 107),Z2594,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,Z815,Z1824,Z2630⟩,⟨⟨Z332,Z3936,Z332,Z332⟩,Z1064,Z2015,Z2875⟩,⟨⟨Z519,Z4016,Z519,Z519⟩,Z1234,(R u59 Z2186 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z695,(R Z4115 u107 107),Z695,Z695⟩,Z1513,Z2358,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z859 65) 82),Z1881,Z2691⟩,⟨⟨Z369,Z3955,Z369,Z369⟩,(R u82 Z1103 82),Z2043,(R u59 Z2928 59)⟩,⟨⟨Z590,Z4050,Z590,Z590⟩,(R u18 Z1297 18),Z2261,Z3175⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,Z1542,Z2380,Z3617⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3900 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,Z950,(R u34 Z1917 34),Z2736⟩,⟨⟨(R u1 Z408 1),Z3973,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1177 u95 95) u119 119),Z2062,Z2977⟩,⟨⟨Z622,(R Z4068 u107 107),Z622,Z622⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2303,Z3228⟩,⟨⟨Z777,Z4150,Z777,Z777⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2465,Z3684⟩⟩,⟨⟨⟨Z275,Z3918,Z275,Z275⟩,(R u82 Z1000 82),(R (R Z1983 u47 47) u55 55),Z2781⟩,⟨⟨(R u65 Z450 65),(R Z3995 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,(R u34 Z2132 34),Z3017⟩,⟨⟨Z653,Z4095,Z653,Z653⟩,Z1480,Z2331,Z3439⟩,⟨⟨Z793,Z4166,Z793,Z793⟩,Z1746,(R Z2537 u97 97),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,Z819,(R u98 Z1836 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z336,Z3940,Z336,Z336⟩,Z1071,Z2019,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u91 Z541 91),(R Z4022 u23 23),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1262 91),Z2224,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z706,(R Z4119 u107 107),Z706,Z706⟩,Z1528,Z2363,Z3547⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u18 (R Z900 u2 2) 18),Z1892,Z2697⟩,⟨⟨Z389,Z3959,Z389,Z389⟩,(R u82 Z1113 82),Z2047,Z2947⟩,⟨⟨Z600,Z4055,Z600,Z600⟩,(R u18 Z1305 18),Z2267,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4136,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1548,(R u127 Z2422 127),Z3632⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3906,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u91 Z960 91),(R u98 Z1936 98),Z2746⟩,⟨⟨(R u1 Z421 1),Z3977,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1182,Z2076,Z2994⟩,⟨⟨Z632,Z4073,Z632,Z632⟩,Z1411,Z2308,Z3317⟩,⟨⟨Z781,Z4154,Z781,Z781⟩,(R u34 (R u1 Z1666 1) 34),Z2472,Z3716⟩⟩,⟨⟨⟨Z288,(R Z3922 u23 23),Z288,Z288⟩,(R Z1021 u92 92),Z1991,Z2788⟩,⟨⟨(R Z483 u2 2),Z3999,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1217,(R u98 Z2151 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z658,(R Z4103 u107 107),Z658,Z658⟩,(R Z1495 u95 95),Z2336,Z3456⟩,⟨Z797,Z1765,(R u34 (R u18 Z2557 18) 34),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,Z823,(R u98 Z1841 98),Z2665⟩,⟨⟨Z343,Z3946,Z343,Z343⟩,(R u18 Z1077 18),Z2026,Z2904⟩,⟨⟨(R u91 Z550 91),(R Z4026 u23 23),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1273 91),Z2230,(R u127 Z3153 127)⟩,⟨⟨Z716,(R Z4123 u107 107),Z716,Z716⟩,Z1533,Z2368,Z3582⟩⟩,⟨⟨⟨Z184,Z3878,Z184,Z184⟩,(R u82 Z907 82),(R Z1899 u97 97),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z398,(R Z3963 u23 23),Z398,Z398⟩,(R u82 Z1120 82),Z2054,Z2958⟩,⟨⟨(R Z614 u92 92),Z4059,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u82 Z1323 82),(R Z2271 u107 107),Z3212⟩,⟨⟨Z757,Z4140,Z757,Z757⟩,Z1552,Z2435,Z3639⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3910,(R u65 Z231 65),(R u65 Z231 65)⟩,Z966,(R u98 Z1943 98),(R Z2750 u119 119)⟩,⟨⟨(R u65 Z434 65),(R Z3981 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,Z2100,Z3001⟩,⟨⟨Z643,Z4077,Z643,Z643⟩,Z1447,Z2323,Z3327⟩,⟨⟨Z785,Z4158,Z785,Z785⟩,(R u34 (R Z1729 u2 2) 34),(R Z2482 u128 128),Z3733⟩⟩,⟨⟨⟨Z307,Z3928,Z307,Z307⟩,(R Z1046 u23 23),Z2002,Z2795⟩,⟨⟨Z498,Z4006,Z498,Z498⟩,Z1224,(R u98 Z2158 98),Z3071⟩,⟨⟨Z665,Z4107,Z665,Z665⟩,Z1500,Z2341,Z3463⟩,⟨Z807,Z1791,(R u98 (R u82 Z2583 82) 98),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,Z829,Z1866,Z2680⟩,⟨⟨Z347,Z3951,Z347,Z347⟩,(R u18 Z1088 18),Z2039,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z572,(R Z4030 u23 23),Z572,Z572⟩,Z1286,Z2240,(R u127 Z3163 127)⟩,⟨⟨Z720,Z4127,Z720,Z720⟩,Z1538,Z2374,Z3596⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3896,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z914 82),Z1905,Z2731⟩,⟨⟨Z403,Z3969,Z403,Z403⟩,Z1158,Z2058,(R Z2962 u123 123)⟩,⟨⟨Z618,Z4063,Z618,Z618⟩,(R Z1337 u92 92),(R (R Z2297 u47 47) u61 61),(R Z3224 u128 128)⟩,⟨⟨(R Z773 u95 95),Z4146,(R Z773 u95 95),(R Z773 u95 95)⟩,(R (R Z1630 u31 31) u64 64),(R (R Z2459 u47 47) u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3914,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z985 18),Z1955,Z2756⟩,⟨⟨(R u65 Z443 65),Z3988,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1205 u23 23),(R (R Z2116 u97 97) u107 107),Z3010⟩,⟨⟨Z648,Z4083,Z648,Z648⟩,(R (R Z1471 u31 31) u61 61),Z2327,Z3339⟩,⟨⟨Z789,Z4162,Z789,Z789⟩,(R u98 Z1739 98),(R Z2487 u128 128),Z3741⟩⟩,⟨⟨⟨Z328,Z3932,Z328,Z328⟩,Z1057,(R Z2009 u119 119),Z2802⟩,⟨⟨(R Z510 u66 66),Z4012,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1228,(R u59 Z2173 59),(R u59 Z3079 59)⟩,⟨⟨Z670,Z4111,Z670,Z670⟩,Z1504,Z2345,Z3488⟩,⟨Z811,Z1799,(R u59 Z2602 59),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,(R u98 Z1826 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z333,Z3937,Z333,Z333⟩,Z1065,Z2016,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z525,(R Z4018 u23 23),Z525,Z525⟩,Z1235,(R u59 Z2190 59),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z700,(R Z4116 u107 107),Z700,Z700⟩,Z1514,Z2359,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z862 65) 82),Z1882,Z2692⟩,⟨⟨Z378,Z3956,Z378,Z378⟩,(R u82 Z1107 82),Z2044,Z2943⟩,⟨⟨Z592,Z4051,Z592,Z592⟩,(R u18 Z1299 18),Z2262,Z3177⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4133,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1545,(R u127 Z2411 127),Z3618⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3902,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u91 Z951 91),(R u34 Z1918 34),Z2743⟩,⟨⟨(R u1 Z411 1),Z3974,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1179 u95 95) u119 119),Z2063,Z2978⟩,⟨⟨Z625,Z4069,Z625,Z625⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2304,(R Z3229 u128 128)⟩,⟨⟨Z778,Z4151,Z778,Z778⟩,(R (R Z1656 u95 95) u128 128),Z2466,Z3686⟩⟩,⟨⟨⟨Z276,Z3919,Z276,Z276⟩,(R u82 Z1008 82),(R (R Z1984 u47 47) u55 55),Z2782⟩,⟨⟨(R u65 Z452 65),(R Z3996 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1214,(R u34 Z2137 34),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z654,Z4097,Z654,Z654⟩,Z1490,Z2332,Z3445⟩,⟨⟨Z794,Z4167,Z794,Z794⟩,Z1751,(R Z2538 u97 97),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,Z820,(R u98 Z1837 98),Z2647⟩,⟨⟨Z340,Z3941,Z340,Z340⟩,Z1072,Z2020,Z2897⟩,⟨⟨Z543,(R (R Z4023 u23 23) u107 107),Z543,Z543⟩,(R u91 Z1264 91),Z2227,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z710,(R Z4120 u107 107),Z710,Z710⟩,Z1529,Z2364,Z3553⟩⟩,⟨⟨⟨Z172,Z3874,Z172,Z172⟩,(R u82 Z902 82),Z1893,Z2699⟩,⟨⟨Z392,Z3960,Z392,Z392⟩,(R u82 Z1114 82),Z2051,Z2948⟩,⟨⟨Z606,Z4056,Z606,Z606⟩,(R u18 Z1306 18),Z2268,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z751,Z4137,Z751,Z751⟩,Z1549,(R u127 Z2424 127),Z3633⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3907 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u91 Z961 91),(R u98 Z1937 98),(R Z2747 u119 119)⟩,⟨⟨(R u1 Z423 1),Z3978,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1196,Z2077,Z2995⟩,⟨⟨Z634,Z4074,Z634,Z634⟩,Z1412,Z2309,Z3318⟩,⟨⟨Z782,Z4155,Z782,Z782⟩,(R u34 (R u1 Z1668 1) 34),Z2474,Z3719⟩⟩,⟨⟨⟨Z293,Z3924,Z293,Z293⟩,Z1023,Z1993,Z2789⟩,⟨⟨Z486,Z4000,Z486,Z486⟩,Z1218,(R u98 Z2152 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z659,Z4104,Z659,Z659⟩,(R Z1496 u95 95),Z2337,Z3458⟩,⟨Z804,Z1778,(R u34 (R u18 Z2560 18) 34),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3832,(R u1 Z99 1),(R u1 Z99 1)⟩,Z825,Z1850,Z2671⟩,⟨⟨Z344,Z3947,Z344,Z344⟩,(R u18 Z1082 18),Z2028,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u91 Z555 91),(R Z4027 u23 23),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1274 91),Z2232,(R u127 Z3154 127)⟩,⟨⟨Z717,Z4124,Z717,Z717⟩,Z1534,Z2369,Z3589⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,(R u82 Z909 82),(R Z1900 u97 97),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z399,Z3965,Z399,Z399⟩,(R u82 Z1121 82),Z2055,(R Z2959 u123 123)⟩,⟨⟨(R Z615 u92 92),Z4060,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u82 Z1331 82),Z2276,Z3220⟩,⟨⟨Z759,Z4141,Z759,Z759⟩,Z1606,Z2446,Z3641⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3911,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z981 18),(R u98 Z1944 98),(R Z2752 u119 119)⟩,⟨⟨(R u65 Z437 65),(R Z3982 u23 23),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1200,Z2109,Z3003⟩,⟨⟨Z645,Z4078,Z645,Z645⟩,Z1452,Z2324,Z3328⟩,⟨⟨Z786,Z4159,Z786,Z786⟩,(R u98 Z1735 98),(R Z2484 u128 128),Z3735⟩⟩,⟨⟨⟨Z309,(R Z3929 u107 107),Z309,Z309⟩,Z1051,(R Z2005 u119 119),Z2799⟩,⟨⟨Z501,Z4009,Z501,Z501⟩,Z1225,(R u98 Z2160 98),(R u59 Z3073 59)⟩,⟨⟨Z666,Z4108,Z666,Z666⟩,Z1501,Z2342,Z3464⟩,⟨Z808,(R (R Z1794 u97 97) u107 107),(R u98 (R u82 Z2586 82) 98),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3852,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z836 1) 18),Z1875,Z2681⟩,⟨⟨Z348,Z3952,Z348,Z348⟩,(R u18 Z1089 18),Z2040,Z2912⟩,⟨⟨Z575,(R Z4031 u23 23),Z575,Z575⟩,Z1288,Z2241,(R u127 Z3164 127)⟩,⟨⟨Z721,Z4129,Z721,Z721⟩,Z1539,Z2375,Z3613⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3897,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),Z2732⟩,⟨⟨Z404,(R Z3970 u107 107),Z404,Z404⟩,Z1161,Z2059,(R Z2964 u123 123)⟩,⟨⟨Z619,Z4064,Z619,Z619⟩,(R u91 Z1381 91),(R (R Z2299 u47 47) u61 61),(R Z3225 u128 128)⟩,⟨⟨(R Z774 u95 95),Z4147,(R Z774 u95 95),(R Z774 u95 95)⟩,(R (R Z1631 u31 31) u64 64),(R (R Z2460 u47 47) u64 64),Z3670⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3915,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z986 18),Z1958,Z2762⟩,⟨⟨(R u65 Z446 65),Z3991,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1210,Z2117,Z3013⟩,⟨⟨Z650,Z4085,Z650,Z650⟩,(R (R Z1473 u31 31) u61 61),Z2328,Z3341⟩,⟨⟨Z790,Z4163,Z790,Z790⟩,(R u98 Z1740 98),Z2488,Z3745⟩⟩,⟨⟨⟨Z329,Z3933,Z329,Z329⟩,Z1058,(R Z2010 u119 119),Z2804⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,Z1231,(R u59 Z2178 59),(R u59 Z3080 59)⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,Z1507,Z2355,Z3489⟩,⟨Z812,(R u34 Z1801 34),(R u59 Z2608 59),Z3805⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
