import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2577099 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087653934) (lf 90119) (lf 90119)) (lf 102816082665643) (lf 62128917192783) (lf 3277077)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 133602810945683) (lf 118761685827734) (lf 3211591)) (node (lf 50029859659795) (lf 102816283967642) (lf 860261) (lf 3162487)) (node (lf 88521290514584) (lf 5973286983) (lf 1657386792527921200) (lf 117658213859356))) (node (node (node (lf 109962438312073) (lf 113261912113206) (lf 109962438312073) (lf 109962438312073)) (lf 11879686315) (lf 63228026216531) (lf 3178789)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 1794139) (lf 3277139)) (node (lf 837756402579759250) (lf 103915929829532) (lf 128108608643239) (lf 86871082516496)) (node (lf 1417379) (lf 58829174317131) (lf 134156727894194) (lf 10603749406))) (node (node (node (lf 5301854219) (lf 119859250413626) (lf 5301854219) (lf 5301854219)) (lf 11812593834) (lf 1744981) (lf 3506479)) (node (node (lf 118209782145171) (lf 126458467762266) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 53332555816989) (lf 3440993)) (node (lf 8117414157133615939724) (lf 1859779) (lf 59930565173323) (lf 9664593936)) (node (lf 127005875364007) (lf 5436448843) (lf 2007273) (lf 12215148598))) (node (node (node (lf 1543675923) (lf 15435874368) (lf 1543675923) (lf 1543675923)) (lf 97318457409680) (lf 14564368533) (lf 3326269)) (node (node (lf 84122774184073) (lf 917605) (lf 84122774184073) (lf 84122774184073)) (lf 12416639145) (lf 1585320401323098192) (lf 3457387)) (node (lf 53328528793625) (lf 1630279) (lf 1941613) (lf 10201374744)) (node (lf 12416589993) (lf 15906480269) (lf 3187075) (lf 1335397)))) (node (node (node (node (lf 1335443) (lf 11677728814) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 62128917192777) (lf 3424537)) (node (node (lf 46730922074131) (lf 917571) (lf 46730922074131) (lf 46730922074131)) (lf 133603213598867) (lf 53332287348809) (lf 3162443)) (node (lf 50031738707987) (lf 35738222026781) (lf 1908965) (lf 3342711)) (node (lf 352291) (lf 7047094345) (lf 7852679267) (lf 15369207836))) (node (node (node (lf 614411) (lf 12214640694) (lf 614411) (lf 614411)) (lf 12685025453) (lf 120410953392339) (lf 3309861)) (node (node (lf 47832447000599) (lf 119861129461846) (lf 47832447000599) (lf 47832447000599)) (lf 16443187381) (lf 1558296054712647706) (lf 3473751)) (node (lf 51131384569883) (lf 1441187618913452080) (lf 127558852821158) (lf 102264245534736)) (node (lf 1876137) (lf 58829174300683) (lf 68727329415221) (lf 119857371365406))) (node (node (node (lf 9961593105863934033926) (lf 126456320278586) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 35737416622125) (lf 5704933397) (lf 3277107)) (node (node (lf 963870386017198226) (lf 14630748250) (lf 963870386017198226) (lf 963870386017198226)) (lf 101167352037526) (lf 53332555767837) (lf 3539297)) (node (lf 2080595991) (lf 630857) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 1384489) (lf 7315529805) (lf 1908953) (lf 1335360))) (node (node (node (lf 5570224147) (lf 1015872) (lf 5570224147) (lf 5570224147)) (lf 32439284441139) (lf 5973401683) (lf 3440961)) (node (node (lf 7969822190145161576596) (lf 1015909) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 12986944727638820388896) (lf 3309933)) (node (lf 35736342732825) (lf 47834057990151) (lf 68726792478797) (lf 133051108442136)) (node (lf 15637749897) (lf 5302214727) (lf 3293443) (lf 15704342563)))) (node (node (node (node (lf 188423) (lf 128654538260526) (lf 188423) (lf 188423)) (lf 1417261) (lf 114912858284177) (lf 3490077)) (node (node (lf 86321931657363) (lf 1015875) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 12691760790363645214744) (lf 3342667)) (node (lf 120407194837147) (lf 68723570860061) (lf 7047274595) (lf 3375485)) (node (lf 1400995) (lf 14027399367) (lf 7718330451) (lf 133051376877596))) (node (node (node (lf 1155085) (lf 12214730806) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 133604958691475) (lf 3162411)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 120960977617098) (lf 3391835)) (node (lf 121508719730843) (lf 1597507) (lf 62129454243913) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 120410416455883) (lf 1103514964915290292) (lf 126454441230366))) (node (node (node (lf 114908697043081) (lf 12483264570) (lf 114908697043081) (lf 114908697043081)) (lf 62125695688721) (lf 7852499029) (lf 3522871)) (node (node (lf 31337759301641) (lf 15704342624) (lf 31337759301641) (lf 31337759301641)) (lf 35737953558569) (lf 105180088500219139439820828) (lf 3342691)) (node (lf 10738720922) (lf 1745091) (lf 130307900334283) (lf 102264782405656)) (node (lf 3288670217) (lf 14832738507) (lf 134155989614776) (lf 13825064995))) (node (node (node (lf 82814444134824463330082835) (lf 14362894422) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225878437907) (lf 5839151127) (lf 3547567)) (node (node (lf 1269787) (lf 133056342933606) (lf 1269787) (lf 1269787)) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 53330676293661) (lf 118211393167559) (lf 110016382146554406048989228) (lf 10940022812)) (node (lf 58827831877675) (lf 13960339658) (lf 3514795) (lf 16241279011)))) (node (node (node (node (lf 9740205152083120300038) (lf 102266795671606) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288702989) (lf 1728595) (lf 3440927)) (node (node (lf 99516339658901) (lf 13825212494) (lf 99516339658901) (lf 99516339658901)) (lf 3825639445) (lf 119311441666201) (lf 3490127)) (node (lf 102815008776339) (lf 95509714816837451367415836) (lf 6913024071) (lf 3506557)) (node (lf 368681) (lf 14564335817) (lf 134706483716275) (lf 95668115193886))) (node (node (node (lf 3154370577) (lf 12482797626) (lf 3154370577) (lf 3154370577)) (lf 3288719399) (lf 133605361344659) (lf 3359023)) (node (node (lf 118208171548823) (lf 14362312790) (lf 118208171548823) (lf 118208171548823)) (lf 3691405351) (lf 1810525) (lf 3244381)) (node (lf 121506572181645) (lf 811075) (lf 15638257865) (lf 9664503824)) (node (lf 88859811120682653817520134) (lf 981897982156300482) (lf 843863) (lf 10604216350))) (node (node (node (lf 936845490254913676) (lf 14362001472) (lf 936845490254913676) (lf 936845490254913676)) (lf 91882494582086001678942224) (lf 16443416787) (lf 3473723)) (node (node (lf 84628054144109948558278664) (lf 15435874405) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11511025036863824265240) (lf 121510666338460) (lf 3309929)) (node (lf 18144022470681) (lf 1745101) (lf 129758144512170) (lf 113259898847256)) (node (lf 11879653543) (lf 15906513101) (lf 1711436585662906428) (lf 14630469667))) (node (node (node (lf 10403111059) (lf 1597536) (lf 10403111059) (lf 10403111059)) (lf 100617462112403) (lf 119311441649815) (lf 3260741)) (node (node (lf 50029859676187) (lf 15704490090) (lf 50029859676187) (lf 50029859676187)) (lf 102816351084699) (lf 8929260084949279064226) (lf 3539313)) (node (lf 88521357631641) (lf 963883583378350274) (lf 62129722695729) (lf 10469507100)) (node (lf 58827831861259) (lf 53331750412365) (lf 3293449) (lf 100067235512366))))) (node (node (node (node (node (lf 548871) (lf 113261375242286) (lf 548871) (lf 548871)) (lf 129204361732267) (lf 53331750412305) (lf 3326229)) (node (node (lf 14161436819) (lf 15436636262) (lf 14161436819) (lf 14161436819)) (lf 102816619585683) (lf 118211594469526) (lf 3260743)) (node (lf 32437673615371) (lf 1548349) (lf 893029) (lf 3211639)) (node (lf 88521290514576) (lf 7047028807) (lf 1657386792527724592) (lf 119857237147676))) (node (node (node (lf 106507) (lf 117659958689846) (lf 106507) (lf 106507)) (lf 12684992683) (lf 50033618214931) (lf 3195173)) (node (node (lf 17044108140551) (lf 13825343566) (lf 17044108140551) (lf 17044108140551)) (lf 12685058227) (lf 51133398212635) (lf 3342675)) (node (lf 981871590655615122) (lf 35738222010417) (lf 128108608413863) (lf 10939924496)) (node (lf 1482915) (lf 58829979623499) (lf 134156727763122) (lf 13087522846))) (node (node (node (lf 3154370567) (lf 12483035194) (lf 3154370567) (lf 3154370567)) (lf 11812593830) (lf 5973385299) (lf 3522863)) (node (node (lf 118209782210711) (lf 128657491050586) (lf 118209782210711) (lf 118209782210711)) (lf 100617327796375) (lf 68725718605909) (lf 3473761)) (node (lf 8117414155484147122316) (lf 598083) (lf 59930565173291) (lf 133050571571216)) (node (lf 819750800968704162) (lf 6241755211) (lf 2007257) (lf 12482723875))) (node (node (node (lf 1812111379) (lf 15704342592) (lf 1812111379) (lf 1812111379)) (lf 97318457376912) (lf 16443482325) (lf 3350935)) (node (node (lf 119307817394325) (lf 1876080) (lf 119307817394325) (lf 119307817394325)) (lf 12416639129) (lf 1585320401323098144) (lf 3506539)) (node (lf 35736342749201) (lf 47834058006599) (lf 68727060930667) (lf 126454038577176)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 3195139) (lf 1876131)))) (node (node (node (node (lf 1597587) (lf 11677769774) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 62128917192721) (lf 3522841)) (node (node (lf 46732801155093) (lf 1597552) (lf 46732801155093) (lf 46732801155093)) (lf 6863008549520194945170) (lf 53332287348761) (lf 3195211)) (node (lf 50031738707979) (lf 68723839311931) (lf 1941733) (lf 3449251)) (node (lf 417827) (lf 7047159881) (lf 7852679251) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 15369420854) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 133605092925651) (lf 3326245)) (node (node (lf 47830836371475) (lf 14362083414) (lf 47830836371475) (lf 47830836371475)) (lf 12685058197) (lf 1558296054712582170) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 127558852591782) (lf 9664200720)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 13724904574675183108148) (lf 10603986974))) (node (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 6241853525) (lf 3309875)) (node (node (lf 963870386419859607) (lf 827488) (lf 963870386419859607) (lf 963870386419859607)) (lf 100617260679318) (lf 68725987057741) (lf 3162467)) (node (lf 1288047087694594070) (lf 696393) (lf 1630362445917470762) (lf 10939990040)) (node (lf 3825541159) (lf 5436448781) (lf 1908921) (lf 548899))) (node (node (node (lf 3422773267) (lf 13825065027) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 5973401671) (lf 3473729)) (node (node (lf 7969822186296669536392) (lf 1876092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064422427) (lf 1859683) (lf 3342701)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 68726792478765) (lf 10201563160)) (node (lf 8560118009301034123400) (lf 1504246261309063238) (lf 3326211) (lf 15704809578)))) (node (node (node (node (lf 319495) (lf 11677859886) (lf 319495) (lf 319495)) (lf 3288703019) (lf 114912791199944) (lf 3522845)) (node (node (lf 99516071190675) (lf 1597564) (lf 99516071190675) (lf 99516071190675)) (lf 3825639475) (lf 14564384981) (lf 3359055)) (node (lf 102814874558611) (lf 68723839311925) (lf 57731273482279) (lf 3391869)) (node (lf 1466531) (lf 14564270279) (lf 7718330419) (lf 10469998620))) (node (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 133605361377491) (lf 3244331)) (node (node (lf 100615582834835) (lf 128657222615126) (lf 100615582834835) (lf 100615582834835)) (lf 3825655859) (lf 120960977617050) (lf 3473755)) (node (lf 103914654638229) (lf 581699) (lf 62129454243881) (lf 117657408552976)) (node (lf 1368103) (lf 129206509478091) (lf 942183) (lf 128653464518686))) (node (node (node (lf 792721505079361672) (lf 548928) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446957) (lf 7852433429) (lf 3211577)) (node (node (lf 48932092846103) (lf 917600) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558553) (lf 121510733455517) (lf 3359079)) (node (lf 10738720918) (lf 1679561) (lf 130307900334251) (lf 10201071640)) (node (lf 7046832169) (lf 15906480331) (lf 68726792364093) (lf 13825761358))) (node (node (node (lf 10403094675) (lf 14630469699) (lf 10403094675) (lf 10403094675)) (lf 92487031301390908245950482) (lf 12617969311018801217558) (lf 3178821)) (node (node (lf 17044376608787) (lf 15436054630) (lf 17044376608787) (lf 17044376608787)) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 53328528744465) (lf 127007486189767) (lf 110016824868412175078228012) (lf 95667980976156)) (node (lf 32438747488267) (lf 13960339654) (lf 3547567) (lf 16241680498)))) (node (node (node (node (lf 92919001391241) (lf 12214337590) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 50033618231379) (lf 3473695)) (node (node (lf 117108525703317) (lf 13825253454) (lf 117108525703317) (lf 117108525703317)) (lf 7852204085) (lf 14564384921) (lf 3539279)) (node (lf 120407194820755) (lf 103916399665309) (lf 6913024039) (lf 3539325)) (node (lf 434217) (lf 15638143177) (lf 134706483585203) (lf 100066161770526))) (node (node (node (lf 5301854225) (lf 13087752250) (lf 5301854225) (lf 5301854225)) (lf 1360113478899417126) (lf 8043744303020015894674) (lf 3408175)) (node (node (lf 118209782161559) (lf 14630518874) (lf 118209782161559) (lf 118209782161559)) (lf 3691405335) (lf 53332555817045) (lf 3318163)) (node (lf 121508719730837) (lf 1630403) (lf 15638257833) (lf 15369109520)) (node (lf 100617059377319) (lf 1053955576194228418) (lf 843831) (lf 11677319203))) (node (node (node (lf 936845490254913672) (lf 14630469696) (lf 936845490254913672) (lf 936845490254913672)) (lf 97318524526737) (lf 14295916693) (lf 3506491)) (node (node (lf 84628054252200188107210772) (lf 15436914790) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974297) (lf 121510666272924) (lf 3342697)) (node (lf 35736342749213) (lf 1876173) (lf 1062978719843958954) (lf 117657945423896)) (node (lf 12416524455) (lf 14027432077) (lf 1711436585126035516) (lf 14631067738))) (node (node (node (lf 12013723795) (lf 1876035) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 118211661586583) (lf 3293509)) (node (node (lf 32437539397643) (lf 16241279088) (lf 32437539397643) (lf 32437539397643)) (lf 103366643826858) (lf 8929278099347788546210) (lf 3277173)) (node (lf 88521357631633) (lf 1035941177416278210) (lf 62129722499121) (lf 10469531676)) (node (lf 90067113590792198824411146) (lf 62127843434573) (lf 3244303) (lf 102266258800686))))) (node (node (node (node (node (lf 155659) (lf 117659421818926) (lf 155659) (lf 155659)) (lf 129205167038635) (lf 62127843434513) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213631667) (lf 1777753) (lf 3293511)) (node (lf 50029859659787) (lf 35738222026805) (lf 958565) (lf 3252619)) (node (lf 88521156264080) (lf 4899528713) (lf 1657386792259289136) (lf 10469769244))) (node (node (node (lf 221195) (lf 119858981978166) (lf 221195) (lf 221195)) (lf 11611234445) (lf 63228026183699) (lf 3227941)) (node (node (lf 30238650343447) (lf 133054732320846) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 50033349713947) (lf 3359063)) (node (lf 981886983952621714) (lf 35738221944865) (lf 127008828350631) (lf 95667175669776)) (node (lf 1417385) (lf 58829979639883) (lf 133605831098546) (lf 113260301500446))) (node (node (node (lf 5301854215) (lf 12483076154) (lf 5301854215) (lf 5301854215)) (lf 11745444006) (lf 6241820755) (lf 3211569)) (node (node (lf 819742003801809042) (lf 14630649946) (lf 819742003801809042) (lf 819742003801809042)) (lf 101167352135846) (lf 68725718605853) (lf 3490145)) (node (lf 1302559) (lf 630851) (lf 59930564976683) (lf 9664692240)) (node (lf 1035923583082487970) (lf 7315497035) (lf 2007225) (lf 12483584058))) (node (node (node (lf 5570207763) (lf 917568) (lf 5570207763) (lf 5570207763)) (lf 97318323159184) (lf 9003002018649834406036) (lf 3375425)) (node (node (lf 6789122479188201341064) (lf 16241279077) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622745) (lf 1585320401323032608) (lf 3539307)) (node (lf 53328528793617) (lf 56630151028807) (lf 62129722712141) (lf 128653061865496)) (node (lf 15637815465) (lf 1695823) (lf 3227907) (lf 15435874339)))) (node (node (node (node (lf 13020446866) (lf 15369355310) (lf 13020446866) (lf 13020446866)) (lf 1053944578930204834) (lf 101553310987325458780586000) (lf 3375389)) (node (node (lf 10182981059645284720658) (lf 16241279043) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8929043885775664726162) (lf 53332287332377) (lf 3244363)) (node (lf 87421711769747) (lf 68723570860085) (lf 2007269) (lf 3187075)) (node (lf 811043) (lf 7047028745) (lf 7852679219) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 118211795902611) (lf 3162407)) (node (node (lf 47832447049751) (lf 14362124374) (lf 47832447049751) (lf 47832447049751)) (lf 16443220149) (lf 1558295504352788506) (lf 3211609)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 127008761233574) (lf 9664225296)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 16443662549) (lf 10604027934))) (node (node (node (lf 3288604689) (lf 12483166266) (lf 3288604689) (lf 3288604689)) (lf 35737416622097) (lf 7852466261) (lf 3326259)) (node (node (lf 963870386419851410) (lf 1876064) (lf 963870386419851410) (lf 963870386419851410)) (lf 1515577) (lf 53332555702301) (lf 3195235)) (node (lf 87971601793174) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 7046766631) (lf 7315628109) (lf 1777849) (lf 1335363))) (node (node (node (lf 5570256915) (lf 13826023502) (lf 5570256915) (lf 5570256915)) (lf 32439284424723) (lf 5973401623) (lf 3506497)) (node (node (lf 7969822190145161576584) (lf 128658296356966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414163272303001642) (lf 63229100089443) (lf 3285391)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 68727060930637) (lf 86871887822876)) (node (lf 1400875) (lf 114363102478534) (lf 3350935) (lf 917539)))) (node (node (node (node (lf 581639) (lf 133052584837166) (lf 581639) (lf 581639)) (lf 4094009387) (lf 114912791199888) (lf 3359007)) (node (node (lf 117108257235091) (lf 117661569302606) (lf 117108257235091) (lf 117108257235091)) (lf 7852171315) (lf 119311441764505) (lf 3408207)) (node (lf 120407060603027) (lf 68723839311917) (lf 7047274567) (lf 3416479)) (node (lf 1859747) (lf 15638012103) (lf 7718199347) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 12214829110) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 120410953375891) (lf 3309867)) (node (node (lf 118207768879251) (lf 14362214486) (lf 118207768879251) (lf 118207768879251)) (lf 3825655847) (lf 120960977551514) (lf 3490139)) (node (lf 103914654638221) (lf 614467) (lf 62129453998121) (lf 119856431841296)) (node (lf 30239724216359) (lf 129207314784459) (lf 942167) (lf 10604118046))) (node (node (node (lf 936836693155217544) (lf 1597504) (lf 936836693155217544) (lf 936836693155217544)) (lf 62126769446953) (lf 14564368595) (lf 3359035)) (node (node (lf 48932092846101) (lf 16241279072) (lf 48932092846101) (lf 48932092846101)) (lf 35737953542169) (lf 121510733389981) (lf 3178857)) (node (lf 10671571094) (lf 1745097) (lf 129207851638955) (lf 10201096216)) (node (lf 7046897705) (lf 13758980237) (lf 1711436585663037532) (lf 14362001443))) (node (node (node (lf 12013707411) (lf 14631329882) (lf 12013707411) (lf 12013707411)) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3195205)) (node (node (lf 17044376608779) (lf 15704391786) (lf 17044376608779) (lf 17044376608779)) (lf 103916399648939) (lf 133606435250403) (lf 3482023)) (node (lf 53330676293657) (lf 127008023060679) (lf 130307900154029) (lf 100066027552796)) (node (lf 58827831894059) (lf 13893189830) (lf 3383707) (lf 1015843)))) (node (node (node (node (lf 110511187435657) (lf 12214362166) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 47834460741651) (lf 3490079)) (node (node (lf 954862087519273109) (lf 15369617486) (lf 954862087519273109) (lf 954862087519273109)) (lf 4094074901) (lf 14564368537) (lf 3342673)) (node (lf 120409073901723) (lf 103916399599773) (lf 13208337187768711561254) (lf 3383707)) (node (lf 10773348927599370633250) (lf 1663051) (lf 133605898215603) (lf 102265185058846))) (node (node (node (lf 5301985297) (lf 113262180548666) (lf 5301985297) (lf 5301985297)) (lf 96768768688294) (lf 8929188018558074372242) (lf 3440943)) (node (node (lf 100615985488019) (lf 14630559834) (lf 100615985488019) (lf 100615985488019)) (lf 11437233557518980268054) (lf 53332555817037) (lf 3375457)) (node (lf 6936696433977169445004) (lf 1663171) (lf 1049465172316979368) (lf 126453501706256)) (node (lf 127005338443943) (lf 1053962173263995074) (lf 712759) (lf 11678277678))) (node (node (node (lf 7674638256168252833928) (lf 786496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 14832836821) (lf 3522875)) (node (node (lf 84628054252200188107210760) (lf 15704342629) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12416639157) (lf 121510263619740) (lf 3359083)) (node (lf 53328528793629) (lf 1876181) (lf 129758144315562) (lf 119856968712216)) (node (lf 11342766217) (lf 15906611405) (lf 14020088509751603462204) (lf 786467))) (node (node (node (lf 14161207443) (lf 1597541) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 118761685926086) (lf 3342661)) (node (node (lf 50031738724379) (lf 1015920) (lf 50031738724379) (lf 50031738724379)) (lf 103366643826842) (lf 1876069) (lf 3309941)) (node (lf 88521357598865) (lf 1035945575462789314) (lf 62129454063665) (lf 13087506460)) (node (lf 90068884478223274941366282) (lf 53331750412361) (lf 3522833) (lf 11677466670))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119858445107246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167055019) (lf 62128917192781) (lf 3375385)) (node (node (lf 29138736029715) (lf 15705071722) (lf 29138736029715) (lf 29138736029715)) (lf 133602945163411) (lf 53332287348821) (lf 3424585)) (node (lf 50031738740763) (lf 35738222026797) (lf 1876195) (lf 3277175)) (node (lf 319523) (lf 5973352521) (lf 1990771) (lf 10469810204))) (node (node (node (lf 352267) (lf 12214599734) (lf 352267) (lf 352267)) (lf 15906218155) (lf 102158438002440724053245970) (lf 3260709)) (node (node (lf 47830836387863) (lf 13825441870) (lf 47830836387863) (lf 47830836387863)) (lf 12685090997) (lf 1558296054712647754) (lf 3424599)) (node (lf 1286173) (lf 35737953509409) (lf 127558852821190) (lf 100065222246416)) (node (lf 1482921) (lf 50033081278475) (lf 2007157) (lf 117658348077086))) (node (node (node (lf 5301985311) (lf 15369453626) (lf 5301985311) (lf 5301985311)) (lf 1450033) (lf 7852433491) (lf 3162419)) (node (node (lf 963857191877664914) (lf 133055537627226) (lf 963857191877664914) (lf 963857191877664914)) (lf 101167352135830) (lf 68725987057749) (lf 3514795)) (node (lf 2214846491) (lf 696387) (lf 58830516477995) (lf 85772107743256)) (node (lf 1035927981128999074) (lf 6241787981) (lf 16443580601) (lf 524323))) (node (node (node (lf 3422740499) (lf 16241279040) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 1761367) (lf 3408193)) (node (node (lf 7969714099905612644488) (lf 16242221170) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416524441) (lf 1585320401054597152) (lf 3244397)) (node (lf 53330676293663) (lf 43435608825863) (lf 62129722712109) (lf 10201464856)) (node (lf 15637881001) (lf 5436465227) (lf 3260675) (lf 15436374118)))) (node (node (node (node (lf 73735) (lf 126455514972206) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 114912858316945) (lf 3391773)) (node (node (lf 10182981059645553156114) (lf 16241942642) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3293515)) (node (lf 102815008792731) (lf 68723570860077) (lf 1892455) (lf 3219847)) (node (lf 1368227) (lf 99135754527527676485877768) (lf 64329148424243) (lf 10469900316))) (node (node (node (lf 5033517067) (lf 128655075131446) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 133605361361107) (lf 3309863)) (node (node (lf 84023517546404981246148614) (lf 15369683030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 9002857885867424759956) (lf 121510733439179) (lf 3359067)) (node (lf 121506840682651) (lf 1441187618644951072) (lf 1908841) (lf 13087408144)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 16443662517) (lf 15369224222))) (node (node (node (lf 82209907429036952849055752) (lf 133053390143546) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446959) (lf 5973385237) (lf 3359031)) (node (node (lf 1253401) (lf 15435874400) (lf 1253401) (lf 1253401)) (lf 35737953558581) (lf 68725987057693) (lf 3309923)) (node (lf 87971601793174) (lf 1679555) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 3825606697) (lf 14027432139) (lf 15638143161) (lf 1597603))) (node (node (node (lf 5570453523) (lf 14362001475) (lf 5570453523) (lf 5570453523)) (lf 63225878470707) (lf 5839151175) (lf 3522881)) (node (node (lf 7969822190145161560200) (lf 15435956326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 53328528777233) (lf 98531217821732469624815622) (lf 68727060930605) (lf 10469269532)) (node (lf 58827026571307) (lf 114363102478534) (lf 3482023) (lf 1335408)))) (node (node (node (node (lf 40133852209159) (lf 11677958190) (lf 40133852209159) (lf 40133852209159)) (lf 4094042157) (lf 114912791167120) (lf 3408159)) (node (node (lf 117108525670547) (lf 119860592590926) (lf 117108525670547) (lf 117108525670547)) (lf 4094107701) (lf 14564384969) (lf 3457359)) (node (lf 120409073885339) (lf 68723839311901) (lf 7047274535) (lf 3473789)) (node (lf 368675) (lf 13490512009) (lf 134706483716307) (lf 10940039198))) (node (node (node (lf 112161730035853) (lf 12482773050) (lf 112161730035853) (lf 112161730035853)) (lf 3288719403) (lf 133605092909203) (lf 3326251)) (node (node (lf 100615985504407) (lf 133055269191766) (lf 100615985504407) (lf 100615985504407)) (lf 3825655831) (lf 120410617757850) (lf 3539291)) (node (lf 121508719763613) (lf 680003) (lf 13282128667113555558440) (lf 9664462864)) (node (lf 56628003282983) (lf 129207314800843) (lf 942135) (lf 133051511095326))) (node (node (node (lf 936845489248239752) (lf 13825065024) (lf 936845489248239752) (lf 936845489248239752)) (lf 62126769446929) (lf 14832804051) (lf 3391803)) (node (node (lf 84626873552489231146975240) (lf 1015904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953443865) (lf 121510666338508) (lf 3211625)) (node (lf 1318945) (lf 1876169) (lf 129758144512202) (lf 13087473688)) (node (lf 7046766601) (lf 14832771277) (lf 1711436585663037500) (lf 14362632278))) (node (node (node (lf 14161191059) (lf 786499) (lf 14161191059) (lf 14161191059)) (lf 102816619602099) (lf 119311441748119) (lf 3227973)) (node (node (lf 32437673631771) (lf 133056611369066) (lf 32437673631771) (lf 32437673631771)) (lf 103916399583387) (lf 8634112179769926238370) (lf 3506545)) (node (lf 53330676293649) (lf 127008023109831) (lf 130307430383788) (lf 102265050841116)) (node (lf 58827026554891) (lf 1712209) (lf 3211529) (lf 1335420)))) (node (node (node (node (lf 109962438246537) (lf 13087719478) (lf 109962438246537) (lf 109962438246537)) (lf 7315234829) (lf 63228026200147) (lf 3522847)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 977398781112287384) (lf 3162451)) (node (lf 120409073868947) (lf 103916332548268) (lf 128108608643271) (lf 85771570872336)) (node (lf 1384611) (lf 50033081294923) (lf 134156727894226) (lf 10603724830))) (node (node (node (lf 3154370571) (lf 117660227125306) (lf 3154370571) (lf 3154370571)) (lf 96768768688294) (lf 8929206032956583854226) (lf 3457327)) (node (node (lf 118208171532435) (lf 15369715802) (lf 118208171532435) (lf 118208171532435)) (lf 101717107957911) (lf 68725987057755) (lf 3408225)) (node (lf 8117288054694580748428) (lf 1728707) (lf 1925227) (lf 128652524994576)) (node (lf 127005875314855) (lf 1679437) (lf 1684408939645157430) (lf 12214255651))) (node (node (node (lf 1204243) (lf 1876032) (lf 1204243) (lf 1204243)) (lf 97318457409704) (lf 16443449557) (lf 3277117)) (node (node (lf 84628054252200188107194376) (lf 15705350250) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101717107875993) (lf 53332555735073) (lf 3391851)) (node (lf 35736342749209) (lf 1026937276964864194) (lf 129207784521898) (lf 10201333784)) (node (lf 15637749927) (lf 14832738445) (lf 3162371) (lf 1335392))) (node (node (node (lf 12013756563) (lf 1876163) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 118761685926038) (lf 3162439)) (node (node (lf 32437673615379) (lf 16241361010) (lf 32437673615379) (lf 32437673615379)) (lf 103366643761306) (lf 827491) (lf 3342709)) (node (lf 88521223381137) (lf 1646665) (lf 1657386792527921232) (lf 113260167282716)) (node (lf 90068884532266470469812234) (lf 62127843434569) (lf 3424531) (lf 11677491246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ca480c43308f9 0x95c3fe49038a06 0x93c395490584a2 0xfaa482c9050e4a) (w 0xe641af49078802 0x242e1fb83f09213 0x24361fa839107e1 0x1852369c71d0da5)) (q (w 0x2446332890f8e3a 0x1c7433249138296 0x245e083814a922b 0x19ba48cc40f07e1) (w 0x246e197866f8be6 0x149a48ec1071085 0x12641af491f89ea 0x248e38e86389243))) (q (q (w 0x2122492c16709cd 0x1af2493c8c1020e 0x1c7432a4929921e 0x1ed420587208cab) (w 0x19ec35d86289257 0x24be1a6892d833a 0x18e2498c5bb1061 0xedc2584639922a)) (q (w 0x24d616682c69267 0x242249bc4330961 0x24ee1f98939879e 0x1bba49ec3cf07e5) (w 0x10441af493f8e3a 0xa1c1634941881e 0x17cc30f49438166 0x19dc38286e68c3f)))) (q (q (q (w 0x9122b9c34d0ae6 0xa141634945840e 0x12c42cb8556928f 0x252e1fb83f29293) (w 0xcba4a6c28505f5 0x13043c7494f849e 0xc243c74951918a 0x25561b083f292a7)) (q (w 0x255e0a9807902a1 0x12ca4acc09f058d 0x24ec1fa495b8236 0x59c0b187369277) (w 0x64c144800c82c7 0x1884386864692bb 0x552323c19d04e6 0xc2c194495f8186))) (q (q (w 0xe441cc848092c3 0x258e150828a8733 0xbb44b2c6550cc9 0x259e0b3830b0656) (w 0x1e0c3bf83b70f19 0x1ae4382867692d3 0x14a2268c4d1069a 0x1c5435f46b98382)) (q (w 0x25b6272896b8e26 0x53a4b7c0b902a5 0x1f5c00649718172 0x17d4388497390e2) (w 0x25de36386c492eb 0x25ee27289798cda 0x1a6234bc6f50d2d 0x24a427246998d8e))))) (q (q (q (q (w 0x1c4c38a866692fb 0x260608a800c92ff 0x1af44c1c71d0d5d 0x261e2f8865a930b) (w 0x185c4c4c7150cad 0x261e4c386b49317 0x20ec3e289811081 0x21d43ed800c9303)) (q (w 0x260408b81130fb7 0x26364c187109303 0x324c7c97b0659 0x324c8c7f71126) (w 0x323e4c8550f92 0x323efc7df10f2 0x4343e2c83b0f8a 0x180437686269327))) (q (q (w 0x19f2046c08d033a 0x2656315834d0bda 0x24824cbc37707d9 0x17bc31f4921892a) (w 0x1f8e3f1800c8c7f 0xcfc258499986be 0x1c74327499b867a 0x267613382ee8c9f)) (q (w 0x1a92353c70b0d4d 0x24fc30a46a58e3a 0x267e03c80cc8c2b 0x268642c85bd1035) (w 0x268e3cd85bd0f4d 0x1f0640f87c10019 0x20d2321c5f30c85 0x70416549a58b7a)))) (q (q (q (w 0x26a635286bc934f 0x18724d5c7150e25 0x1f5c0d845f18be2 0x19cc1a6461d915e) (w 0x23ac3fb81b08faf 0x6742f6862a8fef 0xd3414c892c8bdb 0x24b6058814e8c57)) (q (w 0x14342d049ad8232 0xcb24d8c507135f 0x4740aa49b392f2 0x26de21a847e936b) (w 0x26e60c781930595 0x26ee08e81190fb5 0x26f619d833f0905 0x219a4dfc2070ab9))) (q (q (w 0x209a4e0c8590b6a 0x30c0a949c38b7a 0x25d64ba8692938b 0x90a4e3c4f50ab1) (w 0x1c7434949c98382 0x1ac24e6c6bd1397 0x13d42d249cf8e2a 0x274e1bb83f293a3)) (q (w 0xdf24eac37107e5 0x70429549d78676 0x276e0e0824493b3 0x277618583090f25) (w 0x277e3c88309109d 0x27863b98317102d 0x278e19d83410a59 0x27963de88010019)))))) (q (q (q (q (q (w 0x26e64de89b90019 0x1f4e43687d30019 0x279e283850d0b3d 0xecc10185750ab5) (w 0x1254216847e8ab7 0x7160c781c493d3 0x27ae2dc85b3116d 0x27b60598283058d)) (q (w 0x22ea4f7c5ef0de5 0x27c63c288d7098a 0x1b7238ec71d0db9 0x27ce2a58581127e) (w 0x27d605c8179029d 0xbf24fbc9150db9 0x25fc19549f98506 0x27f638e871093f7))) (q (q (w 0xbf24ffc0bf0019 0x902500c2a1054e 0x4740a84a038402 0x281e4b282ee940b) (w 0x1c342ef4a098656 0x67400386211417 0x283e0f781f7141b 0x1a508c30305f9)) (q (w 0x275a2efc5e10bbe 0x1b742a545e18722 0x1b742a64a138bea 0x28564d586f08dbb) (w 0x8ea36ec5f50db9 0x1f7a50bc6590c7e 0x17841f84a198236 0x88410645e187ea)))) (q (q (q (w 0x195c38a863a841b 0x286e22b84dc8caf 0x19724b2c96505e1 0x2fc0aa45f38be6) (w 0x287605e81548cbb 0x13e60ca850709f1 0x156250fc6550e21 0x175c0f68a218ac2)) (q (w 0x1a4e49f86929447 0x9122f7c5ef0cd5 0x81c120493f83da 0x17be2f786f2944b) (w 0x12da379c07d02a9 0x1cda513c11f086a 0x12ca514c7ab0072 0x1bd43704a2b823e))) (q (q (w 0x88c1148240945b 0x28c60ec8240945f 0x1b7a519c1f50a99 0x97412146df8e2a) (w 0xcf419f84b6946b 0x19cc386869e946f 0x1a2638686888d3f 0x28e61a683ab0ce6)) (q (w 0x7aa51dc3b7096d 0x1d020f5c397072a 0x93c126c813049a 0x24141264a3d846a) (w 0x28fe2b185da849b 0x12da520c3710901 0x158c2c14a438866 0x291e1bb83f4948b))))) (q (q (q (q (w 0xd7a524c3110ef1 0xe6423f8a4b88ba 0x46c0aa439987ae 0x293e01e8856949b) (w 0xd7a528c1f5106d 0x6941304a5388ae 0xcec1fa426184c6 0xb1c0ed81c484c7)) (q (w 0x3252bc2cb14ab 0x98a3a5c7570e96 0x1c442ed4263867a 0x282c33945f58bea) (w 0x28323abc34d000e 0x32136c26904da 0xa14165419f833e 0x296616682c49417))) (q (q (w 0x13da52dc2850601 0xe4c1bc44f78a0e 0x297e4d984e294bb 0x136626c835909b5) (w 0x1bda26dc40b09cd 0x10cc23f4a618d8e 0x2996231859e94c7 0x32533c42f0966)) (q (w 0xf442594a698182 0x29c0a54a6b896e 0x29be14285a494db 0xb1a538c52509f1) (w 0x1c5430b4a7384f2 0xe7c1d3875694eb 0x262e4c582f0873f 0xcaa53bc3bb0961)))) (q (q (q (w 0x17d43574a79862e 0x158c2a445f5894e 0x29f61cb802094f7 0x245c358ca750d61) (w 0x1d5a53ac1070956 0x12aa20dc4230836 0x1aca211c3a501f2 0x1b8625386e10dea)) (q (w 0x1bd615282ad05f5 0x52a53fc92909cd 0x5ec4ab4a8181ee 0xd7c21483b89507) (w 0xddc2414a85867a 0x2a2625f84aa950f 0xfc2518ca310489 0x26142714a8b873a))) (q (q (w 0x5f40a94a8d8952 0x1b1653086c4951f 0x1682530c3b11231 0xc942ed4a91850a) (w 0x10242bf4a9389ca 0x43c0a84a958a62 0xcba54cc17b152f 0x1ff412a858103aa)) (q (w 0x265254dc6ef0cca 0x2a6c271819d089a 0x1af440587bb0ffe 0x1e624cac409080e) (w 0x2a6e0ab8167152e 0x1c4440b89950ba9 0x177414d832a932b 0x177638886650626))))))) (q (q (q (q (q (q (w 0x5ec54ec11102a1 0x13942ee8994953f 0x177635e87fd102e 0x201a4cac0b9151d) (w 0x5f40a64aa18866 0x27364e683ea829b 0x29fc0a54aa389ce 0x2a96200857e94ff)) (q (w 0x1d32553c1d90389 0x1afc2714aa982c2 0x19f633e834c9557 0x13d4556c5ad0b3d) (w 0x11fc03d800c955f 0x16b424985a31563 0x2ad62dd87f89567 0x25fc2ed4ab7901e))) (q (q (w 0xc2c0ba832b1573 0x20043de8ab29577 0x2acc1be83f49567 0x124c23e437d9002) (w 0x2a4e54985829567 0x201255ec5b9101d 0xdec5598abf8b72 0xdf6407837d1002)) (q (w 0x52a559ca1f0bb5 0x15445564ac19252 0x19bc53c437d86fa 0x55c0a845518d92) (w 0x1942562c7991587 0xb8c2e846518ce2 0x15442714ac78e9a 0x2b2618882ee8aa3)))) (q (q (q (w 0x138255ecabd1009 0x1fea565c57f0d8a 0x2abc1be4acd85f6 0x2b3e1bd847c86fb) (w 0x55c12380590e49 0x41c53f404d809a 0x30c3a6879902c2 0x120c242849b013e)) (q (w 0x20041bd87fb08fa 0xfc455f88030802 0x203c4098ab7050a 0x24140ee805c95a3) (w 0x16bc0d882e1058a 0x13942c18157048e 0x2ad41f888030802 0x1c4c38a86bf0de2))) (q (q (w 0x2b442d185a70baa 0xf641e985610f7a 0x203c40983e10aea 0xdf41af8817097e) (w 0x160a568c80d1002 0x2b444044ad38802 0x2b560e282c495a3 0xf4c56884b1100d)) (q (w 0x20041be835f07ba 0x25741044ad1901a 0x2b4427a85a50abe 0xdf41af83d30aea) (w 0xdf6400880d0f7a 0x1ff41858ab305d9 0xa142af87fb03da 0xdf42b082670b3a))))) (q (q (q (q (w 0x2b464c284e49567 0x2b5e08381670952 0x30c27281670f31 0x1f438a843b0d7e) (w 0x17142ea82c70e26 0x12fc25088010b4e 0xc2c5664ad98ffa 0x14bc5634acd8606)) (q (w 0x13942bf848502ea 0x1c5435f86f109c2 0x154c56685db0e26 0x2acc3fe8ad90b42) (w 0x2adc1f888030802 0xd641ec8817097e 0x154e409837d0ac2 0x1c4e1af842b157d))) (q (q (w 0xdf4400880d0aa6 0xf641f84553901e 0x154e2a9880887b3 0x20342a983d30e25) (w 0x154e407837d1002 0x2afa389c0ad0295 0xdf42a988070866 0x1c343394553901e)) (q (w 0x32339c34d0d96 0xdf440087bd086e 0x2ace03e82c68d97 0x11642cd85c50876) (w 0x89c1ce855e956f 0xd6418585770bea 0x20c142843b0ff6 0x12fc3fe8ab70b42)))) (q (q (q (w 0x1584400880d0942 0x20142de87f90832 0x2b1e21c800c956f 0x2b1c4038ab7102d) (w 0xdf440087bd0d96 0x1d321bec55309ea 0x59c0ba879912de 0x16f43fc455382ae)) (q (w 0x20043de8ac68d97 0xdf61be8808956f 0x14ec563c1bf0a51 0x16bc13d85a095b3) (w 0x19de33b834c95b7 0x2b762bf8a150ba9 0x2a2a56fc3790a4d 0x170c23f4ae187ee))) (q (q (w 0xa1c0608ae38b46 0x20043de800d156a 0x1ef45344ae5901e 0x2aa43cc4a699002) (w 0x1ef400689ff016a 0x5dc3fe49ff9002 0x29a455a4aa98e4a 0x2ba61d983f095cf)) (q (w 0x14f255ecae51579 0x169c2ec4ae583be 0x16bc13d85a295d7 0x2bbe08384aa95db) (w 0x167a33dc67b0699 0x16bc2d14af189d6 0x1a7e34f834c95e7 0x1aba35ac6c70d69)))))) (q (q (q (q (q (w 0x26c23246af922a 0x24561dc855688cb 0xb1257ac0b702a5 0x3c40aa4af78366) (w 0x2bee1bb847c95f3 0x2b7a557caaf1579 0x20042e185c11562 0x1ef63de85a50b3e)) (q (w 0x1ef2558ca1f0bb1 0x2034557835f0766 0x2af427a85571002 0xb4c19747bd86fa) (w 0x13e61a084f8955f 0x29c255ec1dd0041 0x65427b4a718676 0xa3e0c9828e89ef))) (q (q (w 0x10ea0e1c18f0385 0x14342d8443b867e 0x13ee0ca84fa8b63 0xa321bcc33b06f1) (w 0xcfc21f428d8326 0x8260c88208887f 0xee2105c1910415 0xcfc21e43b9867a)) (q (w 0x71e0c781c6887b 0xa2a1bdc33b06f5 0x644107428b8326 0xef619e83bc841f) (w 0x24e21ddc33d0775 0x142429e4939867a 0x15de28585768a7b 0x8324b1c19312c5)))) (q (q (q (w 0xcec52e420d8322 0x7f60c481fc94bb 0xeba1b7c33306dd 0xcd41d643af866a) (w 0xeae19a83aa875b 0x14da0ffc18903fd 0x14142d545378a02 0x9d60c582748b57)) (q (w 0x15c2139c18b04e5 0xcdc21345718a06 0x7ee0c481fa884f 0xdb20dcc1870371) (w 0xccc1b5436d8666 0x13c60c684f086d7 0x13ca277c18d09dd 0x2d44f4418d831a))) (q (q (w 0x191e0c5864689e7 0x321ccc9bd0731 0x62450741918322 0xe7e19a839e93d3) (w 0x1a20dc3370835 0x17ac00345e98bd2 0x178e2f180068bd7 0x1a2f2c5e5000d)) (q (w 0x17fc03840078bce 0x179e310819c80e3 0x6722ffc6230339 0x189c0ce46218c4a) (w 0x676314819c8c47 0xd32312c6750699 0x1a1c1c7434d8cf2 0x189e38385be871f))))) (q (q (q (q (w 0x16fa314c7030b7d 0x1c042df46758e12 0x183e38a860e8b7f 0x1c2304c70b0c11) (w 0x1c2c1c740718e16 0x18463638610871f 0x182a2fec6710bf9 0x19c4309460b8ce2)) (q (w 0x19c6386867e8c27 0x18c2316c70d0c59 0x1c342df46318e1a 0x19e638786cc8b7f) (w 0x178a33fc70f0d15 0x1c3c2ff45e38e1e 0x189638786248bff 0x18822f2c7050bc9))) (q (q (w 0x1c1433b46218e0a 0x1a0e37686828cef 0x188a003c6ed000d 0x1bb41a646238dda) (w 0x17e635d85f8869b 0x1a3a342c6bb0d09 0x1aec2f446878d76 0x19ee35d867a8bd3)) (q (w 0x18da301c6630c05 0x198c32646378cc6 0x198633186608c9b 0x322f5c6630bd5) (w 0x68c006418f831e 0x6560ca800c8347 0x320c9c1930019 0x1f3400641a18342)))) (q (q (q (w 0x1a2e3f0800c8cc7 0x32347c7970019 0x1fcc00646bb8fce 0x1b363f7800c8d8f) (w 0x32376c7710019 0x1c8c00647018fd6 0x2600481b0801b 0x13c20d8c7cf0361)) (q (w 0xce427744f18672 0x63619c818c89df 0x13ba278c4ff09e1 0x13fc0c644ef89fe) (w 0x13fe43f87e2831b 0x13ea381c34109ed 0xd040ca44fb8a0e 0x198e1988662832b))) (q (q (w 0x6c2345c87d0d15 0x1e8c34741b190fe 0x1aee44186ba8d1f 0x1b32363c88f0d8d) (w 0x1df437646cd9116 0x1c0644387008ddb 0x1a52006c72f0019 0x3f45644705939e)) (q (w 0x1c2615f89628e0f 0x1c2e1778a1f0bad 0x295a386c3090655 0x88c105470f80fa) (w 0x20438ac30105fa 0x1cbe175854c8e47 0x192a3b8c5ef0b05 0x1f3613987978bd2)))))))) (q (q (q (q (q (q (q (w 0x5423e7c1b30591 0x115c53247e181e2 0x168422c85a48fc7 0x1fae0f68acc8fcf) (w 0xcb23f7c3150bd9 0x12aa3f9c90513c2 0x131407e85db131a 0xd8c3ab487d8622)) (q (w 0x2f40ca436986d2 0xc2c2f7832c92c7 0x108e2628422941f 0x29ea532c41915e1) (w 0xf441f84ac9945a 0x2bc603e843a959b 0x169257ec0830875 0x17ac3684aff89d6))) (q (q (w 0xc0c2ed4b0189e2 0x1dc63b8832c9607 0x2c1602c82470659 0x168a583c00913c9) (w 0x106457f4b098832 0x2f41634aff84ce 0x14841624b0b850e 0x2c3e1338934961b)) (q (w 0x2c462a5802f0755 0x1dcc18581170ff5 0x1762589ca790656 0x10941cf4b159356) (w 0x2c5e25484ab073f 0xfaa58cc705094d 0x26342544b1b86c2 0x17544ba83ea963b)))) (q (q (q (w 0x17d24bac563074a 0x12a22fac563074a 0x2c742ec4b1f8d62 0xfaa58ec31101fa) (w 0x1e62349c57f0d26 0x2c6c23e4b218296 0x2c8e11385769637 0x2c9e2ab8b258abe)) (q (w 0x1b624acc26712b1 0x19ec3744b298cf6 0x12d22b8c21d0ae2 0x1e44f246e9876e) (w 0x12ca596c47f1657 0x10a4597c47f1656 0x2c762628b1c8853 0x24be2b7856d125d))) (q (q (w 0x175a598c11b13c9 0x158c2bf4b339356 0x162c5588706966b 0x1c1a59bc4c50b2a) (w 0x3c425a4b398be6 0x2c9e1db8b269677 0x12a259ec41908fd 0x1c3a59fc0f9098a)) (q (w 0x2034583470f8106 0x2d060b88a5e960f 0x129a34fc69f084d 0xdba5a1c419074a) (w 0x1143ab4b45802a 0x2d264bb84e0968f 0x129a5a5c0b908fd 0x13d420c8557073a))))) (q (q (q (q (w 0x19bc34d4b4d8f7a 0xfac3408b44969f 0x5d41954b518c4a 0x2d562b185d496a7) (w 0x2d5e1b0841908f9 0x10fa5acc907094e 0x2d6e240847d00fa 0x12a258bc011162d)) (q (w 0x2d7e0788b5d8832 0x2c5e0838b17122d 0x24525b0c3750a4d 0xb6c1634b6386a6) (w 0x2d165a283ea96cb 0x200427a8b631699 0x154c3fe4b638942 0x540368b0096cf))) (q (q (w 0x12ac2538549004a 0x272c4c1871d07d6 0x2c061d284e10d7a 0x1a04213834b1689) (w 0x1b400385e30d42 0x12ac2538025002a 0x1af44e5898307d6 0x13d42ab4b6989c2)) (q (w 0x2db61ba848096d7 0xf0e1e383c307d5 0x12c41e3c43513c9 0xfac01483ae96df) (w 0x2cbe2198b2e8053 0x138a5b8c5ed0db5 0x2dd62ec8b7392d6 0x11f25bbc97909c5)))) (q (q (q (w 0x1ef41ba891f0736 0x89c1a9857696f3 0x13d45b5855f06fa 0x2df614389e496f7) (w 0x2dfe29683950a51 0x2d025c0c11705f9 0xf4448a4b418612 0x52a5c1c4f516d6)) (q (w 0x20421e4b8592fa 0x1fc163443d896a 0x26725c4c079170f 0x2e2e25985a301e2) (w 0x1ff2391c0830e45 0x1dcc3fe816d0fe6 0x15b42bf47f38e4a 0xd541ba8b5a971b))) (q (q (w 0x2e4604f8b3c971f 0xb125c9c39d0969 0x2e442544b95850a 0x2c7e58f814a9723) (w 0xcaa5cbc5ed0dfd 0x134c1af4b99859a 0xf745914b9b89aa 0x2052591c5570abe)) (q (w 0x18cc0fe4b9d8b6a 0x2cc44af4b9f8c42 0x2cc63cc85b70ff2 0x20525d0c5b3101d) (w 0x2cc65ce88051662 0x2e8e01486890fad 0x14da598cb31100d 0x5ec0a84b299652)))))) (q (q (q (q (q (w 0x13944b585da974b 0x2ea62678311174f 0x204a5d5cba50ee5 0x70c2944bad8802) (w 0xb24150828e975f 0x2e6c3b94bb18596 0x14dc0fd837f1752 0x152c36d86330752)) (q (w 0x16242f6862114f6 0x176c0e982170b52 0x158c2bf85830baa 0x1eec405880d1002) (w 0x1b0c4f786bd0e3a 0x12e427286bf1356 0xdd424b84808753 0x24e622a89389767))) (q (q (w 0x2ed624b849306bd 0x2d825dbc5390a4d 0x10d423e4b618a72 0xed41af89e506ea) (w 0x10a45b7880d1002 0x2dba214c805100e 0x20142148bb5076a 0x205440688010b6a)) (q (w 0x121c2704429900e 0xe4c56f4b6f898e 0x10a45d04bb98a4e 0x1045a34429902a) (w 0x11741eb8908968f 0x2eee0b387fc9213 0x2c6e1ce84af1635 0x2c6c1e38b2d096d)))) (q (q (q (w 0x1af44e585b5100a 0x12e440a8bbb09ca 0x2c125dec8130802 0x1ff40c087f313c2) (w 0xf7c26a874d02c2 0x20143378bb50936 0x242427085b50d92 0x20344008bbd090a)) (q (w 0x100425c8145102a 0x2cc421488091026 0x10f425843df900e 0x10f6185832a8853) (w 0x160c1c581d31651 0x45425947f38afe 0x2ca64f28435160b 0x1dcc4f084cf174d))) (q (q (w 0x20143fe81671652 0x204c20085630b6a 0xcb25d3c817102a 0x2e9c4084bbd8616) (w 0xf7c5988809100e 0x2efe2f4862e974f 0x2eb45dd83a91025 0x205c40888150a1e)) (q (w 0xf7c5d388151742 0xea65988809100e 0xbec17f807f0519 0x1ff44828bbc851b) (w 0x179c31881fa87bf 0x2e9e29785269663 0x30c23f8b5f02a9 0x116429185d096bf))))) (q (q (q (q (w 0xb8c23f84810592 0x123c1c74bbb8176 0x176c2bc80d107d2 0x245c58b8a890656) (w 0x1b04083830b177a 0x260c364861f0cde 0x139435f89ab0d7a 0x2792068c4bf0802)) (q (w 0xc0c25480f113f2 0x205c2ea85db0b16 0x52a2bcc5b70ff2 0xd8448349f99722) (w 0x10642528b1788fa 0x30414180849723 0x1fec4f2842d012e 0x11045dd874d01a2))) (q (q (w 0x202c406880106be 0x203c2508b8f0f76 0x3e43b980f10b66 0x1fe45af879913f2) (w 0x2054364861f0b6e 0x100427286bd1306 0xea440b84bf1026 0x2e7440287fd0aa6)) (q (w 0xa0c16540979012 0x14944f280c101a3 0x2d6c2bc85610aae 0x25c08383590ff6) (w 0x27e45c884a7073a 0x203c3fc8b5f0f32 0x260c4d585b30b6e 0x1af435f861f1396)))) (q (q (q (w 0x10042a984e50d92 0x2e7440288130ffa 0x205c25f88150942 0x2d7a04bc8090752) (w 0x55c0a945799306 0x283e507858496bf 0x16245c7c71d14f5 0x158c2bf8add0dde)) (q (w 0x205429788130802 0xea425f8811074a 0x2e462c4854895bb 0x25d448386950dbe) (w 0x158c407852706c2 0x2b7440985b30802 0x13ec40a8817097e 0x25c40883a51002))) (q (q (w 0xe7a04bc8090752 0xa5c047439f883e 0x3e40a380dd01b2 0x51e04f80c30f32) (w 0x25d604f80c31641 0x51a56ec5210591 0x176430087d7070a 0x109400385df0906)) (q (w 0x9420c858b083e 0x2a242538361002a 0x272c4c189ab07d6 0x1b2435e86bf0c16) (w 0x1eec3ff880b09c2 0x1fe42da8805097e 0x51e24288150b6e 0x5c1b38535071d))))))) (q (q (q (q (q (q (w 0x18cc2f286770c42 0xbcc2b7830d03fa 0x165425285d50bb2 0x202c2c5841f084a) (w 0xe9c1d287bb0ffe 0xd9e1858a5e802f 0x2b140bd87fd120a 0x1dcc3cc80c3029e)) (q (w 0x12a407880fd020e 0xefc2db87f9002e 0x1d34400880d176a 0x20542da88050936) (w 0x260c36485f30d82 0x138435f89ab0d7a 0x25c24283a9097e 0x120c2928556802f))) (q (q (w 0x17544ba85610592 0x201420c858b094a 0xe742db87f90b6a 0x6fc13b8b06870b) (w 0x81453482c9058e 0xbfc2b08b02871f 0x12a4078838f0aba 0x5c0ba87fb070a)) (q (w 0x187c2e688130ffa 0x26ac35e89830d92 0xe7424284e10d7e 0x2eb40a383a51022) (w 0x1d3425f85b70ff2 0x20145da83bf0936 0x200440688150b6a 0x2b7200bc3a9012e)))) (q (q (q (w 0x5c40b40978b9e 0x5e40a8ba11012 0xe4c5dc84750f79 0x51e400891f09ea) (w 0x1af41ce8983094d 0x10042ce84e10aae 0x12fc2e68813058e 0xdf42dd87f9090a)) (q (w 0x125c3de84770832 0x51c40785b9100a 0x2a841f280170b92 0x16e440284970f7a) (w 0xf942e48147101e 0x1342724147802e 0xf3c4f786bf0b0a 0x245435989cf07aa))) (q (q (w 0x2dec1be8b4d0802 0x200427a85391026 0x205c25f84a107ca 0x29a4163404d8a5e) (w 0x27e408387fb050a 0x187c4c185790f32 0x154c27286c90d7a 0x172c40987fd0802)) (q (w 0x205c25f8147002e 0x13440785bb0ff2 0x1344078abf002e 0x27ec2ec404d802e) (w 0xa1410282fa870b 0xc0c18587fb071f 0x1d340ba8385074f 0xb8417187fd160e))))) (q (q (q (q (w 0x2e6416343a9859a 0xa1417e8a690606 0x27e407881070ff6 0x260c00b85790f32) (w 0xdd41be8b62883f 0x1fe42dd880f123e 0x19bc30f8983083e 0x154c27286c90d7a)) (q (w 0x2a4a20fc01707ca 0x15844d586c30dde 0x245434a86971396 0x2b7c1ce8353120e) (w 0x247c27a8b7b06c2 0x107c40285b9101e 0x13440987fd0802 0xf9440084a1097e))) (q (q (w 0x13640b8147002e 0x2de423f8ae7101d 0x10e42d2441f8866 0x13d44f28b7d094b) (w 0x16f42dc87f9101e 0x134403841f100a 0x5c4048817028e 0x10042b18aca809b)) (q (w 0x1ffc5d68b68828f 0x15e600b85870f76 0x13842888b8f0d79 0x15e44098401028e) (w 0x121440883a508ce 0x158c5804579897e 0x16e440984bf0802 0x1ffc40b8579100a)))) (q (q (q (w 0x202400b85870f76 0x15e6242804d1022 0x260c483846f094d 0x100427086bd1396) (w 0x272c4c18b5888df 0x1394300c6bd0b9f 0x204c3fe84010aa6 0x205c25f8811074a)) (q (w 0x11a458c89068d83 0x2014409846f08d6 0xe9440b84bf0d82 0x13440485791022) (w 0x16ac1a5853688df 0x1bec36b850f0af3 0x167c31185ff09ee 0x74c2d3829f042e))) (q (q (w 0x26ac2c185d50bb6 0x138436186bf13de 0x161c2008563028e 0x1eec40588130d83) (w 0x10cc40084851022 0x204a48ac817002e 0x2e020a3c52f028e 0xc2c4f087fb050a)) (q (w 0x152c3f585da93f3 0x1af435f871d1356 0x158c36084e10b3a 0x204c3fe84eb0802) (w 0x200440b81471772 0x20441f287bb1016 0x16e44078485002e 0x11bc4038915100a)))))) (q (q (q (q (q (w 0x13c20a3c809009a 0x29ec1b186738ce6 0x27921b1c5630d26 0x25dc3714693822a) (w 0x1a4e34984b28fd7 0x1a4a48ac17509cd 0x12e42678773156e 0x11bc40381470d27)) (q (w 0x51e40b80171012 0x272c58d8b2d1485 0x1ff42a984e50d7a 0x2cbc25c84330802) (w 0x27ee1eb835e8aa7 0x176a2a9c5531025 0xe7418584b10972 0x13ac1428a7b0ff6))) (q (q (w 0x17043fe859f0b46 0x26ac377871d002e 0x158c200857f0de2 0x2452549c52f1026) (w 0xb8c3a687fd0916 0x2afe58685a0922b 0x176c17784b91675 0x99c14287fb0616)) (q (w 0x24542e087fd157e 0xd7c1df8363073a 0x26ac5b78a93085e 0x1bc42f9871d12ee) (w 0x15fc37c86ef0dee 0x14e440984010ac6 0x202c40688010a5e 0x203c00b85870ffe)))) (q (q (q (w 0x2a4e14282fc86c7 0x2c4c181830b0ff6 0x1b240ba866f0656 0xb8c48a874d0ffa) (w 0xb1a48ac017059a 0xd4c56f85991656 0xf944008a770966 0x241c1d087f294ef)) (q (w 0x121c23589cb13de 0x175436087110e2e 0x202c4008a770972 0x16f43fc87bb0ffe) (w 0x100440285b9101e 0x2adc2d388110ac6 0xd8c20089150ba2 0x20142dc85bd0ff2))) (q (q (w 0x204440b80170aa6 0x11bc40381471026 0x2cd200bc809009a 0x9fc2d1404d8802) (w 0x2bf42d041478b5e 0xa1456a43638b3e 0x11be27a8b608743 0x1e622a9c3771275)) (q (w 0x3c408380fd1756 0x1fce1db83f08d83 0x149a48ac5b51009 0x27fc0a94a7786ee) (w 0x2ade0ab81610f32 0x154a55fc3b306bd 0x16cc402880f0926 0x200c40688010b6a))))) (q (q (q (q (w 0x8222a9c815002e 0x17fc3224ac5844e 0x27fc568425984b2 0x12041fa839d094e) (w 0x202457d83770832 0xf1c57d464587ee 0x16d42d98805101e 0x274a1e3c0171006)) (q (w 0x200c5d088070c8a 0x191640a8553002e 0x1e643928a8313c9 0x5c40b381770ee6) (w 0x2a0e16685d093ff 0xf1c40a86451229 0x160a1e3c553102a 0x2e6c25a45538d8a))) (q (q (w 0xd541b88b5a8c8b 0x2b7613382c69597 0x17b204ac0950109 0x2d32573c25304aa) (w 0x191a1bec46f06fa 0x125c3de4afd8526 0xea220fc41f0866 0xa1453482c705ba)) (q (w 0x205c2ec830b0ff6 0x77c23b85d08753 0xe842d182c7058a 0x25d456e4a69850a) (w 0xf7c360830b05de 0x187c3378a690ff6 0x2c1a1efc7fd0be6 0xb74170832b074e)))) (q (q (q (w 0xea42d383df059a 0x203c2dd87fd0ff2 0x202420f880706fa 0x1b2433783c7102e) (w 0x1afc4d586bd1306 0x2de41be8aa0874f 0x20245b383a686fb 0x2df42d243a79026)) (q (w 0xedc40384a70832 0x1fe427a8b7b073a 0xea62dc85bd101e 0x5c40183a7100a) (w 0xe9e35e8983078e 0x3b400d81c50591 0x1ff21efc2e30176 0x10c41af441f93fe))) (q (q (w 0xdcc360c9e50f7a 0x138a3dec80d1002 0xe9e40483a7083e 0x107e53d8a65094d) (w 0x17b436d86ff0af1 0x15fc2c181d3042e 0xfdc4e94579853e 0x1eec405850f0af2)) (q (w 0x176c36189ef0b0e 0x158c35f89ab0baa 0x41c4af87988db7 0x201c3fd8a8d01e2) (w 0x1fe420c8433050a 0x13dc2dd859f0b42 0x169c40086db101e 0x158c35f89ab0baa))))))))) (q (q (q (q (q (q (q (q (w 0x2a2c20f44f79022 0x201c4fc87fc883f 0x15e43fc83f7083e 0x13dc40285b90b7a) (w 0x5c40187bb1016 0x1af438e89830b0e 0x17542d386c313de 0x1afc4d585db0606)) (q (w 0x107e40b88110ac6 0xc2c4f08a9b0ff5 0x1afc4d585db0ffa 0x204420f88170ac6) (w 0x19ec37e85aa883f 0x126c0ab83de89ef 0x203c55a8ab70e9a 0xf7e00b880313a6))) (q (q (w 0x1e643a680b7151d 0x1bf63fe816702ea 0x1c941ef88050d96 0x138c27083f70816) (w 0xf1c40483a7083e 0xf4452543a79026 0x107e297852a87bf 0x260c36d837d1021)) (q (w 0x101c27b437d8d7a 0x176c2ea8579053e 0x202c1d488110ac6 0x5c40187bb0ffe) (w 0x260c40b88130b0e 0x26ac36189ef0d7a 0x201424484870d7e 0x205c287881306fa)))) (q (q (q (w 0x13921bec0171006 0xea64e983f716ce 0x1ef448f85390d81 0x20344008b7b0766) (w 0x1b0637e8aa88af3 0x1b8453d46cb89ca 0x19ec36784f11516 0x202c36583f7080e)) (q (w 0x176a365c5870ffe 0x1c7438b85dd062a 0x17763fe8817145a 0x13c42ee8b1114f5) (w 0x19ec3eb86cf0d12 0x1b2c36084e5080e 0x202c2de84690ff2 0x122428785870ffe))) (q (q (w 0x200c1d48805090e 0x204440b8563002e 0x200c1be88130af2 0x2e5c2d54017802e) (w 0xa7c22684f686fb 0x10dc060847e853f 0x15e62158aac8753 0xa7e2ed829f0ba9)) (q (w 0x1fe440283a913c9 0x203c24285bb0b72 0x10e408f84b68bbb 0x202400b85dc8d13) (w 0x246200bc3a7078e 0xecc1f643a78766 0xfb621b847e878f 0x1b222eecaeb06c5))))) (q (q (q (q (w 0xa2418046c19236 0x1b6e1e88a528d97 0x1b862bf86c509cd 0x2ca21d5c3ab0a91) (w 0x201c26787730972 0x202400b8817097e 0x201a37ec815122a 0x5c40b84bf0d26)) (q (w 0x2c1200bc6fd1012 0x115421f46938872 0x120403e8afa8dfb 0x1e4543472586ee) (w 0xdcc5db474d8102 0x1e6636285848ee7 0xbf23ddc40b09b6 0x2f40a747bd92ba))) (q (q (w 0x20064c382f08ff7 0x136a401c2670589 0x139a2a9c40b0aa6 0x7b42a548098f32) (w 0x203607e84a89017 0x20d2407c07d031d 0x20ca408c4e5099e 0x1004418481393a2)) (q (w 0x245625f8834902f 0x2321b3c4bf06cd 0x354227829900ca 0x4ac25481cf0432) (w 0x260c195832d025a 0x1b2435e866f0c26 0x205c41040658612 0xa4c14a8384811b)))) (q (q (q (w 0x19242108273106a 0x110c5a5834d1046 0x12a403783c10832 0x19544c182ef0956) (w 0xe1c2428829103a 0xf2c227862a81ab 0x4b409581cf0432 0x1834195832d0433)) (q (w 0x207407e80d50cca 0x3561c388290f7e 0x20c214cc10d0f81 0x133c2a8442184a2) (w 0xc5c2678a5e889f 0x184e18b87748aa3 0xc0c18582fd1031 0x192610383008c57))) (q (q (w 0x20c240bcbbd1035 0x25ec5de491984ae 0x25d641a891b897e 0x1f024e9c4f50abd) (w 0x130441349e180f2 0x27e618885da93cb 0xbc44ffc1ed0481 0x20c41278a538ff2)) (q (w 0xc2412380f10be6 0x206c0bd87751032 0x299639389e102a6 0x20d42bd84cf0bb5) (w 0x206418488271062 0x54c40d817b0eea 0x299438d872713c2 0x46453286c91022)))))) (q (q (q (q (q (w 0x1dd441381570f82 0x1c9c4f0815302f6 0x122c23f88229023 0x20644f28b41090a) (w 0x46c08c8081104a 0x5f43a7881b104e 0x27840a9817b0eea 0x20463e088110e4e)) (q (w 0x91c21085f314a5 0xc242718b410d92 0x35403284e48843 0x20644f283090842) (w 0x4643ba8185104a 0x20a43df810d0236 0x1f04408804b01e2 0x1964ab87c08097))) (q (q (w 0x12e413881b0096 0x206a06acab91779 0x12c14c877502da 0x16e4416404b9022) (w 0x12fc4ad88248843 0x55403e88270972 0x204c41648118096 0x2fc41185b90b6a)) (q (w 0x18aa409c07d00f6 0x208a315c81b0096 0x2c405f874f0916 0x95c267898e93cb) (w 0x12c4098154931f 0x204c51f882e9027 0x1afc4d5807b0c56 0x279441a881109c6)))) (q (q (q (w 0x12c0a8815702aa 0x2912025c831104e 0x12c3e0462b8bde 0x204602388208097) (w 0x204e07f81030bd5 0xc4c195829b0bb1 0xc2c4b28bbc93cb 0x40408285e894a7)) (q (w 0xc1416a832a94cb 0x924125819c94d3 0xbfc15183008493 0x20ac00487c08497) (w 0x2a6e2758ba69517 0x2a8622f84550b3d 0xbfa554c03b1041 0x13d45504ab5840e))) (q (q (w 0x2ae60588154956f 0x91256ec4550875 0x1e6a575ca31038e 0x1bc3234b018096) (w 0x29c62c38a709607 0x836121820d0489 0x2c1625a80810961 0x2c1e273896b0bad)) (q (w 0x2bc2586c1bd0a51 0xf3c1de4af188aa 0x2c4e4c284a69623 0x4643e04b1989c6) (w 0x15641e983b89637 0x2ca614482fc9643 0x15402c81e314f9 0x71e0ef81c683c7))))) (q (q (q (q (w 0x2c965b584f51649 0x207c3e0895d0949 0x9fc2d785a09657 0x2cbe0de823e965b) (w 0x2cee17f807f05f5 0x12025a0c37306bd 0x12da5a6c2c90b9a 0x11d449d4b5980f2)) (q (w 0x11f4407848096b7 0x2d9e22e84b296c7 0xd7a5b4c3d707e1 0x2fc5264b6796ce) (w 0x2dee4b2832c96f3 0x1ec0c94b7d8612 0x12d422b89fa9703 0xfc41c889fb896e))) (q (q (w 0xa94145439187ea 0xb1a5c7c5a50b3e 0x2c441f94b9785c6 0x12025ccc3f51623) (w 0xdea49cc3f31272 0x2e76241847f0726 0x10cc2d24ba1886a 0x167c15285a4974f)) (q (w 0x8545064bab8866 0x2eac14585a4975b 0x285451f4bab8866 0x2d9e5358b66942b) (w 0x18ae12b862b1779 0xcbc5dbc2470481 0x2eee0e082c89773 0x2f060c8818f0489)))) (q (q (q (w 0x149c29681df0385 0x2f160ba875c9787 0xbb25e3c09101d1 0x2b142ab46578cae) (w 0x2fc0a74ac58abe 0x2f2e05f874a9793 0xd7a5e6c3770a59 0xddc5e14bcf86ea)) (q (w 0x76c14782c697a3 0x2f4e5d881c5034e 0x13a652286c509d1 0x141c2848a7711b5) (w 0x2abe1278aae97ab 0xddc5238939150d 0x2d6e22a8b5a9273 0x14aa31cc6390475))) (q (q (w 0xe542404bd786ee 0xf439b4bd98736 0x2f76117857697b7 0x120c23f837516cd) (w 0x46c3794b67937a 0x2f7e05e89728de7 0x291250aca151489 0x2f7c0aa4be18816)) (q (w 0x2f965c082c497c7 0x1f42d14be78592 0x2fae03f815497d3 0x2fbe05e8bed858e) (w 0x2fc62ac83d30abd 0x1b825f9c4050b09 0x11c3d546e18802 0x2fde18b878497eb))))))) (q (q (q (q (q (q (w 0x21743cf81650e55 0x5840a987a882cb 0x53a5fcc1570eba 0x1e4c0b087b9021e) (w 0x2fe425f84c10ed6 0x100427084e702ae 0x1e9407b877e97f3 0x3dc3c74bfb907a)) (q (w 0x138a5fec84d0f6a 0x16f44544bff899e 0x93c42b4c01904a 0x15645ee82fe9807) (w 0x11c3cf4bdd97e2 0x4741804c0590ae 0x24b608d892c980f 0x6c40c8818f047d))) (q (q (w 0x302e00487c49813 0x1ebc50180091811 0x1ebc004868e9813 0x303e00487c8981b) (w 0x303a608c85f0402 0x4640aa4c0f90be 0x4643e44c138162 0x305e51782fe982b)) (q (w 0xde260cc083096d 0x13d42944b7f96fe 0x307615382fa9837 0x8fa60fc0810b45) (w 0x832610c1e103b6 0x305a611c2450406 0xa8460e4c178402 0x100c20588a2983b)))) (q (q (q (w 0x12fc26087928807 0x210c08c87de984b 0x17b436884f0984f 0x30ae1d283ea9853) (w 0x2e72616c10d1791 0x4645e44c2f886e 0x12dc53583ba9793 0x30ce08c865c9863)) (q (w 0x50a61ac0c31371 0xf43934c379736 0x1e0c26788c89873 0xf444b4c25984a) (w 0x158c2a94c3b8e6a 0x2c262d38b08987b 0x2ca24f8cc2513e1 0x158c3d94c1f983e))) (q (q (w 0x3106062847e987f 0x8b40d281ab1811 0x10541a984169813 0x105e20084e4882b) (w 0x12aa621c01d01cd 0x45c2594c45874a 0x6e40cd8272988f 0x1ac2f4862f0c96)) (q (w 0x8ec17682f10026 0xca433289230caa 0x94178462f83ea 0x18bc3328c498caa) (w 0x3122194c1f50652 0x7d42a5462f83ea 0x312e25f87a89893 0x31361cd8393123d))))) (q (q (q (q (w 0x313e1d983d916d5 0x257460681bd1589 0x1e8c2cf85a50b5e 0x313c1af4c5189ea) (w 0x313e3d787a30b5a 0x1684629c0830d1d 0xdcc27a8c4f18ab 0x315e29d8528989f)) (q (w 0x15d4628cc51181a 0x16bc1af83b316d6 0x1e8c627859f0b5a 0x15d61b984f50f5e) (w 0x1a3a627c3030285 0x10e43474c59886e 0x15d41a98b250772 0x31662ba8c5906f2))) (q (q (w 0x13d45b5822718a1 0x6f44ae820898a3 0x1e8c606853b0a52 0x2ce434d4c5b89ea) (w 0x1eac0a189070eda 0xd84347807f00ea 0x8143ce82670f4a 0x1ea43da8c5b0446)) (q (w 0xe741da83d107aa 0x1e8c1af8bf118a2 0x16bc2d685750f5e 0x1e6a2bac4f50b4a) (w 0x1e9c34782870b7a 0x31642d2857506ea 0xb222bac7b909ea 0x31542cf4b398b96)))) (q (q (q (w 0x15d627a857518a3 0x314627a85af18a1 0x166c2e382c71785 0x77c6288c0d0406) (w 0x15d4296880f123e 0x314c2d087a309ea 0xa1c5e1459b89ea 0x166c2d245c78d1e)) (q (w 0x314460682030b8e 0x247c27a852d03be 0x3024145459b8aea 0x1f9c2e381ab0382) (w 0x1e8c2bb853906be 0x15d4296891f0f5e 0x13d42cd8bf10ab2 0x302629c835e8b8f))) (q (q (w 0x1e8c041859f0b5a 0x2fc42ba891f0f5e 0x171e2e384f50b36 0x2fc42e387e71811) (w 0x13d42ba891f0b36 0x23e22bac7af0f46 0x26e44b9459b874a 0x3026040847e8b8f)) (q (w 0x3146468848b0ec9 0x314e3b4848b11a9 0xa3a62ac7030b49 0x316616482c500f6) (w 0x1eda11ec1ed0479 0x31763d88c5b8aea 0x171a62fc0bf1781 0x3186061895f0232)))))) (q (q (q (q (q (w 0xef61a983bd1219 0x27c2486cb8105f9 0x6e2631c4b90966 0x1b5c31686250006) (w 0x14040e685370daa 0x1c840bb87aa8007 0x81c37a416382c6 0x319e0f6855c98cb)) (q (w 0x13ea554caa90e4d 0xcfc40744fb8682 0x2bc623b8af0901f 0x2f7a572c50915c9) (w 0x58c0b24bdf8186 0x59619e83de82c7 0x64a1efc33f0db5 0x257c5f146db8012))) (q (q (w 0x1a7e19b869e97c7 0x27ea27bc50509ed 0xcfc5ad49fb946e 0x15460b8855096b7) (w 0x155a497c503125d 0x6c436d43b98772 0x2b2e24b8aca8db7 0x2cda60fc289183d)) (q (w 0x17ec0244b378622 0x211c60540498bca 0x17ee1bc891e8bcb 0xe424ffc9ff0a95) (w 0x148c0e34391876e 0x302e1d2887c838f 0x2e72634c0bd14e5 0xa8c1634c6b8832)))) (q (q (q (w 0x31be1bd848098db 0x31c635f89ab147d 0xb2a639c10d0ff5 0x152a63ac0bd050e) (w 0xef44eb4c778ac6 0x5ac3bc43bd9732 0x31a6634800898f3 0x31ee05e8b870ff5)) (q (w 0x156263ec0b7029d 0x2dc429b4c7f8412 0x32060c78be696e3 0x2262641c0bd1781) (w 0x15da642c737080a 0x2f02643c55917e2 0x2f45264c898012 0x2dfe5bf852c9917))) (q (q (w 0x2fb25c3c0bd170d 0x32361318c811906 0x323e4b98bdf1379 0x153a648c3a50959) (w 0x1e40914c93874a 0x325e03c80c4992b 0xb1a64cc07905f9 0x7645ca4c9b8176)) (q (w 0x240ca4c9d8742 0x9dc36d4c9f8a0e 0x6c4004818e9943 0x116622c85b09947) (w 0xbf22d8c6230cbd 0x167a60cc11f1832 0x31c420b4ca58866 0x329e05185ea98e3))))) (q (q (q (q (w 0xc0417f831d1941 0x32ae03c83009953 0x19f2656c6c51489 0xe4c5254caf95ce) (w 0x292e23f8483137a 0x1562658c28305f5 0xb12659cc87045a 0x6ec1214cb584ee)) (q (w 0x32e606082c6996f 0x328265dc1c10589 0x32f616382c9037e 0x2c262548b090bb1) (w 0x1e6c65fc5bb0f61 0x1edc2ba87b29983 0x33160618bba9987 0x331e16e82e1193d))) (q (q (w 0x1d2a4eac9d506bd 0x80459d4cc9817a 0x333600481909997 0x333e44e80090fa5) (w 0x22ea668c2790589 0x29d2669c899074a 0xf44524cd5874a 0x16ec4784cd78e86)) (q (w 0x2b4052875a99b3 0x337600487de99b7 0x20fa66fc0f90eed 0x33863a8879d014e) (w 0x336c3a780a71045 0x33764668cdc99b7 0x338e46d80090d75 0x1532672c0090d8d)))) (q (q (q (w 0x292c2594ce7873a 0x2402525c43314d6 0x168a1cac3950736 0xe541af84631702) (w 0x12cc5358a371496 0x9c5d643958866 0x81c518439b8476 0xc042aa8a6e975b)) (q (w 0x33a608f86890872 0x2262675c5c51521 0x17142d14ced808e 0x2f6e5ed889899df) (w 0x2262678c1ed0475 0x93c1964cf397ea 0xb4c0af832a99eb 0x32ce659824099ef))) (q (q (w 0x169c2f6856f0bad 0x13ac0c685a10da2 0xbbc01581fc99f3 0x2fa41634cfb85da) (w 0x2e045f44cfd850e 0xf861f0857697d3 0x33fe28b81cd0a6d 0x9cc2d5864d0dfd)) (q (w 0x16f445b4273852a 0x2414432464d8b6e 0x158c6244905947a 0x340614285a29893) (w 0x20c681c07b08fd 0x341e40084aa9a0b 0x285a684c3f11129 0x20fc18582ed0a36)))))))) (q (q (q (q (q (q (q (w 0x22ca50bc267050a 0x13ac2b085410aae 0x10046844541873a 0x248c377858307ee) (w 0x171416281b30476 0x22ac2758a170b42 0x216445a824f1172 0x22ca2a0c541073a)) (q (w 0x13ac0f685470abe 0x2ba45934547873a 0x16ec4114a17912a 0x15062a385411a17) (w 0x22d41fb8401142d 0x155c1db88948a8f 0x343657a87a6942f 0x20fa63dcc7b1901))) (q (q (w 0x131c33d4d0f944a 0x344e1db88a89a23 0x32ca3f7c3130fdd 0xc2c41f8d15840e) (w 0x59c686875a9a2f 0x255c4b94d0d82ae 0x34660ab81670f4e 0x2e3268dc9ed12e5)) (q (w 0x9c0ff4b8d880e 0x339e0f68ce69a3b 0x1bfa68fc24107e2 0x347c44a4d2195ce) (w 0x1e9c54b87809a47 0x34960ab816702e2 0x16042f78d27865e 0x34ae14484a49a53)))) (q (q (q (w 0x349e4b08d27107d 0x1772691c3f71a45 0x22a433d84bf0882 0x16145c685470812) (w 0x22dc0c685110d9e 0x22b4437830b0b66 0x22e442c88ab09d6 0x199c4d588b3116a)) (q (w 0x8ea2eec66b13de 0x144c2b78d1d9a3a 0x208a289c5850b06 0x129c2dd841914de) (w 0x144c2a388a9097e 0x15040c686d10c6e 0x345440289eb0b0e 0x260c4f785dd107e))) (q (q (w 0x13ac332866b1246 0x22cc45a88b91156 0x150668c8bbc8a27 0x2a2468945479172) (w 0x2e5440789468bbb 0x208c697ca6f1a5b 0x151c41f85bb13d6 0x13ac2898d27059a)) (q (w 0x144e45c88591156 0x15ec4548029142d 0x151e2eb84bf0ac2 0x2b9c67d82950bb2) (w 0x1b3c36886870c6e 0x6342888519171a 0x272c2d989ab13de 0x1994333866b0caa))))) (q (q (q (q (w 0x94c45587d5115a 0x201468a883f1a2e 0x216445a8513049e 0x285e45c84eb1166) (w 0x1c445c6854713c9 0x196432a89ef0d2e 0x2b9c149829b19f6 0x1b3c36886870c6e)) (q (w 0x16cc2888519031a 0x346441f8a170656 0x94c4028d171a2a 0x22b44598513049e) (w 0x216445584eb0faa 0x28fa0c6c8b51172 0x19941858bbd09be 0x137e3778a450e22))) (q (q (w 0x347c12d825d0c39 0x151e0ba8d0c8a27 0x20fa343c80f1729 0xb342a38bbd1a5e) (w 0x160437c866f1a4e 0x13ac2dd85111046 0x22e42b188591156 0x63427688b7116a)) (q (w 0x131c14d84f68a8f 0x28fc2eb832b0996 0x131c33e4a178ac6 0x348c2bf4d0d8996) (w 0x19ac38e89ef009a 0x16aa697c5630cca 0x175c263829b1a42 0x1bc44bb89ab09ca)))) (q (q (q (w 0x347a690c57f0dee 0x285c44a87110e3a 0x34841fb84090802 0x1f54456886f0656) (w 0x20146978d190ac6 0x34b250bc247049e 0x20fc68fca6f19d6 0x14444118a170616)) (q (w 0x13b445b85470b76 0x216445584eb031a 0x321a0c6c8b51172 0x33ec176821103da) (w 0x151e2658d1089db 0x12fc454892d12e5 0x31cc4b9492d8bb2 0x187410185589a23))) (q (q (w 0x724696c5611a43 0x169c2d78cf90bae 0x22dc31485a104d2 0x22d427682670b26) (w 0x22cc27587d5115a 0x13bc36886370cf2 0x26ac3328655031a 0xbb2134c8050cce)) (q (w 0x13ac2c985891446 0x199c4d586650caa 0x7b40d58c8689db 0x99c04182ed0516) (w 0x1562511c5a10b3e 0x14a42b081b319e2 0x288c2d385c10bae 0x13b445b86290562)))))) (q (q (q (q (q (w 0x248c32a89ab04d2 0x22c427586650cce 0x63427786791166 0x344441144ed907e) (w 0x195e32b823a99f3 0x20fc18584ed0a81 0x315c30e44ed9156 0x156468e82050366)) (q (w 0x22c427585610ade 0x13bc36886371166 0x150645a82e9031a 0x34462c184090a8d) (w 0x34c64118d1b0eb5 0xc542f682d105ae 0x349c166832d0626 0x34ce69287d5115a))) (q (q (w 0x347416e827715ed 0x208c2eb856f0a82 0x1b4431b85b70b12 0x22d4174818d09de) (w 0x13ac4598d15100a 0x150468885da95ef 0x201457b88b7165a 0x22b443788b51a2a)) (q (w 0x13bc36788b309d6 0x172c65a4af7831a 0x34a429488230a82 0x72c0e681b3036a) (w 0xc5440285ed1a3a 0x2bdc45a8d150626 0x19ac49189ab13de 0xba469986650cce)))) (q (q (q (w 0x1f5445688ab09da 0x18dc45988b109d6 0x6d60c684ef0da2 0x22d468a824f1009) (w 0x9a412788b489db 0x3162134c1b50616 0x18a40e085418b0e 0xcac16682cf1046)) (q (w 0x2b9c40282911a32 0x22b445588b5049e 0x1e0257bc8b10faa 0x2bda65ac7a719f2) (w 0x13b441f830b04d2 0x13bc3688679036a 0x6d60c684eb1166 0x160420481d516e1))) (q (q (w 0x1f544568d27148a 0x348c27242698ac6 0x4c0dc44ed882e 0x9f417e44ef8476) (w 0x10243394cf98226 0x291426584c70b12 0x26ac4f78a3f0bae 0x344619686670cd6)) (q (w 0x634456886f1a32 0x19ca691c1b50ac6 0x132c26385890716 0x15f451f85d709ce) (w 0x19b469789ab12ee 0x634456886f0cce 0x30a2339c2470ac6 0x139a14dc5890536))))) (q (q (q (q (w 0x30a6204857f0716 0x30a4686862515ed 0x25dc27684cb098e 0x1c5c38c871d13de) (w 0xcac14d85d70e22 0x91c12982550ce6 0x21bc4558d191a46 0x158c0c687d5115a)) (q (w 0x20fc18581b5116a 0x1ac2f5867495ef 0xbc400985930572 0x1954317823b05da) (w 0x21bc45584df1246 0x93c185818d0faa 0x2bdc40281b503ea 0x19322c9c8b5107e))) (q (q (w 0x1ae42898823165a 0x102c29788950e66 0x29142c083f70802 0x1994335871d13de) (w 0x158c0c688b109d6 0x2a4441145139156 0x162414d88b705a2 0x13ac3ea88ad0b4e)) (q (w 0x339c17f429b831a 0x12fc4548117096a 0x26ac14d85d50972 0x9a437786f10e3a) (w 0x1e0428987339a4e 0xc0c1898317062a 0x158c0c688ab1a46 0x144e2c981b5116a)))) (q (q (q (w 0x34c257bc9ed0eb5 0x151c0ce82cf05aa 0x27bc4bb84ed1852 0x1c4438b87190e3a) (w 0xcac166829b0bae 0x1f54456886f0ce6 0x94c12381b50ac6 0x144c4558d2504aa)) (q (w 0xb1214dc8b50b26 0x1ae40e08ca10b96 0x13c42db882315b2 0x90457382010da2) (w 0x144c123829b0626 0x13ac3ea88af115a 0x164c45a818d1162 0x13b62b18d108537))) (q (q (w 0x7b4289cb3b12e5 0x30a45b881cd0476 0x248c4f789770b02 0x22b4332866b0cda) (w 0x1ccc2b1818d0faa 0xc4c18b83150f02 0x22ac69284ed0606 0x158c0c688ad10de)) (q (w 0x20141278593036a 0x32d20c6c8b50536 0x6d60ab816702e2 0x63642c818d1171) (w 0x1ae40e085cb17cd 0xb140dd861c8537 0x99c2d085c50b5e 0x32cc0f6820305da))))))) (q (q (q (q (q (q (w 0xa6c45889eb09db 0x20fc19686650caa 0x22e44388d151a2e 0x152a14dc8ab1a32) (w 0x1604377871d127e 0x164e35c81c10a5e 0x132c26384011471 0x2a540178673897e)) (q (w 0x29ec2a58a3f148a 0x19ac38e89ab13de 0xc2c5de84df0cce 0x347c4f547338ac6) (w 0x164c4588733107e 0x346414d88b30ac6 0x22b443788ab1172 0x348214dc859031a))) (q (q (w 0x175c2948561037a 0x288c2d385c10b5e 0x26ac2dd864d1162 0xcb433286670caa) (w 0x208c68a8d17107e 0x164e4558d191172 0x28fc5228c290ce5 0x27bc4bb802f0ce7)) (q (w 0x19b453d854b1356 0x2ef438e86670cd6 0x22b4437830b09be 0x22e42b188ab031a) (w 0x27bc4bb86728e67 0x199c335866d1356 0xbea339c563065a 0x7b4339830312ba)))) (q (q (q (w 0x21bc53d854b005e 0x34640c68871115a 0x24fe326883f0ac6 0xb44167831516e1) (w 0x349c1968c290b02 0x1c7433789770dde 0x143c49f86e50dc6 0x158c68c87d5115a)) (q (w 0x24fc2dd88b0927f 0x34642c988b30e66 0x164e41188ab1172 0x24fe17e811312e5) (w 0xa6e42c829b0b25 0x11c0838d131129 0x294c0788be30f4e 0x162c036869e8b27))) (q (q (w 0x2a2425385d9088e 0x22541db88a9097e 0xe7445684090802 0x199c4d586651306) (w 0x145c29488b09473 0x1d5a54ac1b30a5e 0x129c012806d0886 0xedc27188a91512)) (q (w 0x100451c88950ba6 0x4c54a85850812 0x260c4f789770476 0x1994335866d1246) (w 0x15b43ea88ad10de 0x155c1ce855903da 0x2e544f54cb38ac2 0x248c11d84ef0366))))) (q (q (q (q (w 0x12344974cb58562 0x32d435e84e3091e 0x1d6c16b85e70c5a 0xb3418985d31a36) (w 0x20fc6598d27065a 0x15642ab81ed0b26 0x22b443785610ade 0x22ac0da88050faa)) (q (w 0x162c27b45938562 0x129c18985d5088e 0x22a41ce8a39097e 0x22540f687f30abe) (w 0xfdc20384010476 0x16042c18c29152a 0x260c4d589ef12ee 0x199c335866d1246))) (q (q (w 0x22a2497c86f0cca 0xe7407881171512 0x339e455855f17ba 0x72c2f3862d1969) (w 0x260c67381ed0476 0xb343ea88ad1246 0x175422684e299cf 0x101c0ce85470cf6)) (q (w 0x30a42c0858303aa 0x339c35e86ef0e22 0xc5c18a883f0f02 0x349c1968bbd0626) (w 0x22ac0da8593125e 0x20143ea88ad10de 0x164e14d88590562 0xbb46598d25107d)))) (q (q (q (w 0x8ec15a82b91a4e 0x22ac2b0855903da 0x321a497c6551246 0x14a40d281b319e2) (w 0x288c41f4cb3975e 0x1be4337832d1a4a 0x32cc29785c10b02 0x20144918655125e)) (q (w 0x16ec458864d1156 0x20c4b945c19046 0x24b42d385a10b3e 0x55c0b3875b0f4e) (w 0x1c44693832d05a6 0x208c32685c10cca 0x257449f45c19156 0xc5c41f87810c9a))) (q (q (w 0x21c42e083030616 0x1ba22e0c8231166 0x164c2e046e9822e 0x164e14d88591166) (w 0x144e33983030a25 0x29ec2a5802f03da 0x158c0c688ad10de 0x22ac0da8733107e)) (q (w 0x7b44a645c18562 0x2a545b8823b13d6 0x7541818313062a 0x349c19685811852) (w 0x19bc32189770dde 0x170437286e30e3a 0x22ac0da8733107e 0xac42b187d5115a)))))) (q (q (q (q (q (w 0x164c14d880510b2 0x7b469285128b83 0x31242a5802f107e 0x634456886f14f6) (w 0xc5419645138ac6 0x20fc1678d2504d2 0x19bc37784df1a4e 0x22ac28986e50e3a)) (q (w 0x164c2e088230b76 0xa6e14d880510b2 0x179c289c62d09dd 0xa6e14d88b88b27) (w 0xfc22e0c09f0295 0x24b61fb89db0aaa 0x1e02497c1c11289 0x12fc26788a90dd2))) (q (q (w 0x27c06b46e98972 0x7540eb82cb011e 0x1244133826b04e2 0x180c3568cfb0a6e) (w 0x343431286350db2 0xe2c26784c70a8e 0x139c272856d0ade 0x18241858a0f0b06)) (q (w 0x25dc33589ef0cd2 0x2252047cbbd0cda 0x20fa06bc401125a 0x346406b808f128a) (w 0x27ac27c81c11156 0x1954456886f116e 0x331a047c8051166 0x25242ae85d10406)))) (q (q (q (w 0x131c5d18895076e 0x15842b684850972 0x22a429785310a2a 0x283c2c184e709ca) (w 0x22c4456886f1236 0x19b44bb866b13de 0x13d44558d19177a 0x28e468440d79166)) (q (w 0x75e1fb84070802 0x34641858bbd01ae 0x225206bc8b31156 0x12fc26386e91746) (w 0x139429885150ada 0x22b443785850b06 0x25dc0eb826b9166 0xcb4335866d13de))) (q (q (w 0x20fc103894d0606 0x22c44558d1901ae 0x22cc4e5808f09ea 0x13d4458408f900a) (w 0x225206bc5bb0c9a 0x15741d783b7168a 0x1a3433881ed03e6 0xc33b87d70476)) (q (w 0x15842b6838b098e 0x160c27384e51152 0x22b4437891b141e 0x27bc45989cb1246) (w 0x2ef433689770cd6 0x2ef40eb88ab036a 0x27ac411808f0616 0x22cc06b88ab036a))))) (q (w 0xc31a8d1c83e7 0x15bc1c584c70a8e 0x160c27384e50ada 0x19b44f789770b0a) (w 0x3af8cd6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,31738066279019207557824551),(3,14794586003383372562438),(4,1026919682631073939),(6,9799073808),(11,1425454),(20,827043686533867342118183862342),(36,193138595101796551330933850118),(37,12215115830),(38,111225787599529900205940815),(50,100066296848438),(56,127242468005662085500534803),(70,927841585306673206),(71,562184191338659517648325721454605326745646),(74,64383048328715367900954771),(75,8597223194671707512982),(104,842273746773524627),(106,309517654212968340240143351840),(107,1058470721363820599),(163,133604757168309),(166,716157013416132753),(177,10604380193),(178,1026942225639629000),(198,14362107990),(199,13020487826),(200,13020520594),(201,13020586130),(202,1859730),(206,14905419600110310195234),(207,13020504210),(208,13020536978),(209,13020602514),(216,107214464712872),(218,7895643359994905542689),(220,10847144912192706764806),(225,100067236446375),(226,126455515512999),(227,128106460790951),(235,6511235379272793879177448464719932),(241,7674741838960152158348),(245,7416487435123968778406),(249,562186683904899691495494825181201364901936),(253,10994520702001000833034),(254,10994736874783114616842),(255,10994736881380184383498),(260,102266259734699),(261,128654538801323),(262,128655344132262),(263,128655344124075),(268,212523165492200682788326650029407069528578917757329434),(286,96768768655403),(292,122105197422654854925770786),(293,102816485294234),(294,95667175825457),(300,2271877479334687806636249575604240),(304,11879694480),(305,1695939),(308,33618106069145009582322096114794204290354862489644),(309,275402449259876445034404332947934740965551454808309792),(310,16616688732438838669006218255830958086),(313,4317051569788667977746),(314,11289920815357093109778),(325,837769598330101906),(326,8929070911221921120426),(327,1089973376486105234),(332,819742553893199926),(333,1017931171113910320),(335,63140865383266934065693321275441217602),(404,1271288134118283426971757827006145081196797986),(422,14794739153262386675778),(433,9003105606939157643476),(435,309514329630174497402702397472),(436,16617114724944771795730637837180223498),(437,12027664488512367419398),(438,12027736546106405347334),(439,12027736550504451858438),(444,117661570236615),(445,126457663258823),(446,289712427268365146958739079202),(450,37783211921949166198521888),(455,8966176069101918019757),(456,8670996655768946098330),(458,8966167083895043580058),(460,8412710711340798976150),(461,3367548648892260790728930442054176270729756678),(463,2332724719933924086383570313297926),(464,73450729886136926427529384),(467,129206509478033),(468,1094493471136735379),(469,7343049349592778218679346689310730),(470,12175328513094859710474),(471,1967950269120213625713011198003666537580845043209763938336),(476,8707921672962785788108),(477,128656686547147),(478,1053968771273375951),(481,1504253408134668358),(483,1058460275534569670),(492,130306021105866),(495,1026942225236975816),(496,15906209933),(502,1094493471136465043),(513,113256207884305),(522,14027440272),(523,12987016787981905813536),(525,2028466291749516060052333485178886),(527,127006881923177),(528,126456051720246),(529,104576695564619044209549341),(531,12470512451469814947858),(532,8929215044004330766538),(541,981902380739747986),(542,11806479192865622130720),(543,1089990970819895442),(551,37782510927659966457446429),(556,134706416476340),(562,73752592536779443454320793),(567,1094503917571203273),(594,1094498968963268755),(616,2028478672963555933725056765018140),(620,14832844956),(621,12987016787981636993041),(623,1020100375472462402827751743536),(628,2535581007247682056356713288040480),(630,52177128041991766036355120541561487419),(631,747804643539490373091471999016),(632,194621209362531),(633,118211795427475),(635,35365286459720864111280180),(636,16242229475),(637,16242262243),(639,1876114),(649,963208628226785770182269026344),(667,1621353597059530792),(670,128108541313192),(672,6863017558368784269427),(675,122408351372412926619615298),(680,4612122915974116933661),(681,34156139337730741036646417),(685,8670987641972487217325),(696,2271899778577775247328590166507581),(697,2515288693821595292415957181939756),(698,1094503917570736158),(699,15906472108),(700,133605831139541),(713,411078048925814595148352666896638757109794),(717,1053910488633172043),(725,1675403390463148084),(728,11695686131284848214050),(735,1751962934055714870),(736,1288112508703596570),(739,100615381467222),(743,8377170021389043374715695199281226),(750,57493877713855375860888194889378512922),(751,14351864145614343323654),(752,126458200187082),(753,14499438098204019736582),(754,837768498281513018),(755,14315123789751604543522),(756,14942159955973048975366),(757,15089733908562725388294),(758,15089887040847405711394),(759,3023169),(760,3514655),(761,3547451),(762,309519165923766794971811274812),(764,3318025),(765,73450914556265487358607560),(766,3547409),(767,14499591230488700059682),(768,7160225445169943149278860122120266),(772,3449113),(773,3547417),(775,3416349),(776,3514653),(777,6715317473095985897526),(778,3023135),(782,963869287847886934),(783,3547423),(784,14647165183078376472610),(785,14794739135668052885538),(786,14499591248083033849922),(787,1801502529956790326),(788,1765473732937826358),(789,309519165923712737481087778833),(790,3186983),(791,15237492523033526919179),(792,3186987),(795,3350827),(796,1445681871819456550),(799,3481903),(801,3547439),(802,68916852301775236653883546),(803,282280554095039643588122443794),(804,1058448728716075162),(806,16242098231),(807,3383607),(808,3547447),(810,3383611),(811,18136064235226508149735462),(814,118208171557011),(816,3350845),(817,1196099),(823,3547457),(824,3187015),(825,1393950400318465135298120220238428231199621130),(826,1837531326975754294),(827,14647165200672710262850),(828,3219811),(829,14942313105852063088706),(830,15052993570294320398402),(831,3219787),(833,3285319),(834,3318087),(835,8966067982160903987351),(836,1094495119531794579),(837,1196133),(839,10604396574),(841,1094495670428213395),(843,3481935),(844,3514703),(847,282280555275775397087943393298),(850,3383639),(851,3449175),(855,2842945),(856,2842911),(858,3514715),(860,1044962122311065775),(861,15436234854),(864,1589806406348177440),(866,3023201),(867,16241541234),(869,1094477525197996179),(870,1196144),(873,3383655),(877,1026919683100868776),(878,1860046026913169450),(879,3416427),(880,34156139369260888915304480),(884,581896503633272400235494875222),(886,10470178844),(889,120410684514451),(890,134702725243050),(894,1089990971155439762),(896,15704670314),(897,15705358563),(898,2842959),(899,11585118278274758623261),(900,837771247530205330),(901,37783211994004011390222362),(902,11806208973589243494429),(903,1035943925054292115),(905,10551929453568162258970),(906,1053945129088696474),(910,3383659),(913,1053958323832209555),(914,1040450275608486035),(919,109411771653769707727052827),(921,529872492916537448010896244768),(933,10201743384),(934,1040449725315375251),(939,2028448957264014187361744988487686),(952,34156139261156903793066016),(953,127008761307337),(971,11326598117525976858630),(972,1589832797848731696),(989,34155991763778151360233489),(990,1094481374696923290),(992,12215009334),(994,12483444794),(996,1196096),(998,2312358119223893354409706884513798),(999,101167351906343),(1001,13825622094),(1003,14315123807345938333762),(1005,14630928474),(1007,1196128),(1008,10738720795),(1009,133605831188693),(1011,133605831123122),(1013,2974049),(1015,123617277192009961460531234),(1017,129207314809039),(1019,98967590600828),(1021,824246703410593939),(1024,1562782060006162458),(1025,101167352037427),(1028,34155991763778153507848224),(1029,1630397080600928354),(1030,12765561280206010277917),(1031,14161338519),(1032,927841582420713503),(1033,123615100291544634567647238),(1035,96720780746995556891885600),(1086,4612172457219889520669),(1152,1094495120471548102),(1153,13429788191944845393964),(1154,95667175694383),(1155,12322934001327489499206),(1156,1026942225639678146),(1157,13893189713),(1158,873801694353506455),(1159,3383583),(1160,2629919),(1161,1445673074652561430),(1162,819708464737247286),(1163,10551947470165694996502),(1164,819690869933613073),(1165,309514329630138468605683433504),(1166,837722313356206107),(1167,1094503917638443206),(1168,8412692696941886718105),(1169,3383599),(1170,12986944725439260139551),(1171,8486484160886587252763),(1172,2892063),(1173,711647912471961630),(1175,1058472918575931567),(1176,12214730855),(1177,1058466873409683663),(1178,100617260548153),(1179,1094495670428688586),(1180,1040456872678252694),(1181,8412692695292820635842),(1182,113813212455110),(1184,8412670175645416308881),(1185,1094475876802961555),(1186,129205167055014),(1187,1094477526137757846),(1189,13893156945),(1190,1094478076094898346),(1191,11806425149669892284448),(1192,981870488190722141),(1193,702623118883528763),(1194,13960339527),(1195,10738720915),(1196,101167351095319),(1197,990912328638914707),(1198,133603683426483),(1199,118209782210714),(1200,11806479192865622130736),(1201,124806851977367),(1202,1445688469694529562),(1203,309514328670813196232205615135),(1204,7490080713748104462364),(1205,3121505),(1206,1715924790516776992),(1207,118208238706841),(1208,968361891486449817),(1209,14362493014),(1210,3691638735738239548982752413351968),(1211,3514721),(1212,2892097),(1213,1445708812874547232),(1214,1292586425543950368),(1215,3121473),(1216,86322065391674),(1217,3383643),(1218,2892123),(1219,2842939),(1220,3416379),(1221,1292566082363932698),(1222,3121499),(1223,2535581004224740196409047903346705),(1224,1196156),(1225,837756952402681914),(1226,118208171548817),(1227,1040449725382910154),(1228,954875284611940498),(1229,14765744323),(1230,1414228693312036890),(1231,963870386419884183),(1232,14362787904),(1233,117659959279646),(1234,12214829143),(1235,1040432131183337622),(1236,2892119),(1237,3416445),(1238,842261101920067731),(1239,133606032556210),(1240,16309330098),(1241,1589806406616612896),(1242,120409073901718),(1243,986407080079573139),(1244,118209782136978),(1245,102815008776282),(1246,14430003350),(1247,1062978718233223343),(1248,16242098240),(1249,12214599767),(1250,118209782218911),(1251,1094504467595583658),(1252,127005875372207),(1253,3383631),(1254,1589814654229102662),(1255,3416411),(1256,1094503917571162290),(1257,1094503917571096746),(1258,68916704772863042170486978),(1259,126458200129735),(1260,1044962120432017583),(1261,127005875364010),(1262,85766269542459),(1263,8929061886975671803965),(1264,100065961238582),(1265,15503745190),(1266,114859759342597481028821024),(1267,16309330130),(1268,2170465435547780508135207559380998),(1269,16242098279),(1270,842274297670213779),(1271,3481969),(1272,14631010397),(1273,34156139382775536758947882),(1274,968361341596418201),(1275,2974017),(1276,14020088505352482938909),(1277,8412701700842472407194),(1278,3121515),(1279,13356235439114648641634),(1280,102816753819802),(1281,102816149790893),(1282,120409073909919),(1283,1445688469694595098),(1284,19647258443769736931311642),(1285,1094477526070509718),(1286,2028404384168011861222355525255174),(1287,309519165813032273038830600224),(1288,102816283836477),(1289,1860046026913366058),(1290,37783101309053563100954672),(1291,291302477584231965642934744574133545697329),(1292,120407194820704),(1293,121510196510876),(1294,100615985512595),(1295,3121467),(1296,129207784259693),(1297,6369280803736710307912736110510139),(1298,129205167063215),(1299,986406529451647123),(1300,86871083057199),(1301,990912328639144083),(1302,3481963),(1303,12685009069),(1304,11745444009),(1305,13355929156954310008879),(1306,96218610188433),(1307,14698438810),(1308,436961609539799465611248144405375297880124),(1309,1058466323049865370),(1310,79169199677487),(1311,14020088508102268911676),(1312,972895730905194646),(1313,1094495120404332698),(1314,13577366650333239574576),(1315,127008023109834),(1316,702630265642000443),(1317,8966144560948835467414),(1318,120407194779795),(1319,113253993013265),(1320,837728358858350635),(1321,37781330205425513064038426),(1322,8486326530506415726742),(1323,1035928531555958934),(1324,100617260679225),(1325,1094477526070542490),(1326,119311374598343),(1327,29319845722916825407553568),(1328,120410416455825),(1329,1094495120471548054),(1330,122407096840658888262115334),(1331,1094498968963555482),(1332,11806208973589042167833),(1333,120410617782426),(1334,10551929440923711389721),(1335,1094498968359362743),(1336,124807925784691),(1337,828762948898046099),(1338,27808651491856696322809878),(1339,1044962122311327951),(1340,11806479192865420607517),(1341,13356005721448725102666),(1342,109412682498185),(1343,29319698112917294823981078),(1344,10551803340134145040406),(1345,134155989614649),(1346,68916704768358342830153928),(1347,1040449725517127830),(1348,12765709902292852490266),(1349,819754099772031030),(1350,29319845736440270149648410),(1351,87421443293329),(1352,1099011914909311159),(1353,1094478076094898330),(1355,102815075917981),(1356,102815008792721),(1357,127006881423459),(1358,120407261962397),(1359,120407194837137),(1360,133605831155925),(1361,29319698112943136233275424),(1362,13577312604388730871887),(1363,126455716888743),(1364,927841588460568607),(1365,1873550777474809888),(1366,133605831123154),(1367,96718234826095207838384153),(1368,1418702609883824188),(1369,950360688727310483),(1370,1058449279075868826),(1371,1094503917571219669),(1372,87421510426771),(1373,309517654397557380915957006361),(1374,109962371203209),(1375,71032804572534009650282690),(1376,1589788262728417302),(1377,10671570977),(1378,1058470170803519662),(1379,1044962122311065769),(1380,15680295474736128606282),(1381,1089990971021189321),(1382,121509995208909),(1383,69521204589670402503540930),(1384,1562802403186180128),(1385,13577312604388260962352),(1386,8486331036855090659496),(1387,240188176272891670370858786847),(1388,127008761110697),(1389,133605830877365),(1390,981904030141407378),(1391,70126220951341723301773506),(1392,13892198475),(1393,1094492921045336214),(1394,128108541313191),(1395,123616834470152191827386402),(1396,129206576603341),(1397,126456052441258),(1398,133604757135541),(1399,12765561280205473407007),(1400,119861331779735),(1401,133604757119154),(1402,100616052662425),(1403,64684431260429174834905112),(1404,10671538203),(1405,1040450275608510671),(1406,282280554205729115229634494482),(1407,133597307232307),(1408,12214255646),(1409,282280555164959807612756787240),(1410,120960977551507),(1411,309520072655047510439846445088),(1412,7708172377343631389729685710012442),(1413,1094475876803010707),(1414,1044962122311000233),(1415,100615380738099),(1416,1053962173465321670),(1417,1589821252104241226),(1418,1878069771875614780),(1419,827009236169938983353821290570),(1420,29319845736440270149992480),(1421,842273196547989558),(1422,4612208486017445355549),(1423,27808651527870649867649046),(1424,8670987648019868508330),(1425,129207784677578),(1426,1094503917571113162),(1427,1058470171944542412),(1428,1094478076094660755),(1429,8966135553747701907510),(1430,133605830910133),(1431,1040428282691272873),(1432,2028384577127457100133599765872650),(1433,1878069771875745852),(1434,13577366650333239771216),(1435,4612203982417885093917),(1436,128105386918038),(1437,103366643761299),(1438,118761685434451),(1439,12765709898993713274909),(1440,69823878752919380542677186),(1441,12766097217358431739983),(1442,827042477460455760500823244872),(1443,2028448958170856153064497570111506),(1444,1932097572630626384),(1445,972895731106177177),(1446,968382783818088598),(1447,2744641),(1448,454634191891773956306766173656031850725442),(1449,11806353092076122865689),(1450,14020088509751939129436),(1451,118761684885575),(1452,986403780672282771),(1453,1026940026482221263),(1454,1558361475721682970),(1455,10671538209),(1456,127008761372873),(1457,972895730301157543),(1458,824258249557745814),(1459,69823878784448976383066262),(1460,121509928083658),(1461,1094504467595583690),(1462,1040450275608436886),(1463,12987070831177098764368),(1464,259998239548003133278107533346),(1465,1715924790516842528),(1466,37783211944482009621430304),(1467,1445708812874612768),(1468,120410952949907),(1469,19647258443765338347929626),(1470,19647221500734295821754394),(1471,1040455773099507878),(1472,13020586135),(1473,601710194387062244390360170690),(1474,29319845686869884500394006),(1475,828762947421692051),(1476,101167351947411),(1477,777500098112323837167787278395),(1478,13577366650333038387277),(1479,8966135548799832473746),(1480,13355969693751284949066),(1481,120960977158219),(1482,1094477526137757862),(1483,100617260572822),(1484,128657491878086),(1485,8412710713539151020189),(1486,1035946125889749142),(1487,2150183021712667094620374800023562),(1488,8486488680436113522835),(1489,454634856505781752285016908601761049657410),(1490,87421711761553),(1491,1094498968963571890),(1492,37782916796570231252451357),(1493,73450582456316567458594962),(1494,129205167055017),(1495,8560329705972183711912),(1496,8929061901822569136274),(1497,127008023060630),(1498,1026940026482163906),(1499,11745443889),(1500,11806704430571753766944),(1501,1040432681274695830),(1502,11806479192865622065184),(1503,10883876259756947619846),(1504,13020553362),(1505,1040455772025569454),(1506,8043465016613079097377),(1507,65288783381671362860073107),(1508,968376734960574611),(1509,968361341260849176),(1510,1040455773166624934),(1511,69823878766432928203858114),(1512,8523413693780991590574),(1513,73148498426729119146492050),(1514,125908511481958),(1515,1044962121573064870),(1516,128107534688406),(1517,113259362123823),(1518,1058470169796755610),(1519,100615985487958),(1520,111225787599529899735777297),(1521,100615985512534),(1522,873799495061913751),(1523,106664977424550),(1524,1099011912761532563),(1525,98416962224275),(1526,828762947421651091),(1527,101167351980179),(1528,129207784546474),(1529,13577312602188029493265),(1530,86867861692463),(1531,702630267789516861),(1532,7139947978865406967813683114868815),(1533,7600896314770914394139),(1534,837756402579406875),(1535,12987070831177165439005),(1536,119861130215514),(1537,927803650880184367),(1538,113260301385775),(1539,986391134678106271),(1540,972895727415115923),(1541,37782916841612276182507549),(1542,810742502202261534),(1543,98967590600768),(1544,6899893027719043416128),(1545,102815008759955),(1546,102815008776256),(1547,102816082665626),(1548,986399381686542483),(1549,1094503917638443174),(1550,102816753819818),(1551,1099011912359174291),(1552,101716571013289),(1553,102266326851750),(1554,119857237205085),(1555,87421577068602),(1556,111234162421339913628229664),(1557,12322906976431257542726),(1558,968361891486474387),(1559,8966153565948462940307),(1560,1053962723422486682),(1561,118210050646163),(1562,118209782210706),(1563,4624931667823237017415489095368844),(1564,819734302320672815),(1565,981897978128842799),(1566,309519165923789311318398599185),(1567,8633787863964255625246),(1568,65289927304997658451706002),(1569,65289410570967669760229521),(1570,12765628834750780792858),(1571,990912328639144093),(1572,109412398870107956040917039),(1573,8043492053604476100638),(1574,1094503917571219657),(1575,8117274542246028476477),(1576,1053925882802675799),(1577,1089954680358510679),(1578,1094503367748239538),(1579,127008760996006),(1580,8929061902373466046630),(1581,1058472916629209118),(1582,1058432781501906974),(1583,968380584257904791),(1584,968376736504078422),(1585,115459191160925),(1586,1103511113872875695),(1587,129758144315435),(1588,68915560944106289157628051),(1589,1035946125620854867),(1590,851281496925184150),(1591,8486475169637231820950),(1592,309519165923789313519502458912),(1593,824246703410618515),(1594,1094475325906346131),(1595,13356005721448725102634),(1596,702614872478982169),(1597,873799495061864607),(1598,824246703410593945),(1599,8707921672960638042284),(1600,106664977424530),(1601,873798944769171607),(1602,927820695659610193),(1603,129207784276138),(1604,8412589094907057373352),(1605,120408805466259),(1606,932346290217803935),(1607,878302543322693718),(1608,12765628834200420999194),(1609,13355924648408021327914),(1610,981871590655615127),(1611,819742004003143831),(1612,846779546229465235),(1613,968375087236792473),(1614,73450729886136926427553966),(1615,124806650757288),(1616,8412557571359201657000),(1617,1026919682631073959),(1618,1099011914909573335),(1619,1012654900665982928595003260938),(1620,68915671624569631903293594),(1621,842270998262898835),(1622,13023964328121953026096),(1623,18777373889419200718953653516160606242),(1624,846779546565165203),(1626,68627358840714616415199425797950881832),(1627,100617126535337),(1628,968375087236792467),(1629,1040432681274720431),(1630,69823878640316744065187990),(1631,126454440845342),(1632,126456052301854),(1633,1040418382992457758),(1634,8523364137141049614495),(1635,124806986391724),(1636,824246153184993304),(1637,846779546028318867),(1638,8412589094906856038568),(1639,927840490828922958),(1640,828762948898177171),(1641,981897975645864011),(1642,264946977058585753522872246294),(1643,1089984369185931311),(1644,133056342933559),(1645,963870386016215063),(1646,98967590600800),(1647,6862891406993494630427),(1648,7896044219949998620695),(1649,1035926881885814886),(1650,8929251051358054056050),(1652,73450914497694500866375827),(1653,1094498966815842487),(1654,113256140496927),(1655,133604757151922),(1657,113260301647919),(1658,11806425149670160719904),(1659,11806208974138932191257),(1660,846779546430840979),(1661,777516413555760094553181634604),(1662,1099011912090706067),(1663,197919140020263),(1664,1099011913835569335),(1665,972895731106341011),(1666,118761685672083),(1667,27808651491857247890653210),(1669,117659958829142),(1670,123315045737123898500644930),(1671,8670933581732514545722),(1674,129207784399023),(1676,963823652343128097),(1678,747805852612901954708832616486),(1682,7896048690010092216353),(1683,792346307286115673470891655216),(1685,1094498968963342483),(1686,581900130668954163450116677718),(1689,8296297874203106841439874941722672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577099,get4 s2577099 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577099 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343444a83810051 0x139425f84cb0dd2 0x22cc456886f09ce 0x40ff456f8d22) (w 0x18b468e8cb50372 0x75431085e70c66 0x15bc36189ef0b0a 0xcbc1898315059a)) (q (w 0x21bc1d78d33065a 0x272c49187d5115a 0x20fc45581b51046 0x6e60eb88aa8003) (w 0x155417f80f10bb9 0xc0c1f881ff873a 0xfdc4c181b9075f 0x6e64558401112a))) (q (q (w 0x22540dc83af0659 0x20fc00083f70802 0x27ac45581b503e6 0x35c411808f1306) (w 0xedc2ae40019166 0x2e8c0f688950373 0x15842b684c70476 0x22a428b85310a2a)) (q (w 0x246c507858309ca 0x272c49188ad10de 0x25dc33589ef1166 0x2ef40eb8bbd0cda) (w 0x22c4411808f0616 0x427a88ab036a 0x9aa047c8b301ae 0x19ac33689ef12ee)))) (q (q (q (w 0x251c64c819483af 0xcb41978303059a 0xc0c0ff41f3850a 0x100444a83f11472) (w 0x7cc0eb83f7080e 0x22ac0da808f107e 0x272c00084f51162 0x22cc06b88231306)) (q (w 0x614d88591172 0x22aa047c4391455 0x75e41f87331a32 0x19cc1818b3b0329) (w 0x7b401788ab1a4a 0x21bc53d85630a96 0x75c45c818d115a 0xa6c42c871d0002))) (q (q (w 0x7045f28bba8003 0x160c2e984e4805f 0x6542468af683af 0x22b44378d330cfa) (w 0x1ba42718d27059a 0x101c2048401112a 0x2ef4196883f03ae 0x22ac45c8823036a)) (q (w 0xa6c42c88b301ae 0x437786bd0cca 0xc4c18a8268836b 0x137c41f8d25065a) (w 0x1bbc33288ab1172 0x6d429f87030a1e 0x642c829b0002 0x175a0dac3cd0ae5))))) (q (q (q (q (w 0x288c2d385af1a5a 0x6f40e088230c9a 0x195417488b90486 0x75e33389ab0cca) (w 0x80c1768cc71005 0x208c0e0823f03da 0x199432a81d701ae 0x22a4349878081af)) (q (w 0x75e25c84bf099e 0x7ce2ed857b09c9 0x19544bb871103ae 0x18843198cfb0cb6) (w 0x208c32682b3059e 0x22b412181c112e6 0x95412982470faa 0x93c40288ab1a32))) (q (q (w 0x35c19588b90616 0x22ac68c88b3048e 0xc2c000824f100a 0x13b206bc8b910b2) (w 0x16920ffc6650caa 0xb344b982871566 0x22ac68c81ff0656 0x25ca0ffc8b90616)) (q (w 0x25dc0f9426983ae 0x7ce333866d1356 0x17642d38cfd0329 0x252c1b0851c84d7) (w 0x105c27288950afa 0x1c4438c86d312ee 0x7cc19582cd04d6 0x7fc12181b304d2)))) (q (q (q (w 0x22c42dd89eb1046 0x91c0c6830b01ae 0x22ac68c88b91166 0x2164000824f100a) (w 0x93c40282471a1e 0x35e45988590002 0xcac332871d13fd 0x22e468c85630616)) (q (w 0x2014123818d1156 0x35c42c8001049e 0xe2c2d58b06831b 0x2dc42be86ff0696) (w 0x16dc1678a1715ce 0x22ac45c88230ac6 0x22b428782430382 0x95412982470faa))) (q (q (w 0xc8c06b824f100a 0x7ce42c8001064e 0x25cc0eb896d147d 0x22ac45c8a170afa) (w 0x7cc45889eb0b66 0x40c68323064e 0x1b2a0c6c0d710b2 0x18742d282010102)) (q (w 0x208c3268b2d0512 0x90c4b981bd0382 0x251c407824283e7 0x27ac4118a6f19d6) (w 0x7ce0f988b10b76 0xc5c17e81130f01 0x15f44b641ff8606 0x75c0ff8a17147e)))))) (q (q (q (q (q (w 0x161c45588b91a32 0x7cc27d89730512 0x91c42c824f100a 0x20fc06b853f0002) (w 0x12fc2724001831a 0x6361db8b0481af 0xedc59383d90aad 0x7ce599866683af)) (q (w 0x7fe0e082cd1005 0x177a000c0011169 0x6f462b41038206 0x2fca135c4f504d3) (w 0x1f9c21d429b84ae 0x7b45db43238b4a 0x176c2a284aa864f 0x26ac4e78b088697))) (q (q (w 0xf6635e8416875f 0x177a06bc40b01ad 0xe1c3ab44df808a 0x8c22980610022) (w 0x138c27285d90796 0x1c44096812b0296 0x195430885f112ee 0x3dc26782ef0cb6)) (q (w 0x12fc5c240238622 0x101c6574061820e 0x13b6260880c8797 0x151619582b305dd) (w 0x195411d82b905d9 0xad432b42b99246 0xae433289610566 0x3fc08142b98616)))) (q (q (q (w 0x10c01f85e88207 0x15ce041828a8adf 0x160c2c083890a6d 0x1e9a2bdc217043a) (w 0x41c1d7457d99b6 0x96c12145dd897e 0x184627a8b7e8c07 0x1776083899d0bb9)) (q (w 0x189a30ec3a515dd 0x1ab4248434d869a 0x8b42ae44918c4a 0x19cc2a6462d8442) (w 0x1c740fa85630c5e 0xc2c127832d0cca 0x18ce0fa82ec8c5f 0xbc4176806b15f9))) (q (q (w 0x245c4ac82ee8caf 0xcb4332890f0caa 0x2cc4b94673820e 0x1ab60f38ac68d23) (w 0xa8e15182a70589 0x1292374c2931605 0xe9451944a5850e 0x1cce0dd8c588dff)) (q (w 0x9d23eac5110b01 0xec42b47978f2e 0xc6c18e8a8a9007 0x208e12d8a02900b) (w 0xbf418082230641 0x24b620384f6915b 0x5a49fc03b1131 0x6cc11c89478486))))) (q (q (q (q (w 0x1ac3cb4239848e 0x11c456047978316 0x2c7a4a4ca8d09c6 0x25264a4846908da) (w 0x17622d8c5b10631 0x96c120494b897e 0x25b618b877e92b3 0x1d124b9c0390e81)) (q (w 0x10043a049ff8072 0x1d0a201c4030e62 0x14ec2954a0f8076 0x288e0218a64942f) (w 0x1e6a210c5bd0841 0x28ce2de88119022 0x119c66d80a90e91 0x28e6527872a8153))) (q (q (w 0x32da527c0470f6d 0x6c46664a9584ba 0x2b1e01c87429583 0x2afa57bc0090245) (w 0x239a55fc557067a 0x239c6724afd93ce 0x2c1e02387b49607 0x105a569c24f15a5)) (q (w 0x2a92584cad30d8a 0x105a552c4170d8a 0x2a22593c4010f32 0x12fc39a4b33874a) (w 0x312c3dc4b3b8e8a 0x1e3c18b88fc97e7 0x105c4bc894e9897 0x1b6c560830098af)))) (q (q (q (w 0x32be01c873498b3 0x1e724a4c1071291 0x20f2659c83d008e 0x16d43c84cb5808e) (w 0x6cc16682c8996f 0x33960df8b94999b 0x17542ec83c90ae1 0x339e18987968ae3)) (q (w 0x33c61a0833b0a4d 0x33ee195894f1895 0x2062684c0090019 0x12fc4a44d0f820e) (w 0xb601683ac9a23 0x1512057c605015d 0x185c48789890cca 0x5c40bb871e875b))) (q (q (w 0x1816059868e8a8b 0x31762dd85b718b9 0xe7e255839f0951 0x3032689c00b0d75) (w 0x228a606c31d0636 0x1e0268bc8a10ac6 0x269445c4d198b7a 0x108468588b0934b)) (q (w 0x342e00486ec8843 0x27ac45885b511e1 0x32de65b87809163 0x346e24e809b01d1) (w 0x71268fc0090d99 0x12fc46141c583ba 0x5743bc4d2191f2 0x34964c685d49a47))))))) (q (q (q (q (q (q (w 0x1b1a693c2211581 0x2a2e54580090b6e 0x1edc694c5b70f35 0x16dc2d9882c9a5b) (w 0x34bc66c88329a5f 0x1b6c004832299b3 0x34ce58388a29a63 0x23d269ac6db0645)) (q (w 0x23b269bc84d03ea 0x31743cd4d398b66 0x34f62858c7e9a77 0x1ed269fc711147d) (w 0x5d4432497392e6 0x5843a94d418ece 0x5d43a44d4382ce 0x16ec3b14d4582ce))) (q (q (w 0x327c69a4d478e9e 0x243ed4d358012 0x352e64a82c69a93 0x35360b0815d0e8d) (w 0x35343a4816b0ed9 0x347e4718d1e9a9b 0x34226a4c8bf1a91 0x89c5b5473b8e76)) (q (w 0x133c4534d0993a6 0x133c3c74d4f8efe 0x122c45c4d5191fa 0x6406c4d538ed6) (w 0x22a42dc88c09aab 0x22e42dc88f29153 0x2b7656e8aec9aaf 0x1e3a6accd17114d)))) (q (q (q (w 0x176a6adc76702d6 0x215a6aec8a71a2e 0x14942414d5f808e 0x214408388c89ac3) (w 0x359606081949ac7 0x359e42881f511f1 0x23ba387c70f17a5 0x35ae47d8d698b66)) (q (w 0x35b644f85b31149 0x24ea6b7c3770901 0xddc523893b867a 0x11e623c8a5c9ae3) (w 0x29ca49dc93b07e9 0xedc5624a5d8166 0x1eee12887ba94e7 0x35ce54089170f05))) (q (q (w 0x35d60df81e50a51 0x342a6bbc1910abd 0x16d43d34d0b8f12 0x23b42dc88b29af3) (w 0x1d9c24588b49af7 0x35fe51f88c49afb 0x22d26c0cc511165 0x1e026c1c8ef0b72)) (q (w 0x20fa6c2c78b0b72 0x2ea241fc7510916 0x122c3c04d878ac6 0x261c4064d898e8e) (w 0x16d4000480d8e0e 0x362e08d87fa930f 0x24121f0c23107c1 0x2e45e54905846a))))) (q (q (q (q (w 0x332605b8cc89797 0x33e21cac5090729 0xac40544cf98636 0x31862338c608153) (w 0x33a264cc07b1931 0xa9c6364ce98512 0x2dc62808b7098db 0x6d2598c1891661)) (q (w 0x28dc32241b58a06 0x8e0ae80228c8b 0x9b22bdc1990af5 0x13d42cf418b8316) (w 0x323e0058c8e84db 0x113a5f4c00b17d1 0x2f40c8444f82e2 0x89e1138ac09b1b))) (q (q (w 0x363e39f803d1141 0x167a6c8c56311a1 0x8bc6434d93867e 0x365e14181929b2b) (w 0x228a6ccc1590f09 0x69c3994d9b8076 0x3de07b82ee8e67 0x121459e4d9d8622)) (q (w 0x24fe49f8736967b 0x2b026cfc2831971 0xa1c65c4da18402 0x36960c88c869b47) (w 0x1e7a4dbc0c1136d 0x15a6d3cd431a8a 0x1d4209ac05b026a 0x1fea6d4c83702ea)))) (q (q (q (w 0x30452b4dab82f6 0x20c5d84dad8506 0x10046154daf8596 0x295652a80d09b63) (w 0xfba6d9c2631781 0x44c3e443ef8822 0x30543cf815d0ef2 0x1a4605d86908823)) (q (w 0x1bb2302c0b70c09 0xcb26dac119021e 0x17bc4a746398c72 0x2440bf80e49b6f) (w 0x348e691879e81cb 0x26e608d8bdf1371 0x1db26dcc1910601 0x348e691817102ce))) (q (q (w 0x36ee42b81670f49 0x36f643081670f61 0x44c6dfc1670d1d 0x1f226e0cd230822) (w 0x2d745ce4dbf9b7e 0x2e1435e809f1306 0x30aa6e1c401082e 0x5e463e47058e0a)) (q (w 0xd5422a8c6e98fb 0xa0c52a443f887e 0x21842d9886688ab 0x10fe21f8b9c94ab) (w 0x3aa559c0831565 0x35da075c393072e 0x3ac4eb43979336 0x26e623389b881d7)))))) (q (q (q (q (q (w 0x275e03f80810b49 0x36d26bbc17b1389 0x135a208c41102e2 0x5bc3954dc58fc6) (w 0x217a0b7c5450ef2 0x17722a2c7af02ce 0x292a6e3c9890616 0x2c3c1774dc98182)) (q (w 0x2c3e336865b0656 0x1d626e5c2670c65 0x7846d04dcd82be 0x34f26d0c243048a) (w 0x169269ec507035a 0x11f26e7c287086e 0x5526e8c33f0676 0x12c26e9c0c31372))) (q (q (w 0x3045d04dd588ea 0x2d8c0ca8bcc9743 0x28aa6ebc3770e4a 0x93c2c04a2b886a) (w 0x1dfc6ce883c9bb3 0x91c11e4ddb8f4a 0x1b760f686dc847b 0x8ea054c0a90af9)) (q (w 0x2fc1f645438a86 0x36960d08da48afb 0x36926eec2571429 0x8ac01b4da5832a) (w 0x28fa115c05500b6 0x37445e74ddf862e 0xedc2144bcf9202 0x378608c86cc8853)))) (q (q (q (w 0x2e3a6f1c3171bb9 0x37961a0833f0016 0x5a6f3c0f105dd 0x1c146224de993b6) (w 0x229c62288c88e0b 0x35fc4614deb91f2 0x273c6f584a91aff 0x73c3114ded9356)) (q (w 0x279410985050d42 0x17642238427177a 0x158c60546a18656 0x216c431885710d2) (w 0x1a82605c8650ef2 0x41c2544def80de 0x37ce2dd88609be3 0x36ec44c4df59036))) (q (q (w 0x23440b388629b77 0x37e60b3885a9bef 0x1d62382c1070e09 0x35c1698731132a) (w 0x1c6433789770656 0x20841858d5d0e36 0x2264451889710ae 0xc2c6428ddc9bf7)) (q (w 0x217446988d10e6e 0x37f603386469bbb 0x73c1298293056e 0x2ef4195891705de) (w 0x1c6c337861f0be6 0x215c083830b1aba 0x1e9444d88a3112e 0x2bbc4c68a3e9bff))))) (q (q (q (q (w 0x234466987ab0616 0x380642e88d31176 0x380e04f86b5161d 0x1eca6fccdf90f51) (w 0x32cc00b4df79bee 0x381e4c18c449c0b 0x1de43a981590f3d 0x38260af874682b3)) (q (w 0x382e07e83111a0d 0x55c4b74e0d874a 0x351c0ba8df49c1f 0x2f165e2885a9c23) (w 0x2f2c0a7810d0fa5 0x25dc271815702ea 0x215c1858d5d0e32 0x10042744e13914e))) (q (q (w 0xdf270ac36710ca 0x1fb447084470ad6 0x28fc4a585db039e 0x111e18589e5087a) (w 0x219451f85630e5d 0xe942538e15088e 0x260c364866f188a 0x1afc4d586bd0e3a)) (q (w 0xc2c6bf444789c6 0x2d2438c4e1590b6 0x231470a84011693 0x229c6dd8dfe9c2f) (w 0xbc403486a09bff 0x41c48b8df10616 0x111c3d987e910c6 0x187c2f989831356)))) (q (q (q (w 0x1b2435e86bf0cde 0x2d2451f46a189c6 0xc2c0b387b50802 0x38664c284e09693) (w 0x21943cf840115de 0x1a846fb83a51692 0x18743da46a19c2e 0x1cbc622461d918a)) (q (w 0x1cbe38e8983074a 0x2d2667b80a51225 0x135a6fbc99d075d 0x129a70dc35306aa) (w 0x7d4319854f15fe 0x1c744c18655074a 0x2bfe2dd88f28c67 0x19bc21e85f30cad))) (q (q (w 0x13d41ee8dc49c3b 0x26742d14b839706 0x1c6c22b84630be6 0x15841ee85db09ae) (w 0x19546fb499d8972 0x37c26e2c6650cce 0x20926fbc1071002 0xc2c6ae4e1f8b76)) (q (w 0xd846154e2190ae 0x1064388847d1396 0x388e20085f5147e 0x30c4af812f02a5) (w 0x389e35f84169c4b 0x38a651f86330e21 0x1d62715c38b16e1 0xe8c5a5869f091e)))))))) (q (q (q (q (q (q (q (w 0x12ac03784190886 0x161c23382ef0952 0x2b0c6fd43a39136 0x260c1d180f112be) (w 0x384c38d87110be6 0xe8e44c88a11c42 0x7d46fdcbc1002d 0xbba683c3a51a0e)) (q (w 0x17cc6f682f11bde 0x25ac20b86c90d7e 0x341c3804def882e 0x384e1fe869e9a0f) (w 0x260c4bb84a709ca 0xdf2716c6650cda 0x10f45de89e5039e 0xe94223844d1c5a))) (q (q (w 0x176c2ec85690ad6 0x110c1fc8e128ad3 0x260c4bb84a709ca 0x111c2b487110e32) (w 0x25c46a04443874a 0x1fb4470844302ae 0x2e3a2b4c46711a6 0x11fc53d80c309d6)) (q (w 0x17d438884190e3a 0x161c1d28569147e 0x1cfa2b4c57d05d2 0x1d9239fc257174a) (w 0x1cfc48d81751c1e 0x15a447a88d10802 0x15f468380f10212 0x218c711885c8ad3)))) (q (q (q (w 0xe8e1d1856910ca 0x138402681d31c55 0x100435e86ef148a 0x218c42e85630e5e) (w 0xc3c3e3885710ca 0xe8c0e9c30b061a 0x19c177430f8a1e 0x185c48b84430be6)) (q (w 0x41c6e381670d6e 0x1fb447087b50c3a 0x119c71188650b0e 0x59c6e28dee8887) (w 0x23d443187b3020e 0x2a6a2b4c5870fd2 0x30ac2a4804d06c2 0x1c5c4e5871d13de))) (q (q (w 0x28fc2b184010e22 0x110c2b4404d874a 0xc3c7008dff0887 0x143c26c8b8303a6) (w 0xc3e2c384b908ce 0x1c5e44f85bb1041 0x1cbe47685bb105d 0x1c223f4c30b1be9)) (q (w 0x3494622470980f6 0x95c39e49718ac6 0x2a6e0ab817b1236 0x54407888010951) (w 0x23bc43084011536 0x15742dd81ed119e 0x106425c83a30096 0x115c26b83d107ba))))) (q (q (q (q (w 0x386c7128717159e 0x38943f4830f09b2 0x1621d1c4d9061e 0x1d640bf80e90272) (w 0x27c069873107ee 0x35c27282cd048e 0x10f45de891709c6 0x371c6e286170d7e)) (q (w 0x1e946dd830b020e 0x12e444c88a310ae 0x119c2218e008273 0x1cc61718c9a8887) (w 0x246c36482551c39 0x246c1298401082e 0x317420087311b4e 0x34ec3da87ad0f56))) (q (q (w 0x155c0f6859d1bee 0x135c1ee83d10aba 0x110c567841908ae 0x386c18785870972) (w 0x110e26c83a30272 0x1fa651f898d1889 0x10641ef8c671bed 0x26743f48569159e)) (q (w 0x21943cf885d020e 0x12e4233844310be 0xe8c09c8e1b061e 0xefc27b444389b2) (w 0x25c422684d706ca 0x218c35087e30e0a 0x214c2c384b90e06 0x2174432840110c2)))) (q (q (q (w 0x105a1b2c79f020e 0x167435e87311a86 0xf7c6f88b231306 0x206c1b28acf0832) (w 0x1e7c430885d0b76 0xc2c186885f10ca 0x386c1d181390886 0x12e4233830f09b2)) (q (w 0xc364c485dc8273 0x23ba187cc3f0f69 0x16ec39343659262 0x37e42be87da8747) (w 0x385438c8977082e 0x225c25c88bb1706 0x195a221c139118a 0x385412a825318ce))) (q (q (w 0x17cc4d58bbd087a 0x1b2435f85bb0cde 0xc2c46288bd09ca 0x2e4637456990b6) (w 0xf742b48df9178a 0x2b3c22b83df09ae 0x230445f85870972 0x22ec2008e1b0886)) (q (w 0x4e609c88c5112e 0x110e0b38ad115dd 0x110c3dc857d1321 0x2e0c20088f9074a) (w 0x232445384b911ae 0x15a609c88fd10d2 0x23cc71285bb1069 0x177456b87b88bbb)))))) (q (q (q (q (q (w 0x235c56784010832 0x232425c84d91c36 0x4e447e8869114e 0x56c70441398ad2) (w 0x17763508e008ad3 0x1d64710817516e5 0x234a350c89910ae 0x38a446847059b22)) (q (w 0x34fc6a0480191a6 0x18ce2c384470c66 0x218c12781751235 0x18cc47a87650802) (w 0x22ea319c1d31002 0x5ec3f048019c2e 0x234c6ee88d10fd2 0x111c0268d408fc3))) (q (q (w 0x218c1698b529263 0x100427086c90cde 0x1f8449888f50eca 0x5c2e68cc50096) (w 0x177440081d30c66 0x143c5c1849b0d42 0x12142c384b908ce 0x2aaa0e9c13909b2)) (q (w 0x18ce3d28dbb1b8e 0x1f82498c9c51c21 0x24c23f0c85d0616 0x4bc39f493182ae) (w 0x1cbc47a85cd18f6 0xc2c498844714be 0x126c24285870972 0x218c4988446825f)))) (q (q (q (w 0x13642c387e1025e 0x121424d81d30d42 0x1a8440084b90272 0x4e424d84850972) (w 0x225c3198856825f 0x119c09785dd1132 0x4e424285870972 0x12c67e8c80825f)) (q (w 0x233c2e685c30b76 0x17764ab8bc0888f 0x319c17682b30cad 0x10f42ed81cf0436) (w 0x141433785f31356 0x297c5ba86c90d7e 0x24c4319c30b09c6 0x1a8624d84850972))) (q (q (w 0x21842dd8e251035 0x13642c384470d42 0xf741e881d3025e 0x111e09c845d09ae) (w 0x10f41668da31b49 0x57c5a48dc5104e 0x1eac3af830b020e 0x126c25c88bb10ba)) (q (w 0xf441ee86328d43 0x31aa319c4b9090a 0x245c6f8873f813e 0x260c319885b0f3e) (w 0x138c36486bd0c3e 0x4bc22386a11b4e 0x161c25c81d30936 0x4e422e84d7090a))))) (q (q (q (q (w 0x74e2b186fe825f 0x111e44b84011189 0x29ea30ec61d11e9 0x387c4604633874a) (w 0x36c22484268d43 0x20d404f86a305a6 0x544af84830bd6 0x106447e890706c2)) (q (w 0x41c08484a70f72 0x37ac1d280f10216 0x1fd42c3846711f2 0x182c46488a71122) (w 0x1af44c189cb0d92 0x126c3b5817509c6 0x370a00ac4b9090a 0x23f471287b9020e))) (q (q (w 0x20d40ba84d91192 0x126c3b588a70b76 0x545c188f30972 0x4bc09c88d710d2) (w 0x6a42848bae802b 0x13b43bf41098a0e 0x180420b410b912e 0x1e140ad87aa825f)) (q (w 0x169209ccd2310ba 0x112623f8b8f00f6 0x39a300c9c9002d 0x1ed237fc091016a) (w 0x209a3f0c7a50802 0x260c1ec48018b76 0x24c64bb8b0e87b3 0x35024a9c95310c9)))) (q (q (q (w 0x2d0c2cf498d8802 0x2676381872f0e2e 0xd461a7835109ad 0x5a43b64015802a) (w 0x5660ac85690e92 0x27222b4c96d114d 0x2bfc41a496d848e 0x2a6e0238716938b)) (q (w 0x33d2555c4051bc5 0x80436d4ad792fe 0x340c6204aef84fe 0xbfc57782fc95ff) (w 0x2d0e4ae871495df 0x6425b9c0330415 0x30fe4a68a930226 0x27d2400c801119d))) (q (q (w 0x28b43194c41821e 0x44c0ca4c5d8d66 0x2912635c7bd18cf 0x25dc3778417064a) (w 0xc9620086e30e3a 0x29140158e070ddd 0x1b4431b8ae703f6 0xc9453d854d09e2)) (q (w 0x158c20083150626 0x213442183a5009a 0x212c4228851106e 0x8d428787c3107a) (w 0x2a5c09b8c6a83f7 0x94c0828b308c6f 0xcb40a5854b059e 0x19bc30f871d0656))))))) (q (q (q (q (q (q (w 0x327c38d87110392 0x31ac181831d1aba 0x8d40a3847f013e 0x345c450889b09d6) (w 0x284a082c8a3114e 0x3574180871103da 0x167463583030262 0x20846dd87a5020a)) (q (w 0x229c42b88a11a2e 0x161c0fd863709d6 0x27f451f41058972 0x235c46888d30c66) (w 0xec51a87408b3b 0x1742097c12f0f6a 0x26ac4a585a71b42 0x23e447a84170d7e))) (q (q (w 0x4be283812f074a 0x369c173801b01dd 0x327c2ce812f02c6 0xc0c09d831d026e) (w 0x11f463585250a3e 0x18dc27584b9028e 0x4be21b819481df 0x7ec09780ef0209)) (q (w 0x652077c4b90b0e 0x3bc2e185a30512 0x12e42c381fb025e 0x7042e28b9481df) (w 0x7ec09780ef1a02 0x152a077c4b90b0e 0x41645388a11a2e 0xbea097c1bd142d)))) (q (q (q (w 0x1ef44ae81130322 0xc741348c588277 0x135c1ad813b0262 0x7ec07787e3165a) (w 0x136400a85870972 0x5d45bb8aae81df 0x215c45188210eb2 0x1c1446b41fb9132)) (q (w 0x36a424d85ce8b3b 0x158c5228b090dde 0x5c1d2824f0802 0x214441b884d1086) (w 0x28fa2e7c83d1096 0x4ec2e7463795ae 0x4c45a146d18972 0x3bc25c85cf0da2))) (q (q (w 0x202a077c4d9002a 0x9a438e823f09d6 0x35243888247037a 0xc6c18e8d7f142a) (w 0x230c2b1813b0606 0x2f122e7c8c50802 0x201c5848df91882 0x23142b188bb0b9e)) (q (w 0x2324420885b1186 0x5425c80ef112e 0x16ec40c40ef89b2 0x241c28c86328b9f) (w 0x105c35e89cb0e3a 0x173c712879d02ce 0x212c1d284b9106e 0x210c428884d107a))))) (q (q (q (q (w 0x2f246dc45199092 0x43c09d813712ba 0x1c4436e82fe8da3 0xe944b885d501e2) (w 0x1af45fc46dd8ac6 0x267457889831002 0x1c1624287030b3e 0x7b436580c51739)) (q (w 0x1c742fa854d0832 0x1b7407887110606 0x1c142d389710baa 0x27141d283650ac6) (w 0x36f22fac49b0e5e 0x30ac2bf84e50a2a 0x10044f786970d7a 0xd9435989830ac6))) (q (q (w 0x200439783a5094e 0x17d456789c50832 0x146438b8e1b0da2 0x12e426c80ef002a) (w 0x30fc0988db88a2b 0x33ac6404131850a 0x146428a87031b9e 0x1456077801509b2)) (q (w 0x136470f8dcf0261 0x5428a88411182 0x26fa077c0ef0e06 0x2b3a098c3dd07a2) (w 0x212228ac45708ba 0x2e0c00a85198b9e 0x11c69d401581de 0x64409b8c988aff)))) (q (q (q (w 0x173e087815102aa 0x43c17f813702a1 0x126c0fd857f0b9e 0xb4c62b4137890a) (w 0x10dc0c841fb82ea 0x5c25c8137159e 0x136400a81310aba 0x145426b83d107ba)) (q (w 0x5670d80ef1706 0xea409bcd650b8d 0x119c09b44d988ce 0x13642e685c319fa) (w 0xf441ee8557002a 0x3bc5c1851509ae 0x5c446940159c36 0x59c3cd40ef8f1e))) (q (q (w 0x76c6d04137904e 0x561a8801487a3 0xd4616580c10321 0xb2c16682671411) (w 0x5a26cc1c11776 0x11c40a45158482 0x15fe1a08d928abb 0x2a666d80a90f35)) (q (w 0x34c22e7c4c51c15 0x5a2fac3630b5e 0xc4442446cb808e 0x11c3d146d18f16) (w 0x245c66f46dd90da 0xe400b47058296 0x160c10e8b708f7b 0xec44cb47e38b0a)))))) (q (q (q (q (q (w 0x239c2498d70900f 0x375c1588cd90c9a 0x19341588cd9111e 0x267618b85d89017) (w 0x179c07a80f309bd 0x3d615b82cf0296 0x137e15d82b71411 0x133c3c8817f141d)) (q (w 0x55c336897709ca 0x23ec46a840111fe 0x1d0a4fec80b114a 0x29e412b879102fe) (w 0x55c43389fd065e 0x3d24fec8ff11f6 0x3d616884cf12fa 0x3d427282531365))) (q (q (w 0x5fc3c88317099e 0x23944fe803b0e86 0x55c43387f1111a 0x23ec46a840111fe) (w 0x263a07ac80b114a 0x5f43c88743062e 0x100407a87b702f2 0x55c46a88fb11fe)) (q (w 0x3d6433880b114a 0x213c18b8c410f21 0x2e8a4becbbd065a 0x35c2b684c70716) (w 0x29142c184e509ce 0x272c4f789770536 0x25f4332866b0cda 0x219c44688e504ae)))) (q (q (q (w 0x126c05c848106c2 0x202c45284010c9a 0xa6c54787428537 0x235447d864d0172) (w 0x213c41187428537 0x19bc197843d04ae 0x10d4363497d8d92 0x25f427284bf118e)) (q (w 0x239c16682e71516 0x23ec02380170802 0xa6c69688670c9a 0xb9e40588a50562) (w 0x71c5458603003d 0xb9c07685d103d2 0xdd407a88e708b2 0x11fc02380170902))) (q (q (w 0x34b466c864d0936 0x202c45282b10536 0x3a404986c6803f 0x193424d801f05ca) (w 0x12fc463401f81ea 0x7c05a86c68127 0x7e47f88d50c9a 0x3b607a896f0c99)) (q (w 0x3b4696816711a9 0x7e1588867003e 0x3b6246848f0cf9 0x139c20b87ef0786) (w 0x100433286bd19ee 0x208c1488a8a81eb 0xaf40c5884f0f2e 0x3d4487864f0296))))) (q (q (q (q (w 0x95411c8243037a 0x3364473824704a6 0xec3a18047002e 0x11402080a505a6) (w 0x23ec47f88671b4e 0x1fc400f876911aa 0x202c45288e5111a 0x3b207ac2b11a5a)) (q (w 0x23dc4df884f1026 0x160c5228561078a 0xe743f8888d11ca 0x25dc0a584e70df2) (w 0x1994336866f121e 0x339c15e418b865e 0x194467b843d0296 0x3d434d866f0c3e))) (q (q (w 0x2941f4818b0472 0x11c00b82d30802 0x219c6d380450082 0x1da446a88fb11fe) (w 0x202c452888d003e 0xaf207ac2b11a5a 0x52c18982390f2e 0x194467b843d065e)) (q (w 0xb4c052866f0c3e 0x123c2658b508317 0x1b242738417091a 0x11407a818b0d36) (w 0x219c6d384010082 0x34b446a88fb11fe 0x16ec158888d11ca 0x1da440588a50b7a)))) (q (q (q (w 0x2e4c5a240f5803e 0x1e4446386810222 0x133c26584bf0c4a 0x105c246848f0972) (w 0x223447286c909ce 0x7c3b485bd0b76 0x202c452840101ea 0x43c5d287428317)) (q (w 0xcbc427879104ae 0x1da4169843d14f2 0x71e43380f5003e 0x235447f818b0cde) (w 0x19bc0e388fe8317 0x23520c5c18b0d36 0x1da40c5886702ea 0x25e4273401f803e))) (q (q (w 0x7e00f88fa8317 0xcb467a82470c01 0x272411089da838f 0x8e602b874283d3) (w 0x32e214dc1b30c71 0x93c43342e784f2 0xbe01780168787 0x1bbc27283cd0b05)) (q (w 0x2f1a1e6c4070d7a 0x243c540879102fe 0xfc2ef87d7079a 0x1fc444688e50086) (w 0xf0c4f6884f00be 0x2054433816711f6 0x20cc17180b31776 0x205456388d5003e))))))))) (q (q (q (q (q (q (q (q (w 0xb8c36380b31776 0x314c243846d1162 0x7c41984670912 0xfa63db848511aa) (w 0xb2457284590ba1 0x8d422a86c68c07 0x239c49c801f1066 0x11563db8047114a)) (q (w 0x239c23f89390e1e 0x1edc02388a5046a 0x1b1a326c01f1066 0x22dc32686518182) (w 0x23fa326c01f1066 0x33d433e82d70fde 0x239433283cd129e 0x235443387f1111a))) (q (q (w 0xfa4242864c8f2f 0x11fc15284588c9b 0x23fa152c5d1058e 0x194445844598616) (w 0x202e00f88331392 0x139c26d83f70471 0x30dc463423991aa 0xbcc176810713be)) (q (w 0x29f411c86c90be6 0x120c242849b092e 0x28bc0f6822508fe 0x1d44278b030482) (w 0x367c559807f04f2 0x23544738167031e 0xb240dd88fb10ce 0x22c440582c704ce)))) (q (q (q (w 0x7c419888f1392 0x2acc6e9843e80eb 0x1d43db8c8d173a 0x20cc4e488b11016) (w 0x2e1c3634075803e 0x20cc5dd88b112be 0x2f43634239803e 0x7c41982391017)) (q (w 0x22c40e08be48473 0x7c419888f0ca2 0x263e0318d5492fb 0x2eec45882e70d8d) (w 0x26ce00f883312fa 0x139c29784850549 0x19b44f789770b0a 0x2ef447f49bf8cd6))) (q (q (w 0x26fc0c78d9f109e 0x2c0c12d87430816 0x6ec45888fb1366 0x59c4be82c91776) (w 0x1d412382390f6e 0x20cc43388d5111e 0x2f6429e4075803e 0x25f605085ea8473)) (q (w 0x22c455d89b70125 0x13ec47b86b90ac6 0x804101884f0d8e 0x2c0c166886711aa) (w 0xb8c3b482e105ba 0x172c2e6801f1066 0x24e47f88fb00ea 0x26ce06b89590e85))))) (q (q (q (q (w 0x7c41989db1161 0x26dc36349bf8126 0x25dc4d988c7137e 0xb34427843d0cda) (w 0x5d417082dd1606 0x7c41982e30ed2 0x1d42e6886711aa 0x26fe04988ff11f6)) (q (w 0x22924fec1171951 0x105c1fb88f70fe6 0xc5c26784e5147e 0x26cc46389fd0f22) (w 0x199c33689ab12ee 0x23fc04989bf1772 0x2c0c3b4817511f6 0xb3416e82e105c6))) (q (q (w 0x219c46a88e700ea 0x1cca03ac01f1066 0x2dc3b4409383c2 0x20cc0b381750f6e) (w 0x26ce43388d5003e 0x1eda2aec0750ab9 0x202e00f88331016 0xe0c2b7806d08e5)) (q (w 0x75410e87e3033a 0xe0e14b88090b06 0x15bc1b6841d08e5 0xdb602186850cf6) (w 0xb5c3b480b30d8d 0xdb436c857b033a 0xe0c204840706db 0xcbc196814b052e)))) (q (q (q (w 0x19bc30f86a513de 0x239436486bd0d86 0x7c41987f1111a 0xfa402383c310ce) (w 0x27c4d9880b028a 0x107646a8075102a 0x1b6222806d0ead 0x1b1a222c9551149)) (q (w 0x72c11d468580be 0xc640ce82eb0397 0x197c36b8d0d0af6 0x1c2f185eb0ade) (w 0xcb414b81290d0a 0x19bc32189ef065e 0x111423986ab0d52 0x52c021803f00da))) (q (q (w 0x219c3f8888d11ca 0x205404f80470786 0x101c20484e300ea 0x5141f4841d09ce) (w 0x1e46a89b31016 0x1fc444688e506d9 0x27c023801f1066 0x107427384070812)) (q (w 0x2354405814507d2 0x186c4f786190d4e 0x1994196832f052e 0x20541e18007121e) (w 0x1e43389b300ea 0x27bc19783830659 0x1af4361866f0d4a 0xfdc2738a7f0d92)))))) (q (q (q (q (q (w 0xfa447d83c3000e 0x223447288b713d6 0x205443388d50fe2 0x5144d9809f00ea) (w 0x194441940079016 0x2052003c007003e 0x16c2036c0750c9a 0xe6c10a82eb01e6)) (q (w 0xcb411d8a45052e 0x19bc32189ef065e 0x1b2436185170a66 0x3ce2738a7f1012) (w 0x10c2fc898f0add 0x159c3ea854a85d7 0x12341a6436d83de 0x194c05082d8869b))) (q (q (w 0x23942f385ff0bbe 0xb6600f87f1111a 0x20cc10a87cf0475 0x1c03a8815003e) (w 0x107621a8a868707 0x20ca222c55d0f6d 0x1576458801f18c2 0x240a2b3c17b029d)) (q (w 0xd242ffc1f5177a 0x2dc42c9884f0dce 0x75410e8cbd0c42 0xcbc19682cd052e) (w 0x154c364866f0c86 0x239447384db0f76 0x235400f88330fe2 0x23ec1e1800710ce)))) (q (q (q (w 0x18862878075102a 0x6fc5818c690345 0xfa462982e30592 0x7c419888f11ce) (w 0x35bc45b464d800e 0x1884242864d0ca3 0x2fb41474621800e 0x7c4198007058e)) (q (w 0xa3c4f686c6851f 0x20cc1f48c5305c6 0xc4027428f803e 0x1f8c0f6838d0466) (w 0xa5c0ea83030b26 0x17f44f7832f065a 0x1b0c2b0866f0c86 0x136c3dd85530d92))) (q (q (w 0x1942018c2110816 0x6ac0188485051e 0x7c3f888e50c42 0x23ec1e1800711aa) (w 0x9843a1850f102a 0x205466b807510ce 0x158c47f403180ea 0x20541e182e91a3a)) (q (w 0x17fc42787cf00ea 0x17b41a486310dd6 0x8742c987e30bce 0x160c166829703aa) (w 0x190c4f7832f065a 0x139c36486c30cde 0x20cc3f888e51012 0x1c43388d5003e))))) (q (q (q (q (w 0x1d440a88fb0786 0x8760ea8b70809f 0xb3416382830d8d 0x8ce00f8833000e) (w 0x7c4198cb10d8d 0x734130c23b03da 0x1d440a88fb0786 0x2dc418988fe839b)) (q (w 0x13c20487f1039a 0x219c47d83030a1e 0x174c47f428f91aa 0x85428986d48693) (w 0x16040e6828f0a6e 0x19b44bb84e30692 0x219c00f8233129e 0x102403a88150786))) (q (q (w 0x23ec46a850f009e 0x6cc13041cd8606 0x19bc19782cd0592 0x1c43381cd0df2) (w 0x23ec03a88150786 0x73600f88330606 0x32f40ea821116e1 0xd2416682970b02)) (q (w 0x199437784e3065e 0x734320892312ee 0x7c41987f111ce 0x20541e1800710ce) (w 0x143c027840900ea 0x164a0e6c8fb11aa 0x116442741cb8396 0x231a0e6c867039a)))) (q (q (q (w 0x158447f83670372 0x23ec1e1886711aa 0x20540fa88f703da 0xd9c47f41b980ea) (w 0x7d447b87f3118e 0x1d440a83c310ce 0x13c20088a507ee 0x1f320eac8fb11aa)) (q (w 0x18e4012806b0026 0x22340ea82f105da 0x19541e1801f0fe2 0x23ec4338cf50cca) (w 0x2efa0eac075102a 0x13bc012806b0026 0x4e17882ed0c72 0x110425d8429118d))) (q (q (w 0x1b5c2df862508ce 0x23dc2c085370daa 0x66c00981f50372 0x1fc444688e503aa) (w 0x22942038409003e 0x297c25c804f0802 0x195449183c311aa 0x33d433589ef0cca)) (q (w 0x1d440a88fb10ce 0x6cc06886c68027 0x219c1e180070c72 0x20cc03a881511f6) (w 0x20c3634025803e 0x231c08b8c470602 0x23fc2a884bf0f22 0x4c427802503da))))))) (q (q (q (q (q (q (w 0x23540e68a5f0972 0x205447d83c310ce 0x2d12009c50f00ea 0x13344e58b09078a) (w 0x123c246834d0f2e 0x5ec0be87910ed2 0x119c313868302a6 0x1c433888d11ca)) (q (w 0xf0c22280310a1e 0x10040098075102a 0x9600f88fb11aa 0x22dc027ca8f18a5) (w 0xc40038445004a 0x13c1f440258026 0x944528d6f116e 0x1c0188013090a))) (q (q (w 0x295c13b870e8027 0x1c3a012c47f0c06 0x121423f806d0aba 0x1d4003801f1066) (w 0x1152018c0131162 0x22c423f870f0aba 0x7c41980070026 0x52a027c075102a)) (q (w 0xb6432081030be2 0x7d4183823b0bce 0x219c3f8888d11ca 0x1d440a88fb0786) (w 0x1b6175814a80d7 0x139c0ce82d90812 0x17c44bb86ef06da 0x190449186df0c12)))) (q (q (q (w 0x2234472863b0c7a 0x23c401880390fe2 0x235447d83c30026 0x1d440a803f0086) (w 0x20e43382d705aa 0x138c0948d0d0b61 0x182c48786c90296 0x6404480d90c0e)) (q (w 0x17e407984090cfa 0xe6c2f6819d05b2 0x6cc03580830706 0xb3416a82d70592) (w 0x2234472832f065a 0x219c00f88330fe2 0xfc02183bf000e 0xe43a183a711ee))) (q (q (w 0xf0c47880310ed2 0x235403a881511f6 0x223c473804f176a 0x1b2035c0131162) (w 0xb5416b819d05b2 0x219c3f8888d11ca 0xfc02180310072 0x37a036c075102a)) (q (w 0x17dc33e80190116 0x15bc2f185eb033a 0x52a00cc03f0086 0x18e05080db00c6) (w 0xdac28e85430b01 0x643408533036e 0x102403680630bc6 0x27bc4bb836d09ce))))) (q (q (q (q (w 0x248c369871d0c12 0x19a4335866d121e 0xe9c47b806b0cca 0xe4021803f0e86) (w 0x23543f8888d11ca 0x1d440a88fb0786 0xc41f288f10b72 0x13c5da83bf0ed2)) (q (w 0x4c44788b111ce 0x13044dc88c68033 0x136c3a1817b0f22 0x235400f883309c6) (w 0xc400988b111f6 0x2e1c6308bd28063 0x1b24337832f059a 0x1edc4af81530062))) (q (q (w 0x219c00f88330032 0x205447d83c3000e 0x6600988b100ea 0xb8c24083710049) (w 0x7c41980190936 0x4c458800700ea 0x229452788148033 0x277a012c0750032)) (q (w 0x335c0a9817b18c2 0x139c364866f065a 0x1004012804f090a 0x4c4588019114a) (w 0x7c41988fb0786 0x1d440a886711aa 0x4343634007800e 0x1edc3b4879118fa)))) (q (q (q (w 0x1c0b3817502e2 0x7c41988d510ce 0x39c484805c800f 0x66200818a8027) (w 0x33d200fc2d30655 0x12bc5914025862e 0x13e25f84a68063 0x30c202ec2831955)) (q (w 0x108a035c11f00fa 0xa0c0c7406d98ba 0x2baa03ac2c9058e 0xb841634083840e) (w 0x22e0e0852c8113 0x18ca06cc0bf0f91 0x1ac425640df8fd6 0x3ce6e8887081cf))) (q (q (w 0x2102094ccf115bd 0x2d220c5cd730e0a 0x81c5dc41b782be 0x73608983228373) (w 0xeba0eac2570b05 0x80c4ac4233898a 0xa3e0af8a6c84c3 0x138a16cc4710295)) (q (w 0x16f441742eb897e 0xad411d43499166 0xad63378643065e 0x105a1a6c1bd0489) (w 0xec45a0436b897e 0xdb64a083f107e6 0x139a1c1c40b09c9 0x1304255438d8802)))))) (q (q (q (q (q (w 0xf0e12b8be08737 0x21821e2c20b05f5 0x122433e43e98b72 0x122c2734423890e) (w 0xe6e07e839a8853 0x2832220c299029d 0x7440078217053a 0x374197806301b6)) (q (w 0xfcc1c98164801f 0x484259406387e2 0x3760ad870c81b7 0x328468f82a7058d) (w 0x74651781bb11c6 0x7444a681c11ad5 0xb7403a41d18402 0x6ec44581d11a3e))) (q (q (w 0x347a0e8c2c900eb 0xa9c11f8c210452 0x9dc03a8da0842f 0x1d416588e303a2) (w 0x3e007832a80eb 0x74616e82e11a3d 0xbea11fc9130655 0xafc0e88201042e)) (q (w 0x29ba0e8c0750582 0x2e540e0880f0e06 0x1743664217840e 0x7460e88075042e) (w 0x22d213bc0c10d99 0x23ec03a82770b6a 0x67c12f407583a2 0x41c42641d18342)))) (q (q (q (w 0x350c42e425f918a 0xafe127823a853b 0x12b2222c5b3000d 0x17bc56944558832) (w 0x47c3918c3088b3 0x116622c8cf4895f 0x4f2266c17f1885 0x93c4a344db8226)) (q (w 0x286c25b44ef848e 0x278c6894513896a 0x64c14282c3088a 0xfd4436451d8506) (w 0x233c0b087628a87 0x57c14e455d8f62 0xa766d3875f0f56 0x16c6196897f1295))) (q (q (w 0x1a2e9c24f1489 0x17de00085ed8b6a 0x216201bc3d5006d 0x35f446943d58b6a) (w 0x2194625832c8bf3 0x17fe60188a28bfb 0x2172301cbf30f55 0x1514466460797ee)) (q (w 0x100c64288d28a8b 0x55c02981628c13 0x13941278cac8c43 0x18c622288ce8c4f) (w 0x2cfa31ec2070ab1 0x260c48780f905b2 0xb642ba830e85b3 0x199433389ab0bb6))))) (q (q (q (q (w 0x352a2bac4c50bda 0xc0c3bb8a93050a 0x93c67a82cd177a 0xa6a320c78f19f6) (w 0xa8c14881ed0492 0x22b452d856f0606 0x3c408082851526 0x19944878a6d0316)) (q (w 0x1e1c3b680a70c82 0x1d1c3bc876f0ef6 0x17b42de81590eea 0xc5c2ba41598942) (w 0x199416c879f0f62 0x71c3da429b8b72 0x1efa151c4671346 0x1bec31187ed038e))) (q (q (w 0x87c22985050b56 0x4ac4ce89e50bb6 0xb643068711025a 0x16d42de82a301f2) (w 0xc5c19681cf098a 0x114c1be42a394f2 0x26744f285db043e 0x1834388812d0256)) (q (w 0x1ec446c80f905b2 0xcb40e782a30fca 0x16e42da831714f2 0x173c41b40f9898a) (w 0x13d40f6839d1522 0x2192095c9c716d6 0x169c09588630ac6 0x13142ed85d90ac2)))) (q (q (q (w 0x218c5aa88648257 0x275c2d184f50b4e 0xa1454981230102 0x4ac1818311106e) (w 0x1e7c43082d90e22 0x131414d80f91036 0x16e42f685bd024e 0x200c39540f98942)) (q (w 0x115c0928142824f 0x9b41b1845b0862 0x1dcc1ef412589ea 0x20403b8c050286) (w 0x4ae42f84a10876 0x1ad40a584710959 0x99c179865b0be2 0x4942d6812b0b4a))) (q (q (w 0x88c00b8837020e 0x7b41018205044a 0x34c4684839d0f3e 0x2b6c56c885f08ce) (w 0x12842de881b09ea 0x4ae2f685b910c2 0x1dcc35c86cb10ad 0x4942d6835f0a72)) (q (w 0x2fc4118822f071e 0x2b6c698812b0ab2 0x17b423384f515b2 0x217c2de881b0942) (w 0x16e4430879f10aa 0x4b6688885c8257 0x34d4608831d1299 0x7045ca82e105ba)))))))) (q (q (q (q (q (q (w 0xb84672414390be 0xf1418d8c0e843f 0x8bc18e8c3e845f 0x20dc1428143043e) (w 0x1e7c430812b025a 0x119c3bc881b10aa 0x12842dc85ed0b7a 0x654191412b81f2)) (q (w 0x119c18e8a930226 0x4b62f682850942 0x17020a1cc95134d 0xb8c33282c7121e) (w 0x50c00b81590c82 0x4b43b688ad01e2 0x6ac09580f90942 0x732096c5ed050a))) (q (q (w 0xc741c78a930e06 0x17b414284671b0a 0x4b607c84a1025a 0x32c0bf899f0279) (w 0x11c12d80168287 0x14c02a89411042 0x5fc0a1809b01c2 0x207c3cd81ad0066)) (q (w 0x2bbc3de409b8196 0x12fc2058b8501e2 0x69441888270197 0x1e6c04f831d035a) (w 0xc742f6809b0e4e 0x20c204dc5bd08ce 0x32e0d681a50196 0x12a42b1868d0059)))) (q (q (q (w 0x11a414f8677094e 0x105c2038409090e 0x1b2438d84e509c6 0x20a440e85b50d6e) (w 0x135a016c4bf0b7a 0x346c0a08941159a 0x67416b874f02fe 0x15bc41082cd052e)) (q (w 0x5c023894f19ea 0x52c078810115de 0x20c4016866f0c3e 0x128406587270066) (w 0x8440d681a50bda 0x20a43df881d0f36 0x1dd404d831d103e 0x4b4413812b01f2))) (q (q (w 0x524546409b8b7a 0x26c23684710197 0x4b43cd8827097e 0xe2410e409b8b7a) (w 0x2cb41348d3081c3 0xcb4181813a825b 0x7b463b86e50cde 0x90c122882f048e)) (q (w 0x4b40de8bad09d6 0x20c440f882b0bda 0x4b62de84670842 0x27a453280ab0295) (w 0xc4c18a8593033a 0x19bc321861f065a 0x50401688268283 0x17b460d882f005b))))) (q (q (q (q (w 0x20a43df881d0b72 0x10842de8831049e 0x16e4016414188ce 0x16f441487bf103a) (w 0xf74627402d849e 0x44c03b835f07c2 0x16943f38abf0c72 0x25743b981ed0322)) (q (w 0xb41a484f5190e 0x93c41081410366 0x4b400b80470086 0x12840e4853b1062) (w 0x20ac23384210bda 0x4ea016c5bd103e 0x1dd440f802d100a 0xb62f685bd0f36))) (q (q (w 0x70403bccc71729 0x2242fa412d8e06 0xc8c3f3850d00fa 0x5061428a9114de) (w 0x13d43248c671b09 0x17b41428467025a 0x203c2d68d00825b 0x77461f81351282)) (q (w 0xb1c64e873d113e 0xe40238b950742 0x13d46c287b1198e 0x17b414285b908ce) (w 0x1c5209ac5070682 0x17420a1c5ed050a 0x1bd46368aed15e2 0x6fc2908d35054e)))) (q (q (q (w 0x1c0c0a182f700ee 0x4b400b8135078a 0x141c2f6828508ce 0x76c5008ac080ef) (w 0xb403b8140825b 0x12842f684670136 0x2b72016c12b01f2 0x327c2d785d119fa)) (q (w 0x1de66381bf0a42 0x206204dc2870f89 0x17b209ac5bd058a 0x4d42de88190136) (w 0x3c013854a8137 0x19bc30f860b0e3a 0x20fc27186c90d7a 0x211441c87c3097e))) (q (q (w 0xb342b188430ea2 0x206404d82e319c2 0x17b427a884b0b7a 0x16e4424879d09d6) (w 0x2134233812b005a 0xfdc313400f805a 0x5c42184bf07e6 0x21242f684f51096)) (q (w 0x213400b8cb30b72 0x4ac00781c10a4a 0x16e442485bd1032 0x2884425400f805a) (w 0x1b0c4f784e90b06 0x32c239409b89c6 0x26c20384090836 0x72c021803f03da)))))) (q (q (q (q (q (w 0x19bc32186a5065e 0x297c36486bd0626 0x21143e184bf09c6 0x5c127852706c2) (w 0x16e4424884d0d72 0x1f1204dc5bd1032 0x26c41f82e31286 0x16f440c879d1086)) (q (w 0x206204dc4670bda 0x16e442485bd03d2 0x32c56d85e48197 0x16f440c8ad90bda) (w 0x1792065c5b91092 0x212404d8ad90422 0x16f440c8adb0b72 0x1224496409b8bda))) (q (q (w 0xbac27285d5090e 0x71c1898843097e 0x1bc433789771356 0x16d42c086f90dee) (w 0x16e442485bd1032 0x4d6426824f1072 0x88c1af85ad0249 0x34242ac83b3044a)) (q (w 0x20ec2b085631096 0x32c00b4125908e 0x119c4268125026a 0x14ec2f285390a5e) (w 0x2b6c2dc88490136 0x17b425085bd1032 0x4960e08c228197 0x14ec2f280cb1c0a)))) (q (q (q (w 0x1ddc0078adb0136 0x16f401688191092 0x4ac07c85b90bda 0x16e468888ce801f) (w 0x320a016c5b90f62 0xb4479409b84c6 0xfd2016c5b91152 0x3e61af80cb927a)) (q (w 0xb22095c58f1295 0x30424141358a3a 0xb2a0a0c377086e 0xa145f48cfd025a) (w 0x2045498a5b0446 0x33240a941439a02 0x1cac0b1817302b3 0xb84667417382ae))) (q (q (w 0x50c0d0417f8446 0x21b416e85c51946 0x32620e4c1db113a 0x5a0e6c05d0446) (w 0x33d419681dd976e 0x84602e87d283d3 0x36344a18dcd0f49 0x5c12786390fa6)) (q (w 0xc0c10881ed042e 0x6cc42b88a310da 0x89614281c9058e 0x894117cc990fa5) (w 0x72614281c9058e 0x8bc153817f0421 0x5fe0e48a0b172a 0x88c0968c9f135d))))) (w 0xa9c0ed828514b6 0x6542e28142825b 0x33ac14282c70a0e 0xe4c285058e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(1,31738066279019207557824551),(3,1982578),(4,1026919682631073939),(6,9799073808),(7,5829734127279257632800),(9,310374242490502703344517289643383903584392),(10,1094496220117393614),(11,1425454),(12,11843318655411645177888),(15,11806208974138932199449),(17,2535548817783202240660741470543901),(18,96718677764131256539545629),(20,827043686533867342118183862342),(22,69521278372114502424944672),(23,1040438178900009006),(24,1058470172078858451),(27,111611974221965),(36,193138595101796551330933850118),(37,12215115830),(38,4685546137609459657245335354990652),(39,12765709902292852555850),(46,842273747041968275),(48,309514329630138465305336471574),(49,1026942225639669967),(50,100066296848438),(53,8634062628076712550547),(54,309519165923793816569373777949),(56,127242468005662085500534803),(58,102816619552880),(59,601708682934581270278743359655),(65,1058472368820109487),(68,100617260703894),(69,1040455772025577647),(70,927841585306673206),(71,1094495670428459155),(73,8929061901823307538601),(74,64383048328715367900954771),(75,8597223194671707512982),(77,932345739924988055),(84,963870386419859479),(87,118477903405421912725274630),(101,13893214406),(104,842273746773524627),(106,309517654212968340240143351840),(107,106390084321065885076029457),(108,118208171532352),(109,66499000698567076326113426),(110,11806208973589243486237),(111,106692315775975040398090319),(112,31738066265497961972989986),(114,55616380669045303061651592),(115,1292583126337929242),(117,69521130730622216419066004),(118,123314123386405014953541657),(119,85769423691809),(121,14497112150),(122,133051511095351),(123,11584825526706189361181),(124,8412670174545434951874),(129,117570471193471488694116358),(130,13356496664934795034666),(132,127008962429102),(133,856720401243413320762238025787),(146,1040433780786323629),(147,113259361861663),(148,8560329705974331457736),(149,940872213031940002235445379123),(150,73449217253123432000053402),(151,127006881996969),(152,1058467422225785007),(154,842274297670426790),(155,819741997962543137),(156,10604478497),(157,1094481374696923293),(160,8966158069548157690003),(161,9003105608036588642451),(163,133604757168309),(166,716157013416132753),(172,100616052662296),(177,10604380193),(178,1026942225639629000),(183,85771571437601),(185,824237903156084769),(191,1094487971699548238),(197,86446239720617418101612566),(198,1058466873409659027),(199,13020487826),(200,13020520594),(201,13020586130),(202,1859730),(206,14905419600110310195234),(207,13020504210),(208,13020536978),(209,13020602514),(216,107214464712872),(218,307042076882487431396084695084),(219,2398346975798534291481),(220,96722736381154319414001696),(225,100067236446375),(226,126455515504777),(227,96722588789153246367678496),(228,133603213631638),(229,411078048925822023393198867443441444667426),(230,842273747243294867),(232,106664507588754),(233,896306371543924372040243961903),(234,13577312604387119996945),(235,129207784661199),(238,11408908334),(241,7674741838960152158348),(244,11806681881237535555616),(245,7416487435123968778406),(249,1445724207648178236),(253,279803768724178326555627741209),(254,10994736874783114616842),(255,1040432130981044275),(260,102266259734699),(261,128654538801323),(262,128655344132262),(263,128655344124075),(267,73449143452635238231269527),(268,212523165492200682788326650029407069528578917757329434),(270,31738066224965565326655522),(271,1094501715594895529),(275,1067478468093370536),(277,7674764356958557446280),(281,1032515441575152628214060523546),(284,1049465171444301974),(286,96218407903275),(287,19647258430245742634549270),(292,122105197422654854925770786),(293,102816485294234),(294,95667175825457),(300,2271877479334687806636249575604240),(303,981886980864598043),(304,129204361732241),(305,1695939),(308,127008761045161),(309,1094503917570875561),(310,1099011915513651410),(313,4317051569788667977746),(314,11289920815357093109778),(315,118209782145136),(325,837769598330101906),(326,8929070911221921120426),(327,10551929459065653248025),(332,819742553893199926),(334,10604445729),(335,63140865383266934065693321275441217602),(338,73148572348830995663216790),(346,130868618297737561342558240),(348,37781330205429361757511722),(351,11142342363015744405542),(371,968375087236817043),(373,12987070831177367224352),(390,1032515439619671655611281924127),(391,1053929182612791326),(401,8966135553199758000274),(402,7362824205291480153206371719323709),(403,11744452651),(404,1271288134118283426971757827006145081196797986),(420,128657223237738),(421,7708172341677700124820318760296474),(422,127005338452137),(424,7932973750640077791398),(434,15436529776),(435,309514329630174497402702397472),(436,16617114724944771795730637837180223498),(437,106390084321065885076414496),(438,69823878784447326914625681),(439,12027736550504451858438),(444,117661570236615),(445,126457663258823),(449,12987016787981905428497),(450,37783211921949166198521888),(454,12987016787981637378080),(455,8966176069101918019757),(456,8670996655768946098330),(458,1094502817254269082),(459,8670987649120252543122),(460,8412710711340798976150),(461,12765583798203610259485),(463,57491443542417847953778846112267059206),(464,73450729886136926427529384),(465,100065222647824),(467,129206509478033),(468,1094493471136735379),(469,7343049349592778218679346689310730),(470,86742825904327642453377050),(471,1032515441575152628765896966170),(476,8707921672962785788108),(477,128656686547147),(478,1053968771273375951),(481,111225787599529899735916561),(483,1058460275534569670),(485,153824247165813226898073070772647151149090),(486,15200626076826045120544),(488,8412557572458780418217),(490,14362239040),(492,12802549347244810297376),(500,15435751488),(502,1094493471136465043),(503,932356187030601873),(513,113259362132049),(520,842260551895359521),(522,14027440272),(523,12987016787981905813536),(526,8523382168583599734931),(527,127006881923177),(528,15436791990),(529,123314123386405015691821122),(531,12470512451469814947858),(532,12986944724889504055321),(541,981902380739747986),(542,11806479192865622130720),(543,73148498570861901555875986),(544,6715335506192367796278),(545,240188176272882659873069162527),(546,1982567),(547,981897974974726225),(548,73450582442805770187129014),(551,4612122915974116999197),(554,1558361475654434842),(556,279807093454649707523289243680),(562,73752592536779443454320793),(567,1094503917571203273),(572,119310837670039),(584,247614909629780805311978291224),(594,1094498968963309715),(599,8634062628076712738963),(614,65289410557456870878118033),(616,2028478672963555933725056765018140),(620,4685689757393953241241532473016346),(621,56826413324833400558870668),(623,19647258443769185967489047),(630,12765583798204147130397),(631,91267048939569),(632,194621209362531),(633,118211795427475),(635,35365286459720864111280180),(636,16242229475),(637,16242262243),(639,1876114),(649,986400482137440410),(650,11812552750),(652,126456320933946),(654,102816619585687),(667,1621353597059530792),(670,128108541313192),(672,6863017558368784269427),(673,111063963557966),(674,15369224225),(675,122408351372412926619615298),(680,4612122915974116933661),(681,34156139337730741036646417),(685,8670987641972487217325),(686,1035914785915191329),(691,716158662750683281),(692,927827290380312637),(695,14942159963120948469778),(696,517249969260297448407461202620828797698114),(697,950361788171845811),(699,15906472108),(700,133605831139541),(701,13578424996245335941165),(702,1094493471136538771),(703,16376553667),(717,1053910488633172043),(718,15704367200),(728,309520072249192106574746091552),(735,1751962934055714870),(736,1288112508703596570),(739,100615381467222),(745,111225787599529898595065903),(750,106664373256351),(751,14351864145614343323654),(752,126458200187082),(753,14499438098204019736582),(754,837768498281513018),(755,14315123789751604543522),(756,14942159955973048975366),(757,15089733908562725388294),(758,1982551),(759,3023169),(760,3514655),(761,3547451),(762,601707776203323071161389383848),(763,1982678),(764,117657945636953),(765,73450914556265487358607560),(766,1441237650182111264),(767,113254932553775),(768,127005875372078),(769,119857371389982),(770,100615582834718),(771,85770296361021),(772,13825605713),(775,3416349),(776,8966176092743230144678),(777,6715317473095985897526),(778,3023135),(782,856725237389422652494229135419),(783,3547423),(784,792720405232156705),(786,14499591248083033849922),(788,1765473732937826358),(789,309519165923712737481087778833),(790,129206173704365),(791,20771479611373918284407259527203119136),(792,16242229344),(793,109412398870107956041179215),(795,309519165923766780676683456544),(796,19647258394225192691089440),(798,1062978719843836079),(799,3481903),(801,3547439),(802,8412701696994047139994),(803,282280554095039643588122443794),(804,1058448728716075162),(807,3383607),(810,3383611),(811,52174511276858908223245567086349860904),(814,118208171557011),(816,3350845),(817,1196099),(823,3547457),(824,3187015),(825,3732416480631746550397719739105311),(826,1837531326975754294),(827,14647165200672710262850),(828,3219811),(829,14942313105852063088706),(830,15052993570294320398402),(831,3219787),(835,8966067982160903987351),(836,1094495119531794579),(837,1196133),(839,10604396574),(840,100615582834774),(841,1094495670428213395),(843,3481935),(844,3514703),(847,282280555275775397087943393298),(848,126458468417626),(854,1040455771153162409),(855,2842945),(858,3514715),(860,1044962122311065775),(861,15436234854),(864,1589806406348177440),(866,3023201),(869,11677589535),(870,1196144),(872,8486340029207381065789),(877,1026919683100868776),(878,113262785183791),(879,3416427),(880,34156139369260888915304480),(884,282280555164973319511150526504),(886,10470178844),(889,120410684514451),(894,1089990971155439762),(895,65289927079803932852248712),(896,15704670314),(897,15705358563),(899,11585118278274758623261),(900,102266997989527),(901,37783211994004011390222362),(905,10551929453568162258970),(906,1053945129088696474),(907,126457663111246),(910,3383659),(914,1040450275608486035),(919,128658296979562),(920,118209782366361),(921,8929061902373466005673),(925,810742502202146832),(927,1035946125620305943),(933,10201743384),(934,1040449725315375251),(952,34156139261156903793066016),(953,127008761307337),(972,1589832797848731696),(992,12215009334),(994,12483444794),(996,1196096),(1001,13825622094),(1003,14315123807345938333762),(1005,14630928474),(1007,1196128),(1008,927828391167139870),(1011,133605831123122),(1012,309519165923766794971609792538),(1013,2974049),(1015,123617277192009961460531234),(1017,129207314809039),(1019,98967590600828),(1021,824246703410593939),(1024,15436529760),(1026,6973711533059362496566),(1027,8523382168583667310797),(1028,34155991763778153507848224),(1030,37782326473739374294351901),(1031,14161338519),(1032,927841589400092719),(1033,123615100291544634567647238),(1035,96720780746995556891885600),(1041,102816082665617),(1086,4612172457219889520669),(1108,126458468679770),(1110,842272098311438490),(1112,16242229462),(1152,1094495120471548102),(1154,9664077871),(1155,12322934001327489499206),(1156,1026942225639678146),(1157,13893189713),(1158,873801694353506455),(1159,3383583),(1160,2629919),(1162,819708464737247286),(1163,10551947470165694996502),(1164,819690869933613073),(1165,309514329630138468605683433504),(1166,837722313356206107),(1167,1094503917638443206),(1168,8412692696941886718105),(1169,3383599),(1170,12986944725439260139551),(1171,8486484160886587252763),(1172,2892063),(1173,711647912471961630),(1175,1058472918575931567),(1176,874040981626041832441477595162),(1177,1058466873409683663),(1178,100617260548153),(1179,1094495670428688586),(1180,1040456872678252694),(1181,1026940026280861894),(1183,113259362123807),(1184,8412670175645416308881),(1186,129205167055014),(1187,11812519982),(1188,29319845736439718850330655),(1190,1094478076094898346),(1191,11806425149669892284448),(1192,981870488190722141),(1193,85769423659067),(1195,10738720915),(1197,990912328638914707),(1198,133603683426483),(1199,118209782210714),(1200,11806479192865622130736),(1201,124806851977367),(1202,1445688469694529562),(1203,309514328670813196232205615135),(1204,7490080713748104462364),(1205,3121505),(1206,127005875363889),(1207,118208238706841),(1208,309520072839559989372977274906),(1209,86871083188271),(1210,3691638735738239548982752413351968),(1211,3514721),(1212,2892097),(1213,1445708812874547232),(1214,1012654900665982928595003195398),(1215,3121473),(1216,86322065391674),(1217,3383643),(1218,2892123),(1219,1753203),(1220,3416379),(1221,1292566082363932698),(1222,684600475110727713),(1224,1196156),(1225,837756952402681914),(1226,118208171548817),(1227,1040449725382910154),(1228,954875284611940498),(1229,14765744323),(1230,14020088509750529499165),(1231,963870386419884183),(1232,14362787904),(1233,117659959279646),(1234,14362787964),(1235,1040432131183337622),(1236,2892119),(1237,3416445),(1238,842261101920067731),(1240,16309330098),(1242,120409073901718),(1243,986407080079843475),(1244,986406528176349339),(1245,102815008776282),(1246,14430003350),(1248,16242098240),(1249,12214599767),(1250,15436529788),(1251,1094504467595583658),(1252,127005875372207),(1253,3383631),(1254,1589814654229102662),(1255,3416411),(1256,1094503917571162290),(1257,1094503917571096746),(1258,68916704772863042170486978),(1259,133605830647955),(1260,1044962120432017583),(1261,127005875364010),(1262,85766269542459),(1264,100065961238582),(1265,15503745190),(1266,114859759342597481028821024),(1267,16309330130),(1268,2170465435547780508135207559380998),(1271,3481969),(1272,14631010397),(1273,34156139382775536758947882),(1274,968361341596418201),(1275,2974017),(1276,14020088505352482938909),(1277,8412701700842472407194),(1278,68916852234211894783967389),(1279,79173159084063),(1280,102816753819802),(1281,102816149790893),(1282,120409073909919),(1283,1445688469694595098),(1285,1094477526070509718),(1288,102816283836477),(1292,120407194820704),(1294,100615985512595),(1295,3121467),(1297,122407096840666035289055259),(1298,129205167063215),(1299,986406529451647123),(1300,86871083057199),(1301,990912328974688403),(1302,3481963),(1303,12685009069),(1304,11745444009),(1305,927841589400363055),(1307,14698438810),(1308,113259361861679),(1309,1058466323049865370),(1310,79169199677487),(1311,14020088508102268911676),(1312,972895730905194646),(1313,1094495120404332698),(1314,13577366650333239574576),(1315,127008023109834),(1316,702630265642000443),(1317,8966144560948835467414),(1318,120407194779795),(1320,837728358858350635),(1321,37781330205425513064038426),(1322,16242229312),(1323,1035928531555958934),(1324,100617260679225),(1325,1094477526070542490),(1326,828762948898070675),(1327,29319845722916825407553568),(1328,120410416455825),(1329,1094495120471548054),(1330,122407096840658888262115334),(1331,1094498968963555482),(1332,11806208973589042167833),(1333,120410617782426),(1335,1094498968359362743),(1336,124807925784691),(1337,8670987648569691291822),(1338,27808651491856696322809878),(1339,1044962122311327951),(1341,13356005721448725102666),(1342,109412682498185),(1343,29319698112917294823981078),(1345,134155989614649),(1346,68916704768358342830153928),(1347,1040449725517127830),(1348,12765709902292852490266),(1351,87421443293329),(1352,1099011914909311159),(1353,1094478076094898330),(1354,100617059377297),(1355,102815075917981),(1356,102815008792721),(1357,1035941176207073311),(1358,120407261962397),(1359,120407194837137),(1360,133605831155925),(1361,29319698112943136233275424),(1362,34156139369260889183739936),(1363,126455716888743),(1364,927841588460568607),(1365,309519165923766788373600247825),(1366,133605831123154),(1367,96718234826095207838384153),(1368,1418702609883824188),(1369,116010826260627),(1370,1058449279075868826),(1371,1094503917571219669),(1372,87421510426771),(1374,109962371203209),(1376,1026919682631098536),(1377,10671570977),(1378,1058470170803519662),(1380,15680295474736128606282),(1381,1089990971021189321),(1383,69521204589670402503540930),(1384,1562802403186180128),(1385,111225344855148633803726895),(1386,8486331036855090659496),(1388,127008761110697),(1389,133605830877365),(1392,13892198475),(1393,1094492921045336214),(1394,128108541313191),(1395,123616834470152191827386402),(1396,129206576603341),(1397,126456052441258),(1398,133604757135541),(1399,73450656103665879947215002),(1401,133604757119154),(1402,100616052662425),(1403,564566551012904980684949651611),(1404,10671538203),(1405,1040450275608510671),(1406,15369650290),(1407,65289927304997659861041304),(1408,12214255646),(1410,120960977551507),(1411,86868935434287),(1412,279807093454708262015361998880),(1413,1094475876803010707),(1414,1044962122311000233),(1415,1059731987518848873676346228762),(1416,1053962173465321670),(1417,1589821252104241226),(1418,1878069771875614780),(1419,827009236169938983353821290570),(1420,29319845736440270149992480),(1421,842273196547989558),(1422,4612208486017445355549),(1423,27808651527870649867649046),(1424,8670987648019868508330),(1425,129207784677578),(1426,1094503917571113162),(1427,34155991763780352463994912),(1428,1094478076094660755),(1429,8966135553747701907510),(1430,133605830910133),(1431,1040428282691272873),(1433,104576695564622343550132250),(1434,13577366650333239771216),(1435,4612203982417885093917),(1436,128105386918038),(1437,981863890114289680),(1438,118207567044691),(1439,12765709898993713274909),(1441,8966171568800825458842),(1443,2028448958170856153064497570111506),(1445,972895731106177177),(1446,968382783818088598),(1447,2744641),(1449,11806353092076122865689),(1450,14020088509751939129436),(1451,118761684885575),(1452,986403780672282771),(1453,1026940026482221263),(1454,1558361475721682970),(1455,10671538209),(1456,127008761372873),(1457,972895730301157543),(1458,824258249557745814),(1459,69823878784448976383066262),(1460,121509928083658),(1462,1040450275608436886),(1463,12987070831177098764368),(1465,8633859946850014077069),(1466,37783211944482009621430304),(1467,1445708812874612768),(1468,120410952949907),(1469,19647258443765338347929626),(1470,19647221500734295821754394),(1471,1040455773099507878),(1472,13020586135),(1474,29319845686869884500394006),(1475,828762947421692051),(1476,101167351947411),(1477,777500098112323837167787278395),(1478,13577366650333038387277),(1479,8966135548799832473746),(1480,13355969693751284949066),(1482,1094477526137757862),(1483,100617260572822),(1484,128657491878086),(1485,8412710713539151020189),(1486,1035946125889749142),(1487,2150183021712667094620374800023562),(1488,8486488680436113793171),(1489,454634856505781752285016908601761049657410),(1491,1094498968963571890),(1492,37782916796570231252451357),(1493,73450582456316567458594962),(1494,129205167055017),(1495,8560329705972183711912),(1496,8929061901822569136274),(1497,127008023060630),(1498,1026940026482163906),(1501,1040432681274695830),(1502,11806479192865622065184),(1504,13020553362),(1505,1040455772025569454),(1508,968376734960574611),(1509,118208171532312),(1510,1040455773166624934),(1511,601708682971479263127449272524),(1512,8523413693780991590574),(1513,73148498426729119146492050),(1514,125908511481958),(1515,1044962121573064870),(1517,113259362123823),(1518,1058470169796755610),(1519,100615985487958),(1521,100615985512534),(1523,106664977424550),(1524,134156727279763),(1525,98416962224275),(1527,101167351980179),(1528,129207784546474),(1529,981871586695684126),(1530,86867861692463),(1533,7600896314770914394139),(1534,837756402579406875),(1535,12987070831177165439005),(1536,119861130215514),(1538,113260301385775),(1539,986391134678106271),(1540,972895727415115923),(1541,8634058124475004092475),(1542,6973711525362110013470),(1543,98967590600768),(1545,102815008759955),(1546,102815008776256),(1547,102816082665626),(1548,986399381686542483),(1549,1094503917638443174),(1550,102816753819818),(1551,1099011912359174291),(1553,102266326851750),(1554,119857237205085),(1555,87421577068602),(1556,111234162421339913628229664),(1557,12322906976431257542726),(1558,968361891486474387),(1559,8966153565948462940307),(1560,1053962723422486682),(1561,118210050646163),(1562,118209782210706),(1564,819734302320672815),(1565,981897978128842799),(1566,309519165923789311318398599185),(1567,8965991421517195829405),(1568,968376734893449369),(1570,12765628834750780792858),(1572,109412398870107956040917039),(1573,85769423691837),(1574,1094503917571219657),(1576,1053925882802675799),(1578,1094503367748239538),(1579,279803768724178326555694850080),(1581,1058472916629209118),(1583,968380584257904791),(1584,118210050842783),(1585,115459191160925),(1586,1103511113872875695),(1587,124807120396443),(1592,309519165923789313519502458912),(1593,824246703410618515),(1594,1094475325906346131),(1596,702614872478982169),(1598,824246153520562329),(1599,8707921672960638042284),(1600,106664977424530),(1601,873798944769171607),(1604,8412589094907057373352),(1605,120408805466259),(1606,932346290217803935),(1607,107214665932886),(1608,12765628834200420999194),(1609,13355924648408021327914),(1611,819742004003143831),(1612,103366643605651),(1615,124806650757288),(1616,8412557571359201657000),(1617,1026919682631073959),(1618,1099011914909573335),(1619,1012654900665982928595003260938),(1623,981863889644150815),(1625,927843788423381039),(1626,927843781712404511),(1627,133055269535772),(1628,968375087236792467),(1629,1040432681274720431),(1631,126454440845342),(1632,126456052301854),(1633,1040418382992457758),(1636,100615985487896),(1637,846779546028318867),(1638,100615380738087),(1640,828762948898177171),(1641,981897975645864011),(1642,264946977058585753522872246294),(1646,98967590600800),(1649,1035926881885814886),(1652,8966176086144348250259),(1653,1094498966815842487),(1654,113256140496927),(1655,133604757151922),(1656,15571148995),(1657,113260301647919),(1658,11806425149670160719904),(1660,102816485187731),(1661,11806618804453869215776),(1663,197919140020263),(1666,118761685672083),(1668,1094503917571096749),(1669,810742502202245148),(1670,123315045737123898500644930),(1671,6863008500583537827867),(1672,37782510941182860168790047),(1674,129207784399023),(1675,1053955570891857998),(1676,117658213605404),(1677,7859141725703172726934),(1680,1053962166686457949),(1683,1026919682966642856),(1684,100066162270238),(1685,1094498968963342483),(1687,15436529779),(1689,113260301778991),(1690,73450656238788712510881960),(1691,1053944574902657067),(1692,128658296430698),(1693,129204831371294),(1694,129207985717422),(1696,83570400698401),(1698,711652310518341665),(1699,126456052252696),(1702,711654513232846881),(1703,927827291655610446),(1704,85769423954013),(1705,963853891463290969),(1707,15436791932),(1708,128656685768782),(1709,702645112270495777),(1710,14020579451587936239676),(1711,113253993013279),(1712,8523418197380820164758),(1713,981886981669904411),(1714,124808999657623),(1715,1053944575707963435),(1716,15435980912),(1718,133056343687246),(1719,1040450275608486038),(1720,8523422702080295076047),(1722,1040455771018895529),(1723,968374535870193809),(1724,117658348314654),(1725,128658297241706),(1726,963853890657984601),(1728,1053959970750283865),(1729,15436791920),(1730,126458199769116),(1731,309519165923789306921090285597),(1732,7895909108658951888924),(1733,986388934446801043),(1734,873798944500736151),(1735,1053955572166901807),(1738,1067482319471222954),(1739,106665178751155),(1740,702614320642777113),(1741,113257214107665),(1742,11585118260681968443421),(1743,968376736571383955),(1744,8412557572458780418214),(1745,1094492919300546707),(1746,15772172434),(1748,837753100084658209),(1749,6752224489640446550161),(1750,8486470650642897944723),(1751,8929174493463661822102),(1752,100949475383920686996774982),(1753,13892968594),(1754,102815008776220),(1755,13614206068893428342816),(1758,1035914782559707169),(1759,86871217283105),(1760,842260002139545633),(1764,73450656243292862095245459),(1765,11585361481450796834863),(1767,1094498968694874259),(1768,14497276099),(1769,120410953146527),(1770,8117553800062038524103),(1771,1040450275608486082),(1772,13577312604388730609711),(1773,777488611213829415970521333810),(1775,114852565058373786924490781),(1776,102815008776304),(1778,133603750527158),(1779,1414215499172503602),(1780,127005875322926),(1782,1032512722968162813316231036954),(1784,12765561280206010277919),(1785,15435563063),(1786,15436529728),(1787,27808651527886044909617183),(1789,13020315694),(1790,282280554095039643588122443799),(1793,859185698018648258062359674903),(1794,927843789497942074),(1798,309517351981630540618521722909),(1800,1035927980054683681),(1802,114856586921469712085499963),(1804,1562802403186245712),(1811,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577099 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6440ca833f14dd 0x8964a68c990423 0x8be5378ceb0d0d 0x82c118c5550bc1) (w 0x35945ca8217037e 0xab40e68c9f00ba 0x8bc28381950286 0x8c214dc1c9044a)) (q (w 0xb046d0820b09ea 0x1740e682ad0536 0x141c6b281950286 0x5fc0e48225045e) (w 0xb2c0968a928287 0xb12096c285058e 0x2e40a64135826a 0x5fe2858226829b))) (q (q (w 0x2e9c2198d610e05 0x3d62db80f48393 0x36aa105c2db14b9 0x37445b14227821a) (w 0x8c62628e0c845f 0x322214dcdd1159d 0x6245cf41b18362 0x13625f804c8547)) (q (w 0x652156c9770719 0x8ba16cca4b0236 0xd8e5e683771ae2 0x361a1bec0fd0f09) (w 0x16e43d343c58802 0xb442443dd8f62 0x1c242d143df8b72 0xfd62458aa287c3)))) (q (q (q (w 0x68220dcda91085 0x36643af44538182 0x15dc1dc44579a9a 0x2c340f28b2e8773) (w 0x11c6411801688b7 0x1cd21ecc3d90951 0x1ca439587451236 0x1ee448d879e890f)) (q (w 0x324226bc7a90f3a 0xe8c39e44e9820e 0x10dc14485a48747 0x14862cd88c88a0b) (w 0x121a2bac2b70879 0x6da243c7370806 0x95c390458f8616 0x135c2c9c79f0f6a))) (q (q (w 0x166e05a80e489af 0x229a2d5c9210dfd 0x163c42e45cf897e 0x1ddc18b88508bab) (w 0x173c44b460b93ba 0x16042008d588b9f 0xc2c06a460d8b0a 0x155c0bf855e81ab)) (q (w 0x155e08d87c882ff 0x5a0b9c17310b9 0x26342704623849e 0x5b439b462789c6) (w 0x5b60b7878510ba 0x215a018c0310b3d 0xa2a0b7c8650802 0x2b9403f81a717ce))))) (q (q (q (q (w 0x118c2e885a30a7a 0x13d41af8513085e 0x2c8c1a085071736 0xf5c5744513876e) (w 0x242403145138a26 0x14f624d847e80c7 0x1692320c4011099 0x12cc5c08079032a)) (q (w 0x179a326c43308fe 0x73c2ed89e50436 0x175a10dc32d0656 0x19464d586df1722) (w 0x1c0c32683b51769 0x3c41778267174e 0x220c46d89370966 0x2e0452546538866))) (q (q (w 0x168c13382ef01e2 0x194c25c85d90b4e 0x262444188db0866 0x84c15146539356) (w 0x84e17782ed0056 0x1632380050545 0x324a10cc3870431 0x24426d438783da)) (q (w 0x176c50f82f089b7 0x10dc0a08c548c8f 0x148c164465f850e 0x148e05d82e30902) (w 0x216a334c4451181 0x2092340c75d05a6 0x56c3c746839a1e 0x10140ea46858f6a)))) (q (q (q (w 0x1016127858283ab 0x521c3c38705fd 0xf242a440159486 0x13d44eb43c98782) (w 0xc244b280dc8a93 0x10ac24a847e81bb 0x138c4bc81c6892b 0xcbc4b0841a8d0f)) (q (w 0x1a960fa82b88837 0x1d1c3af81710ea5 0x1aa655882f08d4f 0xd7a355c5c90a4d) (w 0x12b2358cab7189a 0x241452246c7820e 0xc5c3c546d390ca 0x50c2fb46d591e6))) (q (q (w 0x1abc25345f787ca 0xb2c0f38ca08dcf 0x2b120f3c5090592 0x18bc47946eb8766) (w 0x220446c88cf1092 0x10f448889168deb 0xf7e1ef80008df7 0x4b2382c24f1011)) (q (w 0x29bc191808100fa 0x1e451d470d850a 0x17341d4470f80fa 0x91c50147239b46) (w 0x33ec197860b002e 0x12942f647438656 0xe744b48a7b09d6 0x138c3c184b9160a)))))) (q (q (q (q (q (w 0x1c744bb838d05d6 0x1e4c3a186650cda 0x342c0ba878f0ef2 0xb7417087471b12) (w 0x119c3bc82cd05c6 0x14746da81548eaf 0x11c49c877e8ec7 0x1e245dd8017196e)) (q (w 0xa143b1876d0a3a 0x1d8e222878a8a3b 0x17b228ec2850a3a 0x32643c0832115da) (w 0x1bb44078d9f039a 0x73609a851d058e 0x2cc6c486871b09 0x1e3c3c282c71972))) (q (q (w 0x14760e687790c16 0x34143c584850d0d 0x14741438cb7088a 0x1de4305878f0f0a) (w 0x1fec09c41cd839a 0x2acc63181cd02ae 0x1df464041cd9712 0x5d466441cd839a)) (q (w 0x10f415b818a888b 0x1e4418686670c2e 0x1dd43c287830b6e 0x1e4c18582e9039a) (w 0x126c531418b8ef2 0x6dc3a38d19016a 0x1e4c18581cd0eea 0x346228ec18b0ef2)))) (q (q (q (w 0x117423185d1072a 0x3c42598a6b09ba 0x7343ba84390a3a 0x51407a418b8316) (w 0x1bb40c581cd0eea 0x55405f8d188317 0x1954178845d81e2 0x1d1c169832b0cca)) (q (w 0x7b4376895702fa 0x95c00b871f0482 0x1dd43c78247049e 0x1de43c9830b039a) (w 0x294a28ec18b0eda 0x1dd412081ed08ba 0x11763bc8793039a 0x1e4421b828115e5))) (q (q (w 0x1dd42de85b70002 0x96c12e8d0b0bdb 0x2ed222ec1cd08ba 0x271c2be89d307a6) (w 0x7b400087910f16 0x16f42db85bb0f1a 0x1df43c4862f0572 0xf4e3ba877b0f0e)) (q (w 0x1e0c25c86f312b5 0x117438f80d70706 0x1e3c3c283d3002e 0x2ef43368977039a) (w 0x147437687790f26 0x1bb20c5c18b0eda 0xf4e0ab813912ae 0x26b4353418b8316))))) (q (q (q (q (w 0x2dda22ec15702ea 0x1f4181832b18c6 0x36d46c481551932 0x1d1c169878508ba) (w 0x19743bc81cd0eea 0x62c3bb8c131b6a 0x17b44ae88ac8a3b 0x1a1e3ba877d01ea)) (q (w 0x14740c58777039a 0x3d457180008317 0x1fc03c80810b7a 0x7343ba851d0316) (w 0x93c28a40f58dda 0x242c3bf418b848e 0x19b44bb841709ca 0x1e3c3c28743039b))) (q (q (w 0x147607a82cd0ef2 0x147628e882302d9 0x1e241e8c3d11a15 0x46437646f381ea) (w 0xb742f686ec8e3f 0x14741e845ed81ea 0xf4607a87890bda 0x19b44bb890b09c9)) (q (w 0x1e1462b894f0efe 0x5c3bc80f5059a 0x4e21e8c78f07a2 0x1de43c283d108ba) (w 0x73419543d18dda 0x3d4166878f0f0a 0xf4c1e887790c16 0x309458286ec839b)))) (q (q (q (w 0x7363c281cd0972 0x2042d1847f196d 0x17342e2807f00f2 0x1a1a1e8c6ed01ea) (w 0x280445686ed0506 0x1bb21e8c0f507a2 0x22b408e815500f6 0x260c5448783023a)) (q (w 0xe743c987850cca 0x1bcc00b43d3839a 0x1de41e98cfb0e86 0xf4e1e880f5059a) (w 0xf441e9871f1401 0x117437643d181ea 0xf4e3bc87850272 0x280445682830dd9))) (q (q (w 0x3d41e983d101e2 0x468286ec8507 0x280445685cd0b7a 0x3d41e983d101e2) (w 0xfb2141c2830eea 0x1e4437683d197d2 0x17142de85b70002 0xf4e3ba80f50b9a)) (q (w 0x362411784531699 0x1df4483838d06c2 0x7341ce85cd0f1e 0x5d416e82e11a16) (w 0x19b44bb86651396 0xf4c171874716a6 0x182c07a82cd0f0a 0x1d8a0e6c7790506))))))) (q (q (q (q (q (q (w 0x1d5c00087230e4a 0xf4c0e6877f0dda 0x3d607a85cd0f0a 0x253a0e6ca070879) (w 0x36542ac40198032 0x163422882728507 0x20c42b18a3f0bae 0x19544d582ef00ce)) (q (w 0x19e18586650cce 0x19e03389191779 0x199417883271779 0x52c30b890f1312) (w 0xc2c01c801700ce 0xeb426f814a80cf 0x2eaa033c30b00ce 0x292c16c811b023a))) (q (q (w 0x2f0c23d8b8e84e7 0xc9e2e1826c85b3 0x7321d6c30b0759 0xeb448b82bb056e) (w 0x126c5a541cd8616 0x5740b587b11a8e 0xac42de80010b76 0xfb632986be87a7)) (q (w 0x1ec61744538da2 0xa6a22ecb8f0b4a 0x137e1aa84930856 0x138200fc30b003d) (w 0x24dc25c84d508a6 0x12145da83b511e6 0x227c200888311b6 0x117438183650b76)))) (q (q (q (w 0x16dc00382e90866 0x114e15885bd0002 0x5420b839d1399 0x15f405a81150aba) (w 0x12e41a984dd0d76 0x2404326829b06c2 0x227c200845314c6 0x4219888306ca)) (q (w 0x16dc00382b10b7a 0x1aea14dc5bb119e 0x298c22487030e1e 0xfb45ff44538866) (w 0x2e6c3c586d107a6 0x2ed41d888f3126e 0xa6c2298485092e 0x10cc44188db05d2))) (q (q (w 0x1c15885bd0002 0xa6e2dd88cf0b6e 0x1c0c38485131265 0x137c2bc8a630b46) (w 0xa6c1aa84930b5a 0x16f4000843305d2 0x218214dc5b7000e 0x7e364866f003e)) (q (w 0x233a1e9c57d0d75 0x424d85bb1c22 0x245a1f6c2b10b7a 0xc341d686670aea) (w 0x1c3d88dbd020e 0xac414d86a10b6e 0x16ec47988610616 0x1c1e886ba88a7))))) (q (q (q (q (w 0x16ec2de80010b6e 0x137e052891688bb 0xfb4271801f1a8d 0x12fc22e84850936) (w 0x1a842de8001119e 0x16ec47982b10536 0x233c1e98452803f 0x1c2dd85bd0002)) (q (w 0x7e00f85c30b6e 0x363c0fa8c930209 0x41635e871d1876 0xb4c17780fd0e8d) (w 0x17cc19582b30d02 0x138c4ee86c90cde 0x121414dc9f11816 0x13d42de80010936))) (q (q (w 0xf4e00f85b7000e 0x6521f6c5071ae1 0x141c1398453817e 0x16f4229800088bb) (w 0x182408284e688a7 0x13d427584850ace 0xfb422e83d3021a 0x114c0ca801f0926)) (q (w 0x1c15885bd0002 0x83400b41058b6e 0x120c292810507a7 0x13d42298195086e) (w 0x7c17485b7000e 0xa6a082c5bd0002 0x12140aa8b79021a 0x2fc54383270936)))) (q (q (q (w 0x16f40008437003e 0x35c214dc5b7000e 0x11d4355445397aa 0xc2c0264475864e) (w 0x1c043ed87c91322 0x114c23a87d30d9a 0x1c2dd829b1756 0x124c00f82e90b6e)) (q (w 0x41415885bd0002 0x1c0431787c8820b 0x2644366868b0cc6 0x279c05f8b668537) (w 0x13862198bab0236 0x2172289cbd506c5 0x1476372866f155e 0x144c44c88d703a6))) (q (q (w 0x234c24985bb002e 0x22ec468849b0ebe 0x1c174801f09c2 0x16f400081050b6e) (w 0x317c0a945138562 0x18ac42e455982f6 0x15642aec6090e6e 0x235c2ce887d0f0a)) (q (w 0x22ec289845319a6 0x16dc00385bb09c2 0x234c249801f05d2 0x16f400088d110f2) (w 0x234a229c1050562 0x234424983ed0aba 0x400f88d708a6 0x1772289c1050b7a)))))) (q (q (q (q (q (w 0x21f43c2851302f6 0x334c46988d70ac6 0x22ec468849307da 0x7c43c845308ba) (w 0x408285b7000e 0x153a289c2b10b7a 0x144c00b81f50a3a 0x13ac1f6845d19a6)) (q (w 0x16dc00388d108a6 0x1d7c4698493003e 0x16f400081050936 0x13d423a41058562) (w 0x1c2de8001020a 0x3e2082c01f0b6e 0x1cd207cc37717aa 0x18ac6c387830ab2))) (q (q (w 0x4140798401009a 0xc2c00f85bd0002 0x1b3438089910fa6 0x36946eb87df0f92) (w 0x138408280f30afa 0x16dc00382e9003e 0xfb615885bd0002 0xfb21f0c3e10ba1)) (q (w 0x1c082857d032a 0xfb62de80010b6e 0x10cc5d5845d01b5 0x114e3cc84e481b7) (w 0xaba23ac66f0049 0x269a157c09905ca 0x25f407642a18542 0x7940ec852a85cb)))) (q (q (q (w 0x138660a895e83b3 0x2b04154826d1381 0x1f2403e824303c2 0x21544ed820306a2) (w 0x32ec4d381c110be 0x303c11689c684db 0x9ec4e481e51a4e 0x9b40e0885f1836)) (q (w 0x349c13c87c8845b 0x24bc42f809313b6 0x1ff44e4822d04da 0x9b60e0820c845b) (w 0x79a13cc7fd045a 0x80417a82f9121a 0x1ae40e0885504f2 0x79e3fe822d09f6))) (q (q (w 0x217c16e8d270485 0x79c65d86ad0382 0x276c3fe822d09f6 0x121461e41e78ffa) (w 0x21740b985d110d2 0x219465d85990e56 0x9946ba81e503c2 0x8840f3822d10c6)) (q (w 0x704121824713b6 0xb7465d41e58ffa 0x96c12e8c0f04f6 0x27240f281e70ffa) (w 0x3f43bc41e58ffa 0x12ec25e87d683cf 0x273c23484a68443 0x30b43a5425b8d2a))))) (q (q (q (q (w 0x16f43a742658eb6 0xbd6639874a84f3 0xbd43a785bd04c9 0x1d7c35381571a8a) (w 0xbd64a089d484cb 0x13542698bb5179d 0x144e5d3800686a3 0x1a28ec2650ea5)) (q (w 0x1694003430d861a 0x157661780068ab3 0xbba2b3c5691ab9 0x327a2ccc1070616) (w 0x5746c345a58636 0xa362c3828c8b8b 0x1a219c433000d 0x9fc003427b84f6))) (q (q (w 0xa06140800684ff 0x1a2d7c5af000d 0x167c00345a18b42 0x168e2d180068b3f) (w 0x1a27ac4f5000d 0x161c27d45dd92ba 0x165e2cb800689f7 0x1a215c42b000d)) (q (w 0x10c4003442f885e 0x10e621c80068863 0x1a21bc437000d 0x16b40034285850a) (w 0xa2614480068b5b 0x1a143c287000d 0x161c27c45ed9486 0x194e537800689f3)))) (q (q (q (w 0x1a340ca67000d 0x2bb400346879416 0x1a9e48f80068d17 0x1a356cb0b000d) (w 0x15e400346d18fce 0x11be23780068af3 0x1a376c901000d 0xea400346f39716)) (q (w 0xe861d080068753 0x1a344c689000d 0x161c56547099542 0x1a4e34980068e3f) (w 0x2f4a392cbab000d 0x161c5d847358b0e 0x1d1e59280068e87 0x1a3abcb2d000d))) (q (q (w 0x2ca4003475b9656 0x1da660f80068ec7 0x1a2fdc5fb000d 0x2a44003476f994a) (w 0x1dfe4a680068efb 0x1a3c0cb95000d 0x2e3c0034147828e 0xe3e1c780068f07)) (q (w 0x1a3c3ca63000d 0x292c0034395872a 0x1e4667580068f17 0x1a3cbcce9000d) (w 0x2b6c00347999a56 0xc8e19180068f6f 0x1a1d7c3af000d 0x23c00347bb93a6)))))))) (q (q (q (q (q (q (q (w 0x9ae1358006811f 0x1a3dec5871161 0x161c6b647cd9a12 0x1cce2c387328f9f) (w 0x1a3eac58714a9 0x129400347e39b9e 0x1f9e2c38dae894b 0x1a21fc587087d)) (q (w 0x275c00347f19b92 0x4ee09d80068ff7 0x1a224c449000d 0x30fc00347fd926e) (w 0x202e57780069007 0x1a40acbcf000d 0x15f400348239bca 0x20ce5a180068afb))) (q (q (w 0x24a41fca5b000d 0x161c15240938b0e 0x213e69a8006854b 0x1a42fccef000d) (w 0x15fc00345f58bea 0x219e4e880068aff 0x1a10bc217000d 0x2a4c003487d9836)) (q (w 0x18c62c38630911b 0x1a0a1c143000d 0x1dc003421f843e 0x8ce119800680ef) (w 0x1a108c211000d 0x894003412d825a 0x1bf62c386fc844b 0x1a0e4c1c9000d)))) (q (q (q (w 0x504003488f9362 0x229655680068283 0x1a326c64d000d 0x161c3344015802a) (w 0x197e32f80068b0f 0x1a282c505000d 0x36c00340318062 0x9ce139800681b7)) (q (w 0x1a2a4c549000d 0xb6400346698d62 0xf861f0800685b3 0x1a1e8c3d1000d) (w 0x1c8c0034495892a 0x117622e80068d63 0x1a386c70d000d 0x31d40034327864e))) (q (q (w 0x184630880068e47 0x2132003c351000d 0x7d415f435192a6 0x22b642088c51186) (w 0x22c605e8beb0595 0x984455865f0ab9 0x4340c285b90b66 0x233c05e815302aa)) (q (w 0x2e1c17182dd0012 0x22c40e081bb02aa 0x375a455c0bd119a 0xbfa458c00b176a) (w 0xc8217fc7630322 0x4640d081a3021e 0x4640c8819305f6 0x2bac3558dd09167))))) (q (q (q (q (w 0x22cc19d8119032a 0x156245bc119186a 0x65445b82f90b6e 0x30d458d88b3067e) (w 0x10cc61848b38232 0x4cc155809c916f 0x11fc04280e308c2 0x2f241448763086e)) (q (w 0x1343ed4085817e 0x34541818701116e 0x264440587df0d9a 0x36cc35d87d304d2) (w 0x16dc042819509fe 0x1f0204ec8b30b76 0x27432e80e3986a 0x5a407a409d9166))) (q (q (w 0x215c11887788267 0x16cc42442ab90c6 0x216c456801688c3 0x160232ec1b30382) (w 0xf2a070c58301c2 0x5d413243cb8812 0x1d8e6078cdd04cb 0x20bc4188db11041)) (q (w 0x5c012881a915b 0x206a098c1311167 0x20c4098882f1bbe 0x20ac40f8bb5106a) (w 0x1afc4d586c90cde 0x126c3a7816b09c6 0x209c24284b90eea 0x15862b085d68263)))) (q (q (q (w 0x2cfc3e08a2b1049 0x2dd435e858b1306 0x20d418b84cf17fe 0x115c0988775090a) (w 0x209c04e879b0936 0x22cc41841319036 0x20d45ff86c90cde 0x126c3a7882702d6)) (q (w 0x4c60988775090a 0x94c51f80fb0545 0x26ac17682ef049e 0x16a42c688310be6) (w 0x2dd40e786c90d7e 0x133c227855117fe 0xc24242882902e2 0x20d409888190eea))) (q (q (w 0x3ee4c3881b104e 0x2c02098c49b130d 0x56e3ba881b02b6 0x206c09b82991585) (w 0x8a418f413782b6 0x5ae13385a282b7 0x2ad214cc4190b3d 0x7b40c542a3900a)) (q (w 0xc7e27a8d148317 0x22ea0f3c1e710b5 0x36fc43c437d86fa 0x115e00585aa889f) (w 0x1f7a2d5cc2d0f91 0x31e442e48b3817e 0x1e2a099c51d0266 0x1c9428987fb00f6)))))) (q (q (q (q (q (w 0x144c14487c080f7 0x1fe2144c82b00f6 0xed40e48811041a 0xe4c22f835f0762) (w 0x1fc24187870b46 0x1f04047811b00f2 0x20ac40f87fd0966 0x169c0b5408f8866)) (q (w 0x20641888b7505de 0x6520b5c835026e 0x54078816b0d12 0x10cc5cd81650eea) (w 0x1b242f984b90512 0x20ac0478827071a 0x4dc2428821103e 0x18a00ac831092e))) (q (q (w 0x54047881f1056 0x1c0c38787c0802b 0x1e1c144843315f6 0x27843c34063802a) (w 0x12342b8416b802a 0x1c4427284e3082e 0x241c41843938d7a 0x20a441a83931396)) (q (w 0x23c25c8137103a 0xdfc410853f06c2 0x18c37684f506f6 0x65405a874f073a) (w 0x2e042d185a70512 0x1e1c40f816b0bda 0x5ae4138433002a 0x1c644bb84171061)))) (q (q (q (w 0x208425c81370bb2 0x1dd4188882700c6 0x1c0c1ba88351736 0x20ac00a86ed0512) (w 0x2c021c9c81f011e 0x169c2d182670046 0x1efc41488190726 0x2e6c3ba8433103a)) (q (w 0x1c0c1ba8835104e 0x20ac00a86ed0512 0x23e0b5881f011e 0x5ac047806b0f81) (w 0x5603180150f0e 0x10f2031c5b90001 0x2ed4000406b859a 0x23e415881f0b6a))) (q (q (w 0x202429781c30a55 0x4dc200824703b2 0x2af420f870482d7 0x20440bd80531036) (w 0x5ac20083e5026e 0x14e1ed87f906a6 0x11e4408817b0881 0x23c07d841500a6)) (q (w 0x424d8d2f0ff2 0x20c441383e50b6a 0x2af42954053890a 0x204202ac1e300aa) (w 0xd42e4805502f6 0x14c61c83e506a6 0x126c3fc808f01f6 0x14e69785b50002))))) (q (q (q (q (w 0x23c1ac882b1ae1 0x1562da80011a5e 0x14e02a80531041 0x20941ce88051831) (w 0xd844568aa30f82 0x158c370852f0a4e 0x100441784fb04d2 0x20c41c686bd1396)) (q (w 0xa8a02ac1371042 0x81c68a834d18ce 0x15641a8d2f00aa 0x127c02a8d711a5d) (w 0x209c07d882b090a 0x14c047835906a6 0x4543e040558262 0xbcc10a81fc8263))) (q (q (w 0x37c4622859505de 0x260c2f48635122a 0x1b2435e80a10be6 0x20c4200838d14fe) (w 0x35c441080450082 0x20ac09b881d0f7e 0x1d3c697810706b2 0x15440c89870936)) (q (w 0x209c04782350f36 0x2320b5c053090a 0x205a0e1c3f7100e 0x15841f141d9826e) (w 0x20bc10983b50b1a 0xe746ea41e39052 0x158c27d86510d56 0x1c9c01a81e30a7e)))) (q (q (q (w 0x29a4185825504ae 0x8d441a81d91036 0x3ec26a849b0e9e 0x20c435f89ab0be6) (w 0x70c27386c90cde 0x4dc0478053130e 0x20946978827090a 0x14e02a881902d6)) (q (w 0x14c1e7813113f5 0x23c07d83531056 0x12c029c16b104a 0x23e0ca8b7e80ab) (w 0x3ee3058a4910d1 0x5c0238c610f5d 0x5ae28585070c7a 0x6a40d685b319c5))) (q (q (w 0x16dc41586b9035e 0x2bf20e1c5090a0e 0x7660d7888f0ae6 0x15143b189950e75) (w 0x6bc0d48c0f02ee 0x13fa0f1c8cd035a 0x70c0ec888f050e 0x26620fecd3d03b3)) (q (w 0x1514415878918e6 0x18bc352815702e2 0x237c0ec8017049e 0xd5c42387f703fa) (w 0x21ec27e835d06b6 0x6bc0d48c0f10fe 0x76647188cd035a 0x2ec171849b0549))))))) (q (q (q (q (q (q (w 0x253c2f785d283fb 0x14342e882cd0fee 0x6bc0d48c0f0a12 0x23aa109c8e3035a) (w 0xe3436189ef0ba6 0x237c0f18213090a 0x29dc44e840102d6 0x16d42d988af11b6)) (q (w 0x142428685070efa 0x6a460781d9119a 0x5ae47181ad035e 0x78e25f85631611) (w 0x20ac2dd810911b5 0x1e22084c01702d6 0x13418183170276 0x29dc45f889d0fee))) (q (q (w 0x16ec45788db0ede 0x237c3be882b0b7a 0x141c084863d0386 0x21fc28585090a1a) (w 0x6b40d781a9181e 0x4260ec88e3119a 0x31a0b5cdbf0fbd 0x2c4c27241a980fa)) (q (w 0x6be03e868e835b 0x32073c10701cd 0x6be03e81af0072 0x2f02073c0e7122d) (w 0x5c0e1c07d067e 0x16cc21541af835e 0x375c35d83f31282 0x42403e8477067e)))) (q (q (q (w 0x1aea0d4c1a9035e 0x6a434881af8b72 0x65429641a980fa 0x6a6407807d0352) (w 0xcb20ecc2c30645 0xb8c6404213849a 0x6a423d80c7067e 0x182c41b40c780fa)) (q (w 0x1f406640fb81f6 0x2cec27240cd818e 0xcfc6d241a98e6e 0x16dc41a421580fa) (w 0xa262db8826849b 0x34ba151c5b71049 0x10cc27d880f179a 0x31e10a80cd018e))) (q (q (w 0x2142161c47b1731 0x1462179c8c901ce 0x854161434d803e 0x12a063c0cd018e) (w 0x16dc02540cd8b7a 0xb0e5ef80c6842b 0x219441b8d8710d1 0xd5e3bc885d10c6)) (q (w 0x14bc2dc85290d75 0x1b3424581750e0a 0x33244b187c90fbe 0xb0c063807d101e) (w 0xfdc161c1c3002e 0x139c4d4847286b7 0x16c0bd803686bb 0xfcc1f88a7d00ae))))) (q (q (q (q (w 0x744161840b001a 0x1f7c0d0819f0d9a 0x1f419f81c306b6 0x201bc0c7016e) (w 0x16ec35d40578b7a 0xcfc02dcdd70f82 0x67e23b803700fa 0x35e52286c501ad)) (q (w 0xdc03e819f0191 0x326066800080fb 0x31c03e80b9006e 0x1f620580d6806f) (w 0x1cbc35083a3138a 0x11f2063c80106ca 0x18441a40cd806e 0x4dc41388251032))) (q (q (w 0x4241af40d78f36 0x70e0848920833f 0x2a120e8c1090731 0x42449d42c38212) (w 0x26084800886b7 0x24221afc1091769 0x4245cd43938212 0xf3e08489388733)) (q (w 0x2d9a1edc1090db5 0x4245ad43e38212 0x5960848164882b 0x2bda20fc1090f15) (w 0x42456044418212 0x11ce084864488bf 0x202a23bc1090fe1 0x42440a44798212)))) (q (q (q (w 0x4e084801288f7 0x213a0d8c1090361 0x4242fa449f8212 0x13f608489fc89ab) (w 0x250227fc1091a4d 0x42465145078212 0xd8e08483628a13 0xe421b6c10906d9)) (q (w 0x42413943918212 0x142e084866884e7 0x22c2003c109000d 0x42422b450d8212) (w 0xbd608482f488af 0x35ba03dc10900f5 0x1e82084cafb006e 0xd7c0844527808e))) (q (q (w 0x15162de886e8a53 0x1b1a2b0c04710d5 0x13a2b8c337066a 0x2202027c337066a) (w 0x27c5c245738b76 0x59c43b41d183a2 0x198a2cac8530f42 0x17260ab85951792)) (q (w 0xcbc0f7831301c1 0x19bc15a86ef065a 0x29ec2b186e50e3a 0x93c3e58339066a) (w 0x172444885bb1112 0x3862de886f10a6 0x14140cf819117e1 0x16f4437846f0af2)))))) (q (q (q (q (q (w 0x15cc442833109ea 0x3863ff80e10b6e 0x22422b9c4f503ad 0x93c07088390d4a) (w 0x2fc22e4c8890ffe 0x15e415c819f03da 0x221423784f51122 0x16dc429824f0b92)) (q (w 0x22241588331069a 0x151407088390ffe 0xae627a8a7281c3 0x32e1bb80cb06bd) (w 0x1c241b1446f8212 0x22141b1c4f50212 0x28b44838a7b10d6 0x224402786b30d2e))) (q (q (w 0x222419c83350666 0x22042de886f0b6e 0xc7c03d45458b76 0x29841af457989ea) (w 0xf0c435872d0212 0x1c7434c86ef120e 0x15e44428a7b0dc6 0x1514439889110a6)) (q (w 0xce419883350666 0x21bc2db88890562 0x3842dd88810b7a 0x12940c840e190ee) (w 0xcc427a83b70f76 0x16521e1c0e1103a 0x71c0ab817502b2 0xc2c53d86e50cde)))) (q (q (q (w 0x20744298339066a 0x2214448888901c2 0x21ac0a188390786 0x220443b80e1103a) (w 0x22420acc86f0b72 0x1b7c19c83c394f6 0xcd443b89070d2a 0x10bc45245458666)) (q (w 0x13d425286628b2b 0x5642a288850b93 0x207443785b91102 0x20720acc88901c2) (w 0x198a2a2c0e10b92 0x1726070881d1742 0x5621e1c3c31109 0xf0a2e4c3e50b92))) (q (q (w 0x1b7c19c85c90a8a 0xcd443b89070d2a 0x7421e1c3331112 0x59c3f984b907ee) (w 0x28ec07889b90f42 0x38440e88531266 0x21ac0ac843310ee 0x197c33141d18786)) (q (w 0x5641e1886b03a2 0x6b20acc0e1103a 0x38620d6c337066a 0xfd2027c04f097e) (w 0xccc43b840104ca 0x1d544448853066a 0x99425f81ac83a3 0x50c43b88910802))))) (q (q (q (q (w 0x56443988530e62 0x38440e82851112 0x12fc12d804e835b 0x21dc44889070802) (w 0x21cc19a83330286 0x38440e888902b2 0x127a027c1ad10de 0x9ac0e087b71846)) (q (w 0x13c10641ad89ea 0x6b4070881d0382 0x38440e804f02b2 0x6b643785b91102) (w 0xc2c085631121 0x1c7432186ef0476 0xcd40fa854f0dca 0xd1c1a183450672))) (q (q (w 0x214c127804f1072 0x1b42001c88901c2 0xecc331819f050e 0x1edc3b98ad902fe) (w 0x1ffc001888509ea 0x21bc2dc8881035a 0x21ac070881d0662 0x207435886628007)) (q (w 0x21da001c00301c2 0x15c43598697120e 0x56443983350666 0x2224001804f1072) (w 0x21bc63e81d0835b 0x13b4078877b12be 0x241c34a89cf095a 0xcdc19a833310ee)))) (q (q (q (w 0x564439804f1072 0x6b43d088890006 0x198a001c0e1103a 0x38440e895f021a) (w 0x5660868a1c809f 0x13c0d6c5b510dd 0x16d4001404f8006 0x384630881c83a3)) (q (w 0x241c5a781c6841b 0x83441c83091112 0x21bc19a833310d6 0x5c42d9888103a2) (w 0x2074429804f0ef6 0xf3c001887701c2 0x30c00185b31102 0x38440e81d110de))) (q (q (w 0x83606183ce809f 0x3da11dc5b31101 0x8ec00140f78612 0x27c1e781ac8477) (w 0xc19b833501ce 0x214c02787a102ce 0x21ba12dc23b10ee 0x8ec00185b5148e)) (q (w 0x20e412d8873076e 0xed416184b284b7 0x1e8412d85608587 0x13c293425b809e) (w 0x4241c989968613 0xcc425a85f7068b 0xcc61db80e1103a 0x21ac198811f0cc5))))))))) (q (q (q (q (q (q (q (q (w 0x96e12d823b0612 0x121458c84bf1121 0x59c19b83350212 0x21dc429804f0f42) (w 0x21ac0d688730476 0x6b6001825b0612 0x14bc1fb87051111 0xddc53b848507e6)) (q (w 0x59c0e8886f0212 0x21dc429804f0f42 0xc0d684fb0476 0x6b602787a10ac2) (w 0x1bbc2a7823d0b09 0x100434a89cb0dbe 0xddc444886b120e 0xcd419985b510de))) (q (q (w 0x22c0e088770672 0x14fc27d86b90a5e 0x1ffc070881d0006 0x25a11ec23b035a) (w 0x2f340848bd71aca 0x241c44440978382 0x21bc04b886b04b7 0xcd4199869b0b6a)) (q (w 0x38440e88770006 0x25e11d81ad0ffe 0x96e19a833304b5 0x222410e84010b09) (w 0xcb4183832f0522 0x20e4049824709fe 0x1f2c4ed89450486 0x214c3d081670686)))) (q (q (q (w 0x19bc11e88850a1e 0x96c4e586ef012e 0x6b43ff823b0382 0x38440e804f10ee) (w 0x2a1c43740938006 0xb340dc85b50fce 0x1e840b380031776 0x70443b8853009e)) (q (w 0x207411d81ad0ffe 0x19bc11e888501c2 0xe049886b012e 0x7444378d651799) (w 0x704049886b0006 0x38440e81ad0ffe 0x10c445240038476 0xc0508ca6809f))) (q (q (w 0x25e2d284788127 0x28e4070c2270f91 0x7d41558868835b 0x8fa0dcc3e50a7e) (w 0x171c0af8a59013e 0xcfc233874b031e 0x1f242ac83230e62 0x44c0788c670d1e)) (q (w 0xc0c142810f022e 0x2fc4c8415f8efe 0x12d45828120831f 0x1a3c5e086ca8243) (w 0x60411541d18fa6 0x305c12581b08303 0x642115c207175a 0x34cc00b423b886e))))) (q (q (q (q (w 0x2562168094847b 0x113a12dc98b0295 0x24ac26b42918016 0x5dc36083828557) (w 0xc26060841c82ef 0x26f40cf850b16d9 0x26f411d847e8663 0xcce215847e8477)) (q (w 0xcc64de850b0662 0x64411d8437064d 0x13d41988bf1137a 0x23f4087800e8477) (w 0x16f4418888d1896 0x213418188b50b6a 0xc511814a864f 0xcd624d87668663))) (q (q (w 0x64a19bc00306d1 0x400a85130fc6 0xce62dc85b30b76 0x291a1a1ccd10a81) (w 0x222c06543479622 0x378404286cc8197 0x4221b4c017160e 0x16342d143938936)) (q (w 0x8c1888b750b4e 0xed409084b911fa 0x2c23f848506be 0x1fc03c88e10fda) (w 0x57408f884d0102 0x1ed408a878f11a6 0x1522090c0030236 0x48445a8d830b6a)))) (q (q (q (w 0x23bc38183388243 0x269c36543118016 0x1fc03c80a51062 0x2d1a19cc11b0f6a) (w 0xfe435e84e30992 0x52c53f890f07fa 0xc443a688a30672 0x1fb402f847f090a)) (q (w 0x20403c80f111c2 0x1ed408a878f02ba 0x48609080030236 0x234a0aecd370a9d) (w 0xd440db41218242 0xce63da831190ca 0x17c4389853d1169 0x219434280f70cb6))) (q (q (w 0x1e407883390ece 0x1e3c08d87b50102 0x47c426826f022a 0xadc12d40f79062) (w 0x16dc2a48d3701ba 0x1e3c42687b501e2 0x2194342811f06a2 0x372137c1150236)) (q (w 0x3c42a48d37126a 0x21343da807f00f2 0x46c432811f0f1e 0x5c1378831022a) (w 0x48419a847e81bb 0x20403c85b5116a 0x8d452b40dd81ba 0x9be03f80790243)))))) (q (q (q (q (q (w 0x18b43a083b71b35 0x1424101824104c2 0xb1c16582a903b6 0x90413780168483) (w 0x1e425287030b46 0x46c3da808100fe 0x9061b288ef0b66 0x1e1a137c68510c9)) (q (w 0x1d9c2de88b50936 0x269c07b88310622 0x1fc03c80f101ba 0x45412087b5023e) (w 0x34dc00b40dd8236 0x14e418586a913b2 0x169c0cf88fd06e6 0x13d41dd84b908c6))) (q (q (w 0x29ac25b84b30b46 0x2c21c8287094a 0x3de432884d01ba 0x22d421a827707c5) (w 0x20c407b85b50483 0x14341dd40f781ba 0x1ec2f68a6b09ea 0x16dc45a843904ef)) (q (w 0x37407b82b10b7a 0xd946b4847681ef 0x5a154c0dd1b06 0x1c444ec871d02ba) (w 0xe742ec83730a72 0x12dc61884b90732 0x169c275800b0d26 0xaa425284f511ea)))) (q (q (q (w 0xa1c2d188fd0616 0x213443280dd0872 0xcac0e7865682bb 0xb2e33785f3065a) (w 0x16f445a80070d25 0xaa4005815d1062 0x16d412088308623 0x2ff418882418b6e)) (q (w 0x51415480dd01ee 0xaa406e824081ef 0xc4603a87148483 0x22d445b8a6b0a19) (w 0x13d418888310b7a 0x9042ee84390ab2 0xc4615480dd0016 0x16f4082857d1169))) (q (q (w 0x1ab4143885e866b 0x213421c83351062 0x90418880f70f6a 0x362c0ae826e81ef) (w 0x90407b81570622 0x16f413b88b481ef 0x90421c80f71062 0x37606e82a90622)) (q (w 0x15f207bc5bd1169 0x2e5a0aec5b70936 0x90655c807f0162 0x904418815d1169) (w 0x9be2de883082bb 0xcd20aec24102ba 0x70439142418b6e 0xaa605f823a84ef))))) (q (q (q (q (w 0xc464a88d5b09c5 0xce625f897b0879 0xc421ddc1571859 0xcd21e1c8d30bf2) (w 0x16f42db88b50776 0xcd40ac8830866b 0xc4459e84ec866b 0x1e3c46288d30786)) (q (w 0x5a458786b512ee 0x1d9c05e886506a2 0x1e3c07e82e902ba 0x3f606e88c5066a) (w 0x20c44698d5b0481 0x3f60ae833501fa 0x57607e8c331099 0x46405e85b50259))) (q (q (w 0x57445a80fd109a 0x3f60ae88b504de 0x576426825f0b1d 0x5a60598287172d) (w 0x243c35e82eb11f9 0x22d42fc828f0483 0x59c0b487670d62 0x1ed406e88c510ca)) (q (w 0x20c2147c8d301fa 0x11fa07bc28f01ee 0xf042554311816a 0x2e1430b869f139e) (w 0x123c25f814b163e 0x1d9c47e8161091a 0x121423f809f016a 0x1ed446288e100be)))) (q (q (q (w 0x10dc23388d301fa 0x52a19ac0dd01ee 0x5860b080a50482 0x5843b3849b0621) (w 0x20c407b8437066a 0x1ed406e88c5051e 0x27a207bc8d301fa 0xc2f541618006)) (q (w 0xa3e00186768483 0x1f5a19ac0030cf5 0xc33e43518006 0xf0600186248777) (w 0x178a1e7c0030bbd 0xc14f43e38006 0xfce00184f6853f 0x13421fac0031745))) (q (q (w 0xc532441d8006 0x113e0018812885b 0x151a194c0030651 0xc68644638006) (w 0x12ae001862e88ef 0x15ba011c0030045 0xc08144ad8006 0x6d600181b48207)) (q (w 0x1242076c00301d9 0xc21144918006 0x12600180488847 0x8621e5c0030795) (w 0xc11042198006 0xe00182e48443 0xc0409a822300ed 0xcac07882cd05fa))))))) (q (q (q (q (q (q (w 0x1c344328327075e 0x360c2de8831050a 0x12fc25082e9116a 0xbac35f86c90cde) (w 0x37840a6407791fa 0xcc416987b50ece 0xcac12485bf056e 0xcb410d89e50426)) (q (w 0x119c00b87ed11c2 0x143c1818865029b 0x88e38e83868427 0x228c065c0cb0211) (w 0x5346258c670446 0x13d447a821310ca 0x53627584bf0a1e 0x5341b28dad0329))) (q (q (w 0x53428286cc829b 0x1af4364861f0cde 0x23f417586bf1356 0x124c1ad407780ee) (w 0x22d40a6c10906ee 0x1dc03a88310b7a 0x84e03b807506ca 0xcac2b581cf04b1)) (q (w 0x279418185db065a 0x1ed443282ff0076 0x3c42de88b5013a 0xd9418f88f5188a) (w 0x1d441882131146 0x260c4d58077046a 0x1b2435e86bf0cde 0x238447e84bf05d6)))) (q (q (q (w 0x1ed203bc88b0fda 0x21940b380ef152e 0xe120e7c07702ae 0x23f42d384bf1422) (w 0x20c457f82d30b46 0x84e3b38d4110ca 0x1b32111c6cb0285 0x20fa124cd7d086e)) (q (w 0x1d411e415f82be 0x374366425986ca 0xd94630825885cb 0xc9e0a1836484b3) (w 0x424193435b87ca 0x31043da432787ca 0x21940778d4102ce 0xc0c09d40ef91a6))) (q (q (w 0x11344ce85d90f1e 0x1c4461583fd0922 0x129c35989830d2e 0x92447e80cf097e) (w 0x219423388e100ee 0xefc1b080ef11a6 0x23d41d2888b033e 0xc9c451837b0476)) (q (w 0x120423f84190856 0x962067c2e5118a 0x120419380cf06ea 0x33c2428076819f) (w 0x3bc46982e5118a 0x966065835a819f 0x33c1248c970425 0xb9446288d300ee))))) (q (q (q (q (w 0x1b3203bc09d01de 0x1de0678077016a 0x1dc24281cf11a5 0x228a03bc2e5118a) (w 0x1de03b825906d2 0x1dc03a80c30479 0xd3203bc0cf04b2 0x10446e040cf8562)) (q (w 0xb6016800081df 0x73e08486fd150d 0x213442886371095 0x18ac3934213906e) (w 0x20bc40d8819106a 0x171441342499062 0x20bc40c8775106a 0x209c1c1872684b3))) (q (q (w 0x1ec21043279062 0x6341cb434d9a5e 0x12ca0c6cb05032a 0x59c434435b8866) (w 0x2894111436991ae 0xe1608c89908707 0xe0c3dc4387907e 0x8141c78229070e)) (q (w 0xa1411282c68707 0x85c02e8990870f 0x1761118285058e 0x2e74464852108a9) (w 0x1a1c4d388b90392 0x199404f80a71306 0xc0c078832b047e 0x8041c182fb107e)))) (q (q (q (w 0xb8c17087f70ed6 0xf9402e82cd05ba 0x50c1118869050a 0x1ee41c2812c80bb) (w 0x2f44c840a780ba 0x17602e87b9014e 0x2dc3b5817511ad 0xda43dc8869025a)) (q (w 0x5c446b40a780ba 0x1ee4053810f0f26 0x176434805d06d2 0xa62053c3350db1) (w 0xac17741718b4e 0x2944431402b85da 0x85e0588a8e8393 0x1e72111c4f50f05))) (q (q (w 0xeba0b3c83702ce 0x16b42d1429984ce 0x64219ac43105db 0x2b1410743699046) (w 0x6542db881f0116 0xe0e0c8833d0676 0x22c10787cd0411 0xcec0ca838306d2)) (q (w 0x323a104c191067a 0x11c2a1420f8b6a 0xcec0458017067a 0xcf45234369832a) (w 0x83c1b4868e8707 0x83e0c882090422 0x14b410081df0a11 0x77e19d8bc319e2)))))) (q (q (q (q (q (w 0x15621b4c5631549 0x6540ef85b704fe 0x1f041048191067e 0x170c07941df841e) (w 0x16cc19f85b90b3e 0x77c35d819501e7 0xe2c10e41df8322 0xcb4197838d052e)) (q (w 0x1ec2104c6650d7a 0x83e00b85b31392 0x160a10ec2a11775 0x1a6c37c8c2b036a) (w 0x34c48b8318836b 0x187c196832f05aa 0x52a0dac1b50cde 0x14dc08085850c2a))) (q (q (w 0x65c0cc80930482 0x198436b836f036a 0x88407683c10ce2 0x123425f84c1097a) (w 0x1140208401091e 0x13944c2839e832f 0x21c03886188333 0x104049814a80e3)) (q (w 0x6d61308016810f 0xa5e42d8107106d 0x5a057c3e3015d 0x12fc3ed42a199e6) (w 0x168a18ccc2d1322 0x1f7a140c2810b5e 0x309c0a8436f985a 0x28dc5c0438585d2)))) (q (q (q (w 0xe5e27a8bae871f 0x210a1cfcdbd119d 0x78427f416782ce 0xfc2121c243048a) (w 0x25bc09943af8a0e 0x55c1b743bf82ae 0x99406c43bf877e 0x3661df8b5f0172)) (q (w 0x129a132c24f0d49 0x1a544e784e90c06 0x104a1dfcc2b074a 0x126c14e43e386b2) (w 0x3640b543fd81b2 0xf5c604813e8823 0x1bfc2668051033e 0xff404880b502ae))) (q (q (w 0xa440b18139053a 0x14606c816b01b2 0x146028835507c5 0x125405d801f026d) (w 0x70c084850702ce 0x58c148829d081e 0xe7c2d9805101b2 0x58c20781c30212)) (q (w 0x3640288291053a 0xbb621582ec80a3 0x4f4153815b00b1 0x55c23f80e90102) (w 0x126c04880b500a2 0x13cc005819f006a 0x14424c84cc80a3 0x3640b18091016a))))) (q (q (q (q (w 0xa92028c0d90272 0x16605d82e30a46 0x36414e80510821 0x26418d813c80a3) (w 0x3661b8819e8133 0xcc18e84db02d5 0x4e414e805102ae 0x784009403382c6)) (q (w 0x4fc004801b0b36 0x44c05a80910132 0xa74028815702d6 0xcc14881630272) (w 0x2413e80948027 0x244266801b033e 0x70c22b8113016a 0xcc009803502d6))) (q (q (w 0xa7409c81630522 0x53a009c05102ae 0x4cc05c838501de 0x6e028801302ae) (w 0x14741b781750b55 0x144009801b1882 0xe3c603401382ae 0x36cc5e8801e8037)) (q (w 0xce0ca87c50f82 0x2f2c366831903f5 0xcc3e98153153a 0x30b46bb87c10b56) (w 0x1f141f6801702f6 0x4c616836f0f82 0xce54c8d7702f6 0xd624084150905)))) (q (q (q (w 0x14621a80bf08fd 0x1e3204ac045089d 0x26625c84cf0d26 0x5a09ec5b708b9) (w 0x305c00b413f8402 0x4be0978016829f 0x5a0adc3070659 0xc7423c41758456)) (q (w 0xc7c00b4097812e 0x78614d801682f7 0x8060a28d11001d 0x1c12115c125002d) (w 0xb3419442a78a5e 0x2eec10e82428633 0x247445d421d8382 0xc7c52988d6863f))) (q (q (w 0x230c690894886df 0x20bc1e28830870b 0xe3e41088190eea 0x5a1cfc5bd1551) (w 0x27c10e43c589b2 0x210c599884a87c7 0x103e04f84d887fb 0x262437d81ff0b31)) (q (w 0xc2c20789170c2e 0x8ec00041ff820e 0x64a056c09f015a 0x15a207ccbb0686) (w 0x105609b84118026 0x8721f1c3e314fd 0x42400044319aca 0x115610e8016889b)))))))) (q (q (q (q (q (q (q (w 0x8242c24457808e 0x108c33a42098802 0xc1c182820915ce 0x12f44f78665038e) (w 0x2e1453f861b121e 0x41c158850f122e 0x14d4382445d8802 0x132c27244798812)) (q (w 0x10d43e043f987f2 0xb0e16184728907 0x19940ad86ef0411 0x10bc2a4822282b7) (w 0xfba104c4f50d02 0x22c00b43ef86e6 0x7041a18c808933 0x12d61d6814a8687))) (q (q (w 0x144a25bc26d002d 0x1fb2260c193032a 0x179a0c3c187057e 0x13260838103117a) (w 0x37c20bbc25702ed 0x260c4d585990256 0xc2c33286670caa 0x7ce0f9832a8257)) (q (w 0x127a195c27b16c9 0x1a8a266c261152a 0x1932213c4270482 0xe3420b84850972) (w 0x94c12a800489a3 0x16645de8cf50526 0x185c48789890cca 0xc2c37d891704b6)))) (q (q (q (w 0x2e843e24005820e 0xd424a80d889af 0x70c520819e806b 0x1256186866681b3) (w 0xb2413d81bb07b5 0x2b8453a43db858e 0x1ae226dc4bf00c2 0x9c403844318862)) (q (w 0xf3c0438ae7084a 0x12f411083bb0006 0x1040228199032e 0x1b2a038c48f091a) (w 0x23f4426808783fe 0x4ac0e341978802 0x20f445385cf0616 0x111c0cb81999146))) (q (q (w 0x22ec04388d6832f 0x1612212c8431132 0x954197448d92da 0x10c4297848c89db) (w 0x139436189ef0d96 0x2104428884d097e 0x231404388fc891b 0x1c402c876a810f)) (q (w 0x23a43fa83e3090a 0x41c233850f03fe 0x170426c40718d96 0x1643ae80ed012a) (w 0x1b2c24288bd0fb2 0x243c4bb892507f2 0xc2c0e386650cda 0x123404380711192))))) (q (q (q (q (w 0x1c60cc889680b3 0x65c0388059130d 0x16dc0464059884a 0x21e2db881880e3) (w 0x1af423f898316b9 0x4272809f00aa 0x344425f80610b6e 0x21c12682a3020e)) (q (w 0x16602c828900e2 0x8f2038c6411079 0x21e0a288fd03fe 0x229c1858495038d) (w 0x111c03880870802 0x5c29786b8812b 0x2b9c65984f5164e 0x26ac31989e51096))) (q (q (w 0x1afc278866f0e3a 0x139433c86c90d7a 0x12fc00786290cea 0x1f0c428883d109a) (w 0xac42878145108a 0x23a42478220832f 0x18453f8b850ed6 0x115c083809f0176)) (q (w 0x119c158850f0b7e 0x7fc311891a8177 0x11b41f186ca8333 0x1fd405d845d0002) (w 0x41c0cc88a711d2 0xa2043c197010e 0xf041c0838b166a 0x40c0a540298cfe)))) (q (q (q (w 0x1224236804506a2 0xfe426380290c52 0x27bc4bb892509ca 0x19ac336890f1396) (w 0x231418581c70cca 0x1f6445e88971192 0x109404a80871082 0xa602c850f0562)) (q (w 0xadc54486af0879 0x23f41d6891707ce 0x10f2043c1070802 0x2b415b8d5d12fe) (w 0xc2c08383ad122e 0x1c404385cf114e 0x13b2043c08d088e 0x15ec10d409585a2))) (q (q (w 0x10b41e786d9033a 0x2e1205dc10113ca 0x11405d83fd015a 0x27bc4d58041012a) (w 0x1b0c35f866f1306 0x12fc27286c90d7a 0x214441e884d1032 0x25628788450f86)) (q (w 0x1fa4000823b105d 0x27c1858d11097e 0x35c41a88211062 0x18205dc107028a) (w 0x264206bc339056e 0x40e27a8449086e 0x14841798b5707d5 0x186c24286970206)))))) (q (q (q (q (q (w 0x35c083891714fe 0x10641b083be8207 0x1dac24d847f0902 0x27c05680a511f2) (w 0x269406b81450206 0x2ec06b88a701ae 0x156204ac087012a 0x8ec3ed8b81086e)) (q (w 0x385205dc87509ea 0x132206bc4e512d6 0x40e21e82cf008a 0x114614844f0775) (w 0x65e081866b13de 0x65c364866f0205 0x35c26584c7096a 0x158c3b8825504a6))) (q (q (w 0x22f43ec80bb1186 0x2ee420830b118a 0xadc15d818b12cd 0x2b446185630ee2) (w 0xc2c46288250176 0x225c4648c011082 0xa402c8087012a 0x235c0e6882680b3)) (q (w 0x16442188bb063e 0xb7417340298052 0x21e04f893080b3 0xdea04ac0c10ab9) (w 0xc240849106fe 0x35e2d988f28177 0x100420b808700c1 0xc2c25f8d69010f)))) (q (q (q (w 0x1f3c230810701ae 0x245c39f84e881af 0x35a081c90f1306 0x35e01485870052) (w 0xf7c04a883b1b49 0x222c6d24197828a 0x224c6d241998802 0xc3435f84e4839b)) (q (w 0x6640e6830b097e 0x21b46d24199812a 0x355a0ccc0950332 0x6640e6c0011a22) (w 0x65e06b8029032e 0xda4272851101bd 0x1c44258851097e 0x37e424883d109a))) (q (q (w 0x186c20c8697162d 0x2ea0ccc91705e6 0xe342428199013e 0x23a423381030d7a) (w 0x12f402080450fea 0x23f420084430976 0x335205dc8f90a42 0x51447a861d1c06)) (q (w 0xc2c25f8087020e 0x21e06f81070176 0x245c2cc82931bf9 0x19bc30f85f3087a) (w 0x35438d825504a6 0x173c1858d17147e 0x2284451889b114e 0x73406f82b1010e))))) (q (q (q (q (w 0x35c014819701be 0x98454a81b0810f 0xb404a87da8177 0x35c0438841028a) (w 0xb741ed40878052 0x5c1308a9519ba 0x24fc002809f17ea 0x14fc46985b311ae)) (q (w 0x233c42182b1028a 0x22ec44c88cb0052 0x9543744005810e 0x7c44c486730b32) (w 0x96c0738617059a 0xc2c15889170df6 0x13a4034842681af 0x2c3c02086b5008a))) (q (q (w 0x1fa426180d7013e 0x232c3ee88d70616 0x334c45d889908ce 0x234431888d300c6) (w 0x210c467831f000a 0x34ba002c029010e 0x389a043c0050052 0x271418584bf061a)) (q (w 0x1a8428c871706ca 0x20040028029010e 0xd7a002c029000a 0x3040ef4087876a) (w 0x35e00b821d13b6 0x37e4c381451966 0x1edc00b81250bc9 0x9b427a8ad9196a)))) (q (q (q (w 0x37e0a280df1c0a 0x704073c5cb081d 0x1b2a081c047002e 0x266a081c1030862) (w 0x40c1a0833d1646 0x9b43654103800a 0x2c12081c9870206 0x376a043c9b7010e)) (q (w 0x12e41cc85d90b1a 0xb0c5fd412590da 0x1024382419781e2 0xc2ec801708ee) (w 0x9c410e8241015e 0x9c04f80110b1a 0x65c178814b05de 0x14bc29c8b8d024a))) (q (q (w 0x1f4444d82b1028a 0x199432a890f08ce 0x19ac4f786671356 0xe453830b038e) (w 0x169c29582c10ba1 0x176424b83751766 0x9e45384b9024a 0xc01380871b49)) (q (w 0x199433386551356 0x514453830b038e 0xf2a001c86d1146 0x2cd430684c70b52) (w 0x27bc2978d5d0bae 0x199c33586b91356 0x12ac2b181c7002e 0x13ec45088a70616))))))) (w 0x1f44451889b0006 0x37c0028103130e 0xd5424b847a8007 0x2786a6))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753174),(1,4685746705961524082983595629871135),(2,8043708259919546548255),(3,69823620530031943375626354),(4,98967590600851),(6,9799073808),(7,5829734127279257632800),(9,1761313),(10,986406528108871734),(11,1425454),(12,279803768576604373966018437152),(13,8080516170884261822615),(15,15435522103),(17,309515236545769524621889232925),(18,96718677764131256539545629),(19,1040451924875878514),(20,69823509791004754385829919),(21,1414163272303001611),(22,8486484176283508367392),(23,1040438178900009006),(24,9003069578142340046962),(25,118208171581585),(26,64987400675173820775186546),(27,14161666199),(36,23575750736072334194589702),(37,12215115830),(38,571966081251154743316013768764),(39,124259109331058),(40,986407080079646867),(41,977381185301667894),(42,119309226369078),(43,1753143),(44,118209782390931),(45,7969961827574885040274),(46,102816619135090),(48,309514329630138465305336471574),(49,1753191),(50,100066296848438),(51,3691708065215589379378009461702673),(53,11806749441829015871520),(54,309519165923793816569373777949),(56,927843784329928762),(58,102816619552880),(59,118210050277488),(61,8338914727845095194738),(62,309519165923789312967666040849),(65,1058472368820109487),(66,7932942212246935855218),(67,71032509456158425131442323),(68,100617260703894),(69,1040455772025577647),(70,927841585306673206),(71,1040449175492542610),(73,15089589791725851959306),(74,8486470661088258187378),(75,68613440133636077340803186),(76,579422132498087639903411904605),(77,932345739924988055),(78,118210050777247),(83,1625854446699905096),(84,963870386419859479),(86,8671010108833265868823),(93,1058446529827037329),(99,70730646931614497103020064),(100,14362787999),(101,127008023109744),(102,972895730905170071),(103,15436562487),(104,842273746773524627),(106,37782916774043986778521632),(107,127008022913070),(108,64987585156130857062441110),(109,544759813907128943194756235378),(110,14698045552),(111,8523323605843913949215),(112,824246153520488512),(113,118208171491382),(114,55616380669045303061651592),(115,576949880931244423684887462003),(117,69521130730622216419066004),(118,15052993577442018426905),(119,102814739865633),(121,15168200807),(122,1277980),(123,80821755969562),(124,69823399137573463825858662),(125,12483526717),(126,10671513712),(130,977368534273679392),(132,127008090284239),(133,856720401243413320762238025787),(144,1035928531555762223),(147,113259361861663),(148,8560329705974331457736),(149,6510963002542203947807878729392159),(150,842273745968218226),(151,127006881947694),(152,986388384489627702),(153,10470228001),(154,102816686727334),(155,12214255649),(156,10604478497),(157,873801694353530994),(158,8375808215992245674039),(159,102815948431406),(160,8523364149785433104498),(161,102816619053134),(163,115461271756914),(166,15503909071),(167,102815948292142),(172,100615985537171),(173,68457533947777467473525530541443792928),(174,539798076791228337436114542617),(175,842273747042017394),(176,264949393471234821048244518918),(177,10604380193),(178,121510599155912),(179,102265185058849),(180,100615582802034),(181,10604396577),(182,10470162465),(183,113256207884352),(184,124252666609747),(185,100614978142241),(186,129205166882862),(187,4169401060404111015953),(189,1058472918575366190),(191,1058470170803470504),(192,62871669603197303815020680),(195,1360122824748253219),(197,62126769446955),(198,1058466873409659082),(199,118208171532412),(200,13020520594),(201,13020586130),(202,1859730),(206,14905419600110310195234),(207,116561924391106),(208,13020536978),(209,13020602514),(212,12987489691780497276944),(214,7600882804521855090735),(215,15436234839),(216,98967791960232),(218,129204227285038),(219,2398346975798534291481),(220,47152054978073312753049647),(225,977399330331181209),(226,126455515504777),(227,96722588789153246367678496),(228,1053944571681431595),(229,411078048925822023393198867443441444667426),(231,69823509831548701609443443),(232,113262718075026),(233,896306371543924372040243961903),(234,13577312604387052888081),(235,129207784661199),(236,559614792110191595643278082162),(238,11408908334),(239,1400978),(240,8633859933102091493408),(241,2535581007247682051848164851703840),(242,127005874454574),(243,981870484969185307),(244,11806681881237535555616),(245,7416487435123968778406),(249,37783211994006760236449824),(253,279803768724178326555627741209),(254,1044953323332116595),(256,4612122917624860639263),(260,71032915284526946693070962),(261,100617461899411),(262,1040449725315604639),(263,6752301051381249589278),(264,842273747109036146),(265,70729023050615381633130528),(266,12215115891),(267,87421443268753),(268,3166841946426044148029137236295895989476368410),(271,1040434330542088306),(273,71032915243979706371031154),(274,846779546565009522),(275,824246153520504977),(277,1040433780786307118),(278,1058472918306521134),(279,118761685827751),(280,37782879876059936313393181),(281,1032495794575179479080858001434),(284,1049465171444301974),(285,1058472920454709362),(287,19647258430245742634549270),(288,1841990940500246534),(289,101716906598566),(292,70729023455985529061294112),(293,102816485294234),(300,579412160151487515409336680479),(303,981886980864598043),(304,129204361732241),(305,1695939),(306,37783101309038718284652591),(308,127008761045161),(309,1058472917770510450),(310,1053969318881452207),(311,12214730839),(313,8080642278270897930354),(314,11289920815357093109778),(315,8523220017003560591474),(316,100065759387672),(317,100617462112370),(319,102816485367922),(320,115460868825202),(321,129207784415402),(322,102816619585650),(323,100617327632498),(325,837769598330101906),(326,6936818044912748806259),(327,1787984033285242952),(328,13087522849),(331,981886977643372571),(332,1032479775902142136430881038362),(333,8633733805371940003872),(334,10604445729),(335,7707625168855826912316079257256008),(336,113261375897696),(338,70125667499463421895819379),(339,576914214040456032428866527264),(340,8671010164365583343730),(341,65893320069440622446247966),(342,15827815375332908326944),(343,9002857884217955819673),(346,130868618297737561342558240),(348,71032915284523648158122098),(351,11142342363015744405542),(357,71946777714161043026866710741162213408),(364,4685796232327918672648607372558450),(370,1794160),(373,12987070831177367224352),(374,118211795632242),(378,7933054828629255012497),(383,873801694353506418),(388,8523382168583600005267),(390,1032479775902164654429017956383),(391,1053929182612791326),(392,972895731106128019),(396,251827895190904785020087485457190065922082),(399,981886979790856219),(401,8338910223695174844530),(402,7362824205291480153206371719323709),(403,12987327562194717425696),(404,155186539809358292502740654338078587346978),(405,824258247879999602),(408,1002817873374779577945752330262),(409,972895731307430002),(410,117109934940274),(411,2028456387322359838346022978994186),(412,309514329630138468605683499040),(417,69822624257216132188332147),(418,8523391175782854901954),(419,8634116677871190270150),(420,128657223237738),(421,7708172341677700124820318760296474),(422,1035952173807517878),(427,8633913981794037268512),(429,990912328974418034),(430,240186967199498103152342990870),(431,119311441690818),(433,1058472920455176306),(434,15436529776),(435,309514329630174497402702397472),(437,106390084321065885076414496),(438,8523382166934332653713),(439,4422025836307296327102214801981471),(444,117661570236615),(446,981870487116668955),(449,127008023109827),(450,579421828753873606565806997535),(451,846779546632380530),(454,12987016787981637378080),(455,4746593934772442385430269997269024),(456,1058466322848432282),(457,127008023109785),(458,1049459124130234482),(459,71032952232041246404968562),(460,995415927595483293),(461,12765583798203610259485),(463,927841588460838943),(464,69520134538887693346340978),(465,126456052187152),(467,129206509478033),(468,972895729294139506),(469,7343049349592778218679346689310730),(471,954876934013599889),(476,8670987648019868516524),(477,1837523629186318408),(478,1053968771273375951),(481,12987489730268505505904),(482,4685689749835030899639020742246426),(483,1058460275534569670),(484,1630361895557537869),(486,15200626076826045120544),(488,1098997070763810930),(489,128655344058414),(490,14362239040),(492,279803768724232379098615513114),(493,6789226074075735179378),(494,126458199785502),(495,8486484176285388226592),(496,73753035258635561605455986),(500,15435751488),(502,788217349924118560),(503,1040445326933696657),(505,4317051569790144544820),(506,55497419007053436558229603100800909382),(508,12987070831176561827872),(513,113259362132049),(514,13577312604387119996975),(520,450593),(522,1490977),(523,12987016787981905813536),(525,96720928442581621129281584),(526,247617025508246573941046968348),(527,986406526230118514),(528,15436791990),(529,15052993577442018517068),(532,12986944724889504055321),(533,118211795902578),(534,14942272545964605792262),(535,120410819158130),(536,1044962121572868271),(537,120410953375858),(539,118211661160562),(540,120410684416114),(541,981902380739747986),(542,11806479192865622130720),(543,69521278376644494559953011),(544,65893098771575330949005467),(546,6752224486338085789729),(547,981897974974726225),(550,127008090218582),(551,15089702383366206349318),(553,34155991763780352531103776),(554,127005875159086),(556,279807093454649707523289243680),(557,1040455770481967273),(559,98967590625448),(560,126456320385082),(561,14942425704640249831496),(562,73752592536779443454320793),(567,127008023109826),(568,102815948218414),(569,986399382491603098),(570,130870832168244530724995101),(571,15053106169082507141192),(572,279803768576577352367650185248),(573,69823546729544850863652978),(577,986406530055585846),(579,65894058065304357106352144),(588,1040455772025577518),(591,8043744285425212391538),(594,1017933924591100018),(597,2535581007247792759326507889188896),(598,1823983689890258962),(599,8634062628076712738963),(603,1053969318881452078),(608,986406528914440306),(614,581897712817328447739898503282),(616,7139950463209515640249242152984608),(618,68312352552529565769334898),(619,69521315270132644395278394),(621,512544958775088601273431482390),(623,86441553675610017862246425),(624,968376736504078400),(631,91267048939569),(632,194621209362531),(634,129208120270962),(636,15436898419),(637,15705333875),(638,8080516178031825715357),(639,98967926169768),(642,1017931725836279922),(643,954878033860771985),(644,98967590600871),(649,1017933926738837618),(650,11812552750),(652,126456320933946),(660,1040449725315776706),(667,1621353597059530792),(676,1058472916428152946),(680,4612122915974116933661),(681,34156139337730741036646417),(683,120407194820672),(684,124258908258418),(685,8670987641972487217325),(691,114856586867443558987186241),(692,927827290380312637),(697,1058472920723611762),(698,96718677547955176427749399),(699,15906472108),(700,71032915284528045936205938),(702,972895727683526770),(703,16376160370),(713,86871082672158),(714,124259512524914),(715,134705409843314),(716,94905288935630121780789279),(718,15704367200),(719,134155586912370),(720,134155586650226),(721,134154512908402),(726,16443416690),(727,16443154546),(728,309520072249192106574746091552),(739,100615381467222),(743,981897974974750798),(745,111225787599529898595065903),(746,37782473903561930608689177),(750,106665178718322),(752,126458200187082),(758,986406529451376754),(761,3547451),(765,71032952232058840738758770),(766,1441237650182111264),(767,113254932553775),(768,127005875372078),(769,119857371389982),(770,100615582834718),(771,85770296361021),(772,13825605713),(774,111229809408576032768532528),(775,3416349),(776,8671010163818981802098),(777,6715317473095985897526),(784,792720405232156705),(787,12987192428367373336655),(789,309519165923712737481087778833),(792,15435980896),(793,109412398870107956041179215),(795,309519165923766780676683456544),(796,19647258394225192691089440),(799,3481903),(801,3547439),(803,37782916774041237999403034),(804,1058448728716075162),(806,8117553799512282644594),(807,3383607),(809,1017928977057505394),(810,3383611),(814,747786514412194790885234630746),(815,8634044614227690414194),(823,3547457),(826,1837531326975754294),(833,8043618185727237677083),(835,842273746773524594),(836,986399381619105906),(837,115461003321458),(839,10604396574),(841,990912325082046578),(848,126458468417626),(850,37782879758955350617096239),(851,1058473471284658290),(852,37783211921946417352228890),(853,127008761389254),(854,828762947421626482),(856,118209782112370),(861,15436234854),(866,3023201),(869,11677589535),(870,1196144),(873,111226488629847895086465071),(874,1035913683047817277),(878,113262785183791),(879,3416427),(880,34156139369260888915304480),(883,1445706064028385354),(885,8670987641972487307438),(886,986407080079966322),(889,777500097263769101223275757627),(890,569508637291333108608163766304),(896,15704670314),(897,15705358563),(899,11585118278274758623261),(901,37783211994004011390222362),(902,8338910223695779127410),(905,10551929453568162258970),(907,126457663111246),(910,3383659),(911,981902930159935603),(913,824250001945419890),(919,128658296979562),(921,6863017558368448749683),(922,69520097640890996886749299),(929,6863013045421294633075),(931,1058472919716937842),(934,1040449725315375251),(939,124257364779122),(941,8338914712451663413302),(948,1098981675721973874),(952,34156139261156903793066016),(953,127008761307337),(959,846779546565165170),(960,842274297670320242),(961,8338874179505261527154),(963,986407080079573106),(968,1017916332539568242),(971,8670956105778502721650),(972,1017933924859535474),(987,124257096343666),(989,1058472919582457970),(990,15436791923),(992,12215009334),(994,12483444794),(996,1196096),(999,126457662562382),(1001,13825622094),(1002,15435980864),(1005,14630928474),(1007,1196128),(1008,927828391167139870),(1013,2974049),(1015,123617277192009961460531234),(1021,124255217016946),(1022,990912328974811250),(1024,15436529760),(1025,7158183480145871085682),(1027,8523382168583667310797),(1030,37782326473739374294351901),(1031,14161338519),(1032,927841589400092719),(1041,107214867447922),(1049,8633950027639795433586),(1055,842273747041992818),(1071,115461137514610),(1075,1058472920119394418),(1086,1058473471284396146),(1108,126458468679770),(1109,824254949747744864),(1113,118208171532384),(1115,8634062633025789968498),(1154,9664077871),(1159,3383583),(1165,309514329630138468605683433504),(1169,3383599),(1170,12986944725439260139551),(1171,8486484160886587252763),(1172,2892063),(1187,11812519982),(1188,29319845736439718850330655),(1191,11806425149669892284448),(1195,10738720915),(1199,118209782210714),(1201,124806851977367),(1207,118208238706841),(1208,309520072839559989372977274906),(1209,86871083188271),(1210,3691638735738239548982752413351968),(1211,3514721),(1216,86322065391674),(1217,3383643),(1219,1753203),(1220,3416379),(1224,1196156),(1225,837756952402681914),(1226,118208171548817),(1229,14765744323),(1231,963870386419884183),(1232,14362787904),(1233,117659959279646),(1234,14362787964),(1237,3416445),(1242,120409073901718),(1243,986407080079843475),(1244,986406528176349339),(1245,102815008776282),(1246,14430003350),(1249,12214599767),(1250,15436529788),(1252,127005875372207),(1253,3383631),(1265,15503745190),(1271,3481969),(1272,14631010397),(1273,34156139382775536758947882),(1274,968361341596418201),(1275,2974017),(1276,14020088505352482938909),(1279,79173159084063),(1282,120409073909919),(1292,120407194820704),(1294,100615985512595),(1299,986406529451647123),(1300,86871083057199),(1303,12685009069),(1304,11745444009),(1305,927841589400363055),(1309,1058466323049865370),(1310,79169199677487),(1311,14020088508102268911676),(1314,13577366650333239574576),(1318,120407194779795),(1321,37781330205425513064038426),(1327,29319845722916825407553568),(1333,120410617782426),(1336,124807925784691),(1337,8670987648569691291822),(1341,13356005721448725102666),(1343,29319698112917294823981078),(1345,134155989614649),(1355,102815075917981),(1356,102815008792721),(1357,1035941176207073311),(1359,120407194837137),(1363,126455716888743),(1365,309519165923766788373600247825),(1367,96718234826095207838384153),(1369,116010826260627),(1378,1058470170803519662),(1380,15680295474736128606282),(1384,1562802403186180128),(1385,111225344855148633803726895),(1386,8486331036855090659496),(1388,127008761110697),(1395,123616834470152191827386402),(1402,100616052662425),(1404,10671538203),(1407,65289927304997659861041304),(1408,12214255646),(1412,279807093454708262015361998880),(1415,1059731987518848873676346228762),(1418,1878069771875614780),(1422,4612208486017445355549),(1424,8670987648019868508330),(1435,4612203982417885093917),(1436,128105386918038),(1450,14020088509751939129436),(1452,986403780672282771),(1455,10671538209),(1456,127008761372873),(1460,121509928083658),(1463,12987070831177098764368),(1465,8633859946850014077069),(1469,19647258443765338347929626),(1470,19647221500734295821754394),(1471,1040455773099507878),(1472,13020586135),(1474,29319845686869884500394006),(1483,100617260572822),(1486,1035946125889749142),(1488,8486488680436113793171),(1492,37782916796570231252451357),(1502,11806479192865622065184),(1505,1040455772025569454),(1509,118208171532312),(1517,113259362123823),(1518,1058470169796755610),(1519,100615985487958),(1521,100615985512534),(1527,101167351980179),(1529,981871586695684126),(1535,12987070831177165439005),(1536,119861130215514),(1538,113260301385775),(1539,986391134678106271),(1542,6973711525362110013470),(1546,102815008776256),(1550,102816753819818),(1554,119857237205085),(1555,87421577068602),(1556,111234162421339913628229664),(1560,1053962723422486682),(1562,118209782210706),(1570,12765628834750780792858),(1572,109412398870107956040917039),(1573,85769423691837),(1576,1053925882802675799),(1579,279803768724178326555694850080),(1581,1058472916629209118),(1586,1103511113872875695),(1587,124807120396443),(1592,309519165923789313519502458912),(1598,824246153520562329),(1599,8707921672960638042284),(1600,106664977424530),(1601,873798944769171607),(1605,120408805466259),(1606,932346290217803935),(1623,981863889644150815),(1631,126454440845342),(1632,126456052301854),(1633,1040418382992457758),(1637,846779546028318867),(1638,100615380738087),(1646,98967590600800),(1649,1035926881885814886),(1654,113256140496927),(1658,11806425149670160719904),(1660,102816485187731),(1661,11806618804453869215776),(1663,197919140020263),(1674,129207784399023),(1675,1053955570891857998),(1677,7859141725703172726934),(1680,1053962166686457949),(1684,100066162270238),(1687,15436529779),(1689,113260301778991),(1691,1053944574902657067),(1692,128658296430698),(1693,129204831371294),(1699,126456052252696),(1703,927827291655610446),(1704,85769423954013),(1705,963853891463290969),(1707,15436791932),(1708,128656685768782),(1710,14020579451587936239676),(1711,113253993013279),(1713,981886981669904411),(1714,124808999657623),(1715,1053944575707963435),(1716,15435980912),(1723,968374535870193809),(1724,117658348314654),(1725,128658297241706),(1728,1053959970750283865),(1729,15436791920),(1730,126458199769116),(1734,873798944500736151),(1739,106665178751155),(1742,11585118260681968443421),(1743,968376736571383955),(1746,15772172434),(1750,8486470650642897944723),(1753,13892968594),(1754,102815008776220),(1755,13614206068893428342816),(1765,11585361481450796834863),(1768,14497276099),(1769,120410953146527),(1772,13577312604388730609711),(1776,102815008776304),(1779,1414215499172503602),(1780,127005875322926),(1782,1032512722968162813316231036954),(1784,12765561280206010277919),(1785,15435563063),(1786,15436529728),(1787,27808651527886044909617183),(1789,13020315694),(1811,15348200029416728420384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577099 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be27a84a51b49 0x1400186cb04da 0x22c3a381e08207 0xcec005833d069e) (w 0xac1d5408b8682 0x1b3c346829509e2 0x131c231828f07e6 0x35742eb8c290996)) (q (w 0x1c744d589ef12ee 0x199c335866d0caa 0xc2c68b81c70cca 0x228444d88a3114e) (w 0xc04580af0206 0x14250850f01be 0xae17087328007 0x16cc0028ba10d75))) (q (q (w 0x22e00187bd0006 0x21242dc84d70001 0x40e04a81d081bf 0x496001808b028a) (w 0x9ec1ed880f0589 0x2ec130868b05ba 0x169c078870a832f 0x15642cf84b304ce)) (q (w 0xcdc211835c8333 0x11407f8149089e 0xa4c17740ff8082 0x108c30b8ae71312) (w 0x73653f814b047e 0x27c23682ad161d 0x66420c80ff039a 0x1dc425c84c70996)))) (q (q (q (w 0x1c0c476856318e2 0x1cf46ab830b032e 0x100446c87e50076 0x4940008d830b72) (w 0x14045800301be 0xc2c638888681bf 0x26440ef855f0972 0xcf441d899b1116)) (q (w 0x1406f83410016 0x4961b086ec81bf 0x74206fc0df0d95 0x18c04a886d028a) (w 0xc04580df113e 0x21e407384308007 0x51415080030382 0xc31889870006))) (q (q (w 0x107414a8d9c8117 0x11441ff83fb07e6 0x27242e9801681bf 0x175c06f8a45048e) (w 0x19544d589ef147e 0x71c33286670cd6 0x234c46b859d0616 0x210c25080af11a2)) (q (w 0x37e44c88cb10f2 0x18c06f80950fbd 0xc04580df119e 0x126c0624003800a) (w 0x22e00589bd1ba2 0x9142aa8b5903bd 0x13ec23f847d14e2 0x37c21a819481bf))))) (q (q (q (q (w 0x104c0c040df80aa 0x12cc53580210732 0x10d423f8079016a 0x12ca010c1451b4a) (w 0x9641cc81310906 0x37c5b082690042 0xec3938047002e 0x208402a8831011a)) (q (w 0x514001808b000a 0xd32010c9870b6e 0xc002802109f2 0x2e1425c80da8043) (w 0x29ac078898100f2 0x147c1f085ad08f6 0x12843c386ed013e 0x29fa05ac07b0866))) (q (q (w 0x36e53580a501e2 0x121424d835f0ea2 0x10cc4118071016a 0x3740ca4071802a) (w 0x29ac07881b6816b 0x29ac03c819481bb 0x147c1f085ad08f6 0x37e21987870dda)) (q (w 0x126c1af80db0ed5 0x36e21980df090a 0x3c4337857514fd 0xd7c1c68a6b0d92) (w 0x100406d80df090a 0x379a05ac433016a 0x1c6c1598a6b0be6 0x16b42eb81f308f6)))) (q (q (q (w 0x1bb428f83e10b4e 0x36e18584330f0e 0x126c1af80dd0eb1 0x229c1858d1701b6) (w 0x1ec27a8071016a 0x144118433002a 0x12ca038c0210006 0x1ac2e840b58262)) (q (w 0x1b84364852f0cde 0x3fc0e6846d071a 0x132c05a84190b2e 0x31c43b884b9098e) (w 0x13d41a4838f0ac6 0x20d418587bf1052 0x23400088191062 0x2c5435f406b9042))) (q (q (w 0x12e401884170b4e 0x1e0c2a484b28063 0x2d421c8da4816b 0xc2c41888230062) (w 0x4a2018c819106a 0x1b8423b852f06fe 0x734055846d0482 0x132c0cc841901fe)) (q (w 0x31c43b884b9098e 0x20a401883490ac6 0x20c441a830b0f7e 0x402080451032) (w 0xb2a018c821011a 0x1dc436482530316 0xd242428563071a 0x20a401884f500d6)))))) (q (q (q (q (q (w 0x20c441a830b011a 0x42de88191042 0x84001800500e2 0x10600a84208063) (w 0x2c74262858d1019 0x139c1758446808b 0x12fc1ec883080d7 0x3e2038c419106a)) (q (w 0x98c28781090926 0x2d608489868157 0x2e042ac40dd80aa 0x1c7c0554037806e) (w 0x4c4c340e78002 0x70c06680d881f3 0x1ff2066c19f06e2 0x36640383b107ae))) (q (q (w 0x1f207fc46f0001 0x10d4188412984a2 0x210409487288263 0x65e15686e28303) (w 0x77c19e83410abd 0x133c4fc41b78016 0x6ec00b41c38ac6 0x71e10180168377)) (q (w 0x5a0e6c207002d 0x6f400b41c18382 0x74612e8016837b 0x5a0f0c55b002d) (w 0x28c400b41f1945e 0x7fe11a83a083e7 0x1cd2101c2351589 0x8d45e14207846a)))) (q (q (q (w 0x87664180168437 0x2b52110cc8d002d 0x332c00b423d846a 0x91611a8c7e847f) (w 0x36b2126c26b002d 0x8d45394251846a 0x95611a8aa684a7 0x5a0e2c2350389)) (q (w 0x8d4419425984d2 0x97611a8b7284b7 0x5a0d8c1b1002d 0x1d400b42618c92) (w 0x9a611a84ae80eb 0x5a04dc09b002d 0x319400b426b88b6 0x9c611a82d884db))) (q (q (w 0x5a13dc3ed002d 0x8d437542899a2a 0xa4e4558016851f 0x5a14acdb3002d) (w 0x15e400b409d813a 0x25e04b80168543 0x5a041c083002d 0x90c00b427784ee)) (q (w 0xa8e11a83968487 0x5a11ac2350571 0x2ec00b42ad899a 0xae01580168177) (w 0x5a159c3db002d 0x122c22640178686 0x2b4462242b7890a 0x11659b80448573))))) (q (q (q (q (w 0x139215dc0330e79 0xcc39542198432 0xb0e4c989f48583 0x13d411d82a904e1) (w 0xb2e59087ba84e3 0x1e720edc1db0a11 0xb3e41b88430042 0xb3a168c51f08f9)) (q (w 0xe0c294416782ce 0xb9e1b1805685b3 0x217443484db10b5 0x13540f0819e85df) (w 0x369401b823b009e 0x13d43b981d7049a 0x33c2db82e6806f 0x20dc018884283c3))) (q (q (w 0x216c15089a085cf 0x2174434816f00c2 0x16dc150805680c3 0x18401482b1019e) (w 0x78417380ad0562 0x33c2db853f1986 0x30140188cec8053 0x14fc66181e10052)) (q (w 0x15a014c0cf0b6e 0xaa43e2406184e2 0x16dc01485bd0002 0x184014827b019e) (w 0xac406785b70052 0x13c147819e8053 0x1862bb8244809f 0xa2c21d81ab06b2)))) (q (q (q (w 0xdc02782230646 0x208c27a81d70ee6 0xa62088028815b 0x14e415181a500c1) (w 0x82410183b5033e 0x4c2030c82309ea 0x6240c341318936 0x1cac20586d28357)) (q (w 0x53417341e190ca 0xac428c85bd0002 0x1ddc088835a8407 0x13425c84cf1082) (w 0x19bc20d404d98e2 0x95c0ea82d30df2 0xcc16187290ea2 0x53441e804d01f6))) (q (q (w 0x16dc42182030f3a 0x21344288563106e 0x16f400080291096 0x13620882b10a32) (w 0xbba0a6c26511ad 0xe4c06c8753014a 0x29453f41d585b2 0x121424d80f10ea6)) (q (w 0x1ec00380df06b6 0xae206fc8550562 0x37c42d8297097e 0x75442b816f06ae) (w 0x33c13d89a10f3e 0x218c02685b70562 0x37e42e88690052 0x134c24e842f08c9))))))) (q (q (q (q (q (q (w 0x26820eac36d0b5a 0xac406f82038026 0xbac49484de81bf 0x364242875310b6) (w 0x215429481090726 0x33c4d08145180a 0x134434885d01be 0xd5a084c2b10b6e)) (q (w 0x215c0b7803d0582 0x2684084879f08de 0xa442a82b1019e 0xac410180df10ba) (w 0x426237803081bf 0x516158808b0f72 0x22c067810901bd 0x9ec15885bd0002))) (q (q (w 0x3641a34109809a 0x16dc014852906ee 0x16f4000808b019e 0x80e026827b0562) (w 0xe74242819714f5 0x1ec3fe84eb01b6 0x1e9463884b90c06 0x424661830f0406)) (q (w 0x16dc01481450616 0x13413d80cf01be 0x42615885bd0002 0x14a43b380d902b9) (w 0x23f43da80310726 0x16f4000808b0212 0x16dc15880cf04f6 0x1752084c0df009a)))) (q (q (q (w 0x14a43af80d9063e 0x21e402685b70726 0x3c42ea40d991ae 0x126c1af875f14d6) (w 0x1403d843301b6 0x9ec00f87ab01b2 0x167446b89c30002 0x16dc158810910f2)) (q (w 0x7e06f8029009a 0x33fa06cc89308dd 0xe2c22582bf014e 0xe3420b85651246) (w 0x229c3068ad302b6 0xad436486f901b2 0x23e43fa88e91ace 0x33c2878029009a))) (q (q (w 0x400f80df049e 0x221c23740a78b7a 0x348409283f481b3 0x41448d838b098e) (w 0x10041c6841707f2 0xc4450860d1986 0x272c4f7897701b2 0x1994335866d11ba)) (q (w 0x40538bbd0d4a 0x1342db824f0b7a 0x33c014801f01be 0x231409e807a814f) (w 0x1ed4019878f0462 0x406588a30062 0x34dc3528a3d0b7a 0x33c05388fd11ea))))) (q (q (q (q (w 0x37c02685b70562 0x234203dc029003e 0x7c03d88d3029a 0x104406f804d0052) (w 0xa61cc8692803f 0x1360aa810d0529 0x77203dc01f0095 0x4ac0048bbd038e)) (q (w 0x230435d84bf00b2 0x212443088f30f62 0x75c01583df0b66 0x29e3188d2f09f2) (w 0xb8c16e80bb0309 0x26c0a9804d0442 0x1cf2053c0a71a5e 0xfc41d783f70c56))) (q (q (w 0x26dc249835f0762 0x352065c8831bf6 0x249c25f86470316 0xc2c2b180cb1182) (w 0x1ec4430884911e6 0x35a43de85b3119e 0x29e69780a71a72 0x98c10e8a4d1bf5)) (q (w 0x13402280f48197 0x30c42488f31182 0x29c06587bd0b66 0xd43a740a79a5e) (w 0xbac19380d3074e 0x27c33386bf087a 0x209426d84bf061a 0x207c0538421002a)))) (q (q (q (w 0x20d4185879b104e 0xd600f881b1032 0x1242cc806f1be1 0x7e400885f31306) (w 0x28fc323871b0e22 0x1a0c26d84bf00ce 0x20bc1a68563104a 0x1efc1f280350e06)) (q (w 0xc2c3cd88271062 0x7c40d8819106a 0x17841db83de8023 0x440538da50d62) (w 0x12946fd403584c6 0x197c6fd404984c6 0x44053803504c6 0xd4381804907be))) (q (q (w 0x1ec008c0a70022 0xb741568184806b 0x8843588957009a 0x98c6d2809b02d2) (w 0x1ac414a404d8196 0xd4065804d077a 0x2ef2008c0a70022 0x7c06e40358256)) (q (w 0xb7400b404d8022 0xac6f4894709fe 0x13400bc1c113c6 0x2b2432c404d8022) (w 0xe6425886f3073a 0x13ac13380230eea 0x16b421785950b46 0x207c41487bf06aa)))))) (q (q (q (q (q (w 0x1c9c20582488047 0xdb2033c01f1062 0x410088250046 0x20d4185806708de) (w 0x209c41888191036 0x13440f8037105e 0x7c580801f0022 0x214400788408047)) (q (w 0x278c01b83d280df 0x13400880230382 0x5ac10580ba8023 0x54a011c163053a) (w 0x55c01180378136 0x8e00f8011026e 0x1c0c07c80490779 0x4409b80130046))) (q (q (w 0xb6c0174023803e 0x278c0b1829d0176 0x12dc0ab80370382 0x44011801f026e) (w 0x8e00987bc8023 0x257c090807f040d 0xa1c090402f8186 0x2f45af4037817a)) (q (w 0x10e442f40498fbe 0x4ca026c2870d5a 0x55c0b980e115ea 0x54186882480ff) (w 0xc2c5de84210cce 0x4dc40c8d2f106a 0x206c418824f0f36 0x2b204dc011003e)))) (q (q (q (w 0x7c04d80dd06c6 0x12ac00f88348137 0x206440d809b105e 0x7c41881371052) (w 0x26e00f88270022 0x230447984bf0069 0x94c6b485b3049e 0x1ec201ac01109f2)) (q (w 0xd431840a78b66 0xd623087d5014e 0x16e400086b10f89 0x2b601a809b1092) (w 0x28ec08a8b6909b9 0x36941438439066a 0x2ee0db83b7031a 0xe9c1af833305e9))) (q (q (w 0x136c04f80390e56 0x2174434885b005a 0x27e0db80110f3e 0x6dc1af83a91b49) (w 0x26c01a80bb005a 0xe9c4ff402d815a 0xe9c65740cb8f72 0x2ef4333830b061a)) (q (w 0xe9c15540cf849e 0x32e00880cb019e 0x27c06583a71451 0x2b404d80bb0022) (w 0x25ca01ac02d006a 0x440168035074e 0xd041a28986805b 0x4412983b7031a))))) (q (q (q (q (w 0x16d40734035805a 0xc8a01ac035005a 0xecc294809f8326 0x1dcc3db804f02fe) (w 0x13d411a81b715b2 0x26c008802d006a 0x141c1e3819e805b 0x24468d801d01d6)) (q (w 0x55c0b580b301ca 0x58c14881390026 0xb200ec29d05c6 0x13c0b5403581f2) (w 0x7401a84f50ee6 0xb404d80110522 0x34e42d986f4803b 0x7400887d51ad2))) (q (q (w 0x1f7c14d87c4805b 0x26c00884a5006b 0x246016801d0e06 0x16e4000865f0f91) (w 0x26c00e802d10c2 0x145c28d89f2815b 0x138a05dc24f057e 0x25dc4d580cb853e)) (q (w 0x1bdc3788409080e 0x12a2067c58108a6 0x243c4c1833100d2 0x1a6021842d095a) (w 0x1af438883cd0195 0x14c40ce80690197 0xc5418980cf0a66 0x21442b184bf0426)))) (q (q (q (w 0x21244218841049e 0x1f0c422884b109a 0xa6c00840d38022 0x1c040fa836f0cbe) (w 0x4412783df0cbe 0xb404880ad01a6 0x37da06ac09b003a 0xc2c25f86a902e2)) (q (w 0x34dc462825f11fa 0x2b406980d511a6 0x7438180110122 0x12ac3dc402d805a) (w 0x1ed43d587b30123 0x2b63ce87ad0f3e 0xb6008801d005a 0x34e42a846f07a9))) (q (q (w 0x2d543bc84b90d25 0x312438e87110386 0x13ac2d188690b4e 0x1f2414384a50872) (w 0x4100886881ab 0x34c06a885b08de 0x2154432886310ba 0x4400e809b106e)) (q (w 0x2ac00040d3805a 0xb427d85b50ee6 0xdb439440ab803a 0x10e42d185ad0072) (w 0x20ec00887c5050e 0x35403780fe81ab 0x2ac016809b1076 0x6540c985a080df)))))))) (q (q (q (q (q (q (q (w 0xa6c3ef40d58afe 0x26ac04c85d881b3 0x23e41858bbd0cce 0x12ac39b409991a2) (w 0xe41b687390e8a 0x168c2d385ad0132 0x36400582870872 0x12aa04cc011049e)) (q (w 0x36e0838d63117a 0x7403780d90021 0x3761c288d081b3 0x12ec21184790775) (w 0x2524120819d097a 0xfc2568305060e 0x1fd447488c90086 0xdbc06d8a5316f6))) (q (q (w 0x50400080dd03ea 0x1bc04c80d900be 0x4400e809b049e 0xb605580d3005a) (w 0x1b34172825f01ed 0x7405680ab005a 0xb607c801d8022 0xa7402fc16902d5)) (q (w 0x76016809b003a 0x44697802f0f79 0x3843bc402d803a 0x1be21b8280805f) (w 0x369204cc07b0039 0x441318099006e 0x20d204cc02d003a 0x209c418882f0956)))) (q (q (q (w 0x7c40d88191052 0x2ae04c80110137 0x21a40e1802f03c1 0x4441b886510c6) (w 0xd4008402f803a 0xb405580370132 0x3fa016c01d0022 0x98c01680378b6a)) (q (w 0x1dcc0278da48133 0x44131809909ea 0x4404d804f805a 0x26e07d82128133) (w 0x2ae008804f0069 0xbe3778711005d 0x3c408680fb05e1 0x7240178655143a))) (q (q (w 0xbe00e8011106e 0x7404c8c8b0155 0x89c25f809a81a7 0x212c06981811082) (w 0x7407e801110a2 0x26e02780990156 0xc2400085b50099 0x360417540d3803a)) (q (w 0xafc32e81f51ace 0x1994336892312ee 0xb3417181b3129e 0x34c2da86ad0e46) (w 0x3f4008802f0136 0x264055820d0002 0xbe00e802d009e 0x16d418583190d59))))) (q (q (q (q (w 0x217446888d7049e 0x401788430fba 0x26405580fd041a 0x7c016850f009e) (w 0x54a008c01d0022 0x55c03f8049088a 0x44016c01f026e 0x844134011803a)) (q (w 0x4400f881b0f36 0x7411687d4803b 0x35e406b87b08043 0x7400880030b66) (w 0xc402040218042 0x206c3cd8827000a 0x2002c011003e 0x440db85b90206))) (q (q (w 0x84002822d10c2 0xf7404a868e805f 0x440018c5b0022 0x860178021000a) (w 0x1a3a017c011180a 0x25dc20b84b9010e 0x2ef448d866d0f52 0x100412787b91af2)) (q (w 0x1e8c3d287b50f56 0x59c00e802f0006 0x1342018c0110042 0x246c33687a912ee) (w 0x93c3dc83dd177a 0x1ed43d58c5b0802 0xc3ce87a30f4a 0x840188005005e)))) (q (q (q (w 0x7943ea40218022 0x4400e8c05005f 0x1dc4123820e8063 0xb3c3dc830f0616) (w 0x1ed43d587a50802 0x4401080310006 0x1eac3d98091003a 0xc400187ad0f6a)) (q (w 0x44010801d059e 0x79404a87c8803b 0x16e400080110006 0x4400181e510c2) (w 0x1c0a018c01d000a 0x6640788d65078a 0x126185843306b6 0x91c024860107b9))) (q (q (w 0x31c43b884b90c06 0x10043dc830f0616 0x1e943da87ab0f66 0x84018879d0f3e) (w 0xc600e80050022 0x1400880031809 0xc40568031003a 0xbc40d40038042)) (q (w 0xcc1c74005803e 0x4400f883500ce 0x1ec001401d8006 0x23040288c348043) (w 0x30c15282cd0672 0x2be4587402f91e6 0xbc242838d12ee 0x16cc42488f30616)))))) (q (q (q (q (q (w 0x1400882390f9e 0x8400180c30056 0x1f3a002c021002e 0x440028401002e) (w 0x10fa002c9870042 0x30c3a181c11ba6 0x3f44c380178022 0x160018021000a)) (q (w 0x7c4138293002d 0x160018005130e 0x1de200bc55712bd 0x4441b8045035a) (w 0xf4070872a8057 0x5c42d402f86ae 0xc00288690056 0x374c00140178042))) (q (q (w 0x42c41e402b8042 0x25dc23f84170832 0x199433684851306 0x27c407d8cf514be) (w 0x38a018c24f0022 0x5c015803102b2 0x84002801f0186 0x1b3200bc9870006)) (q (w 0x5c001802b81fa 0x209c50c895e802f 0x11446b4049803e 0x2f6a022c8bb0f0a) (w 0x210c02480451aee 0xc00f88270022 0x164c38005002e 0x440f280951869)))) (q (q (q (w 0x14001801f1036 0x206c0f2886100c6 0x10cc5ce4017803e 0x1263588c34808b) (w 0x13e00180050042 0x1aea028c2dd0485 0x6d4159404d809a 0xce412b82cd0e7a)) (q (w 0x100402688c11236 0x16e46ab8849113e 0x840088001002e 0x1360018005009e) (w 0x18ac6c28a9f0e79 0x227c2b184011752 0x16e46bd8d571092 0x13c00080170022))) (q (q (w 0x31c2033c04d0006 0x212444f830b097e 0x16e46bd8d571152 0x5c008804d00ce) (w 0x6ba00bc04f0002 0x40018017017a 0x6c200bc021009e 0x13d4126822b0f6e)) (q (w 0x8400b81c107a6 0x25d44124017800a 0x20640468015049e 0x56008801f1036) (w 0x8600880c30089 0x79c07d82990e0d 0xf439580e10ef2 0x105c36486bf0be6))))) (q (q (q (q (w 0x8442d8869097e 0x44001883710ae 0x1160028017002a 0x20f444b891b114d) (w 0x1824243803d0022 0x93c01080311aee 0xc00a80c3008a 0x560088017000a)) (q (w 0x8600a83e90001 0x11600885b9113d 0x2dbc244846b07e9 0x19b42b68977071a) (w 0xc2c5de89cb08b2 0x2364255891b02b6 0x16e46ab88490fca 0x8412780450802))) (q (q (w 0x5600b80150002 0x216c010c9b9083d 0xf439580e10372 0x206c061823b10c6) (w 0x4400f883710ae 0x860618020808b 0x72026c1ad0371 0x1400b801504e2)) (q (w 0x12ac453401d8006 0x20f444d804f9142 0xf424340678022 0x8ec03380311aee) (w 0x93c00e80c30042 0x4400b8003008a 0xba00ec005002a 0x5c0028003015e)))) (q (q (q (w 0x206c42b8855002a 0xbe008816f003e 0x4442b804d106d 0x1de2018c01f1036) (w 0x1cac4c180e10736 0xe7420b803d0d7a 0x1edc434817f097e 0xc443184f515b2)) (q (w 0x20dc00a8017000a 0x7c40d801110ae 0xbc42d40318006 0x184412402f8062) (w 0x20d4255891b105e 0x7c40c8829011a 0x93c00a80050022 0x1b9a018c017005e))) (q (q (w 0xd9c5de839d08d2 0x225c45385cf02fe 0x13d40578ad90f6e 0x20f444d804f10da) (w 0x400280150022 0x5c017824f003a 0x1ab464040458062 0x210425f8c57059a)) (q (w 0x136428883b015e 0x21040888c7d0ea1 0x25dc25f80fb0852 0x158c37b8b0908b2) (w 0x2144026884b0ba6 0x6ac0ad404d8802 0x93c34d89cb0c86 0x11ac15386a6809f))))))) (q (q (q (q (q (q (w 0x5fc1ce83eb06c2 0x100427a8ad90f6e 0x55408d803480c3 0xc026804f00c2) (w 0xbc01880450a1e 0x5c00a801d0002 0x359c15f4035800a 0x19bc32181b3177a)) (q (w 0xe3416686c90592 0x1d8425540678032 0x1ee2458d5318a2 0x13c03080bd0535) (w 0x1142878003009a 0x74000802f0062 0x1fe0028017002a 0xf40a9817d090d))) (q (q (w 0x13c030824f00f6 0x1142878003009a 0x74000802f0062 0x1400b8011002a) (w 0x1fc033807f006a 0x114026804f00c2 0x4017824f0062 0x5c00a850f003a)) (q (w 0xc01580050006 0x2bc0ec8610802b 0x18c467401789ea 0x209c0018049002a) (w 0x76002801f002a 0x16745de89f70a95 0x37a412381ed11ae 0x2dfc4a388d109d6)))) (q (q (q (w 0x70422a80c30c22 0xc008885d1086 0x1400f8015104e 0xdf45be402b803a) (w 0x7d45ed8d770f0a 0x30c010823b11a2 0x235a010c8d3049e 0x333431c402f8616)) (q (w 0x23440fa802f0652 0x209c3ee8879015e 0x7b459040318a1e 0x21f201ac24f0c72) (w 0x5fc01a81b31672 0x235c3db8ad90616 0x27dc0e9403589ea 0x234446b824f177a))) (q (q (w 0x1401888bb006a 0x209c00888991086 0xac127801d003e 0xc600a885d11a6) (w 0x6cc32a8dcb0589 0xca431c8665059a 0xbc0fa824f19ea 0xc405e801711a2)) (q (w 0x74287802b0042 0x21e43ee885d11a6 0x1400a88271086 0xe008801f0006) (w 0x954310400581f2 0x1402f4011838a 0x7c0018137053a 0xba4001c003005a))))) (q (q (q (q (w 0x560418002800b 0x369200bc1750005 0x5e0018017023e 0xa00ec27d0005) (w 0xc6c001401f84fe 0xae10280028043 0xa016c1cd0005 0x47c001402f8bba)) (q (w 0xd608b80028063 0xa022c11d0005 0x43c001404985f2 0x13e08c8002809b) (w 0xa02fc1130005 0xbf4001406185f6 0x19e180800280c7 0xa03dc00504e9))) (q (q (w 0x4fc001407f850a 0x21e18e80028107 0xa046c2f70005 0x194c00140919376) (w 0x26e34380028133 0xa055c1ff0005 0x2f7400140ad8d12 0x2f63ab8002815f)) (q (w 0x309a069c75b0005 0x305400140d7800a 0x36e3b4800281b3 0xa06ec14f0005) (w 0x307400140d181a2 0x3863bf800281bf 0xa072c7810005 0x8fc00140e7828e)))) (q (q (q (w 0x3de3c8800281d7 0xa07dccf90005 0x1e6400140fd8f2e 0x40e238800281ff) (w 0xa082cc0d0005 0x367c001410784a2 0x42e6da80028213 0xa086c13b0005)) (q (w 0x200c001410f98ce 0x44e6f080028223 0xa08aca970005 0x20fc001411784b6) (w 0x46e14680028233 0xa08ec2610005 0x2814001411f89fa 0x1d603a80028243))) (q (q (w 0x3a092c2690005 0x50c0014005800a 0x4ae10f8002801f 0xa09ac1350005) (w 0x4b400141378422 0x4ee1128002825b 0xa09ec5050005 0xa24001413f84da)) (q (w 0x50e38680028283 0xa0a2c4e10005 0x301c00141478496 0x3be0778002829b) (w 0xa0a7c9b50005 0x2a64001415385fe 0x216042800282b3 0xa04ec09d0005)))))) (q (q (q (q (q (w 0x365c001415b82f6 0x25e04b800282bb 0xa0afc15f0005 0x1740014167944e) (w 0x1de03b800280bb 0xa0b4c3870005 0x7cc0d840038036 0x6a043c0870037)) (q (w 0x144a06ec14701ba 0x5c3818147805e 0x4d20b5c4211a5e 0x1ef20b8c2e10376) (w 0x644252845f00b2 0x5c400b87030106 0x16cc35d417382d6 0x5740b980670062))) (q (q (w 0x684190417582d6 0x129407087b702f7 0x5c40b9811f02ea 0x5e0b580170e06) (w 0x1820b5c13d0321 0x5ac2104061805e 0x1fec043812282d7 0x5ac05e80dd00c2)) (q (w 0x5c69780150e06 0x18602f81a2802b 0x21e16e80591901 0x40c39e825700f9) (w 0x23cc430808719c6 0x1ef42d98d391182 0x1d427c814102e2 0x21c00983bc810f)))) (q (q (q (w 0x5c00a84f90282 0x164425340878c62 0xc9435e86331306 0xe9425f8c71082e) (w 0x34e446088f310c2 0x5c03a85b30f9e 0x5427c8141010e 0x216a011c0230c62)) (q (w 0x1afc337823303d2 0xc0c4f884170d92 0x57c02e80f501e2 0x3c016811d01c2) (w 0x389a043c07500fe 0x3c418189f11bda 0x64408c80e102be 0x50c04c80950832))) (q (q (w 0xf9400b80870e06 0x540118075001e 0x8cc33381e8810f 0x17407a80f10606) (w 0xb408e80e102be 0x68203ac07500fe 0x2f40a18cdd012a 0x22ec42e80750e06)) (q (w 0xf940b88017010e 0x1d600a8023001e 0x4e40a1810f012d 0x5c401180750026) (w 0x35a00ac017002a 0x108200bc15101de 0x53a011c015013a 0x5740a640759b1a))))) (q (q (q (q (w 0x8740aa407580ea 0x3202043c0150046 0x2743de409597de 0x127c1148514812f) (w 0x64416e809701c2 0x274043804f012a 0x54011807502e2 0x64421a8c30802b)) (q (w 0x10e46184023805a 0x25602f8da4810f 0x1aac296822f130d 0x25e01684fb002a) (w 0x5404b8377130d 0x25c0118986812f 0x208463888268047 0x16dc418882f106a))) (q (q (w 0xc0c04b802313e2 0x64400e80fb00c6 0xb427d825908be 0x25c200ec083002a) (w 0x3ec09c40238b12 0xb427d825908be 0x64400e8083002a 0x11fc2db8052803b)) (q (w 0x64403c8081130e 0x18409c401d803a 0x14e00e80dc805b 0x18e0e783930189) (w 0x1ecc3d4807d0e41 0x1ed43dc85930f56 0x46c0f88320812f 0x256029801d012a)))) (q (q (q (w 0xd4018817b0235 0x14c02f8dfa81af 0x18e3a6806280bf 0x17c22081f10235) (w 0x25427d826b01ae 0x17e029801d002a 0x261a04ac0310345 0x5402f809500c6)) (q (w 0x25406b406380a6 0x174403882d0812b 0x209441088270002 0x37c2db85b500aa) (w 0x1c60788141027e 0x2084262802300d9 0x20bc41a88250eea 0x1c42db8d291062))) (q (q (w 0x18c04a805f00c2 0x7400a805301e2 0x17c0168052803b 0x7444a3401d803a) (w 0x26940028c008047 0xddc0008029000b 0x5400e812f06e6 0xec4bb81a88053)) (q (w 0x1dc41968d590cda 0x25c304812709de 0x540de80770046 0x251c0e8839e805b) (w 0x268c000808308be 0xc840148087005a 0x56c0c881530606 0x20c22f81bd003a))))))))) (q (q (q (q (q (q (q (w 0xe7c04b4029802a 0xa601480dc805b 0x243c35e85bd064d 0x27c407480a90296) (w 0x60c42f85c3012e 0x20403980db0062 0x6440868001133e 0x23407883770046)) (q (w 0x740ad8049037a 0x7aa011c015025e 0x41bc802d03a2 0xc442f85c308fe) (w 0x64403c808101b6 0x4bc024808d02b6 0x740118015037a 0x8e014808308be))) (q (q (w 0x6c0f880eb0341 0x200dc4150046 0x1bc21c8005800a 0x6c05e80e7032a) (w 0x841574023803a 0x16bc0118139053a 0x6e00e801b003e 0x6c0e080510269)) (q (w 0x2744c3401b802a 0x274064401d8036 0xf94047401f8036 0x70400e800f04ee) (w 0x5400d809d003e 0x1f1a00dcc05002b 0x204200ec189030e 0x542db8055016a)))) (q (q (q (w 0xc5c3b8401f9a5e 0x11c00a4021849e 0x149404080ae8047 0x24240847f0056) (w 0x42402c80890b9a 0x36940ae80c101a2 0xb840df81348013 0x261c004801e8053)) (q (w 0x240838da48013 0x243de801f002a 0xb609287d28013 0x9042c581010951) (w 0x1ac2e780ed16aa 0x7f43ac802d112e 0x1834202852f080e 0x1adc36486f90e36))) (q (q (w 0x22646ac8043007e 0x215c2ff88a11136 0x1f4a016c7d1114e 0x19bc4a782cd0212) (w 0xb600a8857005a 0x11c01685b51129 0x34cc0048015003e 0x7b40e5402d802a)) (q (w 0x19bc321811f129e 0x180c18983150eda 0x2c2422c80210df2 0xa43dc85630ba6) (w 0x1e5415887ab0fc2 0x243d987a50f5a 0x1ed400f879f049e 0x29c2878015005a))))) (q (q (q (q (w 0x37644704009805a 0x22010c5010a06 0x41c35d4009806e 0x1ef400f85b3002a) (w 0x357c00a40098012 0x2607c8008803f 0xa601a83ef08e5 0xb626783170c6d)) (q (w 0x2f8a018c2150011 0xde01880090b6a 0x13c2da8bdf0b8d 0x260048031006e) (w 0x2aaa018c3b702cd 0x344c88113098a 0x42c06c87010fa6 0x312006c04f0122))) (q (q (w 0xde27a823b027a 0xee0048023001d 0x5401fca330001 0x330201bc009006e) (w 0xde00a80371536 0xa0a021c0230e2d 0x3dc55981690322 0x2403f84f510ce)) (q (w 0x122c00c87b48093 0x13e00a8009001e 0x12e430184850c99 0x1e9c03b8c570032) (w 0x240078015009e 0x18e2027c7ab0e92 0xc84127815f03da 0x6940d983030f6a)))) (q (q (q (w 0x2ac0728169034e 0x6c01d804f059a 0x12400a8009053a 0xa7c0354037806e) (w 0x3c420388b70b9e 0x25dc0a58a451852 0x19b448789ab13de 0x2abc33286670cd6)) (q (w 0x5403b85ff1ab2 0x226c00d829d0012 0xdc45088a71132 0x8c4108759014a) (w 0x2b4a01fc015007e 0x5418780771b6e 0xdc3dc804f8012 0xb4c3d587a5053a))) (q (q (w 0xfc3a4801b0f36 0xec00dc03f1346 0xb341818168807f 0xc3c03b804f08b2) (w 0x1eac004800f002a 0xe32027c00900ba 0xc3c3da8ad30d8a 0x1eac02787a70916)) (q (w 0x17401f87490f3e 0x3c01b8015053a 0x369200dc0090036 0x37cc01bc0090552) (w 0x13e02288b6807f 0x27bc2a682371489 0xdac35e86c30e3a 0x158c027885b074a)))))) (q (q (q (q (q (w 0x2403b816f10d2 0x218c009801510ae 0x217440d801b007e 0x55c08a8132807f) (w 0xfe01f89a080a3 0x6a029c0d902a1 0xfa202ac03f028a 0x189a02cc03f0092)) (q (w 0x13ac25f86330fd6 0x17403a814310b6 0x24432805910c6 0x122c01f88570036) (w 0x1d4c42e805510b2 0x107c0ef8002807f 0x7ea001c045010a 0x2f2c0c787c1097e))) (q (q (w 0x15605f88b30fb6 0x1dd202cc1550035 0x105c0fd86c908ea 0x27c44008d47138a) (w 0x5402a8059009a 0xdc03b8013007e 0x1c5c004801b0006 0x77a001c01b006e)) (q (w 0x2427a80af01fe 0xc022842100ab 0x14ec2fd40598036 0xac1dc845f06a6) (w 0x13d416584f5017a 0x2400180590842 0x16b45418c568007 0x29ac0cf84b902ca)))) (q (q (q (w 0x17b4013835b072a 0x2400a80450866 0xf40d440278026 0x19b461289770066) (w 0x1004009894f18ae 0x158c3f7845880b3 0x20a441788350cea 0x5416982d70f7e)) (q (w 0x2403b801308ce 0x1d940f1875c80bf 0x9c02c805f0ed6 0x2403b8013002a) (w 0x1141ad40278a1e 0x181c31b84b913e2 0x235c01e87370066 0x4c00a802711a2))) (q (q (w 0xfc001800900ee 0x353c2b340278036 0x27bc52284030066 0x2abc333866b1356) (w 0x1d6441088a71142 0xc00d80271132 0x2403b824f0026 0x351a009c015007e)) (q (w 0x200438b805905a6 0x1dc009804b009e 0xc00a803f0036 0x291441a40138012) (w 0x1b0c16989ef105e 0x93c24584290032 0x208200cc2790802 0x9bc4e180190b7a))))) (q (q (q (q (w 0x6c009800100a2 0xe0018015007e 0x6a009c2bb0da9 0x8ca00cc00300ea) (w 0x9e3c288bb0c0e 0xcbc4f8866718ae 0x93c078804d059a 0x30c03b812d058e)) (q (w 0x174007807f002a 0x105c01340338012 0x199c33689770786 0x13416689f119f6) (w 0x5409682c701e2 0x2402e800f00fe 0xfc00180190066 0xcc0a189630036))) (q (q (w 0x24001803f0036 0xe00d80510032 0x661f2800f1be9 0xa00dc0090006) (w 0x1b14492402788de 0x1c7406540338ba6 0x13ac3498a7b0972 0xcc20480d3032a)) (q (w 0x1dd43938029073a 0xadc2b185510aa6 0x209c4178835049e 0x15c414874f1062) (w 0x242b983e5001e 0x9c4d089a3002a 0x2400183e5001e 0xf940078027000a)))) (q (q (q (w 0x3692013c0090006 0xc00483b7015a 0x108400481468053 0x3c01480338e06) (w 0x9c004800307ca 0x6e013801a8053 0xbd42158aff05d9 0x1cf401ec3a706be)) (q (w 0x3c00a85bb0072 0x1c9a01fc00907ca 0x3c00a8039007a 0xc01f800907ca) (w 0xf940078d3b004e 0x1ea01ec0090006 0x33fc29b82bd0336 0x40432586d90712))) (q (q (w 0x52c1988a451bb2 0x19ac487864f13de 0xb4c55787e50cca 0x93c00480a50b76) (w 0x18da01fc563002a 0x67453d83130946 0x37640f785110a66 0x27bc0a583310176)) (q (w 0x19ac48789230e3a 0x32a026c5630cca 0x12fc06780690a62 0xb5418a8827033a) (w 0x134197832d05ae 0x158c00a824f0012 0xd2a026c8290f7e 0x524189840d098e))))))) (q (q (q (q (q (q (w 0x58434e83bb0072 0x144429980930792 0x29146ec81f70a62 0x1c744d589ef0176) (w 0x199c33589231306 0x158c127832f0cca 0x3762027c0a10146 0x1b7c377854b0a22)) (q (w 0x58405d863b1246 0x28402782d705aa 0x20a4416804d0146 0x1a842b1803f0f7e) (w 0x3c39789c51a8e 0x54004800307ca 0x108403b803d1982 0xc1f2800f0036))) (q (q (w 0xa7401480270012 0x12c23780568037 0xf94007801b004f 0xe42014c0090006) (w 0xf4406a403d808a 0x16c452f85a7090a 0xb4c12781770026 0x16ec4008365097e)) (q (w 0x1a8421089c51a8e 0x540258df3007a 0x6c00183e5001e 0x6201ec0090052) (w 0x6600180290012 0x2400a8045022d 0x12e00d803d007f 0x1f425f80130c6d)))) (q (q (q (w 0x1cbc4e284211002 0x93c02586a1007a 0x6c1f2800f06ca 0x6401480090006) (w 0x18da009c5bb002a 0x31c25f81590c26 0xf439789c51002 0xd94127804b0d42)) (q (w 0xc00d83e5001e 0x5400c80290012 0xf9400784150026 0x3692001c0090006) (w 0x15f46d240138062 0xc09884c08033 0x8645ff401b8012 0x23f42fe8d511896))) (q (q (w 0x9401188a68053 0x357c67d80210052 0x9446b4021802a 0x74010885d11a6) (w 0x27bc31f86650d7a 0x185c30d890f0c1e 0x204407a80150e26 0x316c02a80f1006a)) (q (w 0x6c00080150012 0x7400d8420803b 0x4c2b984208037 0x3692009c01b0012) (w 0x4e004801301fa 0x369200dc0431981 0x1400484f5027a 0xbc17640138026))))) (q (q (q (q (w 0xe41d183a7019a 0x5421080090006 0x4e69d80130036 0x69c0d2815f0641) (w 0x2cc09d823d0322 0xc00a8b9705c6 0x4c024800900fe 0xc21b83108027)) (q (w 0x1054009401b8012 0x240598136803b 0xcac0ed40218006 0xac010809b058e) (w 0xc004807f02be 0x4e0098139003a 0xc00f83931341 0x24003835a803b))) (q (q (w 0x746fa4007806a 0x353c31b88a6803b 0x1dc01188a10ad2 0x5400180090726) (w 0xe4c44c401f80ae 0x7c4e180470002 0x15a00fc003002a 0x74019801f000e)) (q (w 0x754393401d8026 0xc00480150072 0xb43ba80471042 0x20bc4188835002a) (w 0x24020401f9036 0x4c00e8827003e 0x6c02387d2803b 0x54001849b0726)))) (q (q (q (w 0x16a00fc01d000a 0x126c02387170036 0x7c00280150006 0x2fcc5844005803a) (w 0x1db41c980070f4a 0x1ee4187802d1346 0x1e7c00a80030f6a 0x4c00287b30f56)) (q (w 0x16002879b197e 0x18145cb40078076 0x1c004807f0006 0x1e20a8005800a) (w 0x44200dc0090255 0x44072401d8012 0x97400182df0036 0x4c00a800702be))) (q (q (w 0x140b180090272 0x11c082801c8023 0x4e4003800f0022 0x160048015000a) (w 0xc00480b904e5 0x1401b80c8800f 0x26940168774801f 0x5e4008c5bd0692)) (q (w 0x400189c30242 0x44d0826f002a 0x1e002800f000e 0x4a4395817d00a5) (w 0x218c432886910b6 0x14001801510ba 0x144b780028027 0x42de80648037)))))) (q (q (q (q (w 0x55200dc0050036 0x1400180b9001a 0x400889c2801b 0x5f40098015001a) (w 0x3c001801b02f2 0x140138007000a 0x20c403b80568003 0x5a000c0090002)) (q (w 0x6002800102ae 0x642003c11502d9 0xc0aa80670162 0x360228009005e) (w 0x14001849b0031 0x3e00084210012 0x85c0068995013d 0x1c0c00280030012))) (q (q (w 0x31a006c001001e 0x34482800f0002 0x14007803f002a 0x55c00680068003) (w 0x2e5a000c0050002 0x14000807f016e 0xd04000c0030012 0x1619f80008007)) (q (w 0x2003c33b0001 0x1b7400040098016 0x424c808a8017 0x21c2006c0070006) (w 0x207c006800f8b7a 0x1c000800b0932 0x3c40f400b8006 0x1c158821a801b)))) (q (q (w 0x16d404c400f8006 0x3c071881f10e2 0x400280030016 0x27400640058012) (w 0x400580050932 0x3ca002c003000e 0x1444180010006 0x98c00040038002)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h59 h67 h69 h95 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577099 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4021,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1051,Z2019,Z3417⟩,⟨⟨(R u65 Z450 65),Z4091,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1271,(R (R Z2221 u111 111) u123 123),Z3644⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3850⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1801 34),(R (R Z2881 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4038,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u82 Z1103 82),Z2076,Z3488⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,(R u82 Z1316 82),Z2276,Z3703⟩,⟨(R Z665 u69 69),(R (R Z1552 u96 96) u126 126),Z2624,Z3897⟩,⟨(R u82 Z902 82),Z1855,(R (R Z2960 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4055,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2117,Z3542⟩,⟨⟨Z554,Z4127,Z554,Z554⟩,Z1375,Z2333,Z3760⟩,⟨Z721,(R u98 (R u65 Z1695 65) 98),Z2706,(R Z3914 u120 120)⟩,⟨Z961,(R u34 Z1906 34),(R u128 (R u124 Z3108 124) 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4073 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1232 u96 96) u120 120),(R u98 Z2158 98),Z3604⟩,⟨⟨Z593,(R Z4145 u120 120),Z593,Z593⟩,(R u124 Z1429 124),(R (R Z2456 u47 47) u64 64),Z3806⟩,⟨Z784,Z1746,Z2753,Z3932⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z3318,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4025 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u69 69),Z2028,Z3434⟩,⟨⟨Z463,(R Z4095 u120 120),Z463,Z463⟩,Z1280,Z2228,Z3661⟩,⟨Z637,Z1503,(R u98 (R u82 Z2583 82) 98),Z3857⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R u59 Z2914 59),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4042,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1113 82),Z2091,Z3495⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3721⟩,⟨Z681,(R (R Z1628 u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨(R u82 Z909 82),Z1868,Z2972,Z3971⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4059,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1184,(R u34 Z2126 34),Z3559⟩,⟨⟨(R Z562 u67 67),(R Z4132 u126 126),(R Z562 u67 67),(R Z562 u67 67)⟩,(R (R Z1392 u95 95) u123 123),Z2342,Z3764⟩,⟨(R u7 Z735 7),(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨Z970,(R u34 Z1917 34),(R u128 (R u124 Z3114 124) 128),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u1 Z421 1),(R (R Z4078 u96 96) u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1236,(R u59 Z2173 59),Z3616⟩,⟨⟨Z614,(R Z4151 u126 126),Z614,Z614⟩,Z1447,(R Z2461 u64 64),Z3816⟩,⟨Z789,Z1764,Z2761,Z3937⟩,⟨(R u82 Z1012 82),(R u7 Z1971 7),Z3325,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4029,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,Z2044,Z3456⟩,⟨⟨Z486,(R Z4101 u126 126),Z486,Z486⟩,Z1288,(R Z2247 u60 60),Z3670⟩,⟨Z648,Z1510,(R u59 Z2596 59),Z3873⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1826 98),(R u59 Z2926 59),Z3958⟩⟩,⟨⟨⟨Z247,(R Z4046 u120 120),Z247,Z247⟩,(R u82 Z1121 82),Z2100,Z3517⟩,⟨⟨Z539,Z4118,Z539,Z539⟩,Z1341,(R (R Z2323 u111 111) u125 125),Z3735⟩,⟨Z707,Z1659,Z2653,Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),Z1880,(R Z3016 u126 126),Z3975⟩⟩,⟨⟨⟨Z392,(R Z4064 u126 126),Z392,Z392⟩,Z1192,(R u34 Z2134 34),Z3579⟩,⟨⟨Z573,(R Z4136 u112 112),Z573,Z573⟩,Z1399,Z2351,Z3774⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1732 98),Z2732,Z3924⟩,⟨(R u18 Z982 18),(R u98 Z1936 98),(R u124 (R Z3121 u123 123) 124),Z3993⟩⟩,⟨⟨⟨Z429,Z4082,Z429,Z429⟩,Z1254,(R u59 Z2186 59),Z3620⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,(R (R Z1471 u31 31) u61 61),Z2512,Z3827⟩,⟨Z793,Z1777,Z2776,Z3942⟩,⟨Z1032,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3337,Z4011⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4034,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1088 18),Z2064,Z3463⟩,⟨⟨Z497,(R Z4105 u112 112),Z497,Z497⟩,(R u18 Z1302 18),Z2258,Z3686⟩,⟨Z656,Z1525,(R u59 Z2608 59),Z3878⟩,⟨(R u18 Z890 18),(R u98 Z1836 98),Z2947,Z3963⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4051,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u7 Z1135 7),Z2109,Z3536⟩,⟨⟨Z545,(R Z4123 u126 126),Z545,Z545⟩,(R u59 Z1356 59),Z2329,Z3745⟩,⟨Z715,(R u34 (R u1 Z1669 1) 34),(R u124 Z2681 124),Z3910⟩,⟨Z941,(R Z1900 u69 69),(R u63 (R u59 Z3035 59) 63),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z4068 u96 96),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1205,(R u98 Z2151 98),Z3594⟩,⟨⟨Z587,Z4141,Z587,Z587⟩,(R Z1418 u60 60),(R (R Z2378 u112 112) u126 126),Z3799⟩,⟨Z778,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨(R u82 Z997 82),(R u98 Z1943 98),(R (R Z3200 u61 61) u64 64),Z3997⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4086 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1264,Z2205,Z3637⟩,⟨⟨Z622,(R Z4161 u126 126),Z622,Z622⟩,Z1490,Z2538,Z3832⟩,⟨Z804,(R Z1794 u67 67),Z2872,(R Z3946 u96 96)⟩,⟨Z1043,Z2013,Z3357,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4022,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1053,Z2020,Z3420⟩,⟨⟨(R u65 Z452 65),Z4092,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1273,(R (R Z2222 u111 111) u123 123),Z3647⟩,⟨Z632,Z1500,(R u34 (R u18 Z2560 18) 34),Z3852⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1802 34),(R (R Z2883 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4039,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1107 82),Z2077,Z3489⟩,⟨⟨Z517,(R Z4110 u120 120),Z517,Z517⟩,(R u82 Z1319 82),Z2285,Z3706⟩,⟨(R Z666 u69 69),Z1617,Z2630,Z3899⟩,⟨(R u82 Z903 82),Z1860,(R (R Z2961 u123 123) u125 125),Z3968⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4056 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2119 34),Z3543⟩,⟨⟨Z557,Z4128,Z557,Z557⟩,Z1381,Z2335,Z3761⟩,⟨Z722,(R u34 Z1714 34),Z2707,Z3915⟩,⟨(R Z964 u67 67),(R u34 Z1910 34),(R u128 (R u124 Z3109 124) 128),Z3985⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4074 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1233 u96 96) u120 120),(R u98 Z2160 98),Z3613⟩,⟨⟨Z604,(R Z4146 u120 120),Z604,Z604⟩,(R u124 Z1430 124),(R (R Z2458 u47 47) u64 64),Z3808⟩,⟨Z785,Z1751,Z2755,Z3934⟩,⟨(R u82 Z1008 82),Z1955,Z3319,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),Z2031,Z3439⟩,⟨⟨Z475,(R Z4096 u120 120),Z475,Z475⟩,Z1282,Z2230,Z3663⟩,⟨Z638,Z1504,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),(R u59 Z2915 59),Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4043,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2093,Z3496⟩,⟨⟨Z525,(R Z4115 u112 112),Z525,Z525⟩,(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3724⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),(R Z3903 u96 96)⟩,⟨(R u82 Z910 82),Z1874,(R Z2989 u60 60),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z353,Z4060,Z353,Z353⟩,Z1187,(R u34 Z2128 34),Z3560⟩,⟨⟨(R Z563 u67 67),(R Z4133 u112 112),(R Z563 u67 67),(R Z563 u67 67)⟩,(R (R Z1393 u95 95) u123 123),Z2343,Z3765⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1720 34),(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R u128 (R u124 Z3115 124) 128),Z3989⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4079,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R u59 Z2178 59),Z3617⟩,⟨⟨Z615,(R Z4152 u126 126),Z615,Z615⟩,Z1455,Z2488,Z3817⟩,⟨Z790,Z1768,Z2762,(R Z3939 u126 126)⟩,⟨Z1021,(R (R Z1979 u47 47) u55 55),Z3327,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4030 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1077 18),(R (R Z2058 u112 112) u120 120),Z3458⟩,⟨⟨Z488,(R Z4102 u126 126),Z488,Z488⟩,(R u18 Z1290 18),(R u124 Z2252 124),Z3680⟩,⟨Z650,Z1513,Z2598,Z3874⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),(R u59 Z2927 59),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,Z1126,Z2102,Z3521⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,(R u59 Z1345 59),(R (R Z2325 u111 111) u125 125),Z3738⟩,⟨Z709,(R u34 (R u1 Z1663 1) 34),Z2654,Z3907⟩,⟨Z917,Z1881,(R u63 (R u59 Z3029 59) 63),Z3976⟩⟩,⟨⟨⟨(R Z400 u71 71),(R Z4065 u96 96),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1197,(R u34 Z2137 34),Z3582⟩,⟨⟨Z575,(R (R Z4137 u112 112) u120 120),Z575,Z575⟩,Z1400,Z2362,Z3784⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1735 98),Z2733,(R Z3925 u96 96)⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3197,Z3994⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1259,(R Z2192 u47 47),Z3632⟩,⟨⟨Z619,(R Z4157 u126 126),Z619,Z619⟩,(R (R Z1473 u31 31) u61 61),Z2513,Z3829⟩,⟨Z795,Z1778,Z2778,Z3943⟩,⟨Z1037,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3339,Z4012⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4035 u96 96),Z184,Z184⟩,(R u18 Z1089 18),Z2065,Z3464⟩,⟨⟨Z498,Z4106,Z498,Z498⟩,(R u18 Z1303 18),(R u124 Z2259 124),Z3688⟩,⟨Z657,Z1532,(R u59 Z2609 59),Z3879⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),Z2948,Z3964⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4052,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1151 u31 31) u55 55),Z2112,Z3538⟩,⟨⟨Z548,(R Z4124 u112 112),Z548,Z548⟩,(R u59 Z1357 59),Z2330,Z3756⟩,⟨Z716,(R u98 (R u65 Z1689 65) 98),(R u124 Z2682 124),Z3911⟩,⟨Z948,(R Z1901 u69 69),(R u63 (R u59 Z3036 59) 63),Z3981⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z4069 u96 96),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1211,(R u98 Z2152 98),Z3595⟩,⟨⟨Z588,Z4142,Z588,Z588⟩,Z1423,(R (R Z2379 u112 112) u126 126),Z3800⟩,⟨Z780,(R u98 Z1740 98),(R Z2749 u119 119),Z3929⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64),Z3998⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4088,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,Z2211,Z3639⟩,⟨⟨Z626,(R Z4162 u120 120),Z626,Z626⟩,(R (R Z1495 u95 95) u125 125),Z2539,Z3847⟩,⟨Z805,(R Z1795 u67 67),Z2875,Z3947⟩,⟨Z1044,Z2014,Z3385,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4023,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1058,Z2021,Z3424⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1274,Z2223,Z3649⟩,⟨Z633,Z1501,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1803 34),(R (R Z2884 u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4040,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1108 82),Z2083,Z3491⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,(R u82 Z1323 82),Z2294,Z3716⟩,⟨(R Z670 u69 69),Z1620,Z2636,Z3900⟩,⟨(R u82 Z906 82),Z1866,(R (R Z2964 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4057,(R u7 Z318 7),(R u7 Z318 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2122 34),Z3546⟩,⟨⟨(R Z559 u67 67),(R Z4129 u120 120),(R Z559 u67 67),(R Z559 u67 67)⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3762⟩,⟨Z724,(R u34 Z1715 34),Z2710,(R Z3917 u126 126)⟩,⟨(R Z966 u67 67),(R u34 Z1911 34),(R u128 (R u124 Z3110 124) 128),Z3986⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z4075 u96 96) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1234 u96 96) u120 120),Z2166,Z3614⟩,⟨⟨Z612,Z4147,Z612,Z612⟩,(R u124 Z1436 124),(R (R Z2459 u47 47) u64 64),Z3809⟩,⟨Z786,Z1752,Z2756,Z3935⟩,⟨(R u82 Z1009 82),Z1958,Z3321,Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4027,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1074 u69 69),Z2033,Z3451⟩,⟨⟨(R Z483 u2 2),Z4097,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1285,Z2236,Z3665⟩,⟨Z645,Z1507,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R u59 Z2916 59),Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2094,Z3498⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3726⟩,⟨Z695,(R (R Z1630 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨(R u82 Z912 82),Z1875,(R u124 Z2994 124),Z3973⟩⟩,⟨⟨⟨(R u7 Z361 7),(R Z4061 u120 120),(R u7 Z361 7),(R u7 Z361 7)⟩,Z1190,(R u34 Z2131 34),Z3561⟩,⟨⟨(R Z564 u67 67),(R Z4134 u112 112),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1394,Z2344,Z3767⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R u128 (R u124 Z3116 124) 128),Z3991⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4080,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1247,(R u59 Z2180 59),Z3618⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,(R (R Z1469 u31 31) u61 61),Z2499,Z3823⟩,⟨Z791,Z1769,Z2767,Z3940⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),Z3328,(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4031,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1081 18),(R (R Z2061 u112 112) u120 120),Z3460⟩,⟨⟨Z489,Z4103,Z489,Z489⟩,(R u18 Z1297 18),Z2253,Z3682⟩,⟨Z651,Z1515,(R u59 Z2602 59),Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R u59 Z2928 59),Z3961⟩⟩,⟨⟨⟨Z288,(R Z4049 u126 126),Z288,Z288⟩,Z1129,Z2103,Z3524⟩,⟨⟨Z542,(R Z4120 u120 120),Z542,Z542⟩,(R u59 Z1350 59),(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨Z711,(R u34 (R u1 Z1666 1) 34),Z2666,Z3908⟩,⟨Z922,Z1886,(R u63 (R u59 Z3030 59) 63),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R Z401 u71 71),(R Z4066 u96 96),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1200,(R u98 Z2145 98),Z3589⟩,⟨⟨Z581,(R Z4138 u112 112),Z581,Z581⟩,Z1406,Z2364,Z3793⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1736 98),Z2745,Z3926⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R (R Z3198 u61 61) u64 64),Z3995⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4084,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1260,Z2198,Z3633⟩,⟨⟨Z620,(R Z4158 u120 120),Z620,Z620⟩,Z1478,Z2525,Z3830⟩,⟨Z796,Z1780,Z2789,Z3944⟩,⟨Z1038,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3341,(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4036,Z185,Z185⟩,(R u18 Z1094 18),Z2068,Z3465⟩,⟨⟨(R Z511 u66 66),Z4107,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u18 Z1305 18),(R u124 Z2265 124),Z3696⟩,⟨Z660,Z1534,(R Z2617 u55 55),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2958,Z3965⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4053,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1176 u71 71) u95 95),Z2114,Z3539⟩,⟨⟨Z550,Z4125,Z550,Z550⟩,(R Z1362 u31 31),Z2331,Z3758⟩,⟨Z718,(R u98 (R u65 Z1692 65) 98),(R Z2696 u120 120),Z3912⟩,⟨Z950,(R Z1903 u69 69),(R u63 (R u59 Z3037 59) 63),Z3982⟩⟩,⟨⟨⟨Z405,(R (R Z4070 u96 96) u112 112),Z405,Z405⟩,Z1214,(R u98 Z2154 98),Z3596⟩,⟨⟨Z590,Z4143,Z590,Z590⟩,(R u124 Z1424 124),(R (R Z2381 u112 112) u126 126),Z3801⟩,⟨Z781,(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),(R Z3203 u64 64),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4089,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨⟨Z628,(R (R Z4164 u120 120) u126 126),Z628,Z628⟩,(R (R Z1496 u95 95) u125 125),Z2541,Z3848⟩,⟨Z808,(R Z1796 u67 67),Z2878,Z3948⟩,⟨Z1046,Z2016,Z3399,(R Z4019 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4024,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1064,Z2025,Z3432⟩,⟨⟨Z462,Z4094,Z462,Z462⟩,Z1277,Z2224,Z3654⟩,⟨Z634,Z1502,(R u98 (R u82 Z2577 82) 98),Z3855⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2912,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4041 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1109 82),Z2088,Z3493⟩,⟨⟨Z519,(R Z4113 u126 126),Z519,Z519⟩,(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3719⟩,⟨Z671,Z1623,(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨(R u82 Z907 82),Z1867,Z2965,Z3970⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4058,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1182,(R u34 Z2125 34),Z3553⟩,⟨⟨(R Z560 u67 67),Z4130,(R Z560 u67 67),(R Z560 u67 67)⟩,(R (R Z1390 u95 95) u123 123),Z2341,Z3763⟩,⟨(R u7 Z726 7),(R u34 Z1716 34),Z2719,Z3918⟩,⟨(R Z967 u67 67),(R u34 Z1916 34),(R u124 Z3112 124),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4076 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1235,Z2170,Z3615⟩,⟨⟨Z613,Z4148,Z613,Z613⟩,(R u124 Z1440 124),(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨Z787,Z1753,Z2757,(R Z3936 u120 120)⟩,⟨(R u82 Z1011 82),(R u7 Z1962 7),Z3323,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4028,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),Z2041,Z3452⟩,⟨⟨(R Z484 u2 2),Z4098,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1286,Z2241,Z3668⟩,⟨Z647,Z1509,Z2594,Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),Z1824,Z2922,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4045,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z2096,Z3505⟩,⟨⟨Z536,Z4117,Z536,Z536⟩,Z1337,Z2307,Z3733⟩,⟨Z701,(R (R Z1631 u31 31) u64 64),Z2647,Z3905⟩,⟨(R u82 Z914 82),Z1877,(R u124 Z2995 124),Z3974⟩⟩,⟨⟨⟨Z379,Z4062,Z379,Z379⟩,Z1191,(R u34 Z2132 34),Z3572⟩,⟨⟨Z565,(R Z4135 u112 112),Z565,Z565⟩,Z1395,Z2345,Z3773⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1731 98),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R u124 Z3117 124),Z3992⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4081,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1248,(R u59 Z2184 59),Z3619⟩,⟨⟨Z617,(R Z4154 u120 120),Z617,Z617⟩,(R (R Z1470 u31 31) u61 61),Z2511,Z3826⟩,⟨Z792,Z1770,Z2768,Z3941⟩,⟨Z1027,(R (R Z2006 u71 71) u111 111),Z3335,(R Z4010 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z150,(R Z4033 u126 126),Z150,Z150⟩,(R u18 Z1087 18),(R (R Z2062 u112 112) u120 120),Z3462⟩,⟨⟨Z492,Z4104,Z492,Z492⟩,(R u18 Z1299 18),(R u124 Z2257 124),Z3684⟩,⟨Z654,Z1516,(R u59 Z2603 59),Z3877⟩,⟨(R u18 Z886 18),(R u98 Z1829 98),Z2946,Z3962⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4050 u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1132 7),Z2106,Z3525⟩,⟨⟨Z544,Z4121,Z544,Z544⟩,(R u59 Z1351 59),(R (R Z2328 u111 111) u125 125),Z3741⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),(R Z2671 u60 60),(R Z3909 u112 112)⟩,⟨Z924,Z1892,(R u63 (R u59 Z3031 59) 63),Z3978⟩⟩,⟨⟨⟨(R Z402 u71 71),(R Z4067 u96 96),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1202,(R u98 Z2148 98),Z3591⟩,⟨⟨Z586,(R (R Z4140 u112 112) u126 126),Z586,Z586⟩,Z1411,(R (R Z2376 u112 112) u126 126),Z3794⟩,⟨Z777,(R u98 Z1737 98),(R (R Z2747 u119 119) u125 125),Z3927⟩,⟨(R u18 Z986 18),(R u98 Z1942 98),(R (R Z3199 u61 61) u64 64),Z3996⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4085 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1262,Z2200,Z3635⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,Z1481,Z2537,Z3831⟩,⟨Z797,Z1789,(R (R Z2805 u120 120) u126 126),Z3945⟩,⟨Z1039,Z2011,Z3352,(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4037,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1095 18),Z2070,Z3467⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,(R u18 Z1306 18),(R Z2271 u112 112),Z3697⟩,⟨Z663,(R (R Z1548 u96 96) u126 126),Z2623,Z3896⟩,⟨(R u82 Z901 82),Z1854,(R (R Z2959 u123 123) u125 125),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4054,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1177 u95 95) u119 119),Z2115,Z3540⟩,⟨⟨Z551,Z4126,Z551,Z551⟩,Z1370,Z2332,Z3759⟩,⟨Z719,(R u98 (R u65 Z1694 65) 98),Z2700,Z3913⟩,⟨Z952,Z1905,(R (R u59 Z3042 59) u60 60),Z3983⟩⟩,⟨⟨⟨Z406,(R Z4072 u96 96),Z406,Z406⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2157 98),Z3602⟩,⟨⟨Z591,Z4144,Z591,Z591⟩,Z1428,Z2450,Z3803⟩,⟨Z783,(R u98 (R Z1745 u66 66) 98),(R (R Z2752 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z3317,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4090,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,(R (R Z2219 u111 111) u123 123),Z3642⟩,⟨⟨Z630,(R Z4166 u126 126),Z630,Z630⟩,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z814,Z1799,(R (R Z2880 u55 55) u64 64),Z3949⟩,⟨Z1048,Z2017,Z3405,Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
