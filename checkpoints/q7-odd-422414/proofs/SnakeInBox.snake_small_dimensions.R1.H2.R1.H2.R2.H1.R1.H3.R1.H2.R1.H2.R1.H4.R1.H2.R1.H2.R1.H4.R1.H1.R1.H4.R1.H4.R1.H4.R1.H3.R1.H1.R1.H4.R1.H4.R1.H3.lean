import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2400130 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9664610320) (lf 90119) (lf 90119)) (lf 1400995) (lf 1026937276964864194) (lf 1908841)) (node (node (lf 17043571204107) (lf 14362632278) (lf 17043571204107) (lf 17043571204107)) (lf 7315234829) (lf 5302181903) (lf 2007157)) (node (node (lf 10182981059645284720658) (lf 117661569302606) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1482805) (lf 6241820693) (lf 3195173)) (node (lf 1946378259) (lf 136901614182553) (lf 6241804315) (lf 3318163))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 1646665) (lf 15906660555)) (node (node (lf 113810124972175) (lf 113261375242286) (lf 113810124972175) (lf 113810124972175)) (lf 3154468879) (lf 53331750412305) (lf 1693419987324829752)) (node (node (lf 47832447000599) (lf 15369764960) (lf 47832447000599) (lf 47832447000599)) (lf 12685058197) (lf 1540279456911376406) (lf 3326259)) (node (lf 51131384569877) (lf 532541) (lf 6510321741) (lf 3342697))) (node (node (node (lf 900812294115631238) (lf 126454307012636) (lf 900812294115631238) (lf 900812294115631238)) (lf 8486322021408760414342) (lf 8560262142083443769480) (lf 132507057627309)) (node (node (lf 10035244958226898321416) (lf 15369420854) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 35737416605713) (lf 123709085573265) (lf 3293443)) (node (node (lf 118207768879239) (lf 16107061360) (lf 118207768879239) (lf 118207768879239)) (lf 100617260679318) (lf 66526963769431) (lf 3440961)) (node (lf 87421510402190) (lf 1581121) (lf 15101305041) (lf 3539315))) (node (node (node (lf 10403045515) (lf 126454441230366) (lf 10403045515) (lf 10403045515)) (lf 3154485291) (lf 7315496973) (lf 13577312604388730732592)) (node (node (lf 3422740499) (lf 13825065027) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 7718199315) (lf 3277077)) (node (lf 48932092846101) (lf 94300641405253634983526424) (lf 136904298930391) (lf 3244363)) (node (lf 15101075613) (lf 811075) (lf 57731273482279) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 434217) (lf 56630687948871) (lf 108807456308923179341512744)) (node (node (lf 25840603766799) (lf 15435874339) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 114912858267791) (lf 7852679221)) (node (node (lf 117108525670547) (lf 126457662455886) (lf 117108525670547) (lf 117108525670547)) (lf 4094107701) (lf 16443416787) (lf 3326245)) (node (lf 2080595987) (lf 9150449853405433495704) (lf 190221686226970) (lf 3473761))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 56628540137479) (lf 5973352521) (lf 15906463915)) (node (node (lf 113811198697611) (lf 15369355310) (lf 113811198697611) (lf 113811198697611)) (lf 97318524477583) (lf 62128917192777) (lf 136905573990584)) (node (node (lf 30238650327047) (lf 136354475212896) (lf 30238650327047) (lf 30238650327047)) (lf 31339772796951) (lf 119311441649815) (lf 3424567)) (node (lf 14832345243) (lf 499757) (lf 123160135106764) (lf 3342701))) (node (node (node (lf 1006739467) (lf 10603487262) (lf 1006739467) (lf 1006739467)) (lf 3825606697) (lf 12175202411205714526218) (lf 925743)) (node (node (lf 9731956873) (lf 136351656640566) (lf 9731956873) (lf 9731956873)) (lf 91882494582086001678942224) (lf 132506252353737) (lf 3482023)) (node (lf 118209782145171) (lf 66524279136309) (lf 66526426882073) (lf 3547567)) (node (lf 15100797085) (lf 175926223011888) (lf 13060754226330580041762) (lf 3375481))) (node (node (node (lf 13624369291) (lf 11677319203) (lf 13624369291) (lf 13624369291)) (lf 11745468587) (lf 14832771277) (lf 132506789224625)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 963886882651390098) (lf 3490073)) (node (lf 10330573028832560988168) (lf 106115288719529) (lf 136903762043033) (lf 3293521)) (node (lf 15101075601) (lf 1859779) (lf 6913024071) (lf 85771570872336)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 127008023060679) (lf 136904835915977)) (node (node (lf 43432789794823) (lf 933923) (lf 43432789794823) (lf 43432789794823)) (lf 15906218125) (lf 114363102445710) (lf 136905641074869)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 93091568025198314593337364) (lf 16443482325) (lf 3309867)) (node (lf 221203) (lf 172627352502314) (lf 6510321741) (lf 3162467))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 14027399367) (lf 1663147)) (node (node (lf 113811198828687) (lf 136351119769646) (lf 113811198828687) (lf 113811198828687)) (lf 96768768655502) (lf 101553901283135817486237712) (lf 208914994790460)) (node (node (lf 84023517546404981246148614) (lf 16108003440) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1396146124410372118) (lf 118761685926038) (lf 3359035)) (node (lf 1288046537603203086) (lf 4362575917) (lf 1843297) (lf 3285391))) (node (node (node (lf 2885804043) (lf 105563719991326) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 1679437) (lf 1648379043114500142)) (node (node (lf 114910844559497) (lf 117660629778496) (lf 114910844559497) (lf 114910844559497)) (lf 106114751783081) (lf 8855378520966094717072) (lf 3391755)) (node (lf 118209782145159) (lf 66524279136297) (lf 66526963769417) (lf 3293509)) (node (lf 12953313425) (lf 12953559225) (lf 893029) (lf 3506553))) (node (node (node (lf 42333143965709) (lf 12885426211) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 15906480269) (lf 132506990543024)) (node (node (lf 12013723795) (lf 15435874371) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 5973385299) (lf 3522845)) (node (lf 12416393353) (lf 136901614297257) (lf 136904298930377) (lf 3424599)) (node (lf 1008911880251703440) (lf 1679555) (lf 128108608643239) (lf 100065222246416)))) (node (node (node (node (lf 873787397950750854) (lf 117657945423896) (lf 873787397950750854) (lf 873787397950750854)) (lf 1482925) (lf 127008023044231) (lf 8855486620552901755048)) (node (node (lf 113809185431691) (lf 100067235512366) (lf 113809185431691) (lf 113809185431691)) (lf 3288719403) (lf 44535523155985) (lf 66528305946681)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 16443154611) (lf 1761367) (lf 3162419)) (node (lf 85772310036618) (lf 1548349) (lf 761933) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 113260167282716) (lf 40133852274697) (lf 40133852274697)) (lf 127005338427527) (lf 15638077641) (lf 13429734148748914294828)) (node (node (lf 1187857) (lf 113261912113206) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 123709085573321) (lf 3187075)) (node (node (lf 87421443301511) (lf 16644874360) (lf 87421443301511) (lf 87421443301511)) (lf 828762948696850582) (lf 53332287348821) (lf 3522875)) (node (lf 1288046537603203086) (lf 105565801316524) (lf 193520556802128) (lf 3359091))) (node (node (node (lf 5033517067) (lf 117658348077086) (lf 5033517067) (lf 5033517067)) (lf 15637815465) (lf 5167996941) (lf 7584194609)) (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (lf 132504104607919) (lf 1728595) (lf 3457297)) (node (lf 31337759301653) (lf 35737953443865) (lf 123709622509781) (lf 3342663)) (node (lf 12953297049) (lf 1597507) (lf 1941733) (lf 3375485))) (node (node (node (lf 95118293049483) (lf 1597603) (lf 95118293049483) (lf 95118293049483)) (lf 7315234859) (lf 5436465223) (lf 1666395641519816786)) (node (node (lf 14161436819) (lf 933955) (lf 14161436819) (lf 14161436819)) (lf 92487031301390908245950482) (lf 6241853525) (lf 3473695)) (node (lf 1269787) (lf 136901614280857) (lf 8265118743802991411352) (lf 3391835)) (node (lf 352291) (lf 1876169) (lf 127558852821158) (lf 117657408552976))))) (node (node (node (node (node (lf 155659) (lf 136349106503696) (lf 155659) (lf 155659)) (lf 1466531) (lf 1630279) (lf 66527500755017)) (node (node (lf 43431850270731) (lf 15033172003) (lf 43431850270731) (lf 43431850270731)) (lf 11879686315) (lf 12322785372643846045710) (lf 8121131123)) (node (node (lf 10182981059645553156114) (lf 123159127523406) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3825639475) (lf 7852433429) (lf 3227941)) (node (lf 1946378251) (lf 7084382990303170461848) (lf 5570650139) (lf 3375457))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 30239724216359) (lf 5973286983) (lf 15906660523)) (node (node (lf 113811198713999) (lf 117659421818926) (lf 113811198713999) (lf 113811198713999)) (lf 3154436111) (lf 62127843434513) (lf 136904835801273)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 16443220149) (lf 1540278906820018198) (lf 3391797)) (node (lf 10478020865789331144716) (lf 4094074909) (lf 6510321693) (lf 3178861))) (node (node (node (lf 900812294652502150) (lf 131951865233436) (lf 900812294652502150) (lf 900812294652502150)) (lf 1384489) (lf 1663051) (lf 1080994217999302828)) (node (node (lf 10035389090457605750796) (lf 126456051843126) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 35737416572945) (lf 132505178595473) (lf 3326211)) (node (node (lf 118209782161559) (lf 136355548954736) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 53332287348761) (lf 3473729)) (node (lf 10671595673) (lf 35738222010417) (lf 15101272273) (lf 3309941))) (node (node (node (lf 11476787339) (lf 131951999451166) (lf 11476787339) (lf 11476787339)) (lf 3154468875) (lf 14027432139) (lf 132507057856721)) (node (node (lf 5570224147) (lf 13826023502) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 102158438002440724053245970) (lf 3326229)) (node (lf 10330573011789929414664) (lf 106115288719541) (lf 123709622509721) (lf 3342667)) (node (lf 12953264273) (lf 1630403) (lf 7047274567) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 98531217785703672605851654) (lf 136905372803303)) (node (node (lf 43432789811215) (lf 15436374118) (lf 43432789811215) (lf 43432789811215)) (lf 11879686285) (lf 114363102478534) (lf 8121131093)) (node (node (lf 99516339658901) (lf 131955220676686) (lf 99516339658901) (lf 99516339658901)) (lf 3825639445) (lf 14832836821) (lf 3162407)) (node (lf 2080595979) (lf 9150449853405299277976) (lf 190221015138330) (lf 3490145))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 88859811084653856798556166) (lf 7047159881) (lf 1859787)) (node (node (lf 96217938911367) (lf 126455514972206) (lf 96217938911367) (lf 96217938911367)) (lf 96218744414351) (lf 53331750363153) (lf 136904768684216)) (node (node (lf 47830836371463) (lf 15435874405) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828646) (lf 118211661586583) (lf 3506487)) (node (lf 8117414155484147122316) (lf 499741) (lf 123160135106716) (lf 3162479))) (node (node (node (lf 1812045835) (lf 10940039198) (lf 1812045835) (lf 1812045835)) (lf 7046832169) (lf 13893214411) (lf 843855)) (node (node (lf 11879456911) (lf 12885450816) (lf 11879456911) (lf 11879456911)) (lf 106114751783085) (lf 132505178546321) (lf 3514795)) (node (lf 100615985488007) (lf 35737953558569) (lf 66526963769429) (lf 3178821)) (node (lf 10671562897) (lf 175926222979120) (lf 1035953273856082082) (lf 3408249))) (node (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (lf 11611234443) (lf 15906513101) (lf 132506990739664)) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (lf 8855234388183685070992) (lf 116562394103954) (lf 3522841)) (node (lf 10330573028832560971784) (lf 106115288719513) (lf 136904298930389) (lf 3293523)) (node (lf 864778000343957648) (lf 630857) (lf 6913024039) (lf 86871082516496)))) (node (node (node (node (lf 1597579) (lf 10201096216) (lf 1597579) (lf 1597579)) (lf 1417385) (lf 127008023109831) (lf 136904835915945)) (node (node (lf 43433863667727) (lf 1335410) (lf 43433863667727) (lf 43433863667727)) (lf 8707709976289488486540) (lf 113813011087502) (lf 136355885383860)) (node (node (lf 17044108140563) (lf 14362124374) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 14832803989) (lf 3326251)) (node (lf 221195) (lf 172627352502298) (lf 794717) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005875314855) (lf 14564270279) (lf 129757540335786)) (node (node (lf 6420178585566483398790) (lf 105565330604086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 96218677297294) (lf 123709085573325) (lf 208914994659388)) (node (node (lf 87421443301523) (lf 933989) (lf 87421443301523) (lf 87421443301523)) (lf 101717107957911) (lf 118761685827734) (lf 3391803)) (node (lf 157232243359766) (lf 4362575901) (lf 53332555800657) (lf 3342703))) (node (node (node (lf 5033287691) (lf 10603749406) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 5436448843) (lf 1974385)) (node (node (lf 14027202705) (lf 123158187999296) (lf 14027202705) (lf 14027202705)) (lf 97318524493969) (lf 8855446076609906966672) (lf 3244301)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 53332287234073) (lf 3342661)) (node (lf 15100797073) (lf 12953559217) (lf 958565) (lf 3539321))) (node (node (node (lf 9887797121270329483274) (lf 12886237248) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288703019) (lf 8707854109071898132620) (lf 132506722107568)) (node (node (lf 14161207443) (lf 15436636262) (lf 14161207443) (lf 14161207443)) (lf 7717953587) (lf 6241820755) (lf 3359007)) (node (lf 14563877001) (lf 136901614297241) (lf 123709622395033) (lf 3490135)) (node (lf 1008911880117485712) (lf 1745091) (lf 128108608413863) (lf 105562780467216)))) (node (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 1876141) (lf 7896134315035445444742) (lf 9150634525732254580904)) (node (node (lf 96216999387271) (lf 105564793733166) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 53331750412361) (lf 1693419988130267224)) (node (node (lf 47830836387863) (lf 14362230870) (lf 47830836387863) (lf 47830836387863)) (lf 12685090997) (lf 48934106587159) (lf 3227955)) (node (lf 86871821664394) (lf 4362575925) (lf 6241755165) (lf 3178857))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298439) (lf 14027399305) (lf 16175177933)) (node (node (lf 26939175854093) (lf 117659958689846) (lf 26939175854093) (lf 26939175854093)) (lf 35737416622097) (lf 132505178595529) (lf 3195139)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 101167352135846) (lf 66526426882133) (lf 3350935)) (node (lf 10671579287) (lf 105565801316508) (lf 193520556769360) (lf 3391859))) (node (node (node (lf 80396297311661228071944203) (lf 123155906297886) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15637881001) (lf 7315529805) (lf 7584161873)) (node (node (lf 3422724115) (lf 131954281152576) (lf 3422724115) (lf 3422724115)) (lf 132503030849681) (lf 7718215763) (lf 3522833)) (node (lf 48929945346069) (lf 66524816023593) (lf 136903762043093) (lf 3457353)) (node (lf 15100780697) (lf 581699) (lf 2007269) (lf 3391869))) (node (node (node (lf 918828891648401546) (lf 13825064995) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702989) (lf 5436465167) (lf 1666395641519816754)) (node (node (lf 1220629) (lf 1597554) (lf 1220629) (lf 1220629)) (lf 100617462112403) (lf 7852466261) (lf 3490079)) (node (lf 2080612379) (lf 106115288604825) (lf 9150593986187843240088) (lf 3440987)) (node (lf 417827) (lf 1745101) (lf 1044962122311188646) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 85772107743256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1859747) (lf 47834058006599) (lf 66527500754985)) (node (node (lf 17043571204103) (lf 15033720928) (lf 17043571204103) (lf 17043571204103)) (lf 12684992683) (lf 114912858300615) (lf 66528306159669)) (node (node (lf 117108257235091) (lf 13825253454) (lf 117108257235091) (lf 117108257235091)) (lf 4094074931) (lf 14564368595) (lf 3260709)) (node (lf 1946378251) (lf 9150449853405433594008) (lf 190221686292554) (lf 3408225))) (node (node (node (lf 11208302727) (lf 10201481240) (lf 11208302727) (lf 11208302727)) (lf 56628540153895) (lf 7047028807) (lf 1941707)) (node (node (lf 96217938911371) (lf 123156980039726) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510375) (lf 62128917192781) (lf 136905574121688)) (node (node (lf 47830836371475) (lf 131956428636256) (lf 47830836371475) (lf 47830836371475)) (lf 9002857885867424759956) (lf 119311441748167) (lf 3359031)) (node (lf 10478164998020038606868) (lf 499765) (lf 123709890928797) (lf 3244397))) (node (node (node (lf 900812294652559497) (lf 10469916700) (lf 900812294652559497) (lf 900812294652559497)) (lf 3825541159) (lf 5302231115) (lf 925799)) (node (node (lf 10035389090457605750792) (lf 131953610063926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446953) (lf 132506252353741) (lf 3350935)) (node (node (lf 100615985488019) (lf 16643981426) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558581) (lf 66526426882121) (lf 3506497)) (node (lf 10671595665) (lf 1441187618913452080) (lf 123709823844560) (lf 3342709))) (node (node (node (lf 13624270987) (lf 10604134430) (lf 13624270987) (lf 13624270987)) (lf 10994466657705893576714) (lf 14832738507) (lf 132507057856689)) (node (node (lf 3422773267) (lf 14362001475) (lf 3422773267) (lf 3422773267)) (lf 132504104607913) (lf 118211795902611) (lf 3211543)) (node (lf 10330573028832560988180) (lf 101717107974297) (lf 136903762043081) (lf 3359055)) (node (lf 15100747921) (lf 1663171) (lf 7047274535) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 95667712540696) (lf 1597575) (lf 1597575)) (lf 1384611) (lf 118211393167559) (lf 132506789404873)) (node (node (lf 43433863553039) (lf 16107044899) (lf 43433863553039) (lf 43433863553039)) (lf 15906250925) (lf 936862535504150670) (lf 8121131061)) (node (node (lf 117110136316053) (lf 13825359950) (lf 117110136316053) (lf 117110136316053)) (lf 7852204085) (lf 16443449557) (lf 3309863)) (node (lf 2080595979) (lf 4094058539) (lf 1810525) (lf 3514795))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 7047028745) (lf 1859755)) (node (node (lf 113810124955783) (lf 131953073193006) (lf 113810124955783) (lf 113810124955783)) (lf 96768768688294) (lf 62128917192721) (lf 7852499005)) (node (node (lf 47832447049751) (lf 15436914790) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828630) (lf 118761685926086) (lf 3522871)) (node (lf 1302559) (lf 4362575925) (lf 123160135041180) (lf 3211631))) (node (node (node (lf 2885787659) (lf 95668115193886) (lf 2885787659) (lf 2885787659)) (lf 7046897705) (lf 13893197963) (lf 843823)) (node (node (lf 14026940559) (lf 13087801408) (lf 14026940559) (lf 14026940559)) (lf 97318524526737) (lf 132506252353681) (lf 3547567)) (node (lf 118208171532423) (lf 35737953558553) (lf 53332287332377) (lf 3195205)) (node (lf 12953313433) (lf 1441187618913452080) (lf 827491) (lf 3424633))) (node (node (node (lf 15944059559947) (lf 12214255651) (lf 15944059559947) (lf 15944059559947)) (lf 11745452171) (lf 14027432077) (lf 132506990739632)) (node (node (lf 14161191059) (lf 1876035) (lf 14161191059) (lf 14161191059)) (lf 8855301943827363070096) (lf 117661905731730) (lf 3391773)) (node (lf 12416393367) (lf 136902151184567) (lf 123709622493337) (lf 3359063)) (node (lf 1008893188419813520) (lf 11953940565911115726914) (lf 6912794663) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (lf 1482921) (lf 118211393151111) (lf 136905372803273)) (node (node (lf 81605370723237347941498886) (lf 16643981347) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1433647) (lf 1712209) (lf 134705476960436)) (node (node (lf 30238247673875) (lf 15369683030) (lf 30238247673875) (lf 30238247673875)) (lf 12685058227) (lf 16443416725) (lf 3211569)) (node (lf 87421711769747) (lf 172627352436762) (lf 6510321693) (lf 3228003))) (node (node (node (lf 13745036271623) (lf 10469531676) (lf 13745036271623) (lf 13745036271623)) (lf 100617059360903) (lf 15638012103) (lf 1941613)) (node (node (lf 7600770206283894702214) (lf 12214362166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1450033) (lf 132505178595533) (lf 208914457788476)) (node (node (lf 100615582834835) (lf 1876082) (lf 100615582834835) (lf 100615582834835)) (lf 101717107859607) (lf 118211594469526) (lf 3440955)) (node (lf 157232243359758) (lf 106115557138589) (lf 1585320401323098192) (lf 3457393))) (node (node (node (lf 2885902347) (lf 13087522846) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 6241755211) (lf 7584194665)) (node (node (lf 7674638247921714299016) (lf 12885729344) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 8855446076609906933904) (lf 3326221)) (node (lf 7895918115861830975622) (lf 35737953542169) (lf 66526963769369) (lf 3162439)) (node (lf 15101075615) (lf 12953526449) (lf 1876195) (lf 3187075))) (node (node (node (lf 95117487743115) (lf 1597475) (lf 95117487743115) (lf 95117487743115)) (lf 4094009387) (lf 1695823) (lf 1085497268139327664)) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 7852433491) (lf 3408159)) (node (lf 14564139161) (lf 106115288703129) (lf 136904298930329) (lf 3539287)) (node (lf 1335331) (lf 1679561) (lf 127008828350631) (lf 13087408144)))) (node (node (node (node (lf 1543626759) (lf 10201374744) (lf 1543626759) (lf 1543626759)) (lf 1876149) (lf 8486430125394151096454) (lf 9150666052578913616040)) (node (node (lf 113809185431687) (lf 11677491246) (lf 113809185431687) (lf 113809185431687)) (lf 3288719375) (lf 44535523123217) (lf 1693419988130267192)) (node (node (lf 30238247673863) (lf 136353804124246) (lf 30238247673863) (lf 30238247673863)) (lf 12416622741) (lf 1540279456911474758) (lf 3277107)) (node (lf 1286173) (lf 4362575917) (lf 761885) (lf 3211625))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 15638143177) (lf 16175177901)) (node (node (lf 44533509398541) (lf 123157516910646) (lf 44533509398541) (lf 44533509398541)) (lf 62126769446959) (lf 114912858284177) (lf 3227907)) (node (node (lf 118208171548823) (lf 15435972710) (lf 118208171548823) (lf 118208171548823)) (lf 101167352135830) (lf 48934106603545) (lf 3375425)) (node (lf 10671546511) (lf 105565801250972) (lf 1585320401323098192) (lf 3424627))) (node (node (node (lf 9597722763) (lf 10604027934) (lf 9597722763) (lf 9597722763)) (lf 15637749897) (lf 5436448781) (lf 7584161841)) (node (node (lf 5570207763) (lf 12885835840) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 7718232147) (lf 3178773)) (node (lf 48929945346057) (lf 66524816023577) (lf 119311441764505) (lf 3162443)) (node (lf 12953297041) (lf 614467) (lf 1892455) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 13825761358) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 5302214727) (lf 1666395641519685682)) (node (node (lf 15944596496403) (lf 16643981379) (lf 15944596496403) (lf 15944596496403)) (lf 819754100241744018) (lf 5973385237) (lf 3522847)) (node (lf 2080612379) (lf 136902151184553) (lf 9150593986187843141784) (lf 3490139)) (node (lf 811043) (lf 1876173) (lf 127558852591782) (lf 126453501706256))))) (node (node (node (node (node (lf 1138823) (lf 86871619387416) (lf 1138823) (lf 1138823)) (lf 368681) (lf 56630687899719) (lf 66527500509225)) (node (node (lf 43431850270727) (lf 1876003) (lf 43431850270727) (lf 43431850270727)) (lf 15906218155) (lf 114912858300559) (lf 7852679253)) (node (node (lf 99516339626131) (lf 15369617486) (lf 99516339626131) (lf 99516339626131)) (lf 7852171315) (lf 14832804051) (lf 3309861)) (node (lf 237595) (lf 9150418326558640242840) (lf 190221686292506) (lf 3440993))) (node (node (node (lf 10134610055) (lf 136349643374616) (lf 10134610055) (lf 10134610055)) (lf 30239724199943) (lf 4899528713) (lf 1941675)) (node (node (lf 113810124955787) (lf 11677769774) (lf 113810124955787) (lf 113810124955787)) (lf 97318524510351) (lf 53331750395921) (lf 136905574121656)) (node (node (lf 47832446984211) (lf 15033319520) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 119311441748119) (lf 3408183)) (node (lf 10478164998020038606860) (lf 4094009373) (lf 123709890863261) (lf 3309933))) (node (node (node (lf 1138699) (lf 136349911810076) (lf 1138699) (lf 1138699)) (lf 7046766631) (lf 5302214667) (lf 925775)) (node (node (lf 10035389090457605734408) (lf 12214747190) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 62126769446929) (lf 132505178579089) (lf 3449251)) (node (lf 118208171532435) (lf 31339772813337) (lf 48934106505241) (lf 3522881)) (node (lf 12953313437) (lf 175926223011896) (lf 1859683) (lf 3252619))) (node (node (node (lf 11476885643) (lf 136350046027806) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 15906480331) (lf 132507057660081)) (node (node (lf 5570256915) (lf 14362894422) (lf 5570256915) (lf 5570256915)) (lf 132504104607889) (lf 117661972979906) (lf 3424537)) (node (lf 84628054252196339615170568) (lf 136901614297269) (lf 119311441666201) (lf 3211601)) (node (lf 15101075609) (lf 1728707) (lf 57731273252903) (lf 83572547584016)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 127007486189767) (lf 132506789404841)) (node (node (lf 43432789794827) (lf 16107462768) (lf 43432789794827) (lf 43432789794827)) (lf 15906349229) (lf 114363102478478) (lf 112434528969722038816768052)) (node (node (lf 954862087250813074) (lf 136353267253326) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852236853) (lf 14564368533) (lf 3244331)) (node (lf 253979) (lf 4094058523) (lf 6510321749) (lf 3539297))) (node (node (node (lf 13355901063) (lf 95667980976156) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 99135754527527676485877768) (lf 15235375275)) (node (node (lf 113811198697607) (lf 11677876270) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688270) (lf 101553901350691461298487368) (lf 208914994790492)) (node (node (lf 47832446984199) (lf 16107044965) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501730326) (lf 972895731106496662) (lf 3211577)) (node (lf 17044242358287) (lf 35738221912093) (lf 121510263619740) (lf 3244399))) (node (node (node (lf 5033271307) (lf 100066161770526) (lf 5033271307) (lf 5033271307)) (lf 11879653543) (lf 927853687049044106) (lf 647215)) (node (node (lf 11879456905) (lf 113262583201856) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 8265082710607389065360) (lf 3383707)) (node (lf 118209782210711) (lf 66524816023607) (lf 66526426865689) (lf 3227973)) (node (lf 15100797081) (lf 106115557171377) (lf 860261) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 12215148598) (lf 24740957921293) (lf 24740957921293)) (lf 783720904639398026) (lf 15906611405) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 1876163) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 1744981) (lf 3490077)) (node (lf 14563877015) (lf 101717107875993) (lf 136903762026649) (lf 3408215)) (node (lf 1008911880251736208) (lf 1646787) (lf 128108608643271) (lf 95667175669776)))) (node (node (node (node (lf 1597587) (lf 113259898847256) (lf 1597587) (lf 1597587)) (lf 1876137) (lf 127007486173319) (lf 136905372803241)) (node (node (lf 96216999387275) (lf 16644333688) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349415) (lf 53331750412365) (lf 2039929)) (node (node (lf 17044108140551) (lf 126458199326806) (lf 17044108140551) (lf 17044108140551)) (lf 12148170901) (lf 9003002018649834406036) (lf 3244337)) (node (lf 87421711769739) (lf 172626681348122) (lf 761941) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 14564335817) (lf 7315497005)) (node (node (lf 7600842263877932630150) (lf 13087719478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622125) (lf 114912858316945) (lf 3162371)) (node (node (lf 118207768879251) (lf 16643981413) (lf 118207768879251) (lf 118207768879251)) (lf 100617327796375) (lf 1777753) (lf 3506491)) (node (lf 157232243326990) (lf 106115557073053) (lf 193520556802136) (lf 3482023))) (node (node (node (lf 5033385995) (lf 113260301500446) (lf 5033385995) (lf 5033385995)) (lf 12416589993) (lf 7315497035) (lf 7584194641)) (node (node (lf 1204243) (lf 15369502784) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 8855446076609772716176) (lf 3244303)) (node (lf 1253401) (lf 66524816023605) (lf 66526426767385) (lf 3211591)) (node (lf 10537345169) (lf 106115490054320) (lf 1908965) (lf 3219847))) (node (node (node (lf 112709673787531) (lf 1335363) (lf 112709673787531) (lf 112709673787531)) (lf 3020251149) (lf 5436465227) (lf 64329148424243)) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (lf 7717969971) (lf 5704933397) (lf 3440927)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 136903761928345) (lf 3359067)) (node (lf 319523) (lf 1745097) (lf 127558852821190) (lf 113259361976336)))) (node (node (node (node (lf 2617434119) (lf 15369175064) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073954) (lf 8486466154191170060422) (lf 1941731)) (node (node (lf 96217938927759) (lf 13087653934) (lf 96217938927759) (lf 96217938927759)) (lf 3154468903) (lf 62128917192783) (lf 1693419988130136120)) (node (node (lf 47830433718279) (lf 15033213024) (lf 47830433718279) (lf 47830433718279)) (lf 16443187381) (lf 1540279456911474710) (lf 3309875)) (node (lf 51129237069845) (lf 4362575901) (lf 6510321749) (lf 3309929))) (node (node (node (lf 756688309946753158) (lf 15369207836) (lf 756688309946753158) (lf 756688309946753158)) (lf 8486285992611741450374) (lf 15638012041) (lf 15906480301)) (node (node (lf 44533509398537) (lf 12214640694) (lf 44533509398537) (lf 44533509398537)) (lf 62125695688721) (lf 132506252353743) (lf 3260675)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 101167352037526) (lf 53332287348809) (lf 3408193)) (node (lf 87421577519247) (lf 103915929829532) (lf 15101305049) (lf 3506547))) (node (node (node (lf 13624254603) (lf 15369224222) (lf 13624254603) (lf 13624254603)) (lf 1400875) (lf 7315628109) (lf 7583965233)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 63227757748243) (lf 3227925)) (node (lf 48932092846103) (lf 66524279021593) (lf 123709622509769) (lf 3195211)) (node (lf 15100780689) (lf 680003) (lf 7047274595) (lf 3441021))) (node (node (node (lf 1171471) (lf 14362001443) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 5302214671) (lf 1666395090623021106)) (node (node (lf 29139004497941) (lf 16644595832) (lf 29139004497941) (lf 29139004497941)) (lf 98968060313746) (lf 7852499029) (lf 3178789)) (node (lf 1946378259) (lf 136902151184537) (lf 9150593986187708924056) (lf 3539291)) (node (lf 1368227) (lf 1876181) (lf 127008761233574) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafe15f82c71135 0xafc3f782bd0fe5 0x19143238908857f 0x22ac05187fc928f) (w 0x10024a4c6450c92 0x10c4247494b886e 0x1924455494d8926 0x1934456494f9276)) (q (w 0x1bca4a7c94f0c8a 0x254e39e89518fca 0x155441049558366 0x25663f2873c92af) (w 0x250c49285551045 0x25760c781b292b7 0x123a4afc0630165 0x1d1a4b0c0a3096e))) (q (q (w 0x258e1e587478d9a 0x255e49f89571245 0x1bec1e586cb0e89 0x259e3e787cc92cb) (w 0x25ae34e89698e82 0x10024b6c4370afd 0x1f3c3c345678ace 0x16ec4b8c7cd12df)) (q (w 0x25443c149738d3e 0x1f224bbc1b712eb 0x25d42dd49798fca 0x1cc63f2873092f7) (w 0x12b43fe497d8f06 0x12b43f5497f9276 0x1e04383498190c6 0xfb44c1c20b0ea2)))) (q (q (q (w 0x261e4bd81b2930b 0xcf24bcc9790e49 0x95430e49898686 0x263601384909317) (w 0x12444c7c4631295 0x12dc25e84009323 0x1bf636686fc9327 0x124a4cac5951085)) (q (w 0x4b44ae49978806 0x266e1cf88429333 0x16ea4cec1110679 0x504299499f895a) (w 0x268e0c781b49343 0x12424c8c9910925 0x1f5438c49a58982 0x82c17c86ff0e33))) (q (q (w 0x26a60a781c0934f 0x186a4d5c34f0655 0xf124d6c4350be6 0x11ac33649af8742) (w 0x9402149b18ce6 0x10c421b85329367 0x107425a8400936b 0xc4c17e49b78862)) (q (w 0x26e6398873c85fb 0xe841e389bb8722 0x7640ed88d2937b 0x2706305866c937f) (w 0x1b7a4e1c4bf0cd5 0x8dc2fc46df8f8e 0x271e2b486aa938b 0x27263ed87dd0f09))))) (q (q (q (q (w 0x220400c49cb8b72 0x2c445c49cd91ce 0x29400c49cf9132 0x274644c88b710de) (w 0x1e2a4e9c6cf0fb1 0x275e3a289d58f1a 0x1b1c39449d98b72 0x1bca4edc32f0e53)) (q (w 0x25d42dc46f393a6 0x1f6c3ee873e93bb 0x1dda4f0c3c913bf 0x27963c189e38fca) (w 0x1cca4f3c6cb0e6d 0x27a637a87338fba 0x1f624f3c9e70ef9 0x27641e449eb93c6))) (q (q (w 0x2334439801893db 0x2214475801890e7 0x1b843d88704910b 0x122a4f7c1010416) (w 0x15742b349f18826 0x221405389028acf 0x240c05888a493e7 0x27de259840093eb)) (q (w 0x1a7a392c7e50e49 0x1c9439e49f992d2 0x1caa4fec32f13f7 0x1f3c3b849ff8d96) (w 0x1484501c6f71403 0x281e3f2876c940b 0x1ca437b4a098f92 0x1bec4ff83309417)))) (q (q (q (w 0x22dc4378018941b 0x22ec1a7891c90df 0x8dc1a04a0f91a2 0x22ec2a088c89423) (w 0x281c3c14a13917a 0x285e3ee87da942b 0x1aa237dc6cb0df5 0x25643b64a198ad2)) (q (w 0x234c1a789288edb 0x1f5c3804a1b917a 0x16e2397c20b0e5e 0x87a365c6cb0f16) (w 0x2c4157478b8596 0x2454440821e943b 0x287e3a583ec9103 0x2886431864710ad))) (q (q (w 0x288e324864d0c11 0x236c512c647119d 0x82c3628708944f 0xfb418589828d8b) (w 0x1e2e168878a8e13 0xd024c1c9d70791 0x702514c1ff0406 0xf9c29a4a2b814a)) (q (w 0x2c40e04a2d87c6 0x28c616c83d6945f 0x1c9a519c1d5100d 0x2c440b4a358e66) (w 0x1f943b24a37901a 0x28e63ee87788ecb 0x28f62c38a3b8ede 0x6c251fc4130921)))))) (q (q (q (q (q (w 0x245a0d8c7750dfa 0x17f2520c9190c16 0x22b2521c22f0c1e 0xcea522c8ab0c16) (w 0x2ca523c1ff0406 0x2926248848b00ca 0xcea525c3e3083d 0x28140db4a4d862a)) (q (w 0x23cc32288f6949f 0x8dc526878a94a3 0x8dc2fe478b948e 0x293611b82b2948f) (w 0x294e430864b10ad 0x210252ac4dd1279 0xe7c4224a57873e 0x296e26e88dc94b3))) (q (q (w 0x233a52ec3b3105d 0x298644d8a5f8c9e 0x298e1f183e90bfd 0xb3c33882870559) (w 0x25940db4a65897e 0x294c3058a2094cf 0x24dc397836094d3 0x21ac44f801886c3)) (q (w 0x28b451480188e5f 0x2404325891690d7 0x238c43e80189453 0x29ae16789b090fb) (w 0x112c134863f0c65 0x29b627285308c7f 0x7fc11f4a6f8aba 0x19b421c861a847f)))) (q (q (q (w 0xc6417f4a718ce2 0x8b416882b094e7 0x21840bd884094eb 0x175c2ed86a694ef) (w 0x10dc21e867294f3 0x10dc23184d694f7 0x1ed253ec4910926 0x150445846c98d92)) (q (w 0x167441e47b59146 0x1764235864294ff 0xfdc1fd84d69503 0x2a1620b84909507) (w 0xe161c482150709 0x1ef21c4c2bb0795 0x1f943dc47bd8f9e 0xba2544c73d150f))) (q (q (w 0x277c1e34a8b84ae 0x277c3594a8d8d66 0x1eec3ee8726951f 0x1ee64e987b89523) (w 0x1f7a2dec9710b79 0x1b1e3e686b30d8e 0x1abc3e6ca170f95 0xb6433649d38d3a)) (q (w 0xf1c4dc83929527 0x2a5e3ea86b6952b 0x2a6610580050dfe 0x219a54dc5550d3d) (w 0x1f743dd4a9d8d06 0x1ae435b80048f77 0x1ae62188a4a8d6f 0x19f254fc02f0921))))) (q (q (q (q (w 0x28d41984aa18d06 0x1ae42474aa38722 0x7143fc46b98926 0xd3c4134aa59076) (w 0x26e41e34aa7869a 0x2aae4dc83949553 0x2ab617283bf07ad 0x226a557c213042a)) (q (w 0x1002558c899069e 0x1b3439c4ab38976 0x1ce61a98a9a8d9b 0x172a2dec5550b7a) (w 0x1f622e5c2050baa 0x11342494a9b8e62 0x19c421c84ce956b 0x25c43504ab78cda))) (q (q (w 0x88412f82b29573 0x28d651a832a9577 0x23fa55ec34f10a1 0x19fa55fc8cd069e) (w 0x27ec1964ac185ee 0xa241574ac3878e 0x93c1574ac5850a 0x2b2617b8392958f)) (q (w 0xe42565c36907ad 0x18343354acd8d9a 0x2b4631a866a959f 0x201a3aec7d50eb9) (w 0x12fc2e24ad383ce 0x2b4058872e95ab 0x2b6630085fa95af 0x2b6e45682bb0ffd)))) (q (q (q (w 0x2b6a56ec295057a 0xbbc19e4adb857e 0x2b861a988de95bf 0x2b8e056802d0381) (w 0x14c420685590801 0x10342994ae58a6a 0x12142994ae78abe 0x100428285070b8a)) (q (w 0xcf2574cae715ca 0x124a575c23f04a2 0x1842474aed8826 0x2bc61d5883295df) (w 0x2bce01680310a69 0x123a57ac50b0801 0xc42494af78162 0x2bee10c82ec95f3))) (q (q (w 0x19ac33882590c35 0x15642af840095fb 0xd4c19f88b295ff 0x105429a4b018686) (w 0x2c1625f86709607 0xe2a583c5710801 0x141c2004b098426 0x1aac18f86949617)) (q (w 0x152434f4b0d8d4a 0x1862588c683161f 0x2c4e35286a904b6 0x27da58ac26d0565) (w 0x2c424949f78972 0x2c6625f848a962f 0x62575caeb0681 0x1ad2405c8151016))))))) (q (q (q (q (q (q (w 0x1b3e3678b1b8fb2 0xfb40028a970e95 0xbc417a8a988e97 0x8361068018952f) (w 0x2c3258ec4c90801 0x20ea58fc6a50bb6 0x10cc20d4b21830e 0x260e4c185b69647)) (q (w 0x16ae2d583fb0b59 0x16da2d6c5671341 0x96c35449a18a86 0x280c28f4b258d4a) (w 0x2ca64ba85b6964f 0x172a595c11b0365 0xbec19e4b2d8bea 0x2cc63ee86f4965f))) (q (q (w 0xe841c989e90369 0xdc1af81689667 0x1114223874a966b 0x10e421885fc966f) (w 0x2cee4f483949673 0x14c259ec17b1656 0xecc1e34b3f8ac2 0x27e64fc83c69683)) (q (w 0xfdc2e281df09a1 0x1b3c3bb4b4387f6 0x14a428b46cf8b0a 0xb943364b458a56) (w 0x2d263058672968f 0x2574598cb310ef1 0x10025a5c18f0b12 0x19ca2b9c5730ada)))) (q (q (q (w 0x1a845a6c2b50c02 0x2c1a5a7c35d0796 0x131458e4b078ad6 0x10042358632963b) (w 0x6d25a8c437131e 0x22c250897b92f6 0x2d560bd81b296a7 0x16225abc4130a69)) (q (w 0x2b1c1594b598b26 0x12440148a48958f 0x2bbe0348aee96b7 0x161c5aec9e50b6d) (w 0x19e43c687be96bf 0x1cec3b14b618efa 0x2d8e00284490d86 0xcb24ffc9ff0ee5))) (q (q (w 0x2d960d98a0b9416 0x1dc63b8896f0b6d 0x147c4b7ca03036d 0x281650281b296cf) (w 0x2da6119860f0bf1 0x1f6c3ee87850b6d 0x43608681768fb7 0x20323a9c75307d9)) (q (w 0x277c35a4b6b8286 0x2dbe1d083c716db 0x226a5b8c4950b71 0x71c44d4b738742) (w 0x1dce3c6877296eb 0x2dde3c787471681 0x14c2396c7490e59 0x122a5bcc52d005e))))) (q (q (q (q (w 0xac2454b7b892a 0xeac1c94b7d891e 0x2e06017849296ff 0x14b25c1c4bf16f9) (w 0x16e25c2cb79083a 0x2844264b87893e 0x122c5be841e9713 0x16e44ba81b4883f)) (q (w 0x2df62b08b1292eb 0x8fa5c5c5610b89 0x2e3619d833d005a 0x16e25c7c4ad0b71) (w 0x272c35a4b9193ca 0x2e5609681b29727 0x2e5e237846b0b89 0x2e663f781e91135))) (q (q (w 0x147a5cdc257067d 0x3cc19e4b9d9402 0x17e412886aa973f 0x8cc2fc4ba18c26) (w 0x1d3e3a783ec9747 0x16125d2c7830b6d 0xc420d4b5d96ba 0x17fa5d3c5f70bf2)) (q (w 0x262c2ff4ba9882e 0x182c352498b8bee 0x2eb601484909757 0x226a5d7c443083d) (w 0x107a5d8c36d1682 0x10044fb8bb38896 0x2ede52e889a976b 0x16225dcc2550c31)))) (q (q (q (w 0x50c2bf4bbb831e 0xfb25dec52d0a6a 0xd741e347518ea2 0x2f064b8869a977f) (w 0x1df25e1c5611709 0x25643bb477d8f1a 0x2f16096832c92b3 0x16da5e3c0a109ad)) (q (w 0xd745b54b7796ee 0xf1a558c89b1562 0x2f263508b6b92d2 0x19b25e5c39907ad) (w 0x180434d4bcd8c02 0x2f46209852c979f 0x19aa5e9ca9b0d65 0x7044264bd58c16))) (q (q (w 0x2f661ae89f897af 0x6d452e808b1731 0x1f743ec86f50d66 0x161c3bb87790fca) (w 0x6d23bbc82f02fa 0xdb435447798116 0x172e1f485ca8fcb 0x2cb2129c2531365)) (q (w 0x80c17f49b387c6 0x8f60ff823c85ff 0x1a52274c3e709d1 0xf8c20d46958bb6) (w 0x13ae1f384ea8837 0x113a137c20104dd 0xf9c273444f87ca 0x13b61f384ec89cf)))))) (q (q (q (q (q (w 0x26b2120c1ff0481 0xf8c20e49ad8bae 0x1a4e2ed8692883b 0x263a4a4c949128d) (w 0x175c30c498f87ca 0x18762eb861c8c33 0x186a321c5d90c85 0x80c17e461b8bae)) (q (w 0x29ce1018a7285fb 0x2b5a56dc3c115b5 0xf8c5914ad7814e 0x9960fc82649647) (w 0x1122304c5cf0c11 0x174c347444987ba 0xbe60fd82f88d1f 0x138a31cc5d10c71))) (q (q (w 0x7dc11544e387be 0xf6e1ed840a8457 0x288a205c1fd0b91 0x4dc53745c98b9e) (w 0x29be0528b149447 0x269a4dbc3e3136d 0xf3c3c549a783f6 0xd8644a8360879f)) (q (w 0x2d0a3c5c35d1601 0xf745b14b018b4a 0x2b965168ae4965b 0x2ba259bc3dd166d) (w 0x1b040024ae9945a 0x1b0e36180048d83 0x1235dc6bb0009 0x1afc00246bd8d7a)))) (q (q (q (w 0x16e368805a800b 0x82a35fc6ff0415 0x1c0c10546d18e02 0x1c06382820a8dff) (w 0xc42105c7070415 0x1d341f643118e46 0x10be3ad842e87db 0x1942381c7af0ca1)) (q (w 0x1ecc32847058f5a 0x19463d586508e0f 0x16a376c7dd0dd9 0x1f74188405b8fba) (w 0x1b9e3e786e68623 0x10ba36cc7b70db1 0x1e34374442f8f6e 0x1bbe3c686ee8dd3))) (q (q (w 0x1baa36dc7490db5 0x1d2437846eb8e92 0x1c8e3ea87908de3 0x1c2a3a4c7d50ea9) (w 0x1f54328470b8faa 0x1d363eb87928ca3 0x1aea3aac7d70ebd 0x1f5c36846bb8fae)) (q (w 0xfb63eb83ec8da3 0x1c6a3adc7c70f29 0x1f1c35e471b8f8e 0x1bfe3e386fe8d7b) (w 0x123a7c7c70e9d 0x1ec438040058f62 0x1d7e3c087688e03 0x1b023b4c7810ed5))))) (q (q (q (q (w 0x1e043a846c18f02 0x1b5639d86d48ea3 0x1c4a371c73b0dc5 0x1cec39047138e76) (w 0x1b0e39d86c28e43 0x620ffc1ff0031 0x81400c42118422 0x7d60fa8018840b)) (q (w 0x62100c2010031 0x83c00c42038406 0x1cee43b8018841f 0x623b5c84b0031) (w 0x224c00c47819116 0x1e4644780188f1b 0x623c9c82d0031 0x1fb400c4795912e))) (q (q (w 0x2e005821e8033 0x87a008c011043d 0x21e410f4015802a 0x17341f0840a843f) (w 0x1eae12a89ac8817 0x7d2102c3e90409 0xf6439d41f590ea 0x87e477821e8e77)) (q (w 0x1e023b5c8550ed5 0x23ec3c6478191e6 0x1e4647b87908f1b 0x1e523c9c8370f25) (w 0x1fd400c479591fe 0x151429d87508033 0x1eb6201848a8a77 0x22623d7c18716fd)))) (q (q (q (w 0xccc17e47b1829e 0x44005820285fb 0x21340c78b2a8667 0x1ece0ed81c9101a) (w 0x169c2c38187105d 0xd745a047b78b1a 0x1f3e23786708f8f 0x26123eac35d0795)) (q (w 0x1c7a302c6030c0a 0x138e17c84e30ed2 0x1c7e00480f315d5 0x6d23b4c7470791) (w 0x282428f47d79662 0xec436247dd8d3e 0x1ad44f585888fdb 0x1fd61d5859d030e))) (q (q (w 0x2efa3d8c7b11099 0x2db41e4482d8742 0x21d636187989097 0x21de35a86f30369) (w 0x21e61e589690d41 0x19c433582b50c02 0x54005872e9117 0x240cc488f8022)) (q (w 0x20bc0be8b2a9127 0x225e0f381e1101a 0x19c43bf82b50ed1 0x26224d6c5890c6a) (w 0xad44254b4385de 0x182c33586730c6a 0x1bdc2a48b9c96c7 0x2e661a18bca96ff)))))))) (q (q (q (q (q (q (q (w 0x2e760a481510e5d 0x14d25e5c24f0675 0x1ee43574bdb8832 0x138459b4bdd8cf2) (w 0x2f862c3858917bf 0x147a5f1c9eb0b0d 0x152408d85871476 0x4843ee4be589ba)) (q (w 0xddc1be888e8fbb 0x2cc42c34be79152 0x20340be8b2b17d3 0x2fae0ea81e7109a) (w 0xeac0c38be30d65 0x1a0c5f7c4dd17db 0x1aca5f8c8af1162 0x191c4504bf38756))) (q (q (w 0x2fc44518bf597a2 0x142c2c688ad129e 0x10042d2882f0a0e 0x21325fbc89f1152) (w 0x1894247895d037a 0x18d435787e30dfa 0x2b9425f811115fa 0x16345f888a3170a)) (q (w 0x169441785070a16 0x100445788b10d06 0x2fc65fb889f1152 0x20bc2c68bef1145) (w 0x22bc45886830b4a 0x2fbe44f88a90802 0x11fc17b81b90f61 0x1b344f185890f5e)))) (q (q (q (w 0x1acc3f187d90dfa 0x44434183ab030e 0x2f4429888a10f63 0x142c2c68bf117de) (w 0x22c42d2882f0a0e 0x227c4548401115e 0xbdc5d8889897df 0x1dfc3a386cd0f5e)) (q (w 0x2ec61a181870b0e 0x20bc2c688a309ba 0x2fbc35488af0b4a 0x22a4200850b0a22) (w 0x19dc2c34bf1913e 0x2c4a5fbc6b30f5e 0x2fd645488ad17ea 0x2f9c1ea863d0ce1))) (q (q (w 0x1ebc33b86b297f3 0x1cf439f8731142e 0xeac5fc889b078e 0x2f0c25f83431762) (w 0x16345f88bf51756 0x22bc2d2882f0a0e 0x142c2888bef0d52 0x2ec644f88a90802)) (q (w 0x46c28f876d0795 0x2034426854906ba 0x76c0e482bf1136 0x147a3b6c1df03c2) (w 0xbdc5b241b18362 0xecc4f086b297df 0x20324f0c6830b3a 0x1f8c0f287470f8e))))) (q (q (q (q (w 0xecc4f086b3057e 0x1f1e341889b0b3a 0x2dfa5f8c1110a65 0x137444b8b7f8236) (w 0x79c40681d5109a 0x2fd601481fe912f 0x1f724cec2ef1339 0x1b1c34f47dd86a6)) (q (w 0x1a0c2ce83b30d8f 0x2fee340867897f3 0x2d9a3cfc7510f3d 0x6c25fec5490236) (w 0x1fbc08d808b02fa 0x7540f4882f109a 0x49459b41b183c2 0x162c23e85230256))) (q (q (w 0x1bd437b8a391402 0x20bc045817d036a 0x73c0ed87ef109a 0x15242a2880d03ca) (w 0x14722a2c869114e 0x28e4500858b08fa 0x5f40da86f50dee 0x1fbc426882f0116)) (q (w 0x15140f281cf03b6 0x213408d851e8a8b 0x1d443d34bff940e 0x300e13f8c018c72) (w 0x1b44602c79d0c11 0xb0416183ad180f 0x1f241e583c70d3a 0x21d42054c098e7a)))) (q (q (q (w 0x45c089818d10eb 0x2a1c0db81b50cf2 0x22c3258c0912a2 0x2a3a604c68306ba) (w 0x20bc52e8b410b3a 0x1a0c604884d0392 0xd74434889d114e 0x14742f48678951f)) (q (w 0x302e032872e9813 0x20ba606c08b17f9 0x15240d84c0f8f8e 0x21320d8c1e7101a) (w 0x77c0e487ef181a 0x15241ae8bf9105e 0x6c444d8545101a 0x16743d841b189ba))) (q (q (w 0x7843d8c82f0a8b 0x304e1d083c69823 0x6cc60ac9510e7a 0x30664268c17831e) (w 0x2ac460c81c90f61 0x14c40888c111136 0x6c645081b11146 0x1db441788970f8d)) (q (w 0x253a3b6c8ad09ba 0x2b543b688a317a2 0x16742c341b18362 0x6d437a8a390edb) (w 0x20bc426808b02fa 0x7a40f081d50fde 0x2ec445881b109b2 0x227c454840109de)))))) (q (q (q (q (q (w 0x303a3d8c8a1115e 0x18ca558c8ad1602 0x97c22185c70c6a 0xe542c586790d62) (w 0x1ccc51c87bb142e 0x13343f787790dea 0x1a0c0c783a11562 0x2ac6426889b1142)) (q (w 0x194c5fc8557151d 0x20343f784d106ba 0x7240e781d3105e 0x22843d8889b1562) (w 0x22c40d884d90b8a 0x22a420084ef1762 0x2fca268c8af113e 0x5f4341859d17c6))) (q (q (w 0x7840ea882f109a 0x2a3e22b8b2c8f63 0x1ac404080850226 0x285c0da895d0b16) (w 0x1cfc406895113c6 0x20bc1e481db0e7a 0x1a0c3e3818f0742 0x11d4426889b10d2)) (q (w 0x171426082bf0fde 0x303a558cad5115a 0x22b43d88ab10392 0x6c426c84d115aa) (w 0x227c454840109de 0x6c65d888af1162 0x2ffa268c59d17d9 0x1a7c41787c90392)))) (q (q (q (w 0xd7426e868317f2 0x1ac23d8c8971136 0xe844fc4ab1942e 0x1ec44064b0186ba) (w 0x14dc2ac856d1146 0x227c45484010362 0x228a0d8c8af1162 0x136429847b189ba)) (q (w 0x2fb632388ac97c7 0x18f43364bf99142 0x303e5f383d517ff 0x724426818f0ef1) (w 0x285c359859d105e 0xf1c39e873f12a2 0xd0c607889b0742 0x2eac30586810d56))) (q (q (w 0x304632588aa981f 0x13343f788a1181e 0x15ac5d885c517f2 0x6c444f88a90802) (w 0x303e34086a897f3 0x30660d989e90f5d 0x306e0be811905ee 0x14242688bd10f61)) (q (w 0x22641b686a90d02 0x2034417884d1836 0x15ac0f381e103aa 0x16740c38bf68f63) (w 0x25742098bf097ef 0x7243d9884d1146 0x278c50b8bf7105e 0x1cf439f89510e62))))) (q (q (q (q (w 0x226c15f83a10792 0x22b42b5894f0f62 0x22bc5fc8ad50982 0x10042b58bb10b8a) (w 0x6c60d8889f1152 0x1db23d8c36d0d55 0x3e438f476d82fa 0x1fbc606880c8e3f)) (q (w 0x1dda3d9c1df03b6 0x1dde41786830b3a 0x2ec634e815f0d35 0x1ddc26c85450a61) (w 0x75444b884d1146 0x20bc15a89e11136 0x171423785a70ce2 0x6c432388ad098a))) (q (q (w 0x151645788b11142 0x16123bbc7bd0ef5 0xac29a489796c2 0x1a6c300866a97e3) (w 0x1d425fcc77b12ce 0x102c2c287970b2e 0x147433c847d080a 0x1a6c3e48a07150e)) (q (w 0x19ac57e86010bba 0x1a0c228863b17f2 0x22a4447440589ba 0x147423c85b4911f) (w 0x1dec51c8a010f0a 0x16d450a851c981b 0x30342c2847708fa 0x30761268608981b)))) (q (q (q (w 0x14c2606c4dd1819 0x171c33f4c1f827a 0x308e170888e9843 0x13aa612ca170d5d) (w 0x14cc2968c2781e6 0x1acc13f86389853 0x745f04c2b8d5e 0x1e9431c4be1836a)) (q (w 0x104430685f6985b 0x1abc3008ad0985f 0x2f844ae4c318d36 0x4442984be1831e) (w 0x30ac3f186fd036e 0x225c26c8c1f109a 0x1d443d287970816 0x11dc23d84970e9e))) (q (q (w 0x192c29b889d114e 0x70c0e68bb69867 0x2edc5f0884c976f 0x1bf44f18a170d66) (w 0x16e43c787830f0a 0x21a445386831866 0x1ed42a585510c8e 0x2ede4588555101a)) (q (w 0x136c12683ed1809 0x259c2c2869b0d3e 0x2f863ec87df13c6 0x2fe43a784db0b09) (w 0x1abc61586350f4a 0x11dc24d849717c2 0x125e341864b092a 0x1ea430483eb1855))))))) (q (q (q (q (q (q (w 0x93418486c50f42 0x1acc34d869f04fe 0x1e1c50b89670d5e 0x1a0c24b85b50f0a) (w 0x22c4434889d114e 0x2edc3258647115a 0x10c4335424d8b26 0x10e43364309886a)) (q (w 0x93445744978ce2 0x2ede1e5889a849b 0x1a7a5f0c9d50b6d 0x2f6a5fcc69b183a) (w 0xfac5fc4bdb82a2 0x1f6c3594bf99856 0xf1c4eb85b68fb7 0x1d443d38c2a980b))) (q (q (w 0x17fc21a85f8983b 0x30d61cf89829867 0x14ca61bc5a30b6d 0x27740d94c398832) (w 0x30f607a833c9877 0x20bc0e487b31099 0x22bc34184dd09a2 0x228c12688a51162)) (q (w 0x30fe31a86748f67 0x6c2620c5c70cf1 0x13262e284c9098a 0x20341ae863b1115) (w 0x14dc2e18aff0ac6 0x1ecc454889f0992 0x310e458824d114a 0x31161fb84311851)))) (q (q (q (w 0x310e44d8c4317d9 0x311e1fb84111851 0x11d42df85451822 0x310c12688a50f66) (w 0x312626c867c9887 0x30c650b89671861 0x5f43bc86f50dee 0x1fbc417884d0b3a)) (q (w 0x1a0c0f481e103aa 0x6c426288b1115e 0x229462185450a6e 0x16ba2a2c475049a) (w 0xfdc2af84c903c2 0x310c3d9854507ea 0x9365f6824d114a 0x1acc1a186810d4d))) (q (q (w 0x1e143a38a17078e 0x2d8c24a85b90f1e 0x1bfc38782648993 0x1ece0a68c388a8b) (w 0x13225b1c14d0a65 0xdb41eb44c98c16 0x312e4e486b49887 0x31362d183ab1725)) (q (w 0x17e42fb80310479 0xcfc18982fe989f 0x314e11d8c518682 0x15942994c558296) (w 0x51c3974c578822 0x316e5bc853118b3 0x133a4c7c505131d 0x19b433582571846))))) (q (q (q (q (w 0x137c09285229847 0x317630a840089bf 0x317e2b2855b0801 0x30e2630c6110bed) (w 0x10cc5d34c6382a2 0x15bc2004c658bee 0x46c4c345778aee 0x31a62888b0c98cf)) (q (w 0x252a635c60b1756 0x2c324a5c50b08d2 0x19aa636c3f70c2a 0x18445864c6f8c76) (w 0x31ce12b888e98e3 0xf2263ac37f0d55 0x10e45864c778742 0xafc63b4c7987ee))) (q (q (w 0x18f44474c7b9136 0x1aac3488c230702 0x182c5d58c6d161a 0x192c32388ab115a) (w 0x2c3263ec4751152 0x22ac45683fb0c16 0x22a4325864718fa 0x31fe191869498fb)) (q (w 0x30342a18c7d1019 0x22942c988af049a 0x18f45d0888e98fb 0x1a441fd8c230c3e) (w 0x182c5d58b0d0d56 0x228c6238bed1152 0x3044126847518fa 0x2fee2058bfa9847)))) (q (q (q (w 0x184c63ec3710d55 0x320e14182e89903 0xfec586860b1821 0x308c4548c6d0362) (w 0xfec0d84c23849a 0x308c5f64c8587ee 0x192c3238a449847 0x118c2328b8a948b)) (q (w 0x186410a8694990f 0x322e221858a9913 0x4440c3810302c5 0x30ac01c81c10d12) (w 0x21343d487530dc2 0x20c04586c3000a 0x2274453807f010e 0x317c228864710d2))) (q (q (w 0x15a4406889f1152 0x164c29b8c0d1146 0x5e4611824d115e 0x109c025874a8107) (w 0x31424180c3006a 0x161426d84e10106 0x21a444e88a716b2 0x227c4548c5f08a2)) (q (w 0x30344518569101a 0x1bac36d824d115e 0x1e0c4f187650f1e 0x164c2da8785142e) (w 0x2f7a041cc230a6e 0x63c5eb416389b6 0xa0c1378063084f 0x227c2fb8b510a52)))))) (q (q (q (q (q (w 0x2cda5a8c1791152 0x19e433f868701ca 0x171c5a84b3782c6 0xe40b18587166e) (w 0x20c23f80c5006a 0x1e0c36d89e3150e 0xad42da87ef0f1e 0x19ac3368495098e)) (q (w 0x182c43488a70c76 0x22a462f8647115a 0x15a4406855b113e 0x164c29b8c0d1146) (w 0x20e611824d115e 0x213259bc3a11305 0x27942c44b51831e 0x2916522824c93cb))) (q (q (w 0x22925ebc4950ce5 0x31ba041cc110106 0x32145f68bdf963a 0x20c44f88a9160e) (w 0x20e5228c23049a 0x1322126cb910b09 0x4640d94a458742 0x2fb61b986a89723)) (q (w 0x16d4357849515a1 0x2b462c987830fb2 0x2972608c3ad078d 0x18f46394c2383ae) (w 0x1eb2639c66b0ce6 0x18c13747ad8886 0x18ec33886330506 0x27c424785cb129e)))) (q (q (q (w 0xeac5fb4c8d8896 0x21340e3882f17ef 0x1fc4568c7b1346 0x1b344f18a171322) (w 0x1e1420987470dfa 0x16d44a7878f0f06 0x323424a84b5096e 0x22a444f8c5f0ab6)) (q (w 0x20c4508537115e 0x14743d68584896f 0x2e943d6ca0713c6 0x13744508537174b) (w 0x17a41c7867e98f7 0x115c3ac86b507b6 0x15c59686c307d6 0x16142c3802101be))) (q (q (w 0x2a1c50b851d0a3e 0x1e0c3c28a0713c6 0x18ec2004c8f8b6a 0x31ec24a8c8e9923) (w 0x227425b88a309ba 0x22bc29b808310d2 0x31ee20985f6896f 0xf6a25bc4b71149)) (q (w 0x1b0c596875907d6 0x8402b875981be 0x147c28e85850b0e 0x1e0c50389e3191f) (w 0x51c5364c938b6a 0x268c4268ad7192b 0x123c206807f0802 0x325e454889f0916))))) (q (q (q (q (w 0x63c26c8c5b1099 0x113462dcb590b0a 0x1bf44f18c970886 0x22842db878f0f06) (w 0x20c4508c8d0106 0x316662c884c9933 0x112464dc059072d 0x287c60e875d0cee)) (q (w 0x63c5a5858708a6 0x21340a38ad6993b 0x22744538111193a 0x2d4264ec0831142) (w 0x1364272858715ae 0x16e42148c9d0a62 0x1ccc51c8a170f06 0x123c64b86f512a2))) (q (q (w 0x122c206840109de 0x227c45480831142 0x22844f888ab0c8a 0x2e7411e4b518106) (w 0x14cc24885ff004e 0x1aa25cec4130c26 0x2f9c4478c9d8d22 0x31dc44d4be785be)) (q (w 0x316c3bf874717ce 0x185c3388401056a 0x11345ce894f18da 0x2d44221862b0c4a) (w 0x323445788a9113e 0x1c525a8c0831142 0x14ca368c2c90da2 0x326238ac415131a)))) (q (q (q (w 0x31cc4a7498d96a2 0x2c34348850917a2 0x22a44c686a50d56 0x124a4c6c0831142) (w 0x14242004b518132 0x27404c872e973b 0x936221824c8e5f 0x2eac541872f0926)) (q (w 0x1364614850909ca 0x12544528bd10826 0x9c56b895e97cf 0x161422184930c66) (w 0x14b429984d909ca 0xe441d08b7492bf 0x21340a7889905ee 0x2b5e12f811112ba))) (q (q (w 0x13642c38179084d 0x2fdc4178ad70a62 0x257c24284890c66 0x1bf436689e3142e) (w 0x16e43c787830f0a 0x109e24a80831142 0x20c45084c30cc6 0x1e1431a8c24890b)) (q (w 0x109e24a85b9084e 0x100424286a50d02 0x172c4a784c3096a 0x22bc454889f17ce) (w 0x20c450898d188a 0x1122242c4b7114a 0x263650f895f8eba 0x2b5e30b860b047d))))))))) (q (q (q (q (q (q (q (q (w 0x9c4162812f1531 0x223c44d88990cc2 0xde41bf8373115a 0x1aa45928bab0c02) (w 0x37c34086890d4a 0x115c22985230d5e 0x2034245898d0806 0x14e42a1844300ae)) (q (w 0x285c2c285870a7e 0x281c4f187ad0d92 0x229c3c187890f0a 0x13744508869113a) (w 0x2f72330c5b9058b 0x195c254874f0d0e 0x1d543ad87050816 0x114c02b84490ec2))) (q (q (w 0x227445385850b0e 0xd0c1bf8bb68d93 0x197c35786810d52 0x1d345fd474f8cae) (w 0x177445687051756 0x1ef43ec874f0eab 0x1dfc3bd89e30e8e 0x19844d0880d0d92)) (q (w 0x177426e8083058a 0x147c0108758858b 0x226a330c0570a3a 0x1a04354837f1846) (w 0x115c26b86af0d6a 0x150c4c6880d08a2 0x194c330853f0a72 0x16142c3875500ae)))) (q (q (q (w 0x281c4f18a87142e 0x227445387830f0a 0x177426e88a510d2 0x22944548c790b72) (w 0x22bc1628495115e 0x12dc04184851146 0x13745ae42c5914a 0xec416186c48cc3)) (q (w 0xdfc44d83c70796 0x1d9c35484b10686 0x1d4c1f686810d12 0x21a444e88a7183a) (w 0x18f417086708763 0x1aa45928379111e 0x116c3f786af0d02 0x20c2dc83b1094e))) (q (q (w 0x198429f8543101a 0x13bc3a387850fb2 0x10043bf8a3913c6 0x107c221844b0b0a) (w 0x2284454889f18da 0x253c45784dd0106 0xec645188ab0c8a 0x263422b838f0d69)) (q (w 0x229c2f484070cfe 0x12d420084ef113a 0x227c45488a10976 0xdfc5b9438f80ae) (w 0x1abc35a86810d52 0x150c4c6880d08ae 0x15c1c7851d0a7e 0x2a1c50b85850b0e))))) (q (q (q (q (w 0x1e0c3c28a0713c6 0x13bc26e889d114e 0x228425d84b50802 0x12542dc889f1152) (w 0xb14455894f0762 0x20c24288a3115e 0x124202bc8a5096e 0x104c4f887151816)) (q (w 0x9c0db8c58858b 0x161426c85350222 0x1e3c3c186fd13c6 0x110c226807f0b6e) (w 0x228420989f10922 0x2e921c7c5370106 0xe3c45183b189ba 0x20c45088a50a6e))) (q (q (w 0x3cc2994485915e 0xb165e88413058a 0xb1445187b50761 0x228402b88a5090a) (w 0x1aba162c8af0106 0x1216341869b0caa 0x1212258c4dd191d 0x1e143c38a1712ce)) (q (w 0x22c429b84858b6a 0x12de24a88ad115e 0x1394397862b0925 0x311c614898b1506) (w 0x19864548bd10826 0x228c3da84dd1925 0xb1424a84b70cc2 0x2284434889d0bba)))) (q (q (q (w 0x22bc02b88a50106 0x1a0c5fc42c5929e 0x259c328879b0f46 0x16d43c28787142e) (w 0x20c29b838f092a 0x30aa1c7c5dd0ca6 0x1ef43ef86af08ae 0x1d342058679112e)) (q (w 0x1a0c32887050f46 0x2f4426c84b78106 0x20c45085dd071e 0x2b421c7c653115e) (w 0x30c43c34651979e 0x14dc330c5b70f0a 0x223a344c8af0d06 0x2d1c16f82ef064a))) (q (q (w 0xd0c44d866d0cf6 0xe641d086010bbe 0x1acc34d869f0c6a 0x2a1c50b89670d5e) (w 0x1e143c3850d0a1e 0x12d42da84010f06 0x1a0c3448495086e 0x20c45088a9113e)) (q (w 0x22ac4588537115e 0x307422d85b88d13 0x103461446c98d5e 0x1bf464b474f87ee) (w 0x18d431286af0fc6 0x22844548c8d15fa 0x22c434486830106 0x109c2004755915e)))))) (q (q (q (q (q (w 0x1a0c3aa84c3096a 0x22c445788a9113e 0x1a242e580831142 0x22c41c786890e9e) (w 0x19421c7c0831142 0x2a1c60444278f92 0x13743418427140e 0x1ed426e8653096e)) (q (w 0x2294162838f1146 0x15e45780571162 0xb16350865d0795 0x1aca1c7cadf0cf5) (w 0x1a0c35944279392 0x19464b885b6896f 0x196c35787cd0d35 0x121634184850cae))) (q (q (w 0x1eb232ec12d036d 0xc0c4d3468989ba 0x1d66221848e8eab 0x1d6e3a887c30d1d) (w 0x1d6a3b0c07f091d 0x123a187c30f09f6 0xc3c35744fb889a 0x119c335430f8d6a)) (q (w 0x1d6e25a860b13e2 0x2aca3b3c44b0915 0xfd45d94789896a 0x1f0e12b86728f6b) (w 0x31da3e6cc3f0d69 0x183c5a347ef856a 0x223e2328b0a90d3 0x1e0c50389e30961)))) (q (q (q (w 0x195c35a48a78b6e 0x25c62a085ba9157 0x2b0a4d0c60b18f5 0x2ea2559c3a105ee) (w 0x105c2fe4ac38476 0x164c4524ad18476 0x1414275405780ae 0x2b7e2ad84ea914b)) (q (w 0x104c29980f317a1 0x3dc0778b569617 0x17dc21e898a964b 0x2dd608481aa96e7) (w 0x2e9630983810d55 0x8f25d4c40f18c1 0x11ac2004bb3849e 0x2f3e26e851e976f))) (q (q (w 0x27e25eec4dd0a39 0x77c02b4be78d06 0x10cc22581b097f3 0x32144fb848f0922) (w 0x22a404188a100ae 0x13745b34bfb913e 0x323457f4b678236 0x32144fb8b671146)) (q (w 0x22a404188a100ae 0x1fc4578537113e 0x21345fdc80d17f6 0x27dc2e281c903b6) (w 0x20c4508057190a 0x2d2a605c89f1152 0x110c20688a30236 0x32144fb848f0922))))) (q (q (q (q (w 0x227c45480831142 0x308e40680570362 0x2401384eb0a5d 0x2c62297c40d1492) (w 0x148c4a784430806 0x28e45008c710b0a 0x2ff437a86f71162 0x228c08d84dd036e)) (q (w 0x15c64289f70a5e 0x227c45480831142 0x308c457807f109a 0x7240ed884d101a) (w 0x16342d381b10b7e 0x6c65fc80571816 0x123a297c44b13e1 0x2bf44a7484d8896))) (q (q (w 0x32144fb85610826 0x22a404188a100ae 0x14bc4a74bf9913e 0x15c64289f70a5f) (w 0x227c45480831142 0x1d9c31d8bf897fb 0x27dc2af8aff17fa 0x20c4508057190a)) (q (w 0x2e225fcc89f1152 0x15d456d884d17f6 0x18d44588671160e 0xf2435a8683056a) (w 0x1cf43ec8a5d0d66 0x13745f587ad1136 0x27dc29b8bf91146 0x20c4508057190a)))) (q (q (q (w 0x20bc2ce889f1152 0x27dc64647ad8362 0x227c4548057190a 0x6c42d780831142) (w 0x32144fb87ad0b8a 0x20c450889f1152 0x279c1ca4b8980ae 0x97c3db818717f3)) (q (w 0x22c458685ef0c66 0x122c5cb88ad0f8e 0x16bc23283f5083e 0x32144fb87ad0b8a) (w 0x20c450889f1152 0x13745f5889b14ba 0x2e24451882f0b3a 0x27823dbc1b100ae))) (q (q (w 0x19c445887c7856a 0x2fac44d87b718d6 0x2e24451841f09ba 0x16bc1fa8b9708ca) (w 0x27dc2ce87ad0b8a 0x20c4508057190a 0x6c4417889f1152 0xd744454057915e)) (q (w 0x6c628884008107 0x1eb6200846f0cd5 0x2c1a3dbc60b0bed 0xdf4355489f8966) (w 0x22a662585b69143 0x1a9c456c50d0d29 0x2e2619186a694bb 0x18725f5c5a30fb5))))))) (q (q (q (q (q (q (w 0x161a5fdc43d04b2 0x3cc0ff4bfd830e 0x10542994c0b805a 0x30960e287f09847) (w 0x29c618c64f1171 0x2cda4e8c86f13a2 0x3744f74b378b26 0x9ec0b084fd0616)) (q (w 0x69c0d285870492 0x1bc44f183c70792 0xe7c3c787830e8e 0x117427e870882c3) (w 0x69c0d2824904f6 0x13f60ca886e84f7 0x2dda384c5630a65 0x19244e749ef8b46))) (q (q (w 0xd744644b778c8e 0x311609e880e987f 0x31da625c39f0791 0x311262cc59313b2) (w 0x16c44648a130aaa 0x316e24888b8988b 0xaba630c3ab0d69 0x14144c84c7184be)) (q (w 0x31ce58184150a66 0x301227ec19709f9 0x3042602c55506ba 0xc343594c1186ae) (w 0x1afa642c3ad078e 0x31da646c2b70572 0x324e1d08c8f9556 0x325e2d385a50801)))) (q (q (q (w 0xd541e34c998b8a 0xae41054c9f8736 0x112c4b04ca1856e 0x54008886e92c3) (w 0x187c3354ca39182 0x329e3418678994b 0x230c2198ca50bed 0x10dc32388c50c96)) (q (w 0xaa45d94ca5887a 0x122c45c4bb38052 0x10dc46185f70c56 0x32a6219843d194a) (w 0x10f424586250cd5 0x329445c84370866 0x32966548645118a 0x1982654c3ab17d5))) (q (q (w 0x2d7a330c6830b26 0x2c6514cab8b2a 0x182c6378c5e9947 0x192c60688c31176) (w 0x31be29b88c1116e 0x164c60683b11171 0x32b629b86608763 0x2f742c2847d1171)) (q (w 0x1f6450389e30d12 0x316a657c4dd0d5e 0x213c5b3807f0116 0x20c40ef81c90fe2) (w 0x203c45d8caf0b3a 0x32b445e857315fe 0x22dc31a863b0d06 0x316e46385371182))))) (q (q (q (q (w 0x78440787d51165 0x167445e88310ac6 0x40c0b347d58b26 0x4445fb835f0076) (w 0xc1429a8c1d0dfe 0x19ec26c84e109b6 0x1c8c36f840b0cf2 0x203c61587a30f4a)) (q (w 0x22dc57f856308a2 0x22fc43688b51182 0x1acc357827f0a6e 0x198445e403b8d06) (w 0x2a1c50b87d50076 0x1d1c37586cd13c6 0x1a6c3e987c90f96 0x2bf430082b50bba))) (q (q (w 0x316c341866b0ce2 0x329429b88c10d2e 0x22e201dc8c70ca6 0x22f42c98c6f0ece) (w 0xec4648c5f0ac2 0xee46388c1116e 0x1ed40b3c64b1171 0x2c1c5ef860b1186)) (q (w 0x22dc1d888bd0ad6 0x22ec46385371182 0x11f42c543058076 0x1b0424881931172) (w 0x3842ff87971766 0x19f401085c70816 0x2a1c5ee851f0cf2 0x1a6c3e48a0713c6)))) (q (q (q (w 0x19c457e86010bba 0x232462d86830cd6 0xec45d84dd060a 0x14dc43688b51182) (w 0x229a010c8c7194a 0x22ec45e803b8b26 0x10044c5855b0ad6 0x231c245844b0c56)) (q (w 0x191432388c31172 0x230445b8021118a 0x329429b886d116a 0x15fc52288b28043) (w 0x2fdc41881c3038e 0x191c4628ca5118e 0x22f42c9864b1186 0xec60c78b52860b))) (q (q (w 0x1b344f18a170609 0x16d43c787830f0a 0xec442784950b26 0x1fc426288bd07f6) (w 0x8432388c5098e 0xe8425b43058a6e 0x1b7e2e188bc8cc3 0x27542e185bb1179)) (q (w 0x14dc1a1869f0fa2 0x16ea3d1c8c9092a 0xe6445e8593084e 0x1a0c3d183d70b86) (w 0x109e24a85371192 0x1e8e2fb861f0cd9 0x22ec3d2c5931819 0x22dc2b98567117a)))))) (q (q (q (q (q (w 0x109a3e5c5371182 0x226432388c505b2 0x2c0445944278c9e 0x14dc4648683084e) (w 0xb6c2674427901e 0x109c305856b0f46 0x11d401088c70f96 0x191c462864b1186)) (q (w 0xc14200864f1132 0xc1645b88c1194a 0x22ca3d1c2db055d 0xad416c87d198b2) (w 0x18c415747d5892a 0x2c458b87d51603 0x22e401084bf117a 0x274455a47d5860a))) (q (q (w 0x14d40a6814710de 0x281c4f184b11176 0x231c2c985b50f06 0x22d43ea88990c9a) (w 0x22f424a853710da 0x12d42008505097e 0x22dc4608ca50042 0x1f42258c3051172)) (q (w 0x18c415782b505ae 0x125465285b109ae 0x192444c84930042 0x23145bb899107f6) (w 0x22e445b88c10962 0x12c601086df060a 0x16d236fc5c30041 0x110c2c9818f13ca)))) (q (q (q (w 0x268a3e8c4950a6e 0x16ec3eac78f0dfa 0x279603f849513a3 0x8429b87d10926) (w 0x12c442783051172 0xaba010c6df117a 0xb3c15743058cce 0x1b7e05484928963)) (q (w 0x1f4656382410565 0x164c2da4ab584da 0x203c41688b28b6b 0x15b40f0882d9192) (w 0x12ac612456d8ad6 0x64c229898d109e 0x16d42c38585031e 0x13bc2b688bd0b26))) (q (q (w 0x137423a88bf116a 0x20c450387830e8e 0x285c3ba86cd17ee 0x14dc5ee876f1472) (w 0xea5bbc0210806 0x14dc45d886d116a 0x7244d1884e9767 0x22f44fb848f00fe)) (q (w 0x2ddc200844b1766 0x28e450b8bf71062 0x1dd43b786fd0d9a 0x230c20988bb17ba) (w 0x329429b88c1116e 0x231c23a80210806 0x18ec2b08afc9767 0x22ea60ec4bf0f6a))))) (q (q (q (q (w 0x30742008aff16ee 0x231c65288c1116e 0x2ecc32288c50bba 0x309665688c8983b) (w 0xe843008a931165 0x285c4b386b30d36 0x1f443c287870c4e 0x309424a84890b6a)) (q (w 0x317c20a88c90d06 0x22dc2008b771176 0x8465285371182 0x191446285dd118e) (w 0x164c5d9864d1132 0x19c2549cc1d117a 0x18ec2478633054e 0x2264549844b096a))) (q (q (w 0x191432685cb118a 0x28f2549cbb30bba 0x2cb251ecbdd09ba 0xc41594b7780a6) (w 0x293e08d8a4e9767 0x2f7c5834c1d80fe 0x1d1c63b4c258ad6 0x316e2dd878f1857)) (q (w 0x125415a82d91166 0x14dc31d8bd50cda 0x309445e864f1132 0x231432588c30c16) (w 0x230454988b90c8e 0xb6c1584c6f916e 0xaca657c4cf195b 0xc46578bd50c46)))) (q (q (q (w 0x317c20d8ba70056 0x22dc3058c2518de 0x230c0108ca51182 0x226432388c50c96) (w 0x31be54988b90c9e 0x22cc3f884a118b5 0x316e15a82d905b6 0x191c46285370ce6)) (q (w 0x2a4c45c864f1132 0x231c3e58426995f 0x32bc54988b918de 0x159c21388c68f97) (w 0x84158809b1646 0x2304637864f1132 0x133c54988b9116e 0x22646528c5b0b62))) (q (q (w 0x842f985370c9e 0x231432588c30f96 0x26e54988b90c8e 0xab4213c6270ce1) (w 0x1f2c62d85f30136 0x192c46180210a6e 0x193c44c8647118a 0x19c204dca931172)) (q (w 0x191c46287cb8c76 0x193c44c8c5b195f 0x2f02658c647118a 0x180446385b50d06) (w 0x316c24a88c90cda 0x31bc04d863b1962 0x191c462864f1132 0x26e29b8a931172)))))))) (q (q (q (q (q (q (q (w 0xe84407878b17cd 0x17cc45985630a52 0x10145ef82d91176 0x22dc1fd84c5195e) (w 0x14dc45f88b51182 0x192c4618021194a 0x31bc464864f1132 0x191c462809b117a)) (q (w 0x101654988b9118e 0x13443a3856d1061 0x22ec5ee84dd0eea 0x1a0c202840115fe) (w 0x14dc46088b7118e 0x23240108403194a 0x8604d88bd18de 0x147204dc0b10921))) (q (q (w 0x15f2202c58b1476 0x328a2b6c57b07ee 0x954120457b9182 0x1e2e11782ac8afb) (w 0x1aca44cc46f15f9 0x2a4e34189cb9396 0x2f061ba837b0af5 0x124262dc17d0369)) (q (w 0x1a92637c415013a 0x32245894c6998d2 0x12ec2454b0d961a 0x14b460585329913) (w 0x84c1678a709947 0x32be33482ae994b 0x206a658c463099d 0x27f41e54cb3869a)))) (q (q (q (w 0x32d6452853293fb 0x221265bc4151606 0x3c41014cb9829a 0x32f61ea81f29977) (w 0x263e248898f0a65 0x32fe20a8b03162e 0x1072660c631091d 0x14d42988cc38866)) (q (w 0x331e11b833e998b 0x332610081ff0565 0x332e1f183e5162d 0x32fe058814d197d) (w 0x7ca65ec1751979 0xd344fe4ccd85b2 0x17fc12a823c93fb 0x1414299423d8bee))) (q (q (w 0xe4a581c4151606 0x51c4054a35946a 0x104c2ff4ccf9032 0x334e209823c99a3) (w 0x85412882ff0679 0x19f266acc51047e 0x29e449c4cd785ee 0x336e2e5863299b3)) (q (w 0x24b266ec2f70655 0x337e2ea85d718f6 0x104c576898f16ad 0x14142928990931f) (w 0x338e20985fc99c3 0x339621e84350a65 0x339e39e87250655 0x1ca674c1c31071))))) (q (q (q (q (w 0x330a369c6bd0da6 0x330e29a85310056 0x3354675c02918a1 0xa401585fe99db) (w 0x33c6256894099df 0x31da679c57f0a61 0x5144e64cf58576 0x33e60e08cf78296)) (q (w 0x32ea3acc4950eb1 0x33ee19f833b0296 0x17e267ec1cb0ff5 0x12ec5254cff8c16) (w 0x1a0c2aa86c69a03 0x340e0568a848d8f 0x292a682ca7b1921 0x14442e24d07886a))) (q (q (w 0x34262008b070d52 0x2a62685c4331495 0x692686c06d00de 0x19aa07ec18101fa) (w 0x24c3f541818c2a 0x2243fb4d0f811a 0x20e2687cd0f10ae 0x210a688c85702f6)) (q (w 0x34564318d1382f6 0x6a62e281a90b5d 0x1c4268bcb411051 0xb5c46e4d198d82) (w 0x2c3c64d1b9002 0x2a68ec9350022 0xcca68fc2d10596 0xab2690c2d10596)))) (q (q (q (w 0x44005820103fe 0x1845fa4d23843e 0x2d7a5fac2af055a 0x546914d2589ba) (w 0x2c008876a9a47 0x349e42f801510be 0x2c008801510e5 0x2ac4394d2991ae)) (q (w 0x29405582109a57 0x34be34184d09a5b 0x2946954d3189ba 0x99c05582009a57) (w 0x99e16782ad0562 0x1a7a699c175183d 0x30cc20d46518ca2 0x34de26e84d09a6b))) (q (q (w 0x34e612b82510559 0x70269dc2690565 0x12b44854d3d8156 0x8d41594d3f8942) (w 0x86c31e8a709a83 0x211c2aa88049a87 0x3396672861a9a8b 0x34f26a3cb1d0ce5)) (q (w 0x53c4354d49829a 0x353611a83409a97 0x10026a7c59316bd 0x16ac2394d5189ca) (w 0x355605b81c09aa7 0xfd41fd84eb19e5 0x356625088029aaf 0x2f3a6adc6831219)))))) (q (q (q (q (q (w 0xfdc2d747718ee2 0x164c53f4d5d87ea 0x14c45bc815294ff 0x9c01682b09abf) (w 0xb541678d269ac3 0x1aa421e8bb89ac7 0x2ee43554d658d4e 0x359434a850d07ee)) (q (w 0x134c1fa84d49acf 0x13561fd84ce89a7 0x258a6b4cb1d0b89 0x2bc65d4963856a) (w 0xac419d833f0152 0x35b628489f69ad7 0x10726b7ca170edd 0x35c62758c290012))) (q (q (w 0x96c6b9c43d0c39 0x2d5c4304d758d46 0x35de4318a210c8a 0x1f726bcc6130bf1) (w 0x28c24747dd8a92 0x8641de4d7b8982 0xdb419d43bb8776 0x35f60ea8910877b)) (q (w 0x35fe4648549101d 0x206a6c0c0311945 0x24a26c1c5410a92 0x36166c188270a86) (w 0x361e48885551031 0xbfa6c4c555100d 0x18626c5c31901f2 0x2472657c439195e)))) (q (q (q (w 0x24026c6cd851b0e 0xcea6c7c8170a86 0x362c19e4d918632 0x364e1b687e50a62) (w 0x1daa435c86b1399 0x1ee43584d958292 0x14b421a8b848f73 0x20942a189269b2f)) (q (w 0x366e03182ac9b33 0xcec6cec0f105fd 0xed46934d9f867e 0x366c1584da1876e) (w 0x12fc2668d0e9b37 0x1a9c2868d049b47 0x9541584d058d56 0x32bc2484da584b2))) (q (q (w 0x1aac6c64da79a0e 0x15e43524da98a6e 0xfe42ed83ff0bae 0x1d8e38987629b57) (w 0x3ec17786810649 0x285c0d283930d66 0x3ee1d586ed0e66 0x302a192c39f13d9)) (q (w 0x175c5dc49ed87ce 0x1cbe051872e9773 0x2f02605c14f19ed 0x360c6c34bc186d6) (w 0x223e1f3888e99ef 0x602199c0150665 0x9a425841818976 0x35360a88d4c8977))))) (q (q (q (q (w 0x33e2636c3f918d9 0x342d64cf99352 0x31560048c548b5b 0x33824c6c3dd1319) (w 0x29e46b24ce187ce 0x350e1098d429acb 0x1812639c00d18e5 0x87c19946058b9e)) (q (w 0x360e2b2874e8667 0x369a652c21b1949 0x61c0b04d87958e 0x1af436b809482c3) (w 0x1b5e0138bf0812b 0x2a325f8c23518a1 0x61c6924da78766 0x1c4494dad8b2a))) (q (q (w 0xc42f9857c9127 0x1fa425088389b5f 0x36ce1b183d69b63 0x35a26dacb070fc9) (w 0x55419e4db79aba 0x36ee0a28b2e9b73 0x340657b8d01162d 0x8fa6dec3150679)) (q (w 0x36fe6cf82ff0012 0x17643364dc1862a 0x10742994dc38bae 0x371e013833e9b8b) (w 0x20ca6e4c2371ac9 0x110c2024dcb8392 0x2fd2202c48f0806 0x30cc30e4bf580ce)))) (q (q (q (w 0x7a43f5461d8bf2 0x36ec00a4c3390b6 0x373e4f584b69b9b 0x1a0c5f54dd18b12) (w 0x12426eac3ab1ba7 0x21c0624dd78146 0x376630586a6810f 0x376e67d823503fd)) (q (w 0x37760a2814b1991 0x128e3fd84a31205 0x377e05780a90ed5 0xcea6f0c0af153d) (w 0xc6419e4de385f6 0xeac25b4de58d4e 0x37a600a8cc89bcf 0xb4410f8d1f0022))) (q (q (w 0x543ca4d1f8596 0x24e46f5c00b0022 0x34d669a85fe9bdb 0x1ae261ec1451879) (w 0x28ba6f7c007089a 0x2c46ed8ddd187a 0x302c5164c3d9996 0x24426f8c00d139a)) (q (w 0x336a6f9c927179e 0x7544934df58c6a 0x37e6341891a9bef 0x2d26fdca830af1) (w 0x37f61588d9b004e 0x28c26ffc2690559 0x27ac3594e018732 0x10fc02149eb8eda))))))) (q (q (q (q (q (q (w 0x380e2ad87e48087 0x381626184bf03d9 0x352238c47100f9 0xb945654e078146) (w 0x38260a1833c9597 0x2bfa705c4dd0cf1 0x100c56c45a78b4e 0x38362ce8be495b3)) (q (w 0x383e49c86831269 0x543ca86831a39 0x383e707800b0022 0x2c00880150409) (w 0x8dc30e4e118baa 0x385600a81fe9c27 0x1a5270bc21f0022 0x1a0c4a04e198a12))) (q (q (w 0x38762ce88469c37 0x232270fc59d1089 0x35fc45d4e218d06 0x389601884909c47) (w 0x1daa713c52902a9 0x10cc57a4e2980c2 0x2bd62988535145a 0x3652715c549179d)) (q (w 0xa46e34d959a9a 0x10e421b86aa9b8f 0x15842ba81548873 0x38a60138e289c5b) (w 0xcf2717c143100d 0x8dc19d4e318292 0x18c035848e9c67 0x38de52e87b09c6b)))) (q (q (q (w 0xb443c54e398c2e 0x1a9c45686aa9c77 0x38fe1be86131c7b 0x331a720c37d0d4d) (w 0xbdc1964e43829e 0x39041bb8e109c8b 0xdc47084e418d4e 0xaec4f04e4786ce)) (q (w 0xf244ef84b69c93 0x14640a68cce9c97 0x19243238a36999f 0x4400a880a946f) (w 0x393640f800b103e 0x393e00a800b0401 0x54008800b10f9 0x182c6274e51920e))) (q (q (w 0x39563de86f69ca7 0x19343c04e578cf6 0x88412f82ac9cb3 0x4b408c88189cb7) (w 0x397e32689169cbb 0x24f2730c64d1041 0x2c4424e638c9a 0x2e42732c011002a)) (q (w 0x346c04e67831e 0x63c4144d81800e 0x46c45d4e69830e 0x3992735ce5d101e) (w 0x2c3c04e659242 0x39b64968011002a 0x268a68ec0151a39 0x130c3394e6f8112))))) (q (q (q (q (w 0x39ce15d83c89ce3 0x2e4273ac12d065d 0xaf41e44e7782f6 0x39ee1a683c69cf3) (w 0xe441c9805504c9 0xe5414f832e9cfb 0x1bd437b87330e52 0xaec0448a669cff)) (q (w 0x335e26e8cd69d03 0xe4c33e85810d65 0x160639987bb142e 0xbe434787210f89) (w 0x175c3524307860e 0xafc46d45db8bb6 0x16744f542bf95ba 0xe04728468f8766))) (q (q (w 0x366c67d438186f2 0x1f1604f87a28e43 0x16224f5c2191611 0x2240da4b0997f2) (w 0x78463b88d097f3 0x2c6421a8673056a 0x3a164a889a29d07 0x3a0c0e4873d10b2)) (q (w 0x35a42d7848f00fe 0x2c7458c84010866 0x18e2741c91511ce 0x129c2dc47a78f4e) (w 0x1f8410589d50ea2 0x152c54686b306ae 0xeb43f64e878aa2 0xd740ed8818875b)))) (q (q (q (w 0xd740f288188fdb 0x16842cf87529d13 0x168609f833e8b3f 0x8aa745c1df0ff1) (w 0x337400f8e7d040e 0x1cc43928e4505ee 0x8ae00f822a9d1b 0x6ca747c4431775)) (q (w 0x2745424e918222 0x3a4e13682ae950b 0x16e274ac1dd1075 0x2a41574e978b26) (w 0x3a6e361859e9d33 0x1cfa74ec5a31075 0x8d41584ab19562 0x164c5464e9f815e))) (q (q (w 0x3a8e0e3883a9d43 0x114c214827d1801 0x16e42db86b509e2 0x1df44ea87d90b0e) (w 0xe5458487370e62 0xe842c9818f1926 0x62e0c586b689e3 0x35e2752c5750d51)) (q (w 0x1bfc6164d79845e 0x3a9e0bd883a985b 0x3aa6221818f16b1 0x239c20f83f71d05) (w 0x1c447464e83897e 0x3a3602a86c10e1a 0x2a3429b858d15a9 0x3aae48d8df917ce)))))) (q (q (q (q (q (w 0xe84554818f0725 0x216445d891b05ee 0x2be435c4aa991a2 0x36bc3534af99452) (w 0x240435884930d02 0x270448c86470cb2 0xabc313863115f2 0xf2403f82b50562)) (q (w 0x1bec39e87d91346 0x63c1c987370e62 0x246c17b88590742 0x23445548a0f0686) (w 0x5e45174aa99176 0x1cc472283930222 0x2c8257cc2f70e4a 0x125457b4ead8386))) (q (q (w 0x27545ac85b90886 0x3ab41c987370efa 0x7c7464ead8b26 0x33741c9839101be) (w 0x1cf439287311c8a 0x240432582f7078e 0x23941e3873d15f2 0x246c1d0829510fe)) (q (w 0x3a367568a2895f3 0x24643238ead1201 0xe842c98e8d0992 0xd3440c81cf1222) (w 0xbdc4688af9141e 0x2aa655488bb1236 0x2be62c98b2912b9 0x3a364ae81d91cd5)))) (q (q (q (w 0x3ab64ae81e71cd5 0x31c2757c1e11221 0x1b340da839500fe 0x114c5964c718dfa) (w 0x48c094847f00a6 0x25744d18b590b72 0x1cdc37d877d13aa 0x3ac62c9818f0726)) (q (w 0x114c26d84291319 0x16dc2dc805908ee 0x1e0c1cb8b590b0e 0x1bd44a887331472) (w 0x3ac41d5883b1d1a 0xbdc43f89130b26 0x3ab2746c18f1176 0xbdc1c987370df6))) (q (q (w 0x3a34488818f1176 0x97c1108aa29d5b 0x2162551c2af0562 0x3aba756c91b1d5a) (w 0x3ab41d5883b1d1a 0x2aa4746c91b10b2 0xe544f481b89d5b 0x1b343d78ea29d5f)) (q (w 0x12b474b4eb185ee 0x3ac43c78d7d1d67 0x1fe416c89191d5a 0x22ec48d8aa905ae) (w 0x1e3c36687ae9afb 0x3ac62d184a10b72 0x1ca40d2815919b9 0x1cdc39a81790dde))))) (q (q (q (q (w 0x88408883910382 0xabc1588aa304be 0xeac75889010162 0x1fe441d88190b46) (w 0x7440e381cd1222 0x22ec48d82f703aa 0x5666be8ead1552 0x1d2a551c1290d6d)) (q (w 0x140c06c801d0852 0x16e4359845d0092 0x6940da81b30b6e 0x1bec4ea87d9034e) (w 0xe4c39b87310dde 0x1261d5817b0b46 0x63c22ec5931875 0xc541898a308a07))) (q (q (w 0x10fc21d86729553 0x35f6014857c8877 0x1712756c645122d 0x16545fe4eb193ee) (w 0x1c2e38586be9d6b 0x3ade4d1807f055d 0x351a624c6811891 0x1cc45644d478c2a)) (q (w 0x2dc43384eb98e7a 0x3aee1bb888096e3 0x245c75ec5931489 0x3afe324864d1232) (w 0x16ec31a849517a9 0x1aac34085370d62 0x245c48c8a411bb2 0x290468289c09d83)))) (q (q (q (w 0x245c47389151232 0x24446fc8ea09d87 0x24745078ea18742 0x3afc4514ec591a2) (w 0x23440ac89111d8a 0x24745078eaa9d8b 0x31ac2e24a0f91a2 0x12fc5078a41184a)) (q (w 0x193c48c89171202 0x239c48a86490c9a 0x11bc2004a0f9146 0x3b12237c67114f6) (w 0x56446883a1141e 0x39c61738e70941f 0x3b161a882230655 0x1afc0c5c1890315))) (q (w 0x2a8e0918aa29d8f 0x32a2746ce8d141d 0x71c0e6883b1b1a 0x3a3448e8df91222) (w 0xec9941e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,14564114486),(29,284757040223102351171606036514),(33,1049431082355728518),(36,30226724455981094499770397),(43,1425454),(45,126033247002113479417102347),(65,72846488431799447537066009),(67,82209907568657337390530567),(74,1582191371073917348503010435743750),(77,936862535235526815),(125,126037453499358649667264538),(126,10478164998020038598675),(134,65289853400927223210492040),(172,117659959418966),(176,106691393344185864926019613),(177,284756435243643170799032221702),(179,113261912318006),(192,1121528814205788361),(197,14351864145615215878150),(212,8302007727251003113627),(216,9039931538342447481026),(250,80273610948643),(255,873790146729820294),(256,873792345753075846),(257,873796743799586950),(258,124804368777350),(261,14905419600110310195234),(262,873791246241448070),(263,873793445264703622),(264,873797843311214726),(271,107214464712872),(277,10847144907794660253719),(286,8523413684433464967302),(287,1035923583082487942),(288,1035927981128999046),(294,914284056844845136),(297,109962371203209),(306,1342097980676988938),(307,72844938756707060769087634),(311,95669055742090),(317,25942769225122153660684405521167855167062856146970),(351,8855301942176215605295),(354,113650833504979999760326712),(380,11289920813158069854226),(382,101716839293074),(383,12081062034),(386,8892398111550401233038),(387,36272091640008663909163026),(388,132506990485703),(391,63140763971218915807341201539184787522),(392,126034796609696959604080660),(402,3579082725450198679581),(409,1026919683100868776),(432,614054529363309102598229131288),(448,9187406391946964574286),(450,1116998273120780440),(452,1441187618644942865),(455,111832427540413526741770338),(470,15089887047995372142626),(472,436897547668414481),(477,12886450332),(478,1121502422369714342),(487,69823878667341090608521391),(493,12027736546106405347334),(502,14499591248083033849922),(514,515045625596326952285665640474),(517,23757373539),(525,963883583378350214),(526,1035941177416278150),(527,69521130771167260737863874),(531,132505111232683),(535,128452205653182433972502536),(540,136903225057464),(541,132504641470601),(548,1486230763086635018),(551,113263389532298),(558,436893146400636950),(567,596756015861709604625290117296),(568,1067447680156934282),(578,4464630041923776381016),(587,132506990485680),(593,8265069165717538734161),(600,1085463729074946190),(603,1711434386572542012),(605,132502896615566),(612,75264524642039040540418108),(616,7785299997),(617,1080987069898670224),(618,8265100726655300206736),(623,12618090908207934595091),(625,282276323961615250046836957202),(627,14363033811),(628,117661972979858),(629,14228807826),(630,14363025554),(632,33853612734909810903171103),(637,114363101986955),(638,6715331001493094449206),(641,53331682910230),(663,8855405543663571935406),(669,122408203798455938494070850),(674,247603725590029681966163705866),(691,8412692696941886718105),(694,1117015867454570648),(697,8412728726838417309849),(699,9187505488733100589209),(701,819754099772031030),(702,1049465169229701254),(704,1878064824005918770),(719,15052993577442286829634),(720,828762947891437703),(723,68917073748281861346967709),(725,15034196124),(726,8412683683694915035271),(730,193520556769360),(734,36574286124867379909812249),(740,1621353595046060072),(741,1884387),(749,16711983320),(770,2454431560583041301546289728946210),(772,13282160193960348811304),(780,1080992019110232232),(781,1117020816129196200),(782,9150666051479267508390),(796,1639371844329504812),(799,1017927328997957805),(801,131957301805228),(808,4464634536726975152184),(814,1288077325875011598),(816,1711434386572542017),(836,124829265653053476420911191),(839,522462641114046493),(841,16645005492),(842,16443408564),(859,14351864145614343323654),(860,8486466158039661658246),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,36574249231379231148539929),(868,63145469495199932077863212678195511362),(869,235851754471504),(870,3547451),(871,486439342794424380),(872,2271877479334687806636249575604240),(873,1541626551262151097847801211600902),(874,3350797),(875,118211594018951),(876,3481873),(877,3547409),(879,932356186829086859),(881,3350805),(883,3449113),(884,3514649),(885,3547417),(886,3416349),(887,3514653),(888,3547421),(889,3121439),(893,3514655),(894,3547423),(895,14647165183078376472610),(896,14794739135668052885538),(897,1783487031935615022),(898,1765472633426133038),(899,1837530227464060974),(900,1013428126947156118),(901,10884029392041627942946),(905,3350827),(906,972895730972352647),(908,3186995),(909,3252531),(911,1035943925054292115),(912,58639691477384140665700511),(913,3187043),(914,3383607),(916,3449143),(918,3547447),(919,932325396946477102),(920,3383611),(921,3416379),(924,13872496542762679066649),(925,80273610948675),(931,3547457),(932,3187015),(933,2028448957264014187361744988487686),(934,3219811),(935,118761685901513),(936,14942313105852063088706),(937,15052993570294320398402),(938,282280554205729115229634494482),(940,113808983597131),(941,9187564043225576104141),(942,3187019),(943,3318097),(944,114363102478351),(945,2711851),(946,3383631),(947,114363102503110),(948,238048629981232),(949,711649014735487006),(950,190221014786077),(952,4243188036700492980246),(953,3514711),(955,3039579),(956,1288072926217846801),(958,3514715),(960,1035908187906162790),(964,8892357580805304344770),(965,1040428282691272873),(966,80273610948722),(968,1080944184179867760),(969,702641815480746012),(970,1116972981198831736),(975,13318999627365622546498),(977,1085463728873414798),(978,517967289367846991),(979,1819515829424324652),(981,136355079839911),(982,596757225045801650684908077250),(983,21072592925),(984,1121523865061171383),(985,1040450275608092807),(986,8486466158589753532610),(987,1121528813870399686),(988,203967192465468),(989,3416435),(990,3449203),(993,1085495067505270953),(994,1085463728873529489),(995,797203662216110109),(997,132505111470256),(998,114856845238982774172123196),(999,1085489020191482032),(1000,8486322025257252274310),(1002,23689682958),(1003,190767348006926),(1005,522470889263661116),(1006,4464634531228745654297),(1010,1121530462130938039),(1014,68009973266918106487857209),(1015,21476286529),(1018,7248363549),(1029,684627416971264024),(1046,11807033205447032242230),(1061,486439341653458992),(1062,114363102503054),(1076,1085497268072095913),(1077,6752183951195412414550),(1079,819735405792378934),(1081,864771402066083904),(1082,30831261152755906758393862),(1083,3984911084074410655758),(1084,4464580488581832179760),(1086,927821796849270862),(1088,963869287847886934),(1090,1008886590141939808),(1093,72846488431799447537066040),(1095,1026942225236975816),(1097,10470252679),(1099,4280162592940008030282),(1100,614091105752709613889171071176),(1103,75264044999737504878420162),(1104,1121523865061171369),(1106,14564352146),(1107,2332729673507802039258934562799650),(1108,486442092244697148),(1109,1711429986982436924),(1110,16443449524),(1187,15436726385),(1188,126453434687504),(1189,1026942225639678146),(1190,113813011112078),(1191,16108011694),(1192,3383583),(1193,2629919),(1194,176473696845846),(1195,9150621011629736509529),(1196,2842945),(1197,9150666047626010296409),(1198,19193389078),(1199,1751943141101494282),(1200,113813212225681),(1201,238056146214968),(1202,157784281120816),(1203,3449209),(1204,3088705),(1205,1445722008624889912),(1206,9150593986187708997784),(1207,188568324718606),(1208,1585333595798167632),(1209,4464634536726706651192),(1210,3579082725447916797966),(1211,194065882857486),(1212,3088695),(1213,3579064711049407315982),(1214,2892091),(1215,8855473062466563088465),(1216,8855148803293056737310),(1217,3579082729848245289008),(1218,2028448957264014187371642338213922),(1219,3579064711049407315990),(1220,100617260548153),(1221,74962256293719262832951494),(1222,30226244894692669982834698),(1223,8523422700980246069390),(1224,68916778559838786648817806),(1225,8412670175645416308881),(1226,1080949679992873053),(1227,113813010628679),(1228,157236001693727),(1229,1080949679992610877),(1230,101167351095319),(1231,1585329197751664657),(1232,9187564043226314367183),(1233,19193389070),(1234,1013423728900579470),(1235,282280554095039643588122443794),(1236,968374535870169230),(1237,11437526296992653131814),(1238,596749967099977833139155730458),(1239,175926222979120),(1240,132506722082992),(1241,15235342503),(1242,118211527385238),(1243,72846267160992591470190726),(1244,2629947),(1245,176475643199530),(1246,35737886408746),(1247,86321931223104),(1248,1121528814205984944),(1249,1085497268139466959),(1250,1044962122311065775),(1251,1121523864993988761),(1252,3121505),(1253,522470889263595580),(1254,963850593868234838),(1255,6715330993791345016878),(1256,436897547735523342),(1257,4464634542775094444088),(1258,3514721),(1259,2892097),(1260,176478126571600),(1261,1896046233139855382),(1262,157786428899408),(1263,3121473),(1264,544998781192896541),(1265,3383643),(1266,941330943712100383),(1267,2842939),(1268,2580767),(1269,1116998273120706712),(1270,116009685147786),(1271,436897546729095197),(1272,1040449725382910154),(1273,67705712620638843091812430),(1274,8264857495984155508782),(1275,8412728724089973891266),(1276,4464634531777360658488),(1277,2629943),(1278,2398324453952576495638),(1279,2810167),(1280,3449175),(1281,2810143),(1282,3247018808625449877526),(1283,3383639),(1284,3088727),(1285,1292563883072307222),(1286,1292563332980850710),(1287,117660630564950),(1288,1040432131183337622),(1289,9150593984536427307062),(1290,2892119),(1291,3416445),(1292,1121530462063755417),(1293,9150593972441799458873),(1294,932341891634380959),(1295,14315123807345938333762),(1296,131955221053470),(1297,118211795427475),(1298,113262583488576),(1299,131955221332032),(1300,126458200178774),(1301,788217356300238987),(1302,14430003350),(1303,932341340804694166),(1304,1085473625686343855),(1305,1013416029231235096),(1306,2213861520664204460058),(1307,716155913233113112),(1308,3416411),(1309,2842967),(1310,4243165516503265624090),(1311,1040449725382910094),(1312,9187528005075795230806),(1313,1085494517078286505),(1314,9187564043217656315969),(1315,1044962120432017583),(1316,62871780463815627174445190),(1317,1035945575462789254),(1318,1040432130981970062),(1319,3247018808625449869326),(1320,16108011715),(1321,126457662914590),(1322,126450683011155),(1323,1035913683047817277),(1324,85769557909565),(1325,105558955417664),(1326,1121523865128206516),(1327,113262583087151),(1328,113262583988288),(1329,15503745190),(1330,8892344067255361183910),(1331,2398328957551734079502),(1332,1121524414145609758),(1333,1085495067303862445),(1334,972895731307430035),(1335,96218408804491),(1336,74962293209726508034556072),(1337,16443138194),(1338,869295345141883022),(1339,1035914786183626779),(1340,16711983288),(1341,132505715417264),(1342,72543814295617704243101838),(1343,15033663581),(1344,131957301846188),(1345,1080987070167130256),(1346,1040445877024596103),(1347,3383667),(1348,3039553),(1349,7084382987553988771984),(1350,522468138672422968),(1351,32946106614362808659296262),(1352,3039543),(1353,4464630033127347716156),(1354,292766964886421530),(1355,2028404385074964498368057458114566),(1356,2028404384168011861222355525255174),(1357,3121467),(1358,1116979576859156510),(1359,936862532081139847),(1360,1666398390298755122),(1361,117570471175457090184601610),(1362,963857737203286032),(1363,1116976274834137143),(1364,1085473625216540847),(1365,176475643133978),(1366,72844901903755158689751196),(1367,1085473625417785500),(1368,176479401771068),(1369,517949695034056726),(1370,8486322025255373201542),(1371,72846488503903778604712080),(1372,1589837195895308344),(1373,96216797241383),(1374,7084261359569871495198),(1375,1116999922856960055),(1376,1666395090623021111),(1377,1040455772629557383),(1378,103915594293390),(1379,96218677321870),(1380,1414193508939915290),(1381,1085473625686335657),(1382,238048294354986),(1383,1085497268072218825),(1384,1044962121035997319),(1385,1013416029633888280),(1386,1085491220020134095),(1387,9187564044322335940742),(1388,1040455769877454919),(1389,1080959577744744497),(1390,1080943079768596527),(1391,1121515618657001618),(1392,9150449786876590481433),(1393,932336942758183047),(1394,68917073721256414755258518),(1395,1013428127551529110),(1396,68917073721254765286482070),(1397,8486326530506415587462),(1398,1040449725315760270),(1399,114363102093451),(1400,105563585773629),(1401,118211594215559),(1402,8412710711340798935190),(1403,936862535503962271),(1404,53332219781142),(1405,8855301946026721869968),(1406,74962293209726508034818248),(1407,8412728726839155589314),(1408,111612242813070),(1409,968391031765778567),(1410,1085497267669557424),(1411,9187505493132019597506),(1412,414371851675189274),(1413,1040450275608486035),(1414,75264487744119319828267208),(1415,13872496542762007986201),(1416,13872496542212252172313),(1417,75264635363109006095352008),(1418,96218408665227),(1419,932356186829086879),(1420,1085491219147604166),(1421,226506643832892),(1422,8892357587952331268290),(1423,136904768684244),(1424,117658213859355),(1425,977398780709625990),(1426,1040449725315375251),(1427,1292581477406097430),(1428,157786428899416),(1429,1288077324264357913),(1430,23576857725373137717116934),(1431,828762948898046099),(1432,2842911),(1433,292761465650364430),(1434,84629271881429188815798289),(1435,53332220059696),(1436,127007620407462),(1437,157783945461786),(1438,3210003707894929006617),(1439,1121520016703504534),(1440,175926222979101),(1441,100615380738099),(1442,73752592532275843088703636),(1443,1085497268139204777),(1444,1121528813870252208),(1445,50582501187606),(1446,132505110650929),(1447,931027632500442595834974445593),(1448,932356186828841099),(1449,3579064710499651502097),(1450,157232243384342),(1451,1040449725517127830),(1452,190222021771290),(1453,62871780463815627778539664),(1454,436899747296067658),(1455,436899747296067610),(1456,1562812850090295378),(1457,972895730300870791),(1458,2066283061724846440470),(1459,4243147501551241863182),(1460,1085494518957400233),(1461,207262304403512),(1462,176478864769084),(1463,59379802447928),(1464,12987593325155904659548),(1465,74962256293719262833090758),(1466,66498779238543056822231180),(1467,23576857725373137717157894),(1468,118761685926023),(1469,113813011087441),(1470,616567892894588977933727752392),(1471,10588976081698453446681),(1472,932356183674699911),(1473,1085491219147604103),(1474,69521204589670402503540930),(1475,1585329197751697487),(1476,1121523863249158325),(1477,1121520017039089872),(1478,8486331036855090659496),(1479,1585329197751697425),(1480,1288059732078313497),(1481,486442092244631612),(1482,1288077325875011610),(1483,130307229155533),(1484,106114683740217),(1485,824256049930616982),(1486,9039931532844889342146),(1487,950360688727310483),(1488,1121523315976634537),(1489,1044962122311065769),(1490,1121523315305160857),(1491,70126220951341723301773506),(1492,1121523315976560841),(1493,1121530463808970968),(1494,936862535235461255),(1495,69521130771167260603596875),(1496,13872496542763148582935),(1497,896312544523829383),(1498,569521335144991680368236626114),(1499,8744783628215627874498),(1500,1080992019110232231),(1501,190221686226975),(1502,614085967264501865862003212471),(1503,1441218405574606873),(1504,869296444452053046),(1505,616563661100750440629039333570),(1506,11437373169657520209951),(1507,594278926414552331282430550159),(1508,4464580488581832212536),(1509,828762948696940713),(1510,132506990280809),(1511,1540294300385599510),(1512,1040450275608510671),(1513,173180866756668),(1514,1121528814205984976),(1515,132506721845329),(1516,4464634531777360658457),(1517,1040449725516931207),(1518,1540294300385599558),(1519,72846340947976033335353538),(1520,235851754471512),(1521,118761685434451),(1522,36574249208858482286215193),(1523,4464630028177733287992),(1524,157786093273114),(1525,522470888994996253),(1526,1121530462130856089),(1527,4243003368770979971094),(1528,824254949143756935),(1529,208914994659357),(1530,7158129430351393734795),(1531,1711558094985519133),(1532,1288055334031802385),(1533,1117024664621359281),(1534,190221686292509),(1535,132506721845421),(1536,277331515718236839119298248748),(1537,277331515718236839119298248765),(1538,4464548965583463874585),(1539,2271889873848535090615370251567138),(1540,916178996508921049908308009042),(1541,824246153117778006),(1542,4243188036700492980303),(1543,136903694680181),(1544,175929981149237),(1545,21475369016),(1546,19260776504),(1547,35737886253078),(1548,225197025745125398),(1549,517944195797983257),(1550,5276165169681594048537),(1551,972895731106177177),(1552,1666456664415027250),(1553,972895730904776839),(1554,75264524646614667106132162),(1555,14228807831),(1556,118761685942470),(1557,29058670640),(1558,277331515718200797126260490274),(1559,1085494518957662409),(1560,113261911916591),(1561,869281595943796752),(1562,3579082729848245190685),(1563,193520556769309),(1564,1040450275608019079),(1565,3579082725447916797974),(1566,7637780809464249835658),(1567,9150404751430072582169),(1568,1666456664482406482),(1569,1121502422705299632),(1570,74960116147105199498666038),(1571,127008090284233),(1572,1666466566462398514),(1573,175926222913565),(1574,59380138115101),(1575,8560329705972183711912),(1576,100616455241874),(1577,1040432129304051847),(1578,127005875232903),(1579,1121523315238314134),(1580,53331683188784),(1581,157232243384334),(1582,75264524651118265860980930),(1583,9187505488733838868674),(1584,208914457788445),(1585,1040450275608289415),(1586,70126220951343373106135234),(1587,29319698144468880494641177),(1588,1121523865866707160),(1589,9187564043226448634072),(1590,136905372664009),(1591,968388282986668167),(1592,15975673097578183122970),(1593,8412683685340961161351),(1594,1121523865061171353),(1595,21475369008),(1596,1121521666038046921),(1597,1044962122311327951),(1598,1121523865061089449),(1599,16443408573),(1600,1121523315305275561),(1601,7084346957107501006992),(1602,1711543786435780661),(1603,1121520016703463627),(1604,1085481323207401670),(1605,190229135376410),(1606,117269494144196338226946082),(1607,292766964349485082),(1608,8892398121998244970690),(1609,35737349472282),(1610,972895731307503763),(1611,8412728729037172129949),(1612,68917073725758914401157277),(1613,1414171518036033547),(1614,1121515068766748853),(1615,175926222954521),(1616,122105197422654854925770786),(1617,7969961822627082592394),(1618,9150670557827942441133),(1619,1666398390298886226),(1620,63778184691741),(1621,436897547869724698),(1622,1085463728604979342),(1623,70428415436174596618125454),(1624,8265082710607321956496),(1625,8264825944946160115767),(1626,968389931650171026),(1627,968387729405657223),(1628,67707778714526292569571424),(1629,873796744135131270),(1630,8265118727857723637904),(1631,8412683685342639022215),(1632,114363102224526),(1633,8486470663288824971407),(1634,8486470663288824971398),(1635,1040432681274695830),(1636,7158124910807975280774),(1637,113812541137055),(1638,72846045570359781437407376),(1639,7932816107608877383704),(1640,1040455773166624934),(1641,69823804979453883109982342),(1642,8486326528305781686406),(1643,1666395641519726647),(1644,15369437304),(1645,129757808771242),(1646,1396179110161997862),(1647,125908511481958),(1648,8412692696942356586638),(1649,1044962121573064870),(1650,9150634525731381903510),(1651,1445686270402904102),(1652,927828944681025564),(1653,824241204979949703),(1654,8486326528305781686415),(1655,127008760782983),(1656,1080926589241925649),(1657,614085967264501865862002835606),(1658,175926222905361),(1659,1008923974476701785),(1660,6752224487990373728342),(1661,7158165463547197513866),(1662,1008893737973841936),(1663,1121528813870399654),(1664,596756620066319953411897024646),(1665,1040445877024710791),(1666,616566986089552809716763525296),(1667,1049465171377447046),(1668,616563056637809104818122801336),(1669,1035947225669755014),(1670,16616688715103144019930474951534026758),(1671,927828394320977935),(1672,927828395126538267),(1673,1080949679992332315),(1674,1080950782457413659),(1675,11806627861681507074078),(1676,11031450212346624032774),(1677,797233348962942992),(1678,1026919682631073906),(1679,8412584591307564245134),(1680,564559297937638673671957897362),(1681,8412526042313250930856),(1682,4243188036700492980250),(1683,810742502202261534),(1684,864790096045736000),(1685,7084337941660231131200),(1686,7158151948349799022735),(1687,66528171671581),(1688,66528171712541),(1689,968389381022015641),(1690,8523413693231168536710),(1691,63779392643101),(1692,101716571013289),(1693,96218878623886),(1694,788217356300238983),(1695,1080977166776803345),(1696,824254950485901447),(1697,1117025214175510701),(1698,9150287705671201398812),(1699,616566985757479882396976824496),(1700,968370137823658119),(1701,7932924197847889428614),(1702,968374537145409671),(1703,53332220198938),(1704,68916704768357243050016915),(1705,71334888435469579178967180),(1706,510083890325488161882828259462),(1707,74961665925838660739186834),(1708,9150233644883486842959),(1709,113257818792014),(1710,14832705692),(1711,65289927304997658451706002),(1712,96768768532615),(1713,8892141388779454971934),(1714,9187577558973266985127),(1715,75264487744119317680521383),(1716,72846193360509896266252482),(1717,62569069330520607659778214),(1718,74055119180119577168830658),(1719,3121495),(1720,69521204589671502350762184),(1721,1117024664621359272),(1722,131957033476281),(1723,8855405544759794778142),(1724,1121523315976298665),(1725,1013423729169260689),(1726,1049465169229701263),(1727,9150404799260976144438),(1728,118761685573767),(1729,136903627759817),(1730,1117015863091470423),(1731,576949579437753854169768378502),(1732,5829855740962542395422),(1733,16443400371),(1734,1117015867252736089),(1735,7896134288640320413774),(1736,1103483076057931942),(1737,9187451444437322227862),(1738,532369531816789994538309599262),(1739,70428415467721786926940354),(1740,1008889887065841751),(1741,96768768655499),(1742,12081062039),(1743,101167352152230),(1744,7121294485151041167390),(1745,8892344068353730928655),(1746,128104850071694),(1747,522468138672390173),(1748,8560298174177856389209),(1749,1121522216330772632),(1750,517967289367846941),(1751,128106460790951),(1752,7600761199081552486428),(1753,869298094457921712),(1754,616567892451844588970341572791),(1755,596756016009279053614869397660),(1756,529893954154155089181849829510),(1757,828762948898119827),(1758,851281496925184150),(1759,69520023853918002529812648),(1760,69520208325863988520140968),(1761,16175112368),(1762,69521204589668203077222534),(1763,101167351849095),(1764,75264635363083714307678375),(1765,1013415479945461788),(1766,68915560944106289157628051),(1767,1562815598869315644),(1768,4464630030377360523290),(1769,4464630033127079116829),(1770,544998783340707869),(1771,936862535235526801),(1772,1121530463808970936),(1773,58639691477383589835980938),(1774,58639654547857848767987850),(1775,7637740263321761865758),(1776,936862533691826311),(1777,828762948898177171),(1778,9187523484988258820246),(1779,1711434386572541981),(1780,4624869764775942602002249773301894),(1781,9150611980242568675448),(1782,1116991675178483832),(1783,1035945575932084363),(1784,7195054434899507363926),(1785,12618581870388051640342),(1786,126457394577517),(1787,106113543323744),(1788,117655865303126),(1789,594278926709731764407953981584),(1790,62266173752288553118916752),(1791,96768768712870),(1792,1085473625417834557),(1793,9187577545228230860983),(1794,8892272009660182266008),(1795,62871780364736984255660168),(1796,968375087236792473),(1797,1666395641519816791),(1798,36574249186309697689567257),(1799,1116991675178483829),(1800,124806650757288),(1801,74962256293718160435437736),(1802,564559297457987292910505246854),(1803,8412526040113757872262),(1804,16443400372),(1805,131949516464240),(1806,136349911810141),(1807,10469916765),(1808,1116992770998689846),(1809,9150548930945954291766),(1810,936862533154881671),(1811,65591568229887283272237190),(1812,5829869268257387700254),(1813,12618117945200002408470),(1814,75263934283211826116313222),(1815,7932924197298468274200),(1816,968375087236792467),(1817,1040432681274720431),(1818,114363102224523),(1819,9187523489936128270516),(1820,75264524470950089563996329),(1821,1040437628540108969),(1822,136904768422068),(1823,1121523313761747113),(1824,9187577554575019221164),(1825,8523364137141049614495),(1826,1396179110161997846),(1827,1121521114201645228),(1828,4464630015532141355025),(1829,4464630030376756543536),(1830,810742502202212376),(1831,68915929865476964667949194),(1832,927840490828922958),(1833,75264524642109965081100456),(1834,3039519),(1835,1292596872448065586),(1836,1035908187906162735),(1837,96768767647783),(1838,963853886832238615),(1839,126458199195695),(1840,126454038126616),(1841,15435972655),(1842,1008905284121591904),(1843,157233854013465),(1844,10604478491),(1845,963870386016215063),(1846,1035926881885814886),(1847,157233317142545),(1848,1085495067438227601),(1849,1441187618913378321),(1850,11437373169657520111647),(1851,1288059732078338073),(1852,1441214007528095791),(1853,1441187618913443865),(1854,11585897383967259476012),(1855,86742641418870307288203286),(1856,2398328957001978265617),(1857,596756620472179850981624332374),(1858,27716214798),(1859,11053899711665533619083909922006352877640889942033),(1860,68009973212874910959411257),(1861,1013427574439329808),(1862,117659959279702),(1863,190229135458335),(1864,157240296464410),(1865,96768768458891),(1866,963876432860856348),(1867,23623114832),(1868,932341891634380939),(1869,2028481148842970340611066358218758),(1870,963856088674574422),(1871,932345739992227975),(1872,8265105181868361785400),(1873,963876433800380444),(1874,1121530462734844057),(1875,963856087935868955),(1876,190229135499295),(1877,4888617852182899839707007041372216),(1878,126458199416918),(1879,2213798457073670995982),(1880,68917073743777711762563266),(1881,193521630584849),(1882,190222021836829),(1883,1288126262196650015),(1884,1445718706331508762),(1885,75263528346770658265727062),(1886,1121528813869342785),(1887,9187442372359699832879),(1888,63145469824522813235295102721363460156),(1889,75263528306233309789995094),(1890,11437526291494759424041),(1891,2028404384168011861222356397809670),(1892,1117015867252981846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400130,get4 s2400130 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400130 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca751c3ab1d45 0x71c5904ecb8b26 0x376416f8eba9d9b 0x1a0448c891710d2) (w 0x1acc324864d0c6a 0x21a639887d90d6a 0x21a435a86351381 0x1f6448c89170b26)) (q (w 0x2b2439886490c9a 0x3a8c48d89111d9a 0x56445188bb1d92 0x102a0acca0f1d1a) (w 0x22ee35f88698e46 0x283c74681d502b1 0xf164dd83c482b3 0x2162507c1c910b1))) (q (q (w 0x142c2374e8d9cd6 0x3a8e29b85c488df 0x3a9275dc4bf0ce5 0x192448c4ec986fe) (w 0x3b3e1d08a8c9d9b 0x247274ec1c31d39 0xad46384ea19d42 0x63c25b8e4b0fc6)) (q (w 0x246c48e83a10b26 0xa647254ed19222 0x19241d0859309e2 0x244c4728ed11146) (w 0x3b4648d891d1222 0x1fe45f582c11d0d 0x20ec74e81cb1c96 0x21fc48988e50386)))) (q (q (q (w 0x3b4442c83a11222 0xd6c40c891b1bf2 0x392e48e8ea106ba 0x18d43fc82db0ce1) (w 0x1ad448c84950942 0x1cfc50b8b870b72 0x22025c3c74513aa 0x3172743c36706e2)) (q (w 0x190633886730c82 0x2dc635a863516e1 0x1cfc3a28a1713aa 0xe44072875498bb) (w 0x38459640e5872a 0xe4c22d8059010a 0x268c4ae8bbb0d6a 0x164c0c78c5909e2))) (q (q (w 0x285c4ea8ec10c96 0x1d144a8873113c6 0x3a1c3fc873d0e7e 0xad416782db0792) (w 0x244443f891311ca 0x194c0ac8e4b0742 0x24442c98c5c8eab 0x37d435a4c5d8742)) (q (w 0x97c3bf87e31d52 0x164c0c784f118e2 0xe84488891311ca 0xf1c1a18ec30bba) (w 0x392c1d0875518ba 0x3402278c6531146 0x29bc11b8a29089a 0x3a1c6e68ddb000e))))) (q (q (q (q (w 0x239c48a82cf05aa 0x32c23aac1591c96 0x19c424b8cdb0162 0x18f43e282af1382) (w 0x3a4c6ed449784d2 0x8b44408dcd1a5a 0x1d5424b8e870e42 0x56472588e7122a)) (q (w 0x125e45184f110b2 0x24441668eb30ff1 0x1d5611b8eac89e3 0x1d144ea84f1055a) (w 0xd0c74383c704d2 0x5644518e4b0742 0x2572278c4971232 0x245c66387c58222))) (q (q (w 0x293262ec1590c8a 0x3172638c07f04be 0xf2439e8c5d92a2 0x164c35a4d018742) (w 0x340462e87d90cb2 0x228c1d0891109e2 0x2a92278c4971232 0x285c4ea8eb317ee)) (q (w 0x1cfc3a2873113c6 0xe841a183c70e7a 0x30f2552c9111236 0x12544808af7089a) (w 0xe841e48c59170e 0x2e1e48881590b26 0x2e1c15a87550e41 0x239c2788859154a)))) (q (q (q (w 0x125c48c88a302b2 0x366c6b08cba892f 0x13c611b8cc70676 0x392c4888ebf092d) (w 0xc646b3449791a2 0x31c41ca47219aca 0xe4a3aac18f1346 0x1cc44ae8aa5933a)) (q (w 0x63c1e4873d12a2 0x317609a89cc970f 0x24025d1c25b1745 0x132c3394c718c9e) (w 0x1fb475544cb8c1a 0x23441d084970c1b 0xc5418d833a8fdb 0x2c842ce8dd09a03))) (q (q (w 0x20ec48d8e830886 0x239c25f87ed0f6a 0x28a446883a1092e 0x2c8674487f88fdb) (w 0x245c3f686451231 0x29bc60547ed923a 0x1d5417788590682 0x1cfc0ac82370b02)) (q (w 0x160639e873112a2 0xf1c15a834309e1 0x16026b2c3a118ee 0x160648e891b1bf2) (w 0x37463aa8a0f1075 0x239c3f685811ac9 0x228c0ac88d10742 0x20ec30689008b03)))))) (q (q (q (q (q (w 0x278c50b8bf70c9e 0xe8439e873f0e62 0x2c841e3460d9236 0x24641d0860d19ea) (w 0x247446884970c92 0x326441d45818b02 0x1ed45838bf718da 0x1cc44f18a17097e)) (q (w 0x31dc39e873f1452 0x183648d88e7122a 0x1ed433886251d05 0xad451488e7097e) (w 0x234424b85810c1a 0x216400482668c1b 0x2b543aa8e870836 0x25443988c6d0d56))) (q (q (w 0x1cf46128a4718d2 0x183411b8d650c16 0xe8424b88e7122a 0x99e0ac858111a2) (w 0x278c50b8bf71ba1 0x1cf439f89510e62 0x246432289171aca 0x125c473891b04ce)) (q (w 0x99e0ac88d10742 0x18361338e5f1145 0x300404680390189 0xad448086b10ff2) (w 0x285c36c8495099a 0x1d0c5ea866d15aa 0x16342cb85990e7e 0xf1c40c82710c7a)))) (q (q (q (w 0xd0c1b98e87151a 0x309435286ab0d02 0x2394329860d0c16 0x125c47389151226) (w 0x5642c088d10742 0x3a2a046c2671146 0x2fdc41d8a0f1cde 0x1cfc50b89e30e62)) (q (w 0x31dc39e89511236 0x23448c8497057a 0x23646882671146 0x39ba133c22d1b3d) (w 0x19b2138c5931652 0xa0436942bd9a0a 0x44c08b8461009a 0x2d540d383950d6a))) (q (q (w 0x1bf437886cd142e 0x5ec1d5878f0f0a 0x182c16c8b8c892f 0x1a0c422458186da) (w 0x1b4e26e867c8c1b 0x16e42a084a1121d 0x116c35a47558b6e 0x1fb61a28ca10ea2)) (q (w 0x15a40cc0af0561 0x129c3a948a38562 0xf2a473c53f0a72 0x283e1a589158586) (w 0x2e52590c25d02ed 0x2702634c12d1416 0xaca650c28f0512 0x15044014d05815e))))) (q (q (q (q (w 0x25c23aac7550b6e 0x1d542d188471b62 0x10fe21f80408eab 0x34fc3fb849f0ffd) (w 0x15040be8d249a7f 0x359640187e91002 0x24226e8c4dd0ed9 0x24b26fac64f0c9a)) (q (w 0x23bc4838ba70c96 0x23be2ea83f90bae 0x2042725c64910c5 0x10f42bc4e5f8a86) (w 0x3a0e35486a70a16 0xaba743c5930ee1 0x30fc4074e89859a 0x2b844084c3f954e))) (q (q (w 0x4844034ae1954e 0x229a745c5191cd6 0x243474ec5930c9a 0x15c32788e110f6) (w 0xb4c11682b09d43 0x87c0088e4e9d53 0x3aae1bc86a89c9f 0x2f723abc75707b5)) (q (w 0x24d468e4ebf8806 0x193c324890a9a3b 0x200c1a787f09d83 0x3b460ff833a9d87) (w 0x6aa769c469099d 0xa7c1cb4ed58b1a 0xa641e44ed78662 0x2544399873d072a)))) (q (q (q (w 0x61c41c4ed98dea 0x3b7650b8bf69db7 0x8cc6cf4edf93c6 0xa741508c929dc3) (w 0xe840c78ed91346 0x174c2e7869a9db3 0x3b9630586aa9dc7 0x300a473c6c511cd)) (q (w 0x300e35786b308b6 0x3b9e1f483e30bed 0x276e37b829b13b5 0x3b42774c2551b3d) (w 0xf8c11e4ed18406 0x4c2775c3e9001a 0x5c3c641318dca 0x4d43b546e5801a))) (q (q (w 0xd3c2a086a09ddb 0x22e41a7890e9ddf 0x15ec1a78dec9de3 0x3bce31d8bd49bdb) (w 0x4400580150f21 0xbdc26e867e9deb 0x24bc47a89849def 0x1f8c3594985911a)) (q (w 0x6440c986c09df3 0x2cb420384de8323 0x162c2c78591131a 0x20ca203c4dd0b0e) (w 0x1e2477944df8b2a 0x182c355856f0aee 0xa3c336456f86e6 0xa0e1418e4e9de7))))))) (q (q (q (q (q (q (w 0x3bee42b8e6f0fed 0x3bf610a821905d5 0x1bdc39987291dad 0x13dc1834ed78dea) (w 0x1db45fb86b301b6 0x28e450b81a50f5e 0x316c37a86ed0e66 0x7b206dc3ab0112)) (q (w 0x3bd227bc3d705ce 0x15544874ef59262 0x15543f34eff902e 0x16e477f84a11006) (w 0x34445954f018b6e 0x168c4234f03902e 0x3c1e2d188389e0b 0x3c02784c5930b6d))) (q (q (w 0x2fe442c4f0b8b26 0x1c8419f4bf98ff2 0x3bfc24f895a9e1b 0x3c3e2d885b70b72) (w 0x31c2788c5431041 0x367a638c2951d42 0x37e43594f139a02 0x10e45674f15923a)) (q (w 0x143435785790c6a 0x182c6ec86ab0d02 0xcf411d81549e2f 0x15e278ccb8d0676) (w 0x33641994f1b8d22 0x15e42078b5a9e3b 0xc64348833b0f12 0x182c0ee8e370f62)))) (q (q (q (w 0x2be278fc36d1bb2 0x3c7a790c11b0a86 0xc6427b8f19002e 0x37643058e370646) (w 0x2d9a27bc36d14f2 0x280c4ae4f1f8112 0xec49e4f23979e 0x250201dc88911e2)) (q (w 0xedc41d4e879d0e 0x244c16f804907ae 0x3c96440887f11ca 0xcfc29a80311989) (w 0x6cc0498d109e4f 0xb8c0f64f29836e 0x84c10a83bf07ae 0x1a9c2b2861885c7))) (q (q (w 0x3ca2795c36d0fca 0x6aa796c78f0dfa 0x3cbe1db83d70516 0x16c453f8f2d1e1d) (w 0x77469f85029e5b 0x1e0c7844f2d9e5a 0x3c2a799c9511e63 0x2be24bbcd0f12ee)) (q (w 0x17cc29a4f359dfe 0xb7c77983d69e6f 0xb8e0ee82e29de7 0x1e61db80790355) (w 0x16dc3fc84971d29 0x23946c6859304e2 0x125e0ab85b110fe 0x81274ac3fb0afd))))) (q (q (q (q (w 0x240279cc14902a2 0x36a424f85f30916 0x110c78b85b71232 0x25445a58a170f06) (w 0x25742c984950dea 0x2be2480c5b10a06 0x3c5e30587b10a6e 0x7b479dc3b51b65)) (q (w 0x3b02175c21905d6 0xfa462f4f179e2e 0x182c4d0875b0f62 0x140c24a89f09343) (w 0x3cfe0ff83e51e7b 0x4408784691e5d 0xbac26b8a8303da 0x27c4576809900c2))) (q (q (w 0x360c4d08f3f089a 0x16c44808e311e2e 0xef453c8f2102ae 0xb41b68295171a) (w 0x1fe2480c111077a 0x12441d81dd04e2 0x3c5e43f88e51226 0x1dc06981dd1aa5)) (q (w 0x317c315861f05d6 0x298c2ff8dd90422 0x1de3f2836d14f2 0x29246878f33036d) (w 0x1dc79582e70cd2 0xa5478b81510a52 0xdb435381110b62 0xc6462187e50a6e)))) (q (q (q (w 0x3c419b82ff062a 0x3c840ab890105de 0x16c46c68af880ef 0x354e5fb89449203) (w 0x1e0c2db85551a8a 0x25443998a39142e 0x24c53f81b70dea 0x16c44bb8f3503ba)) (q (w 0x113479e497782ae 0xcec5c689771e7e 0x24040a88149052a 0x3cae0ab811100ee) (w 0x3cce668862b1e79 0x37ac24a863d15f9 0x1554281874f1272 0x44457c4deb8a6e))) (q (q (w 0x4444bb8f331bd6 0x55c3278efe95f3 0x3cb4799894e9bd7 0x3cac1b1833515f2) (w 0x4440ab82951202 0x324457e4af980ee 0x29241f1840d168a 0x16dc2dd858d092a)) (q (w 0x32463268956968b 0x3ccc4a88783168a 0xa54173897712ba 0x2d1608881570b62) (w 0x3c1c2dd849f1329 0x25443c18f0f1bd6 0x80a6f5c1571e52 0x37ac24783e5089a)))))) (q (q (q (q (q (w 0xbac06980cb03ba 0xa544808151168a 0x1dc08881570b62 0x36cc18b8319043a) (w 0x3c417f83371a02 0x182c71b407795f2 0x24061b683151b82 0x3c5c5ad8adf1e4d)) (q (w 0x335433485370062 0xbec6f287e51bb2 0xb7c17383330632 0x29e414a89011886) (w 0xdb419e82ef067e 0x3a0c288869495bf 0x3ac07c8f2f0a6a 0x3c7417f85f301ea))) (q (q (w 0x1a5c17581ed1c6e 0xcfc19e8a790e42 0x13ac29a42eb86da 0x17cc29b8f170ab6) (w 0xc6417d8de50fca 0xdb419e82ef067e 0x244c024883a95f3 0x3e429a887f11ca)) (q (w 0x38dc17f85f303ba 0x2b7c39082eb15f2 0xcfc53c85b1052a 0xbae1b6833d05de) (w 0x21fe1b68de51c6d 0x2b7e48684a11001 0x1e3c37e864f1df5 0x2d160ab8af99e16)))) (q (q (q (w 0x37ae2d88d8d1e2d 0x3a0e5ab84131969 0xcf417782fb1bd6 0x3c9407c8b569e1f) (w 0xcf41778f0f05fe 0x87458187889e1f 0xc417f8b5b1bd6 0x3c3c11f8009001a)) (q (w 0x3c841758295168a 0xcfc19e82ef02ae 0x1eac29a4b4580ee 0xbfc7928ef301f2) (w 0xf5c6e183150666 0x3c841758b4505ce 0xcf4177833f02ae 0x6bc1cb4b4580ee))) (q (q (w 0x97c37e86cd1346 0x113c2dd86330f1e 0x2d5c24a85ef12ee 0x18f453886710cda) (w 0xffc1fd833305be 0x14c421985370afe 0x3c07c82ef0a6a 0x125c2d88c510682)) (q (w 0x1dc1758b4506c6 0x1e221ffcf2102ae 0x337c5ad85330a0a 0x28b42ee8b570826) (w 0x2bcc58184ea8bdf 0x2be42f7823f0012 0xf441494977852a 0x4403a826b0c7a))))) (q (q (q (q (w 0x14d203ac2e71b86 0x131c3d5840109ca 0x5431e86710cda 0x8ec265807503fe) (w 0xb9c6e18a2d06c6 0x29c431e800a80eb 0xb9c6e18075047e 0xa5424b83ff12ee)) (q (w 0x55c790807705d6 0x19ca03acb4506c6 0x2d5c760426b8be6 0x9c44014293892e) (w 0x3e4149894e87ff 0xbac14a8c510682 0x1d40ab8f2100ee 0x125e03a8ec08527))) (q (q (w 0x1414315896d13e1 0x104c66f853316e6 0x1774766849716ae 0x3c8403b82eb0b62) (w 0x2462175c07502ae 0x32d457944979d5a 0x8fc0048031092e 0x1dc14a829305d6)) (q (w 0x2d4203ac0751e42 0x311c4c54077889a 0x17742098cdf16e6 0x33b47128cd48527) (w 0x85477042eb98a2 0x24f434186b08997 0xffc3c28a170c9a 0x2d1c24a86350b76)))) (q (q (q (w 0x367c12a8e370ce6 0x55c17184cb042a 0xb941eb83990b62 0x132c4a7807506d2) (w 0xffe03a8369052a 0x367c12a87b11921 0x14dc1b484cb042a 0x55c2d8807507fe)) (q (w 0x29e47868b8c80eb 0xa544a743ff86da 0x25de1b484ca92db 0x2bce1b482151c71) (w 0x2baa57cc4130a65 0x3852581c3330016 0x2d16008821f0016 0x14c429a84330afd))) (q (q (w 0x2d461f28990968f 0x3e46c58e0309d5 0x1d4327885696e7 0xaf417284f69923) (w 0x13de1b6860b1342 0x13dc4d0c64d10c1 0x217c0ab85b1052a 0x392c648807510aa)) (q (w 0xfac2e44c9180ea 0xd7c3628c2d0f42 0x1a6c34f83a9074a 0x285c4b386b30d5e) (w 0x164c2db87850f0e 0x2a742aa885d1092 0x1d4648886710ca 0x1d603a8e4b0ca6)))))))) (q (q (q (q (q (q (q (w 0x2c8a1afc1dd1009 0x210a1f5c02f0a52 0x23d4446892f0092 0x5bc13887e69647) (w 0x21fc1918c4305ce 0x182c6ec87b11c6e 0x33b632488229923 0x3a9c5fc4deb80ea)) (q (w 0xbbc3248b2297f3 0x1bf44ae8111067a 0x76453f85b70f1e 0x2d442494b238b62) (w 0x2c8e5918dea96a3 0x3b7a648c0751922 0x1e0c3c288050d9a 0x1f9c2db81dd0f1e))) (q (q (w 0x380e412859304e2 0x359270acd0f1345 0x38542f78bf91cde 0x1bf44ae8111067e) (w 0x76453f85b70f1e 0x380c64885b1052a 0x1d470181e300ea 0x5bc43f4b239646)) (q (w 0x2cba648c60b0f62 0x182c3d84b2f826a 0x285c3c186c89acb 0x164c73786f512a2) (w 0x13645e888168d93 0x7746a284d10c9e 0x152c2a886c90fce 0x20944138d8d0d06)))) (q (q (q (w 0x14dc2d8881d1026 0x5ec06d4e038ca6 0x1b2270ac803108e 0x1fe447289131bf2) (w 0x241443d80488ff3 0x17bc177883911c2 0x1fe40a18e09067e 0x38542a585510a82)) (q (w 0x78c0ec8a7f0c9e 0x16c414a83271c06 0x14dc6b2865300ea 0x37ae6f588e59646) (w 0x37e677e83231885 0x17cc5418b5b1d81 0xa546fc8d9f0d2a 0x16c429b86a90f62))) (q (q (w 0x37ac0f18b2311ca 0x10408682fe9c07 0x14c462380f909d6 0x3b340a18e0918c6) (w 0xc9c53f8e150a82 0x132c0ec85370b62 0x38963248942821b 0x2c8c472810d1bd5)) (q (w 0x4366f581e31c06 0x28a2472c0751cc1 0x5bc33482eb1d42 0x1f9435385370ad2) (w 0xb7c78e8b2f0632 0x2bcc5c689011886 0x359c6cf49018d2e 0x5bc3f24b2394f2))))) (q (q (q (q (w 0x2c8c10a8df907fe 0x43414a88e51202 0xbbc024835e87ff 0x202440982e3171a) (w 0xffc0f185b1103a 0xb8e0868075052a 0xd7e32682710ff9 0xcfc01880f919a9)) (q (w 0x50c70485330a62 0x152c2a885410ff2 0x29fc70a835f0a6e 0xa54193865303b2) (w 0x43417188e50b62 0xd7e018823e85c7 0x43414a82e3129d 0x43608688e485c7))) (q (q (w 0x4321ffcdbf1719 0x2102086c2e303c6 0x76440342e38092 0x392a3fcc10d00ea) (w 0x1644c648e59922 0x136c2a884a7072a 0x16e47348b5909a2 0x27540f187eb17d6)) (q (w 0x1f8432786cd13c6 0x2a7425b87e30fb2 0x168c1d588e510ce 0x201c43287f91052) (w 0x2684086885d00ea 0x1544364410d821a 0x204c40e82710a96 0x1d44138683100e)))) (q (q (q (w 0x20940ee87e70ca6 0x4341b6807506d6 0x1d4086836b19da 0x209424a8a928d93) (w 0x33b416f863d0ce2 0x1b2440285a30756 0xdb41b48e4d104e 0x1d4086836306d6)) (q (w 0x1a0c2a08bea80eb 0x43649e8841122e 0x33e2364c1c700e9 0x1fe60038dc70332) (w 0x1eda409c2131559 0x10e42198acf0c3e 0x21fc286814f0af2 0x10ce6b2860b1bb2))) (q (q (w 0x23961f2844d1da1 0x29c5e786e51da1 0x1b9629084030926 0x240648d8bf71075) (w 0x4440a288e50dc9 0x7d439d88a68dcb 0x1e2424741f58f1a 0x145c0fa8013014e)) (q (w 0xbfc539821d062e 0x229a0fac4ed11ca 0x373468e888711da 0x1e2433843179b76) (w 0x145c10d82df0c7a 0x3ac07c8693062e 0xcf40fa80171b76 0x278c50b89010dca)))))) (q (q (q (q (q (w 0x1e0c3c286cd140e 0x16dc638864f0f1e 0x31542ee8d8d0ada 0x10cc2d58a7f12ee) (w 0x13aa0fac5b100ea 0x2d5c299850501f2 0x2fdc41c43178826 0x278c50b864f121a)) (q (w 0x1e3c3c187850d9a 0x53c19e83171e02 0x10cc0e38a7f03ea 0x3c9a0fac5b100ea) (w 0x10ce0a78b7305d6 0x145e326864f0075 0x278c3c786cd1202 0x16dc3c28a170f06))) (q (q (w 0x10cc2b6c5b114fe 0x1f9435385370cd2 0x71c18a8a7307ae 0x2bcc1ff8b8d1b76) (w 0x10ce0fa8075052a 0x15b62d88d8d0ad9 0xffc11f8dbb0ff1 0x15b40a7833f0a32)) (q (w 0xa5421981c7155e 0x36c20fac1f500ea 0x150c48c44338b46 0x124469f456d9046) (w 0x150c41d45ab892a 0x2dcc79b4693900a 0x53c19e833f10fe 0x223445389408dcb)))) (q (q (q (w 0x1fe6327864911ea 0x1b344f18a171202 0x16dc3c787830f0a 0x1eba443c5b114fe) (w 0x16ac0de833d05de 0x1f8436689d50b72 0x1a4c1d586b30fc6 0x1a046fc8d9f0be6)) (q (w 0x221c29b8da90d52 0x7d42ee80750dca 0x1b242d88a7f052a 0x1fe63fc8ecc8dcb) (w 0x53c19e83171d81 0x1fe218bc1f500ea 0x29fc37283171b1a 0x1b240fa85b10bba))) (q (q (w 0x7d60fa8295129e 0x19244218e1b1951 0x7440fa43179c4a 0x7d603a81cd00ea) (w 0x211a364c0a7131d 0x2ffc70746e59aa6 0x1b94350869f0c02 0x1b344f18a1712ce)) (q (w 0x1e3c3c187850f0e 0x16c46c68a7f0b6e 0x71c1ea836906c6 0xd0c1b5836d00ea) (w 0x2ae437247f983ea 0x1e0c4f18785142e 0x29fc2dc878f0d9a 0x2fdc41248878b62))))) (q (q (q (q (w 0x1b944438d450aaa 0x1e1436689e3142e 0x18042dc878f0f06 0x18f4338866d092a) (w 0x16c453f8dc3002a 0x1b2431e8ab6910f 0x31440ff8d570022 0x1fe40a78a2d110e)) (q (w 0xd8c1a185b11b86 0xf541b4836d06d6 0x1d462a81c703ea 0x16c46c68316910f) (w 0x24063c18f0a91db 0x13645fe841313c6 0x14dc6a285310a66 0x23b40a78a7f062e))) (q (q (w 0x1d40e385b1110e 0xc5e0fa836b06da 0x370c538863d1605 0xd8c14a87f9029e) (w 0xc5c03a83d506d2 0xc5c4a781f506da 0x1d603a81d1052a 0x10a0fac0a70381)) (q (w 0xa44238404384ba 0xc5e0588dde8523 0x38a215fc295057d 0x4f466741bf837e) (w 0x1fe61938e8a88e3 0x2f7a443c0131be1 0xfc43da48ed87fa 0x2a4e1b38de48f6b)))) (q (q (q (w 0x3652556c2151c7d 0x185c2c04ab7829e 0x29c66e18a708b03 0x36f2567c3f918f1) (w 0x17446004af38636 0x2dce2e88c2c9607 0x2a5a5efc3f71a8d 0x86c3204a9783f6)) (q (w 0x2fae1b68e368c83 0xaf2390ca790e41 0x3bc0df42bd9b86 0x221e00b8886837f) (w 0x2b3a476c3f111d9 0xfbc5ef4acf886e 0x11be6e1846e97bf 0x1e343c98dd30f29))) (q (q (w 0x16ec21985b697ff 0x13561fb84d48867 0x30060a581450401 0x1b5e36b802b1969) (w 0x32aa3f4c5950fd1 0xda47744c2d830e 0xe4a638cce5042a 0x19244924c798d9a)) (q (w 0x32a632589029923 0x248a655c2790721 0x1d40ea8cb58c9a 0x339669b883c999f) (w 0x249c3418911038e 0x754494807503aa 0x3c7c3fd4cf980ea 0x20f40ec81dd1036))))))) (q (q (q (q (q (q (w 0x1a0c48884dd09a2 0x33926a3c075124e 0xf046a38d8d137e 0x216c49389290d06) (w 0x26fe03a8cf91222 0x1ffc4318f1f1281 0x339676686491046 0x3394766854919d9)) (q (w 0x2a7469b4ce59c4a 0x20826a9c8291a8f 0x355e53b88411c1a 0x3c8c08d8d371009) (w 0x17fa6a9cd530d06 0x2c645ad8d678c56 0x243449e8d95897e 0x293c201864f0c9a))) (q (q (w 0x219440088250112 0x339667282951aa6 0x15244028d311049 0x285c78a4ce599ca) (w 0x2fe41d586f50b3a 0x2fe667288591076 0x1ccc51c8a170dc9 0x46c0db8ce58dea)) (q (w 0x200c413891d0112 0x7a40f38bf910ce 0x26fe67c89bf03c2 0x248c49285811381) (w 0x193432482ef0c6a 0x1f6435387af18c2 0x1dfc4f186810d9a 0x29fc26e8bfd09a2)))) (q (q (q (w 0x249c1b681c7107a 0x15bc27b458180ea 0x19244818923124a 0xa542c0864f0c9a) (w 0x1d4475836d14f2 0x13de03a8911137e 0x29dc06dc59d01b5 0xc9c3fe884110c2)) (q (w 0x35922c0c64d0d2e 0x218c5fcc60b184a 0x33e61b68a7910aa 0x34543ff80db1085) (w 0xc6400b8f1881b7 0x182c6b28beb184a 0x2ab467c80db1bb2 0xc9c14a86490b02))) (q (q (w 0x7841b68a790d2e 0x7544df81e703d2 0x22462d40db89ee 0x13de4328801108a) (w 0x15a2c0c1871081 0xda406d821504ce 0x2fae6548922937f 0x32a64a18645127d)) (q (w 0x33e632386450075 0x33e44a08de71085 0x29fc2db8785142e 0x208c08d8e869aa7) (w 0x354c0e38cf910c6 0x248a67cc4971b1a 0x33e46d4c9250c8a 0x354e6a9849699f3))))) (q (q (q (q (w 0x125e6a98541092d 0x249c6a9cd311079 0x33e40ec84971222 0x24ec325890a892f) (w 0x125c6544cf9928e 0x16e43ea8a20892f 0x240a6ddca7f1a7e 0x36fe4928dbd8c8e)) (q (w 0x55405481d91b76 0x371c6f181bd040a 0xb2c1ea8e11198e 0x2934156807f0196) (w 0x125c11b861d0c5a 0x125e4df80db00ae 0x24f44308d57122d 0x28e476e4d578c8a))) (q (q (w 0x2cac6ddc6f50e66 0x208c68a88631086 0x32a46ab89411232 0x125c0ea81e703c2) (w 0x371c07881549aaf 0xab41ea8cc70676 0x8dc709862d149a 0x79c0ea8d5700ae)) (q (w 0x125e4df80db092e 0x13c24dfc2371e25 0x15a6abc23714c6 0x18f46914dcd9462) (w 0xb641b18a711b86 0x125c56580571462 0x122469a4dd381b6 0x18b467786710bfe)))) (q (q (q (w 0xac46e18d23050e 0x8dc16c8363055a 0x2b2c6e980571462 0x3182565c49701b6) (w 0x1e1441c8f07142e 0x2fac08684330c96 0x189c15780b1021b 0x33be31a80db00ae)) (q (w 0x22a64948f051151 0x18d445481d119dd 0x1bf40db8a5299df 0x34041df4dd38fc6) (w 0x168c3064ddf851e 0x20826f2c6b50d62 0x11ec23c864b149e 0x1bf44ea8f030b76))) (q (q (w 0x28a46f287e30fc2 0x2cf441e447994a6 0x11e4488881b10b6 0xabc12f86290d72) (w 0x11e45f549118c6a 0x7b431a89110146 0x22a46778ddf046a 0xf4c1cc8a710c6a)) (q (w 0x2abc6c680db00ae 0x11e624b8acb07a2 0xed41db82671a45 0x26fc1e98dc308f2) (w 0x2b2c1e880db00ae 0x2ffc4424479892e 0xce46e381351223 0x28a61cc82b11b36)))))) (q (q (q (q (q (w 0x293e15786290d71 0x293c0548b2f1221 0x22a45148235021a 0xa3c1df86350732) (w 0x3aba086c9bf14e2 0x4d43b5879302f6 0x97c03f8dc70222 0xab41588d9b0672)) (q (w 0x10ec02048a98732 0x10ee0548dd28083 0x244603f8f15139a 0x273644280a917d5) (w 0x15043ca843b0d69 0x29fc03f8911139a 0x44409a8627055e 0x22a411a804102ee))) (q (q (w 0x2aa4190810d0a6e 0x29c431a828f077e 0x78c0e681d9155e 0xf4c02b89bf08f2) (w 0x36c565839907a2 0x341c339410d892e 0x371c05a8b191c0a 0xab41588d9b0c52)) (q (w 0xfdc53d8db68877 0x19cc30d83ef08f3 0x1832454cdc31c0a 0x183635a86b10b3a) (w 0x2446045864b0ff9 0xabc05a800f1b71 0x10ec11a88a90c4e 0x29c414783bf1552)))) (q (q (q (w 0x2b2c1e889bf155e 0x7540f4805705b2 0x125c08681e103ce 0x191477a40db81b6) (w 0xf460548dee821b 0x10ee1f183f31779 0x218453b8aa516a9 0x255a24bc84103aa)) (q (w 0x313461b897f03c6 0x125e42084971246 0xe524dfcd451079 0x123a4e6c2af04be) (w 0x18ca514ccdb054e 0x162412f86350886 0x278c4ea8395092e 0x1f643f086fd0d9a))) (q (q (w 0xeac2ce86b30fc6 0x24f442085810d06 0x112224bc5cb0c8a 0x9dc13284590ec6) (w 0x69c1ca8589009e 0x1f6437886cd13c6 0x16740c386b30fc6 0x210c1d5864d0c96)) (q (w 0x125e24b8e1b1276 0x1b1c19a8ae51245 0x13442ce82ad09b2 0x1a0c1d582690c7e) (w 0x24b44208e6d1042 0x293e2e58343127a 0x1b1c19a8ae51249 0x13442ce82ad09b2))))) (q (q (q (q (w 0x3bd41d582690c7e 0x24c470d88431046 0x33e452786451282 0xd0c06d83d5129e) (w 0x125c1b4836b06c6 0x854133436b8b96 0xedc16583d684cf 0x1b1e2c98484892f)) (q (w 0x191449e892312ae 0xdac0f081d9149f 0x740408a8e954b 0x25744d18bbb0d5e) (w 0x138437e89e3142e 0x2d7c3c787830f0a 0x164c0c785b70c96 0x24944ad87ff10c6))) (q (q (w 0x7840ee81c703b2 0x386c49d888d1282 0xdae654836b154a 0x3062552c64900ad) (w 0x191c51088391db6 0x44465d82ef0152 0x390c663833b1b8e 0x18b452682ad07aa)) (q (w 0x2a9411b8a631c26 0x2b2e1b5897701b6 0x1ffc0448dbb0369 0x7540f48d1510c6) (w 0x210c02b8075124a 0x218c37a89a2967b 0x61c7218d9f01f6 0x1fc1e783d50b3a)))) (q (q (q (w 0x384c3168a4d055a 0x24c44218b3d046e 0x36c4bb8acb1282 0x5ec1c943cf86d6) (w 0x7846484acb8756 0x2cf602b8075079e 0x2ef61b482d109e1 0x2ffe6de86471e69)) (q (w 0x306669f818f130d 0x28845ff892512b6 0x331c0888f390152 0xb5c0f081c703b2) (w 0x18b452682ad07aa 0x298c5de8e13079e 0x2cf41b580db046e 0xf3e29b8be286d7))) (q (q (w 0x12da59ecccf00ad 0xeac2ce8e6f0de6 0x24f43fe884110c2 0x32d40f481e10c9a) (w 0x1bce02b8075167a 0x2cf649f864d1161 0x28fc68746f38de6 0x240a51fc07f1b46)) (q (w 0x134432784d916ae 0x754493883d0d06 0x1d437980db029e 0x1bf43e24bff80ae) (w 0x12dc26c87e316ae 0x193c4818a7f09a2 0x249c41e86830756 0x333e02b807510b6))))))))) (q (q (q (q (q (q (q (q (w 0x1acc345868d09c5 0x2b2c2ce80fd0eda 0x1bb43998a39142e 0xeac0bd81b50dea) (w 0x3f6412884510ca 0x379a271c4131b29 0x1bd450b8cef8b3a 0x193c2718efb1072)) (q (w 0x79c0f48a3f01fa 0x14641938bff199e 0x15c1b586f301b6 0x18cc0318aec81fb) (w 0xcd4331888511ca 0x8ec2f78b5b0292 0x18e2098cd118f6 0x1e40d583b51c21))) (q (q (w 0x142c287806100ba 0x1e245ed8bd10166 0x19e44f88aed09b2 0x1eec03185c70c56) (w 0x193c48189a30dea 0x24843fd86830112 0x71c42d892711d6 0x1d407e81e103ba)) (q (w 0x1bcc4bb80db00ae 0x33940da406386d6 0x211c4338a3f02f6 0x24a40f081d503d2) (w 0x36c03188b100ea 0x204a031c36b0de6 0xaba03cc21506d2 0x26d426780b10c4e)))) (q (q (q (w 0x74463886731362 0x3f616c814f03aa 0x1e4c3ca8cef0f19 0x44404b80a31ba6) (w 0x38c4704833d03da 0x2aa41b1823500fe 0x189c69182ad055e 0x29c407e8dc30c7a)) (q (w 0x36c03182d900f2 0x183437244cf86d6 0x6dc37a87331472 0xe640888dd314a6) (w 0x36cc454807f067a 0x348c1578aa906c6 0x133c0f38d430c4e 0x1e4538863501fa))) (q (q (w 0xdac03182d91b86 0xda413340db81b6 0x18f479d8d2281fb 0x3f45388dc301b6) (w 0x36e1b5806305b2 0x13c41b182691a45 0x8dc1568a63177a 0x18c16c8dc301b6)) (q (w 0x2cc249406386d6 0x341f1801307ca 0x3f65e58b8c81b7 0x24921b1c25f0721) (w 0xda64a189190a82 0xdae1f783e70875 0x366a21dc7d51d65 0x25c74944cf845a))))) (q (q (q (q (w 0x4360868e6c89c7 0x143e46c864511b5 0x336c247828d1501 0x9b422680a9055e) (w 0x1e4432287808bdf 0xe842c98c048c1b 0x16c42878a4f1046 0x50c43546e580c6)) (q (w 0x1914363893c8de7 0x1f562c987da8d8f 0x1b1c70d88138742 0x3142363c0630a1e) (w 0x52454c34101f2 0x1004704863f06ca 0x24b44358a2301f2 0x33e432285ef081a))) (q (q (w 0x14cc2d8836b0b96 0x14dc29888a9045a 0x150404686e50286 0x22c64a780630d8e) (w 0x3dc0c78a2f10c5 0x17bc4f187910b0e 0x164c7658cf90fb2 0x22c446d8e1b0742)) (q (w 0x2340a1853109b2 0x253c36385370a82 0x3322363c6e500c6 0x27c0f946e59996) (w 0x23960a18c5c9163 0x13ea4bbc13b1dd9 0x14c404649b58132 0x11ca51fc5370a82)))) (q (q (q (w 0x23944054a4f8896 0x13d44c648e581de 0x201a27ac5890b0e 0x29c6088814312ba) (w 0xb12379c6f31015 0x1e3c3c3874712ce 0x197c32d8878858b 0xe2a162c2c50b76)) (q (w 0x3b44106821102ae 0x196e28c836b0de6 0x1ffa379c6cd1399 0x1d3c200487983ae) (w 0x273651180170ace 0x28ba5adc0a51351 0x1b1c6544bbd828a 0x1026204890c8d8f))) (q (q (w 0x13ac1fb85051b89 0x2f6e04b87a29797 0x24f201ec03d01a9 0x10265e785210812) (w 0x145a538c14f14e1 0x15c04685178a82 0x2f2e5e58cc497ff 0x53c62eced910c1)) (q (w 0x193446c805719aa 0x18c02b8bff18e3 0xd6c48a4bff801e 0x21ec0c78406922b) (w 0x1ff2203c64b121a 0x4ac203803b0762 0x10240888a2b14a6 0x281c4f189671dc6)))))) (q (q (q (q (q (w 0xf4478487830f0e 0xee023808d0a82 0x2a424783050c65 0x6da182c26d089a) (w 0x1e3c79a86fd1222 0x3bfa1d8cf0914a6 0xec4203c9570c96 0xc145e581110286)) (q (w 0x9b45ed803b16b6 0x16c403185cb17fe 0x133a01dc00f0d8e 0x268c432440985aa) (w 0x333e3418812899f 0x15c32688d9127a 0x52438f8a3e99cb 0x234672864d0f02))) (q (q (w 0x18c02b803b0a2e 0x21cc667878c8e3f 0x356c40988ce99cb 0x2a1c54e86789027) (w 0x16dc5af8783031e 0x2dee2218b7a9a0f 0x13742f485931a0d 0x2f745038f309a0f)) (q (w 0x192c4098bbd1a0e 0xec38f854119ca 0x2362683c063011a 0x2342a08d07199e) (w 0x115c5bb4d0780c6 0x4ac4d18bbb0d6a 0x1bf44f18a1712ba 0x1e3c3c1878510ca)))) (q (q (q (w 0xe8448685b7177a 0x24f4448864b0b26 0x339406b8d0711ba 0xec38f808d0a82) (w 0xd0c1c74b7780c6 0x259c34d869f0bbe 0xe3e3c18787150e 0x341e2c986830b6e)) (q (w 0x16dc0a48683071d 0xe3c33088d8871f 0x164c2db8785142e 0x1e243e5438f80c6) (w 0x24344128a23139a 0x192c2c982b5180a 0x24f449a8b370742 0xdac031838f11ba))) (q (q (w 0xec32d86c70b62 0xdae5bb80630b62 0xe3e2c986831d9d 0xd944e6863f1a51) (w 0xe3c46b8811119e 0x236231fc3430aaa 0x18c31f864b071e 0x1f321c7c3430b96)) (q (w 0x347439f82cf142e 0x164c1d08365078e 0x237449a8825136e 0x15543638063071e) (w 0xd0c0a485370a66 0x22a4718822d0f56 0x28fc29984e501f2 0x196c0a4836b0a6e))))) (q (q (q (q (w 0xec2d8806316ee 0x8b4156403b8e3e 0x18f4652436b85aa 0x18fe3268056871f) (w 0x2092330c6830fb5 0x236201ec801007a 0x1eae02b871f8c9a 0x1ff23e6c0f9173d)) (q (w 0x1e2424547db8576 0x50c4a88900936f 0x2362480cbcb14e2 0xad4409864b166e) (w 0x37bc28b8057055e 0xec0338061011a 0x31c402b451780c6 0x204e28b8063001e))) (q (q (w 0x4440a781430761 0x204c5ed83051796 0x1b1c033800f0a2e 0x24021d8c03b0b96) (w 0x2345ff8bdb060a 0x19c1d885410aaa 0x172c01d8063001e 0x9cc4d343b18d8e)) (q (w 0xf1c1c9839506b6 0x1a343c787470d9a 0x1f542db86610ba6 0x145e59b83a10b26) (w 0x204e46c8d0711b9 0x5e440983270a2d 0xec467280ef01ae 0x196a28bc03b00c6)))) (q (q (q (w 0x2344728a3f01ee 0xec428b85410aaa 0xee01d85b100c6 0x1e3a1d8c97d0729) (w 0x130c4da451792c6 0x204e01d8b3c8cb7 0x2d6c32583d1121d 0xec49f87951026)) (q (w 0x2406325893e91cb 0x204c5de890f0076 0x243a472c03b11ca 0x192c48749019202) (w 0x1ae426e8c8a92c7 0xc143ca49b5923a 0x204c49f89630b96 0x26d2182c03b0d8e))) (q (q (w 0x1bec3be89a300fe 0x150c1b04813831e 0xf1c5af827d0492 0x164c63b8c850d6a) (w 0x1f84433818f0742 0x247426e88130e8a 0x237c4728867064e 0xd8601d894500c6)) (q (w 0x1cdc1e38b430725 0x14dc29848138e8a 0x161c1e785b6923b 0x204c3be89d5079f) (w 0x5240c783a10b26 0x237c472886706c2 0x258c01d830500c6 0x662182c03b127e))))))) (q (q (q (q (q (q (w 0x73c40b43618392 0x258e5558c4a91cb 0x1b5a4dac009196d 0x2c437246d78012) (w 0x27363218cda8dcb 0x2b92087c10f0355 0x29c657380171aa2 0x122a555c5610bb5)) (q (w 0x20fa59ec3e307ca 0xf8c2964b4383c2 0x4ec1c54b5b87ce 0x7fc1018ed10682) (w 0x19aa5bbc211041a 0x13ea5cfc5d70bb2 0x81466844fb814e 0x2f6e2098b0b1946))) (q (q (w 0x2ffe42b8acb1071 0x19e2265cba30995 0x5e45644c719512 0xf942258afe9917) (w 0xf8c31d8afe9947 0x328c4f88b1915fa 0x3a322afcad50abe 0x11345ed47f98ff2)) (q (w 0x32de38a89f1194b 0x1872672c0390e95 0x81468181ff041a 0x1a04546420d9a06) (w 0x341e35586a50686 0x29e25b1c41516c5 0x345610e82170706 0x1aaa632c60b18c9)))) (q (q (q (w 0x2e8430586910706 0x29c3c84ba19756 0x24c447b84009a87 0x3fc17883109aa3) (w 0xc4605681c081ff 0xf8443a4d95829a 0x368e760805690eb 0x22ca584c3a11611)) (q (w 0x191c4214ae195c2 0xac01385329b67 0x36de0c785868057 0x10726dcc95d1662) (w 0x53c4d485330056 0x30ae15a8c2a9b77 0x255673d811912a9 0x19c430b863d1a4d))) (q (q (w 0xd0c6094dbd8ce6 0x1de26e9c6a91b8b 0x1f3a6efc4a113ba 0x192c46c47cf88d2) (w 0x22626f3c8cf1bcb 0x185c63e489988d2 0x37ae2108c9698fb 0x37c635986811ba5)) (q (w 0x1ff217ec0f105f9 0xdcc7044e03858e 0x2c4e2ed8b129c1b 0x54a707c3570d7d) (w 0x266c46d4e1583b2 0x38de61f83ca9c53 0x17fa61ccd611871 0x2e1271cc4190472))))) (q (q (q (q (w 0x70271fc5070a16 0x185c33548b19162 0x2e1471f8d709cf7 0x356e6ad890e9c7f) (w 0x3a1e6778a9b0f5d 0x3a2e64b85a7188d 0x2a6e1c98a9b096d 0x25d623f847712e9)) (q (w 0x1e0c0da847b0b71 0x16243bf89e30dfa 0x524100497592ea 0x2a52746c3411a9a) (w 0x331c1a0834305de 0x9c6a04a95846e 0x3a8637e81b29a83 0x15a532ca6500ad))) (q (q (w 0x185c4504ea7855e 0x3abe1bb8c9c9d5b 0x185c1be8a5d1d59 0x1fe44274a5d842a) (w 0xb6402b47f99cd6 0x1edc1f18c649cd7 0x3ab6447852c98cb 0x2102501ca030a45)) (q (w 0x37045c64ecd8756 0x3b7601482409b83 0x348a770c9e717f9 0xaba1bbc37d06ee) (w 0x16ba1bec2ad1afa 0x35f65ad8d690f9e 0x1b5a771c08b036d 0xac5ed46d7804e)))) (q (q (q (w 0x3ba637e8ee28057 0x2eac772831f1c31 0x15342a987529c33 0x3bce18f83829ddb) (w 0x270277dc9d70b75 0x30544d14f018c3e 0xad42788056982b 0xf2473c83c70686)) (q (w 0xd9c6c886a889e3 0x312c4a981b49cf3 0x2642484f0382f6 0x3c3617d8e309e0f) (w 0x308a536c14914d9 0x18545ce4c2382a2 0x1b0a5cec6ab0d52 0x95c1334f0f8226))) (q (q (w 0x3c5e16d88009e2b 0x36461b38d911bb1 0x3c66003800f02a9 0x39e27980e70e95) (w 0x2d22279c1c515bd 0xe223a5cbd5051a 0x13244a24efb9df6 0x3c8631e89c09e3f)) (q (w 0x1aac21a8bb9067d 0x3c962b483730a66 0x1e32793c1950f19 0x3472794c1390266) (w 0x18a1bac37b06ea 0x3c5fa437b8f62 0x3cae1b28d1c97eb 0x21926fbcdf711b9)))))) (q (q (q (q (q (w 0x164c2c24f2d83a6 0x3cc605482029e5f 0x5444394f339a0a 0x3cde01d88de9e6b) (w 0x38ac3418a09161d 0x234c2ce8dca9413 0x28e42c24b0f8b26 0x8dc2ff476f8ede)) (q (w 0x5340a388729e77 0x3cfe17b8c689e7b 0x162a7a0c4dd0b15 0x30945d54b319662) (w 0x100c60e4f438c16 0x3d1610a88ac983b 0x46008800b1bd1 0x17c14844bb8976))) (q (q (w 0x208a02fc48f01aa 0x2f543da40d5839e 0xa460c087890802 0x37a615a8a1d15b5) (w 0x22ca7a3c60b1dcd 0xe527a4c8110242 0x2b8213fc27f04f2 0xbdc51a4ae1987e)) (q (w 0x3d3607788729e97 0x1b126b8cd7109cd 0x3b9c5d34f4f8582 0x18543394f518c16) (w 0x63c59889a29ea7 0x3d5e26e85869eab 0x3d66004814b18a1 0x2e9e5d384310bed)))) (q (q (q (w 0x233a7adc2691c9d 0x76c40b4ef19de2 0x3d7e0ed88389ebb 0x1d8e224876304c9) (w 0x162c13a805908aa 0x1df41cb83931b6e 0x19fc3e087bf0d9a 0x9a47444275831e)) (q (w 0x8b46cd80b49d13 0x130c3384f6194ea 0xc6e18d8b889ec7 0x2e263528ef30d55) (w 0x3b761578edd0559 0x3412779c5950b11 0x92c6034f658472 0x14e429f87528497))) (q (q (w 0x1cf43e48b4e980f 0x3d9e57f8ad4969f 0x150c2dd8a15179d 0x258e1cf89629ed3) (w 0x383a779c1871de5 0xf241e382c10586 0x129c2558a1e9c1f 0x2e2c2b08e3e9ed7)) (q (w 0x8c0b8803e9717 0x17f424882510192 0x184420786ab0882 0x2f8c2c340238ae2) (w 0xacc04b82ec807f 0x5443c840c99b36 0x13745bf41718292 0x2f7426e876e8883))))) (q (q (q (q (w 0xd0c1eb8a1a8edf 0x2f8e4f48aca96ff 0x39123c5c2d50f15 0x32ba7b6c52113fe) (w 0x2bbe0588aef00ce 0x30f457789a907a1 0x2bbe10a80b106ce 0x124a7b7c0b11981)) (q (w 0x19a41588daf0c62 0x26a7b7c0b11ede 0x3dbc1598caf1b5e 0x854058860b15de) (w 0x10de21b84d6995f 0x1a9c10a843d0c31 0x18ec1484f6f9646 0x2d2c5bd8c3a9ee3))) (q (q (w 0x263c48d4b7b831e 0x3dd6088807f1ee7 0x3b927bbc39b0415 0xd3c41289450aee) (w 0x23ec49a8343069a 0x4440968f729ef3 0x4b42914f7b926a 0x3dfe0f288009efb)) (q (w 0x34727c0c1dd1001 0x231a172c2df05ca 0xacc02b4f83846e 0x44429b8af89f0b) (w 0xd3408c8a669f0f 0x11be4a5846e9f13 0x3e2e2b08ea502a9 0x3b2a7c6c2cf0665)))) (q (q (q (w 0x240a4efc3c913be 0x2f3c4684f8f8c9e 0x15dc0aa4f9191ba 0x295428f4f9398be) (w 0x170c53e451f8c96 0x15b44924a558922 0x3e5e28484ea9f2b 0x3e6646d899b0791)) (q (w 0x22964528f970d51 0x216a7c5cf8b0d51 0x128c4924f9b8b26 0x113457644a39a7e) (w 0x3e7e2948a4a9f3b 0x36ae53c83731b55 0x6da7d0c2d91b85 0x2a403f8d3f13ba))) (q (q (w 0x2cf44714d3f962a 0x3e967a388f69f47 0x150c7d3c1210a41 0x3eae0e388929f53) (w 0x6a27d6cdaf0ce5 0x6a66858a4b07ee 0xf447d7c26d1499 0x2c4665814f1bba)) (q (w 0x342c28689909bbb 0x332c577837b0d4e 0x30f40038a790162 0x29527d8c06306da) (w 0x361a713c16f1c4e 0x389c1bd8b0d1b06 0xb411b82a905ae 0x331c3904fb380c6)))))))) (q (q (q (q (q (q (q (w 0x18c1b6833f067a 0x242c11b89469f6b 0x215c60c8902928f 0x29346a081bd1c5a) (w 0x10f430c85ff0c5a 0xc6429b83eb0d4e 0xb5c1688d211cf2 0x238c088836d14f2)) (q (w 0x186603183bd01e2 0x251c30c8f1307ad 0x18667da806306da 0x2c8a4a3cab710b1) (w 0xf5c7898dc90646 0x2ade031836d1aae 0x264260cc14f1f61 0x361c1f2837b1a16))) (q (q (w 0x18c1b68a790d72 0x342c7188fb29a17 0xaa459186911832 0xcdc11b8dc9054a) (w 0x18c1b68a79005a 0x38d40ea8dfa9647 0xbc20982011c4e 0x30660b782b314aa)) (q (w 0x298c60c80271e61 0xc643538f6f087a 0xef46cf80f11cf2 0xb5c031836d1646) (w 0x18667da8619156e 0x2ade1f183e50925 0x118e24984630921 0x1f9435385f314a9)))) (q (q (q (w 0x2902591c06306da 0x192442189411a6e 0x78460ccbd11483 0x118c20084d70a12) (w 0xdec30885f30922 0xb745918681115a 0x3f412785dd1c2e 0x15c031836d14f2)) (q (w 0xb7655b8337005a 0x118c20085091831 0x1f9430885f30d02 0x2adc02b8a7906f6) (w 0xdb41eb83b70bba 0x1a54591437b80c6 0x2a9449281e90ad6 0x29e41198e1706f6))) (q (q (w 0xb74016805700ea 0x38f216ec06306da 0xdb416e8b8d04aa 0x2c8a12ac33700c6) (w 0x249216ec0631bf2 0xb741bdc64903d2 0x1d412a8215047e 0x2f4212ac02d00ae)) (q (w 0x3e2c78c89f11ada 0x19464881e71c5a 0x6f40598013001e 0x253c016836d14f2) (w 0xdea16ec05700ea 0x95416e837b80ea 0x2d5212ac05700c6 0xbc4c842dd97c6))))) (q (q (q (q (w 0x3e2c2b5800d1b8e 0x367a456ca730fca 0xdb462189919dfa 0x15c12a837b00c6) (w 0xdb453c88ac86f7 0xdea456c0f100c6 0x954031836d1e26 0x18c2b08d9284ab)) (q (w 0x1f943408a4086f7 0x15c52481e10b86 0x17cc11d85dd06f6 0xcfc19e872110fe) (w 0x754031836d04aa 0x15c03a8c9103d2 0x95630c80571d82 0xb721bdc1d51c59))) (q (q (w 0xef419f82ef0222 0x3e7c248461986da 0x32d2390cf59037a 0x310c3348721115a) (w 0x1a9c30a8d9d1a02 0x3c45398dd90fca 0x1d41b683bd067e 0xbaa390c25500c6)) (q (w 0xc645498dd90cd2 0xbae1b6833705f6 0x13ec0aa85291491 0x29e43c4816f1da2) (w 0x1894247431986da 0xc6400781450166 0x3764348878917aa 0x3f40168fa51aca)))) (q (q (q (w 0x194c17382eb067a 0x2e3207ec36d14f2 0x310c18a83231bb2 0x385a07ec36d01fa) (w 0xcf45c6802d1942 0x3c746508dc085d7 0x29e434b8c4305d6 0xb7c5a242eb86da)) (q (w 0x3f41b68a7905d6 0x95402b872100c6 0x8fc1af8bac81fb 0x3f452e806285d7) (w 0x2fe45c640fd84aa 0x1bd43998bff05de 0x1e442b8d0f18b6 0x7a40f081d51072))) (q (q (w 0x15c12a806306da 0xc6607e890711c6 0x3f418c80751205 0x19dc76540fd80ae) (w 0x285c1c983199b6e 0x63c37a87331472 0xcf219bc5931346 0x97c17782af037a)) (q (w 0x13d21afc3950726 0x3b2c03680710aa6 0x27543ec81a7186e 0x1cdc39886ef0efa) (w 0x205c41c8edb06be 0x7440e681c70fee 0x30ea1afc593120a 0x2aa424a833d0222)))))) (q (q (q (q (q (w 0x1fc15784bb084e 0xd7c42b818f066e 0x238c6e1890d0b26 0x310c1cc836d1206) (w 0x95407e82d900c6 0xd7c30b82bc86bf 0x3f416c806306da 0x1f2a1afc8e304aa)) (q (w 0x1f946da87218b86 0x310c4718dc30646 0x95403180fd05b2 0x19466d47cb86be) (w 0xa3c1428ac5016a 0x186411a87cb1a46 0x75441c807910ae 0x310c6ab81e903c2))) (q (q (w 0xb646e1806306da 0xd7e1af825501fa 0x7b23e5c36d00c5 0x5bc7cf8e051bae) (w 0xcf430a8aef0fca 0xc6c19183b5046a 0x355c5188d011552 0x21fe03182d90f96)) (q (w 0xa3c338848719b5 0x21fc6918285158a 0x1f2c6ab8a311b86 0x21fe3e5826705b2) (w 0x18ec6da84790c35 0x12fc3388ebb1b86 0xa3c03c8d230646 0x12fc0f08fa30ce2)))) (q (q (q (w 0x1f2c5188d5710fe 0x3f416c8dc306be 0x17cc5dc407984aa 0x9563a38e7281fb) (w 0x19ca147c5410b6d 0xdbc19c435f8c2e 0x292223cc13f0462 0x8c417545f39e0e)) (q (w 0x21fe1fd88ec8f97 0x8a456c13f12ed 0xfe45ef40238972 0x12e61b28b2e87f3) (w 0x3d0a476c01317e9 0x370c23749779e8e 0x251e605894688df 0x2e12520cb9f15f9))) (q (q (w 0x2cf420f4aef96b6 0x2bf65ad8d96883f 0x32da2b7cf470add 0x12fc2af4b2396b6) (w 0x3fe1d180fe8abf 0x2e9a1d1c3f51131 0x87c00848999dce 0x87e0fc85448023)) (q (w 0x2e722a2c0f90a61 0x173c1254b2f87ce 0x173e00385f28497 0x2c32073c3df01cd) (w 0x2d6c71f45f38bb6 0x13d62e984f4961b 0x18ca3f6c3c30fd9 0x19466d866d0be2))))) (q (q (q (q (w 0x9a4156863d0962 0x1a5c01d4b85859e 0x3fe1a380fe8077 0x15121a3c3fd0745) (w 0x50c79243a381e2 0x2e761688f6087fb 0x34f215ec60b0579 0x287402b41398272)) (q (w 0x2eb62a08650974f 0xf6a55ecabd109d 0x2edc24743db8bce 0x5e41ca45e7929a) (w 0x2ee60c3883c976f 0x2ff25efc4dd1b71 0x2d1419d4be389ba 0xdb434b8cd91e3a))) (q (q (w 0x10d407e4bf580c6 0x10d631685fe81fb 0x2fe603c847519f1 0x8dc605c64f00ad) (w 0x210c43186191833 0x7840ea806300f2 0x186603c864717f2 0x1e2685c4351a81)) (q (w 0x193c03c4d0f9816 0x32ec0178d0a9a47 0x8dc7198cc714c6 0x343c67c806306da) (w 0x20f2685c07908ea 0x4440ee8c3305ba 0xef419f81d105de 0x30ce05c806306da)))) (q (q (q (w 0x30cc031836d1321 0x1d630c805700ea 0xdb403a8f131885 0x191c492407580c6) (w 0x191c69f88629323 0x174239858d1322 0x18ac5378b151f26 0x39e41f585ff0c3e)) (q (w 0x355c16b8d2109a6 0xef419f811100ea 0x1a5c66c807908ea 0x1c30c806306da) (w 0x2fe4685800f0026 0x1d603c8bf91832 0x18cc22784c71961 0x18f41348b850ce2))) (q (q (w 0x11d471e8bf50c2a 0x355c2e58a5d00f2 0x348c02b807505b2 0x2faa1dec06306da) (w 0xb646ab807908ea 0xdb403a8d2300ae 0x8641de43eb80c6 0x11ce61b8792889f)) (q (w 0x11cc7188c371075 0x251c0db89510f06 0x1fc1f58d2300ae 0xdb419e81111b8e) (w 0x35bc35a447380c6 0x18d42398a7f0a3e 0x7b404b80cd0ce2 0x1f94088853702de))))))) (w 0xefc5548323067a 0x28c41cc8d5700f2 0xdb4691805705b2 0x336227807500c6))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,8412526041763293757582),(10,1026919682631073939),(12,657604719695413264),(16,14564114486),(17,1121523315909451977),(21,69823436044572409724002442),(29,1035928528602734689),(30,515036255314420323076102357008),(31,12766119794734088814618),(32,8892123369431062618246),(33,128103306305670),(36,30226724455981094499770397),(43,1425454),(45,126033247002113479417102347),(47,586846450401634976841080094856),(49,16644579511),(58,16107708599),(59,113812742217867),(60,12953509966),(65,72846488431799447537066009),(67,82209907568657337390530567),(70,14362869846),(74,1582191371073917348503010435743750),(77,936862535235526815),(100,594269253753459172555980325003),(102,8265010640365880049807),(106,1080987616298270744),(109,932352336927637648),(114,6368958896100940936211556945182760),(115,2028471242300489109506482273075206),(125,126037453499358649667264538),(126,131957033328807),(127,15385107005270667796505),(134,1080990366487117992),(135,4462655056206179551408873255616652),(152,118477903405421912725274630),(156,788217356300263559),(172,14362787926),(176,106691393344185864926019613),(177,284756435243643170799032221702),(179,113261912318006),(184,8855405529915917942896),(192,1121528814205788361),(197,14351864145615215878150),(200,1823994135250690054),(212,569520428044771573778397487238),(216,9039931538342447481026),(223,85222285762590),(250,932332544376094859),(255,873790146729820294),(256,873792345753075846),(257,873796743799586950),(258,124804368777350),(261,14905419600110310195234),(262,5030631862747612108302154076405898),(263,873793445264703622),(264,873797843311214726),(271,30225064158939170161885194),(277,10847144907794660253719),(286,8523413684433464967302),(287,1035923583082487942),(288,1035927981128999046),(293,277330306866150144393750085666),(294,914284056844845136),(297,109962371203209),(298,1950094376806244369),(306,1342097980676988938),(307,101167352111273),(309,8892371089404491858087),(311,95669055742090),(312,436897545520930833),(314,34760233245097089598603295),(317,25942769225122153660684405521167855167062856146970),(319,172630640795674),(321,1026919682966642856),(327,1585333595798208599),(328,616566986052641299475461693634),(329,9150666051479267893455),(350,9187564043224166629552),(351,1080969473349263407),(354,4464621025927824416824),(366,27489871306774),(369,4665340476963439422026873282248735),(370,1085473625149415538),(373,8486439136440018600103),(380,11289920813158069854226),(382,12416606359),(383,12081062034),(386,9150620989089882620001),(387,36272091640008663909163026),(388,132506990485703),(391,63140763971218915807341201539184787522),(392,932332544376094855),(395,932341339932188702),(396,940939006183473711045560131615),(397,136904768463029),(402,3579082725450198679581),(409,1026919683100868776),(411,517967287488339982),(419,1117025214175879373),(431,1121528812326486185),(432,1013397337735839882),(433,172634801668146),(436,9150666047630171045977),(437,1085468127255675049),(442,869296444452053106),(443,75264044855604722401665196),(445,75263934283231067569799302),(446,8597218666330316988586),(448,9187406391946964574286),(450,1116998273120780440),(452,1441187618644942865),(455,1117025214175502509),(465,118761685672083),(470,15089887047995372142626),(472,194067829178394),(477,12886450332),(478,123158255820980),(482,2398346976349565354026),(487,106398238241342764150915098),(488,1035945575932354699),(493,98531328466168114862940166),(501,123158255820896),(502,14499591248083033849922),(508,1121528813467541680),(510,9187559539076192723097),(511,8486331036855224877224),(514,515045625596326952285665640474),(515,74961887327300491655520345),(516,1085468127255666827),(517,23757373539),(525,963883583378350214),(526,1035941177416278150),(527,8486466158589753508040),(531,132505111232683),(535,128452205653182433972502536),(537,12987435655186334097496),(538,127006881964198),(539,8855446081008154804368),(540,136903225057464),(541,508960086287327246),(543,1049431081818857606),(544,10588976097091951779865),(548,1486230763086635018),(551,123158255820973),(558,436893146400636950),(561,113813212414094),(567,1085489020795371696),(568,968361341193633816),(572,824256599686324359),(578,4464630041923776381016),(587,869295894897729693),(593,1080987069696835665),(600,1085463729074946190),(603,1711434386572542012),(604,100617461899411),(605,72846193220876314833387662),(612,75264524642039040540418108),(613,127008761110697),(615,157240766906382),(616,7785299997),(618,1008923428546789520),(623,864776896872423488),(625,96768768483467),(627,14363033811),(628,117661972979858),(629,14228807826),(630,14363025554),(632,96722588838731328396992572),(633,7600774717028401160273),(634,856689871660259110253320421386),(635,10552249264674559639599),(637,114363102126219),(638,6715331001493094449206),(641,53331682910230),(647,131956831944768),(651,194075681103928),(663,8855405543663571935406),(669,122408203798455938494070850),(674,972895729025728659),(687,74962293173694961699971279),(691,8412692696941886718105),(694,8855401009271242760281),(695,75264524642111066270523545),(697,8412728726838417309849),(699,9187505488733100589209),(701,819754099772031030),(702,1049465169229701254),(704,126454307012635),(719,15052993577442286829634),(720,828762947891437703),(723,68917073748281861346967709),(725,8855328947281171587153),(726,8412683683694915035271),(730,193520556769360),(734,36574286124867379909812249),(740,1621353595046060072),(741,1884387),(743,7674777888649368551563),(749,16711983320),(755,71637267482341324170477710),(759,1080990368299081867),(761,9187559539076260069576),(770,2454431560583041301546289728946210),(772,13282160193960348811304),(774,1080990364205138054),(781,1117020816129196200),(782,9150666051479267508390),(796,1639371844329504812),(799,1425511),(800,75264524556531677361733805),(801,131957301805228),(808,4464634536726975152184),(813,132505043869835),(814,1288077325875011598),(816,4464630033127347781692),(836,124829265653053476420911191),(839,522462641114046493),(841,7895909108658951888924),(842,16443408564),(859,14351864145614343323654),(860,8486466158039661658246),(861,14499438098204019736582),(862,14647012050793696149510),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,9150666050926625734753),(868,69823878766430176404488331),(869,235851754471504),(870,3547451),(871,486439342794424380),(872,2271877479334687806636249575604240),(873,1666395641519726642),(874,3350797),(875,14429577351),(876,3481873),(877,3547409),(879,932356186829086859),(881,3350805),(882,7637740263871517638790),(883,3449113),(884,3514649),(885,3547417),(886,3416349),(887,3514653),(888,3547421),(889,15975673097583686287386),(893,3514655),(894,3547423),(895,14647165183078376472610),(896,14794739135668052885538),(897,1783487031935615022),(898,1765472633426133038),(899,1837530227464060974),(900,1013428126947156118),(901,10884029392041627942946),(905,3350827),(906,972895730972352647),(908,3186995),(909,3252531),(911,126456722620463),(912,1085491219818717360),(913,3187043),(914,3383607),(916,3449143),(918,3547447),(919,932325396946477102),(920,3383611),(921,3416379),(924,13872496542762679066649),(925,80273610948675),(931,3547457),(932,3187015),(933,1121528813870252205),(934,3219811),(935,118761685901513),(936,14942313105852063088706),(937,15052993570294320398402),(938,106394622638975222121504855),(939,14462706763836066160646),(940,113808983597131),(941,9187564043225576104141),(942,3187019),(943,3318097),(944,114363102478351),(945,23576857725379736531984394),(946,3383631),(947,114363102503110),(948,238048629981232),(949,711649014735487006),(950,190221014786077),(951,4243165516503265656902),(952,4243188036700492980246),(953,3514711),(955,3039579),(956,1288072926217846801),(958,3514715),(960,1035908187906162790),(964,8892357580805304344770),(965,1085494515534741673),(966,80273610948722),(968,1080944184179867760),(969,702641815480746012),(970,1116972981198831736),(975,13318999627365622546498),(977,1085463728873414798),(978,517967289367846991),(979,1819515829424324652),(981,126456723521600),(982,596757225045801650684908077250),(983,21072592925),(984,1121523865061171383),(985,1040450275608092807),(986,1035945575999725773),(987,1121528813870399686),(988,203967192465468),(989,3416435),(990,3449203),(993,1085495067505270953),(994,19194372127),(995,797203662216110109),(997,69520909405721580577022087),(998,116010826260627),(999,132505983885488),(1000,8486322025257252274310),(1002,63778184691772),(1003,190767348006926),(1005,8486150848332190588975),(1006,4464634531228745654297),(1010,1121530462130938039),(1012,702640713217318928),(1014,34711779049106740402409148945229455849622413369378),(1015,21476286529),(1018,7248363549),(1020,963870386419859479),(1029,684627416971264024),(1033,15791237168294919634970),(1036,932341891634348167),(1046,11807033205447032242230),(1061,486439341653458992),(1062,114363102503054),(1076,26106183779),(1077,6752183951195412414550),(1079,819735405792378934),(1081,864771402066083904),(1082,3763581666092763922438),(1083,3984911084074410655758),(1084,1080950232500273168),(1086,927821796849270862),(1087,132506722246861),(1088,963869287847886934),(1090,1008886590141939808),(1091,107214665932886),(1093,72846488431799447537066040),(1095,1026942225236975816),(1097,10470252679),(1099,4280162592940008030282),(1100,8560329705974331482318),(1103,75264044999737504878420162),(1104,1121523865061171369),(1105,96768164479022),(1106,136903359135890),(1107,2332729673507802039258934562799650),(1108,116010759012502),(1109,1711429986982436924),(1110,824242854582894622),(1112,554655172496268449266531500182),(1117,30831298194872739230449698),(1138,1013423176526970904),(1139,136129065463174158265326177157794008154129),(1142,96768768565387),(1143,15369683150),(1152,136354878570616),(1160,1035907084434268175),(1162,1441218405574451217),(1166,118211594076249),(1188,126453434687504),(1189,1026942225639678146),(1190,113813011112078),(1191,16108011694),(1192,3383583),(1193,2629919),(1194,2398346975798534291481),(1195,9150621011629736509529),(1196,2842945),(1197,9150666047626010296409),(1198,19193389078),(1199,1751943141101494282),(1200,113813212225681),(1201,292760366876958746),(1202,157784281120816),(1203,3449209),(1204,3088705),(1205,1445722008624889912),(1206,16108011567),(1207,188568324718606),(1208,1585333595798167632),(1209,4464634536726706651192),(1210,436899746691670042),(1211,9187577559523090268385),(1212,3088695),(1213,3579064711049407315982),(1214,2892091),(1215,8855473062466563088465),(1216,8855148803293056737310),(1217,3579082729848245289008),(1218,594245071879327059109264850984),(1219,3579064711049407315990),(1220,100617260548153),(1221,74962256293719262832951494),(1222,30226244894692669982834698),(1223,8523422700980246069390),(1225,8412670175645416308881),(1226,1080949679992873053),(1227,113813010628679),(1228,157236001693727),(1229,1080949679992610877),(1230,101167351095319),(1231,1585329197751664657),(1232,126454440779806),(1233,19193389070),(1234,1013423728900579470),(1235,282280554095039643588122443794),(1236,968374535870169230),(1237,11437526296992653131814),(1238,596749967099977833139155730458),(1239,175926222979120),(1240,132506722082992),(1241,15235342503),(1242,118211392749703),(1243,72846193301955953345216706),(1244,2629947),(1245,176475643199530),(1246,35737886408746),(1247,9150593952648576835612),(1248,1121528814205984944),(1249,1085497268139466959),(1250,1044962122311065775),(1251,1121523864993988761),(1252,3121505),(1253,522470889263595580),(1254,8855473095458623422634),(1255,6715330993791345016878),(1256,436897547735523342),(1257,4464634542775094444088),(1258,3514721),(1259,2892097),(1260,176478126571600),(1261,10588683330128273858582),(1262,157786428899408),(1263,522470887451492400),(1264,544998781192896541),(1265,3383643),(1266,941330943712100383),(1267,2842939),(1268,2580767),(1269,1116998273120706712),(1270,116009685147786),(1271,436897546729095197),(1272,1040449725382910154),(1273,67705712620638843091812430),(1274,8264857495984155508782),(1275,8412728724089973891266),(1276,4464634531777360658488),(1277,2629943),(1278,2398324453952576495638),(1279,2810167),(1280,3449175),(1281,1292580927314640918),(1282,3247018808625449877526),(1283,3383639),(1284,4464630027627373207574),(1285,1292563883072307222),(1286,1292563332980850710),(1287,1441187618577784849),(1288,1040432131183337622),(1289,9150593984536427307062),(1290,2892119),(1291,3416445),(1292,1121530462063755417),(1293,9150593972441799458873),(1294,932341891634380959),(1295,14315123807345938333762),(1296,131955221053470),(1297,118211795427475),(1298,113262583488576),(1299,131955221332032),(1300,71335109796399563205386415),(1301,788217356300238987),(1302,14430003350),(1303,932341340804694166),(1304,1085473625686343855),(1305,1013416029231235096),(1306,2213861520664204460058),(1307,716155913233113112),(1308,3416411),(1309,2842967),(1310,4243165516503265624090),(1311,7748497284557959864409),(1312,9150670557827942711496),(1313,1085494517078286505),(1314,9187564043217656315969),(1315,1044962120432017583),(1316,62871780463815627174445190),(1317,1035945575462789254),(1318,1040432130981970062),(1319,8707854109072032374924),(1320,16108011715),(1321,126457662914590),(1322,8855414550312466382990),(1323,1035913683047817277),(1324,85769557909565),(1325,105558955417664),(1326,136905372475561),(1327,113262583087151),(1328,113262583988288),(1329,15503745190),(1330,8892344067255226908718),(1331,2398328957551734079502),(1332,1121524414145609758),(1333,1085495067303862445),(1334,972895731307700371),(1335,96218408804491),(1336,68917073721254765286047891),(1337,16443138194),(1338,869295345141883022),(1339,1035914786183626779),(1340,16711983288),(1341,132505715417264),(1342,72543814295617704243101838),(1343,15033663581),(1344,131957301846188),(1345,1080987070167130256),(1346,1040445877024596103),(1347,3383667),(1348,3039553),(1349,7084382987553988771984),(1350,522468138672422968),(1351,32946106614362808659296262),(1352,3039543),(1353,1121523862846480534),(1354,69822218379288215059660826),(1355,247607957162471252242194317318),(1356,2028404384168011861222355525255174),(1357,4464630030376420917274),(1358,1116979576859156510),(1359,936862532081139847),(1360,1666398390298755122),(1361,117570471175457090184601610),(1362,1425521),(1363,1116976274834137143),(1364,1085473625216540847),(1365,136904567431383),(1366,136904701386921),(1367,1085473625417785500),(1368,176479401771068),(1369,517949695034056726),(1370,8486322025255373201542),(1371,13893132430),(1372,1589837195895308344),(1373,96216797241383),(1374,7084369466306188484638),(1375,1116999922856960055),(1376,1666395090623021111),(1377,1040455772629557383),(1378,103915594293390),(1379,96218677321870),(1380,1414193508939915290),(1381,172626681258013),(1382,238048294354986),(1383,16711819465),(1384,1044962121035997319),(1385,1013416029633888280),(1386,1085491220020134095),(1387,9187564044322335940742),(1388,1040455769877454919),(1389,1080959577744744497),(1390,1080943079768596527),(1391,927820695726727249),(1392,1116998272919207993),(1393,932336942758183047),(1394,68917073721256414755258518),(1395,1013428127551529110),(1396,68917073721254765286482070),(1397,8486326530506415587462),(1398,1040449725315760270),(1399,8486475169637500305608),(1400,105563585773629),(1401,103916131229846),(1402,8412710711340798935190),(1403,936862535503962271),(1404,1040450275608486038),(1405,8855301946026721869968),(1406,8597218685024632193230),(1407,8412728726839155589314),(1408,111612242813070),(1409,33853944717761840547381292),(1410,1085497267669557424),(1411,9187505493132019597506),(1412,414371852010733594),(1413,1040450275608486035),(1414,8486497688185728516296),(1415,105563787337792),(1416,13872496542212252172313),(1417,9187577558973267247304),(1419,932356186829086879),(1420,1085491219147604166),(1421,226506643832892),(1422,8892357587952331268290),(1423,136904768684244),(1424,70427898814747242390536340),(1425,1040450275608494287),(1426,1040449725315375251),(1427,1292581477406097430),(1428,157786428899416),(1429,1288077324264357913),(1430,23576857725373137717116934),(1431,75264524628593670587252920),(1432,157785422118938),(1433,292761465650364430),(1434,84629271881429188815798289),(1435,53332220059696),(1436,127007620407462),(1437,157783945461786),(1438,13960339651),(1439,1121520016703504534),(1440,175926222979101),(1441,125909182455836),(1442,1026919682631073959),(1443,74961665925842512922214550),(1444,1121528813870252208),(1445,50582501187606),(1446,132505110650929),(1447,124528251687765581851271193),(1448,8412692695292820635790),(1449,3579064710499651502097),(1450,157232243384342),(1451,1040449725517127830),(1452,190222021771290),(1453,14497276099),(1454,436899747296067658),(1455,436899747296067610),(1456,1562812850090295378),(1457,972895730904850567),(1458,2066283061724846440470),(1459,4243147501551241863182),(1460,1085494518957400233),(1461,207262304403512),(1462,176478864769084),(1463,59379802447928),(1464,114860940456681936851271740),(1465,33853944681719847509622818),(1466,66498779238543056822231180),(1467,614076899472173896322188918918),(1468,118761685926023),(1469,7637843812574461943830),(1470,616567892894588977933727752392),(1471,74961665804228828026634297),(1472,932356183674699911),(1473,1085491219147604103),(1475,6789226013595078623263),(1476,75264192533143952200892568),(1477,616563661100750439529527705794),(1478,8486331036855090659496),(1479,1585329197751697425),(1480,1288059732078313497),(1481,486442092244631612),(1482,1288077325875011610),(1483,130307229155533),(1484,106114683740217),(1485,824256049930616982),(1486,510089633608669632947941408902),(1487,16175112400),(1488,5050916748232006472816148891484312),(1489,1040455771153162409),(1490,1121523315305160857),(1491,932341891298746414),(1492,1121523315976560841),(1493,1121530463808970968),(1494,4464634536726975143992),(1495,69521130771167260603596875),(1496,13872496542763148582935),(1497,896312544523829383),(1498,569521335144991680368236626114),(1499,172633727926314),(1500,123155772080155),(1501,190221686226975),(1502,7637776301465502171283),(1503,1441218405574606873),(1504,869296444452053046),(1505,616563661100750440629039333570),(1506,11437373169657520209951),(1507,594278926414552331282430550159),(1508,4464580488581832212536),(1509,8486470661086043586694),(1510,132506990280809),(1511,1540294300385599510),(1512,1040450275608510671),(1513,173180866756668),(1514,1121528814205984976),(1515,132506721845329),(1516,4464634531777360658457),(1517,69823436044572409723961478),(1518,1540294300385599558),(1519,517964540521209878),(1520,235851754471512),(1521,1558308699163516957),(1522,36574249208858482286215193),(1523,4464630028177733287992),(1524,157786093273114),(1525,126458871267424),(1526,1121530462130856089),(1527,4243003368770979971094),(1528,824254949143756935),(1529,208914994659357),(1530,869295345477451944),(1531,1711558094985519133),(1533,1117024664621359281),(1534,190221686292509),(1535,11585483106684724953138),(1536,7158160953350030549130),(1537,7707602885330361681725441530462274),(1538,4464548965583463874585),(1539,123314123386405015691821122),(1540,916178996508921049908308009042),(1541,1425487),(1542,4243188036700492980303),(1543,136903694680181),(1544,175929981149237),(1545,21475369016),(1546,35737886253070),(1547,35737886253078),(1549,517944195797983257),(1550,7342448204467465871385),(1551,972895731106177177),(1552,1666456664415027250),(1553,972895730905047175),(1554,75264524646614667106132162),(1555,14228807831),(1556,118761685942470),(1557,29059588161),(1558,53332220198941),(1559,1085494518957662409),(1560,113261911916591),(1562,3579082729848245190685),(1563,193520556769309),(1564,8523368657782637453447),(1565,3579082725447916797974),(1566,7637780809464249835658),(1567,1116992773347090489),(1568,1666456664482406482),(1569,1121502422705299632),(1570,74960116147105199498666038),(1571,127008090284233),(1572,1666466566462398514),(1573,175926222913565),(1574,59380138115101),(1575,8560329705972183711912),(1576,100616455241874),(1577,1040432129304051847),(1578,127005875232903),(1579,1121523315238314134),(1580,53331683188784),(1581,157232243384334),(1582,1035914782559445039),(1583,9187505488733838868674),(1584,208914457788445),(1585,1040450275608289415),(1586,75264524642109967430238414),(1587,29319698144468880494641177),(1588,3209985700644520189978),(1589,9187564043226448634072),(1590,136905372664009),(1591,968388282986668167),(1592,1445719259778662482),(1593,8412683685340961161351),(1594,1121523865061171353),(1595,21475369008),(1596,238048294354970),(1597,1044962122311327951),(1598,1121528812863414441),(1599,16443408573),(1600,1121523315305275561),(1601,7084346957107501006992),(1602,1711543786435780661),(1603,1121520016703463627),(1604,1085481323207401670),(1605,1414215502863499319),(1606,117269494144196338226946082),(1607,292766964349485082),(1608,131956428505135),(1609,35737349472282),(1610,972895731307503763),(1611,8412728729037172129949),(1612,68917073725758914401157277),(1613,1414171518036033547),(1614,1121515068766748853),(1615,175926222954521),(1616,1121528813870096557),(1617,8412728726839155613899),(1618,69823436044572410328400006),(1619,1666398390298886226),(1620,136355549855864),(1621,1414190210404991021),(1622,1085463728604979342),(1623,75264524651106718908276895),(1625,8264825944946160115767),(1626,126458870366255),(1627,8523368657784785199298),(1628,67707778714526292569571424),(1629,873796744135131270),(1630,8265118727857723637904),(1631,8412683685342639022215),(1632,114363102224526),(1633,8486470663288824971407),(1634,8486470663288824971398),(1635,1040432681274695830),(1636,7158124910807975280774),(1637,113812541137055),(1638,72846045570359781437407376),(1639,544998783340707905),(1640,1040455773166624934),(1641,69823804979453883109982342),(1642,8486326528305781686406),(1643,1666395641519726647),(1644,15369437304),(1645,129757808771242),(1646,1396179110161997862),(1647,125908511481958),(1648,8412692696942356586638),(1649,1044962121573064870),(1650,136126905203957675241519840365291285585926),(1651,1445686270402904102),(1652,927828944681025564),(1653,824241204979949703),(1654,131951596265496),(1655,208915330392093),(1656,1080926589241925649),(1657,614085967264501865862002835606),(1658,175926222905361),(1659,1008923974476701785),(1660,16108011726),(1661,7158165463547197513866),(1662,1008893737973841936),(1663,1121528813870399654),(1664,103916131229862),(1665,1040445877024710791),(1666,932341341542989959),(1667,9187523502574337007676),(1668,616563056637809104818122801336),(1670,16616688715103144019930474951534026758),(1672,927828395126538267),(1673,1080949679992332315),(1674,1121522214183026840),(1675,11806627861681507074078),(1676,11031450212346624032774),(1677,797233348962942992),(1678,98967590600818),(1679,8412584591307564245134),(1681,12953509935),(1682,4243188036700492980250),(1683,810742502202261534),(1684,864790096045736000),(1685,7084337941660231131200),(1686,7158151948349799022735),(1687,66528171671581),(1688,66528171712541),(1689,968389381022015641),(1690,8523413693231168536710),(1692,101716571013289),(1693,96218878623886),(1696,824254950485975175),(1697,72543186845076880935141488),(1698,9150287705671201398812),(1699,9150296692528819453981),(1700,968370137823658119),(1701,7932924197847889428614),(1702,968374537145409671),(1703,53332220198938),(1704,1080980472493310064),(1705,8264843973091920707671),(1706,510083890325488161882828259462),(1707,1040432681274704047),(1708,9150233644883486842959),(1709,136353267228750),(1710,14832705692),(1711,65289927304997658451706002),(1712,96768768532615),(1713,8892141388779454971934),(1715,127007217729702),(1716,72846193360509896266252482),(1717,62569069330520607659778214),(1720,8486475167988299972808),(1721,1117024664621359272),(1722,131957033476281),(1723,8855405544759794778142),(1724,1121523315976298665),(1725,1013423729169260689),(1726,596756016009279055264874889372),(1727,9150404799260976144438),(1728,118761685573767),(1729,136903627759817),(1730,1117015863091470423),(1731,576949579437753854169768378502),(1732,5829855740962542395422),(1733,16443400371),(1734,1117015867252736089),(1735,7896134288640320413774),(1736,9187564043223428407462),(1738,968387730009702535),(1740,1008889887065841751),(1741,96768768655499),(1743,101167352152230),(1744,7121294485151041167390),(1745,16107815086),(1746,128104850071694),(1747,522468138672390173),(1748,131956832206944),(1749,1121522216330772663),(1750,517967289367846941),(1751,128106460790951),(1752,7600761199081552486428),(1753,131951864963100),(1755,190221686292511),(1756,50583038058518),(1757,569517707998561919610821795994),(1758,75264524538501884481355806),(1759,131956429406304),(1761,16175112368),(1762,21476352065),(1763,101167351849095),(1765,1013415479945461788),(1766,1085473625686343726),(1767,1562815598869315644),(1768,1558308698827513885),(1769,1441288786332549185),(1770,544998783340707869),(1771,936862535235526801),(1772,1121530463808970936),(1773,58639691477383589835980938),(1774,932345739924988055),(1775,3579082724898160984081),(1776,936862533691826311),(1777,828762948898177171),(1778,126456722743360),(1779,126457663193152),(1780,72543186894623623728341041),(1781,8412728729036769173577),(1782,74960116241692341310070841),(1783,1035945575932084363),(1784,114859759901112006355722300),(1785,12618581870388051640342),(1786,15436726319),(1787,87418825605184),(1790,62266173752288553118916752),(1791,96768768712870),(1792,1085473625417834557),(1793,8486150854381987700785),(1795,62871780364736984255660168),(1796,968375087236792473),(1797,1666395641519816791),(1798,1121514516997619865),(1799,960738189015586725194300145681),(1800,124806650757288),(1801,74962256293718160435437736),(1802,58337386122903750878314630),(1804,1121528813870317779),(1805,131949516464240),(1806,136349911810141),(1807,10469916765),(1808,1116992770998689846),(1809,9150548930945954291766),(1810,136355548954671),(1812,1080969474155085885),(1813,12618117945200002408470),(1815,7932924197298468274200),(1816,968375087236792467),(1817,1040432681274720431),(1818,114363102224523),(1819,11807033199947460124720),(1820,1040455773166362759),(1821,1040437628540108969),(1822,136904768422068),(1824,9187577554575019221164),(1825,8523364137141049614495),(1826,1396179110161997846),(1827,1121521114201645228),(1828,4464630015532141355025),(1829,131951998918686),(1830,810742502202212376),(1831,1026919682631098536),(1832,927840490828922958),(1833,75264524642109965081100456),(1834,3039519),(1835,1292596872448065586),(1836,1035908187906162735),(1837,96768767647783),(1838,963853886832238615),(1839,7084234324780115484736),(1840,126454038126616),(1841,15435972655),(1842,1008905284121591904),(1843,157233854013465),(1844,10604478491),(1845,132504104607790),(1846,1035926881885814886),(1847,157233317142545),(1848,1085495067438227601),(1850,11437373169657520111647),(1851,1288059732078338073),(1852,1121515066753458342),(1853,1121528814205796521),(1854,11585897383967259476012),(1855,86742641418870307288203286),(1856,2398328957001978265617),(1857,1040449725315334290),(1858,27716214798),(1859,66528171409437),(1860,96218878451854),(1861,69823878811473873018044573),(1862,532372856547274895651708911754),(1863,190229135458335),(1864,157240296464410),(1865,96768768458891),(1866,9150593986187239162008),(1867,23623114832),(1868,932341891634380939),(1869,2028481148842970340611066358218758),(1870,284755528733781931010130567202),(1871,932345739992227975),(1872,238046348001302),(1873,123709823778905),(1874,1121530462734844057),(1875,96768432914478),(1876,824254950418817166),(1877,1121530462130839705),(1878,68916926151810173216817350),(1879,1121515068766822581),(1880,68917073743777711762563266),(1881,193521630584849),(1882,190222021836829),(1883,1288126262196650015),(1884,1445718706331508762),(1885,1085495068646301872),(1886,1121528813869342785),(1887,1540340481685913687),(1888,16107814959),(1889,9150404794861318774800),(1890,11437526291494759424041),(1891,2028404384168011861222356397809670),(1892,1121530462734917785),(1893,208914994700348),(1894,126454307012669),(1895,63777848959032),(1896,7158165463545855164550),(1897,8265136755452319170704),(1898,6936682921528617173085),(1899,10588678823779733028886),(1900,4362461215),(1901,113260167282715),(1902,8486322025807343861928),(1903,1878228114837757981),(1904,173179256061981),(1905,1288072926217814033),(1906,1121528813870317752),(1907,15571148995),(1908,1950102071441276945),(1909,127006680727726),(1910,123314123386405014953541657),(1911,113643491624268673533354039),(1912,9150512907648506642489),(1913,190222021771293),(1914,1080962878159519856),(1915,1666395090623062071),(1916,237502296981564),(1917,29319698112935438443733009),(1919,9150512885652569923662),(1920,1121528813870407856),(1921,292760366138761230),(1922,1116978477548707933),(1923,936862535235281035),(1924,23623114840),(1925,12987624833859011608673),(1926,968375087236817043),(1927,1012654900665982928595003195398),(1928,8486186877131357364311),(1930,100617193644201),(1931,1085464828720332816),(1932,963857191877664907),(1933,616568194535689516738900566168),(1935,596756918829368078716518277180),(1936,1121528813869990061),(1937,517962341497954326),(1939,5866771765802547855474),(1940,716156463526002802),(1941,6826119560573618430066),(1942,123704789843998),(1943,190222021836874),(1945,512565815771121345115649622159),(1946,64986847178252377344000064),(1947,74961887183172657987985472),(1948,1022435325195247754),(1949,1040455772025577647),(1950,7932964730244871307328),(1951,4243142980910794924058),(1952,1558308698827866138),(1954,16443449513),(1955,136905372786883),(1956,7084369463005371957271),(1957,4243021383720855978010),(1958,7084247865269100265536),(1959,1012665177679242374300435759121),(1960,75264524642109967228846280),(1961,1121528812326690992),(1962,45084943048718),(1963,1558308699163516954),(1964,100616455315591),(1965,1026919682832425128),(1966,1013423176392753176),(1967,1013423176124317724),(1969,1085497266461343889),(1970,1040445325121503367),(1971,596756016009297069663049056450),(1972,4243188033951176531990),(1973,117269494288329120636485649),(1974,34759864332729215900639254),(1976,616566985757430342801478492354),(1977,69823878730370042162987094),(1978,69823878730350247194845199),(1979,122105197422659802392494114),(1980,72846303946340462097801271),(1981,69823103674365173534285847),(1982,12617964804669589348383),(1983,123705326714896),(1984,106113409105936),(1985,1040427732398129206),(1986,93469629595694),(1987,1040449725314834455),(1988,2398324453952106733582),(1989,616567892340979451651708567686),(1990,72846193157825370428661928),(1991,123159127523375),(1992,12618536822296612962326),(1994,8855446079355061403737),(1995,16443400338),(1996,11806997176648268120112),(1997,123155906273310),(1998,1040449725315268747),(2000,132506520658095),(2001,13960241230),(2002,136904701403248),(2003,12617969311017995788313),(2004,12618009843414642122777),(2005,106113543659655),(2006,8892267501664119160999),(2007,1040432130981740683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400130 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7741da8b9d17e9 0x1e423a8dc7019a 0x1d469180571462 0x336227806306da) (w 0x1e3c37e895d14d1 0x44429b8a7f0b6e 0xc6c191833d0fca 0x29d47278aa9076a)) (q (w 0x11d422780cd055e 0x28c434b8cd900f2 0x1d4691805705b2 0x3361f5806306da) (w 0x53c2bc84d5084d 0xc8c19e86150fca 0x2b147278aa90636 0x336403c8475055e))) (q (q (w 0x7340e88a310d2e 0xb6406681c7155e 0x18c1b68d2300ae 0x2aa41de416f80ea) (w 0x3340b781bd067a 0x1d41b68d2300ae 0x2aa417f40cd80c6 0x1314597416f80ea)) (q (w 0xdec0aa8b8b1786 0x4c007816f067a 0xfe46ab81d5016a 0x1e423a82d903d2) (w 0x79c03a869719b2 0x18c1b68dc7019a 0x1e416c8c0a82ab 0x554258407980ea)))) (q (q (q (w 0x1e4621828500ea 0x2abc1ff416f80c6 0x7841df816f06da 0x1e40318c43062a) (w 0xefc6508075019a 0x3340f08075062a 0xa1603180791886 0x19ca15ecf470579)) (q (w 0x33403a87b10b86 0x109a18ac06300f2 0xc8c15787e50b86 0x185c56b8bf502aa) (w 0x310c0668075062a 0xcf419d802d00f2 0x336031836d050a 0x334109816f1719))) (q (q (w 0x1d403c8285057a 0x1ff2031c06306da 0x32143804075838a 0x2ae478440798572) (w 0x5563eb8586819b 0x21420b7c5550ca1 0x63c42b428598b2 0xc561348edc8573)) (q (w 0x66a191c24f1735 0x3c05a436d80c2 0x2af4433437b8012 0x236c1a78942877b) (w 0x76441143eb918a 0x113e323894287ff 0x140a239c34f1825 0x1d1c27844b18232))))) (q (q (q (q (w 0x218c16387ea898f 0xa1614284d390a2 0x24e43180931215 0xdb602e836d0355) (w 0xaca28fc2d51f19 0xe8442546159e66 0x1c063a4879a8c33 0x4d465d826d0c29)) (q (w 0x18566638e33046e 0x26341f680010ead 0x162c5e785230a8e 0x165c2cc8a391402) (w 0x25746dc86f50dee 0x12fc71a4001831e 0xec61d885b88e93 0x1d5e19889ff0a45))) (q (q (w 0x309401181b10b89 0x182c25f887f12ee 0x19fc1778a108363 0xbb23cdc5c70b96) (w 0x2c45638cdb051a 0x9a419182ec8f63 0x1ec603180d30f62 0xac447680310401)) (q (w 0x6623ebc0b1143a 0x2a0c27447e581ee 0x1f94274c0f70392 0x105452887d701a6) (w 0x330467c80f70c1a 0x2c430680310566 0x1ec23f2ccf901ee 0x11341e887d1029e)))) (q (q (q (w 0x1f94003806709f6 0x33e40588a510fae 0x14cc27447b181ee 0x6640dd81c514aa) (w 0x1ec404d8b17089a 0x253c67c80b101ee 0x13a62bb8c748377 0x142e285894b0f59)) (q (w 0x236046806302b1 0x39ea1afc2d506bd 0x9b406447ad8c76 0x16ec24d859e8193) (w 0x9f435f449b8b6e 0xf1c12486b5190a 0x9cc10f47d78792 0xe4c1c880550fcb))) (q (q (w 0x269c001821e9097 0xe18685d301ca 0xc36403835d10cd 0xd0c19e8e09029e) (w 0x26460a78e2e928f 0x15a13dc42904f5 0x1f3c32689ff9452 0x21842e28b9708ca)) (q (w 0x11942b087b488cb 0x11640278b2c88cb 0x19fc0d3858909c2 0x8a4377877d0f7a) (w 0x28d439b87350bd6 0xbdc73483ab0f5e 0x144441486a90686 0x219463684011932)))))) (q (q (q (q (q (w 0x119458385c50b1a 0x212442a885f109e 0x36f2114c86108ea 0x3c3418b44659ac6) (w 0x342220fc41f091e 0x11941b3841f0896 0x18fc114885510be 0x369c428422990c2)) (q (w 0x119668b8850883f 0x142e305850b18d5 0x13c439e86891441 0x14dc2b0894b10b2) (w 0x18c42883b30b1a 0x218c4328c971052 0x1a2642f88550a16 0x1cf439f87311dbd))) (q (q (w 0x367c1a1846514a3 0x192402b82371cf2 0x218c43280631052 0x215464b850b0d12) (w 0xd74232468990be 0x15a232c851100e 0x79466387eb1c92 0x216403188510286)) (q (w 0xf1c43383431a8e 0x12dc3f1874708ca 0x20a403188510766 0x1634344886510ce) (w 0x1a2642f8855192e 0x223c4fb89f109cd 0x15845e844e78a0e 0x2ff44f38ac8911f)))) (q (q (q (w 0x216426e83ab1cd2 0x3a1a447c829111e 0x29a64338a5585ee 0x20a42c684e7111e) (w 0x1a24432884f192e 0x139e510885f10aa 0x213c1de835315a5 0x18d44e9488f90ce)) (q (w 0x274e33986710c02 0x29a23eec4dd0fb9 0x213c43284e70a16 0x215464b88290d12) (w 0xb6431f44e790be 0x21842c685c113a6 0x219454e886709ce 0x213c433880706a6))) (q (q (w 0x1a2620f88288b83 0x17044e9c64510c5 0x163440383530d12 0x219c2738861192e) (w 0x219442f8855153a 0x79c20f45c1909e 0x20a42c685c1111e 0x217c42a8a9d192e)) (q (w 0x22b40bb441f90ca 0x3aec30d825d0812 0x15cc28989e1056a 0xf1c1a383430802) (w 0x15c431874708ca 0x193452986450fc6 0x18c42883b3096e 0x20a42c68867083e))))) (q (q (q (q (w 0x219442f8855192e 0x3a92204c4e710c2 0x274c430441f86e6 0x8a22e0c4e708cb) (w 0x10242738a53097e 0x191470142298b82 0x139e32588168813 0x233a2e0cbe90365)) (q (w 0x2b22344c839073e 0x1bd43998e451732 0x20c2447c6f70e52 0x201a32ecc5b0cba) (w 0x3c22456c8670a92 0x271441849d38a6e 0x19e455085c705ee 0x15c2098a4694d3))) (q (q (w 0x29d632286491082 0xd7441880631065 0x113c4874aa986a6 0x2f3c51d8bfc9573) (w 0x2aa44024a3b89ba 0x27042358b489553 0x2b161fd8f7088d7 0x2b1e20087891ea5)) (q (w 0x2b4e45e8c6910b5 0x159c2ae844b136d 0x21ca56bcaf90826 0xe5258ac1370282) (w 0x97421f4b8597a6 0x10fe1b985a084bb 0x104c2d0c44d0dbd 0x1a0c66b4b9797b6)))) (q (q (q (w 0x2b36566878e9733 0x44409f8f691021 0x143a5cdc06311a6 0x130c2608b9b18a6) (w 0x21cc04e8491092a 0x15a5cdc06311ba 0x143c3268b9d995a 0x2e6c20b803111b2)) (q (w 0x18c4688873013a 0x2e6e0c7858a813b 0x52c1884bc389ba 0x5e40c7885117a7) (w 0xd941414be980c6 0xbbc09f84790672 0x1b3459583971022 0x97c03188d70dfa))) (q (q (w 0x8d43188d048673 0xbfa23cc06310e6 0xd9419f4bf5842a 0x204409f8bf50506) (w 0xe5c39b86fb1656 0x2bc15888d705de 0x21cc11a8d0504be 0x296c6db4bf580c6)) (q (w 0xbb45c188d30b26 0x38cc2874bf980c6 0x2fd45fc825705aa 0x341413480af0562) (w 0x11e40318873046a 0x164c51e88dc97eb 0x72440888d30a86 0x28bc20181990386))))))) (q (q (q (q (q (q (w 0x18c439814b162e 0xce43bf8bf497f3 0xac46828bf910a2 0x18c43980af046a) (w 0x18c4398be908f2 0x11e632488da8673 0x124a3d5c0630f55 0x1eac11d84171ace)) (q (w 0x1eac0138cea8f57 0xce603188730672 0xce23d5c53717b9 0x27603188d1013a) (w 0x218448b8b2b1041 0x246c59588248673 0x3a7c02b4be990ca 0x24cc705891297eb))) (q (q (w 0x2102489c5d30b9a 0x248a5fcc82103b6 0x302e48b893f12e2 0x261e4328987124d) (w 0x2a60cc64d1cd9 0x2bc11a8d3b1b56 0x3aa46ed81f08017 0x34031800b04ae)) (q (w 0x8d415880070012 0x34c6f0400b815e 0x2bc158806305da 0x8d41b3833f042a) (w 0x30cc65681f09867 0x2bc11a8d3b00c6 0x3400583671bb6 0x8d421f80070012)))) (q (q (q (w 0x1aa428a84008017 0x36ac2bb81770872 0x4fc00682eb08c6 0x8ec014800b06e6) (w 0x10fc01280310462 0x63c59588228463 0x182c568443990c6 0x14561a18c14887f)) (q (w 0x218c4928c671045 0x1c79c89b49867 0x63c6194ac39586 0x218a619c8631f2a) (w 0x15c3248c439db2 0x9a473c801098a7 0x184c11d80af1a0a 0x227c6298ad10bae))) (q (q (w 0x27456885d7001a 0x8ec7ac80070012 0x232629c43f1586 0x8c402b86491866) (w 0x3d6424a8c530016 0x30ce21f8ac30476 0x314e561800b1549 0x10e426e811b164d)) (q (w 0x3e544a088631046 0x8ec7ac823118a6 0x10fe21f8ac3011a 0x2b0e288841f03d5) (w 0x100458385c51932 0x30cc21f8767150a 0x2b4430885d71eb2 0x18c006823b082e))))) (q (q (q (q (w 0xdcc09f833c8477 0x241b98ea514e6 0x10fe4a9895c882f 0x24d408d85371e45) (w 0x184640f885f0bb6 0x15ae2b8856b1769 0x8d463e8e790975 0x191402b8941015e)) (q (w 0x8ec006893d0c9a 0x124c057894e8ae3 0x148c22184031706 0x15ac2b884dd1e82) (w 0x1bd451c808d001a 0x15ae11d86f71402 0x3d0441184431705 0x46c41088250c8a))) (q (q (w 0x23437a8a390ad6 0x245f8456b8476 0x6cc088863f0ae3 0x8ec0c7856b0672) (w 0x15c43188b808673 0x15ae05782351a0a 0x184411d833910c1 0x15c3268417011a)) (q (w 0x158461143398ad6 0xce41b08bd2882f 0xce620b8009000e 0x31421b0c027153d) (w 0x2411d837105d6 0xbae1b083390016 0xd8417587cb067d 0xbae19c800b0476)))) (q (q (q (w 0x31bc2b480ad03e1 0xbac611815118e6 0xbae19c8063173e 0x370c2dd83430a2d) (w 0x317c46b892114f2 0x18c0068c230a6e 0xbac25a84950672 0x2342a18e60882f)) (q (w 0x33d43fe4517996a 0x1e3c3a384c30c9a 0x15c28b8cb50b76 0x2404e82310016) (w 0x8ec19c8417000e 0x1242118c2eb092a 0x105453e803301a2 0xac40058c2302a2))) (q (q (w 0x8c419c80af046a 0x8ec118894f0017 0x8c667b8bd881a3 0x8ee46e8dd11065) (w 0x191402b82371081 0x195c2dc42eb8c92 0x85457d43398d6a 0x145e0a18cc6882f)) (q (w 0x18462fc825b0c39 0x20e230ec5410589 0x19143238841172e 0x4fc2b847cb906e) (w 0x19543dc8a68953f 0x192441786830c02 0x1f2a3dcc6451082 0x20e44208af90282)))))) (q (q (q (q (q (w 0x19243238645105e 0x26fc2a0883b14d3 0x121441e88470a6e 0x26fe423883d14fe) (w 0xab2534c56314d1 0x15ac31687cb17f6 0x192441782eb14ea 0x191c41c86530526)) (q (w 0x1a7a175c6451082 0x1cb43e48e451f0e 0xbdc33d87c1150e 0x2aa42e382eb1062) (w 0x20e44238a690526 0x191442086530c8e 0x2aa4588880485d7 0x20cc1a78bc48ad7))) (q (q (w 0x15ac0e781e71052 0x1f04543872d0f92 0x15ac5cc883a8ad7 0x1f022b5c83b05ee) (w 0x304a263c6d3098e 0xbbc719834312d6 0x20dc26e87b9098e 0x2104324882f0d06)) (q (w 0xe8403188330c8a 0x15ac41880631066 0x1a0c4df82eb1076 0x197c5c942eb908e) (w 0x51c3ca44c78cb2 0x2844c7456b829a 0x1ee64eb8c128da7 0x1f2e5a28e1119fd)))) (q (q (q (w 0x1aaa417c4630801 0x7d230bc6170f86 0x51c5ab41f5832e 0x20de32487908f87) (w 0x20be2098cdf105d 0xed61da83b70029 0x34d4004802f18a1 0x248a1dbc62d086a)) (q (w 0x315469a44359e22 0xc4c141483b846e 0xa946ed83410646 0x6940ad852292d7) (w 0x1dfc3bd86f11402 0x56e26e8a3d0b0e 0x26fe0a68fab0381 0x33201ac035010d))) (q (q (w 0x14dc58540878aaa 0x1a0c5d6865102b2 0x3362c98087104a 0x62a51ec1bd0a69) (w 0x29a60db81b3010a 0x99253acc9f1d8d 0xe542c4870f088e 0x1a3439889e30dfe)) (q (w 0xd745a08da70e7a 0x341a554c1870766 0x29143058927184a 0x2aa43258945127a) (w 0x24d449988911c3e 0x23741d9819d11f6 0x2502554c825052a 0x231a554caa90c8e))))) (q (q (q (q (w 0x44403f8a111ef6 0x24344a881b3036a 0x23741e486470e7a 0x2ac052878c95a3) (w 0x2c2e1a9894495f7 0x4645c883531415 0x2c9e32489409417 0x16ea5c0c64f1219)) (q (w 0x114c2574b839b32 0x30c3af805b0072 0x34341058a970182 0xe9c11382230536) (w 0xcbc17a82f1071a 0x25141a98a0b1cfe 0x1b644a0893d0362 0x2434324864d0e52))) (q (q (w 0x22437a86f70df2 0x13dc734864f0232 0x7844128865108a 0x23e444881e703aa) (w 0x231c47d89351266 0x22bc40085b100c6 0xd4c066405b83d2 0x1e344a281e3104a)) (q (w 0x130c5428b490c02 0x24f4173865b1ce2 0x231c324864d1282 0x22bc48680c180c6) (w 0x9c2066c05b124e 0x2dea0f4c9271b32 0x246c20982238b26 0x231c412811903d2)))) (q (q (q (w 0x193449e890d00c6 0x44411141e9924e 0x23ec49a841315ae 0xc3c13f8b0285eb) (w 0xa3c229853f0a72 0x164c5ac8f090a06 0x4b40c7893311f2 0x24f40f482f51236)) (q (w 0x28e450b87831282 0x2544324864d0e66 0x3344008e6f0dea 0x18c46388af10ca) (w 0x336486805b124e 0x39020f4c1cd1049 0xa4416f82e50d22 0x182c729861f1382))) (q (q (w 0x18c47d8935155a 0xf6c38086088523 0xcbc0438227084a 0x4841a98b351f52) (w 0x1e3c39686eb0a82 0x164c1478783140e 0x2004148894503d2 0x19340608941127a)) (q (w 0x231c45785190c92 0x33402d892700c6 0x2b44df405b921a 0x1e3428287c28183) (w 0x2bb44db80a70056 0x104c0608cd30c56 0x19243268941127a 0x2434066805b1236)))))))) (q (q (q (q (q (q (q (w 0x18c45788fb126a 0x22ba02dc8af0c9e 0x2fc0b440cd8c9e 0x89e1e180e483d3) (w 0x340c147cbdb1235 0x219429b8d9909f6 0x25444ea8e670b6e 0x193439e8745127a)) (q (w 0x16c445788fb0796 0x16c46e8825069a 0x2dbc31a8f628523 0x25042618291056a) (w 0x2374457834d0c92 0x2e04412859300b6 0x2c8c48d4291915e 0xb962d885371b32))) (q (q (w 0x5a40b580d90205 0x2d04125842d0d16 0xd74043869f0dc2 0x2d244a28c8500f2) (w 0x24cc44882b5056e 0x1d1c2ee8653115e 0x1e1450b878f0dd6 0x23742db878712ce)) (q (w 0x1a04357407980b6 0x25145ea8dd90c6a 0x1e41e5834306ba 0x1e3c3c28747142e) (w 0x164c02d88dd0b6e 0x2c9c45784c31cc6 0x19244574079915e 0x1aa41d18a72810f)))) (q (q (q (w 0x398a125cee5171a 0x92c1b38d1d0e96 0x21c4a084c30c2e 0x36642aa891b128a) (w 0x16c445780790a6e 0x2e0414888c7104a 0x3d141744079915e 0x1d2c125cdd91dca)) (q (w 0xd0c1ae89451692 0x193449e805b11ba 0x2a2c1254291915e 0x1722125cb490e96) (w 0x1a7c35084ff0f3e 0x27542db824b128a 0xe243a0874512ce 0x129c25582e50522))) (q (q (w 0x209449988f9092a 0x1e4400805b11ba 0x193449e80871282 0x155477d42f5915e) (w 0x1434772438d86ba 0x1d1c1c483431bb2 0x92c3c48e970f1e 0x24f417a838d128a)) (q (w 0x22bc47d89350c9a 0x200402d88dd104a 0x2434043894100f2 0x1b8c4f78102810f) (w 0x5ac28080d90ea6 0x12ac17285b702d2 0x24cc47c8495094e 0x1d0437380370412))))) (q (q (q (q (w 0x24f41c4874513aa 0xd64400890d0c9a 0x209403c80cd010e 0x3a5c02d88dd115e) (w 0xd641c4874513aa 0x1e440080cd010e 0x209402d88dd115e 0x16c1258e6280f3)) (q (w 0x2c8c49e4087915e 0x14dc2a4891b0c9a 0x249c25f8825115e 0x37ac2e440cd80f2) (w 0xeb41d987a1108a 0x24cc448858d0d6a 0x237445788fb126a 0x100c7d340d980b6))) (q (q (w 0x187c5b485fb118e 0x24f406c855f1236 0x1cf450389350c9a 0x222c31a873f142e) (w 0x3aec1278243097e 0x1d044b386a10c02 0x16c46e88250712 0x249c4a280cd115e)) (q (w 0x18f475d82e900f2 0x334350888b0c02 0x1d044b38087128a 0x237440088af0712) (w 0x1e449384bf00b6 0x249c41284bf0522 0x2e044578b2700f2 0x3b644574087915e)))) (q (q (q (w 0x3cb4066c05b11ba 0x1e603c8927010e 0x237445782bb1efd 0x3c0a043c07900b6) (w 0x23740e788650112 0x76c422808700b6 0x1e445781e51002 0x249c2a08f08810f)) (q (w 0x50457c40d9810e 0x5ae0e188448207 0x1e2104c1cb1001 0x90e06688650396) (w 0x23740b5c3b302d5 0x334432807900b6 0x21940e180788497 0x9544004291819a))) (q (q (w 0x168c2dc82430f1e 0x249c4578291108a 0x125402d88dd010e 0x16c46e807902d6) (w 0xa3a0b5c0cd10ca 0x13ec681894501b2 0x14dc49e890d1756 0x193432789410d02)) (q (w 0x23ec32489df1e12 0x5ac0668865124e 0x92c1e4874513aa 0x22bc02d88dd010e) (w 0x21c15d8208810f 0x1e402d88dd115e 0xb1202dc0cd10ca 0x40c5cb40798aaa)))))) (q (q (q (q (q (w 0x23ec29b85411236 0x32b4666408780b6 0xf2446e40cd8562 0x40e16d894081b3) (w 0x20920b5cee310c9 0xd4c197420983b6 0x30040db88648487 0xe441778a110222)) (q (w 0xf1c39e89510e62 0x366c1a1807f04be 0x8dc6ab82b1055a 0x92e02d85cb11f6) (w 0x95656589e918b5 0x79449385a30b71 0x243423d808b1002 0x316c73b8f7b104a))) (q (q (w 0x1cdc37d89d516aa 0x97c11b8395118e 0xeac02d82af0562 0xf4120428f82f6) (w 0x2584261807d18de 0x9a413682b10172 0x90201ec05b055e 0x3aec0f7429198e6)) (q (w 0xa446d28251155e 0x39dc5ca891b007a 0x25041588935064e 0x24f4325890d0c8a) (w 0x1bec5aa8111051e 0xabc12f83950e6e 0x21141d5817b00b6 0xbec4c4403d90ca)))) (q (q (q (w 0x23743c68d1d078e 0x231c0318235045a 0x1cf45aa8111007a 0x1cc413682690df6) (w 0xac412f83950e6e 0x5ec1d5805b055e 0x3a3a01ec84510ca 0x1cf424789e31c3e)) (q (w 0x23740f783c9097e 0x19144a082d905b6 0x16c49e864b121a 0x211443282b50756) (w 0x1de478b8940845b 0x3dec177890d15a2 0x29345aa8393118e 0x1cf412f89510e62))) (q (q (w 0x16c1e083c91926 0x94615a817b0756 0x1bd4147ce1f01f5 0x191c4868f7b16aa) (w 0xf541e988c71282 0x237403182d91a3e 0x24d401e822d04a2 0x2114432817b00b6)) (q (w 0xf4c1478d1c807b 0x237416882cb07aa 0xeac02d82b50792 0xdc412422d908a) (w 0x19640f3821f018a 0x249c13b804d0cae 0x387c5c781a70d6a 0x211402d82951266))))) (q (q (q (q (w 0x18e438987a884a3 0x134038828f84ca 0xa460d386b504ee 0x200412882e59c3e) (w 0x285c37682950146 0x25443c186f90db2 0x5ec37a8733072a 0xbc402d8c5b0756)) (q (w 0x1fc12a8063118e 0x1b543d44251908a 0x13423080730c72 0x69c35a829104ee) (w 0x94448686471c3e 0xe5450b86ed052a 0xeac0bd86f50e66 0x2114432807f18b6))) (q (q (w 0x11c05a407380b6 0x191c16482650172 0x9cc02d8295121a 0x200416382e484a3) (w 0x1c3c38b82510146 0x9cc18182490dfe 0x1cc46e83c9078e 0x97c11682ad0052)) (q (w 0x1ccc50b873d072a 0x95437a89510dda 0x5ec01e807f18b6 0xa54499889110ca) (w 0xa642283ab00b6 0x1cfc3768a170521 0x97c15782b50792 0x2c14493403d852a)))) (q (q (q (w 0x1ad405e86350b72 0x1bbc4ea87d9034e 0x258c39b8731056a 0x16c1d5803d072a) (w 0x18a47b1403d9282 0x1e8c16d84c3091e 0xf2039c05b0162 0x387c0398801030e)) (q (w 0x16c01480b1108a 0x2c2c197403d9282 0x1e3c31a872d1382 0x1242039c5b9189a) (w 0x4847b940bd84d6 0x2f424a80730222 0x88403188c7126a 0x1ce02d82d90562))) (q (q (w 0xe542be817915c5 0x1e3c31a86cd0cda 0x2f61d585b9189a 0x2f424a8fad0921) (w 0x209412f8e1f00e6 0x73415782b1124e 0x237403182d903aa 0x16c0588845007a)) (q (w 0x36201ec9410052 0x37da039c2b505b2 0x1e0c05ec3c90b72 0x195c3bf89e30e8e) (w 0x387c0c387f50b12 0x2c41d5848f0886 0x36642282b500b6 0x9dc02680710ec5))))))) (q (q (q (q (q (q (w 0x28e40d383950b12 0x2f2026c6ed0e66 0x13405ec73f0f0a 0x16c0c38475052a) (w 0x125406988011c3e 0x21141d582b501b2 0xb1c0c38c9281b3 0x7540e988dd1002)) (q (w 0x1f6445580bc845b 0xe5426387310e66 0x8b449385a3030e 0xf406c82af04be) (w 0x21141d5805b0162 0x301446e403d8052 0x2b7c5ea81d1128a 0xb645e640d9892a))) (q (q (w 0x30142aa88dd0d42 0x32f2116c05b06a6 0x27046ec8bab05b6 0x1e1c4b3822d128a) (w 0x1a0431a80d90b72 0x168c02d86b30d6a 0x251206cc845124e 0x2b7c2aa82db1692)) (q (w 0x27542dc8c37092a 0x8dc46380d90fc2 0x2504066864b127a 0x249c2d1890d00b6) (w 0x89a116c825108a 0x1d145a04227869e 0x29144a28731044e 0x2754157893d04be)))) (q (q (q (w 0xb04161864b0f06 0x2b7c19285b9056a 0x7340e588dd1002 0x168c3238941045a) (w 0xeac02d8933124e 0x10ba113c90d108a 0x1c458186070aae 0xdc06280c70902)) (q (w 0x16c47c8aa90586 0x2d043a186d90c8e 0xde46e882506ba 0x60c0bf8ce5018d) (w 0x9fc0378637006a 0x1b6435a80370582 0x1d0c3458731142e 0x2d04546873d0e7e))) (q (q (w 0x24cc47c889106ba 0xde46e88250756 0x2504359868112ed 0x192c3238a17127a) (w 0x2aa2037c935017a 0x237402d82c10586 0xdc037894480e3 0x7540e9880100e2)) (q (w 0x24341d58029039e 0x3e9a01bc845007a 0x387c01b406f8a92 0x2c0c0c3827e806f) (w 0x18d45ea89450d16 0x126470f86190d66 0x285c01b8495093a 0x1cfc49e89410e62))))) (q (q (q (q (w 0xf2432586470e7a 0x74c46e880100e2 0x243447c81cf03aa 0x21141d58029007a) (w 0x231c06c8824806f 0x191c4a08063039a 0x269c4254071921a 0x24cc3468915069e)) (q (w 0x3c7c160805b052a 0x1c446e8325078e 0x1d1c3668a170d66 0x192c3c78785127a) (w 0x200456f80d70b72 0x191c04f8afb1282 0xdc49382270b46 0xeac014803d121a))) (q (q (w 0x212a014c05b108a 0x1e3c16086cd0006 0x200449385b71306 0x1a6441281d703b6) (w 0x24cc1ae835b069e 0xbe201bc05b052a 0x26f40c4818b0252 0x9fc13c871914d2)) (q (w 0x2c0c50f880110ca 0x195c22d81d70386 0x16dc2dc88250852 0x24cc47c8891180a) (w 0x275439e873112a2 0x1c3a01ecc130e8a 0x99407082f90e36 0x9fc0da81b300a2)))) (q (q (q (w 0x399c0c783950726 0x76c0e4882510ca 0x2544398803d124e 0x1a3401b8c130e7a) (w 0xa402d82950d16 0x9940708d18806f 0xf61ca839304fe 0xabc06b826d0f19)) (q (w 0xf243eb82b50d6e 0x21401e87310e7a 0x1bec0da807f0102 0x224408888130ae2) (w 0x16c14a893311f2 0xb0c00140718d6a 0xe4c13f83c70792 0x1bd44a887330e7a))) (q (q (w 0x16c14a80710366 0xe46386b50d66 0x25042648977124d 0x24d43258647127a) (w 0x2f60c7800280e3 0x3c9a038c0711219 0x2c6ee81c1032e 0x2f443280710162)) (q (w 0x1a04014805b118e 0x1acc35a8037128a 0x155435685b68017 0x20940f089270e72) (w 0x231c1bb8375128a 0x237442280631462 0xe541cc83a10756 0x254439989670f06)))))) (q (q (q (q (q (w 0x16c49a86f50dee 0x1c60f08028806f 0x1fc05881b510c9 0x44c54c40bd80b6) (w 0x327c160801d0102 0x209440081b50366 0x7240ed81df10ca 0x24cc47c88910052)) (q (w 0xd3c2358944818f 0x3666ab88c71ef2 0x1cf41e38249018d 0xe5439b87310df6) (w 0x1c446e8c930742 0xf1c1a180d8818f 0x192c39e8941127a 0xad41ca87310c8e))) (q (q (w 0x36602d8c930742 0x77443287791001 0x1cdc37d8029038e 0x243406c88dd072a) (w 0x219425888248313 0x18c46381c703b2 0xeac42281dd15be 0x243406c88dd0312)) (q (w 0x6ca06cc0c7124e 0x21920c4c0bd1ef6 0x1bf40c4c189038e 0x164c0c5c5b90f1e) (w 0xec2113c063118e 0x89c42283ab0b46 0x25042568645127a 0x249c02d82d91a36)))) (q (q (q (w 0x89e1e080d9018e 0x1cc44ea87d90671 0x3e02116c3950e6e 0xeac422818b095a) (w 0x231c0638927045a 0x249c2c980d900c6 0x3c841c3418b818e 0x864109849703b2)) (q (w 0x16c06c80bd006e 0x62c4a0822700c6 0xa1c4e08386845b 0x18c10c849703b2) (w 0x94401b818884a3 0x8b415882af045e 0x18c463805b01b2 0xa40c58941044e))) (q (q (w 0x626109831481b3 0x20920c5c06300b6 0x71c0ec88651722 0x231c014818b006e) (w 0xde06c822700c6 0xdc0c5c6451281 0x131a01bc0d9127a 0x2dca06cc9410b26)) (q (w 0x1ad4229822784fa 0x2d642c98c850b72 0x36432983c70492 0x1df44ea873d0fb2) (w 0xe841ca87370e62 0x249c01b88dd1926 0x16a01bc891018e 0xd744a2407380e6))))) (q (q (q (q (w 0x1554043882481b3 0x2504322893c810f 0x9461b9833c845b 0x33c2135c36f1e55) (w 0x16c46e8d1b05b2 0x231c1358cc684ef 0x44408d812d104a 0x97c063428780b6)) (q (w 0x231c1348a4c818f 0x25ec096828700fe 0x249c0d6805b130e 0x1d2c30588988593) (w 0xbc61898a1085cb 0x3bb217ac13b198d 0x375c40043039e1e 0x16c24f84ad121a))) (q (q (w 0x8dc01d4315892a 0x36bc2484339846a 0x40a1c3c2b106eb 0x11d402d8adf093e) (w 0xa343338a808207 0x2c5c57b89b30c66 0x9dc52c83c88747 0x278c3a387830b72)) (q (w 0x110c77985950efe 0x16c05882b30746 0xc920cec19d056a 0x250416c88dd0b46) (w 0x67448681030c8e 0x2d620cec2b500b6 0x237213bcc7712b2 0xe8c2218277038e)))) (q (q (q (w 0xad402d80b10566 0xdc12f819d108a 0xb6462c88dc84ef 0x243408186471282) (w 0x9de15a805b04ee 0x21140e38b3711b9 0x366413b82b5030e 0x16c409981471236)) (q (w 0x12c01c8e9a874f 0xd406180c50b72 0x1d0c3a286d913aa 0x70c46e882518ee) (w 0x20044a0884505b2 0x32c0818647033a 0x704486807f054e 0x224406b83a7145e))) (q (q (w 0xad402d893311f2 0x3162025c27702f2 0x237408180c3856a 0x16c323894105b2) (w 0x9b40ce88448207 0x2bec0e08f290386 0x16c13b81790096 0x12545c1891a833b)) (q (w 0x27543c68de11a92 0xf2c110874514de 0x71c46e834d13fa 0x37740c388c7108a) (w 0x6744128103121a 0x12c57d81c10222 0x16c15a827702f2 0x2fc2dd404b8b62))))))))) (q (q (q (q (q (q (q (q (w 0x1cac37489d502d2 0xd3448d832f1b32 0x1e34463814713fa 0x16c40888d611bba) (w 0x2c41588221104a 0x16c0258a1d04da 0x97c0bc8036817f 0x2372081c05b143a)) (q (w 0x7140e38801017e 0x12c02d8103145e 0x21140c38036817f 0x16c50e825f017e) (w 0xe1c33940bf8096 0x164c27985b88207 0x304c3a380bf0f1e 0x20940e388dd069a))) (q (q (w 0x92c5d18d1c82d3 0x300450883a10626 0x23741568d9b04d2 0x23ec03182371aae) (w 0x192c49e804b00b6 0x5a4014404b921a 0x12e05f804b118e 0x12e02581c30051)) (q (w 0x2fe157825f006d 0x219402d807f035e 0x12c26741698096 0x6740b4895c833b) (w 0xda0b4c04b10ca 0x2fc02d419d831e 0x28c7598800817f 0x219402d818f017e)))) (q (q (q (w 0x25443c189410096 0x12545a440bf82d2 0x164c04385b9128a 0x25443c180bf1e12) (w 0x63c4ba40bf82d2 0x2fc48681698b26 0xa05fc04b10ca 0x2f440086f5142e)) (q (w 0xe8412f82af0146 0x23742c9818f006e 0x12c432832700c6 0x2fc49e864b121a) (w 0x97c0ce400380b6 0x12c432805b055e 0xdf45eb85b8817b 0xdc4a8825f0f06))) (q (q (w 0x1fc2c9818f1346 0x25040258865017a 0x16c05f893d0c8a 0x31dc46e40038006) (w 0xc02d82b505b2 0x6d44a8873d017b 0x7ba05fc04b10ca 0xb6c16c804b0b62)) (q (w 0xc1a0cec00300b6 0xca407084f90d32 0xf41c986b50d62 0xa5447c88910742) (w 0x20404282d911ba 0x6cc39f8a170e62 0x200405e873d12a2 0x2fc001805b05b6))))) (q (q (q (q (w 0xe4a01ec04b10ca 0x1af407081af8742 0x224401b82650e1e 0x1cc402d829511f2) (w 0x12c43289510366 0x674085817683df 0x177419387d1004a 0x1b0c38e870705f2)) (q (w 0xacc1c980e1000a 0xdc0f7825f073a 0x194c14a88f91122 0xb3c16a8d1d0602) (w 0x22c040808500fe 0x14dc16d8801017e 0x25440d981110e62 0x237401e83cb0e7a))) (q (q (w 0xc15a805b05b2 0x14c2002c04b10ca 0xc0c4a28451165e 0x144128be90aaa) (w 0x24d449988f91122 0x200405f8081010a 0x6cc088853705b6 0xf41e5873d12a2)) (q (w 0xad402d82d911ba 0x1602588650006 0x155446383671289 0xde02588650232) (w 0x3dac361859f0b71 0x2a8c09185510a96 0x9ac1bc88c7128a 0x6cc0028037104a)))) (q (q (q (w 0x1cf43a2895113aa 0x23e4448803d0796 0xb6446e82b51266 0x21416782d51a3a) (w 0xb6c40080bf0102 0x12c432800300b6 0x1e3c3a380bc800b 0x3dd2002c0051e12)) (q (w 0x24d44bd89870592 0x243402588650b62 0x2504322893d0c8e 0xa1c5024037800a) (w 0x104c400891b059a 0xdc18a84ad0806 0xc025886500b6 0x191449e8647121a))) (q (q (w 0x3a8201bc0051282 0x246c3f182cd050e 0x16cc591830f1002 0x195c25284a9095a) (w 0x219449988f9092a 0x21c29b80030096 0x16c323890d006e 0x144a08645127a)) (q (w 0x12c22e88648007 0xdcc30a40038006 0x4b413488c71eca 0x2be448d8d99050e) (w 0x21c4a280030222 0x243449e80370a6e 0x144a086470c8a 0x21942d8805b11f6)))))) (q (q (q (q (q (w 0x63c43240038096 0x3222001c0030096 0x3ab42e24005881e 0x18cc1a7888b0a6e) (w 0x231c3348665128a 0x3cec2fb87b7054a 0x237449a8c2f0bfe 0x246c001892705b2)) (q (w 0x724014403780b6 0x444771803d90ca 0x12e00189270a66 0x209426280831289) (w 0x14dc2b18aff0ac2 0x31dc39e89510096 0x18ac30f8b19121a 0xc49388fb126a))) (q (q (w 0xb6446e82b5006e 0x16c48d82db1002 0x231c28b8824806f 0xd0c02d834f06ba) (w 0x25142b08ee48097 0xc49383430096 0x25dc18f8ee48097 0x53c0b540838ac2)) (q (w 0x21e02d8a110222 0x39a470f829112c5 0xe140ed81cf108a 0x194c14a8313010e) (w 0x254402d8003124e 0x1cfc50b86ed0e7a 0x23741d0804b0796 0x2f60458c14810f)))) (q (q (q (w 0xeec70f818701f5 0x2f443281c9108a 0xf2c39f8083010e 0xdc209890d0096) (w 0xb6c46e8d1d1002 0x24d416c82d5059e 0x246c001892700b6 0x93c2fe4037856a)) (q (w 0x12cc3b3408384b2 0x3d945cb8aff010f 0x104c20b80830506 0x23ec49a8647121a) (w 0x246c001892700b6 0x77c0f080371282 0xde0148003124e 0x23ec49a872115fd))) (q (q (w 0x246c0018927006e 0x12c05e8864817f 0x1c401488dd0392 0x13344008ad5121a) (w 0x249c48d80bf0b8a 0x325c014404b8006 0x24d4025846f188e 0x246c001892711f6)) (q (w 0x2e5c486404b806e 0x12c4a088fb0c8e 0x16c01b891b1872 0x104c4fb8766806f) (w 0x2bfc2ac8647121a 0x246c0258941006e 0xc49388fb126a 0x16422b828e806f))))) (q (q (q (q (w 0x278c30c858904f2 0x31da025cc770e7a 0x46c0f088dd087e 0x209401b81c910ca) (w 0xc493802903b6 0x25547c182ac806f 0x21940ed8825018e 0xdc15a83a10392)) (q (w 0xa40f088dd00b6 0x21940c78003124e 0xc49380290392 0xc0388926806f) (w 0x19c43188a2880e3 0x243425f805b0c4e 0x250400189270c96 0x2fe01b893d0c8a))) (q (q (w 0x133a063c3750565 0x2544063807f0162 0x19c433580730e7a 0x243425f832700b6) (w 0x250400189270c96 0x31e01b893d0c8a 0x387a07dc66506f9 0x2c44328f890412)) (q (w 0x19cc15a861900fe 0x12fc02d832701f6 0xc493864b121a 0xdc49e86451282) (w 0xe8405f80c70c6a 0x1f42038c07111ba 0x1c415984910062 0x12fc193805b017e)))) (q (q (q (w 0xc493864b121a 0xdc49e86451282 0x2fe01b822c80e3 0x24f432587b51219) (w 0x2c1c2b080c7806e 0xc49388fb126a 0x20940ed80288217 0x231c03188dd169e)) (q (w 0x249c05f853700e2 0x5ae08589450006 0x178c290811b0079 0x304c3a089670d42) (w 0x31c2b9882506ba 0x192c486855f1236 0x42c4a2816b140e 0x249c47d8935017e))) (q (q (w 0x237401b893d0006 0x14dc03888c700c6 0x170c00189270b7e 0x237201ec003124e) (w 0x1c446380630742 0x209456380d8817f 0x23ec49a81db0b4a 0x1cc3e788dd1826)) (q (w 0x1c44638063017e 0x24f4325890d15aa 0xc493803d006e 0x2c40040298052) (w 0x1ad431a867105b6 0x2fc014873f142e 0x243425f8ad50b1a 0xc493805b0c96))))))) (q (q (q (q (q (q (w 0x18c46e8037127a 0x62c01e8071118e 0x3d32001c037127a 0x3a2c0f8400b80c2) (w 0x340418e8f1906da 0x8dc46b88cd06ca 0x18c6958e331422 0x191c46d4029812e)) (q (w 0xa469482cf006f 0x28e450b8bf71066 0x63c0dc86f50e66 0x214405488cf0006) (w 0x34e40888d2b10e6 0x8dc156807f1c66 0xa60318a11149a 0x36dc144828b1da9))) (q (q (w 0xd9c51c80150476 0x28240dc88df0dea 0x235c52d8003031e 0x3e4201ec34300c6) (w 0xf4408405b92de 0x4d4074885111a2 0x2c01481450292 0x29341568d3900fe)) (q (w 0x4447198063046e 0x11d4000400b9422 0x232c1db8a5b0006 0x234408885dd11aa) (w 0x300442882371d1a 0x21cc09a8811119a 0x18c508800b04da 0x148424081b68003)))) (q (q (q (w 0x1f4c3e486fd140e 0x233c46f85490d42 0x234404e86011c8e 0x17f42ff88511022) (w 0x9c09f8d4d1a76 0x1c004802f0296 0x38cc08883430002 0x611b80631422)) (q (w 0x21cc04e83b71a81 0x2e031823718a2 0x96c1588c1d148d 0x3c46cf838b0646) (w 0x411b806305f6 0x3c64005402982ae 0x8dc0d6802918a2 0x1a5c0ab806311a2))) (q (q (w 0x10c433780368017 0x233c3118a470836 0x2e8c191825b1a72 0xc4c07a838b145e) (w 0x29bc65d8cfb16ee 0x1a5c005885118aa 0x18c0008237119a 0x46c02d400b82ae)) (q (w 0x191c46780b110a2 0xab403f851f11b6 0xdc469482691a76 0x8dc46b82fb1b3e) (w 0x2c46f88d10002 0x274512402980c6 0x8646c888db0192 0x237c01482ff042a))))) (q (q (q (q (w 0x18c00082370016 0x214408d803c8017 0x236c32388cf0162 0x34ec156807f0a3e) (w 0x34a407a80eb04d2 0x39e46408d9f05fe 0x2c29b854911be 0x2344000823711ae)) (q (w 0x137413a400b80c6 0x191c46780b110a2 0x236c3088a4d0b8e 0x367c28f828306e6) (w 0xbbc11b88d705f6 0x226c78a80030002 0x3ba43e0402980c6 0x237c2e386830cf6))) (q (q (w 0x36444678d350fe6 0x32430a885105b6 0x8641b281110276 0xa417f8c510406) (w 0xbbc11b88cd1e2a 0x2a7c00188d10002 0x18c44d800b1022 0xc4c1b78f5a8053)) (q (w 0x20440148d57055a 0x411b88d70016 0x1512005c0631136 0x367c17f82fd1aea) (w 0x18ca014c219059e 0x84406480650cca 0x38e4014833305f6 0x18c46b88cd138a)))) (q (q (q (w 0x293478a8001046e 0x6dc3418e568053 0x32ec0648d9111be 0x31446e388510222) (w 0xccc17d83131a5a 0xbbc11b88d7119a 0x1fc03180030002 0x3e45ab8a24806f)) (q (w 0x367c17f88db05fa 0x171c01b8219059e 0x411b8a4d0052 0x3142014cf1500c6) (w 0x9b414182fb1e6a 0x18c46b8f150052 0x2e8a014c001046e 0xc4c13483330c5a))) (q (q (w 0x2c0148d57055a 0x226c11b88d70002 0x524439400180c6 0xee2005c06302a2) (w 0x428740299942 0x208a01bc6530c92 0x16e40b803d8c8e 0x112c4f886451041)) (q (w 0x205c40f881515fe 0x1c61a3855e80c3 0x27c403880611045 0x158440b89f70896) (w 0x156440f881515fe 0x193c735881080c3 0x1f4c3a38c7700e3 0x14dc00186830d36)))))) (q (q (q (q (q (w 0x18040308561104e 0x18ec33882b510fe 0x20542ac8b1d15fe 0x186030803d103e) (w 0x16743fa81871359 0x2b8476740738742 0x295440281e11022 0x209c0308ad50b1a)) (q (w 0xc41084e7101e 0x2fe3418002812f 0x3aea04bc827012e 0xf243a7861b056a) (w 0xd0c02b874704ce 0x12dc546864d0fc6 0x208403080030d06 0x18c40883a1104e))) (q (q (w 0x2084273858d012e 0x25c56a84e6812f 0x208204bc82100c2 0x28cc40840c789ce) (w 0x1d1c37e8b411dc6 0x3ae326880c81b3 0x2992078ca511681 0x3abc1208e4d0c9a)) (q (w 0xd0c078881100c6 0x1c5441085110d52 0x18425f861715aa 0xb6457b81ea8217) (w 0x321c24780cb01d6 0xc08584011afa 0x12fc6368c97100a 0x208404b80c715aa)))) (q (q (q (w 0x25e0308815103e 0x30a2065c4bf196d 0x3ae2e2852d0a0e 0x1c615a89e100e1) (w 0x193c406410b8ce6 0x5ae52a880e8293 0x259c34e83431aae 0x1abc32787df00ae)) (q (w 0x180403886710c6a 0x31ac41386830216 0x104464b88050006 0x207c2e2858d01d6) (w 0x18404b80cb102e 0x18c0b540eb902a 0xd0c6ab8ae08217 0x1a0c08588111b4e))) (q (q (w 0x209c00180710b3a 0x18404b80cb102e 0x32c40b8149102a 0x1c640a8061012e) (w 0x2ccc085c2ef1c65 0x63c05e834315c2 0x201c045864f00ae 0x20140f081c91022)) (q (w 0x25c065881700e2 0x13343f3881500c2 0xeac77c407181d6 0x201a06cc59d01b2) (w 0x7840e48811017a 0x32c40b80d9100a 0x13343f38815012e 0x2cfc088806101d6))))) (q (q (q (q (w 0x2eac70c83430d02 0x18404b80711dca 0x205a04bcced00e3 0x191c4108057172e) (w 0x2f640a86450c92 0x1c44118061000e 0x1c451b882281b3 0x3ae06c84710382)) (q (w 0x3dc40587b30f61 0x25c02b85330a62 0x3ac03080d908e2 0xbdc13a409780e2) (w 0x38e426c880f0b8e 0x208402b8b7918c6 0x19143248647017a 0x201c038882300c2))) (q (q (w 0x37c2030c003012e 0x13ac6af40718742 0x337472d8390812f 0xbdc39686cd01b3) (w 0x14dc5c48d8481d7 0x5ae2c98b088293 0x62e2c78591143d 0xbdc66e82970721)) (q (w 0x1fc404588b8833b 0x208c09088c483df 0x267c3f485b68413 0x206c0908df28423) (w 0x8244ca8770842b 0x464030422d924a 0x92e6c585308477 0x123a127c4d9167d)))) (q (q (q (w 0x2c644714259897e 0x6ca12dc3e307ca 0x7544274265911e 0x9de26e875684d7) (w 0xfbc143c56115dd 0xb9c7b1428f87ce 0x8ee11d8e5c8523 0x8ea14bc1db108d)) (q (w 0x295446f42a583b6 0x22e460d8838854f 0x1a3a164c857102e 0x46f342cd89ba) (w 0x6be0c781ae85cf 0x92417b83451095 0xbf61678dfe85f3 0x194217fc3a1066d))) (q (q (w 0x219a180cd5b0b26 0x3b0c3f943039b12 0xc3e13983c8860f 0x38340a185690495) (w 0x263a125c3731432 0xb6415e43158162 0xc766a5886e857b 0x234c40880bf0b79)) (q (w 0x58c61040bf91be 0x31401a85f90072 0x317c4d882b50552 0x70c40880bf0c16) (w 0x285c5fb84831066 0x1b343b289e3150e 0x1e0c3c288db0db6 0x16dc25086470f1e)))))))) (q (q (q (q (w 0x233443888d511a6 0x1fc46b8315119e 0x70404f87f3161e 0x14c429b85350806) (w 0x20ca01ac00305ee 0xd40e48561054e 0x1eba01ac5310006 0x14943db40399dc2)) (q (w 0x1a042e388df1756 0x236c33e867f1542 0x16e43c18647150e 0x20cc0e488d30942) (w 0x136400182f70072 0x27c58787f3006a 0x235c18a88cf0382 0x2cfc78488d2806b))) (q (q (w 0x14dc39b88df13aa 0xbdc29887af14aa 0x65400180f71066 0x11201acf3d006a) (w 0x10f40418173019e 0x1ecc15880330bfa 0x21cc69582390832 0x1aca019cf3d006a)) (q (w 0x1f6446d8dd90d02 0x1cc446f86470686 0xeac3d78a55146a 0x65c4678833161e) (w 0x235c51586c902f2 0x1ebc419403585ee 0x12845cb88ce808b 0x2c3c78485b90a6e)))) (q (q (w 0x7140e487f311a6 0x1ccc00388cd008a 0xcc4395872713aa 0x88417b80350222) (w 0xce001803314de 0xd600380a51569 0x3ad2022c1971455 0x20e2b4853109b2)) (q (w 0x20c49b82f90005 0x1b344f183c7069e 0x20e3c787830e8e 0x16dc15a86f30f1d) (w 0xbf9306 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,1085494517682487497),(5,968374535333167168),(8,8412526041763293757582),(10,1026919682631073939),(12,657604719695413264),(16,14564114486),(17,1121523315909451977),(20,9187564043224032452788),(21,69823436044572409724002442),(25,69823399047483876339875895),(26,1035927981598695563),(27,105565398114368),(28,50583038214173),(29,1035928528602734689),(30,131951596527640),(31,12766119794734088814618),(32,8892123369431062618246),(33,128103306305670),(34,788217356501565579),(36,30226724455981094499770397),(37,33853317442879546594779162),(38,1032469800935820602503933935633),(43,1425454),(45,131955221004312),(47,586846450401634976841080094856),(48,123709487775768),(49,1581239),(55,12618117929805699014681),(56,14020966784803711713345),(57,1085481864372166685),(58,1035915336006549520),(59,113812742217867),(60,4464621025926280839193),(65,480514428198331910713709897085358161903645),(67,123708951339206),(70,1753174),(73,8855364983772758269967),(74,1582191371073917348503010435743750),(75,65289927314004857706446994),(77,936862535235526815),(78,7896138809285666750528),(94,7969961797334288179224),(95,433321934195562145398640836634),(96,968387732291444871),(97,97313289273409),(99,126457662865432),(100,72542633514826559015665803),(101,72846304040972139433156802),(102,72846045561347634380341390),(104,136903090692231),(106,1080987616298270744),(108,6369444191570174390306302645952562),(109,932352336927637648),(114,6368958896100940936211556945182760),(115,2028471242300489109506482273075206),(117,130872714015390714659536951),(120,63226281132061),(125,72846525437937515333279914),(126,131957033328807),(127,15385107005270667796505),(129,72845455409661261185933454),(133,1040432681274695731),(134,1080990366487117992),(135,4462655056206179551408873255616652),(152,118477903405421912725274630),(156,788217356300263559),(164,574471885158684338592804446295),(170,414376247775412238),(172,14362787926),(173,284754017539537353484489932825),(176,106691393344185864926019613),(179,113261912318006),(180,6510207007),(181,436889850147586074),(183,4464634536726974890009),(184,8855405529915917942896),(192,1121528814205788361),(196,1035927981665935533),(197,14315123814493904764994),(200,1823994135250690054),(206,777520040665260330118545809455),(212,569520428044771573778397487238),(215,172627688046623),(216,75264524642111067478679746),(221,1080990368567386267),(223,85222285762590),(244,693273021356469244245145993233),(247,7600878292668978028559),(250,932332544577421451),(255,873790146729820294),(256,873792345753075846),(257,873796743799586950),(258,124804368777350),(260,8855256894083166822423),(261,14905419600110310195234),(262,5030631862747612108302154076405898),(263,873793445264703622),(264,12987210468605815431256),(266,846818694612989590738297348151),(271,30225064158939170161885194),(273,932353981026656278),(275,33853944681719847845167138),(276,1013431425616298014),(277,10847144907794660253719),(278,4868332957025881613337492741357655),(280,554661820739554943554306932761),(285,1013393482733314071),(286,8523413684433464967302),(287,1035923583082487942),(288,1035927981128999046),(289,11437526291493953937430),(293,136903627563161),(294,914284056844845136),(295,1121520016703012947),(296,1121496924475826326),(297,109962371203209),(298,27489871306766),(300,1085491219147604110),(301,132506252238926),(302,128102769434758),(306,58337164568263999239700502),(307,101167352111273),(309,1013416031244697630),(311,95669055742090),(312,436897545520930833),(314,34760233245097089598603295),(315,34759827362671628076236822),(317,3166841946426044148030950735741819418986127386),(319,172630640795674),(321,1026919682966642856),(322,72542633438249967422144542),(323,75264118786712700272099528),(327,9187514500331140137155),(328,1085497266461483153),(329,9150666051479267893455),(331,1117016412914647068),(338,1013396231512383511),(348,113260301500443),(350,9187564043224099520687),(351,1080969473349263407),(354,4464621025927824416824),(356,62266395036650746007150670),(358,4280162586890881720349),(366,27489871306774),(369,4665340476963439422026873282248735),(370,75264524642109967228846253),(371,927847088636035118),(373,1116978477213294620),(376,8523229028602338467990),(378,8523224525002308313241),(380,6368961371981203987925292726755374),(382,132502896615590),(383,517967287823884302),(384,74961001419654264299044920),(385,9150296712870456139806),(386,9150620989089882620001),(387,9150449851753615007760),(388,132506990485703),(390,9150296712868308394014),(391,1441187618913361963),(392,932332544376094855),(394,69823878766430177478303894),(395,932341339932188702),(396,940939006183473711045560131615),(397,136904768463029),(398,7932816104309470052406),(402,3579082725450198679581),(409,1026919683100868776),(411,517967287488339982),(412,824254950284402785),(431,1121528812326477993),(432,114363102060679),(433,172634801668146),(436,9150666047630171045977),(437,1085468127255675049),(443,75264044855604722401665196),(445,927828394523099279),(446,8597218666330316988586),(448,9187406391946964574286),(452,1441187618644942865),(454,36573585072016539659739153),(455,1117025214175502509),(465,62569364446896191171780767),(474,8412584596254762442899),(475,8523359645636050116774),(478,9150449851754554531870),(482,2398346976349565354026),(487,106398238241342764150915098),(488,1035945575932354699),(501,9150666030035837517881),(502,14499591248083033849922),(508,1121528813467541680),(510,9187559539076192723097),(511,1080970023978008600),(514,515045625596326952285665640474),(515,74961887327300491655520345),(516,1035907086716248113),(517,23757373539),(523,1080969475833340048),(525,963883583378350214),(526,1035941177416278150),(527,1121530462734835865),(531,132505111232683),(537,12987435655186334097496),(538,8486511163792654278743),(539,8855446081008154804368),(540,10552618560944052502615),(541,508960086287327246),(544,10588976097091951779865),(548,1486230763086635018),(551,136355548954703),(561,113813212414094),(562,131956831666206),(569,175929981149239),(572,131954280759343),(578,4464630041923776381016),(589,123323420558933362301591618),(593,1080987069696835665),(603,1711434386572542012),(604,100617461899411),(605,72846193220876314833387662),(611,508960090381320241),(613,127008761110697),(616,7785299997),(617,8855301933380122583070),(618,1008923428546789520),(623,864776896872423488),(625,96768768483467),(628,75264192587193745604616345),(629,14228807826),(630,14363025554),(632,96722588838731328396992572),(634,856689871660259110253320421386),(637,114363102126219),(638,6715331001493094449206),(641,53331682910230),(645,75264524642111067210186946),(647,131956831944768),(650,101709187899406),(655,8892357563211104788655),(663,8855405543663571935406),(669,122408203798455938494070850),(687,74962293173694961699971279),(691,8412692696941886718105),(693,9150553421901131235448),(694,8855401009271242760281),(695,75264524642111066270523545),(696,100617059221639),(697,8412728726838417309849),(699,9187505488733100589209),(701,819754099772031030),(702,1049465169229701254),(704,126454307012635),(720,113812742463627),(723,68917073748281861346967709),(725,8855328947281171587153),(726,8412683683694915035271),(730,193520556769360),(736,414376247775412246),(741,1884387),(743,7674777888649368551563),(749,16711983320),(755,71637267482341324170477710),(759,1080990368299081867),(761,9187559539076260069576),(770,2454431560583041301546289728946210),(772,13282160193960348811304),(774,1080990364205138054),(778,571990867219176207610987880582),(780,59379802447920),(781,1117020816129196200),(782,4464621025927757307960),(799,1425511),(800,75264524556531677361733805),(801,131957301805228),(808,4464634536726975152184),(813,132505043869835),(814,10552357351061790646286),(816,4464630033127347781692),(836,927847086824210493),(839,522462641114046493),(841,7895909108658951888924),(842,16443408564),(859,14351864145614343323654),(860,8486466158039661658246),(861,14499438098204019736582),(863,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,9150666050926625734753),(868,69823878766430176404488331),(869,235851754471504),(870,3547451),(871,486439342794424380),(872,2271877479334687806636249575604240),(873,69823878766430176404488337),(875,14429577351),(876,3481873),(879,932356186829086859),(882,7637740263871517638790),(884,3514649),(885,3547417),(886,3416349),(887,3514653),(888,3547421),(893,3514655),(894,3547423),(895,14647165183078376472610),(897,1783487031935615022),(898,1765472633426133038),(900,1013428126947156118),(901,10884029392041627942946),(911,126456722620463),(913,3187043),(914,3383607),(916,3449143),(918,3547447),(919,932325396946477102),(920,3383611),(921,3416379),(924,13872496542762679066649),(925,80273610948675),(931,3547457),(932,1085491219147350155),(933,1121528813870252205),(934,3219811),(936,14942313105852063088706),(937,15052993570294320398402),(938,106394622638975222121504855),(939,26297162157928486757777430),(940,113808983597131),(941,9187564043225576104141),(942,3187019),(944,114363102478351),(946,3383631),(947,114363102503110),(948,238048629981232),(949,711649014735487006),(950,190221014786077),(951,4243165516503265656902),(952,4243188036700492980246),(953,3514711),(955,3039579),(956,1288072926217846801),(958,3514715),(960,1035908187906162790),(964,8892357580805304344770),(965,1085494515534741673),(968,1080944184179867760),(969,702641815480746012),(970,1116972981198831736),(973,111834013960417611940257874),(978,517967289367846991),(979,1819515829424324652),(981,1540350377290555462),(982,1121528812326723753),(983,21072592925),(988,23689961528),(989,3416435),(990,3449203),(994,19194372127),(995,797203662216110109),(997,75264524642111064458494120),(998,116010826260627),(1000,8486322025257252274310),(1002,63778184691772),(1003,960756330244685100812065013794),(1005,8486150848332190588975),(1006,4464634546622243987481),(1010,30225064172451068555624458),(1014,34711779049106740402409148945229455849622413369378),(1015,21476286529),(1018,7248363549),(1020,963870386419859479),(1029,684627416971264024),(1033,15791237168294919634970),(1036,932341891634348167),(1046,11807033205447032242230),(1047,571993285735001815661434486886),(1051,1080944184179867695),(1053,69823804974949733793915039),(1061,777456570030552681882866532392),(1062,114363102503054),(1076,26106183779),(1077,6752183951195412414550),(1079,819735405792378934),(1081,864771402066083904),(1082,3763581666092763922438),(1083,3984911084074410655758),(1084,1080950232500273168),(1086,927821796849270862),(1088,963869287847886934),(1090,1008886590141939808),(1091,107214665932886),(1095,86747548793258855199096854),(1097,10470252679),(1099,4280162592940008030282),(1100,8560329705974331482318),(1103,75264044999737504878420162),(1104,1121523865061171369),(1105,96768164479022),(1106,136903359135890),(1107,2332729673507802039258934562799650),(1108,116010759012502),(1110,9150296712869919252510),(1112,554655172496268449266531500182),(1117,30831298194872739230449698),(1138,1013423176526970904),(1139,136129065463174158265326177157794008154129),(1142,96768768565387),(1143,15369683150),(1152,136354878570616),(1160,1035907084434268175),(1161,24832032869),(1162,1441218405574451217),(1166,118211594076249),(1187,74961333740315296645193758),(1188,126453434687504),(1189,1026942225639678146),(1190,113813011112078),(1191,16108011694),(1192,3383583),(1193,2629919),(1195,9150621011629736509529),(1197,9150666047626010296409),(1198,19193389078),(1199,1751943141101494282),(1200,113813212225681),(1201,292760366876958746),(1202,157784281120816),(1203,3449209),(1204,3088705),(1205,37886933120472766604918503694664876170),(1206,16108011567),(1208,1585333595798167632),(1209,4464634536726706651192),(1210,436899746691670042),(1211,9187577559523090268385),(1212,3088695),(1213,3579064711049407315982),(1214,2892091),(1215,8855473062466563088465),(1216,8855148803293056737310),(1217,3579082729848245289008),(1218,594245071879327059109264850984),(1221,74962256293719262832951494),(1222,30226244894692669982834698),(1223,8523422700980246069390),(1224,968374535332282392),(1225,8412670175645416308881),(1226,1080949679992873053),(1227,113813010628679),(1228,157236001693727),(1229,1080949679992610877),(1230,101167351095319),(1231,1585329197751664657),(1232,126454440779806),(1233,19193389070),(1234,1013423728900579470),(1236,968374535870169230),(1237,11437526296992653131814),(1239,175926222979120),(1242,118211392749703),(1243,72846193301955953345216706),(1244,2629947),(1245,176475643199530),(1247,968380033428209799),(1248,1121528814205984944),(1249,1085497268139466959),(1250,1044962122311065775),(1251,1121523864993988761),(1252,3121505),(1253,522470889263595580),(1254,8855473095458623422634),(1255,6715330993791345016878),(1256,436897547735523342),(1257,23624097889),(1258,3514721),(1259,2892097),(1260,176478126571600),(1261,10588683330128273858582),(1262,157786428899408),(1263,522470887451492400),(1264,544998781192896541),(1265,3383643),(1266,941330943712100383),(1267,2842939),(1269,1116998273120706712),(1270,116009685147786),(1272,1040449725382910154),(1273,67705712620638843091812430),(1274,8264857495984155508782),(1275,8412728724089973891266),(1276,4464634531777360658488),(1277,2629943),(1279,71335109796399563205386286),(1280,3449175),(1281,1292580927314640918),(1283,3383639),(1285,4464359791307088150553),(1286,1292563332980850710),(1287,1441187618577784849),(1288,1040432131183337622),(1289,9150593984536427307062),(1290,2892119),(1291,3416445),(1292,1121530462063755417),(1293,9150593972441799458873),(1294,932341891634380959),(1295,14315123807345938333762),(1296,131955221053470),(1297,118211795427475),(1298,113262583488576),(1299,131955221332032),(1301,788217356300238987),(1302,14430003350),(1303,932341340804694166),(1304,1085473625686343855),(1306,2213861520664204460058),(1308,3416411),(1309,4243165516503265288214),(1310,968389381894430863),(1311,7748497284557959864409),(1312,9150670557827942711496),(1313,1085494517078286505),(1314,9187564043217656315969),(1316,62871780463815627174445190),(1317,1035945575462789254),(1318,1040432130981970062),(1319,8707854109072032374924),(1320,21542887453),(1321,126457662914590),(1322,66528171450397),(1323,1035913683047817277),(1325,105558955417664),(1326,136905372475561),(1327,113262583087151),(1328,113262583988288),(1329,15503745190),(1331,2398328957551734079502),(1332,117578587792389118288379921),(1333,1085495067303862445),(1334,972895731307700371),(1335,96218408804491),(1336,68917073721254765286047891),(1338,435578046347548524027308050943421544865798),(1339,1035914786183626779),(1340,16711983288),(1341,132505715417264),(1342,72543814295617704243101838),(1343,15033663581),(1345,1080987070167130256),(1347,3383667),(1348,3039553),(1349,7084382987553988771984),(1350,522468138672422968),(1351,32946106614362808659296262),(1352,3039543),(1353,1121523862846480534),(1354,69822218379288215059660826),(1357,4464630030376420917274),(1358,1116979576859156510),(1359,100617059246215),(1360,1666398390298755122),(1361,117570471175457090184601610),(1362,1425521),(1363,1116976274834137143),(1365,136904567431383),(1366,136904701386921),(1367,1085473625417785500),(1368,176479401771068),(1369,517949695034056726),(1371,13893132430),(1372,136355549659256),(1373,96216797241383),(1374,7084369466306188484638),(1375,1116999922856960055),(1376,1666395090623021111),(1377,5050877131127955068161976721178768),(1378,75264524628592570807197890),(1380,1414193508939915290),(1381,172626681258013),(1382,194067829243946),(1383,16711819465),(1385,554652149554246349471216975898),(1386,1085491220020134095),(1388,1040455769877454919),(1389,1080959577744744497),(1390,1080943079768596527),(1392,1116998272919207993),(1393,932336942758183047),(1394,68917073721256414755258518),(1395,1013428127551529110),(1396,68917073721254765286482070),(1397,8486326530506415587462),(1398,1040449725315760270),(1399,8486475169637500305608),(1400,105563585773629),(1401,103916131229846),(1402,8412710711340798935190),(1403,936862535503962271),(1404,1040450275608486038),(1406,8597218685024632193230),(1407,8412728726839155589314),(1408,111612242813070),(1409,33853944717761840547381292),(1411,9187505493132019597506),(1414,8486497688185728516296),(1415,105563787337792),(1416,13872496542212252172313),(1417,9187577558973267247304),(1418,7932964726946336424000),(1419,932356186829086879),(1420,1085491219147604166),(1421,226506643832892),(1422,8892357587952331268290),(1423,136904768684244),(1424,70427898814747242390536340),(1426,1040449725315375251),(1428,157786428899416),(1429,1288077324264357913),(1430,23576857725373137717116934),(1431,75264524628593670587252920),(1432,157785422118938),(1435,53332220059696),(1436,127007620407462),(1437,157783945461786),(1438,13960339651),(1439,1121520016703504534),(1440,175926222979101),(1441,125909182455836),(1442,1026919682631073959),(1443,74961665925842512922214550),(1444,1121528813870252208),(1445,50582501187606),(1446,132505110650929),(1448,8412692695292820635790),(1449,3579064710499651502097),(1450,157232243384342),(1451,1040449725517127830),(1452,190222021771290),(1453,14497276099),(1454,436899747296067658),(1455,436899747296067610),(1456,1562812850090295378),(1457,972895730904850567),(1458,2066283061724846440470),(1459,4243147501551241863182),(1460,1085494518957400233),(1461,207262304403512),(1462,176478864769084),(1463,59379802447928),(1464,114860940456681936851271740),(1465,33853944681719847509622818),(1466,66498779238543056822231180),(1467,614076899472173896322188918918),(1468,118761685926023),(1470,616567892894588977933727752392),(1471,74961665804228828026634297),(1474,522468138336731162),(1475,6789226013595078623263),(1476,75264192533143952200892568),(1477,616563661100750439529527705794),(1479,1585329197751697425),(1482,1288077325875011610),(1484,1666398390298796087),(1485,190221015138335),(1486,1085458779393343534),(1488,5050916748232006472816148891484312),(1490,1121523315305160857),(1491,932341891298746414),(1492,1121523315976560841),(1493,1121530463808970968),(1495,69521130771167260603596875),(1496,13872496542763148582935),(1497,896312544523829383),(1499,172633727926314),(1500,123155772080155),(1501,190221686226975),(1502,7637776301465502171283),(1503,1441218405574606873),(1504,869296444452053046),(1505,1558308698827866143),(1507,594278926414552331282430550159),(1508,4464580488581832212536),(1509,8486470661086043586694),(1511,1540294300385599510),(1512,1040450275608510671),(1514,1121528814205984976),(1517,69823436044572409723961478),(1518,1540294300385599558),(1519,517964540521209878),(1520,235851754471512),(1521,1558308699163516957),(1522,36574249208858482286215193),(1523,4464630028177733287992),(1525,126458871267424),(1526,1121530462130856089),(1527,4243003368770979971094),(1529,208914994659357),(1530,932345739991900206),(1531,1711558094985519133),(1532,1035951616198672408),(1534,190221686292509),(1535,11585483106684724953138),(1537,7707602885330361681725441530462274),(1539,123314123386405015691821122),(1540,916178996508921049908308009042),(1541,106394622747099001271402576),(1542,4243188036700492980303),(1543,136903694680181),(1544,175929981149237),(1545,21475369016),(1546,35737886253070),(1547,35737886253078),(1548,1035926881885814831),(1551,972895731106177177),(1552,1666456664415027250),(1553,972895730905047175),(1554,75264524646614667106132162),(1555,14228807831),(1556,118761685942470),(1557,29059588161),(1558,53332220198941),(1560,113261911916591),(1562,3579082729848245190685),(1563,193520556769309),(1565,3579082725447916797974),(1566,7637780809464249835658),(1567,1116992773347090489),(1568,1666456664482406482),(1569,1080950779504238639),(1570,74960116147105199498666038),(1571,127008090284233),(1572,1666466566462398514),(1573,175926222913565),(1575,8560329705972183711912),(1576,100616455241874),(1578,127005875232903),(1579,1121523315238314134),(1580,53331683188784),(1581,157232243384334),(1582,1035914782559445039),(1583,9187505488733838868674),(1584,208914457788445),(1586,75264524642109967430238414),(1588,3209985700644520189978),(1589,9187564043226448634072),(1590,136905372664009),(1592,1445719259778662482),(1593,8412683685340961161351),(1594,1121523865061171353),(1595,21475369008),(1596,238048294354970),(1597,1044962122311327951),(1598,1121528812863414441),(1599,16443408573),(1601,7084346957107501006992),(1602,1711543786435780661),(1605,1414215502863499319),(1606,117269494144196338226946082),(1607,292766964349485082),(1608,131956428505135),(1610,972895731307503763),(1611,8412728729037172129949),(1612,68917073725758914401157277),(1613,1414171518036033547),(1614,1121515068766748853),(1615,175926222954521),(1616,1121528813870096557),(1617,8412728726839155613899),(1618,69823436044572410328400006),(1619,1666398390298886226),(1620,136355549855864),(1621,1414190210404991021),(1623,75264524651106718908276895),(1625,8264825944946160115767),(1626,126458870366255),(1627,8523368657784785199298),(1628,67707778714526292569571424),(1631,8412683685342639022215),(1633,8486470663288824971407),(1634,8486470663288824971398),(1635,1040432681274695830),(1636,7158124910807975280774),(1637,113812541137055),(1639,544998783340707905),(1640,1040455773166624934),(1641,69823804979453883109982342),(1642,8486326528305781686406),(1643,1666395641519726647),(1645,129757808771242),(1646,1396179110161997862),(1647,125908511481958),(1648,8412692696942356586638),(1649,1044962121573064870),(1651,1445686270402904102),(1652,927828944681025564),(1655,208915330392093),(1657,614085967264501865862002835606),(1658,175926222905361),(1659,1008923974476701785),(1660,16108011726),(1661,7158165463547197513866),(1662,1008893737973841936),(1663,1121528813870399654),(1666,932341341542989959),(1667,9187523502574337007676),(1670,16616688715103144019930474951534026758),(1672,927828395126538267),(1673,1080949679992332315),(1674,1121522214183026840),(1682,4243188036700492980250),(1683,810742502202261534),(1684,864790096045736000),(1686,7158151948349799022735),(1687,66528171671581),(1688,66528171712541),(1689,968389381022015641),(1690,8523413693231168536710),(1693,96218878623886),(1697,72543186845076880935141488),(1698,9150287705671201398812),(1701,7932924197847889428614),(1702,968374537145409671),(1703,53332220198938),(1704,1080980472493310064),(1705,8264843973091920707671),(1706,510083890325488161882828259462),(1707,1040432681274704047),(1708,9150233644883486842959),(1709,136353267228750),(1710,14832705692),(1716,72846193360509896266252482),(1717,62569069330520607659778214),(1720,8486475167988299972808),(1721,1117024664621359272),(1722,131957033476281),(1723,8855405544759794778142),(1724,1121523315976298665),(1725,1013423729169260689),(1727,9150404799260976144438),(1728,118761685573767),(1729,136903627759817),(1730,1117015863091470423),(1731,576949579437753854169768378502),(1734,1117015867252736089),(1735,7896134288640320413774),(1736,9187564043223428407462),(1738,968387730009702535),(1741,96768768655499),(1743,101167352152230),(1744,7121294485151041167390),(1745,16107815086),(1746,128104850071694),(1747,522468138672390173),(1748,131956832206944),(1750,517967289367846941),(1751,128106460790951),(1752,7600761199081552486428),(1753,131951864963100),(1755,190221686292511),(1756,50583038058518),(1757,569517707998561919610821795994),(1759,131956429406304),(1761,16175112368),(1762,21476352065),(1765,1013415479945461788),(1766,1085473625686343726),(1767,1562815598869315644),(1768,1558308698827513885),(1769,1441288786332549185),(1770,544998783340707869),(1772,1121530463808970936),(1774,932345739924988055),(1775,3579082724898160984081),(1777,828762948898177171),(1778,126456722743360),(1779,126457663193152),(1780,72543186894623623728341041),(1782,74960116241692341310070841),(1783,1035945575932084363),(1786,15436726319),(1790,62266173752288553118916752),(1792,1085473625417834557),(1795,62871780364736984255660168),(1796,968375087236792473),(1799,960738189015586725194300145681),(1800,124806650757288),(1801,74962256293718160435437736),(1802,58337386122903750878314630),(1804,1121528813870317779),(1805,131949516464240),(1806,136349911810141),(1808,1116992770998689846),(1809,9150548930945954291766),(1810,136355548954671),(1812,1080969474155085885),(1813,12618117945200002408470),(1816,968375087236792467),(1819,11807033199947460124720),(1820,1040455773166362759),(1821,1040437628540108969),(1822,136904768422068),(1825,8523364137141049614495),(1826,1396179110161997846),(1827,1121521114201645228),(1829,131951998918686),(1831,1026919682631098536),(1832,927840490828922958),(1833,75264524642109965081100456),(1834,3039519),(1836,1035908187906162735),(1839,7084234324780115484736),(1842,1008905284121591904),(1843,157233854013465),(1844,10604478491),(1845,132504104607790),(1846,1035926881885814886),(1850,11437373169657520111647),(1852,1121515066753458342),(1854,11585897383967259476012),(1856,2398328957001978265617),(1857,1040449725315334290),(1858,27716214798),(1859,66528171409437),(1860,96218878451854),(1862,532372856547274895651708911754),(1863,190229135458335),(1864,157240296464410),(1865,96768768458891),(1866,9150593986187239162008),(1867,23623114832),(1868,932341891634380939),(1870,284755528733781931010130567202),(1871,932345739992227975),(1873,123709823778905),(1875,96768432914478),(1876,824254950418817166),(1877,1121530462130839705),(1879,1121515068766822581),(1880,68917073743777711762563266),(1881,193521630584849),(1882,190222021836829),(1883,1288126262196650015),(1884,1445718706331508762),(1885,1085495068646301872),(1886,1121528813869342785),(1887,1540340481685913687),(1888,16107814959),(1890,11437526291494759424041),(1892,1121530462734917785),(1893,208914994700348),(1894,126454307012669),(1896,7158165463545855164550),(1897,8265136755452319170704),(1899,10588678823779733028886),(1900,4362461215),(1901,113260167282715),(1902,8486322025807343861928),(1906,1121528813870317752),(1907,15571148995),(1909,127006680727726),(1910,123314123386405014953541657),(1911,113643491624268673533354039),(1912,9150512907648506642489),(1913,190222021771293),(1914,1080962878159519856),(1915,1666395090623062071),(1919,9150512885652569923662),(1920,1121528813870407856),(1921,292760366138761230),(1922,1116978477548707933),(1923,936862535235281035),(1924,23623114840),(1925,12987624833859011608673),(1926,968375087236817043),(1930,100617193644201),(1933,616568194535689516738900566168),(1936,1121528813869990061),(1937,517962341497954326),(1943,190222021836874),(1947,74961887183172657987985472),(1949,1040455772025577647),(1951,4243142980910794924058),(1952,1558308698827866138),(1955,136905372786883),(1956,7084369463005371957271),(1957,4243021383720855978010),(1959,1012665177679242374300435759121),(1960,75264524642109967228846280),(1962,45084943048718),(1963,1558308699163516954),(1966,1013423176392753176),(1967,1013423176124317724),(1969,1085497266461343889),(1971,596756016009297069663049056450),(1972,4243188033951176531990),(1973,117269494288329120636485649),(1974,34759864332729215900639254),(1979,122105197422659802392494114),(1982,12617964804669589348383),(1986,93469629595694),(1989,616567892340979451651708567686),(1991,123159127523375),(1994,8855446079355061403737),(1995,16443400338),(1996,11806997176648268120112),(1997,123155906273310),(1998,1040449725315268747),(2000,132506520658095),(2001,13960241230),(2002,136904701403248),(2007,1040432130981740683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400130 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bb4372806b1439 0x1a0c39c40cf8162 0xf2c15a8e9282c7 0x88419787250e7a) (w 0x28ac08880a514de 0x1cf43928cdc82e7 0xe8415983c70442 0x5ce052817300ce)) (q (w 0xa9e39e87251c89 0x29ba154c7ef11d9 0xd3401e43238be2 0xd3440b8a2b027a) (w 0xf6515813d02e6 0x2b8477280bd1045 0xd0c193813d0a52 0xe8475c82a8817b))) (q (q (w 0xd3405e81c102f2 0x29400381730bee 0x1f941e440bd8782 0x1ccc39e839102e7) (w 0xf2154c7270e4a 0x8841598cd100ce 0x182c1d082a90662 0x11c05280bd05ee)) (q (w 0xd2c570880b103a 0x38e414a834d068a 0xf0409e81470222 0xf60888ab3029e) (w 0x2bba05ec237076d 0x25f42dc42a99ae2 0x41e08381aa8653 0x16e21a3c3431c01)))) (q (q (q (w 0x211c2ca8c2d02c2 0x24dc44a892911be 0xdb650a8bdc86cb 0xdd64948eb5108d) (w 0x8ea0dcca0d0371 0x191c45c438583ce 0x11045954387918a 0xeb61fa8e94874f)) (q (w 0xec60e781d515c1 0x8bc169809f0561 0xa2614483b8845f 0x1fc4f18e8f1299) (w 0x213c4168c150e7a 0x23042c68c970392 0xb4e57088b3116e 0x25740888af90ff1))) (q (q (w 0x230c39e89510767 0x213c16386451c6e 0x2b5445981c9118a 0x840ef87f103c2) (w 0xedc0f082d2876f 0x230c32288c485a7 0xee656a8166876f 0x60415a86350c31)) (q (w 0x192c45c82d307f2 0x22cc1dc858d192e 0x22dc46081e103b6 0xee61db88c30042) (w 0x32640ed802305a5 0xee401088b71182 0x20b46e28ee485a7 0x3a1439e43bb9166))))) (q (q (q (q (w 0xee401081e10776 0x72442781df03de 0x22e432388c503b6 0x7bc25f82d283df) (w 0x213c0ed83b285a7 0x7bc1dc80210392 0xb1c63b41ef92a2 0x77c3f881e11166)) (q (w 0xb4c46281ef0e7a 0xb4e1a783c683df 0x84c4e082cf1ca5 0xee675c8b408767) (w 0xeee1a78b6b0d39 0x1b721e9c187108d 0x136c1a6810112be 0x1164027830b01ba))) (q (q (w 0x6945fe85891682 0x1bbc3be873d034e 0xe7c1c987370e62 0xcaa027c2f7030e) (w 0x221206ec32d0456 0x51c65c41a58282 0xc2e6d280108457 0xcb666e8a911ded)) (q (w 0x1efa06cc2f701b1 0x30b442143db8d96 0x2ac11c82b287eb 0xfe66c789028473) (w 0x3b945d5831f0f95 0x85216ac2d5059e 0x8563b989d50b6e 0x31b2208c5931251)))) (q (q (q (w 0x354220ccf5118ca 0xfc455f86471ea2 0x7fc51a83ef07e6 0x34d443e83a10442) (w 0x1b9410282f710e6 0x5e40cb84fd032a 0x10961d08af087e7 0x1c2216c59d1ead)) (q (w 0x38843a3842f8fb2 0x10b4268877f13c6 0x270c48344318b3a 0x175c322864b1262) (w 0x85c736843d8bb2 0xba221fc21b043a 0x85c3358dc3099a 0xba62ec85d70436))) (q (q (w 0x15c17486491261 0x175c2ea843f138a 0xd0c53c8dec85d3 0x10fe10d8217043a) (w 0x110668a85750bb5 0x175421e85f91259 0x27ec16944518bae 0x230400183a119ba)) (q (w 0x86c10e8d29087e 0x114411084411272 0xe0a174c21705d2 0x275c1e5438382ea) (w 0x370c24a80c2887f 0x34a42ec85d70cd6 0x86c10b82e91242 0xd3c30e40c3843a)))))) (q (q (q (q (q (w 0x11660a885708883 0x24c222ec1511369 0x85c73680c30c8a 0x24c2235c21d0436) (w 0x28ba237c0c3154a 0x4b441f885f07e6 0x13743ab80390222 0x241c2c98cdf1102)) (q (w 0x271446082f70c8e 0x884018840308de 0x175c2ea85f90bee 0x30c49882e91242) (w 0x177410e821b042e 0x3062061c00308d6 0x175410e8057189e 0x18c2eb821b042e))) (q (q (w 0x3e8406142e98186 0x4b40e3885e87e7 0x137401c8757107e 0x17dc44082210806) (w 0x241c2c98c7b0bf2 0x24c43228647125a 0x175c2ea82e907e6 0xbdc10b821d0436)) (q (w 0x30c03188c10006 0x100c096827685d3 0x337c11085f71102 0xbdc21e8451125a) (w 0x23042eb85d50006 0xba449080c300c6 0x87410d82171a4e 0x30c174892103aa)))) (q (q (q (w 0xc52a8b42842f 0x24e406180631182 0x23bc17489211556 0x268402b40c3842e) (w 0x13b210bc0f3062e 0x2a0c275421b81e6 0xe3443385b11c32 0x27c424a87eb1322)) (q (w 0x15c428876b00ca 0x85c013821b0a4e 0x85e03180f3062e 0x3eba10ec1db1051) (w 0x11943248057062e 0x309c2838ad510c6 0x86c2938c230ed6 0x3e74589427781e6))) (q (q (w 0x1e21f9c09905d3 0xba203cc867061a 0x218c03c83f3042e 0x18c42d899110a2) (w 0x9dc1fb85090286 0x149c0798c230ed6 0x9dc0f840798436 0x85e10d814300c6)) (q (w 0x14ac10b84c31e0d 0x86c2938c230ed6 0x1daa03cc07901e6 0x3cc2938c23089a) (w 0x264c24642778436 0x1e413b82170132 0x149c611852b0ed6 0x30c07983e70436))))) (q (q (q (q (w 0x1cbc5ed8e5880f3 0x3cc1f384930132 0x7c210bc5271846 0x18c1f3848b13ee) (w 0x9de06182170286 0x250a174c06303e1 0x299c1a1835d1f16 0xba40308b1911b6)) (q (w 0x50c03181110c92 0x149c61180f300ae 0x142403f8079042e 0x7c213bc6df04ee) (w 0x15c13b82bf1632 0x85c0a180630dbe 0xd0c15a8a6683e3 0x21cc0598ed1055a))) (q (q (w 0x7c413bc9ed0402 0x3cc1f3811100fe 0x85c2938c2300c6 0x2cc20f8c49300f2) (w 0x11343c04217831e 0xf9c65282e98c9a 0x3cc2938c2303e2 0x85e10b895c87e7)) (q (w 0xfcc02b844d1991 0x149c61181f107ce 0x19413b43f381e6 0xf9c08883f300fe) (w 0x308c03c806301e6 0x1cba032c1f10a4e 0x19240b8407985d2 0x124466484c300ae)))) (q (q (q (w 0x3cc2938c2307ce 0x3cc1f38bdb00f2 0x1940f885271846 0x2c4c1828c9080f3) (w 0x12f47ce80570a12 0xacc26089930986 0x149c61183e70922 0x1a40328099066a)) (q (w 0x1ac06181f100f2 0x7c2032c1f100f2 0x308c0328ed1089a 0x86c07983e70a4e) (w 0x1ae2658e1280cb 0x86a03ccadb0791 0x19603280998a56 0x9320f8ce970ff5))) (q (q (w 0xbc1b08493092a 0xbe42d8593004e 0x85a126c2d91601 0x9c24984430222) (w 0xbe0a9802f0a56 0x136410d80f300ca 0x2cbc74b8a1a84ef 0x234a174c0c30686)) (q (w 0xba453343359d2e 0x25443c183350576 0x22452481b7092a 0x39a42c34089852a) (w 0x7c404481d914fe 0x254424a8a390f06 0xa544ae8a490dea 0x88c442408989b2))))))) (q (q (q (q (q (q (w 0xfec04480570b42 0x113430640899852 0x2245418cb70916 0x3102044cc2907ce) (w 0x2a1c5d5823d153a 0x16e4326878310c2 0x122c02b84951506 0x164c3b5844d0b42)) (q (w 0x30a426c808910b6 0x44413b81411f2e 0x14ac00180f300ca 0x36e2044c21b0a4e) (w 0x1dac44281f18b26 0x3cc26c81110282 0x3cc032802f0436 0x3342017c4d90436))) (q (q (w 0x1dc01742238c56 0xbe10d852b0112 0x136424584431ea9 0x1dac03f821b0a56) (w 0x273203bc0f3004e 0x1dc25f84b3090e 0x9c0158201041e 0x86c29380f307ce)) (q (w 0x18c4159402b805e 0x3a0446d40778926 0x1dc111894e8113 0xac2488493097e) (w 0xbc10d852b13da 0x1ffc1f580888057 0x130425f8e4b0c92 0x14ac08885cf00ae)))) (q (q (q (w 0xac003815303ce 0x86c01780f300ca 0xbc0b688a4805f 0x194015800702a6) (w 0x14ac01585a101e6 0xd0c19d402b8436 0x1966ee8056805f 0x1b9403bc63f0f01)) (q (w 0x534293844d17b6 0xac07983e70436 0x2640de84928113 0x2d42015c02b0112) (w 0x22606185290aba 0x26603180071c29 0x159a079c0c30801 0x30c572414d8186))) (q (q (w 0x83e0618ae882db 0x2bfa10dc0c30b59 0x30c4c542238186 0xba60618b1c84ef) (w 0x2df219ac0c316a1 0x30c58343e78186 0xfde061857287e7 0x31aa00ac0c30029)) (q (w 0x30c62f44018186 0x1146061894a887b 0x3092235c0c30aed 0x30c64c446f8186) (w 0x11ee061889e88e3 0x31ca246c0c3197d 0x30c4c744978186 0xcce06183328933))))) (q (q (q (q (w 0x35a224ec0c319c1 0x30c3c4449f8186 0x12a60618af4894b 0x15ba257c0c31c9d) (w 0x30c36444b18186 0x132606189b6897b 0x157a265c0c314e1 0x30c65144cf8186)) (q (w 0x13ae06185a689cf 0x12ea276c0c3192d 0x30c4bb44bb8186 0x46061801089e7) (w 0x2cba1bbc0c306ed 0x30c14144f78186 0x13f606189928507 0x179a27fc0c31689))) (q (q (w 0x30c27445018186 0x6c606181b089d3 0x2b1228bc0c30a3d 0x30c285451f8186) (w 0x148606187ca8a17 0xed2292c0c31d61 0x30c36943b58186 0x14a6061896a8a4f)) (q (w 0x3d9a18ac0c30629 0x30c185452b8186 0x30e06182d48617 0xf22121c1210485) (w 0x3da216ac85109a6 0x134e40388590ff2 0x15161ef83e1194d 0x27c433884670299)))) (q (q (q (w 0xac57c4467996e 0x51c067454b97a2 0x10f42a540cf862a 0xdda2b3c75b0abf) (w 0xaf616c82bd1e42 0x15be1ef83e11581 0x15ce1ef83dd1735 0xc2b787bf0efa)) (q (w 0x164c0e488e88aeb 0x1df43d78585106a 0x15bc3e087bf0d9a 0xc1ef83dd05ee) (w 0x3cba2b7c57510a6 0x29022bac3df07ba 0x15842a543098612 0x167e05784968aef))) (q (q (w 0x20d2043c0870445 0x214c0c382238392 0xf7c1ee85730b16 0x169e4e980708b4b) (w 0x23f22d6cf5510a5 0x1a0434187471ba6 0x2d7444b877f0a6e 0xf841ee85930aea)) (q (w 0x18c465800307be 0x15d62b788b511d2 0x11462a5845113e1 0x104c2a585590669) (w 0x1dec3de8544866b 0x88a2acc0030ae6 0xf7c2ac88531a5e 0xf640d888fd0006)))))) (q (q (q (q (q (w 0x139c4f842238aea 0x23d411188e089cf 0x88e44e86490c9e 0x2274111864d11e1) (w 0x15662d285748447 0xc2a287bf0efa 0x278c2d2454591fa 0x232c1ec84f10e7a)) (q (w 0x15bc45a857500c6 0xf7405885ac8ae7 0xf7603f822307be 0x182c6c88e471c79) (w 0x15cc47a8cff05fa 0x151403188cb0742 0x88c2b788b5046e 0x19ac7188d868ae7))) (q (q (w 0x189431883670e76 0xf7424784bb089a 0xbbc47a84bf06be 0x1dec3de867f0c8a) (w 0x192c47080d10ab2 0x15d41ef83e107b2 0x15bc45a85450446 0x88e001857311e2)) (q (w 0xf8c207844b01e5 0x23c0c681b487b3 0x184c1b88e3c811f 0x6cc4a983c6831b) (w 0x24243bc87fc87bb 0xf864b281b487bf 0x2ca247c0ad092d 0x2bb44f886d70986)))) (q (q (q (w 0x240c5ab89228a8b 0x156649286470c8a 0x15be2d485070951 0x6ca2b9c18f04c9) (w 0x260414245759676 0x15d60c78574850b 0x164c78489c90d5d 0x16a621f8b8e8b4b)) (q (w 0x3c00481c51aa9 0x234a2d6c145032a 0x44424c45bd9a9e 0x1c9473a832f02b2) (w 0xa8c14e83cb0e7a 0xafc21f42a380fe 0x249424a84fd0b76 0x158c0a6855d0ece))) (q (q (w 0x56457c84130a6e 0x44408c812d1046 0xcbe46288f70782 0xcbc0db89db14cd) (w 0xf041f588c50546 0x77c3ff41b792da 0xcbe21a89168547 0x24ac44482e310c1)) (q (w 0x2c7a171c2231246 0x16ea21acb4909aa 0x11dc2da443f8a86 0x378c6cf44fd96b2) (w 0x218c4cd88768b6b 0x32142308b728b7f 0x266c44685bf034e 0x92437a8a170dda))))) (q (q (q (q (w 0x1cf47cc88431682 0xf0443181b512a2 0x1cf47cc85bf04fa 0x218c1e081b512a2) (w 0xa0436087a68b7f 0x38c00e845700a6 0x1db42c481a70d6a 0x278c3768a170366)) (q (w 0x167439e873f12a2 0x284402b40e38446 0xf1c12480e48b87 0x3963a386cd0792) (w 0x2aca124c1cb1f29 0xf722e4c34d0232 0x3b042e145cf8686 0x94436345d599f2))) (q (q (w 0xa9c5a045d79422 0x278c2248b58854f 0x1e44b1873d04c6 0x28bc3ae805715b6) (w 0x128c25084a71ed6 0x16c40c3892f0ffe 0x16dc29c81cb0446 0x38a446d89950b72)) (q (w 0x2492131c843039a 0x70c1318449839e 0x3e62131c9190266 0x11f44858a2f15b6) (w 0x70c49289950b0a 0x137429181cf0396 0x1d1c50389e30006 0x236c131878f0f06)))) (q (q (q (w 0x98e48c8133039a 0x3e644cd845716d9 0x3d5c2c28185165a 0x70c4928843132a) (w 0x236c44680d7039e 0x73448c84dd08ea 0x24644628263025e 0xebc47345d993c6)) (q (w 0x283c2db85b9068a 0x1cf43c1838900f2 0x1ffc02b892f111a 0x176400143af8446) (w 0x210c4928995075e 0x72c56d81c3039e 0x246446281cd11b6 0x301c5ee43af9b46))) (q (q (w 0x61423e84450d86 0x278c26e8f570b0a 0x16e43c18003140e 0x210c49284a3132a) (w 0x72c48581c3039e 0x98c09783af145e 0x24bc44680d71232 0x35e11188c50266)) (q (w 0x26542dc80830649 0x73c42189250946 0x28bc0e581c31c52 0x4cc0e688db052a) (w 0x368c041c0d7118a 0x4cc57c894e830b 0x16dc0e1899484c7 0xfac1c4874513aa)))))))) (q (q (q (q (q (q (q (w 0x14dc2b18569124a 0x6140e587ff04c6 0x236c06b808300ae 0x38a44c14083839a) (w 0x35e4ca88db0a6e 0x35c57c83fd0d8d 0xe206bc9250012 0xbbc001818589ba)) (q (w 0xda461a426384a2 0x24944ca884311b6 0x2b6c06b891904c6 0x4cc0e688db145e) (w 0x70c4ca88430396 0x35e04181cf124a 0x38a40c382ef18f1 0x2dc2dc85d70f1e))) (q (q (w 0x210c4ca80d70946 0x70c0e581c1124a 0x240e68083039e 0x204a041c133001e) (w 0x265451f85b713aa 0x250c0318e2911b6 0x5e409982510892 0x20c0ca80f701ea)) (q (w 0x6544ca844881af 0x13c00141338106 0x73446d88c51086 0x20c0ca84750266) (w 0x97c6f4404f81ae 0x3bcc23b85b884c7 0x2b2439b877d13aa 0x7347148003075f)))) (q (q (q (w 0x73c492804f1216 0x210c06b88c50266 0x13e0418179032a 0x824543879b1075) (w 0x10fc7b487830222 0x33e402b81c50946 0x16c426e88231d82 0x7a41e540839232)) (q (w 0x1dd41a687470dd6 0x71c5e78f6911b6 0x28bc5de8111118a 0x35e0ca804f1046) (w 0x1ffc06b8e9d00ad 0x11d448c856d111a 0x88c02780030106 0x7244924083838a))) (q (q (w 0x3e541fa40838106 0x137402781d3124a 0x35e04180031232 0x3e54116806303e5) (w 0x10b2099c04f1232 0x28bc03c873d13c6 0x2da03cc06311b6 0x61c03c8cf9152a)) (q (w 0x51446d81c11c52 0x2464007800900c6 0xc04180d71086 0x2de1a682a680f3) (w 0x231405b81d511b5 0x208c03c8209016f 0x4cc4218919009e 0x1e6001808301ae))))) (q (q (q (q (w 0x2de1938121016d 0x1b341e482630729 0x1dfc21641e98e8e 0x175446d8e2903d2) (w 0x3d405b88c500c6 0x4cc03c817901de 0x2464041884301ae 0x1e6001804f1046)) (q (w 0x12cc42680b10a5d 0x41a041c1470996 0x275478440b795e6 0x14dc1a183890e8a) (w 0x253c5ab8af90f9a 0x28405887ff00ae 0x51c041892511b6 0x10f206bc06300f2))) (q (q (w 0x1b1c29881f312c2 0x126407b8195129e 0x20c49280d70382 0x51c02780170012) (w 0xe5a041c07900c6 0xb042238583043e 0xf2c241879b0586 0x1b343b28a87193e)) (q (w 0x16ec3c787830e8e 0x236c49789250946 0x1ffc02b890b00c6 0x250c743884281af) (w 0x271406b8b3f0392 0x1fc04f85370806 0x14c429a83431aea 0x3d407c8cc71352)))) (q (q (q (w 0x33e42ea805705de 0x13c41180831d82 0x20e03c81470006 0x38a41a681870771) (w 0x7540e488db1086 0xc027882301af 0xeba077c083118a 0x210c4ca81870756)) (q (w 0x164c4ec8c1281f3 0x236c251834d0267 0x249407c81c7038a 0x13c411890b01de) (w 0x3be04188c50006 0x6540e28a2f15b5 0x51c5a083cb1086 0x23141a680ef00f2))) (q (q (w 0x7a602788230106 0x2d5c66984d91841 0x38a4564422d929e 0x8b45178179032a) (w 0x7a439e8731150e 0x1e40a3800911b6 0x231400182f701de 0x274c29840ef8106)) (q (w 0x1ebc26c873713aa 0x71c42189950072 0xbdc06b892501de 0x51c001804f1046) (w 0x13e04188c500f2 0x132c03cc4b31099 0x268c03f87791216 0x1bec151804f10c6)))))) (q (q (q (q (q (w 0x236c00781711026 0x13c431818f00c6 0x1bec0ed84388107 0x13c431818f1026) (w 0x246403188db0742 0x18c46d83a10106 0xd5439e817281af 0x208c4a8805906b2)) (q (w 0x6cc2ba83dd042e 0x137406b8111026a 0xc49780831232 0x218c0c783a11db2) (w 0x20e03188db009e 0x2fba06bc7bb19ad 0x236c1a680ef831e 0x76c411823b03c2))) (q (q (w 0x218c0018083118a 0x79c4114083809e 0x1ccc5fb884282e7 0x6cc37a8a171472) (w 0x13c43180831a26 0xe4127894283d3 0x4442ce82f714aa 0x20c421812d1232)) (q (w 0x7a6027886303d2 0x12cc22587610b7d 0x236c4318d130996 0x210c2ce804f00c6) (w 0x7a4462800f02e2 0x1f34662422d8106 0x15c6098a950686 0x242df809301c6)))) (q (q (q (w 0x13c4318d13111a 0x167403188db1336 0x8b400781711086 0x24e0f488c50106) (w 0x386c411841f1285 0x1704347811b0d02 0x1674049891909ba 0x236c4318d131086)) (q (w 0x20c0f488c500c6 0x2ec0d34083809e 0x2ee111853a8127 0x1b0a0b8c2230d81) (w 0x88c3a841e98446 0x93e1118a1e845b 0xfb2131c2230ea5 0x88c35b42a38446))) (q (q (w 0xebe11186ba8713 0x34321dcc223114d 0x88c30243ed8446 0x10e61118b0287fb) (w 0x2a8a024c2230091 0x88c3f6443f8446 0x111e1118c02888b 0x3bb20c8c2230321)) (q (w 0x88c60344498446 0x256111809488ef 0x126a13dc22304f5 0x88c53a44838446) (w 0x12ce1118a688937 0x1f5a0c5c2230315 0x2a43c842238712 0xde03180368a5f))))) (q (q (q (q (w 0x26229dc1ad1cd1 0xc8c2e54099801e 0x15b61478b8a8647 0x2dda2c1c063147d) (w 0x146410a458580c6 0x16fe2b88056842b 0x36a22eac03711b5 0x280c5ca45d78d8e)) (q (w 0x2e3c3f845d9825a 0x93a2edc8c5117a 0x8dc6c8424f8712 0x182c06184348bc7) (w 0x9e0138570886b 0x179e53b864b1a21 0xac419f82570021 0x379c2f38c8e867f))) (q (q (w 0x201c58888668be3 0x2f3a2fbc08d0f8a 0x3c540088e790a6e 0x254450389670bee) (w 0x34ec1e5873d0e82 0x4fc15882b5011a 0x15c4088814b02a2 0x31da2fbc235004e)) (q (w 0xcec17783a11376 0xacc2fb834304be 0x8d401382b1056a 0x9c04e82e6804f) (w 0xa54004800700c6 0x9e001857102a2 0x208a0a8c151092d 0xe2443181150386)))) (q (q (q (w 0x38a41cd86bf087e 0xb9e1e0888d125e 0x1561c880550725 0x23219dceb90791) (w 0x31a424bc1110932 0x3be0c782f701de 0x172441181d71c51 0x13943c845718782)) (q (w 0x258429880f3008e 0x15a46c1859f012a 0x7404681110246 0x1bec0da8b950366) (w 0x23dc2b88ac90e6e 0x208c23a818f111a 0xfac05c82950b92 0x1562023c3c1064e))) (q (q (w 0x162c26c816b167e 0x6cc08881b508fe 0x254023890a812b 0x1df413982c10ffe) (w 0xc9c1f58b95011a 0x1cc439e83c70782 0x1bec0da829d00ae 0x63c19d8ac90e6e)) (q (w 0x1b44040843e808f 0xd2c1a280470d7e 0x6d40d983c7053a 0x1cdc39886fb0e7a) (w 0x22344978ac90676 0x2561d08047831e 0x2e61d4827f0d69 0x5ae4878353102d))))))) (q (q (q (q (q (q (w 0xa7604f80b10fed 0x156643e86470f21 0x44409681c110a9 0x3e945cc88fe8ae3) (w 0x21f439387bb0c8e 0x3e944ea87548bef 0x191c39b81c3110a 0x20541cb81cf0396)) (q (w 0x4b4090817910aa 0x8842fb83310ae2 0x2adc43e82f704be 0xf8c2ff45718402) (w 0xc10082050ae2 0xaac531457190de 0x15c619382010ae2 0x14dc19889790d35))) (q (q (w 0x1a0c5168b5b0222 0x2bb42ac8f4711fe 0x17fc30082210556 0x8f42b8808d1dce) (w 0xf8c102832705ee 0x15d211ec20107ca 0x221c435876b0222 0xe544f38f568557)) (q (w 0x724118880a8ae3 0x1a0c69787930386 0x21543248fa511fe 0xaac28c84dd1db2) (w 0x3cec43980570742 0x97c11e88b700c6 0xc10083e3040a 0xaae0888330847b)))) (q (q (q (w 0x268a03bc23d00ed 0x3e8c24a859313ba 0x2c64442849300fe 0x8f41f283e30c1a) (w 0x8044718ccb0ed6 0x1e04325807780ee 0xbdc4624201847a 0x80600b8200847b)) (q (w 0x15a2fbce8d1a9a 0x178433d45f9998e 0x63c4ba88ce8bc3 0x4645b245fb8742) (w 0x18166d988388bfb 0xe5a178c2f1198d 0x282a303c9ab1576 0x164c4ba461185ee))) (q (q (w 0x2b244dc82d28c27 0x187621f818a8c2f 0x14c26d8551049d 0x3ad42db85b908a6) (w 0x1df44ea81b51776 0xcaa127c5950df6 0xf5c15683430442 0x2b241cb839904be)) (q (w 0xf5e17b872b0e6e 0x4c2314ce8900ad 0x25740488131875e 0x692047c08f1346) (w 0x18440d4091826e 0xebe52a82ea834b 0x2dca175c2eb1085 0x22ec33d463984f2))))) (q (q (q (q (w 0x2242a546659d8a 0x1ddc55040898932 0x95c14145878b0e 0x152a333c2b10566) (w 0xac296466f8a6e 0x286a015cae7081a 0x15a296c3431c12 0xb6c02b467d8146)) (q (w 0x14cc24e85348d17 0x12442018f6c893b 0x90229ac4950b66 0x18c6c0857d1142) (w 0x67c0d08ac88afb 0x1c9c374873302ca 0x205a0b2ce450e56 0xbdc198419f9ebe))) (q (q (w 0x16ce325832e8343 0x304a167c2cf00ad 0x98c64f86c506b2 0x36e44a884550e7a) (w 0x1a3608d821712ba 0xe7439e830f0ae9 0x234c4ae868d12a2 0x216c08d891f1106)) (q (w 0x85c23e85d8861f 0x1a3648784dd031e 0x1a3e4cc8e551731 0x2f9a34bc22d0f2d) (w 0x63c1d346a18742 0x1aee3dc8f088d6f 0xe9a35bc6b710a1 0x18c0f7884f1cd2)))) (q (q (q (w 0x30241dc46b78d6e 0x281c2c984dd0d06 0x1af67848783150e 0x29820f8c4dd03e1) (w 0x3b92360c0571db2 0x1482361cdd91e36 0x191c77a46c78f16 0x622364ce510a42)) (q (w 0x15a365c0630596 0x75c418435f86be 0xbe61e182f88da7 0x17020bec17d0b81) (w 0x13740c789370316 0x284c2a0853f025a 0x59c461418b811a 0x68609681a082cf))) (q (q (w 0x1af43ea83a110e1 0x7c21e1c5410d06 0x150443385c1825a 0xb1443146d59426) (w 0x1b6e4288867077a 0x20c236fc12d1e45 0x5f2370c1ef1ba2 0x23244238e1d025a)) (q (w 0x1b842408f7c82fb 0x1bf43b9877d0cba 0x1a0c33c87c10f7e 0x20c2240c4dd02fa) (w 0x16642ce80bb0dbe 0x2ec6e78f568177 0x10942e6840b0f2e 0x13740be84810a76)))))) (q (q (q (q (q (w 0x5f6096868c8177 0x34bc30b81ef1061 0x1e0c2ed44818742 0x76441845db83c6) (w 0x199e3338cc68cbb 0xbd2346c64b1185 0x2a5402b42f586e6 0x8dc17886668dc3)) (q (w 0x1b8e1cf86168ccf 0x237c46483a11591 0x1ba60888a948dcf 0x18b41898b690665) (w 0x138c6ab82ad0bee 0xc4e11b82fd05b6 0xcce333837b18a1 0x25d2271c8a90b05))) (q (q (w 0x138a2c1c9290822 0xd0c08544e38286 0x1bd43998c17035e 0x15c000810b92ba) (w 0xe8454a45f78c9e 0x63c00085f70222 0x185a2fbc64f00ae 0x5a445e86eb8742)) (q (w 0x184c46946ed831e 0x17dc0c785830dda 0xe84374810a8b07 0xc4c05a410b831e) (w 0xac41568d9b017a 0x11fc2c440b5846e 0x1df40ed89a31c3a 0x172439b88270df6)))) (q (q (q (w 0x63c46f88c90dce 0x1f8c37e808e817b 0x2ec2408cef09c2 0xd3c0f7886d1062) (w 0x3052047c18f06ba 0xf1c436883101c6 0x2ee0c784250c2e 0x7bc17b82a516c9)) (q (w 0x63c329808f0176 0x76c419408f817a 0x2954071c8110177 0x2f404788b30c22) (w 0x160c2ee85f7031e 0x184c45e408f8006 0x12fc27380ca817b 0xa96337808c8197))) (q (q (w 0x233c48784731171 0x243c2718efe8627 0x138e3b487c088ff 0x12545008ebf0915) (w 0x3d544bd86f70886 0x122e26e818f1346 0x150417b834f15a5 0x101424844e79426)) (q (w 0x24541ce8f76880b 0x1d1c1c481711c1e 0x25c43f8878f0102 0x1fc20284950986) (w 0x21b4092812b0916 0x1b7c79188bd117e 0x13740c781ad09ce 0x16262a086de8b07))))) (q (q (q (q (w 0xe8408586171171 0x233c15c890f0d82 0x42c02b45f7835a 0x19be46f810b9db2) (w 0x136432d800b16ad 0x234c13885bd0fe6 0x14dc0c7810b0002 0x96c065400b8a96)) (q (w 0x34bc05d400b8016 0xf0c08588d31022 0x2c04684dd074e 0x23c2fb866f031e) (w 0x266403f84968017 0x1cdc37d89a312ba 0x2ee0c788c90dce 0x15740a684a50ecd))) (q (q (w 0x184437588cd1022 0x9c62a584130042 0x13740c784810b05 0x120434788b28903) (w 0x63c05d8271011a 0x2e04785f70016 0x36a047c1ff19a1 0xa06dcb3d0986)) (q (w 0x46c408400b8016 0x31dc4b4869a84e3 0x19c433582b50c02 0x2d3434d44818d06) (w 0x1f7c3a3896718ee 0x120431a86b10fc6 0x2612240c6830742 0x2d4c1f085510586)))) (q (q (q (w 0x163c2c888790116 0x38a41ce839b12ea 0xfac2e486171046 0x2c227818f118a) (w 0x20430e408b8c8e 0x1fdc16383e10b52 0x205c344855103ae 0x184430b82c516ca)) (q (w 0x243c45c8ef105ee 0x22c485890510f6 0x36fc005810b031e 0x76c714408b8016) (w 0x23142e486171046 0x2c045810b031e 0x113e005844f0c8e 0x185c3088f5d0d11))) (q (q (w 0x63c227890f1172 0x2932045c08b0216 0x35ec03580a30c5e 0x125e03f897a889f) (w 0x1fc4a887c50ccd 0x63c1e583e10e7a 0x15042a5808c8aa3 0x163e16285838a6e)) (q (w 0x1bfa1ecc4ef07b1 0x1ffc1f087030586 0xe741cd80a300fe 0xfac30b805701de) (w 0x24bc0c781b71286 0x2c2ee88c5111a 0x3be085808b08ea 0x1b7c13a88690315))))))))) (q (q (q (q (q (q (q (q (w 0xbdc494808d09ba 0x42c05d418b9192 0x2cb47a041b78116 0x204092859113c6) (w 0x3c8c1dc8783010a 0x23450989710916 0x21b401084ad0a96 0x17741a78a1b060e)) (q (w 0xb121f5c18f08ea 0x1fc43fd8441054a 0x4b44cf88bc854b 0x44424c808d09ce) (w 0x1fc4a889d512ba 0xf2c1f0873d0e8a 0x6b41f582a5058e 0x30b436942a5831e))) (q (q (w 0x2240468a1309ba 0xf861a78c3f1436 0x1264010811117dd 0xb1445e43eb8a96) (w 0xfac04684e70dbe 0x6dc15280a307c2 0x3bc3248057031e 0x6de085808b035a)) (q (w 0x21a152c23b16c9 0x2cb2043c54b0826 0x25747a0859b024a 0x1cfc4a889e3009a) (w 0x312c04280810e7a 0x20c4046839f1e06 0x21b40f782c7010e 0x11d41a78307116e)))) (q (q (q (w 0x2ee324818f0176 0x842b182f70549 0x166c59642a58a96 0x4944f1804d1e82) (w 0x214040873d0e7e 0xe7c78183cb07ba 0x7bc3f88831058e 0x23479f818f10da)) (q (w 0x11d432480bb054a 0x7946bf4085831e 0x100c26e84050bb2 0x28c19a89a5011a) (w 0x214260864900ae 0x42c04580ef031e 0x14dc24b4085836e 0x1d9a044c54b0112))) (q (q (w 0x226044814d092a 0x1624046854b0826 0xdc45986111022 0x28940c788cd11a6) (w 0x1bd434c80d68117 0x23436f899918d2 0xdc45982f7010e 0x63c4668a250116)) (q (w 0x2c04288df11b6 0x199c02b400b8006 0x22e0f287f6810b 0xcca05dc0af0a5d) (w 0x2a7c40b40d7846e 0xd0c1ae85b51da2 0x150423f808c81df 0x864064414d921e))))) (q (q (q (q (w 0xd0c0778d9f04ce 0x242c11b814d058a 0x1ac02b40c9921e 0x3be24a849680d7) (w 0x15a0a6c297104d 0x16d476841b79e76 0x116401d4297846e 0x5460a8803a854b)) (q (w 0xc1e39287310c0d 0x1ac2199c2c70b51 0x1a341894227844e 0x15043a3808d054a) (w 0x2a3433087e3069e 0x1a0c6fa8057096e 0x2fac2c983a11202 0x2321eec00b066b))) (q (q (w 0x66c07a85711c62 0xabc182825f00ce 0x31dc1a182b51d3e 0x6ba033c3a11826) (w 0x1cc44f18a170632 0x66e1d0873d0e7e 0x14c214845309e9 0x2eec78485b91d96)) (q (w 0x1cc43be89d50fb2 0x66c03386e70e6e 0x164c0c7833700fe 0xe8423a800b035a) (w 0x2c49f864d00ae 0x19e09f85be80a7 0xec22e83c30119 0xd6c10f430588ea)))) (q (q (q (w 0x22fc02882731822 0x1bac5c2819b151a 0x63c2c9833713be 0xc1476c83a10d06) (w 0x14e1ee80530016 0x12c37e82b51d6d 0x12dc5c287e304be 0xc1602b83a10d06)) (q (w 0x6bc39887d9044d 0x220c29682ef170e 0xd6c1ab83430742 0x89e494835d1036) (w 0x13fa18cc3a1170d 0x35ac1c782670972 0xc6415a8e9f110a 0xd7440d822707a2))) (q (q (w 0x1a0c47583dd0686 0x1bac45e83050b32 0x248c326818f00ae 0x194c02989290016) (w 0x9fc3018438844f 0x285c4b386b10d3a 0x1cf439f87410e62 0x16642cb82271826)) (q (w 0x1a0c329818f060a 0x248c32683a11252 0x36a2113c00b00a6 0x14e005822700a6) (w 0x126c0b880810369 0x1b4425981170226 0x1f92089c20b0d7e 0x8ec722411780a2)))))) (q (q (q (q (q (w 0x964225820e844f 0xe3e03f808d0222 0x1cc45aa899d1595 0x28c02f43dd92a2) (w 0x3aec33881eb0086 0xf7439e8c77056a 0x9c25f81ad108e 0x19dc02c858a8087)) (q (w 0x212c1ca86b1043e 0x17e3998a39142e 0x17c39f86f50225 0x77c31a88030582) (w 0x63c18c82b50ce2 0xd0c1aa83590086 0xe8444a89370ca6 0x209c2e488c9097e))) (q (q (w 0x2cac1c7404380ae 0x25440c78c15182e 0x209c0218c130e7a 0x24fc32680531202) (w 0x24c62d40438016 0x1ad43f186fd0de2 0x18ec1fb8ad50b1a 0x312c15a86710c6a)) (q (w 0x211c401817b14a2 0x12fc02181db03ca 0x2c47f89010742 0x2ac41e3404380a6) (w 0xc12049c63500bf 0x14dc56a818f0b1a 0x193440b84bf0902 0x194c1ae88210c96)))) (q (q (q (w 0x10e40c7827e8227 0x259c34e817b8856 0x1d0427c845f0e62 0x304c546805f0e7a) (w 0x1a0c32981130d42 0x3a8c24041138742 0x17c40fc8638860b 0x117c2c68305097e)) (q (w 0x1cfc50b86b10d66 0xe84341865318ee 0x87a0fcc35b06ae 0x24440288273120a) (w 0x37d42f381b5072a 0x2c8430d4273835a 0x16bc6ae81110a26 0x1ac43f186fd12ba))) (q (q (w 0x19cc29b86350c76 0x1a0c2408671060a 0xe3e15a83430742 0x9ce37e86cd04e5) (w 0x2dcc0fd81fd0cf5 0x1ac4359845f04fa 0x133413987c10fc6 0x6b40fc838f097e)) (q (w 0x44c1d086830ca6 0xd6c1ab800b00a6 0xff41ef41f98086 0x133413f81fb05e6) (w 0xc142f383930d3a 0x2b544a8873112ce 0x1cf43a0858d08be 0x2a3402f853709f2))))) (q (q (q (q (w 0x76c0fc86a11826 0x10c34183a10226 0x10e029800b035a 0x1022089c5630119) (w 0x1914410831903ca 0x9c2f7860d0106 0xd0c1a7835d076e 0x7964a78cf91952)) (q (w 0x259c34e865502f5 0x1cf43a0845f0e62 0x304c546805f09f2 0x1a0c1d081e50d42) (w 0x2c02980431952 0x4a40288a8e8087 0x6d41cb8b590d5e 0x1b343be87d90366))) (q (q (w 0x1f043df8a870dfa 0xd4410f40518b26 0x2d6434e805380b2 0x1ccc51c8967072e) (w 0x16920bdc6f50dee 0x10a422341e5923a 0x2d620fcc5b90b6e 0x278c66e839700a6)) (q (w 0x1e3c3c1872d0d9a 0xbdc54d83a9074a 0x10a421c40538b26 0x16e42db845b03f7) (w 0x6cc08881e500a6 0x19ec2f585df02f6 0x136427084db00a2 0x2a6c2c383a50752)))) (q (q (q (w 0x23415288b305ee 0x235443885930786 0x15c322864b0d06 0x237c0c788d90c9a) (w 0xaa029c00b0086 0x23426784ed09d6 0x2fdc33c883309ba 0x1ccc51c87bb142e)) (q (w 0xae46f8683119a 0x137404684a9099d 0x2d842c5417b89b2 0x964221844b02f6) (w 0x6cc0da811100fe 0x237c341802b0dea 0x379c02988d3031e 0xae021800b0a1e))) (q (q (w 0x2eec05c84570871 0x1634210854f0d5e 0x76c56a84711022 0x2fdc34d88330a6e) (w 0x1ccc51c8a1712ce 0x1a0c46686f50dee 0x2ec440841e5897e 0x20cc3bd81db12ce)) (q (w 0x112c0bd8d2f0b16 0x44403f82590886 0x177c0f281b3036a 0x191446f86830056) (w 0x14c469818f11b2 0x10c005850f1bce 0x10e12f8b848057 0xa029c59f00ad))))))) (q (q (q (q (q (q (w 0x1744358402b8056 0x1e0c1e7417b8ba6 0x164c37a89511472 0x7f616d8f6283cb) (w 0x9ce714864514ad 0x54213ec64b1071 0x2d2a0a8c03b015e 0x9fe2c985030eb2)) (q (w 0x10f421a8a8b1dc9 0x1d2c5a48bd50c76 0x30c54542a59e8e 0xb946328b491dca) (w 0x3c3216dc60b1132 0x3aa400842e586ce 0x159420040119d12 0x159463642f38a16))) (q (q (w 0x99e1b8826686af 0xd0c34080931381 0x3b945d580c30742 0x13dc57e40938042) (w 0x15a40a9435b8d56 0x3400b8a2d16b6 0xdc63408a1882a7 0x14ea1c7c38512b9)) (q (w 0x312429843cf83c2 0x205c1bf85691432 0x4440968119011a 0x81404743dd85ee) (w 0x152c2ad882e811f 0x1fe2102cab70bba 0x13747918c2d0cba 0x16c40d680631426)))) (q (q (q (w 0xf862c4894287bf 0x192436f85410315 0x18c04683df07c2 0x208a0c5c4750b62) (w 0x63c4a186110112 0xa4c1f484130a96 0x2d5c26c82748113 0x23a1f0c64908ea)) (q (w 0x10da0a0c1370282 0x152c57689f10146 0xfde37d895c87d7 0x338c11083310e56) (w 0xfac3178e3b1ae6 0xf840888141075a 0x22432480570b42 0x841f485c705ee))) (q (q (w 0x62c2a584130526 0x2262d885dd00c6 0x16c44ae8a7f1651 0x22604480028283) (w 0x15ca0c5c3df0119 0x1b7a1d6c12d05b2 0x16c40d680630daa 0xa420c5c08d0316)) (q (w 0x334c05984c90c42 0x3a0c4da8505001e 0x152c031849916ae 0x164c5a5400f8826) (w 0x50404c85450886 0x6b406d800f0222 0x62c044854b0a6e 0x1294233857e8167))))) (q (q (q (q (w 0x29ec5ab8a2d0a0a 0x4442b941418a96 0x16c405982d90282 0x62c2a580210112) (w 0x1992044c00300c6 0xd243c783a90e5a 0xc042db866100a2 0x21ec48285931ab6)) (q (w 0x2572059c2f7121e 0x193c15c818b9dae 0x17740594291835a 0xa4409181ad0572) (w 0x15c32788b905ee 0xe5a059c08900c6 0x93c0aa87370542 0x13640ec88390b2a))) (q (q (w 0x4a405985370a62 0x205c14881110246 0xbdc2c48611011a 0x21ec45c890f0572) (w 0x18c02b864f120a 0x2f2059c089035a 0x16c403188b9031e 0x25d4242890a817b)) (q (w 0x2240c78ab90b26 0x5f62a0817c849f 0x4dc43e8099075d 0x161c26c853116f2) (w 0x25d4487890b1dfe 0x14dc0be808d0b26 0x6b40c782f7049e 0x205a0bec089017a)))) (q (q (q (w 0x4643be89d509fa 0x93e0c7826507ae 0x14ec53f8be107ad 0xb642d8824f03b2) (w 0xa860b48efe849f 0xf5c088877d007d 0x76429d8a7f04ca 0x23412785370542)) (q (w 0x22405e85b1075a 0xc059817d05b2 0x250c30881728113 0x18c49288c5031e) (w 0x2ce02b86490112 0x16340f38be5101d 0x63c2a58ad5011a 0x18c01088c9117a))) (q (q (w 0x2b243568cd6817b 0x36e437a87330f76 0x4b40c784dd1332 0x5ce04480b3017a) (w 0x206c41e80990121 0x63c494861114aa 0x5cc046800f010e 0x2cc05e81ad01b6)) (q (w 0x203a007c0030112 0x23435b809983ce 0x8446488bd0a96 0x1a5a059c0630782) (w 0x1734205845509f2 0x9d410b8db90846 0x63c26e86df0bb2 0xbdc23a80bd825a)))))) (q (q (q (q (q (w 0x206c0488b5682e7 0x24a413a861109b2 0xfa42e38087031e 0x23420982930b42) (w 0x11d42ee82f702e6 0x224059800f052a 0x4b42b94091835a 0x50438481a482e7)) (q (w 0x63c13281110232 0x2cc0b9808d0826 0x24416c81ad0112 0x9da007c003001e) (w 0x2461f483ef07c6 0x784175838505b9 0x36fc031838705ee 0x20f2059c00f0112))) (q (q (w 0x206c0ec814194aa 0x22f40c789290c22 0x262044c08900c6 0x3a4204cc063074e) (w 0x13643f185310dfa 0x2640468d2f19de 0x23240c781ef1062 0x26604480630042)) (q (w 0x9920b9c3850521 0x5cc02b82d9070a 0x22404c82f7031e 0x3e00180b3001e) (w 0x81429b80ef0ecd 0x152c209855f1b06 0x23140c785c1011a 0x15c3248fa5124a)))) (q (q (q (w 0x278c2ed87f88113 0x164c0468f5703e2 0x8445e818f0a96 0x102a04cc063035a) (w 0x13e4059c4230d2e 0x36e42ec827508aa 0x247c26e86df042e 0x23409685c1031e)) (q (w 0x52077c2f7052a 0x20f416583b5020e 0x268c12a8119111e 0x2c944e8818f1036) (w 0x1fc0578495011e 0x16843b3846d08d2 0x360c10285370ad2 0x152c20981530abe))) (q (q (w 0x6b404c82f701de 0x22455684750bba 0xb72044c00f00c6 0x234421808f825a) (w 0x231411e808703c2 0x18c02b86491f4a 0x1fe204cc089001e 0x13446dc86811d92)) (q (w 0x7bc26e88310b3a 0x2f2057c1ad00c6 0x11d42ee80af05ee 0x15dc0468099052a) (w 0xdc2044c00f0112 0xf7440b805106fe 0xbdc0c781230232 0xb5c251405190f6))))) (q (q (q (q (w 0x3bc02885731876 0xe1c6df859312ea 0x63c760805700c6 0x1ccc0f08bfe80a3) (w 0x176410b86f508fa 0x6b426e812d1332 0x25a04cc2f7031e 0x3abc0f382b306f6)) (q (w 0xcc4364825f0442 0x1ca416b82cb072e 0x1bd437b888f0e66 0x2342b0838f070a) (w 0x63c17b80510132 0x18c1c385dd035a 0x2247608057155a 0x7c445e4051801e))) (q (q (w 0xa7c0c783968113 0x1ca404482f70342 0x257437a86f70e66 0x23428f84e90ff2) (w 0x159a04bc1ad00c6 0x15c04b80999e8e 0x3d1c30582bd0362 0x31d204bc00f00a2)) (q (w 0x46404688170ad2 0x22e417b8291025a 0x15a057c0630c9e 0x25c05780bd857a) (w 0xc00780510c16 0x1462ce8038801f 0x2be421809789ba 0x3be2498bb30fa1)))) (q (q (q (w 0x9fc61d84ad1291 0x7642c988210232 0x5ce0d6864505c6 0x18c1db811907fd) (w 0xe94362844882fb 0x2e42db8823048a 0x1e0c09b83370372 0x2ec2298733142e)) (q (w 0x1bd44a881e500fe 0x9fc5b28c3b1696 0x124421817d0366 0x5cc446892f0b26) (w 0xedc17b8da919f2 0x326c4c6413780c6 0x36e439985cd08aa 0x14e429f8275042e))) (q (q (w 0x2e5436f84dd0dea 0xbdc09b808d025a 0x11d403183b7052a 0x3c0c78da919f2) (w 0x4de007894f0006 0x28e26180a30205 0x78c2dc80491b61 0x21ec40b859303b2)) (q (w 0x3a5a024c613120a 0x1fc0248103092a 0x46437d89d5036a 0x18c17b826507ae) (w 0xc0c7813705b2 0x18c00781668093 0x28c42848c7e82e7 0xb641bb86a90a62)))))))) (q (q (q (q (q (q (w 0x4c20bec0630042 0x7404080e10aaa 0x13640da858716be 0x44428c853103ca) (w 0xd1c328401d8b26 0x21b400e40e18cc2 0x4440be88c90042 0x19dc1cb401d80c6)) (q (w 0x1ccc50b8059088e 0x129c37a84db131a 0x6cc6dc8b4b0956 0x1fc400e85930a06) (w 0x194c0b984750146 0x22fc365813705b2 0x3c031818f0092 0x1040128818803b))) (q (q (w 0xc846ef81771172 0xb6455783bf0b46 0x1fc451881d91062 0x1fe40318bc103c6) (w 0x2240d680630222 0x4dc010801d011a 0x18c00780490d96 0xb8a00ec003031e)) (q (w 0x6b4326882103b2 0x7402b811905ee 0xbdc0c7818b001e 0x96001801d00ae) (w 0x15c020c64d1185 0x18c007801d004a 0xe6408081a2803b 0xd445bf834907da)))) (q (q (q (w 0x15f466e86dd1252 0x13bc2ae8729087e 0x1fec25287350102 0x8840518103072e) (w 0xac45f5883d04be 0x206c03f81d9055e 0x4a408c81b5011a 0x1bbc37d812d0246)) (q (w 0x3c16c83d704ca 0xbdc441891f11d6 0x4dc00e8063117a 0x74491863f031e) (w 0xe1400ec003001e 0x960078063076e 0x32a2024c1e70039 0xf3c00e41019416))) (q (q (w 0x43434885f28247 0xb446c183e70ac2 0x18409182650202 0x9402482f7003a) (w 0x2632030c00f0d96 0x115402c84f90846 0x36e42ec83971226 0x137439987bb042e)) (q (w 0xf3c0d986f50dbe 0x7417b8061011a 0x18c1db802508ea 0x96007894f001e) (w 0x208c12185ed00dd 0x9400140598c8a 0xdf2012c00f19f2 0x18c16c8ebb084e))))) (q (q (q (q (w 0x1be31f8061897e 0x3aec710804306f9 0xb64365817d0756 0x20c42c6864d00ae) (w 0x48c0f0852b1186 0x6b408887f90476 0x96c0f3800f00c6 0x10e00e802508ea)) (q (w 0xe641a1829f1b99 0x2b2411383970662 0x2fdc418410185ee 0x1ca4080806303c2) (w 0x1bdc3998a39142e 0x79c02181b30dea 0x10e0128123003a 0x336c16f874904dd))) (q (q (w 0x18ec22580610ce2 0x7425f800f0086 0x2102012c003004a 0x784164864b05ba) (w 0x740d683850092 0xbdc012800f00c6 0x94007806302ce 0x4b4089400f8006)) (q (w 0x21d477b401d8476 0x3acc4314025825e 0xa040fd40438fd6 0x16dc2dc8c6108c2) (w 0x1bbc4ea87d9034e 0xe439b873109b6 0x210476685810f5e 0x307c04640498b26)))) (q (q (q (w 0x4062a08dd480c3 0xfa086c6d7137d 0x5ac180403f82f2 0x2ada089c90f1dfe) (w 0xfc41f78b3d178e 0x12140ec83028247 0x35da094c867075e 0x2c940d580e901da)) (q (w 0x1d9c236831708a2 0x104c2af8a7d0896 0x36844c084d30a96 0x216c03181d903ba) (w 0x1914430864900ae 0x25842af40e990c6 0x13744ea808d0086 0x20a43d780390e6e))) (q (q (w 0x164c0948aad01d2 0x1924322805710c2 0x3c42d886305ee 0x14dc2a589568087) (w 0x1e3c3668bf681d3 0x1e1450b878313c6 0xbac074821101db 0x278c5f141298c8a)) (q (w 0x2346c682110f06 0x4a617585930252 0xbac0948a551285 0x4be6c182048253) (w 0x25fc42080ed0b71 0x61434940ed8b26 0x20ac1dc41318b26 0x1e0c4f18be3026f)))))) (q (q (w 0x4bc04681310422 0x15c05882f701da 0x164c23a86490c8a 0x1b42a9898c81db) (w 0x3bcc61b8c6108c2 0x1df44ea87d9034e 0x136c39b87310dde 0xeac01c81870f5e)) (w 0x8f441187ff1086 0x164c09480ed125e 0x7440e6847500c6 0x36c043038e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,1085494517682487497),(5,136354945564703),(7,1581087),(8,824257699600539790),(10,98967590600851),(12,657604719695413264),(14,1013429216861216791),(16,14564114486),(17,1121523315909451977),(18,7504776310390972075682251938086922),(19,12282355847),(20,9187564043224032452788),(21,16644571167),(23,100617260679225),(25,69823399047483876339875895),(26,1035927981598695563),(27,12281847872),(28,50583038214173),(29,1035928528602734689),(30,4685796232327512740683547532599351),(31,12766119794734424834140),(32,126456051449903),(33,594278926340706802142303641655),(34,788217356501565579),(35,72539792432453600099622943),(36,69518990529967711570370610),(37,33853317442879546594779162),(38,1032469800935820602503933935633),(39,131952066846832),(40,5503336477),(41,968387729405567022),(42,172627352502283),(43,1425454),(44,846844687477342010843352195127),(45,131955221004312),(47,522476934765445176),(48,972892978904506454),(49,1581239),(50,932345738851180590),(51,100615582703662),(53,9150666051479267631150),(54,594278926340706802139417813047),(55,8892366595151250333799),(56,14020966784803711713345),(57,1085481864372166685),(58,1035915336006549520),(59,770195809891303502),(60,123708951339150),(65,1080987615492989040),(66,1040432129304018990),(67,1040455223410811074),(68,67706561031223853587882006),(69,1013423176124317712),(70,1753174),(71,391843407506694173),(72,136355549864131),(73,75264524642085775354634294),(74,8854955130914746064927),(75,63227757477917),(76,1121528813870309583),(77,936862535235526815),(78,7896138809285666750528),(81,8892262988718240293009),(87,8855139780151890075698),(89,30831298194893082880213063),(90,596756922002518851205129814150),(91,544748932320243194737175191692),(92,1711540487900733466),(93,8855369496720516964464),(94,1121528813870129198),(95,433321934195562145398640836634),(96,968387732291444871),(97,9187564043225642967215),(99,126457662865432),(100,337599989511191211611562794677960989851713),(101,8892371098751414689986),(102,72846045561347634380341390),(103,69823399115038421580767366),(104,136903090692231),(106,1080987616298270744),(107,69823066965558152855208080),(108,777520042916281053504187334711),(109,1085481322737418398),(110,767611684168065468537604784168),(112,4888538612230185971644047930654808),(113,1013415473569824792),(114,1072090532096639916700783181866),(115,2028471242300489109506482273075206),(116,74961665925839760250421337),(117,130872714015390714659536951),(119,69520872489714885332385934),(120,63226281132061),(121,116561924391106),(124,72541305079004284171444279),(125,72846525437937515333279914),(126,131957033328807),(127,15385107005270667796505),(128,544998783340699677),(129,72845455409661261185933454),(131,66497856869814173953056908),(133,127005874462751),(134,118210453299335),(135,4462655056206179551408873255616652),(137,9150512885652569833527),(139,30225064172451068555624463),(145,1080987069764362399),(151,1121523315238363278),(152,529885490529435893891777355826),(153,53331683188792),(155,3164340655209883706501891676028956),(156,788217356300263559),(160,8264843973091920707639),(164,574471885158684338592804446295),(166,1117016410699300888),(168,69521167660138612577476705),(169,1121514517802959006),(170,414376247775412238),(172,14362787926),(173,284754017539537353484489932825),(176,106691393344185864926019613),(177,13872496542212923252761),(178,284754319807822692145640448022),(179,126457663111222),(180,6510207007),(182,8302003222551797006486),(183,4464634536726974890009),(184,1823976541990764550),(189,25502195772),(192,1121528814205788361),(194,517964540521365533),(196,1035927981665935533),(198,1121523313090658473),(200,222653386547206),(205,11843327662611168239647),(206,777520040665260330118545809455),(207,1013423171090743320),(212,569520428044771573778397487238),(215,172627688046623),(216,9187564043226247192770),(219,1040455772025577518),(221,1080990368567386267),(223,85222285762590),(244,1841990940500246534),(247,123707273224246),(248,517967289300279318),(250,932332544577421451),(252,940940819609164179531681726548),(253,33853944740284237334806572),(254,1085497266461335697),(255,873790146729820294),(256,107213860454534),(257,873796743799586950),(260,8855256894083166822423),(261,14905419600110310195234),(262,5030631862747612108302154076405898),(263,8302003220902328230038),(266,129665558979611727667847223),(267,45084943048726),(269,968386083359498375),(270,1013396787844857884),(271,30225064158939170161885194),(273,63144820418472488046740654187360632838),(276,1013431425616298014),(277,8265109706363072757856),(278,1824012830304206920),(279,1040427732532715665),(280,554661820739554943554306932761),(284,1040427732599824519),(287,1035923583082487942),(288,1035927981128999046),(289,11437526309087280939033),(292,72543814282080513524891737),(293,136903627563161),(294,1085479123579953294),(296,1121496924475826326),(297,109962371203209),(300,1085491219147604110),(301,132506252238926),(302,128102769434758),(305,1837523629186318408),(307,136901480013993),(309,1013416031244697630),(312,7084234319280879165463),(313,8855473088858465771581),(314,34760233245097089598603295),(317,386577386038335467288713041540026365878298),(318,113260167487516),(319,932323194701078550),(321,98967926169768),(322,8855301933380122976286),(323,75264118786712700272099528),(324,105565801316529),(327,9187514500331140137155),(331,69822624248208382640603270),(334,788217355561451536),(337,1769969634775760968),(338,5050916748231932681333506586443920),(339,4243043901718992756758),(340,8486475169637634523336),(341,1396198901304148006),(350,1121528813870129327),(351,1080969473349263407),(354,4464621025927824416824),(358,4280162586890881720349),(359,132503030833198),(361,1441218405574606903),(362,96722920871103714099167262),(365,616566985868164851538708660368),(370,1121514516997644435),(371,39879111664373728429390281215785910278),(372,1085491219483205826),(373,1117024659453141020),(376,1040432131384664214),(377,9187564043225978822850),(378,9187518980838338584729),(380,777461104978174313282885001262),(382,132502896615590),(383,517967287823884302),(385,9150296712870456139806),(386,72846082657520852426186817),(387,1022591368193752535319313793050),(388,9150670557827942711495),(389,1049437680969285774),(390,9150296712868308394014),(391,4543735167949171802489102759690265),(392,932332544376094855),(393,11807033213144284971086),(394,8523364149784896331926),(395,932341339932188702),(396,828762941112582175),(397,136904768463029),(398,7932816104309470052406),(401,1049463519492432011),(402,3579082725450198679581),(404,173179591688272),(406,4243192537549193535526),(407,8486511197880870289497),(409,4169401060404111015953),(410,74961887327300494340022337),(411,517967287488339982),(412,824254950284402785),(413,4243043903918016167962),(415,55314997863460324112515214),(427,136905372655817),(429,616566985831226327944771764408),(431,1121528812326428718),(432,114363102060679),(433,172634801668146),(434,74961665822228929126744144),(436,9150666047630171045977),(437,1085468127255675049),(438,1589833896286675014),(442,12766263914870369878098),(443,9187347845152077373612),(446,8597218666330316988586),(448,9187406391946964574286),(449,8006751720835441393832),(451,131955221250102),(452,1751918947952836614),(454,36573585072016539659739153),(465,62569364446896191171780767),(471,9150287688629979324471),(472,1117016414861123641),(473,75264524664630714949877933),(475,131956831862838),(476,284757040223120366120475410466),(477,4464634540573453680695),(478,9150449851754554531870),(481,7084094723087808520270),(482,2398346976349565354026),(488,1035945575932354699),(489,136349911810075),(491,129362183934707522983092250),(492,1040445327000789077),(493,203965917266000),(499,75264635363109005894017224),(501,594281042588175009541328027823),(505,1121520016837673154),(506,8855139778501616009298),(507,28789956630),(508,8265105228602035347534),(515,74961887327300491655520345),(516,1035907086716248113),(517,23757373539),(520,136354475212893),(523,1080969475833340048),(524,9187564043226314358990),(525,963883583378350214),(526,1035941177416278150),(527,1121530462734835865),(530,12886179901),(534,1558308698827497498),(535,15201558405521123016769),(536,4381451119322888106712990990180378),(537,12987435655186334097496),(538,616566985868155845438965407888),(540,4132561611054912176172),(541,508960086287327246),(542,1121515618656944322),(544,4464621025927757307959),(546,4237277715955412646778460527673687015415996450),(551,614090803558134679882155024529),(556,118209782341767),(558,118211393020039),(561,113813212414094),(562,131956831666206),(565,1121515617918664857),(567,9187564043776003088578),(568,8302007725051442905245),(569,175929981149239),(571,15052993577442018517068),(572,131954280759343),(573,9187491977934554128578),(576,8892267458778668662849),(577,15054128486197920202831),(582,968387731083485319),(583,968387730009669767),(590,968387732626915470),(591,8892344074404938547394),(593,1080987069696835665),(594,1085484072456282306),(599,98967590625448),(600,9187564043225039036569),(603,1711434386572542012),(604,100617461899411),(605,8892204440823505682574),(606,8523364149783822516363),(611,508960090381320241),(613,8302003220902327795859),(618,1008923428546789520),(623,864776896872423488),(625,203963769520176),(632,96722588838731328396992572),(633,1121530463808970977),(635,9187564034978970435768),(637,114363102126219),(640,8744711567872341065870),(645,9187564043225978699970),(647,131956831944768),(650,101709187899406),(651,1085466478256726191),(655,9187564033879190380738),(656,9187564043223227007144),(658,8302025743848804311234),(659,8523364149783822516369),(660,3935240602664227160002476675055754),(666,34396654777853945666835581590259032086),(669,10469236763),(677,127008090284239),(680,69822218379241485211402271),(684,1080977170065604742),(687,9187518998432672481474),(693,9150553421901131235448),(694,75264118786712700137881800),(695,1008927826995937430),(696,4243165515951697641498),(698,32988167659542),(699,1121523315909517519),(701,819754099772031030),(702,9187514495383337705639),(704,126454307012635),(705,1040445321497026649),(706,74960558977053760920043654),(711,69823103579789034422542392),(720,113812742463627),(723,114860940812506439587954753),(725,8855328947281171587153),(726,7600882812768327278739),(729,8486511197880870182991),(735,100615381377070),(737,1040432131183132718),(740,517949694966751257),(741,1884387),(743,6825588074235742601238),(746,131954281734208),(747,9150666050929377599622),(748,3210102802481504575514),(752,111829918476949987696984103),(753,9187564043223428407471),(759,1080990368299081867),(761,9187559539076260069576),(764,1040432681274490926),(765,7600923302829278863391),(766,2066283061724846440473),(770,131955221037084),(772,13282160193960348811304),(774,1080990364205138054),(778,571990867219176207610987880582),(779,4464630015533013983258),(780,59379802447920),(788,95117487751214),(800,75264524556531677361733805),(801,131957301805228),(808,4464634536726975152184),(813,132505043869835),(816,4464630033127347781692),(818,33800682143498843958449921802457903283449052364834),(830,113809185431598),(836,927847086824210493),(837,132503030603822),(842,16443408564),(848,544998782736539704),(860,8486466158039661658246),(861,53332220059704),(862,36574249231377033937403938),(864,113262583988255),(865,5050916748231932676825507436077208),(866,15089887040847405711394),(867,75264524642084675843883178),(868,9187518993483057954984),(869,126456790638765),(870,3547451),(871,486439342794424380),(876,3481873),(877,614090802119094960405026111518),(879,517962341498150943),(880,69822218266651494795558938),(881,4464630015532678225946),(882,7637740263871517638790),(883,94909827289600142219304986),(885,544998781192953882),(887,3514653),(898,1765472633426133038),(901,10884029392041627942946),(911,126456722620463),(913,3187043),(914,3383607),(918,3547447),(920,3383611),(921,3416379),(931,3547457),(933,1121528813870252205),(934,3219811),(947,114363102503110),(948,238048629981232),(949,711649014735487006),(951,4243165516503265656902),(952,4243188036700492980246),(953,3514711),(958,3514715),(960,1035908187906162790),(968,1080944184179867760),(970,1116972981198831736),(973,111834013960417611940257874),(978,517967289367846991),(981,1540350377290555462),(982,1121528812326723753),(983,21072592925),(995,797203662216110109),(998,116010826260627),(1000,8486322025257252274310),(1002,63778184691772),(1003,960756330244685100812065013794),(1005,8486150848332190588975),(1006,4464634546622243987481),(1015,21476286529),(1018,7248363549),(1020,963870386419859479),(1033,15791237168294919634970),(1051,1080944184179867695),(1081,864771402066083904),(1086,927821796849270862),(1090,1008886590141939808),(1091,107214665932886),(1097,10470252679),(1105,96768164479022),(1106,136903359135890),(1108,116010759012502),(1110,9150296712869919252510),(1112,554655172496268449266531500182),(1138,1013423176526970904),(1152,136354878570616),(1162,1441218405574451217),(1187,74961333740315296645193758),(1192,3383583),(1195,9150621011629736509529),(1197,9150666047626010296409),(1200,113813212225681),(1203,3449209),(1206,16108011567),(1208,1585333595798167632),(1209,4464634536726706651192),(1210,436899746691670042),(1214,2892091),(1217,3579082729848245289008),(1227,113813010628679),(1228,157236001693727),(1231,1585329197751664657),(1232,126454440779806),(1233,19193389070),(1236,968374535870169230),(1237,11437526296992653131814),(1239,175926222979120),(1248,1121528814205984944),(1250,1044962122311065775),(1251,1121523864993988761),(1253,522470889263595580),(1255,6715330993791345016878),(1258,3514721),(1259,2892097),(1263,522470887451492400),(1264,544998781192896541),(1265,3383643),(1266,941330943712100383),(1269,1116998273120706712),(1272,1040449725382910154),(1273,67705712620638843091812430),(1274,8264857495984155508782),(1276,4464634531777360658488),(1279,71335109796399563205386286),(1283,3383639),(1291,3416445),(1292,1121530462063755417),(1294,932341891634380959),(1296,131955221053470),(1297,118211795427475),(1299,131955221332032),(1301,788217356300238987),(1302,14430003350),(1303,932341340804694166),(1304,1085473625686343855),(1309,4243165516503265288214),(1310,968389381894430863),(1313,1085494517078286505),(1314,9187564043217656315969),(1317,1035945575462789254),(1318,1040432130981970062),(1319,8707854109072032374924),(1321,126457662914590),(1322,66528171450397),(1323,1035913683047817277),(1325,105558955417664),(1326,136905372475561),(1327,113262583087151),(1329,15503745190),(1333,1085495067303862445),(1334,972895731307700371),(1335,96218408804491),(1342,72543814295617704243101838),(1343,15033663581),(1347,3383667),(1348,3039553),(1350,522468138672422968),(1353,1121523862846480534),(1358,1116979576859156510),(1360,1666398390298755122),(1363,1116976274834137143),(1366,136904701386921),(1367,1085473625417785500),(1369,517949695034056726),(1371,13893132430),(1372,136355549659256),(1374,7084369466306188484638),(1377,5050877131127955068161976721178768),(1380,1414193508939915290),(1382,194067829243946),(1383,16711819465),(1386,1085491220020134095),(1388,1040455769877454919),(1390,1080943079768596527),(1392,1116998272919207993),(1393,932336942758183047),(1397,8486326530506415587462),(1398,1040449725315760270),(1403,936862535503962271),(1408,111612242813070),(1414,8486497688185728516296),(1415,105563787337792),(1418,7932964726946336424000),(1419,932356186829086879),(1421,226506643832892),(1423,136904768684244),(1435,53332220059696),(1436,127007620407462),(1439,1121520016703504534),(1440,175926222979101),(1443,74961665925842512922214550),(1451,1040449725517127830),(1455,436899747296067610),(1457,972895730904850567),(1458,2066283061724846440470),(1459,4243147501551241863182),(1460,1085494518957400233),(1463,59379802447928),(1464,114860940456681936851271740),(1466,66498779238543056822231180),(1474,522468138336731162),(1476,75264192533143952200892568),(1486,1085458779393343534),(1488,5050916748232006472816148891484312),(1490,1121523315305160857),(1491,932341891298746414),(1492,1121523315976560841),(1495,69521130771167260603596875),(1499,172633727926314),(1500,123155772080155),(1503,1441218405574606873),(1505,1558308698827866143),(1508,4464580488581832212536),(1509,8486470661086043586694),(1514,1121528814205984976),(1518,1540294300385599558),(1519,517964540521209878),(1525,126458871267424),(1526,1121530462130856089),(1529,208914994659357),(1530,932345739991900206),(1531,1711558094985519133),(1532,1035951616198672408),(1534,190221686292509),(1541,106394622747099001271402576),(1542,4243188036700492980303),(1543,136903694680181),(1545,21475369016),(1546,35737886253070),(1547,35737886253078),(1551,972895731106177177),(1557,29059588161),(1558,53332220198941),(1560,113261911916591),(1566,7637780809464249835658),(1569,1080950779504238639),(1570,74960116147105199498666038),(1571,127008090284233),(1575,8560329705972183711912),(1576,100616455241874),(1578,127005875232903),(1579,1121523315238314134),(1580,53331683188784),(1582,1035914782559445039),(1590,136905372664009),(1592,1445719259778662482),(1595,21475369008),(1598,1121528812863414441),(1601,7084346957107501006992),(1605,1414215502863499319),(1606,117269494144196338226946082),(1608,131956428505135),(1610,972895731307503763),(1614,1121515068766748853),(1615,175926222954521),(1616,1121528813870096557),(1620,136355549855864),(1621,1414190210404991021),(1623,75264524651106718908276895),(1625,8264825944946160115767),(1626,126458870366255),(1633,8486470663288824971407),(1634,8486470663288824971398),(1636,7158124910807975280774),(1637,113812541137055),(1639,544998783340707905),(1641,69823804979453883109982342),(1642,8486326528305781686406),(1643,1666395641519726647),(1645,129757808771242),(1646,1396179110161997862),(1651,1445686270402904102),(1652,927828944681025564),(1657,614085967264501865862002835606),(1658,175926222905361),(1659,1008923974476701785),(1660,16108011726),(1661,7158165463547197513866),(1662,1008893737973841936),(1666,932341341542989959),(1667,9187523502574337007676),(1682,4243188036700492980250),(1683,810742502202261534),(1686,7158151948349799022735),(1687,66528171671581),(1688,66528171712541),(1689,968389381022015641),(1693,96218878623886),(1697,72543186845076880935141488),(1698,9150287705671201398812),(1701,7932924197847889428614),(1705,8264843973091920707671),(1708,9150233644883486842959),(1709,136353267228750),(1710,14832705692),(1724,1121523315976298665),(1729,136903627759817),(1730,1117015863091470423),(1731,576949579437753854169768378502),(1734,1117015867252736089),(1738,968387730009702535),(1744,7121294485151041167390),(1747,522468138672390173),(1748,131956832206944),(1750,517967289367846941),(1751,128106460790951),(1753,131951864963100),(1755,190221686292511),(1756,50583038058518),(1757,569517707998561919610821795994),(1759,131956429406304),(1762,21476352065),(1765,1013415479945461788),(1770,544998783340707869),(1772,1121530463808970936),(1778,126456722743360),(1779,126457663193152),(1783,1035945575932084363),(1786,15436726319),(1790,62266173752288553118916752),(1795,62871780364736984255660168),(1800,124806650757288),(1805,131949516464240),(1808,1116992770998689846),(1809,9150548930945954291766),(1810,136355548954671),(1812,1080969474155085885),(1813,12618117945200002408470),(1822,136904768422068),(1825,8523364137141049614495),(1826,1396179110161997846),(1829,131951998918686),(1839,7084234324780115484736),(1842,1008905284121591904),(1843,157233854013465),(1844,10604478491),(1845,132504104607790),(1854,11585897383967259476012),(1857,1040449725315334290),(1859,66528171409437),(1868,932341891634380939),(1875,96768432914478),(1877,1121530462130839705),(1886,1121528813869342785),(1888,16107814959),(1893,208914994700348),(1897,8265136755452319170704),(1900,4362461215),(1901,113260167282715),(1902,8486322025807343861928),(1906,1121528813870317752),(1909,127006680727726),(1911,113643491624268673533354039),(1915,1666395090623062071),(1919,9150512885652569923662),(1920,1121528813870407856),(1922,1116978477548707933),(1924,23623114840),(1925,12987624833859011608673),(1936,1121528813869990061),(1937,517962341497954326),(1947,74961887183172657987985472),(1952,1558308698827866138),(1955,136905372786883),(1956,7084369463005371957271),(1957,4243021383720855978010),(1959,1012665177679242374300435759121),(1972,4243188033951176531990),(1986,93469629595694),(1991,123159127523375),(1997,123155906273310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400130 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192404689f5025d 0xe449484dd1b52 0x20f417b8a7f14aa 0x10c0e3806d124a) (w 0x48c42a404388ea 0x15a021c00f0086 0x3c510406d95ee 0x1ebc41c40ed8086)) (q (w 0x48c32380f88247 0x164c2dc878f0d9a 0x74425181c705ee 0x10c6df804301da) (w 0x3e6c07040438006 0x3864338a9d0606 0xddc5188a5d1b41 0x10c16c81d901c2))) (q (q (w 0x218432680570d96 0x295441440e1801e 0x27543ec8b7081db 0x97c1c887370e62) (w 0x219c1bf8aaf1dba 0x7b42d183ab01da 0x28c17b80e11052 0x10c529805705b2)) (q (w 0x18c00788610c9a 0x3e6c32840e18006 0x219c54e830306a6 0xee2094c80710ca) (w 0x164c046816b8a86 0x15c32788570132 0x7644038129057a 0x21942ee88490086)))) (q (q (q (w 0x219a094c00f01c2 0x3c094886501da 0x2640c2808c82e7 0xaf402b864f10ae) (w 0x4a441485a302e6 0x3c070886505ee 0x125419440e18086 0x2c412f81030722)) (q (w 0xeac02b82d9143a 0x351417b864d0b46 0x734021806312ae 0x51c5174103838e) (w 0x28741eb807702f2 0x193402b82d9006a 0x194c03189d50092 0x3c24060847505ee))) (q (q (w 0x3bdc2f48bdc80ef 0x1e0c3df8a070092 0x3062c985b7042a 0x194c0818077011a) (w 0x7340e382f70086 0x9f4420407781c2 0x24042038dd50207 0x3840e381cd00ee)) (q (w 0x2fdc40240778006 0x5ce13c84388253 0x332098c1310119 0x61602b817d8162) (w 0x5f402b864d0091 0x71c0e686530afa 0x10c29b82f70262 0x1dc07081c7039a))))) (q (q (q (q (w 0x193417b80488263 0x434120817d00ae 0x10c329806314ba 0x1dc07081c7039a) (w 0x23417b80c08317 0x10c32981310316 0x30607081c7039a 0x136441c85371859)) (q (w 0x6f4661864b0a66 0x15c17b80cd0092 0x43420e82411bea 0x194c031835714ba) (w 0x3840e381cd0086 0xfe2066c0c100ee 0x275421981318b66 0x3b7412f83910e6e))) (q (q (w 0xddc5188aaf0732 0x15c17b82d90d96 0x18c06080cd1bea 0x71c0e881cd0086) (w 0x1de001807701c2 0x28f2060c2d9019d 0x18ac33f8aed09b2 0x2a1c0608cd30b8e)) (q (w 0x4342c985b70f06 0x734031841301d2 0x4da060c0030bba 0x3040468d8d1b5a) (w 0xc2ee81cd05ee 0x71c03b859308ea 0x1482060c04301c2 0x27041ea82df0d86)))) (q (q (q (w 0x313c315861f000a 0x182c15e8aad0132 0x1dc0e680630182 0x4a2002c0e10086) (w 0xb641eb83d302c6 0x278c50b896700ae 0x1e1c4ea864f0d9a 0x44c3c787830f0a)) (q (w 0x71c0e881cd1e16 0x3840218003000a 0x285c5f988388183 0x37643c2864f0d02) (w 0x270424a83d50b72 0x313c2c9861f17aa 0x182c15e8aad00ae 0x71c03b80050182))) (q (q (w 0x16021806301c2 0x363203bc2d91439 0x50400140c181d2 0x224c57140cd9252) (w 0x5f41bb8aaf0482 0x193402b82d90d96 0x248c0e68063019a 0x336007885b038e)) (q (w 0x1a0c66e85e10d39 0x2faa067c00305ee 0x295449440cd819a 0x26448140e18006) (w 0xe426e864f011a 0x38415e805714fe 0x20f4066800305ee 0x10c002885b038e)))))) (q (q (q (q (q (w 0x75442a4005801e 0x3c03788608073 0x10e0ea800f14a6 0x1443281e101d9) (w 0x9b402b406f90ce 0x3861348056819b 0x15a074c23500ad 0xab402b40ab8156)) (q (w 0x43611b805681db 0x15a052c0a500ad 0x2a402b409f813e 0x2c605880568153) (w 0x15a089c295047d 0x2c5c02b412994d6 0x5065378056826f 0x15a0b1ca4300ad))) (q (q (w 0x1f4402b417d92c2 0x68614a8cd48317 0x15a0d1c29515d5 0x332402b41a5891a) (w 0x6d66658056834f 0x15a0dccd3b00ad 0x28bc02b41d9862e 0x78e61e805683bb)) (q (w 0x15a04dc09b00ad 0x381c02b41e59a5a 0x7b6526805683cf 0x15a102cd8700ad) (w 0x390c02b4211938a 0x8d66828056844f 0x15a11bc36b00ad 0x2c0402b423b8bde)))) (q (q (q (w 0x8fe5158056847b 0x15a120c3d100ad 0x35e402b42459162 0x95614a8c82849f) (w 0x15a132c4bb00ad 0x32bc02b426986fa 0x9be74c805684db 0x15a09cc13900ad)) (q (w 0x1e6c02b42778c2a 0xa0628b805684fb 0x15a148c52900ad 0xe8c02b40fb81f6) (w 0x3ae07580568527 0x15a150c2fd00ad 0xc2c02b42ad8672 0x9361268056855f))) (q (q (w 0x15a06cc0d900ad 0x30c02b40bf817e 0xac618a80568187 0x15a01ec03d00ad) (w 0x168402b422f845e 0xae619180568567 0x15a019c03300ad 0x8e402b4035806a)) (q (w 0xaf637280568473 0x15a022c04500ad 0xa542d641898312 0xb2e21a80568593) (w 0x15a168c5e300ad 0xcfc02b42d785ea 0xb7614a86c085b3 0x15a16fc2f100ad))))) (q (q (q (q (w 0x1b1c02b4027804e 0xa7614e805685c7 0x3baa06dc29501b5 0x28c02b4295852a) (w 0x35e06b80568147 0x15a05dc0bb00ad 0x99c02b40118022 0x1de03b805684cf)) (q (w 0x15a05ac0b500ad 0xa5c02b42f19bfa 0xbd61f58056852f 0x15a077c0ef00ad) (w 0x32402b42fd889e 0x5460a880568193 0x15a180c45900ad 0x7f402b40938126))) (q (q (w 0xc1e183805683fb 0x80202bc55100ad 0x335a100c00d0026 0x29c6f7430b953a) (w 0x171c77b8002862b 0x189c6d7866c862f 0x1dc735824d0926 0xedc32689cf030a)) (q (w 0x7340e380631186 0x5ac0ac407788ea 0x1dc2ee80030a96 0x203c43684750042) (w 0x20c445e8595039a 0x18c007884f038e 0x2fdc0014077800a 0x1e1436689e3142e)))) (q (q (q (w 0x12842dc878f0f06 0x22f42ca80771172 0x7443f881c71062 0x18c002800f109e) (w 0x150c2a58158800b 0x14441440778a6e 0x7840ac84dd02d7 0x191417b8861010e)) (q (w 0x18c43180031442 0x140ea8005001e 0x754007806e830b 0x75442b406f800a) (w 0x10c05e81b10c9e 0x14007818500de 0x9ac002800f0072 0x16031800f000a))) (q (q (w 0x2a32007c1910415 0x214454e83a11f36 0xac01cc327077a 0x562021c003000a) (w 0x4e43928a0700b2 0xf1c0bc873d1b2a 0x1661a783270c2e 0x7142d5895b0b75)) (q (w 0xad445180310386 0xc639e87830796 0x39140c9822505cd 0xc439283071356) (w 0x6c02c8273073a 0x14322804f0c1a 0x2c46d482f7069e 0x9cc30b401b92da))))))) (q (q (q (q (q (q (w 0x4f40ee81c302f2 0x1104162815912ae 0x36a401a801b1276 0x10c193800512da) (w 0x70c553401b869e 0x166002850e8063 0x32a467c80030036 0x2044570816e8037)) (q (w 0x1a0c52a88330386 0x10c0018593064e 0x2b82031c00511a6 0x1a0c765406f8386) (w 0xe8439f8a170006 0x1d205ec06308e6 0x97c5db40758942 0x694115818b03ba))) (q (q (w 0x2ee40268cfc827b 0x5be0e1883d14fe 0x33dc12185e51791 0x4f40ac816f1036) (w 0x1934325803513ea 0x1cfc392873117d6 0x248c23983a10e7a 0xc9c031834f017a)) (q (w 0x5e437340638086 0x240439881dd0006 0x237c1d083c70e7a 0x16e205ec0350ad6) (w 0x1cdc37789d504f6 0x211c78286e70676 0x24040ee81c302f2 0xe8449b88950006)))) (q (q (q (w 0x2f455380350ad6 0xc9c021892902b2 0x4f6002806311be 0x70c0bc8f05017d) (w 0x4f448080b103ba 0x5642b580bd154e 0x237c49480350742 0x14193804300c6)) (q (w 0x10e41e980b8817b 0x14e46c2845b0386 0x4cc78486b50852 0x1cc450b89d50822) (w 0xf1c39e873f0e8a 0x11da05cc3a11252 0x1cfc2538c771e9e 0xf4c0b0804d0b72))) (q (q (w 0x211c78281cb1006 0x2254494864b0386 0x4f61d0893f126e 0x70c78283d3017d) (w 0xd1409e89010162 0x2f405c8aa70696 0x24a400d86530086 0x1403188df0742)) (q (w 0x6e031893f0c9a 0x1c945438967019d 0x2184239873d0e82 0x1401583bd10a2) (w 0x9e410f4043864e 0x16042ce804c80c7 0x74c06787fd1082 0x1d043928a8712ce))))) (q (q (q (q (w 0xe84169873d0e7e 0x33e41a784750392 0x136002896d0a1e 0x20cc3fa86350611) (w 0x96404d81c90886 0x146f384bf0162 0x3fc12380628173 0x1541c8805f0776)) (q (w 0xd3c17b868319ba 0x5ec39e87310e4a 0xc169873f142e 0xd3c06788411042) (w 0x259c39e8a870e4a 0xe840e782d30e82 0x10c02680b90392 0x1604375404d8036))) (q (q (w 0xc002864d11b2 0x10c00d804d0392 0x211a026cca90087 0x1b40e4844300e6) (w 0x6c46f8901097e 0x10c002802b10ce 0x10c49f864d009a 0x10e2c0833a8037)) (q (w 0x164c026c4c70675 0x1428783a1031e 0x36a42878465012a 0x195c62c4063800a) (w 0x164c2638619012b 0x322c0ee40b98742 0x2acc39e81110e62 0x4e205ec3a11826)))) (q (q (q (w 0xd3441181c30332 0x2e4027860d017a 0xd46d4850f19f2 0x25b4193800500c6) (w 0x1bd439981ae80c7 0x63c17b81b30173 0xf9c28485f2819f 0x740ac8d83167e)) (q (w 0x11940678111025a 0x16400d8063064e 0xfec265401d99f2 0x360c15e85f3028e) (w 0x10a067c56116c6 0x210a021c6450812 0x13740e9804300a2 0x33c0ac81c9084a))) (q (q (w 0x16400d8063000a 0xbdc00e8327006a 0x76001896d19f2 0x3ba021c4150435) (w 0x18e22680a9019a 0x12d422589ff0ce1 0xd342fe40cf8c76 0x21cc58a805281df)) (q (w 0x164c39e842e80a7 0x172440d81af0e62 0x10e43988caa81ff 0x4f603f83368273) (w 0x69c3b588850742 0x10e511804300a6 0x1e0c1a18c0f03f1 0x1bd44a88b65142e)))))) (q (q (q (q (q (w 0x20442c98e670232 0x1446a88d3031e 0x4e2029c2f701fe 0x2dbc39e855308b6) (w 0xd341e381330d76 0x216c2c988070742 0x13bc021805310a2 0x54c1ab843d01e6)) (q (w 0x33c17b8653000a 0xc9c031801b003a 0x3fe0f888d280a7 0x3fa05cc0b91331) (w 0x62208cc851025a 0xbdc05c4153859e 0x1cf43ec85a682df 0x61639b873113aa))) (q (q (w 0x186425584a702e5 0x7f415a87eb18b2 0x97c32980fb04d2 0x11ac3fc877081f7) (w 0x3ea0b9c1590a6e 0x31b468380f309de 0x3e6c0c2839102e6 0xe840b7885510b6)) (q (w 0x33c02981590232 0x6c00e8327000a 0x317446c405385ee 0x1402980fb8c9a) (w 0x5ce2a1877080a7 0x20cc0e188111e92 0x2f40e18cb28313 0x3ca0c8c8d3107a)))) (q (q (q (w 0xd5c21e82bd192a 0x3e120ccc1b5034a 0x97c0ee818b005a 0xe84564839102f2) (w 0xc9c2c98189030a 0xbdc26e80510162 0xbdc26e80510322 0xd4067819902b2)) (q (w 0x6c00e8327000a 0x1a1c0fd402d80a6 0x277c4c1861908b6 0xe4414c826118b2) (w 0xbdc1d08593030a 0xb432688d91246 0x6c00e8653000a 0x1a2c051402d8006))) (q (q (w 0x21440968bde806b 0x1cdc09683f680a7 0x39a46ae8ac90452 0x5640888b3e8147) (w 0xd0c17b80a316ca 0x14ec28885070d52 0x8a423880f3084a 0xfcc56a832718da)) (q (w 0x12fc23a825b019e 0x1400d801d005a 0xd8444983108147 0x4b40cc8a4a825b) (w 0x28c0e4809b1aba 0x2b5425f832700c6 0x11d412d80cf07e6 0xc00e802d0036))))) (q (q (q (q (w 0x3ee00280fa8147 0xa6c7a541918146 0x1604410833b069a 0x10940e7864d11b2) (w 0x28c00281910392 0x379a016c003005a 0x6140d740a3800a 0x28c5f58a530b26)) (q (w 0x646016801b05ee 0x6661a681211565 0xd5c15484e51149 0x6ce0ac8569183e) (w 0x6cc26e805119d1 0x1540f441b38702 0x47422d818504c6 0x2dbc214854d022a))) (q (q (w 0xd3435d8ab30266 0x241443d81b3102e 0x4561d082f7064e 0x20841a680750265) (w 0x45432580490386 0xbdc5f58de70b26 0xb4329801b000a 0xc9c0c8801d02a6)) (q (w 0xb46fa40758006 0xb4051407580ea 0x1c9439880d8822b 0x1a941e386690e7a) (w 0x131427b85090686 0x2c342b68287093e 0x646147856106ae 0x67e5fc864b033d)))) (q (q (q (w 0x67c0e7808f14a5 0x6440ac8199018e 0xc9c08a82f70742 0x1d4016801d0036) (w 0x6e001802d1bea 0x219c42d85410db5 0xb636d885a803b 0x6941588147034d)) (q (w 0x14dc159802d0162 0x3da2016c54b0826 0x2b844088f490a6a 0x15041dc84df0386) (w 0xc9c43888df11a6 0xcea03ac0b108ea 0xf4c1b2839f0cbe 0x142c18369108e))) (q (q (w 0x23e193815909ba 0xfd46168441108d 0xc9c0ac84dd011e 0x20f45dc86e2811f) (w 0x2f2047c08f1252 0x1d404781c315c2 0x2c2ee8159003a 0x7600283270036)) (q (w 0xc9c00e80910059 0x76002801b0016 0x6c016c00b1441 0x191c4ad4075800a) (w 0x1c2a047cdbf1dfe 0x24545df80dd073a 0x1ffc41187470e5a 0x174c342878f111a)))))))) (q (q (q (q (q (q (q (w 0x2ae44b985bb058a 0x128c0e18ae1011e 0xbdc2ee8327038a 0x61c30b41159b7e) (w 0x6461a78132828f 0x23c16280f91215 0xd3c0c884a30396 0x289c6df81151572)) (q (w 0x6c002801d00ea 0x21c002802c803b 0x2ae2016c01b0122 0xb40e482eb14aa) (w 0x7400d8091010e 0xc2c5448472805b 0x2144433832702b2 0xb4002801b0016))) (q (q (w 0x15240b28a3a80eb 0xec44088f491066 0x237c047c1cf0392 0x239207cc32702b2) (w 0xd3c41c82a70242 0x20140bc86e2822b 0x596088812103ba 0x1cac40287731c55)) (q (w 0x73c0b28e45054e 0xa9c090882682cb 0x4860b28847039e 0x191c71481471085) (w 0x7240908ab9022a 0x4860e78aa6822b 0x1403a80f9022a 0xc9c0168159003a)))) (q (q (q (w 0x97c15a83c4803b 0x9ba016cf851146 0x1a406681410526 0x155c22f813880d3) (w 0x17c546873d09f2 0x2a7423983a10d42 0x219c32981db100e 0x81c73e407585ee)) (q (w 0x5c4386871101ba 0x1cc44d5801f01bb 0x1cf40c1817f0e4a 0xe7c5a082a70c2e) (w 0x219c2ee80751052 0x214401c82f71092 0x2c1938867157a 0xe600e80050036))) (q (q (w 0x1cb472281c31e91 0x1a0c2a0869f0fa6 0x1bc193803302b2 0x562037c8df064e) (w 0x1bc41980330202 0x6c19388df11a6 0x3c2a037c039000a 0x11cc05e874513aa)) (q (w 0x2a8203ac1c3069e 0x2a1c22f805501ce 0x2a342ab811d0e62 0x1a84559873d00be) (w 0x11cc34183a10dd6 0x1d440d8883123e 0xd3c17b81c50386 0x7c06f80dc80eb))))) (q (q (q (q (w 0x3374722805503ee 0x185c39e87250e62 0x1d421280dd85a6 0x1400d85dd069e) (w 0x1d6037803905ee 0x120c062815d104d 0x7a403f84a10386 0x1a2c06f802d1006)) (q (w 0x1b9c110801f056a 0x275466e80d900aa 0x1d1439287310db2 0x2acc487873d0e86) (w 0xbdc19380bd1826 0xc41d08937112a 0x16e43458d58803f 0x1c9439889d501b2))) (q (q (w 0x304c487873d0e8a 0x25f417c4031817a 0xa8a062c3250b72 0x1c14036809b07b2) (w 0x129c25084ab121e 0x72c40180c5092a 0xe7c7828031154e 0x24dc494801f108e)) (q (w 0x6c2ee806f00ea 0xe400e8653000a 0xcc0478158803b 0xd3c06e401f864e) (w 0x6c2ee8425003e 0xe400e81c905ee 0x3c4423401f800a 0x7400f88df0392)))) (q (q (q (w 0x237c09080050072 0x7401c8005003e 0x3ac15a83cc803b 0x11e400e401f8e8e) (w 0x29c1064031800a 0x27542dd8a7d092a 0x1d142c1854b0826 0x1415f83cb1d82)) (q (w 0x149a01cc925009e 0x210c1538ec10222 0x2c7258039038a 0x19241a780050036) (w 0x2b6201cc01d0062 0x147418b8eef0442 0x281c54389671356 0x1be39e87410e4a))) (q (q (w 0x1c8c205829b0659 0xb4c1e5839b191a 0xbdc2ee84dd00de 0xe40ac8369069e) (w 0x1924446892f124a 0xc400d801d064e 0x392a018c01d1c4a 0x6c005801d0392)) (q (w 0x237a01cc031000a 0x1401c88db075e 0x1be0438ec08073 0x210c15381cf0411) (w 0x19241a783270392 0x392c193806f02b2 0x1400d800b003a 0x7471280390062)))))) (q (q (q (q (q (w 0x1b340ce89ae8017 0xc61d087470e5a 0x1e0c3968a870cc9 0x3c241d283a90f1e) (w 0x21c42ee86830faa 0x297c2c182f711aa 0x6c46f801d11a6 0x1f740714039800a)) (q (w 0x21c0ac86831d0e 0x237c17b803914be 0x74002801b064e 0xe4414f89aa8073) (w 0x1cf41d087250e62 0x193c19380050626 0x152c29b86a080df 0x1f045504075869e))) (q (q (w 0x1a8455980310a36 0xd3c037807502b2 0x7417b801b064e 0x3c2414c8acc80eb) (w 0x243c2a58537166e 0x92047c3a10c9e 0x49c3e0873100aa 0x304c55980310e7a)) (q (w 0x1862012c3a105ee 0x8b43628c8d0c6e 0xc63cb87990e46 0x1f6463b84450b71) (w 0x1efc543874713aa 0xc42058ef70f82 0x14fc012834b068a 0x1044012c3b90a72)))) (q (q (q (w 0x24dc494808f02b2 0xc9c17b8075112a 0x193c01c801b0bba 0x16345464031803a) (w 0x12fc34183a1060a 0x741a782f700de 0x2e01880390016 0x13740cc80510299)) (q (w 0x243c17b808702b2 0xe432780310016 0xa5400e801b064e 0xc00d8327003a) (w 0x15a42a58dbe8017 0x3bc40d800b0036 0xbdc00288d3031e 0x218c26384e2803b))) (q (q (w 0x56405c8593062e 0xc61d082f7064e 0x46401880b910b5 0xc617b832702b2) (w 0xe62af83e505e9 0xfa41f282010c65 0x1b3c263809480ab 0x2e442d88631f36)) (q (w 0x1408c83a109ba 0x5243b7406f85ee 0x124453f840301fa 0xbb406981c50396) (w 0x1bc0588f85174e 0x110c3158631049e 0xc9c005803902b2 0x3aaa037c0050036))))) (q (q (q (q (w 0x2e4403407588d6 0x12bc34880750332 0x93c5d4863301e6 0x190c02a80310232) (w 0xbdc193803902b2 0x52410a87368063 0x228c12f80fd0722 0x34c2128a7f1d4e)) (q (w 0x135c0e5822f038a 0x4dc058806d081e 0x2c01c81590062 0x1bc17b8005064e) (w 0x63c02640318036 0x28842c985fb008e 0x1360028dbf144e 0x156415c803d047d))) (q (q (w 0x311c68380f3192a 0x36cc76d403d887a 0x5640cc805b0386 0x5e412f8239007a) (w 0x6143d78ac90722 0x36fc51385930742 0xc9c00282f7009a 0x190c02a801b0016)) (q (w 0xa1442d40318062 0x14dc4f2403d800a 0x152c09789f1003a 0x46200ec00b0036) (w 0xf400e81590172 0xbdc2258327000a 0x62202ac03102fa 0x1eaa036c8d3161e)))) (q (q (q (w 0x36bc39b8b1f0ee6 0xbb412f88a30722 0x1be201824f0c66 0x1bc31685f51f09) (w 0x1374028806d0742 0x4dc097850102b2 0x1417b80550162 0xfc41fd800b064e)) (q (w 0x6c018844b02fa 0xf1c1108ce68063 0x27c02d834d005a 0x24bc17c402d8396) (w 0x31643c784c70d9a 0xb425185b90266 0xcc6df85930742 0x70c302402d85ee))) (q (q (w 0x1374028819900b6 0xbdc0168159144e 0x6c1938005009a 0x236a018c031005b) (w 0x13600286491886 0x350a012c5930049 0x940ac812f015a 0x223449788db009e)) (q (w 0x14648804d0c92 0x2c00d85dd064e 0x1be760805588ea 0x3e6c52240318062) (w 0x1408c816f10b6 0xc4005809902b2 0xbe203ac3270036 0x2f41d08c7702f6))))))) (q (q (q (q (q (q (w 0x1d1c36687d900da 0x102c77b87c1150e 0x137402887050e9a 0x177400282f700ea) (w 0x2640ac84750ca6 0xc9c00d80310016 0x234c0b488ce80db 0x271a03ac00510a2)) (q (w 0x206c0ac873d1b8a 0x6bc2e480b90e62 0xc9c03a8ebd10b6 0x2c00d80310c16) (w 0x270203ac2f700da 0x1e9430f85370186 0xcc46781590832 0xb2a047c32711a6))) (q (q (w 0x41a04ac1cb0ad2 0x10f40f2831b08da 0x30c7c282e3054a 0x20f40bc825f0d16) (w 0x2b241c880d90442 0x1c94398832b17ee 0xf1c3bf87e30e7a 0x25440d834d003e)) (q (w 0xbdc3058f4705e6 0x30ac3e0401f8742 0x106430f83171382 0x23c75e801f02b2) (w 0x6c193800500ea 0x7e036800b0062 0x3b945d283790a41 0x5ca036cf4708d6)))) (q (q (q (w 0x234c4088f490b26 0x2074404802480eb 0x1b403a81991036 0x11d404c851f02b2) (w 0x3d1c2ee8327000a 0x7c00d800b0062 0x193c75e8902804b 0x6c002802514be)) (q (w 0x7e00f80310016 0x112c00ec01d0079 0x6c2af803302fa 0x9600288cd0016) (w 0x46426e80510311 0xbdc2c9802502b2 0x96193800511a6 0x2c433e84870039))) (q (q (w 0x104c09780390ece 0x56200ec00b0036 0x18a2018c32702de 0x7c01882850cfa) (w 0xce002801d004a 0x94019803110b5 0xaac0ee401d803a 0xcec39e81790e4a)) (q (w 0xe8415a822118ee 0x740588ba71f0a 0x7c070802505ee 0x164c1ed401d80aa) (w 0x9600288d3062e 0x31dc39e8a871ded 0xad40ac85c7004a 0x3c8404c84950766))))) (q (q (q (q (w 0xc9c00e874b0c7a 0x7600f801b0016 0x9600e806f0059 0x2c7c34a83831bb1) (w 0x1d2c79082e109aa 0x1400e80250c16 0x86400d800b064e 0x176200ec01f0426)) (q (w 0x9d42cb85990166 0x14c26e86df031e 0x177400288d510a2 0x742bb815908ea) (w 0xbdc193801b0016 0x13740ed816a803f 0x7c0cc80b9100e 0x2c00e857702b2))) (q (q (w 0x7e17b83270036 0x9652d80511065 0x6640e780971009 0xbdc00f81c9004a) (w 0x742bb8159000a 0x7e193801b0016 0x19240574025809a 0x7c17b80250392)) (q (w 0x2c00e857702b2 0x6c200fc3270036 0x6c00f80259e8e 0x289a00fc01d0016) (w 0x22a016c01f000a 0x191c02d833b058e 0xe8402385c9031e 0xb400f801d1442)))) (q (q (q (w 0x167432c8b1a8063 0x48c41c833b0e62 0xe8417b86471db6 0x5642b080708067) (w 0x1cc426e873d0fb2 0x210c2ce87af00a2 0xbdc19381c90066 0x2c00e8031005a)) (q (w 0x187c127402d803e 0x30c79089c10d92 0x11bc2798ee5063e 0xb43058f47003a) (w 0xc600d800b003e 0xc432782dd10ad 0x3c0200fc005003e 0x73c5c48ba104ae))) (q (q (w 0x11bc7728b1f003e 0x140168f470c16 0x2c00e801b064e 0xac54e400b8006) (w 0xe8416a401b800a 0x104c2318038803b 0x195c192401f8162 0xe842d184c70c32)) (q (w 0xc60e18a56805b 0x3cda019c2cf0c81 0xe600288d31126 0xb62023c00b076d) (w 0x3a45fa81b9082e 0x140e28195057a 0x175a026c1dd0162 0x1940ee804d1126)))))) (q (q (q (q (q (w 0xac232823b008e 0xa4411a4051800a 0x1c00480e917ea 0x116022804c80a7) (w 0xc342fc813f04ed 0x216c2c7804d8686 0x218c433885510a2 0x14015800b109e)) (q (w 0xf0c0ac405580a2 0x22f446480210a96 0x16e23a800b000a 0x16c036c0650109) (w 0xc02880550162 0x38417d84ae80a3 0xd0c0888ea7067a 0x31dc609827f056a))) (q (q (w 0x164c19b819b00fe 0x1194287860d0742 0x8ec13380d1000a 0x1566d4804700a2) (w 0xdcc1b3801103e5 0x194022823b03c6 0x1402a80b1008e 0x62008c00300a2)) (q (w 0x1fc05d88850876 0x31da00cc0a90cfa 0xe842c984c70336 0x22cc46288bd109e) (w 0xa5a022c00b000a 0x228c066828306ce 0x434531826703da 0x3b415a805680ab)))) (q (q (q (w 0x43400c801501c2 0xd0c1b3803d0002 0x15433e80a9052e 0x434531826701a2) (w 0x660288011008a 0x20c403b81c3101d 0x11d42c9802d0772 0x231445e886d0bba)) (q (w 0x23400580051166 0x440288019003e 0x7c0688054803f 0x14400880190162) (w 0xac23240118006 0x29b42f94019800a 0x2f0a00fc5611b06 0xf2c232873d13c6))) (q (q (w 0x81435583430a1e 0x8f431883f3056a 0x23435c84430896 0x1455b81a7003e) (w 0x64008823b004e 0x145418c4019808e 0x19f4002850f0812 0x6403f860d0106)) (q (w 0x4402380270476 0x5b200cc00308ca 0x1da43bf401f80f2 0x110c0418f410812) (w 0x23412086b9057a 0x143c13981bb003e 0x2c40e48027000a 0x7740bc801103a6))))) (q (q (q (q (w 0xc00c804700ca 0x7e0178c148033 0x8426e81870861 0x64043808d0006) (w 0x20c445b80051166 0xb6005801103de 0x171c00e84dd18e1 0xc035801b05fa)) (q (w 0x23400080050056 0x4345318011010e 0x9f200ec019005a 0x4242ff81ab037e) (w 0x298c23885250912 0x293a017c1d9021a 0xa3401783f308f6 0x20a407682890516))) (q (q (w 0x349c26e8bf701c2 0x2a1c50b89a30452 0x1cfc4a8873113c6 0xd0c1b38c130e7a) (w 0x99c03f80a9052e 0x74011800300aa 0x2340138001000a 0x4345318011010e)) (q (w 0x1b2008c019005a 0x64008801d8162 0x57c6094011805a 0x10c0cd80bf101e) (w 0x63c079827f0b26 0x213c01583a106ae 0x1445988b70022 0x1f5a00cc00b117a)))) (q (q (q (w 0x66c1c489e30fb2 0x49409580811b6e 0x22419b84dd0b26 0x22fc4368019011a) (w 0x33c1d080350fe2 0x144598011109e 0x4f4031800b117a 0x14459884f0742)) (q (w 0x66001800b117a 0x1a440398a19175d 0x15ec6ae85af06f2 0x17141af88b302a6) (w 0xfcc25f81eb1062 0xac01a80cf116e 0x7bc0088005109e 0x77200cc00b0032))) (q (q (w 0x1f6462289e3007e 0xf0c25b866102b2 0xe8401084751192 0x164c00580051166) (w 0x341c13682ae8047 0x2c400885930046 0x1445983a10042 0x18c40c540238016)) (q (w 0x12fc0f78259025a 0xc0a98023117a 0x4400580190162 0x22cc04980108033) (w 0x8e00c800b000a 0x12fc0e78e230901 0xc010805b0a96 0x8c01588c9109e))))))))) (q (q (q (q (q (q (q (w 0x1445980110032 0x150435e40198016 0x6423a8151011a 0x14015884910ce) (w 0xc340ed8d5c8047 0xc142c68229151a 0x216c25f801b0742 0xac43388510046)) (q (w 0x3ca011c011000a 0xb61ab843d193a 0xd5c21e8a6d01e5 0x1aac28680f2805f) (w 0x189410281810d4e 0xd9c01686b90c62 0x33c0688ab704ca 0x80c0ff801e805b))) (q (q (w 0x34401781d910e6 0x215200fc0a900fe 0x7a01ac8cd05fe 0x7e00c8011000a) (w 0x1a5412e810502ed 0x2fb425c81351c7a 0x55201ec37308d6 0xfe0c784dd0b26)) (q (w 0xb0408f8355001d 0x1dc435d8b5f0586 0xf44038543166e 0x3e6c3f581d909ba) (w 0xfc428884910ba 0x1401a801f011a 0x19f403f80cf01a2 0x640118267005a)))) (q (q (q (w 0x14f4187400f8022 0x206c26e8b670a8e 0x221400f803d011a 0x1400788eb10b6) (w 0x19f403f80cf01a2 0x8c133802d0152 0x3ca007c0110032 0x31b456a84711586)) (q (w 0x3c25f825b07e6 0x33c133802d0cfa 0x4423a80050046 0x130c0f3400f8032) (w 0x27ac0f9807d0d16 0x288c0ca834104a6 0x7740f182bd01ea 0x19424e840d01e6))) (q (q (w 0x1a422e81b50162 0x211a00fc06503ba 0x16e449b889502c2 0x24a2011c03b017e) (w 0x125403940359aa6 0xd401d8023108e 0x110c2128a7f0072 0x1415e86b9032a)) (q (w 0x1a40bc80b10022 0x3c046806503ba 0x1940da80530032 0x33ca011c019001e) (w 0x103407b83fb1a66 0x127418e801f03c6 0x2c002802308ba 0x77403480b10022))))) (q (q (q (q (w 0x7e00c800f00ca 0x26c225820f0351 0x7c25f802704b2 0x64008806503ba) (w 0xb200fc00f0162 0x3c058801f04ce 0x3e00180190022 0x14dc2c68ad51f35)) (q (w 0x1341d086a1151a 0x298c00088670036 0x44002802b021a 0x6400e8019001e) (w 0xb3c790401d801e 0x7416882670a42 0xc00c800f0022 0x682008c96d001f))) (q (q (w 0x53c4d481a301ea 0x764d0800e8033 0x3a00fc0050056 0x8e00588c30c9a) (w 0xb600780050e3d 0x73c546835d1041 0xe8434183050b1a 0xec49184bf0006)) (q (w 0x44007864d127e 0xe6016801f0046 0x224a01dc14b091d 0xc4410403f8392) (w 0xaec1c687470792 0x130c60587fd0f1e 0x1c01d809d092a 0x1934491893f0012)))) (q (q (q (w 0x52c188803f001e 0x4400f80390046 0x7143ed8b368063 0x248c2a08031025a) (w 0x234007864d127e 0x24003803b013a 0x8c0a58311007e 0x2192003c01f0072)) (q (w 0x214442d8583199e 0x14015800710ce 0x34bc10e88ac8013 0x32c04684dd0902) (w 0x19244318855097e 0x1c433885110ca 0x24002802b001e 0x2314324800e8013))) (q (q (w 0x142ea401f8016 0x100c1b689708063 0x2bb42498495011a 0x1e4422684fb014e) (w 0x3c2c18649009e 0x31546488009000e 0x7c0048007001e 0xe6001800f1c4a)) (q (w 0x842a586bd0119 0x1c2c1886d08ea 0x1e3a01dc00b1192 0x3c2415b829901ca) (w 0x3c01d83a1166e 0x160c45f80051166 0x22f400588c9000e 0x1ec05b403b8016)))))) (q (q (q (q (q (w 0x15bc0f989eb0716 0x1294119876702ea 0x3a0c45487cd01ee 0x2d5c28284bd0a4e) (w 0x104c2a5814f145a 0xfe0048007000a 0xfc04680050785 0x10e01c803b08ea)) (q (w 0x1a0c0e182311035 0x10c46980350742 0x2401f808d000a 0x204a01ac03b0072) (w 0xdd41e980438efa 0xee4060813b0386 0x24a42c984dd0742 0x23401a88df112a))) (q (q (w 0x177423a8005007e 0x1c01d80390012 0x34bc6e540358006 0xe6004800509ba) (w 0xe841ae854913f1 0xe43248e1b01aa 0x3c0488087011a 0xe60048007006a)) (q (w 0xee52d8d2f1065 0x120201fcd311009 0x72401d803f0a92 0x96c065808d039e) (w 0x11d40028039097e 0xc00380350012 0xf4c021842c8073 0x1e540a281c9108e)))) (q (q (q (w 0xc25f8c5509f6 0x23432483a11286 0x237c01a800f010e 0x232400388ff000a) (w 0x1e004800b0072 0x22cc004ced9001d 0x2c427800b000a 0x392c0048031006b)) (q (w 0x3ec0074009801e 0x42c13880fe8073 0xe404c808d0962 0x1400380350012) (w 0x3af400e80358006 0x1401a885110b6 0xe200ec009000e 0x1c00780db0362))) (q (q (w 0x2b72004c009003a 0x164c62c83b90492 0x12540468649111a 0x113427d80a715da) (w 0x177423a8031106e 0x7c0078c9101a2 0x7600880070012 0x3c00e8649009d)) (q (w 0x10200ec0030012 0x22cc003800f1d7a 0x2c45e800b000a 0x26438f4031803a) (w 0x1c00e800f000a 0xee42588e5e806b 0xd4046864d11b2 0x11d400288710b26))))) (q (q (q (q (w 0x740188003001e 0x95466d4035800e 0x18ec25a87ad0ce2 0x684050802f0896) (w 0x2640a788870032 0x34400780050a32 0xf200cc0070012 0x164c1dc832f0396)) (q (w 0x23cc44487810a3e 0x3c23a83150c9a 0xc00c808d01a2 0x1c00e80310012) (w 0x1c00e80351d7a 0x4440fa883c806b 0x278c50b852317ee 0x1cf439f8731140e))) (q (q (w 0x124c3fd840319ea 0x27cc442844d0cb6 0x2dd201cc4dd08ea 0x285c5fb883d032a) (w 0x1cfc285873113c6 0x2b3c252828b0e7a 0xd0c3a58f211826 0xa40c68e3d1cca)) (q (w 0x182c01c81451526 0xd447588d3196a 0x140018019011a 0x344004801d001e) (w 0x210200ec0070062 0x193417787310f5e 0x6f41e381a30e7a 0x292c67d84910686)))) (q (q (q (w 0xfcc63e8c6d0226 0x13ec00c84250a3e 0x72425f800f000a 0x11d412d802d01a2) (w 0x4400380230012 0x265c0ad4011803a 0x61c2ce80a7089a 0x13c06a88430f22)) (q (w 0x3c00284250c92 0x15dc046801f01a2 0x1c004801d0022 0xc004801d0392) (w 0x44012801c8013 0xe1a003c009000e 0x162004c0070016 0x33e2007c0090002))) (q (q (w 0x240078a210216 0x1c760800f800e 0x236c01b88b28023 0x32200cc00b000a) (w 0x1467c86470122 0x760048019000e 0x5043c88c5519f1 0x744a1804f055a)) (q (w 0x7600880070012 0x164c14e83430665 0x33e43238055044e 0x6400880070602) (w 0x267a00fc01d0012 0xfe414e84f113ae 0xb5c02a88e30742 0x7c67c864718aa))))))) (q (q (q (q (q (q (w 0x7400c8011000e 0x4345e540198012 0x1c180814f18a2 0x7e0038cf8803b) (w 0x3154011c1410f21 0x64027801f021a 0x1c6df80110012 0x3792008c0071d82)) (q (w 0x1446788b30002 0x80a00cc0070016 0x2142e180ab014a 0x140038a5e804b) (w 0xb60a585be8053 0x1a2476d81450dc1 0x9c0a081c910fa 0x4400380050c8e))) (q (q (w 0x24000810d001e 0x52c0114011803e 0x434008804f004a 0x3b0400f800f0012) (w 0x5c2ac4009800e 0x1c004800d0026 0xac0038a528013 0x1a84001400d800a)) (q (w 0xac428830d10ce 0x77c42d8303000a 0x3e002802b03ae 0x213c003814301ad) (w 0x1fbc17840118016 0x25c43c780d70e8e 0x216c2508011011a 0x215c428886703b6)))) (q (q (q (w 0x43400787eb000e 0x2c002802b109e 0x304c428400f801a 0x81c3044011800a) (w 0x155c15184390f3a 0x165c34e805f0b32 0x6c1d084b70d42 0x214442e88670ca6)) (q (w 0x24002802b0bba 0x1d0450b89670006 0x201c00880138e7e 0x34428800f061a) (w 0x215c32780050056 0x3e00380050056 0xc03387c70169 0x21444338009000e))) (q (q (w 0x213c0078829001a 0x4600580050056 0xc3440380131681 0x20a4428800d0022) (w 0x193c002802b001e 0x1c002802b10ae 0x3e00380a2801b 0x46003800b02cd)) (q (w 0x63c08880431b6d 0x2340f883a109ba 0x44001824b0b26 0x4e003800f17d6) (w 0x92c34082cd0119 0x67c0088003083e 0x340038013001e 0x1c6fa401382ae))))) (q (q (q (q (w 0x24141ac8116802f 0x327c6098c77072a 0x63c0cd818512ea 0xc1d08593066e) (w 0x1c00780c717d6 0x173a00dc013001a 0x14cc0c7835b0222 0xe842b6841d098a)) (q (w 0x1584008802718da 0x6c0068009000e 0x198c2e2401f801e 0x110c2c686ab0c66) (w 0x85c6dc85370686 0x13747918c1704be 0x46c2e583a10aea 0x7c04680c70006))) (q (q (w 0x4c004800d000e 0x1c6fa800f0036 0x3842007c00714a6 0xb4408682670542) (w 0x445940138422 0x24a000c00b000a 0x182c00580010026 0x1416e80138012)) (q (w 0x6e007800d000e 0x34007864f0025 0x36003801b10ae 0x1c00283351bcd) (w 0x16540c380be801f 0x203c4188555073e 0x2e7408688bd1192 0x2c04f81cb038a)))) (q (q (q (w 0x6e000800d0012 0x38841d085931395 0x22f445c87f10942 0x106a00fc0070016) (w 0x19d426a8b39168e 0x183c1b78b690c46 0x54140823702c6 0x51416f85c31152)) (q (w 0xa840a082970b0a 0x3462a8009000e 0x400d801f021a 0xa644ef4001801e) (w 0x3b6c2c98689170a 0x14014864f1ab6 0x340e28001000e 0x3e00080071f1e))) (q (q (w 0x1fdc1d082bb13bd 0x1452f864f1ab6 0x3e3c0078001000e 0x32000c0070002) (w 0x32007c00103a6 0x2b8200dc0010392 0x369c26c84dd00c2 0x20c4710859d1a5e)) (q (w 0x6400580050042 0x13744a3808c803f 0x3a1c6978da705de 0x1c08186830b3a) (w 0x1cc41b182368043 0x170c39e801505de 0xd0c0a283c705be 0x50421282970b0a)))))) (q (q (q (q (q (w 0x43462a80050542 0x7c0d680190042 0x7e004801b001a 0x1b840a081450f29) (w 0xe7c0c38027021a 0x7c42388c91202 0x1c00580190036 0x72441c401b801a)) (q (w 0x243c3fb82bb13c2 0x3c00d8a5f0c9e 0x3400380050002 0x5435181288003) (w 0x6540178dbb0f9a 0x741ab8cc505ca 0xb40038267029e 0x400480130022))) (q (q (w 0x285c111400f801a 0x37c0c9811f0e8e 0x1e3c3c2887b120a 0x16dc6068b5f0ee2) (w 0x3c046813109ba 0x164c0e183a1018e 0x1c0098beb0032 0x3e000800d0392)) (q (w 0x3c003800b1861 0x1354769810e8037 0x174290874b1942 0x315c11981c11526) (w 0x68462881970c16 0x240e2814f1a96 0x2c7a00fc0070592 0x2f5456784d50af2)))) (q (q (q (w 0x182c0e282db0c3e 0x140e1801f002e 0x6c00080090392 0x5e007800d000e) (w 0x6c00b8c551be9 0x3e0068007001e 0xe4a008c0130021 0x1a2453f8edb030a)) (q (w 0x1c0028903119e 0x194c3258048802f 0x4ec12882ef002e 0x4400481cf05ae) (w 0x2fac0068001001e 0x4400381cf05ae 0x91200bc00d0002 0x53c00e8cc501ee))) (q (q (w 0x6e0168007000a 0xfe453f8edb1a49 0x16c400d808d000e 0x4c43d2401f8022) (w 0x16c400d808d003e 0x340078011000e 0x2faa00bc0170002 0xca00bc017000e)) (q (w 0xb94536801505d2 0x99c004801d0ac2 0x56000800d0022 0x3a9c0a280a503fd) (w 0x1df415a881301da 0x15c45fe825f0096 0xe7c26e859d030e 0x194c00380190206))))) (q (q (w 0x3c008802d0012 0x54046800d0002 0x360008013002e 0x341a008c0071bea) (w 0x3af42ce890308de 0x297c32788390d12 0x443058007000a 0x24000800f001a)) (q (w 0x192c47940018006 0x22dc1f183e9036e 0x400388e30016 0x400388e30c9e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h45 h55 h59 h62 h80 h117 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u109 := (R u45 Z2276 45)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have good : Claims4 f s2400130 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3915 u121 121),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 (R Z1745 u66 66) 98),Z2647⟩,⟨⟨Z302,Z3996,Z302,Z302⟩,(R u18 Z1095 18),(R u55 Z1977 55),Z2965⟩,⟨⟨(R Z483 u2 2),Z4103,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1288,(R u34 Z2135 34),Z3489⟩,⟨(R u45 Z625 45),Z1440,(R u45 Z2283 45),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,Z1799,(R u117 Z2732 117)⟩,⟨⟨Z335,Z4022,Z335,Z335⟩,(R u55 Z1145 55),Z2020,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,(R u82 Z1331 82),(R (R Z2195 u47 47) u59 59),Z3561⟩,⟨Z690,(R u62 (R u29 Z1504 29) 62),(R u62 Z2343 62),Z3800⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3955,(R Z190 u66 66),(R Z190 u66 66)⟩,Z967,Z1850,Z2795⟩,⟨⟨(R Z374 u16 16),Z4043,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1196,Z2046,Z3325⟩,⟨⟨Z547,(R Z4162 u121 121),Z547,Z547⟩,(R (R Z1393 u95 95) u123 123),Z2229,Z3616⟩,⟨(R (R Z776 u95 95) u111 111),Z1606,(R u80 Z2476 80),Z3841⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3975,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u29 Z1025 29),(R u34 Z1924 34),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z420 1),Z4079,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,(R u45 Z2083 45),Z3417⟩,⟨Z581,Z1418,Z2255,Z3665⟩,⟨(R u80 Z819 80),(R u34 (R u1 Z1669 1) 34),Z2598,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z891 18),Z1763,Z2670⟩,⟨⟨Z308,Z4005,Z308,Z308⟩,(R u82 Z1113 82),Z1991,(R u62 Z2972 62)⟩,⟨⟨Z492,Z4108,Z492,Z492⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3496⟩,⟨(R u29 Z630 29),Z1445,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,Z937,(R u34 Z1810 34),(R u117 Z2736 117)⟩,⟨⟨Z342,Z4027,Z342,Z342⟩,Z1161,Z2028,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,Z1344,Z2205,Z3575⟩,⟨(R u80 Z701 80),(R u62 (R u29 Z1509 29) 62),(R (R Z2376 u109 109) u126 126),Z3817⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3961,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z981 18),(R Z1875 u53 53),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u80 Z384 80),Z4048,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1205,Z2054,Z3335⟩,⟨Z554,Z1398,Z2233,Z3620⟩,⟨(R u80 Z807 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2511 u53 53),Z3858⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3981,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u117 Z1053 117),(R u98 Z1942 98),Z2904⟩,⟨⟨(R u65 Z434 65),Z4085,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1229,(R Z2112 u109 109),Z3437⟩,⟨(R Z590 u16 16),Z1425,Z2259,Z3694⟩,⟨(R u80 Z823 80),(R u98 (R u65 Z1695 65) 98),(R u55 Z2606 55),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3925,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),Z1780,Z2681⟩,⟨⟨Z318,(R Z4011 u121 121),Z318,Z318⟩,(R u82 Z1121 82),(R (R Z2009 u111 111) u119 119),Z3007⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,Z1311,(R u98 Z2160 98),Z3524⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u45 Z2331 45),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,Z951,(R u98 Z1826 98),(R u125 (R u117 Z2746 117) 125)⟩,⟨⟨Z346,Z4032,Z346,Z346⟩,(R (R Z1180 u95 95) u119 119),Z2034,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z536,Z4146,Z536,Z536⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨(R (R Z745 u16 16) u31 31),(R u62 Z1515 62),Z2435,Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3966,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),Z1905,(R u55 (R Z2829 u53 53) 55)⟩,⟨⟨Z398,Z4068,Z398,Z398⟩,Z1213,Z2060,Z3363⟩,⟨Z558,Z1403,Z2240,Z3639⟩,⟨(R u80 Z811 80),(R u80 Z1644 80),(R u34 (R u18 Z2560 18) 34),Z3863⟩⟩,⟨⟨⟨Z262,Z3987,Z262,Z262⟩,Z1076,(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4091,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1236 29),(R u34 Z2119 34),Z3458⟩,⟨(R u80 Z608 80),Z1429,Z2266,Z3719⟩,⟨(R u80 Z828 80),(R u98 Z1731 98),Z2624,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3929,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z910 82),Z1792,Z2696⟩,⟨⟨Z330,Z4017,Z330,Z330⟩,(R u55 Z1133 55),Z2015,Z3087⟩,⟨⟨Z518,Z4120,Z518,Z518⟩,(R u82 Z1323 82),Z2170,Z3553⟩,⟨(R (R Z669 u93 93) u109 109),Z1500,(R u62 (R u45 Z2337 45) 62),Z3774⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,Z962,(R u98 Z1837 98),(R Z2776 u53 53)⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,Z1187,Z2042,Z3318⟩,⟨⟨Z543,Z4150,Z543,Z543⟩,(R Z1388 u95 95),Z2224,Z3596⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1548 u93 93) u126 126),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3833⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3970,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1009 82),(R u34 Z1912 34),(R u55 Z2863 55)⟩,⟨⟨(R u1 Z408 1),Z4073,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1217,Z2064,Z3395⟩,⟨Z568,Z1411,Z2250,Z3651⟩,⟨(R u80 Z815 80),Z1659,(R u98 (R u82 Z2586 82) 98),Z3873⟩⟩,⟨⟨⟨Z281,Z3992,Z281,Z281⟩,(R u18 Z1083 18),(R u55 Z1964 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),(R Z4097 u121 121),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1259,(R u34 Z2128 34),Z3464⟩,⟨Z618,Z1436,Z2271,Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3916,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 (R u65 Z864 65) 82),Z1746,Z2655⟩,⟨⟨Z304,Z3999,Z304,Z304⟩,(R u82 Z1103 82),(R Z1980 u47 47),(R u62 Z2966 62)⟩,⟨⟨(R Z484 u2 2),Z4105,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1290 18),(R u34 Z2137 34),Z3491⟩,⟨(R u29 Z626 29),Z1441,(R u45 Z2294 45),Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,(R u34 Z1801 34),(R u117 Z2733 117)⟩,⟨⟨Z336,Z4023,Z336,Z336⟩,(R u55 Z1148 55),Z2021,Z3117⟩,⟨⟨Z524,Z4135,Z524,Z524⟩,(R u82 Z1332 82),(R (R Z2196 u47 47) u59 59),Z3564⟩,⟨(R Z692 u16 16),(R u29 Z1506 29),(R u62 Z2345 62),Z3810⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3957,(R Z191 u66 66),(R Z191 u66 66)⟩,Z970,Z1852,(R Z2805 u126 126)⟩,⟨⟨(R Z377 u16 16),Z4044,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1199,Z2047,Z3327⟩,⟨⟨Z548,Z4163,Z548,Z548⟩,Z1394,Z2230,Z3617⟩,⟨(R u80 Z804 80),Z1617,(R u80 Z2479 80),Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3977,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1037 29),(R u98 Z1932 98),Z2897⟩,⟨⟨(R u1 Z421 1),Z4080,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,Z2088,Z3420⟩,⟨(R Z587 u16 16),Z1421,Z2256,Z3670⟩,⟨(R u80 Z820 80),(R u98 (R u65 Z1689 65) 98),(R u55 Z2600 55),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),Z1769,Z2678⟩,⟨⟨Z309,Z4006,Z309,Z309⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),(R u62 Z2977 62)⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3498⟩,⟨(R u29 Z632 29),Z1446,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,Z940,(R u34 Z1813 34),(R u125 (R u117 Z2743 117) 125)⟩,⟨⟨Z343,Z4028,Z343,Z343⟩,Z1167,Z2029,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z530,Z4141,Z530,Z530⟩,(R (R Z1363 u31 31) u59 59),Z2211,Z3578⟩,⟨Z722,(R u62 (R u29 Z1510 29) 62),(R (R Z2378 u109 109) u126 126),Z3818⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3962,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z983 18),(R u117 Z1881 117),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u80 Z387 80),Z4065,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1210,Z2056,Z3337⟩,⟨Z555,Z1399,Z2235,Z3632⟩,⟨(R u80 Z808 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2538 u121 121),Z3859⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3982,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u117 Z1059 117),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4086,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1231,(R (R Z2115 u109 109) u121 121),Z3439⟩,⟨(R Z591 u16 16),Z1426,Z2261,Z3704⟩,⟨(R u80 Z824 80),(R u34 Z1719 34),(R u55 Z2607 55),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3926,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z906 82),Z1789,Z2682⟩,⟨⟨Z320,(R Z4012 u121 121),Z320,Z320⟩,Z1126,(R (R Z2010 u111 111) u119 119),(R (R Z3013 u121 121) u126 126)⟩,⟨⟨Z513,Z4116,Z513,Z513⟩,(R u82 Z1316 82),(R u98 Z2161 98),Z3525⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u62 (R u45 Z2332 45) 62),Z3767⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,Z952,(R u98 Z1827 98),(R (R u117 Z2749 117) u119 119)⟩,⟨⟨Z347,Z4035,Z347,Z347⟩,(R (R Z1181 u95 95) u119 119),Z2039,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z539,(R Z4147 u121 121),Z539,Z539⟩,Z1370,(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u62 Z1516 62),Z2446,Z3825⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3967,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),(R u34 Z1906 34),Z2859⟩,⟨⟨(R u80 Z399 80),Z4070,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1214,Z2061,Z3375⟩,⟨Z559,Z1404,Z2241,Z3641⟩,⟨(R u80 Z812 80),(R u80 Z1646 80),(R u34 (R u18 Z2561 18) 34),Z3864⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3988,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1077 18),Z1955,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4092,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1242 29),(R u34 Z2122 34),Z3460⟩,⟨(R u80 Z609 80),Z1430,Z2267,Z3722⟩,⟨(R u80 Z829 80),(R u98 Z1732 98),Z2630,Z3903⟩⟩⟩,⟨⟨⟨⟨Z88,Z3931,Z88,Z88⟩,(R u82 Z912 82),Z1794,Z2697⟩,⟨⟨Z332,Z4019,Z332,Z332⟩,(R u55 Z1136 55),Z2016,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z519,(R Z4121 u121 121),Z519,Z519⟩,(R u82 Z1325 82),Z2174,Z3557⟩,⟨(R (R Z670 u93 93) u109 109),(R u29 Z1501 29),(R u45 Z2338 45),Z3793⟩⟩,⟨⟨⟨Z161,Z3950,Z161,Z161⟩,Z963,(R u98 Z1838 98),(R u117 Z2782 117)⟩,⟨⟨Z356,Z4039,Z356,Z356⟩,Z1190,Z2043,Z3319⟩,⟨⟨Z544,Z4154,Z544,Z544⟩,(R (R Z1389 u95 95) u123 123),Z2226,Z3613⟩,⟨(R u80 Z751 80),(R (R Z1549 u93 93) u126 126),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3835⟩⟩,⟨⟨⟨Z218,Z3972,Z218,Z218⟩,(R u82 Z1011 82),(R u34 Z1917 34),(R u55 Z2865 55)⟩,⟨⟨(R u1 Z414 1),Z4075,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1218,(R u45 Z2070 45),Z3399⟩,⟨Z569,Z1412,Z2252,Z3656⟩,⟨(R u80 Z816 80),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3874⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3993,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1088 18),(R u55 Z1968 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z459,(R Z4098 u121 121),Z459,Z459⟩,Z1264,(R u34 Z2131 34),Z3465⟩,⟨(R u29 Z621 29),Z1437,Z2272,Z3737⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R Z2643 u119 119),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3918,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z866 65) 82),Z1751,Z2656⟩,⟨⟨Z305,Z4000,Z305,Z305⟩,(R u82 Z1107 82),Z1985,Z2969⟩,⟨⟨Z489,Z4106,Z489,Z489⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3493⟩,⟨(R u45 Z627 45),Z1443,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3937 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,(R u34 Z1802 34),(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨Z340,Z4025,Z340,Z340⟩,Z1156,Z2025,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,Z1337,Z2198,Z3572⟩,⟨(R Z694 u16 16),(R u62 (R u29 Z1507 29) 62),Z2368,Z3813⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3958 u121 121),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z972 18),(R u45 Z1854 45),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R Z378 u16 16),Z4046,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1200,Z2051,Z3328⟩,⟨⟨Z550,(R Z4165 u121 121),Z550,Z550⟩,Z1395,Z2231,Z3618⟩,⟨(R u80 Z805 80),(R (R Z1628 u31 31) u64 64),(R (R Z2482 u111 111) u128 128),Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3978 u121 121),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1046 u53 53),(R u98 Z1936 98),Z2898⟩,⟨⟨(R u1 Z423 1),Z4081,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1226,Z2094,Z3424⟩,⟨(R Z588 u16 16),Z1423,Z2257,Z3680⟩,⟨(R u80 Z821 80),(R u98 (R u65 Z1692 65) 98),(R u55 Z2601 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z901 82),Z1777,Z2679⟩,⟨⟨Z310,Z4009,Z310,Z310⟩,(R u82 Z1115 82),(R Z2006 u111 111),(R u62 Z2978 62)⟩,⟨⟨Z501,(R Z4111 u121 121),Z501,Z501⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3505⟩,⟨(R u45 Z633 45),(R u29 Z1452 29),Z2329,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R u65 Z128 65),(R u65 Z128 65)⟩,Z948,(R u34 Z1815 34),(R u125 (R u117 Z2744 117) 125)⟩,⟨⟨Z344,Z4030,Z344,Z344⟩,(R (R Z1177 u95 95) u119 119),Z2031,(R u62 Z3196 62)⟩,⟨⟨Z531,Z4142,Z531,Z531⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z724,(R u62 Z1513 62),(R (R Z2379 u109 109) u126 126),Z3820⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3963,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z985 18),(R u117 Z1894 117),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u80 Z388 80),Z4066,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1211,Z2057,Z3339⟩,⟨Z556,Z1400,Z2236,Z3633⟩,⟨(R u80 Z809 80),(R (R Z1632 u16 16) u64 64),(R u34 (R u18 Z2551 18) 34),Z3860⟩⟩,⟨⟨⟨Z249,Z3983,Z249,Z249⟩,(R u117 Z1065 117),(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1234,(R (R Z2116 u109 109) u121 121),Z3452⟩,⟨(R u80 Z597 80),Z1427,Z2262,Z3716⟩,⟨(R u80 Z825 80),(R u34 (R Z1729 u2 2) 34),(R u55 Z2613 55),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z907 82),Z1790,Z2690⟩,⟨⟨Z323,Z4013,Z323,Z323⟩,Z1129,Z2011,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z515,Z4117,Z515,Z515⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3546⟩,⟨Z645,(R (R (R u29 Z1471 29) u31 31) u61 61),(R u45 Z2333 45),Z3769⟩⟩,⟨⟨⟨Z146,Z3947,Z146,Z146⟩,Z960,(R u98 Z1828 98),Z2753⟩,⟨⟨Z348,Z4036,Z348,Z348⟩,Z1182,Z2040,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z541,(R Z4148 u121 121),Z541,Z541⟩,Z1375,(R (R Z2222 u111 111) u123 123),Z3593⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1538,(R (R Z2456 u47 47) u64 64),Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3968,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),(R u34 Z1910 34),(R u55 Z2860 55)⟩,⟨⟨Z402,Z4071,Z402,Z402⟩,Z1215,Z2062,Z3380⟩,⟨Z560,Z1406,Z2242,Z3642⟩,⟨(R u80 Z813 80),(R u80 Z1649 80),(R u98 (R u82 Z2577 82) 98),Z3866⟩⟩,⟨⟨⟨Z276,Z3990,Z276,Z276⟩,(R u18 Z1081 18),Z1958,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4095,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u29 Z1247 29),(R u34 Z2125 34),Z3462⟩,⟨(R u80 Z610 80),Z1432,Z2268,Z3724⟩,⟨Z830,(R u98 Z1735 98),Z2636,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3932,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z914 82),Z1795,Z2699⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,(R u55 Z1139 55),Z2018,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z520,Z4122,Z520,Z520⟩,(R u82 Z1328 82),(R (R Z2191 u47 47) u59 59),Z3559⟩,⟨Z671,(R u29 Z1502 29),(R u62 (R u45 Z2339 45) 62),Z3794⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,Z964,(R u98 Z1839 98),(R u117 Z2783 117)⟩,⟨⟨Z369,Z4041,Z369,Z369⟩,Z1191,Z2044,Z3321⟩,⟨⟨Z545,(R Z4155 u121 121),Z545,Z545⟩,(R (R Z1390 u95 95) u123 123),Z2227,Z3614⟩,⟨(R u80 Z755 80),(R (R Z1550 u93 93) u126 126),(R (R Z2461 u16 16) u64 64),Z3837⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3973,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1012 82),(R u34 Z1918 34),(R u55 Z2866 55)⟩,⟨⟨(R u1 Z415 1),(R Z4076 u121 121),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1222,(R u45 Z2076 45),Z3412⟩,⟨Z574,Z1413,Z2253,Z3661⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1666 1) 34),Z2594,Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3994,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R u55 Z1970 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,(R Z1282 u93 93),(R u34 Z2132 34),Z3467⟩,⟨(R u45 Z622 45),Z1438,Z2274,Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3919,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z890 18),Z1754,Z2667⟩,⟨⟨Z307,Z4002,Z307,Z307⟩,(R u82 Z1109 82),Z1988,(R u62 Z2971 62)⟩,⟨⟨Z491,Z4107,Z491,Z491⟩,(R u18 Z1297 18),(R u98 Z2148 98),Z3495⟩,⟨(R u45 (R u29 Z628 29) 45),Z1444,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,Z934,(R u34 Z1803 34),(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨Z341,Z4026,Z341,Z341⟩,Z1158,Z2026,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z528,(R Z4138 u121 121),Z528,Z528⟩,Z1341,Z2200,Z3574⟩,⟨(R Z695 u16 16),(R u29 Z1508 29),Z2370,Z3816⟩⟩,⟨⟨⟨Z194,Z3959,Z194,Z194⟩,(R u18 Z974 18),(R u45 Z1867 45),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R Z379 u16 16),(R Z4047 u121 121),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1202,Z2053,Z3333⟩,⟨Z551,Z1397,Z2232,Z3619⟩,⟨(R u80 Z806 80),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2488,Z3854⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3979,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,(R u98 Z1937 98),Z2901⟩,⟨⟨(R u1 Z424 1),Z4082,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1228,(R (R Z2111 u109 109) u121 121),Z3434⟩,⟨Z589,Z1424,Z2258,Z3690⟩,⟨(R u80 Z822 80),(R u98 (R u65 Z1694 65) 98),Z2604,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),Z1778,Z2680⟩,⟨⟨Z315,Z4010,Z315,Z315⟩,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),Z2989⟩,⟨⟨(R Z509 u66 66),Z4112,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3521⟩,⟨(R u45 (R u29 Z634 29) 45),(R u29 Z1453 29),(R u45 Z2330 45),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3943,(R u65 Z129 65),(R u65 Z129 65)⟩,Z950,Z1824,(R u117 Z2745 117)⟩,⟨⟨Z345,(R Z4031 u121 121),Z345,Z345⟩,(R (R Z1179 u95 95) u119 119),Z2032,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z532,Z4145,Z532,Z532⟩,(R (R Z1366 u31 31) u59 59),(R Z2218 u111 111),Z3582⟩,⟨Z735,Z1514,(R (R Z2380 u109 109) u126 126),Z3821⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3964,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z997 82),(R Z1900 u109 109),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R u80 Z396 80),Z4067,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1212,Z2059,Z3341⟩,⟨Z557,Z1401,Z2239,Z3635⟩,⟨(R u80 Z810 80),Z1643,(R u34 (R u18 Z2557 18) 34),Z3861⟩⟩,⟨⟨⟨Z261,Z3984,Z261,Z261⟩,(R Z1070 u93 93),(R u98 Z1948 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,Z2117,Z3456⟩,⟨(R u80 Z598 80),Z1428,Z2265,Z3718⟩,⟨(R u80 Z827 80),(R u98 Z1730 98),Z2623,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z909 82),Z1791,Z2691⟩,⟨⟨Z329,Z4014,Z329,Z329⟩,Z1130,Z2013,Z3071⟩,⟨⟨Z517,Z4118,Z517,Z517⟩,(R u82 Z1322 82),Z2166,Z3547⟩,⟨Z646,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u62 (R u45 Z2335 45) 62),Z3773⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,Z961,(R u98 Z1836 98),(R u62 Z2773 62)⟩,⟨⟨Z349,Z4037,Z349,Z349⟩,Z1184,Z2041,Z3317⟩,⟨⟨Z542,Z4149,Z542,Z542⟩,Z1381,Z2223,Z3595⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1540,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3969,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1007 82),(R u34 Z1911 34),(R u55 Z2862 55)⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,Z1216,Z2063,Z3385⟩,⟨Z565,Z1407,Z2243,Z3644⟩,⟨(R u80 Z814 80),(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2583 82) 98),Z3868⟩⟩,⟨⟨⟨Z277,Z3991,Z277,Z277⟩,(R u18 Z1082 18),(R u55 Z1961 55),Z2922⟩,⟨⟨(R u65 Z450 65),Z4096,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u29 Z1248 29),(R u34 Z2126 34),Z3463⟩,⟨Z615,Z1433,Z2269,Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R Z916 u66 66) 82),Z1796,(R u125 (R u117 Z2731 117) 125)⟩,⟨⟨Z334,Z4021,Z334,Z334⟩,(R u55 Z1142 55),Z2019,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z521,Z4133,Z521,Z521⟩,(R u82 Z1329 82),(R (R Z2193 u47 47) u59 59),Z3560⟩,⟨Z678,(R u29 Z1503 29),(R u62 Z2341 62),Z3799⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3954,(R Z188 u66 66),(R Z188 u66 66)⟩,Z966,(R u98 Z1841 98),(R u117 Z2789 117)⟩,⟨⟨Z372,Z4042,Z372,Z372⟩,Z1192,Z2045,Z3323⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,(R (R Z1392 u95 95) u123 123),Z2228,Z3615⟩,⟨Z761,(R (R Z1551 u93 93) u126 126),(R u80 Z2474 80),Z3840⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3974,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1023,(R u34 Z1922 34),(R u55 Z2869 55)⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,Z2080,Z3415⟩,⟨Z575,Z1414,Z2254,Z3663⟩,⟨(R u80 Z818 80),(R u34 (R u1 Z1668 1) 34),(R u55 Z2595 55),Z3876⟩⟩,⟨⟨⟨Z300,Z3995,Z300,Z300⟩,(R u18 Z1094 18),(R u55 Z1974 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,(R (R Z1286 u93 93) u121 121),(R u34 Z2134 34),Z3488⟩,⟨(R u29 Z624 29),Z1439,Z2275,Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
