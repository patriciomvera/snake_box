import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2575148 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737416622121) (lf 1802400) (lf 105563719991326)) (node (lf 1812127763) (lf 136901614297257) (lf 136905641320629) (lf 105565599039546)) (node (lf 102815008776331) (lf 106115221553312) (lf 3359023) (lf 16241279088)) (node (lf 1859747) (lf 16443416787) (lf 3375485) (lf 1859747))) (node (node (lf 2617434119) (lf 133603213631667) (lf 1908935) (lf 12483584058)) (node (lf 99516339626131) (lf 846779546229620890) (lf 8121032761) (lf 15369502784)) (node (lf 8117414157133615939724) (lf 1876169) (lf 3440961) (lf 8117414157133615939724)) (node (lf 10846928731713944436742) (lf 1777877) (lf 9664315408) (lf 10846928731713944436742))) (node (node (lf 2885902347) (lf 12685058197) (lf 59930564976683) (lf 16241680498)) (node (lf 10671546515) (lf 68723839311917) (lf 139104664395965) (lf 16241279043)) (node (lf 35736342749213) (lf 14564270217) (lf 3342675) (lf 35736342749213)) (node (lf 15637815465) (lf 1558296054712582170) (lf 13087473688) (lf 15637815465))) (node (node (lf 25840603750411) (lf 35737953558553) (lf 7718330419) (lf 16241279022)) (node (lf 50029859676187) (lf 7084401006900703232156) (lf 3522841) (lf 14630649946)) (node (lf 10805813401) (lf 7583948873) (lf 3457387) (lf 10805813401)) (node (lf 4094042157) (lf 139103053766869) (lf 10469531676) (lf 4094042157)))) (node (node (node (lf 1204359) (lf 62126769446953) (lf 13060808269526108487714) (lf 119857371365406)) (node (lf 10134659219) (lf 136902151184537) (lf 139104933028021) (lf 119859250413626)) (node (lf 120409073868939) (lf 680003) (lf 3522863) (lf 138554706460786)) (node (lf 1384611) (lf 14564368533) (lf 3539325) (lf 1384611))) (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 1859751) (lf 1597603)) (node (lf 1237015) (lf 102816283967642) (lf 136904835801273) (lf 136352327729216)) (node (lf 1288047087694594062) (lf 1026937276964864194) (lf 3547567) (lf 1288047087694594062)) (node (lf 819747502366670982) (lf 1777817) (lf 133050571571216) (lf 819747502366670982))) (node (node (lf 10403045515) (lf 3825655847) (lf 1630361895557480490) (lf 16912769148)) (node (lf 12282224791) (lf 106115557187741) (lf 139104060407996) (lf 16912449603)) (node (lf 18143888220177) (lf 120410282221707) (lf 3490139) (lf 18143888220177)) (node (lf 1400875) (lf 990912328639266970) (lf 15369175064) (lf 1400875))) (node (node (lf 43433863667727) (lf 66524816023605) (lf 133605898215603) (lf 105565330604086)) (node (lf 50029859659787) (lf 35737953509409) (lf 3490079) (lf 1876074)) (node (lf 106113677861009) (lf 12470512450370236071954) (lf 3285391) (lf 106113677861009)) (node (lf 15906218155) (lf 139103053766813) (lf 10469810204) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 105564995944616) (lf 893029) (lf 133051511095326)) (node (lf 14161207443) (lf 9150449853405433495704) (lf 9298276040562678857908) (lf 12483166266)) (node (lf 51131384602653) (lf 1728707) (lf 3359035) (lf 51131384602653)) (node (lf 1482921) (lf 14564253847) (lf 86871082516496) (lf 1482921))) (node (node (lf 13356032135) (lf 4094107701) (lf 1908841) (lf 14631067738)) (node (lf 87421443301523) (lf 35738222026781) (lf 136904768684216) (lf 14630469699)) (node (lf 87421577519247) (lf 13490512007) (lf 3293511) (lf 87421577519247)) (node (lf 7046766631) (lf 16711885013) (lf 86871619387416) (lf 7046766631))) (node (node (lf 13624369291) (lf 101717107957911) (lf 139104127393965) (lf 548910)) (node (lf 84628054252200188107210772) (lf 103916399599773) (lf 3326211) (lf 1876046)) (node (lf 88521357631633) (lf 14832738507) (lf 3260771) (lf 88521357631633)) (node (lf 58827026554891) (lf 1810525) (lf 136349643374616) (lf 58827026554891))) (node (node (lf 86871016292486) (lf 94300641405253634983526424) (lf 1099011914909499570) (lf 119858981978166)) (node (lf 102815008792731) (lf 1441187618644951072) (lf 3260709) (lf 16242221170)) (node (lf 7084274890716363292816) (lf 16309248211) (lf 3539313) (lf 7084274890716363292816)) (node (lf 12684992653) (lf 14832738461) (lf 133051376877596) (lf 12684992653)))) (node (node (node (lf 873787397950750854) (lf 102816619602099) (lf 1941733) (lf 1335342)) (node (lf 7748434236364146507923) (lf 1414163272303001626) (lf 205616728391734) (lf 12885450816)) (node (lf 121508719763613) (lf 1679555) (lf 3522875) (lf 121508719763613)) (node (lf 1876149) (lf 118761350283414) (lf 102264245534736) (lf 1876149))) (node (node (lf 110512261177481) (lf 12148170901) (lf 16712016073) (lf 1335402)) (node (lf 100615582834823) (lf 68723570860061) (lf 1711436585663037500) (lf 868419)) (node (lf 87421510402190) (lf 14564270279) (lf 3457359) (lf 87421510402190)) (node (lf 12416524455) (lf 136903761928345) (lf 100065759117336) (lf 12416524455))) (node (node (lf 1171471) (lf 828762948696850582) (lf 1657386792527921200) (lf 827438)) (node (lf 1269787) (lf 139101174472885) (lf 3514795) (lf 16643981390)) (node (lf 10805829777) (lf 14832738445) (lf 3211625) (lf 10805829777)) (node (lf 94569476931722) (lf 14832853205) (lf 10469359644) (lf 94569476931722))) (node (node (lf 792721505079378060) (lf 106115288719529) (lf 68727329415253) (lf 12214730806)) (node (lf 120407060603019) (lf 106115557105825) (lf 3211559) (lf 917610)) (node (lf 811043) (lf 8929206032956583854226) (lf 3424633) (lf 811043)) (node (lf 1360113478899384334) (lf 9298154428528259072156) (lf 10940039198) (lf 1360113478899384334))))) (node (node (node (node (lf 548871) (lf 35737416622097) (lf 1769632) (lf 10603749406)) (node (lf 5570224147) (lf 136901614297241) (lf 139104664576213) (lf 12482797626)) (node (lf 120407194820747) (lf 1597507) (lf 3408175) (lf 16643981424)) (node (lf 368681) (lf 14295916693) (lf 3391869) (lf 368681))) (node (node (lf 9597689991) (lf 133602945163411) (lf 1908903) (lf 12886237248)) (node (lf 954862087250813074) (lf 103366643826858) (lf 13872496542763149099064) (lf 12885770304)) (node (lf 8117414157133615890572) (lf 1745101) (lf 3473729) (lf 8117414157133615890572)) (node (lf 100616656707719) (lf 14564368537) (lf 119856431841296) (lf 100616656707719))) (node (node (lf 5033517067) (lf 16443220149) (lf 1630362445917470794) (lf 16643981347)) (node (lf 12282159251) (lf 68723839311901) (lf 139104597410012) (lf 16241942642)) (node (lf 18144022437905) (lf 1044953874296258696) (lf 3359067) (lf 18144022437905)) (node (lf 12416524425) (lf 1558295504352788506) (lf 10201186328) (lf 12416524425))) (node (node (lf 43432789794827) (lf 66524816023607) (lf 134706483716307) (lf 16643981358)) (node (lf 50029725442059) (lf 9298010295745849426076) (lf 3359007) (lf 133055537627226)) (node (lf 106113677893777) (lf 7583948817) (lf 3506539) (lf 106113677893777)) (node (lf 7315365933) (lf 121510733455517) (lf 13087506460) (lf 7315365933)))) (node (node (node (lf 1335431) (lf 62126769446929) (lf 1089996469384528034) (lf 15369224222)) (node (lf 12013707411) (lf 7084382990303170461848) (lf 9298276040563618513076) (lf 12483076154)) (node (lf 6862900449933387776138) (lf 811075) (lf 3162419) (lf 138555109113976)) (node (lf 1417379) (lf 16443482325) (lf 3383707) (lf 1417379))) (node (node (lf 13355835527) (lf 8929061900174174208146) (lf 15235342503) (lf 639011)) (node (lf 17044108140563) (lf 1548349) (lf 136905574121688) (lf 138551351017536)) (node (lf 1288047087694561294) (lf 1630279) (lf 3178821) (lf 1288047087694561294)) (node (lf 1384489) (lf 16711885001) (lf 136349106503696) (lf 1384489))) (node (node (lf 11476787339) (lf 3825655831) (lf 1941613) (lf 12214255662)) (node (lf 12282159239) (lf 139101174472891) (lf 1139544861982818492) (lf 16913031292)) (node (lf 35736342732825) (lf 112163810721930) (lf 3539291) (lf 35736342732825)) (node (lf 58827026571307) (lf 120960977617050) (lf 10201415704) (lf 58827026571307))) (node (node (lf 87420906365067) (lf 35737953443865) (lf 134156727894226) (lf 12214362166)) (node (lf 50031738740763) (lf 1441187618913452080) (lf 3522847) (lf 917605)) (node (lf 10805780625) (lf 14698586323) (lf 3375473) (lf 10805780625)) (node (lf 12685025453) (lf 16980353237) (lf 15369207836) (lf 12685025453)))) (node (node (node (lf 1597579) (lf 97318323159184) (lf 958565) (lf 136350046027806)) (node (lf 12013756563) (lf 9150449853405299277976) (lf 991347) (lf 133053390143546)) (node (lf 103914654638235) (lf 1859779) (lf 3391803) (lf 103914654638235)) (node (lf 1876137) (lf 14161600663) (lf 10939924496) (lf 1876137))) (node (node (lf 13745036271623) (lf 7852236853) (lf 66528037642313) (lf 1876003)) (node (lf 10268893331) (lf 68723839311931) (lf 1121530463204868280) (lf 14631329882)) (node (lf 87971601793174) (lf 1630343) (lf 3342663) (lf 87971601793174)) (node (lf 3825606697) (lf 16711885001) (lf 10200834072) (lf 3825606697))) (node (node (lf 13624500363) (lf 101717107859607) (lf 130307430383788) (lf 1597486)) (node (lf 84628054252200188107210760) (lf 139100906021037) (lf 3350935) (lf 868430)) (node (lf 10805829789) (lf 15906480331) (lf 3309923) (lf 10805829789)) (node (lf 58827831861259) (lf 51133398294557) (lf 138548666662936) (lf 58827831861259))) (node (node (lf 6493974569610265067656) (lf 106115288719541) (lf 133605831098546) (lf 12214640694)) (node (lf 102814874558611) (lf 11806208974138999439392) (lf 3309861) (lf 16643981413)) (node (lf 319523) (lf 14698569875) (lf 3277175) (lf 319523)) (node (lf 15906349229) (lf 16980353181) (lf 136349911810076) (lf 15906349229)))) (node (node (node (lf 1105927) (lf 133602945179827) (lf 2007269) (lf 12214255651)) (node (lf 15944596496403) (lf 1414163272302936090) (lf 2039929) (lf 13087801408)) (node (lf 6936696433977169445004) (lf 1745091) (lf 3350935) (lf 6936696433977169445004)) (node (lf 1026919682631073954) (lf 14497136790) (lf 105562780467216) (lf 1026919682631073954))) (node (node (lf 900812294652502150) (lf 16443154611) (lf 16712016041) (lf 917539)) (node (lf 10268893319) (lf 35738221977629) (lf 1711436585662906428) (lf 1597546)) (node (lf 1318945) (lf 15638012103) (lf 3539279) (lf 1318945)) (node (lf 15637749927) (lf 1794139) (lf 102264782405656) (lf 15637749927))) (node (node (lf 25840603766799) (lf 101167352037526) (lf 1990771) (lf 1876014)) (node (lf 17044376608787) (lf 106115557073053) (lf 3547567) (lf 16912449614)) (node (lf 12953329823) (lf 1062970472097464460) (lf 3342697) (lf 12953329823)) (node (lf 102266058326154) (lf 14832853197) (lf 100066027552796) (lf 102266058326154))) (node (node (lf 792721505079361672) (lf 106115288719513) (lf 68727597867061) (lf 133053121708086)) (node (lf 120409073885339) (lf 106115490054320) (lf 3309863) (lf 16241279082)) (node (lf 1368227) (lf 6241820755) (lf 3449251) (lf 1368227)) (node (lf 1360112928808026126) (lf 14832836769) (lf 10603577374) (lf 1360112928808026126))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446959) (lf 14765719712) (lf 13087522846)) (node (lf 3422773267) (lf 136902151184565) (lf 139104664576181) (lf 13087752250)) (node (lf 120409073901723) (lf 581699) (lf 3457327) (lf 16912449648)) (node (lf 434217) (lf 14832836821) (lf 3416479) (lf 434217))) (node (node (lf 13355786375) (lf 133603213598867) (lf 15637995687) (lf 548899)) (node (lf 954862087519248530) (lf 103366643826842) (lf 136905641238745) (lf 12885819456)) (node (lf 1302559) (lf 1876173) (lf 3506497) (lf 1302559)) (node (lf 12282306727) (lf 1777865) (lf 9664544784) (lf 12282306727))) (node (node (lf 10403029131) (lf 1499191) (lf 1630362445917470762) (lf 16644333688)) (node (lf 100615985488007) (lf 106115557187765) (lf 139104597409980) (lf 16643981379)) (node (lf 35736342749209) (lf 1663051) (lf 3391835) (lf 35736342749209)) (node (lf 15637881001) (lf 121510733439131) (lf 119856968712216) (lf 15637881001))) (node (node (lf 25840603750407) (lf 66524279136281) (lf 134706483716275) (lf 16912449582)) (node (lf 50031738724379) (lf 9298023808193998979228) (lf 3408159) (lf 136354072559706)) (node (lf 10805813393) (lf 7583899665) (lf 3539307) (lf 10805813393)) (node (lf 11879686315) (lf 139103053766861) (lf 10469621788) (lf 11879686315)))) (node (node (node (lf 1597575) (lf 106114751766673) (lf 827491) (lf 10604068894)) (node (lf 10403111059) (lf 9150449853405433594008) (lf 9150688575524852891828) (lf 15369453626)) (node (lf 8043492070650799079562) (lf 1630403) (lf 3309875) (lf 8043492070650799079562)) (node (lf 1482915) (lf 14832803989) (lf 83572547584016) (lf 1482915))) (node (node (lf 11208417415) (lf 1482805) (lf 1630375) (lf 1335374)) (node (lf 17044108140551) (lf 35738222026805) (lf 136905574121656) (lf 639043)) (node (lf 1288046537603203086) (lf 1468213065706651654) (lf 3195205) (lf 1288046537603203086)) (node (lf 3288670247) (lf 14564270233) (lf 138548129792016) (lf 3288670247))) (node (node (lf 13624270987) (lf 3691405351) (lf 68727060930667) (lf 12482723886)) (node (lf 6715326495144419672198) (lf 103916399665309) (lf 3162371) (lf 14630469710)) (node (lf 35736342732817) (lf 119860392116362) (lf 3318163) (lf 35736342732817)) (node (lf 58827831877675) (lf 120960977551514) (lf 10201464856) (lf 58827831877675))) (node (node (lf 87420906365063) (lf 66524816023593) (lf 134156727894194) (lf 13087719478)) (node (lf 87421711769747) (lf 1441187618913452064) (lf 3178789) (lf 1876080)) (node (lf 12953329817) (lf 16309199059) (lf 3457393) (lf 12953329817)) (node (lf 11879686285) (lf 14832803997) (lf 10469851164) (lf 11879686285)))) (node (node (node (lf 1335443) (lf 1466419) (lf 1876195) (lf 138549069316126)) (node (lf 14161240211) (lf 1531963) (lf 991287) (lf 136351925076026)) (node (lf 121506840682651) (lf 11953940565911115726914) (lf 3473723) (lf 121506840682651)) (node (lf 1482925) (lf 14497235142) (lf 9664053264) (lf 1482925))) (node (node (lf 40133852274697) (lf 12416622771) (lf 66528037642281) (lf 1876131)) (node (lf 100615985504407) (lf 68723570860085) (lf 2072701) (lf 1876035)) (node (lf 87971601793166) (lf 598087) (lf 3359055) (lf 87971601793166)) (node (lf 7046897705) (lf 14564270233) (lf 10939990040) (lf 7046897705))) (node (node (lf 112709673787531) (lf 101167352135846) (lf 7584194665) (lf 639022)) (node (lf 119307817394325) (lf 139100906021021) (lf 3416479) (lf 917582)) (node (lf 10805829785) (lf 13758980237) (lf 3342691) (lf 10805829785)) (node (lf 90068884532266470469812234) (lf 51133398229021) (lf 86871887822876) (lf 90068884532266470469812234))) (node (node (lf 720655664502898824) (lf 101717107974297) (lf 2007157) (lf 15369420854)) (node (lf 120407060603027) (lf 106115557171377) (lf 3326245) (lf 16644874360)) (node (lf 352291) (lf 16309182611) (lf 3309943) (lf 352291)) (node (lf 1360113478899417126) (lf 139103053717661) (lf 138548935098396) (lf 1360113478899417126)))) (node (node (node (lf 1543626759) (lf 133603213615283) (lf 1908963) (lf 12215148598)) (node (lf 46731190542357) (lf 1414162721943142426) (lf 8121131113) (lf 12885540928)) (node (lf 8117288054694580748428) (lf 1679561) (lf 3375425) (lf 8117288054694580748428)) (node (lf 1368103) (lf 14094483606) (lf 9664225296) (lf 1368103))) (node (node (lf 1138699) (lf 12685090997) (lf 15638012073) (lf 1335408)) (node (lf 12282175639) (lf 68723839311925) (lf 1711436585126035516) (lf 917571)) (node (lf 18144022470681) (lf 13490512009) (lf 3277139) (lf 18144022470681)) (node (lf 12416589993) (lf 1558296054712647754) (lf 105563317338136) (lf 12416589993))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 7852679219) (lf 868398)) (node (lf 17044376608779) (lf 139101174472877) (lf 3383707) (lf 15369715802)) (node (lf 88521223381137) (lf 1504245711217672206) (lf 3359083) (lf 88521223381137)) (node (lf 4094009387) (lf 16980353243) (lf 102265050841116) (lf 4094009387))) (node (node (lf 1204243) (lf 136902151184567) (lf 139104933028083) (lf 136351656640566)) (node (lf 102815008776339) (lf 106115490054304) (lf 3162411) (lf 16643981418)) (node (lf 1400995) (lf 14564368595) (lf 3187075) (lf 1400995)) (node (lf 1450033) (lf 1802456) (lf 100066161770526) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 1859683) (lf 10603839518)) (node (lf 5570453523) (lf 136902151184553) (lf 139104933028053) (lf 12482887738)) (node (lf 120409073868947) (lf 614467) (lf 3506479) (lf 136355683172466)) (node (lf 10773348927599370633250) (lf 16443449557) (lf 3473789) (lf 10773348927599370633250))) (node (node (lf 10134610055) (lf 6863008549520194945170) (lf 1859783) (lf 1335363)) (node (lf 954862087519273109) (lf 103366643761306) (lf 136905641107641) (lf 133053792796736)) (node (lf 1288047087694594070) (lf 1876181) (lf 3522881) (lf 1288047087694594070)) (node (lf 12282290311) (lf 2040025) (lf 9664593936) (lf 12282290311))) (node (node (lf 11476770955) (lf 3825655859) (lf 1630362445917274154) (lf 16912449571)) (node (lf 10671546503) (lf 106115557187757) (lf 139104597278908) (lf 16644595832)) (node (lf 35736342749201) (lf 58829979639883) (lf 3473755) (lf 35736342749201)) (node (lf 8560118009301034123400) (lf 120960977617098) (lf 10201374744) (lf 8560118009301034123400))) (node (node (lf 43432789794823) (lf 35737953542169) (lf 134706483585203) (lf 102266795671606)) (node (lf 50029859659795) (lf 1581121) (lf 3473695) (lf 138553095848026)) (node (lf 12953329821) (lf 1728595) (lf 3260781) (lf 12953329821)) (node (lf 12684992683) (lf 121510733389981) (lf 119857237147676) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 106114751733905) (lf 860261) (lf 10604118046)) (node (lf 12013723795) (lf 9150418326558640242840) (lf 9298262528114529304756) (lf 12483117114)) (node (lf 8043618171440365453450) (lf 1663171) (lf 3211577) (lf 8043618171440365453450)) (node (lf 1417385) (lf 14564352151) (lf 85771570872336) (lf 1417385))) (node (node (lf 13355901063) (lf 4094074931) (lf 127558517047462) (lf 14630469667)) (node (lf 30238650343447) (lf 35738222026797) (lf 136905573990584) (lf 1597518)) (node (lf 88521357615255) (lf 1646791) (lf 3293509) (lf 88521357615255)) (node (lf 3825541159) (lf 16711884953) (lf 85772107743256) (lf 3825541159))) (node (node (lf 11476885643) (lf 3691307031) (lf 110016824881924623227781164) (lf 12885426222)) (node (lf 1253401) (lf 139100906021045) (lf 3293443) (lf 827470)) (node (lf 35736342700049) (lf 1679437) (lf 3514795) (lf 35736342700049)) (node (lf 58827831894059) (lf 120410617757850) (lf 133051108442136) (lf 58827831894059))) (node (node (lf 79174434898054) (lf 66524816023577) (lf 134156727763122) (lf 12214452278)) (node (lf 87421711769739) (lf 1441187618913386528) (lf 3195173) (lf 16241279077)) (node (lf 12953329809) (lf 133605361361107) (lf 3482023) (lf 12953329809)) (node (lf 15906250925) (lf 16980353229) (lf 10469900316) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 92487031301390908245950482) (lf 1908965) (lf 376867)) (node (lf 14161436819) (lf 1414163272303001642) (lf 942135) (lf 138550948364346)) (node (lf 103914654638229) (lf 1646787) (lf 3506491) (lf 103914654638229)) (node (lf 1876141) (lf 14497235094) (lf 100065222246416) (lf 1876141))) (node (node (lf 92918464454791) (lf 12685058227) (lf 13282196222757233557544) (lf 868387)) (node (lf 10671562903) (lf 68723570860077) (lf 1711436585663037532) (lf 1876163)) (node (lf 87971601760398) (lf 860233) (lf 3408207) (lf 87971601760398)) (node (lf 11879653543) (lf 16711884953) (lf 10200924184) (lf 11879653543))) (node (node (lf 112710479093899) (lf 101167352135830) (lf 7584194609) (lf 14630469678)) (node (lf 7969822190145161576596) (lf 106115557138589) (lf 3482023) (lf 16241279054)) (node (lf 106113677910161) (lf 15906611405) (lf 3178857) (lf 106113677910161)) (node (lf 102815948431499) (lf 68725718605853) (lf 10940022812) (lf 102815948431499))) (node (node (lf 792713258540826760) (lf 136901614297269) (lf 68727597867123) (lf 12214681654)) (node (lf 102814874558603) (lf 106115557171361) (lf 3162407) (lf 16913309820)) (node (lf 417827) (lf 133605361344659) (lf 3342711) (lf 417827)) (node (lf 1360113478899417102) (lf 139103053652125) (lf 10603487262) (lf 1360113478899417102)))) (node (node (node (lf 2617368583) (lf 102816619585683) (lf 15638225095) (lf 12482723875)) (node (lf 86321931657363) (lf 103916399648923) (lf 8121131065) (lf 119859653066816)) (node (lf 8117414157133615939732) (lf 1745097) (lf 3408193) (lf 8117414157133615939732)) (node (lf 30239724216359) (lf 1777753) (lf 13087408144) (lf 30239724216359))) (node (node (lf 1812062219) (lf 16443187381) (lf 1117020815994978472) (lf 16241279011)) (node (lf 100615985488019) (lf 35738221912093) (lf 139104664527037) (lf 1597552)) (node (lf 18144022470673) (lf 15638143177) (lf 3293523) (lf 18144022470673)) (node (lf 11879653513) (lf 1558296054712647706) (lf 10201096216) (lf 11879653513))) (node (node (lf 43433863553039) (lf 1515577) (lf 64329148424243) (lf 917550)) (node (lf 32437673631771) (lf 139101174472861) (lf 3375385) (lf 14630600794)) (node (lf 106113677893785) (lf 7583948877) (lf 3391851) (lf 106113677893785)) (node (lf 7315234859) (lf 14832853149) (lf 105563585773596) (lf 7315234859))) (node (node (lf 5570207763) (lf 101717107875993) (lf 136905641320661) (lf 138550679928886)) (node (lf 120407194820755) (lf 106115489988768) (lf 3309867) (lf 16912449642)) (node (lf 1466531) (lf 14832804051) (lf 3219847) (lf 1466531)) (node (lf 35737416622125) (lf 14765719712) (lf 102265185058846) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193a386c3710729 0x166a387c2070416 0x1c3e3878595040a 0x1474388c58b09c5) (w 0x147238ac1270e27 0x1c4c17747178b16 0x1c6e07581268e33 0x1492293c4db0a4d)) (q (w 0x149627482f109b2 0xca22bcc57b0af1 0x162c28043ad875a 0x14462c585108af7) (w 0x13aa280c7170a01 0x81417844eb89b6 0x14142b784e68e3b 0x1c8615885ee8e3f))) (q (q (w 0x19e2391c0eb0251 0x73c0fb4725834a 0x5fc11280188e4f 0x13b42be850a8e53) (w 0x4e2285c187042e 0xacc175472b8192 0x1cbe11f84908e5b 0x89a398c71f0251)) (q (w 0x7a42624733846a 0x144428e473583ce 0x1ce60ad81368e6f 0x1cee34f83dd0d55) (w 0x4aa39ec3af0961 0x100a39fc2ef0e26 0xedc2014741876a 0x1d1605b81368e87)))) (q (q (q (w 0x16023a3c0b70265 0x15bc29c474989ba 0xa241db84b28a73 0x12ce20b841b0dea) (w 0x147a271c74909c5 0x150a3a4c5830b0a 0x136428b474b8b16 0x1d3e2c285128e9b)) (q (w 0x1d342a4475189ca 0x1acc31880188e9b 0x1d4e3a585808c63 0x1d5632486cb0031) (w 0x188e34d86230031 0x188634286210031 0x1d5e1f783eb0651 0x10021d1c3a30759))) (q (q (w 0x135c28243ad87ba 0x1d6629181f90a0b 0x106420d82e10989 0x42a3adc1970332) (w 0x623aec013002e 0xc441e346358c6a 0x85414c475f861e 0x1b6424a866e8ec3)) (q (w 0x19b430e80188ec7 0x142626d85088c3b 0x160a3b2c3e50651 0x136427445838b0a) (w 0x6ee0dd819a89b3 0x61c287857f09dd 0x106420d84c489d3 0x1bdc324819a8a1f))))) (q (q (q (q (w 0x17f424a86128c93 0x61c26984f48ecf 0x3f4058813289a7 0x13d623e84ae8163) (w 0xb1c17d81e50545 0x106c24081ba8ed3 0x6ee0bd84af0962 0xa923b5c41b08d9)) (q (w 0x12c154476d8596 0x1dc608081350edf 0x9723b9c373072d 0x18c23bac17b02fe) (w 0x1dde082810101fa 0x1de618683110739 0x1dee33484950d51 0xbba3bec47d08d9))) (q (q (w 0x3fc099477f8eb2 0x14d62c585348f03 0x12aa3c1c5850a89 0x14e4273478588fa) (w 0x90c0e0819a8f0f 0x1e260f584af0962 0x1e240bd817f04a9 0xc0424d83b70966)) (q (w 0x12ce13d816d05fa 0x1e2615982b10be9 0x1e2e2f882b10d25 0x1e362ec82c30cc9) (w 0x9c23c7c5250255 0x194c00c427189d2 0x1dd400c44e98c32 0x18b400c46198ef2)))) (q (q (q (w 0x8e4052462d8d5e 0x105420d846a814b 0x7e438f812a8473 0xb1410c82a28eeb) (w 0x105c20d84ac8f23 0x135e26b856c8f27 0xa6a2aec58b0ab9 0xa322b6c2b9039e)) (q (w 0xa3a146c2910322 0xbc2148c18f032a 0x12c039458b8eb2 0x1d241764073808e) (w 0x1e5e11e82e28f2b 0x1e6611a823d0549 0x13b4266c57d0999 0x168a3cdc187000a))) (q (q (w 0x1dde082877700da 0xbba3cec1cf03f5 0x140a3cfc1f70a02 0x1e8e28987a18b0a) (w 0x98e13082630ba1 0xa6a3d2c73705d9 0x73c33147378e6e 0x4141e547a78d2a)) (q (w 0x136e26d85188f53 0x1d9228cc5110b01 0x1eae1e3876587c2 0x15823d6c3870919) (w 0x1ec628a87af8ade 0x1ece26482430985 0xa6a3dac1cf088d 0x1ede22387b18f62)))))) (q (q (q (q (q (w 0xa6a3dcc5850abd 0x135626a82ab0a26 0x1322289c7a10abd 0xc441e7455f8716) (w 0x56c09947a1861e 0x1ef61ee83fc8f77 0x169a3dfc34100f5 0x8143e0c65f0406)) (q (w 0x1f0638787c08f87 0x1aa23e2c44d0979 0x132435547c784ca 0xdf41bf83fc8f93) (w 0x1f361b186a48f97 0xca23e7c371079d 0xc41ce47d187b6 0xe1419447d3805a))) (q (q (w 0x1f5e1b1859a8fab 0xe9419447d98d4a 0x7ac17047db8742 0x1f7e0a984008fbb) (w 0xa4a3f0c3b30651 0x73c34047e3831e 0x12c411f848e8fcb 0xf643e847e78956)) (q (w 0x17042da80188fd3 0x1fae1d384028b6b 0x84c180823d05fd 0x12f23f6c191032a) (w 0x1d226ec4dd0b02 0x1ac03c820f0076 0x14266852a8fdf 0xd401984cd862a)))) (q (q (q (w 0x344069809d0136 0x8dc17e40338292 0x124201ac733044e 0x6204dc4c10486) (w 0x6f4147409d8312 0x1f9a069c2ff05fa 0x4d20c4c4ab0836 0x23439c428f80d6)) (q (w 0x884154452b826a 0x1fc616382a68e67 0x4d23f9c3870985 0x9723fac06b02b2) (w 0xdc41cb47f78442 0x1fee1c5846a8ff3 0x12ba058c1550161 0xe5a3fec4ab038a))) (q (q (w 0x1da3ffc39d0672 0xd441e5480186b2 0xa7c0854803879e 0x88423948058126) (w 0x16162c284e4900f 0x1002404c7510251 0xe9c1cb480b82de 0x203e0f984c2901b)) (q (w 0xf2c1e380510695 0x204e16182ec9023 0x205611d84670919 0x13761de84dd0a85) (w 0xea40bc44d0885 0xbf2012c025067a 0x16142a2415f82be 0x3ac1e0871b067b))))) (q (q (q (q (w 0x16161d887e08a8b 0x1f861a380e10781 0xef42b0856f0a8d 0x49a2b0c3470892) (w 0x4fc2d7456f81be 0x8c01d48198b1a 0x1162011c07b00f2 0x884236407b8412)) (q (w 0x1ee21a807a9037 0x95221ac2d50bb1 0x1d2425e481d88ca 0x20860b58402903f) (w 0xe5a411c5271025 0xa62412c395005e 0xa8c32648278572 0xff2414c2ab0572))) (q (q (w 0xd8c2ca482b874e 0x20be13c8254905b 0x130a019c0330b29 0x3ac14e483188fa) (w 0x10040b285949067 0x3ac1e0483586c6 0x14be2978314906f 0x124241cc40708d5)) (q (w 0x20ee23584730476 0x193241ec15b0805 0x10d607580e1086a 0x150a2a4c54f0a91) (w 0xf8426145438e2e 0x10041c2840287c3 0x1c5e16482a48a9f 0x4da41fc7570985)))) (q (q (q (w 0x1652420c1330092 0x4a2421c64f02de 0x9f4257484580ba 0x22e04580a4908f) (w 0x6a2052c17f0455 0x106c24641a982f6 0x123620d848e8457 0x8a2205c1810815)) (q (w 0xc441bc422982fe 0x7660be81d886f3 0x89a245c41b0915 0x106c397422782fe) (w 0x124620d8490891f 0x114a0edc17d03b5 0xc3c1a544538832 0xd36187834c8697))) (q (q (w 0x1f0221fc417087d 0x106c3d6472f85ce 0x1f0620d88148f5b 0xcb204dc38b0135) (w 0x5d40ea432d860a 0x10de207843683ab 0x113a10bc177042d 0xc241b4444f8822)) (q (w 0x6860b981a086d3 0xd2204c1790811 0x5dc285403582fe 0x20561f683fc8a17) (w 0x12267c4cf0009 0x13b40c3400589a2 0x13b6277818689a3 0x61a277c4f1030d))))))) (q (q (q (q (q (q (w 0x14b418a418789e6 0x13c62b98498862b 0x1262279c5750931 0x14a427044998aee) (w 0x13de2be84f689c3 0x13b227ec57d09f9 0x15fc18a44ed8afe 0x14a62b48550862b)) (q (w 0x13ba296c5690acd 0x153429844ef8ad2 0x14fe2a6853e8a63 0x14ba267c54d099d) (w 0x146c002452f8a9a 0x5ee0bd8018800b 0x620c6c18d0031 0x5f400c41818302))) (q (q (w 0x5fe0bf801882fb 0x620c5c18b0031 0x17e400c451b8c4e 0x154632080188a9b) (w 0x622b3c63d0031 0x191400c45698bae 0x15d631c80188ae7 0x66a00cc5930031)) (q (w 0x440cd400b8016 0x5600a819a8023 0x10220cdc6290335 0x18d2204c40d0616) (w 0x105420545778d6e 0x15f61c087c08817 0x60204dc41b0135 0xc0c28d41818626)))) (q (q (q (w 0x66e35b819a8a37 0x15422a6c6050a99 0x1afc2b345518d86 0x15a62f185688acf) (w 0x15d22b9c6c70ae5 0x167c00c45758d76 0x15fe3a782988033 0x5fa2c9c0e5104d)) (q (w 0x10022ebc0110016 0xf4420045f987e2 0x18a615882ec8c4f 0x76231ac04f03b1) (w 0x18e615482a503ce 0x4a231ec00f012a 0x15fc2724641867a 0x19161bf87fa8aff))) (q (q (w 0x1ade236838108e5 0x1aee1ae87870251 0xdfc32284270729 0xe841fe47c1870a) (w 0x194c32d83290f82 0x131c0f984528ff7 0x212616084d2904f 0x39425e87530781)) (q (w 0xbfa425c2b907ae 0x138c25e484d85b6 0x213e1eb87e089c7 0xf0c22183671071) (w 0x21460ac882c9073 0xb0c42148538806 0x160409484bd00ba 0x1f842a5874b09d6))))) (q (q (q (q (w 0x113442985fb01c2 0x17641e884030276 0xff432f884387e2 0x20b60b2882c90a7) (w 0x195432e88530ff5 0x192c110882890a7 0xca414c4bd0392 0x159413287f509c2)) (q (w 0x30440b864b09d2 0x101c01380a90192 0x38c41d81350266 0xef41e0836701b2) (w 0x185c32886590cb6 0x198c25a834f0646 0x38e20384728067 0x48404482410145))) (q (q (w 0x20d2044c133023a 0x155208ec5d907e2 0x18c0558409000a 0x4a4093881700ce) (w 0x152c2a384eb0f5e 0xf5c07087e1027a 0x5942004067868e 0x19c08e426587e2)) (q (w 0x185c32883a90b6e 0x19e32e865f08b6 0x20a2270c04b03b1 0x1ebc2c08447092a) (w 0x16dc01985470e96 0x21441d383a90cc6 0xe7c1eb884b0c9a 0x19741a3865f089a)))) (q (q (q (w 0x1fec42980670bf6 0x195432f87fb023a 0x19e1a386548067 0x11ba08ec8090535) (w 0xd8c32a480986ce 0x20a62fd81590b2a 0xa9415184510c69 0x197a41ac3ef0992)) (q (w 0x202c2ca865506c6 0x1332429c3ef10a3 0x74055837b0866 0xf041e184a300c6) (w 0x1d2c2bc8129024e 0xbb428e85210e22 0x132423a82ab086a 0x196432d8653107e))) (q (q (w 0xfbc1a786170ca2 0x9bc3fd80330cca 0x1d2c2ae8838803b 0xaac25f82ed0a3a) (w 0x88441a434f8896 0x8541b380e28867 0xa641e1844301c7 0x1474288874b0aba)) (q (w 0x10cc32682b105da 0x3841a784950c96 0x74225882d0bb2 0x4ec1cf80670caa) (w 0x214c327826f0802 0xea42db86630cba 0x19943fd83ef07fa 0x197c414865f0066)))))) (q (q (q (q (q (w 0x19943fd83ef0802 0x19941f7882b0066 0x95a00ec7fb0066 0x212a019c223017e) (w 0xb2c2644067889a 0x10ce1ed8850869f 0x20b42b288230bb1 0x197c327813b102e)) (q (w 0x196c332883b080e 0x115422144358cba 0x11564028473080e 0x3fc1ce833309d1) (w 0x115432f412f825e 0x15742bc84a3025e 0x44c176851d0a42 0x20fc26484750556))) (q (q (w 0xd241a98655086a 0x200c1e3826f068a 0x193c1d483710b6e 0xff409d839f0866) (w 0x197432d86530802 0x7432b83db0646 0x20aa097c6630ff6 0x195c097843387b6)) (q (w 0xe7200ec7fb003a 0xccc1ce412f86ea 0x7f415582fe886b 0x128e2c184ba88ab) (w 0x198a266c753077d 0x74274c6610926 0x11341a384dc8a43 0x12ac210839489bb)))) (q (q (q (w 0xca41c5837f070a 0x15e629086530cb6 0x12ea30bc33d077d 0x133615c80e5099a) (w 0xbce2c4852705e5 0x12ec2c9845f077d 0x193638982ec88bf 0x15e41fe4659824e)) (q (w 0x1fee03681368af3 0x13323a2c1550e89 0x7ac10944cd87ae 0x15e2411c30105fa) (w 0x194c32d83290762 0x209c26143b18a42 0x117a243c4870a43 0xefa22fc3d701ca))) (q (q (w 0x8aa2bcc0e107ae 0x9ec0af48278486 0x20a6015839c82bf 0x209e26188270991) (w 0x113e22181df089d 0xca241ac0b7072d 0x1fca1fac3f507ee 0xde21fbc827070a)) (q (w 0x1fce1cd83950122 0xdb61c3836d08d5 0x11b241cc0bd0735 0x32c21a483f890a) (w 0x214e269855a90a3 0x97242ac32f0729 0x69c3fb4857834e 0x216e16582a690b3))))) (q (q (q (q (w 0xe6a42ec2430921 0x8dc114485f8666 0x1322430c2a9054e 0x24c12b429f853e) (w 0x21960b3840090c7 0x826104826d0e59 0x1fca31ec0970c79 0xff2433c31f065e)) (q (w 0x21a6274801d074a 0x13a400e83a50805 0x21b61b8885490d7 0x197c436882d07f1) (w 0xc7c1d2886910d6 0x20b6274801d063a 0x952436c3450799 0x185c093486f8442))) (q (q (w 0x2a406485fb01c2 0xcbc1ca839b06ce 0x7433184950c96 0xfec1e8813b09d2) (w 0x195c1f985d910d6 0x13a6416886907ba 0xf8e1f383e30651 0xe6a1f3c0c710bd)) (q (w 0x9f417d43318662 0x96c11a80a48bb3 0x17ee06281a704ba 0x1f9a30bc0cb10bd) (w 0x10e43f3464b8716 0x20b615982ec8fcf 0x10961cd842504b5 0xbba434c0f50795)))) (q (q (q (w 0x94c0d4486b8566 0xe6c217802d0372 0x21c619782538962 0xa8c15380930451) (w 0xf6c3f383b090e7 0x13a432b83fd07b2 0xe9c32b87bd0cb6 0x87c12e465789d2)) (q (w 0x21d613b84ae8f7b 0x10ec43bc2810961 0xc7c19183b090f3 0x21f61e883fc90f7) (w 0x20aa43fc7571055 0x1f9c1d8865f1086 0x13a432b865d0cb6 0x21fa1d8c66510f6))) (q (q (w 0x194c1dd865b10ce 0xe9c1d884e90cae 0x120443a43b189d2 0x195e3ca84ba8ca7) (w 0x12aa32dc37708e5 0x2bc093465d8872 0xd5c1a983c68f2b 0x210e1f288308fcf)) (q (w 0x21d61b887e70b09 0x210a43dc2210549 0x72421c58510ea 0x21d627483b10872) (w 0x195a43fc2c705f5 0x5940b7864f0f1a 0xd8c2ca84030276 0x97c25584750cca)))))))) (q (q (q (q (q (q (q (w 0x741d988750962 0x21f432f84e90762 0x13a41d8801d0766 0x197c23e865c8cbf) (w 0x13a41d8801d0766 0x117e15c845e8763 0x4b2243c4870651 0x2a409544e981d6)) (q (w 0x197e13e82fc8cbb 0xe5a1a8c3510fa9 0xe5a332c3750186 0xec432a478d86ea) (w 0x19561bb88688763 0x12b21bec37d06f1 0x114a434c43b0502 0x2fc09948758646))) (q (q (w 0x220e3a6829a9103 0x1d5a442c489095d 0x221e20184010766 0x12c2320c641109d) (w 0x7bc2624889850e 0x22361c3848c9117 0x3941df488f895a 0xb4048817a9123)) (q (w 0x224e1d4839a8123 0x19bc44ac3630b2d 0x2266137867c912f 0x19fa44dc04f02f9) (w 0xd1c338489d8586 0x228628081f6913f 0x39e07380e9099d 0x228e1f883ed0651)))) (q (q (q (w 0x8040c348a587fa 0x4430e420183fe 0x176a453c675002a 0x22761f883ef113a) (w 0x229a454c0fb054d 0xe143e848a78016 0x3c40a981348fa3 0x40407e861c9157)) (q (w 0x229e33a88a6915b 0xa92426c20d1099 0x3cc08f48af844a 0x22ce16b82fc9163) (w 0x196a050c0a11161 0x196e336861d0e52 0x1ca615380930545 0x4a2458c8950cf1))) (q (q (w 0x14643e248b581c2 0xf2a28cc2b90ada 0xb0c2ea48b78eca 0x192e32584aa9173) (w 0x22ee1ca80910735 0x22f6047802702fd 0xf2a3d8c7b10891 0xbba1c2c329070a)) (q (w 0x8dc17248bf8e6e 0x230e047817e9183 0x11cc235823b044d 0x1e060608780918b) (w 0x11ca463c37108e5 0x23261b8846b0476 0x11ca0eec1dd0f35 0x1e6e1b888c9044e))))) (q (q (q (q (w 0xbba1c2c8030709 0xa5a465c2b1029a 0x144c22348cd8f46 0x233e06081328a27) (w 0x4d2468c0c10b69 0xcbc19448d38206 0x235e103859891ab 0x134246cc7930de9)) (q (w 0x14040fa44d189fa 0xe5c197838489fb 0xe6a46dc779073a 0x80c43548dd865e) (w 0x95406288c291bf 0x16409b48e184b6 0x239622884c891c7 0x239e34383630b31))) (q (q (w 0x23a602f80690b21 0x23a4303805b0b41 0x115e22b81f691d3 0x4ca475c2050f1d) (w 0x37c2f248ed81e2 0x17ba477c6870c0e 0x23c6348860f01be 0x23ce34e80690c01)) (q (w 0x1bc4008800b0aa1 0x44005862091eb 0x41415446218d1a 0x188600a862091ef) (w 0xde247cc3630c0d 0x153247dc3c506fe 0x54305800b0022 0xbcc3e248fd8c16)))) (q (q (q (w 0xbce161814d07ae 0x188a47fc3630b21 0xd8c34e4901802a 0x4448049038b36) (w 0x123a480c6a10016 0x188a482c46d0d6e 0xa8a483c0fd0202 0x157c1154909847a)) (q (w 0x1cd639a81d88abf 0xe2c26481e908a5 0x97239ac7350646 0x8d4484490b8126) (w 0x122e2af848a846b 0x159a2afc155026d 0xdc4087490986c6 0x243e4738690921b))) (q (q (w 0x155626985550811 0x100a488c0ed119d 0x3f446749138fb6 0xd2e401834a919f) (w 0x32430c4915879e 0x24661a987da922f 0x324035806d0c31 0x247603781389237)) (q (w 0x40409a804b054d 0x4d445e82a4923f 0x248623e84c4917b 0xbf245ec91f1179) (w 0xd5c2294923858a 0x24961b185cc88a7 0x1be2404c4751011 0x17ba493c5a506c6)))))) (q (q (q (q (q (w 0x1b32494c58f06c6 0x24ae2d186e106c6 0x24b618e831f07f1 0x1134306492f8802) (w 0x131422984c69263 0xe5c41280cc88a7 0x24d609d84029267 0x100a49bc04f0549)) (q (w 0xb54454493982de 0x24ee16582fa9153 0x1842085c0510215 0x182249ec5fd092e) (w 0xd1c1e0493f868e 0x250e07d83ca9283 0x12a40e2833f087d 0x6840c28216838b))) (q (q (w 0x21426784fb0a1a 0x7dc14b829b003e 0x14742bd851103ea 0xa6a042c1cf05d6) (w 0x15ec28881f7007e 0x73c17580850a3a 0x2160e78444807f 0xca20c2c37508e5)) (q (w 0x5b420142178872 0x12a613e887e888b 0x12c2286c27d04a9 0x9e4180494584fa) (w 0x2fc4858880928f 0x252647c860e9217 0xf261ed83490791 0x96c12a808f0149)))) (q (q (q (w 0xb6c16b88fc814b 0xe8e1d184029297 0x1cac08080fd0c31 0x4f43ca494d8192) (w 0xe5419d84b08f2b 0xc5400181a0929f 0x10dc2ab855909ee 0x1002001c40f0362)) (q (w 0xfc41d1431587be 0x155e034866e89ef 0x10022acc3a50fa1 0xc4c20547d182b2) (w 0x24618880908817 0xd4247dc09511f5 0x120c1f0430f861e 0x28616680a086a3))) (q (q (w 0x253a1f0c0150bad 0x1d7c40845d78756 0x20ee11c883a929f 0x1fba2fdc0090bf5) (w 0x1e841c247ef800e 0xf860cd83e0870b 0xbca3f7c1570fdd 0xa4443f42f38416)) (q (w 0x188634686208523 0x254635b849108d9 0x195a414c0271051 0xb6417d49538586) (w 0xd1c425495584e6 0x256611b825692af 0x22024adc02704b5 0x5bc47f495d81da))))) (q (q (q (q (w 0x25264a4859092bf 0x1b644b0c3630b55 0x25960b7859092c7 0x218e05f88631101) (w 0x4ca4b3c95f0c0d 0x214c21b4969816a 0x25ae214846c90a7 0x25b6256823b04ad)) (q (w 0x2c00880150ae5 0x3243bc496f8dea 0x25ce1a383c292e3 0xe5a4bac3470891) (w 0x1d4c25d49778702 0x23415249798af2 0x18d631a82a492f7 0x1e4616281950f22))) (q (q (w 0x24124bec0bd04ad 0x694437497f8442 0x260e1f887da9303 0x26162d483630dad) (w 0x540c049878e02 0x262620a800b0022 0x5ea4c5c21907c1 0x66c008898d802a)) (q (w 0x26461b1858e931f 0x16424c9c58507f9 0xdc423548f991f2 0x265e1b88824932b) (w 0x36e06e80db0009 0xa8a4ccc0ad0009 0x3cc150499b8442 0xb412b42a18592)))) (q (q (q (w 0x1532016c22110de 0x122c262499d8092 0x15f447d84c68917 0x1de419c87d4933f) (w 0x8aa19cc397073a 0x1f56229848b10ea 0x123243ac02912b5 0x2672246c2210432)) (q (w 0x7bc245495b804e 0x81c2c8499d8faa 0x268e06182569343 0x95c12d81a51315) (w 0xefc40484ba934b 0x223e44789449013 0x12c24a2c0cb04b5 0x12b2446c4ad111a))) (q (q (w 0xa144c44287850e 0xa92143c4ad050e 0x14c3e749a7859e 0x31c46849a9809e) (w 0x4400a85b49357 0x26b62e4800b0b92 0x15d2407c80f098d 0x1ba400a80110016)) (q (w 0x54005817c935f 0x9e44c489509363 0x2c31649b384fa 0x26d636880150022) (w 0x1c8c4dbc0df0bcd 0x144c39349b98252 0x37c2f64513839e 0x1d3c14b8299039e))))))) (q (q (q (q (q (q (w 0x12b24ddc9b909ca 0x73c3db49bd88fa 0x26de07589b68f6f 0x15124dfc4970c39) (w 0xb2c1514545868e 0x270e02f86d69383 0x271633381cf0ced 0x271e07280eb0ba9)) (q (w 0x1c8a4e4c0e10bb9 0xbf24e5c1f70e3e 0x5447a49cd85b2 0x273e249869491eb) (w 0x1bf24e8c05b1395 0x1b924e9c6fb0926 0xdc446d49d58926 0xcec19f870c93af))) (q (q (w 0x191420f870c93b3 0x1f3c4ec8329061e 0xdc41e588030f42 0x2766034835c861f) (w 0x123a4edc15705fd 0x81417749dd870e 0x9840a282ec93bf 0x10de0d8843693c3)) (q (w 0x1dd2444c43b1111 0x1a427449e380d2 0x80c02d878e93cb 0x106c20b84aa93cf) (w 0x1f0c38786a493d3 0x207e40f872c8f87 0x20ea108c1bd0421 0x27ae18983110636)))) (q (q (q (w 0x27b616381d71335 0x25e616183d712f1 0xbfa4f7c22108dd 0x5543a049f1841a) (w 0x1f8e0ca87e28e83 0x137a441c8830781 0x1d8412e44df8e22 0x27d602d812893e7)) (q (w 0x27424fbc15b0269 0xaf442449d1839e 0x22f645e81329093 0x1552466c8cd03e9) (w 0x68223bc47708f6 0x7e0fa81f7003e 0xe8a147c0ef051d 0x11041e0447b84ca))) (q (q (w 0x1e0c4044441897a 0x1d4409645558b06 0xa1425748098536 0xcf43f044818902) (w 0x27ee388812893f3 0x27f61f981610801 0x48a4ffc0df0531 0x11f426341238712)) (q (w 0xbb412382989403 0x7d412682969407 0x28161a387b6849b 0x9362bd85110499) (w 0x1cb412382491199 0x91e159824d0a3a 0xfc4126c5850805 0x184267472d8802))))) (q (q (q (q (w 0x5bc443406180ca 0x281e205842e919b 0x95a504c71f03ed 0x73c14b4a0b920a) (w 0x280419f83f4852f 0x20fa19fc4f5137a 0x128422c4a0d8436 0x122624484528943)) (q (w 0xa0c21c83b90961 0x8dc11e82548773 0x127624e8458941f 0x1552508c0690e45) (w 0xd1c3da4a1387ae 0x28561f987de8f6b 0x272a50bc7ad07f9 0x5ac2004a1980d2))) (q (q (w 0x1c9c3d1829a9437 0x79c17247a3839e 0x7ea172c2a50552 0x139238fc12b0e3e) (w 0xb0c2f24a1d8aaa 0x128e23a84a2943f 0x1fc643f81e50fe1 0x17f2246c38b0919)) (q (w 0x1a447545578aae 0x98c44c85b890ff 0x98c3e385bc9133 0x1f1e034812a84c7) (w 0x26c2510c4930ae5 0x4324d8c19b0022 0x61a511c0150022 0xbbc1368269057e)))) (q (q (q (w 0xa8a0c3c2050e3a 0x1bc447a426d8c6a 0x80c02f879e8c6b 0x28960bd825491eb) (w 0x166a513c00b0022 0x7e2514c69d00be 0x28ae28e857b049e 0x28b62f782c30e09)) (q (w 0x28be2f780e10dc1 0x17ca518c9f91169 0x13ac45a4a33892a 0x147406c89fa946b) (w 0x28de249870893f7 0x28e636680e50bc9 0x96a51dc1a50149 0x7e4178819d04be))) (q (q (w 0x28ce51985da947b 0x28fe00380090219 0x269e008898b134d 0x290608481070c59) (w 0x16a4521c4930b55 0x17cc161870a948b 0x292610189d0948f 0x2892513c3e1144d)) (q (w 0x1e9c37e4a2582fe 0x92412589e28f4f 0x2936515878e9497 0x19c2527c4930dad) (w 0x124c3714a51892a 0x5d40b981fa94a7 0x1d3c28e8a0294ab 0x199a501c4e50e22)))))) (q (q (q (q (q (w 0xc1c35d4a57892a 0x150c1de4a59860a 0x29760d3818094b7 0x1b5252fc21d0549) (w 0x15a2530c6d3089a 0x298e008800b002a 0x4400580150acd 0x20ce0e7883294cb)) (q (w 0x152a533c0df0251 0xb644c44a35946a 0x29443724a6985ba 0x65416c845294d7) (w 0x26864d0860e94db 0x29be34881cf0df1 0x29c633f84950e15 0x289a51aca35109d))) (q (q (w 0x84a513c19b002a 0x17fa539c191032a 0x1a4253ac68700d2 0x81c2d048d791ae) (w 0xd8c2d64a778daa 0x1a5253cc6db0e0a 0x29f63338a7b892a 0x81c2cc80df0b1d)) (q (w 0xb1c4f84a7f91e2 0x19e424a87029503 0x83c139896e9507 0x2a1617f82fd041a) (w 0x54008800b0c61 0x29963768a648c63 0x2212318c6dd0c61 0x8344ed488584ee)))) (q (q (q (w 0x262c4d889c093b7 0xb744ed49c18a1e 0x2a261068a64950f 0x1842527ca4f0db1) (w 0x2a363098a8b8926 0x223a547c4930c69 0x6440db81c110de 0x1a445a4a9184f2)) (q (w 0x1b6a549c5f50db6 0x283c0524a9594c2 0x1b6c53084bc952f 0x4a419e89409533) (w 0x4841c680a29537 0x207443440a38236 0x48646c83e08237 0xe3616d82d70c61))) (q (q (w 0x28ea40ec3e10ef9 0x9c3fb48698322 0x2a7621484729477 0x96c216c42d0739) (w 0x2a7654e8254953f 0x4ac093806911dd 0x2a8e1b6883a9543 0x109c24783870e19)) (q (w 0xe1e1b8890508de 0x123c191838b129d 0x9cc1f089b2954b 0x2a9e215839c9367) (w 0x20ba0b1c1631099 0x32c0c0484d834a 0x9f4214897e9553 0x2aae11082570fee))))) (q (q (q (q (w 0x1792554c0c31551 0x2a3c4b74aad8a32 0x1da558c163155f 0x25b44474025804a) (w 0x1c024b6c42304fa 0x73c37f4ab38926 0x8643c84ab58d2e 0x1e4655987028433)) (q (w 0x28fa559c4930e05 0x26321e2c115078a 0x2636008819b0016 0x1da445c88b08a5) (w 0x8aa55bc049008a 0x5f2115c7ad12ee 0xf161a782ff078a 0x267c1158339098d))) (q (q (w 0x7a4151885b04a2 0x1f54245893b08a2 0x6dc4c5422b933a 0x143c49d825704b6) (w 0x124c30944518596 0x7a404a83c48917 0x266c40382a503ca 0xf16165822113da)) (q (w 0x169c15c805b0f45 0x1a4437c88f10bde 0x5ec28644c78e0a 0x7bc1094015802a) (w 0x35c1c1808a8f5b 0x22e05e897d072e 0x35e05e84250e79 0xe0e2b7871b0bcd)))) (q (q (q (w 0x86454e80110121 0x88412b88d90ed2 0x2542048c86f034a 0x88443782190852) (w 0x1cc639881f690b7 0x1cc24bbc5eb14c5 0x1f14370499f840e 0x234e03588d294c7)) (q (w 0x238651281a711c1 0x4da55cc0c50ff5 0x2af648d8abb8192 0x179243ac8750c31) (w 0x2afe2f385ed0f6a 0xdc4081823913ad 0x97421489049583 0x2b16234842e9587))) (q (q (w 0x26ca563c04900dd 0x9e413e89eb0316 0x3fc44045778aee 0x2b2622f86e49367) (w 0x3240998ac7026d 0x16ac02f86d8958f 0x270e4e185a89597 0x26aa098c13112b5)) (q (w 0x105c187495b816e 0x105e1078a88861f 0x25ea147c151051d 0x8f44ac497b811e) (w 0x214e207885292b3 0x11ea23bc17908ed 0x51c4f3415d82ba 0x268653f89a088f7))))))))) (q (q (q (q (q (q (q (q (w 0x4c2447c27d111d 0x56c2954131811a 0x104e20984768a57 0x2aba23bc2b3103d) (w 0x2fc0be481f84e6 0xb1c4ed49ab818a 0x279e103872693b7 0x2732107c20f128d)) (q (w 0x23ec19c494784e6 0x273607285ec8673 0x4dc024886310e9 0xbfa43ac0c90266) (w 0x119c16f84c50f5a 0xa41b8825d021e 0x12448d86191052 0x9e40648133026e))) (q (q (w 0x259c30742df90ea 0x259e214825c898b 0x43400b808d078a 0x7640f4834f07ba) (w 0x8844cd82a5009e 0x88c08543c58596 0x29fe23983cb078e 0x73c53782070b49)) (q (w 0x13943a7829b1513 0x218c4704acd8556 0x2b3e434882291c3 0xa82568c0e50be9) (w 0x50c2d242a1843e 0x48c1ff4ad38b96 0x50c2e2412387da 0x163a56ac6090b46)))) (q (q (q (w 0x4fc45a4ad78286 0x1b9c2fa8ad980b6 0x17c256dc6150b5a 0x18442d486e315b2) (w 0x2b7607587a295b3 0x17d240cc8190b61 0x17ba56fc615027a 0x25ba570c60f027a)) (q (w 0x15ba571c2c7058a 0xb5c4b74ae5827a 0x2b9e2f9896f82c6 0x2ba650d83db0745) (w 0x2b5e40c813d15ad 0x48400580110029 0x126c1628a910336 0x560f5827d0f26))) (q (q (w 0x4860c881c1111d 0x66e121896b141d 0x37c398421b8436 0x2a460728518911f) (w 0x7c420187bf0045 0xbfc0f289c08047 0x7c64a382cb1336 0xbf23dfc20d121d)) (q (w 0x2b842e649c184e6 0x2bae4b1870295c3 0x1b4c576c3630b49 0x2bc60b3840295df) (w 0x16c30980c90e71 0x21142d34af380b2 0x56c0b7860f11e2 0x17e43ed48458276))))) (q (q (q (q (w 0x1b640b7896095eb 0x4cc420810e95ef 0x29141b18a4e9083 0x2bee3c8816f15f3) (w 0x15da434c27910d1 0x30c4a8898913da 0x213410c885b0196 0xf1a2bbc2211556)) (q (w 0x284c36f484d86e2 0x37c4dd856d042a 0x26e4272874f0572 0x17b42268abe90b7) (w 0x26e427287b910b6 0x27fe15c89fe90b7 0x27fc2f689e70b1d 0x1394273874f0a0a))) (q (q (w 0x2a7405482151542 0x239c42d8371153e 0x2a424f3c8e911f2 0x18342ea860907ae) (w 0x5bc4f34a9d8bfe 0x15dc1d8815b0276 0x13644fa49e795f6 0x15b40b785170b4e)) (q (w 0x17bc37c88f10c1e 0x4ec4f389f58d22 0x2bec2bb83b102b6 0x81c02d873093cf) (w 0x185406f816f0b5a 0x1a5c2fa8ab5153f 0x4ec0ad89e70e0a 0x279e57d85770762)))) (q (q (q (w 0x11ac550c4270739 0xdc41c38aa504a2 0x239c474885b070f 0x279c09d816f11f2) (w 0x2bec2bb83b102b6 0xec409d815b13ea 0x2a7a47ccafb0aee 0x1a5c2fa8ab502b6)) (q (w 0x4ec1d888f90e0a 0x100a47ccafb0aee 0x7044d2842f0722 0x7ac4118193034a) (w 0x2a3a4f3c2fd0602 0xc040f589e7041e 0x102c47c82fd058a 0x27d64f18a4e93cf))) (q (q (w 0x2a7e2e7813d0be1 0xec454589f50926 0x8dc4ac897d0152 0x279c54b82e3033a) (w 0xbf418081fd03d6 0x1e4211bc8f910ea 0x2a0455749e795f2 0x9e413988f913ce)) (q (w 0x25421649f5846e 0x4cc5638abd1216 0x1e8a540c5fb0192 0x188415c80df00d2) (w 0x8344bb89af136a 0x8c3cb4aa583fa 0x9cc011caa505fe 0x28dc1d8827904f6)))))) (q (q (q (q (q (w 0x23e454089e71516 0x183a11bc9f5046e 0x86c1714797953a 0x86e17e830103d6) (w 0x124004890d1051 0x10ac4ee8470921b 0x242c3328223073a 0x124486861906ea)) (q (w 0x11c60648133026e 0x23a4263885b11cd 0x2b344dc44c78f2e 0x7f446b89a105fe) (w 0x1e5c56b84c710b7 0x1e5a263ca7911d2 0x9e413d82730046 0x135427240238762))) (q (q (w 0x83456f8a9305fe 0x18542e986e701be 0x1a5c2fa8ab50c92 0x11c41c384c70046) (w 0x86c139827b04f2 0x23e411b85770762 0x64484862c841b 0x3dc091837910a2)) (q (w 0x79415080a301f6 0x9cc0af821303da 0x59c17e82ff04f2 0x9cc13c8ab10592) (w 0x15dc164816705fa 0x59c10640a3841a 0x4cc077861882bf 0x7962fd80c912ba)))) (q (q (q (w 0x8de0e789cb14a5 0x8de11b84930df5 0x11342898347149d 0x239c11b8ad515a6) (w 0x81c2d4423791d2 0xec418a82370926 0x7944a48791146e 0x57c567827b041a)) (q (w 0x270447e41e58146 0xb5c54742379296 0x57c434881f05fa 0x8340f281630146) (w 0x714562825c83cb 0x20a442f81a70666 0x4cc07781370c32 0xa86064887512ba))) (q (q (w 0xe441c988151075 0x2bd41ca42c9885e 0x27ac164842708d2 0x1b9c0a189ca8593) (w 0x1a5c55a85d30b5a 0x704164825a8727 0x208c0c981a5105e 0x237419442c98602)) (q (w 0x241412885f90fb6 0xe3c20144c793d6 0x2b0a26ac25108de 0x109c26a839d08d2) (w 0x65c091848f098e 0x9e417a821303da 0xe3456e89ae8247 0xca20f6c2ab05b6))))) (q (q (q (q (w 0x48c17f421390aa 0x23a413988e703da 0xb2413c8949070e 0x2812091c3b10542) (w 0x168c155844d01d6 0x29dc10382ff0b4a 0xe1c09181fd11ae 0xec415082c91292)) (q (w 0x16b410383928247 0xe1c474827b0246 0xec415082c91292 0xbfc0fe89d08247) (w 0x169c37082db0286 0x1a4437c8a650b9a 0x9e41c389490246 0xec4164827304f6))) (q (q (w 0x3641e641238542 0x7b43d1834507be 0x26d422680690a26 0x105c3108649135e) (w 0xc0415582d703fa 0x144a0f6c16305fa 0x3ac1a387b708aa 0x26d4318844d00d2)) (q (w 0x18845328649135e 0x8dc0f68273070e 0xa84091820f02c6 0x28c1d8815f03ca) (w 0x83c57140a3841a 0x1c0c57b8aeb150a 0x2bcc3d387308247 0x184c2d580df040e)))) (q (q (q (w 0x59c0ad816f0be6 0x48c34a87030276 0x14620afc0a30cc6 0x2a1457380df0c4e) (w 0x184c36c83630b56 0x198c3818a810dfa 0x1c2c091869510d2 0x58e2fd8ac68247)) (q (w 0x22e13d83a90115 0x48e051815f0245 0x11c20afc3630db1 0x8a0f2c8750542) (w 0x5bc0f2821b070e 0x1c2c381815f0b56 0x25bc09185770146 0x16ac0b78a85041e))) (q (q (w 0x8e051870302be 0x20ea051c2731165 0x40d041238c8a 0x5dc276850b09f2) (w 0x103420880848003 0x78411781ad0002 0x1c9c419829b03f6 0x1d3c3dc8505039e)) (q (w 0x57e07584e509ce 0xb2c28782190455 0x7861ee8a7e82ef 0x16ac06f8af30e61) (w 0x7b61d887a70be6 0x7b20f0c37103c1 0xec438185ab040e 0x17540a4859083db))))))) (q (q (q (q (q (q (w 0x1002106cad71032 0x26dc304421b87e6 0x59c422422b938e 0x1a40af8a10845f) (w 0x267413c81f0846f 0x251c16582ff05fa 0x8c1e2817683e3 0x1cc20bbc16702b6)) (q (w 0x9ce47488ef14ee 0x29142f88207111d 0x2a340f687910926 0x7b61d888e9039e) (w 0x59c09d890f13a6 0x81e0bb815b02de 0x168a13cc15b0989 0xe7213dc9b7133e))) (q (q (w 0xf1c21380511552 0xdc41ee81e10796 0x8dc13d86e083c3 0x4ec0e7827904e6) (w 0x5bc474845b02ce 0x2bbc37c427382b6 0x243c0f0827304f3 0x5bc0bb83b1040e)) (q (w 0x8c122815b02ce 0x58c5438aae82ef 0x58e4348023128e 0x188416e87bf05fd) (w 0x7b610681ec840f 0x274a139c2dd13e1 0x22c557827303da 0x21a40b182070436)))) (q (q (q (w 0x8c0bb81f1128e 0xdd4216890a82c7 0x18820f6c0c905be 0x251c487820f04e6) (w 0x216c4db8730840f 0x9e447481cf1292 0x81c04581e1041a 0x5dc0f883b103da)) (q (w 0x26e213cc02302c6 0x18c4034813d02be 0x26d44bb89ad11fa 0x9e41078273135e) (w 0x81c10d808b03c2 0xec40b1845b03da 0x9140bb894703e2 0x87c4d1408b8046))) (q (q (w 0x5de061877282c7 0x28920f0c1511101 0x7b64f5818112fe 0x7c615382d3134d) (w 0x7c60f881d7134d 0xa940e482ab0f3d 0x87c0be42078552 0x1752139c2a7054a)) (q (w 0x15a213cc10101ee 0xbba13dc0fd01e2 0x3fc48b42a189fa 0xb5e06187bc8593) (w 0x1a72139c2d504e5 0xb6e351869f12e6 0x11ca164c1030591 0x4da16fc093012a))))) (q (q (q (q (w 0x85414b42f582a6 0x73c39b88ca870f 0xe4e1a483cc871b 0x27a20c2c2230309) (w 0xd241e343c5874e 0xc441868394881b 0x97405a8292882f 0x2740bd817f144a)) (q (w 0x40c1c94455831a 0xd2408483cc8727 0x1c741028758898b 0x604554812e898f) (w 0x10344a7412f8816 0x13561028458881b 0x253411081010edd 0x13e655e8ac689db))) (q (q (w 0xca227ec1cf0891 0xe9c1d286f50d8e 0x17ee1d384168a27 0x1632310c8970cf1) (w 0x31c3fd4627829a 0x1b7c28c86888cc7 0x1dbe47d81328eb3 0xc8e191836f129d)) (q (w 0xdbe0a5814f0b1d 0x16ba3b9c0c10f19 0x53c2e646278c4e 0xb0c3e2478d8b4e) (w 0x1e8e0a780188f23 0x1efe386841711a9 0x6640c9828b0f25 0x1a443c886968517)))) (q (q (q (w 0xffa3fdc5dd0d1e 0x4042b3481582b6 0x5c462481981fa 0x1fd240fc3130622) (w 0xdbc31348298202 0x16ec0a585dc8c4f 0x98e1318668905f 0x1bfc36d89410dcd)) (q (w 0x215656886e6908b 0x1b7a3d2c7a50535 0xd8c2c6485b94c6 0x21141df885a9103) (w 0xe6a447c5830f06 0x255a013c02b004e 0x1a7435588b3889a 0x1a942ef869f0d46))) (q (q (w 0x1754459860e91ab 0x22ce30486070c1a 0x23e60a381410b1d 0x228a484c4950df9) (w 0x3ac1df490d865e 0xcf638d833d128f 0x170c105826f08ed 0x1b542d086d90d3a)) (q (w 0x12542cb494b94c2 0x1c9c02f8acb129b 0xd1c1de854b0a12 0x91e0e7824692df) (w 0x1102484c9090ced 0x147428f874b0b06 0x9bc51c87a5105a 0xacc36c85c31146)))))) (q (q (q (q (q (w 0x1a741d383a9074a 0x1b4c36d86d10d9a 0x11c443a497787a2 0x170c0a585e488e3) (w 0x1a741d483a51146 0x1f14541499d8da2 0x228a4cfc74b0b02 0x220a4d0c8d50d42)) (q (w 0x18024d1c347138e 0x269e2ef85bd027a 0x220a4d7c1450b5d 0xd1c4e0c0e50572) (w 0x274e0458a7093a3 0x277634f82b310b5 0x230a4f3c08b1211 0x1d4c42749f1818e))) (q (q (w 0x1a5c34785dd0ff6 0x28160a2869a93eb 0x163a512c4950c39 0xd1c0e789c111ea) (w 0x150c46f4a378566 0x28dc2f685a51122 0x237e0e789a28a87 0x28444d1c2151439)) (q (w 0x17b403481411376 0xacc4e388df0c1a 0x15b43a889b8943b 0x251bc9b700d2) (w 0x4b40fd81ad049e 0x175441980690e4e 0x142427584db0bd2 0x152c4e082b5056e)))) (q (q (q (w 0xd1c4a081cf11be 0x622d89e7138e 0x6b64f080af0e29 0xef2127c7610aa9) (w 0x73c14b844901c6 0x15743a58511068e 0x147c288824e81c7 0xacc54c424f8a3a)) (q (w 0x5644a542978d3a 0x125433781e502aa 0xad614a86070db2 0x2a0c310849512c1) (w 0x23542a183b0856f 0x7941cb815306ce 0xa541e882b70192 0x150e4cf8940856f))) (q (q (w 0xacc072814d0b4a 0x84e11c82128bd3 0x84c1b384dd1211 0x17a451983ed07e2) (w 0x7943bd8a830566 0xad414a82b70276 0x24341ca42b787a2 0x212c1b38a330472)) (q (w 0x24241a3844d09ba 0xf443bd8a830566 0xadc0ac81e48bd3 0xf4415a85e9052a) (w 0x13741b38212856f 0x18341f683f10566 0xadc459860f0c02 0x124215ac3d1056a))))) (q (q (q (q (w 0x11bc285838b045a 0x73410a808706ce 0x82414d8299128e 0x160429384db0e96) (w 0xa5c15984950b12 0x1b54369869d0db2 0x3ac22d83d10d9e 0x73650e83b0810f)) (q (w 0x1a41d8420987a2 0xe6c054812d045b 0x11b420a88a3065e 0xa6425d821508ea) (w 0x1d2c27284db0b02 0xd9c4a3888f0a96 0x8241f683f10426 0x3ac09283d10566))) (q (q (w 0x1ebc3da83b0825b 0x1a8c22689410a8e 0x3ac043812d0d4a 0x21aa043c3d1056a) (w 0x79409d81590e5e 0x1d641d8412d852a 0x82614a89b70bce 0x17140a2826f1059)) (q (w 0x228c197839b017a 0x29ac09686090412 0x277437285890a4e 0x21c36e86e10d3e) (w 0x2bc4519408787a2 0x11343b183471096 0x21c04589e71506 0x8263d787b4825b)))) (q (q (q (w 0x4b414bc08b14d5 0x10544a84087810e 0xdd4113412d8332 0x27a410b84aa856b) (w 0x1b4a10bc3ed07e2 0x274215bc6d5155a 0xa5437c85ef14de 0x81449a886a89b7)) (q (w 0xacc12782b709b6 0x1f1407185808a17 0x39451c85ed0bde 0x24b44d082b30a16) (w 0x118c12940e387a2 0x84c21c832f04a7 0xfb41f882171146 0x21c4f483b101c6))) (q (q (w 0x38e141897c810f 0x142e3e287531281 0x26ea2f4c83d010d 0x4ec03489b91346) (w 0xf441d88403056e 0x151a38ac8b3138e 0x17b44a0844d0412 0x1c5415b82b909b6)) (q (w 0xec42f483d1138e 0x11aa043c08715e2 0x183a104c4ab083e 0xa1415a42b79262) (w 0x211c257846b08da 0x17a60b3872c856b 0x21ac38ac2050761 0x8241ca47538276)))))))) (q (q (q (q (q (q (q (w 0x1d861bf838b0eb3 0x27742c485270ea5 0x1a7c37083d10806 0x28dc3cb4753810e) (w 0xec436f883d0276 0xa5457885e70806 0x21e3a980870d9a 0xd1c4418ab50761)) (q (w 0xf4442a87890dfe 0x21c36d86e7052a 0x18540a2833c8ea7 0x2a405e80c90ba6) (w 0x85c21c82528f2f 0xd9c1cd879714e2 0xfc44518213065e 0x1bdc1e8875307da))) (q (q (w 0x21c35580870dce 0x20f40b78ada84a7 0x21142a584eb0806 0x2bc41d883d110aa) (w 0x25da043c253010e 0x11344e64253933a 0x22641758477049e 0x79426d82b3040a)) (q (w 0xea41e883b111aa 0x21c12983a707f6 0x73446a41e5852a 0x21c12983d103ca) (w 0x147c2c189dc839b 0x179c137814b1026 0x73437285c50d3e 0x21c1d483a707a2)))) (q (q (q (w 0x1ba426e86ec839b 0x8e435083670566 0x7344c186dd0da2 0x26ba0e6c08707a2) (w 0x22c3b141e58282 0x28cc54889e6849f 0xec4000847109b6 0xf441278297052a)) (q (w 0x73404383fb074e 0xdd404582268003 0x66411c812d049f 0x4b44c18000825b) (w 0x21c14a83a7039a 0x4b61a388168003 0xbb428e874b1089 0xf443c4826f0296))) (q (q (w 0x1aaa0e6c8550bea 0x1c2c2e981cd13a6 0x21c1d383a91306 0x1e92000c0010dee) (w 0xac40a5826f039e 0x28e42f285c30da6 0x23d2043c69d0db2 0x21c1d841cd8562)) (q (w 0x29ac4b78908810f 0xec41cd87c30192 0x21c109832f06ce 0xf443a0840302b2) (w 0x1d6c3ab83eb07de 0x21e000829507e6 0x94e366833d0c0d 0x29ac48485450ecd))))) (q (q (q (q (w 0x149c15889de852f 0x152c2ea86010c1e 0xcf64e383bf067a 0x1824370826f10fd) (w 0xcf437285c50d3e 0xe6c05482530762 0x24d4109832f06ce 0x2f414b8252867b)) (q (w 0xcbc1b3839b0152 0x21c19e89350426 0x1d5c1f583ef07a2 0x414a83f30eb6) (w 0x94e0658330810f 0x27a414bc4390ead 0x21c198c47d0956 0x93c23640878002))) (q (q (w 0x1d5c0cc84150472 0x11bc05982268473 0x73c2b0424f872e 0x23c066433d93ce) (w 0xe5c412846f049e 0x29ac19e8762849f 0xdd4113846d080e 0xa541d8824f06ce)) (q (w 0xf4441e808b14da 0x34a113c0870002 0x1d5a127c841016e 0xcf600082270836) (w 0x56c42080c9049d 0x26c04382950ee6 0x93e0008227090a 0x73c3da806908ad)))) (q (q (q (w 0x1d8c3b38a830762 0x151c28487af13ce 0x29ac4e383bf0a96 0x22c18e821306ce) (w 0x21c1e8824f067a 0xfcc00082270906 0x106c19442278002 0x8e61f583ef0472)) (q (w 0x107c194837f0729 0x29a449083570872 0x27a425587fd056a 0xa54043822708fa) (w 0xe943ab40878002 0x1a92127c75b044f 0xa5412742b58e42 0x41f980870002))) (q (q (w 0xd5e44c82f0867b 0x21c14a83a50471 0x21c1d38001067a 0x1d3c15882988003) (w 0x2b9417e84e50d36 0xfec05482510b82 0x130420b87790752 0xc6418d83f90ad2)) (q (w 0x85400b800d0026 0x1acc4b8860501d6 0x8e62fd89ea810f 0x11cc235808707e6) (w 0x41898311103e 0x101c0964001852a 0x16041b3855d1076 0x1a4416187fb09ba)))))) (q (q (q (q (q (w 0x1a3c34b85dd0d02 0x1e4451940878d0e 0x160c53889091506 0x1dec44c82ed0a3e) (w 0x227424a8a468533 0xa661e882990ef6 0x155428f431b8276 0x183c517826f1026)) (q (w 0xcf638185ef0b9a 0x36415b8069040d 0x160c2aa8a99097a 0xcf410282ef0a3e) (w 0x18544fc8a92840f 0xcf636d85f50dfe 0x177c30080e10a15 0x81c34e86a50d46))) (q (q (w 0x24dc4cd4207867a 0x7b427682070556 0xc6c33286170442 0x741fc84030276) (w 0x24b41e88001010e 0x13e406488568637 0x1f8c0b143bf919e 0x28fc027817d03b2)) (q (w 0x81c155899b054a 0xfe414c8221077e 0xf440008087003a 0x81e18d83fb125a) (w 0x5342da88290b19 0x1fd41b742998296 0xa642d7856904f2 0x13742e54279824a)))) (q (q (q (w 0x1b41b7878d0ba6 0x31c1ce813706ce 0xa6646782790666 0xdbe2d8814b0ba9) (w 0xa663bd81e50532 0x31c09b806d0c4d 0x1dec20fc8cf04f2 0x79445c861488af)) (q (w 0xa6614c84570ef6 0x7964d381e506dd 0x267414c8221077e 0x21c18d83fb040e) (w 0x1b6a103c3d10002 0xb0c5384299943e 0x241c161850a8637 0x9ec3aa85750c5a))) (q (q (w 0x9c06c81011032 0x2dc05887450266 0x2422058c3a902aa 0x9ee3b18a710a86) (w 0x1d9c13d80e11465 0x9ec18d8a3284f7 0x282a13dc3d10ef6 0x2f412e839b0856)) (q (w 0x2c41d4827b0442 0x4043820707a2 0x100a043c7c107a2 0x277c00e40b18752) (w 0xb0c496813b040f 0x9ee34f86e70bce 0x1624293892d040d 0x1b9c2f382c310b6))))) (q (q (q (q (w 0x81e37083d10d3e 0x1d1405b87770265 0x52c0a686090b8a 0x149c13d82070282) (w 0xf44370885b0b12 0x179c16180010d12 0x21e043869f0dce 0x434a802314ad)) (q (w 0x109c0914207810e 0xd8c4a64123872a 0x5bc541876315ee 0xdfc1d0812284f7) (w 0x1f14155891e8247 0x157406385810302 0x101c2138817073a 0x8d218dc8cf1076))) (q (q (w 0x34c17e84470392 0x151c11ac2ab0f5e 0xc6c1b383bd09ba 0x2a0c3b1844d068e) (w 0xea41e88a7113ce 0x15dc13d81230806 0x151c11a899e8247 0x1d9c22683470fc2)) (q (w 0x279c5418a330ec6 0x100c1d4812314e2 0x81c1e8857704f6 0x8c5354123810e) (w 0x1e52011c0870246 0x15e4303408781c2 0x15e430641238bca 0xef409183470bda)))) (q (q (q (w 0x179445a86068247 0x1a044fa85fe840f 0xa6432b42358d0e 0x2644516427b8d3a) (w 0x9ec3ec865712a6 0x11d421084b104be 0x9ee09d8759072a 0x19bc2d0826105e5)) (q (w 0x179436986d50b86 0xd1c49342f38d3a 0xbbc28e874b077a 0x1f0c3ec82fd8586) (w 0xdbe52d871c8637 0x17bc2d7834704c2 0xc6c2f685df0bb6 0x4ec13d82f306ce))) (q (q (w 0x13b430c427b94f2 0x243c13d82f38192 0x5540ac877307ce 0x138c103427b874e) (w 0xc6e34e8a610532 0xbbc3ac84a30a3d 0x1f6417e82c306ce 0x1f0c474831b1252)) (q (w 0x3840d642fd867a 0x170c303866f0532 0x19e20d6c69d0bca 0x277c40985cd04c2) (w 0x11d43ac431b8586 0x160c09184bb06ce 0xc6c28e851f0e96 0x98447541238586))))))) (q (q (q (q (q (q (w 0x17bc2d78069015e 0x48e09185d50bb6 0x1a8c30088f31469 0xcf40d681230bbe) (w 0x20040f5899a8247 0x4345118049009e 0x199430b82e50076 0x48c43c86530442)) (q (w 0x9ec11a82fd02d6 0x24b400083d1003a 0x1d841fc813b13d2 0x277a091c023074e) (w 0x1e4400e81ad8e92 0x1a7c36f86e10586 0xf4409186e70bce 0x214a091c13b125a))) (q (q (w 0x12dc22c823306ca 0x160c26b819f0882 0x139c3ba81cb0f06 0x384057873109ca) (w 0x19bc53b85a1040e 0x298436a85c30c0e 0x23a431585e50da6 0x183c5178640833f)) (q (w 0x1f844a442078df2 0x13ac45a895e8467 0x23a410382330a96 0x4ec1038aed0276) (w 0x4ec0cf892911d2 0x67c13e8090833f 0x4ec24d833d121e 0x5b40b7801d1256)))) (q (q (q (w 0xf442018123107a 0x8c1d3892d0002 0x8e05d885e803b 0x2460d380cb0fed) (w 0x21ec02780f302f9 0x1ec20941239336 0x1ebc2c0812d096e 0xb042a3874b09ae)) (q (w 0x11341a384dd077a 0xfc44c1821280f7 0x1ec1b3819f87da 0x1a5c34086910d2a) (w 0xf4434686870d1e 0x151c3d7812c8467 0x24241a383bd1506 0xf44203876314e2))) (q (q (w 0x1ec37a423586ce 0x1ee37486a10dda 0x147454c82eb0fb1 0x7dc281857b0b06) (w 0x70c03987c311d2 0x7244c0825f0422 0x4641d882a90022 0x3dc15582cd05a2)) (q (w 0x244064812f0246 0xcbc234839b046a 0x10544c188a3033e 0x14041ab401187a2) (w 0x23a40e4877b03ee 0x5840b282a70f86 0x4ec08c811502a6 0x1ec4c183b10806))))) (q (q (q (q (w 0xd9c1e8876314e2 0x1ce1f680111076 0x24440d809b0245 0x602008c01100e6) (w 0x44119407381e6 0x21c2008c01d0002 0x27a423188a30872 0xfc41d382170426)) (q (w 0x3dc039407b87da 0x4560d687c480e7 0x4600e807b0021 0x294208cc25314a1) (w 0xd0a097c6e50246 0xd8c21e85a30072 0x4bc16682d10c62 0x260c451832f0232))) (q (q (w 0x1a2437286e10dba 0x400886cd00f6 0x260c2014011803a 0x46624a86f48073) (w 0x59c04580390cea 0x7403d801d0022 0xdfc1c589ee8023 0x199c1988a7a803b)) (q (w 0x243a03dc68d044e 0x1ec008412f9042 0x9e41ab407b8002 0x1e3a0cfc74107ce) (w 0x184c03481411496 0xef42a58527033e 0x1aa43818347040a 0x125437285f30dfa)))) (q (q (q (w 0xe6c1b383750152 0x1d5c113832f0426 0xfac1f783d10232 0x4403d83b10ec6) (w 0x17f40a087c6835b 0x152c29384eb033e 0xd9c1ba80a9077a 0x81419782130736)) (q (w 0x19e41a38757044e 0x19d42ed86770cd2 0xf441d881ad0ce2 0x441f583ef00f6) (w 0x564201419f8ec6 0x17540a68590835b 0x441f9819e8423 0x114c4458290833f))) (q (q (w 0x143c3ab42178596 0x4403d819f0596 0x1d043f680d28467 0x28fc152423582b6) (w 0xb2c10b80cd08ce 0xe6c1ba8235088a 0x24e418f832f0426 0xb2c287831d0fb6)) (q (w 0x440cf807b0466 0x183203dc01107e6 0xe9c198419f927e 0x8ce4c4881c842f) (w 0x1ee008821700f5 0x84c1d8836706dd 0xd1c41785bb04de 0x1a1c34786950d02)))))) (q (q (q (q (q (w 0xfac127812f0d22 0x1a2400883d107de 0x4be00883f30002 0x21ec4cd82531135) (w 0x106c04d8757044e 0xd0a11ac1851036 0x114c16789890386 0x118c43780bd0fc6)) (q (w 0x84c214841d0736 0x10543ab8227065e 0x7400883ef046a 0x266a00ec12f00f6) (w 0x277a027c87b009e 0x22c00e412f8e26 0x46008821700f6 0x4c00b88071449))) (q (q (w 0x1b1c1898311001a 0x1a1411c846b08fa 0x400883130622 0x4647c82108003) (w 0x1c1a00ec76f072d 0x19f203dc495092e 0x84603d867b0926 0x84e451898310cd)) (q (w 0x224210bc75d0f41 0x1c6c4e442358e9a 0x293438e4239824e 0x1a41028a4b040a) (w 0x26140b48402849f 0x5a603d83af0e02 0x1c02129ca2b05e1 0x55449e8279849e)))) (q (q (q (w 0x1a9c36b82450cc2 0x1ea0b4c13b02d2 0x15420b4c1690e86 0x4dc09980950092) (w 0x84e1ef821284f7 0x1982148c6c30de2 0x173c0a286d704f2 0x5a6122893d02d2)) (q (w 0x16a40b489390d4d 0x1c041b1807b074e 0xe9c0d641698dae 0x1ec0b4898504f3) (w 0x1c4c416407b8e02 0x277c1d842fd8e46 0x6bc11882708637 0x7e417782f103c6))) (q (q (w 0x135c282851d08b2 0x78e10284e70e22 0x5041ff82910be1 0x9ac26942718276) (w 0x1cfc3c78231057e 0x1aec021873084d7 0xe6c06d80050656 0x9ac05480ad0156)) (q (w 0x78c56c404380d2 0x5ac39e87e90862 0x10c2e783b90506 0x1b0c37882910be2) (w 0x19ec31f86c10dde 0x1c0410286d700d2 0x9c403d849b0932 0x20ac3f58611074e))))) (q (q (q (q (w 0xd8c38040438762 0x2a454f89e281b7 0x283c0fe819d12b2 0x5bc32f83010146) (w 0x198413e80db0b52 0x1ec33d86a70966 0x28e30886d70086 0x197c18081eb0c69)) (q (w 0x36e13e816f041e 0xbe456782cb0029 0x36c4c241e384fa 0x19ec02186a70146) (w 0x261a021c70100f6 0x2382051c043035a 0x9f43dd87390092 0x270c0fc404982b6))) (q (q (w 0x1dfa135c19d0cc2 0x1544161890b033a 0x1ac10287090296 0x198444385f100b2) (w 0x56455c8265026e 0x173c02486a7130e 0x1bc405183b70b0a 0x1c0403d867b0d86)) (q (w 0x73c37d40498086 0x277c28e85110536 0x52c349878b0cc2 0x1fd42f880d90202) (w 0x2fc2a88701051e 0x19ec05a85cf018a 0x1244c3804300f6 0x9c649787ee8147)))) (q (q (q (w 0x36c469804505b2 0xc040f1828f0fea 0x1a9c0ad827d0cbe 0x2fc05a85510146) (w 0x1ec33d8049018a 0x741ff40438086 0x1dfa00ec1550752 0x9ac330815911c6)) (q (w 0x32404586a7033a 0x126021807b0cf6 0x28e0ac890b1579 0x14742bd8049130e) (w 0x742e7826f05e2 0x19ec04586a70192 0x126021870700f6 0x16a42f880ed1235))) (q (q (w 0x53c0a581370266 0x742e780490276 0x19ec064808b0d4e 0x1c0200ec04300f6) (w 0x19ec04586a70416 0x10b2024c04300f6 0x56455c80a304f6 0x19ec06480490b52)) (q (w 0x233c3c5404980f6 0x261c0ac8abd12ba 0x22c3538049003a 0x7603d867b0086) (w 0x1264c3816b0161 0x1002051c0690dad 0x36e4c381650522 0x1b8c3f483a511b9)))))))))) (q (q (w 0x1bc409588b50152 0x5ae00e86110d86 0x18440a2871d0761 0x22c353826f003a) (w 0x10c383807b0cf6 0x9ae1b0832c83c7 0x14cc36b834506ba 0x2b43718005079a)) (q (w 0x5ac06c808101ba 0x14d4094812b116a 0x17c40f1851d0e22 0x51431f86c101b6) (w 0x7430880490b9e 0x19ec021808b0d4e 0x21c70100f6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16309264602),(1,36271648783038509220282407),(2,15089733908562725388294),(5,1026919682631073927),(8,711654512695713825),(10,76171513983568989845381297),(12,657604719695413264),(14,16241647730),(15,91284746309640615218200616),(17,14496768135),(18,60150553536430057217704076),(19,14496686215),(22,1094477526137757831),(25,1094475876803010707),(26,7121280982050149761170),(28,1026942224095772829),(31,155186539079191546771280519075977541050402),(33,16241278990),(39,1094478076094898315),(48,122406174417886809864421391),(51,37783101309053012942479389),(57,1022419930287661190),(66,13355929156955920621615),(67,10551947467966604615705),(68,544757696257681158551681302668),(69,16644579511),(72,133603213631623),(77,136355885326525),(78,873791246241448070),(80,8117409665079062012051),(81,1089933785140813839),(82,8929061902373466046630),(88,1310873),(105,74960522106096258303393944),(107,1121515066820583577),(113,136901480038553),(115,122407096840658888262115334),(133,7490215850328657715346),(138,309519165923766780676683456544),(140,16644874295),(141,75264598411048771732709542),(142,18136064199188913963876366),(144,76171514204247570341306537),(145,73449401725068868234485894),(150,109412398870107956041179215),(151,10588940040805330313248),(152,85222285762590),(174,1026927378205712529),(175,5821333838919109726230351664373774),(177,102816686727315),(180,133051511095351),(187,120411020255379),(189,873790146729820294),(190,873792345753075846),(191,873796743799586950),(192,124804368777350),(194,133605830877331),(195,67132504457827065467285634022837059613),(196,9298280542513307254996),(197,873793445264703622),(198,873797843311214726),(205,1094478625582260402),(207,981871585487577118),(208,1324087979945549830),(212,100066833784966),(214,14496817297),(221,9187573042176412975271),(226,15638143161),(230,195614173428586314130256011281),(234,10994736881380184383498),(236,11544125578),(237,12483649674),(238,16616688737389691836617105506075492358),(240,6752224489640446550161),(242,864778000343957537),(246,623996742166607659126263726214),(248,76472970648196653763477643),(256,122105197422654854925770786),(259,36224667892131409821937872498466201614),(260,9187577560621595115719),(262,711654513233231905),(263,869295344739156113),(264,16644980918),(265,1089996468981874845),(267,986395533261389980),(268,106115422937269),(269,16979853469),(275,1139536064883138754),(276,1089971177462849682),(277,981871590654828571),(278,5301854223),(279,10552406907155332857935),(281,76473745663674068514472104),(282,11621863147636018077725),(283,2312459641490674747247342876098591),(284,86445058993852977741291542),(291,37782879758955350617096239),(294,1121521665232617632),(295,34155069282441135797829663),(297,160949132097932087276167421966),(305,9150449851754151936057),(306,13758603409),(309,1468235606231932934),(310,103366643826860),(312,41875103910411664124330974731784257675),(313,626456299680560257235109888134),(316,16711409809),(323,9187577554575019221164),(325,1121522214183026840),(326,1116998273120780440),(327,87421711687819),(331,9335174025712655638722),(332,1134992873239355453),(335,9335115471767922434203),(336,19647258394225192691089440),(346,864776897878794299),(347,86869808095262),(356,986388934379659398),(363,102816619479187),(365,12766128789284396204058),(367,133605830647955),(370,76169411027718040785748122),(377,8965959893569145815174),(378,87421711728782),(382,309512515282083774287235506190),(391,133606300934298),(394,14698152093),(397,1441214007528095776),(401,133605428519125),(412,8929251073900189802646),(415,626472924476817976968210743453),(421,986403780739416202),(422,14631395466),(423,1139540462862344379),(424,1139544312226996437),(427,96723215973969593341706272),(436,1522279351851835410),(438,133605831155925),(444,1089990970819895442),(446,1089990971155439762),(449,86446239585456102966550550),(450,8412701705241055789210),(451,11585361481450796834863),(454,2170378777931900061016850704842769),(457,990912328303370379),(465,1026932878246936729),(470,16980336800),(472,46),(482,2040037),(484,986403780873633931),(496,1026919683100868776),(497,8412710713539151020189),(499,14496817287),(506,9335079443521531822237),(507,9335169527061367455961),(516,23757471843),(517,1982691),(518,120960977617035),(523,1769667),(527,56523185741245613833986081),(530,1049457472782655638),(537,16711901389),(538,14094090375),(539,1621361843598065703),(543,136355079848104),(551,7383693401798483610300883088785451),(552,76471679376112044857458838),(554,614076899472173896322188918918),(559,940939013525403965817992208413),(573,2398328957001978265617),(576,1121529912375124149),(579,76473745596115677668245698),(580,1139547607540342956),(581,136350045986846),(582,9298262516566905512115),(583,1135043461982617785),(584,1135043461982617780),(590,13577348638134156230704),(592,13577348635934797013040),(596,9187347846252058771629),(610,990912328303599755),(611,34154552733070276633559054),(614,4612208486017445355549),(615,14942159955973048975366),(616,11031603344631304355874),(618,13577312604388730609711),(619,3481969),(620,3514655),(623,2351385),(624,11544125583),(628,10551947470165627813902),(629,3547423),(630,8965959893569145757830),(631,14794739135668052885538),(632,219910379552822),(633,222109402808374),(634,1139547611231617208),(635,8412710699792571015321),(636,824246703410528390),(638,13355924648406880313391),(642,3481903),(644,3547439),(645,309519165923766794971609792538),(646,1121502422369714342),(648,3383611),(649,119311240364152),(652,309519165923766777377276010522),(653,80273610948675),(656,139104597278924),(658,1292568830941724704),(659,3547457),(660,3285347),(661,106113543594126),(662,3285357),(663,14942313105852063088706),(664,3318087),(668,3481935),(671,3318099),(674,264946977058585753522872246294),(676,3514715),(678,711649014735487006),(679,1745056),(683,819741997224288271),(684,1026942225773961410),(686,3383659),(687,87421443293326),(691,80273610948720),(692,702641815480746012),(694,94905289007684416478355482),(695,10551803340134145040406),(697,1116972981198831736),(698,80273610948714),(701,3383599),(702,136355885244595),(703,1292566082363998234),(705,3416445),(706,1121521666105114818),(709,19647110820272602746191886),(713,11585118278274758623261),(730,684627416971264024),(747,136903292166328),(748,1121502422705299632),(756,1121521664561520797),(764,13758627997),(765,2040003),(779,14497013895),(780,824241204979908742),(782,819735405792378934),(784,12214992950),(785,864771402066083904),(787,702645114417717281),(788,11806208973589243494429),(790,80273610948686),(796,102816283836554),(798,14161502355),(802,133605831188693),(804,1135006073687965820),(805,76171514204269013838307544),(806,1292568831210225696),(810,1094495670428213395),(812,19647258430245742634549270),(813,601707171482019217629267410998),(814,1288112508703596558),(815,1121502422705299616),(817,87971601719431),(859,133605831123122),(861,23879015370781403396653070),(902,133605361385670),(903,105562780868657),(904,3383583),(906,7583834161),(907,869297544366366874),(908,1292568831210160160),(909,10551947470165694996502),(910,11806425149669892284448),(911,14206428078128464511811598),(914,92919940644918),(915,11142315338119512449038),(916,103366643761299),(917,100615985512590),(918,1121521664561250461),(919,9664208945),(920,14508844018487257410519054),(921,1094477526070542490),(922,1139527816330961034),(923,1445688469694529562),(925,995401079087382592),(927,19647258394216945615552526),(929,16711418009),(930,10671562894),(931,87971601793177),(933,3383643),(935,3416379),(936,2580767),(938,1134987379708313724),(939,1139536064882999490),(942,878304192523108507),(943,14765744323),(945,16644489294),(946,9335079443522806939842),(947,136351656951838),(948,869297544769192109),(949,133606032556210),(950,1139516821147631770),(952,842270997591875723),(953,133605159592083),(954,14508844000472858901004302),(956,1597590),(957,136352328237120),(958,1139547611231699122),(959,19647258394225192422604814),(960,120407261962387),(961,3416411),(962,1139547611231748312),(963,2744607),(967,19647110820264355939139598),(969,16711983288),(972,102816753819802),(973,8966135553747634798738),(974,11142315338119445266446),(975,19647258394225192691040270),(976,14698438810),(977,44131105699797613446176793),(979,136351925076011),(980,990912328639144095),(981,76472970792326687528386754),(982,130304007536784),(983,3481963),(984,32342381569829139229523994),(985,139104060407989),(986,109411771653779054783848495),(987,32644945066126123295170586),(988,3416427),(989,106113543651478),(990,842273746773524627),(991,8966144560948903051468),(993,105562780344367),(994,14020088508102268911676),(995,10551893420373096783894),(996,8707854100274663620672),(997,1745107),(998,105558418391057),(999,133605361270938),(1000,14765252753),(1001,14094229639),(1002,9335169527058145902764),(1003,864770300876283968),(1004,105562780590144),(1005,125358889861314),(1006,7084401006900703273116),(1007,14765252765),(1008,104576031414278396255133725),(1009,1116998273120706712),(1010,7084387452663326171179),(1011,130306826453197),(1012,1026942225773822146),(1013,2039968),(1016,869297544769151130),(1017,1089990971088339142),(1018,87421510361227),(1019,1094477526070509718),(1020,133605361385622),(1022,136905573990569),(1023,14094508182),(1025,120410617782426),(1026,6973675491067398676618),(1027,1094498968359362743),(1028,18136064199188363872485390),(1029,14765531281),(1030,16711827606),(1031,139104597278893),(1032,990912328639283394),(1034,120960776151199),(1035,13356005721448725102666),(1036,842260551895662704),(1037,1099011914909311159),(1040,14496768145),(1041,869295894427861136),(1042,14497235079),(1043,9335169527061367455956),(1045,2040028),(1048,1139547611231781084),(1050,118761349963929),(1051,12765561280205473407007),(1052,118760544854169),(1053,9298276039463033012434),(1054,14497095839),(1055,1139544311555596466),(1057,76473745663674071132086466),(1059,1121530462130938039),(1060,123617277192009961460531234),(1061,4612172457219889520669),(1062,133605428519114),(1063,104576695564619044209549341),(1064,14094360711),(1065,36271648728982117673140258),(1068,1094477526070378631),(1070,1135043461982617789),(1071,14496743559),(1072,8929066404872709161106),(1073,828762947488833683),(1074,14765531293),(1075,133055538462921),(1076,1089977225179488425),(1077,11806479192865622065184),(1078,120960977158219),(1079,1094477526137757862),(1080,1121523865732448457),(1081,8929070911221921120426),(1082,101167351988383),(1083,1121523865061089449),(1084,136903694672041),(1085,1094478076094898330),(1086,1769565),(1088,684626315781464088),(1089,27808651491857247890653210),(1090,1139547609419407541),(1091,1139547610224804000),(1092,136903694753961),(1093,139104597016753),(1094,9298280542513306992820),(1097,13288808598),(1098,819734304602578998),(1099,100065222729782),(1100,1116992773347090489),(1103,8043600130098720235574),(1104,1445681871819456526),(1105,1026942224498704541),(1106,1026939475719635101),(1107,819754099772031030),(1108,1139531114798727325),(1109,102815008792718),(1110,6899902026121131114550),(1111,1094478076094660755),(1112,100065222451254),(1114,10551947455322220896270),(1115,76472970792326687394119834),(1117,972886384183664778),(1118,7158183480144327598234),(1119,19647258443765338347929626),(1120,9298023808193931870364),(1121,873796744135131270),(1122,8966135548799832473746),(1123,133605831172274),(1124,133605831172277),(1125,11806208973588706598929),(1126,9335174022961594638481),(1127,102815075917971),(1128,5866749245605387747352),(1129,986376289995858059),(1131,837748699420827695),(1132,15369437304),(1133,1026941125657837718),(1138,1139531665762648237),(1139,102264245985338),(1140,86871082655759),(1142,842261101920100502),(1143,837756402579128347),(1144,837756402579406875),(1145,864777994169081871),(1146,23878683284360327426474001),(1147,986391134678106271),(1149,133055739748507),(1150,810742502202261534),(1151,711647913545687070),(1152,864790096045736000),(1153,105562780868672),(1154,9298276039463032791218),(1155,7084391984856363483200),(1156,16644489322),(1157,824250002012627091),(1160,87971601817747),(1161,125358017364128),(1162,120410617364618),(1163,824246152782233734),(1164,1067478470576660674),(1165,824246152782291087),(1166,5866758252255289360518),(1167,846779545021571211),(1168,1139547611231781052),(1169,869297544769216672),(1170,83568185507857),(1177,7969939295830436675730),(1178,1769505),(1180,14497095825),(1181,1139516821147680944),(1182,133053122068510),(1185,990912328639144093),(1186,101167352037511),(1188,10604380190),(1191,120960977617100),(1192,9298276039463032750258),(1194,1139516820879220912),(1195,37782916841612276182507549),(1196,103916131229846),(1197,87421308977176),(1198,824246703410618515),(1199,7121168378860896116766),(1200,1116971880479072335),(1201,136349106503793),(1202,869283249371987984),(1203,124806852133014),(1204,824246703410593945),(1205,134156727500967),(1206,76171514204247570341224598),(1208,13087727775),(1209,12765628834200420999194),(1210,13355924648408021327914),(1212,37783211917454912755327005),(1213,103366643605651),(1214,101167352135833),(1215,76171477315281164759933111),(1216,1094477526137757865),(1217,1026942225639555229),(1220,124806650757288),(1221,8412557571359201657000),(1222,1026919682631073959),(1223,8412526040113757872262),(1224,702640714290946076),(1225,1121521666306441410),(1226,134156727894235),(1227,133605361385607),(1228,1012654900665982928595003260938),(1229,1094478076094898346),(1234,8412557571909225906326),(1236,133605361016971),(1237,7158160953350030549130),(1238,810742502202212376),(1240,1026919682631098536),(1241,986388934446801043),(1242,98967590600782),(1243,981870484633411611),(1246,1139547611231748280),(1247,819735405792378995),(1250,837769589873303595),(1251,711654509138894875),(1253,225322920576877649162462814222),(1255,136351925035066),(1256,309517351981630540618521722909),(1258,136354072518746),(1259,1094500068474699926),(1260,12322780866295170981919),(1261,869297544030838929),(1263,11806425149670160719904),(1265,23878056036510077672480790),(1266,86441553765684210439544854),(1267,16644579434),(1268,16711983320),(1269,138555110088899),(1270,8965986917367544127627),(1271,1099011913835569335),(1272,873796744672108682),(1273,94907429095759373452927002),(1275,106113543651470),(1277,1445740694684819470),(1278,16979828889),(1279,11585118260681968443421),(1280,1139547611231649980),(1281,86742825904327642453377050),(1282,878307482668359705),(1283,133056477839526),(1284,1292559484488859662),(1286,1139544311555612853),(1288,86441553765684210439553055),(1289,1032515441575152628214060523546),(1290,16979845277),(1291,1117027414004433076),(1292,225328965611808598279024017439),(1293,14765203601),(1296,1116972981198831731),(1299,8412544060560386654376),(1300,864770297587687439),(1303,981870488190181403),(1304,264946977058585738679398146062),(1305,136351656935452),(1306,309517351944682983435171766286),(1308,981870485908709403),(1309,8965959893569615552647),(1310,6491118844266153468700924303376398),(1312,986391133134307406),(1313,136349106462736),(1316,264946673867810079443064709137),(1319,16644980814),(1322,166029410197518),(1324,2914887322415409610766),(1326,1022417731935420554),(1327,1094478076094881946),(1330,98967590600816),(1331,10551803340134145040398),(1333,136354073067610),(1334,139104597057717),(1335,102262097961003),(1336,138555109589116),(1337,12148154512),(1338,837756396002205711),(1339,79170072092719),(1342,136351925583930),(1345,16644489328),(1348,6862837346205176291371),(1354,16912326734),(1355,8929075414271926919334),(1357,264946977058585738679398121486),(1360,15235432598),(1361,9298276039463033053394),(1363,124808663982230),(1364,124806851911818),(1369,16643940464),(1370,1135009369000632363),(1371,792718756300284040),(1372,824246703410520199),(1373,100616052662414),(1374,824246703410528401),(1376,1094495116645810315),(1380,63145348291007673556275872826944610333),(1392,711654513232969761),(1396,8412701692593316241553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575148,get4 s2575148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184402180a30761 0x2824095401d803a 0x840d781dc8087 0x7e40fb80810082) (w 0x13ac284812b0252 0x10400240498462 0x7e40fb80810042 0x1c442bd87c70252)) (q (w 0x6d4429407b80d2 0x36e0ce858a8147 0x149c178804905dd 0x149c2848a3c8093) (w 0x5ae27b840081bb 0x23b20dac2c313bd 0x1f3434e41dd82a6 0x87c04682a883c7))) (q (q (w 0x9ee0fc83b083ef 0x1aea131c89904c5 0xf1c45b834501b2 0x21f454d42918ebe) (w 0x7c608081f0857f 0x8e61c182390d11 0x179216cc2d311c9 0xaac16882ed0282)) (q (w 0xbc412481f485f3 0x94a0fac5270a12 0xf5c08a424b8496 0x1a445041158586) (w 0x2082129c2050e3a 0x286c3ab832d876a 0xcf60ca84888663 0x20220b5c16102d5)))) (q (q (q (w 0x1fa41ff434381be 0x7ec54488d686cb 0x89c1fb41fb83f2 0x49c26f80d086df) (w 0x1fe1b4808300fe 0x3461e3810b0795 0x2992085c1410c51 0x159a1bfc2cf05a6)) (q (w 0x29921c1c0f301ee 0x19321dac27504fe 0x1da453243b98556 0x30c0658566877b) (w 0x1b840758690877f 0x197c00a830087d7 0x1d444ff401584fa 0x104e1b383c287ef))) (q (q (w 0x3c083863d1229 0x11061c88a06885b 0x87e10f85fb02fd 0x1b82222c4390961) (w 0x32c10f4207840e 0xb661f782d8843f 0x1aaa1c0c38106f1 0x20aa229c705040a)) (q (w 0x9441d384af091a 0x1d5c1d9844488af 0x87c00984571056 0x12ba10fc2510f26) (w 0x2762222c37d0702 0x289a22bc7c70f0e 0x118e24d827d11b2 0x81a238c8e90ee9))))) (q (q (q (q (w 0x1c142f7860f00d2 0x56455e42078daa 0x120e140898088ef 0x28e22c83370145) (w 0xcde0dc87991361 0xec2242c345102d 0xb2c00a447b88f6 0x11f444540158cbe)) (q (w 0xfde1fb856e8913 0x123618081b71045 0x1cc424cc1cf0da5 0x56c30388ef11d2) (w 0x29dc343813b02ce 0x17a417144a38762 0x2a5c0f581c1137a 0x128c32f8823091a))) (q (q (w 0x22c357827d0f26 0x23a42bf8a6685c7 0xaac2f2860711de 0xbec09d816702b6) (w 0xbee343827d0602 0x85417d8a7305c5 0x181a171c3b10116 0x4ec17dc15b08e2)) (q (w 0x1434054819d091a 0x9f453b82e304ae 0x211a171c3b10116 0x26d4238c243074e) (w 0x197c180820f03d6 0x22c13e82e302de 0x4ec53b82fa841f 0x85405483f685c7)))) (q (q (q (w 0x85613e850d04b6 0x143417dc21f04b5 0xce426443f784fa 0x24ec16c81ef0fe2) (w 0x87c4b682cb08a2 0x22c1fb827d0f26 0x2a417141ef841e 0x9f41d881ef04ae)) (q (w 0xfdc0ce801502de 0x6ea0f7c20f0116 0x7bc1108769074e 0x83c045827d07ee) (w 0xc401787f68377 0x7be0148a3a8063 0x83e0fb81e712f5 0x49c4d480e70d99))) (q (q (w 0x2a431586ad0c0e 0xcdc4c4876a81cf 0x6e4110873303ce 0xc4440342e3847a) (w 0x25ec19bc17d0302 0x83c0ec43399336 0x21ea0fbc00f03ee 0x88412b825d05c6)) (q (w 0x83c21482de841f 0x7de11081f704ba 0x181a171c22112cd 0x1a7436d85e512f2) (w 0x40408482d30d9a 0x5ec4c7804f01ee 0x83c0fb81bb10b2 0xd9c188825d0372)))))) (q (q (q (q (q (w 0x8fc20d8475100e 0x88412b82e308da 0x290412f802c85c7 0x284c28e86cd05f2) (w 0x50409384e50e22 0x1a742f286db0c0e 0xb4417280d90556 0x6ec0ca82d30442)) (q (w 0xb8a17cc0c90152 0x13ec00f43f78192 0x36439981c901ce 0x15ec39f812700ca) (w 0x170c28e81450e22 0x21bc12f827f05d6 0x18b410281ab034a 0x1b5434e89b50c0e))) (q (q (w 0x6ec122819b0762 0xaac05481f70442 0x32c1fb82e305f2 0x32c19c401f85c6) (w 0x7e171801f009e 0xaa2032c3dd1325 0x131402985210afa 0x4241ee83cb079a)) (q (w 0x69422089a480a7 0xa040c788790876 0x66e17d825481cf 0xb8e18f836b116d) (w 0xbe64638371154d 0x177c300813f0b35 0x125c0b440118022 0xbee1d0851282d3)))) (q (q (q (w 0xe4a1fbc47d08d5 0x3b40f0439387b6 0xce6027833883c3 0x13b2220c4171175) (w 0xf5c4e84451800e 0xb8e19382e288eb 0x107a193c9e90c95 0x120c073441f8276)) (q (w 0x10bc1c8887681cf 0x10ec0d2828104b6 0x80c38c812884b7 0xccc0c0439180b6) (w 0x2b044eb839d01fe 0x24641e6448386e2 0x14ba1b7c3dd06de 0x130a1e6c3d507a6))) (q (q (w 0x106c20c86f10002 0x128e0ad895e891b 0x9f421d89bd10d1 0x118c045443b8116) (w 0x29221dc43b08c7 0x12c444284f50846 0x296045827d074e 0x25b2259c05f0b4d)) (q (w 0x66c05480d9041e 0x9f4117812b0252 0x169c02e813b0116 0x56c30781bb02de) (w 0x7ac23884628257 0x22c32f827d0602 0x12b4232825a83d7 0x6dc090850d0382))))) (q (q (q (q (w 0x22c0f5827d0602 0xec4537829a8243 0x23c415c84e50e9e 0x17bc348822f0e0a) (w 0x4840b3815b0376 0x7ea0e0c1bb06c6 0x23a453384e70a0a 0x259410a819d0762)) (q (w 0x7042c785990b5a 0x5bc0ad813b0116 0x22320e0c12102ce 0x64211846313da) (w 0x28d42d1842d0432 0x69c0d281bb0b4a 0x16b4045827d0336 0x163c4b2859511d2))) (q (q (w 0x59c0b7815b0276 0x4aa0f5c1c10242 0x7e428384d906c6 0xec447481eb033a) (w 0x22c13e81c10336 0x6ec090815b02de 0x176416284628243 0x482095c08b0952)) (q (w 0x66c0d2812b03fa 0x486045827d0382 0x13241fd84230961 0xb2c0db816f0f5a) (w 0x22c13e819b002a 0x29409040158242 0xb7421d4015802a 0x542ec89551276)))) (q (q (q (w 0x56045827d0242 0x822023c04700ed 0x9bc34a408b88fe 0x3ac34340a58b76) (w 0x25ca090c6070d9a 0x894239412b81d6 0x1341a641b786ea 0x28040f98830809b)) (q (w 0x183c03486d48377 0x7ae0a88ab88383 0x7ce2d8826f0c25 0x7ee02781d91335) (w 0x7f616582d503c9 0x149c26b84a105d5 0x244a104c5890b0e 0xe943df421584ca))) (q (q (w 0x43f483db07b2 0x109210cc6050c16 0x1832117c0bd0506 0xc6c28f85830f8a) (w 0xe9c193822f03ca 0xb0c1e882190c1e 0x228c2ea80150c02 0x182c30287570c2a)) (q (w 0x122c0008610845f 0x182c30287e9045e 0x8bc10c893c845f 0x9f60008210845f) (w 0xbae07089c70bb9 0xfcc2f585e30ead 0x26dc17586888603 0xd3623e87fc85d7))))))) (q (q (q (q (q (q (w 0xfee2f282b10d39 0x954054825f0cb1 0x183c0a085ee8847 0x203c1c0880c884b) (w 0x7a4151821f0e52 0x19210fc2d30992 0xb640cb821f0ebe 0x1964078195142e)) (q (w 0xbea10fc7db10cd 0xe0620b86c30926 0x65c1c0821f0ead 0x19603283dd05b2) (w 0x1f8c08680b90abd 0xb40f783f307ba 0x7a419b84c91242 0x266c027887b03ee))) (q (q (w 0x19600a82d300ca 0x8ca05cc2851245 0x13d41a689e9047a 0x1cdc08542339402) (w 0x228c3ef42858562 0x3c0ac806e869b 0x1cac01480c90266 0x10ee24986a88703)) (q (w 0x246c0f1c1e30b35 0xe06395838108c7 0x1cac1c087bd08c5 0xcb43f443818192) (w 0x8ce0dd823288c7 0x183a162c2c514bd 0x119635285a7028e 0x122238c0eb0785)))) (q (q (q (w 0x183a101c20300b6 0x17aa23fc5a700b6 0xea449a44a18282 0x182a256c1e50953) (w 0x12b2250c6a10942 0x5042b444ad802a 0xcb41b244b78c46 0x12ee551882486cb)) (q (w 0x100225ec4930be5 0x15ca260c403044e 0x1e6a269c0c70182 0x275c24180ff020a) (w 0x265404d82a68907 0x26e1b883cb118a 0x200c21382fb0e19 0x40c4d4809b06e2))) (q (q (w 0x1bd424180c109a6 0x91424b801d092a 0x43e8896089a7 0x7424a84d30db2) (w 0x134e1228a83092e 0x280a26dc4950c26 0x2bc38d44dd8566 0xca4045839489bf)) (q (w 0x5544b4408b8b0a 0x5e44ba863689c7 0xb544cd417582ea 0x8560b2821482f3) (w 0x95a16ac15b1179 0x17417e44ed8506 0xbf60b683a280bb 0xe0600a89070701))))) (q (q (q (q (w 0x10a1d1c0150c9d 0x180447981430f86 0x166c1d180a90192 0x7642708047002a) (w 0x70c0c785bd0392 0x1f0c3934047802a 0x78e00a81e289c3 0xe2c24884b50e75)) (q (w 0xeec1b8840d08de 0x57c274438b802a 0x1a0455b873282bf 0x116c1d1824502be) (w 0xe2c34f80150c02 0x30c479862303c6 0x1a8c02380c90196 0x2a41d182510386))) (q (q (w 0xd0a023c0150322 0xf8c35585df0572 0x78e350869b0eca 0xc7418f83410f7d) (w 0x1a7c1b8840d03c6 0x71c35181cf02be 0x116c05486a1048a 0x18040d2886f0d02)) (q (w 0x32c06186230746 0x146435541c7802a 0x3443d583d10d46 0x36407c80510bbe) (w 0x1a8434d830f06e2 0x1a8a07cc6230d02 0x1a9407c869f02be 0x32c06181c7087a)))) (q (q (q (w 0x116c05483a3048a 0x694023886f0d02 0xe8c47980150c02 0x46a023c0c9002a) (w 0x11c12d81a50502 0x3e607285de808f 0x16e208dca2909c1 0x124c00e415f892a)) (q (w 0x57e00a815e838f 0x14740c341e38ba2 0x1c441b083cd030f 0x1a407088b51536) (w 0x1f442d785b103ca 0x16cc1b1858d04ca 0x9462de85c70b7e 0x14cc298807b030d))) (q (q (w 0x9ac148407b840a 0x1a403d81c706e2 0x16fc2d985b103ca 0x16bc2de85c90b8e) (w 0x256c4eb836e80f7 0x6c454807b020a 0x10b402985b503b2 0x1d5c16c82510b8a)) (q (w 0x17342db85cb0ba2 0x17043ed85c303c6 0x6e1d383a50b92 0x27bc4b5838f0fed) (w 0x7dc2da804f10ba 0x124c00e80910442 0xe8400d84950b72 0x1ec200dc3a70ba2)))))) (q (q (q (q (q (w 0x36420382b3039e 0xe1441d85bd0b6e 0x21341b88015068a 0x124c24a801d0b72) (w 0xe9c2e883a1096a 0x1fa400d85bb0b96 0x14e1d285c90b82 0x1c40b8818f0049)) (q (w 0x44c17087dd073a 0x1ecc2da808d0592 0x21441c283ad0992 0xdc41a4835506a6) (w 0x125400e85b9109a 0xe9c2e887db0926 0x17242e087e90036 0x14c2e982e7074a))) (q (q (w 0x940af85bc804b 0x170a012c3a70ba2 0x202c029c58d124a 0xe942e485c10eae) (w 0xac4072838c80e3 0xd343e885af0b1a 0x16c203dc5c10b92 0x100409d807b1432)) (q (w 0x16ec2db81cf040a 0x170c01285c50036 0x17242e087570b96 0x173403885bd074a) (w 0x16bc10a888080e3 0x174c2e6844d1096 0x942e2834700e2 0x17042e4801b0b76)))) (q (q (q (w 0xc6a00dc5c30b96 0x1624104852705d2 0x1ba012c49f0972 0xa5c3c24071804e) (w 0xf643df407b8466 0x6c0d641138002 0x6c1fe405380a6 0x160c3e285ca82bf)) (q (w 0x94609384e5030f 0x172a0b4c1690b71 0xf442e685c30a16 0x94212dc5d30b8a) (w 0x794197839b0152 0x172412d83df0fd2 0x16c42e6801b0b82 0x9462e983d100a6))) (q (q (w 0x173418d81870a3d 0xf7c0f285d307a2 0x17420c3c0530b7a 0x1fcc19d84930312) (w 0x3842d788a307da 0x172400e81870b8a 0x14c2d8801b0b82 0x115c1d8418784a2)) (q (w 0x2a41a285c30313 0x1c343fc87cf0656 0x16bc0f280e10b8a 0x6c06c80530b62) (w 0x96e1ef800080a7 0x14e128818700a6 0x14c161825b0b5d 0x16bc10985d30b7a))))) (q (q (q (q (w 0x17242e980530586 0x87a029c5bd0b82 0x17242e0875707de 0xf74000805307ba) (w 0x1272029c15f00a6 0x82429184b909ae 0x78c029415f85de 0x56c00a8168830f)) (q (w 0xbdc4bd416980a6 0xdc43fc89330bae 0x6c2e085c90fd2 0x14c0ad8187002a) (w 0x100c0b4800102d2 0x5a600d83fd0036 0x170c201816f1101 0x61e02985cd0036))) (q (q (w 0x5a20f1c8c70039 0x2bc0c3416982da 0x826239801c815f 0x1d7a10fc2cb04d9) (w 0x122400e425187ba 0x14ac08789f684b7 0xa46000883084d7 0xa5e24b84ad0cd1)) (q (w 0xea41b280011435 0x4ec14b801d05b3 0x1a6c0f280110942 0x128409d8ae8852f) (w 0xb62173c1e50022 0x128409d83a9082e 0x163216cc1e50022 0x16c2174c591028a)))) (q (q (q (w 0x51e174814f028e 0x1aba174c4b30da9 0x7217bc60500d2 0x87400e431d86e2) (w 0xcee236801c843b 0x721a0c46b0039 0x116c205434388de 0xd36234801c8693)) (q (w 0xde2114c45b0451 0x11f400e435388b6 0xd961bb801c86ab 0x721b8c3750039) (w 0x88400e437588ce 0x896112801c8443 0x72111c2230039 0x201c00e43778f9e))) (q (q (w 0xe1641d801c86f3 0x209a1c5c7f70039 0xcc00e438d88b6 0xeb6322801c8067) (w 0x721f1c6b70039 0x116c433435186a2 0x102e386801c87db 0x7221ec8430039)) (q (w 0x195400e436d86da 0x11a63cd801c88cf 0x72235c8c90039 0x116c193446d8cb6) (w 0x11be22d88fa864f 0x72239c8af0039 0x1df400e447d920a 0x12764bf801c8913)))))))) (q (q (q (q (q (q (q (w 0x7224fc9510039 0x265400e44a1932e 0xb6016801c8967 0x7225ac81b0039) (w 0x21bc00e44d79336 0x13a64c0801c89c3 0x7227ac83f0039 0x116c3ea44f793d6)) (q (w 0x140e4f7801c8a03 0x72283c9a90039 0x275c00e430f861e 0x143e500801c8a1b) (w 0x7219fc33f0039 0x116c5274513941a 0x14864b5801c8a33 0x720c2c1850039))) (q (q (w 0x114400e41ed83da 0xb7e16f801c88a3 0x72108c45b0421 0x24400e40018002) (w 0xc8e191801c8123 0x72291c84d0039 0x48c00e404f809e 0xbce179801c8247)) (q (w 0x72297c7bf0039 0x1ccc00e45318ee6 0x14d622d88728a67 0x721fbc3f70039) (w 0x120400e45438f0a 0x154643d801c8903 0x111200fc01f0039 0xcdc00e444588b6)))) (q (q (q (w 0xdbe22d836e866f 0x72107c20f0039 0x116c43043398672 0xdf622d837c8aab) (w 0x7217cc2f90039 0x7bc00e41f783ee 0xc6018801c83df 0x7210cc2190039)) (q (w 0x7ec00e41bb8376 0x6de0db801c83f7 0x720bcc1790039 0x120c00e42c5858a) (w 0x22e045801c8907 0x72119c2330039 0x12ec00e45618ff2 0x26e04d801c8977))) (q (q (w 0x72109c45b0425 0x116c0e34047808e 0x44e089801c838f 0x7203dc07b0039) (w 0xb6400e42918522 0x9ee387827a803b 0x1a4216cc4631435 0x1f2c1a942b5856a)) (q (w 0x116e1b382da86a7 0xe2408b8241014d 0xdc41cb809901aa 0x304467822508e6) (w 0x29e48b861c8133 0xbea06ac2350b25 0x11d42ef4117892a 0x84211ac6a30d3a))))) (q (q (q (q (w 0xcc42cb4241874e 0x118e0a983148713 0x165c2fe82270359 0xfcc2ed8149027a) (w 0x11ce33686750b72 0x19b433a83ef05f9 0x5341c442fd88e6 0x19a20a6c66d0cea)) (q (w 0x536239814d05fa 0x5360a683f30bb5 0x53417ec13b0801 0xe261d48404829b) (w 0xf6c41e82410001 0x153c1fc43ef85fa 0x4ec1f782fd029a 0x1fa41d281ac829b))) (q (q (w 0xbf43368675029a 0xfbe05885b8829b 0x176c0a685970292 0x12a42dc414d8276) (w 0x5342fe85db027a 0x4ec0a583ee829b 0x5362ed814d0cd2 0x244a049c0930685)) (q (w 0x4ec33686750bf2 0x19d410a414d829a 0xe443243ef8cda 0xaac176403982ce) (w 0x20aa1fcc66904c6 0x19b433a82110426 0x11d61ef800088e7 0x132a1f7c3ef0c41)))) (q (q (q (w 0x52c2e043018602 0x1a7a265c69b0bc6 0x23c28640f981f2 0x23e23481e305be) (w 0xf6c3f3829f1005 0xc741d387db070a 0x14ba14fc36d03c6 0xc7433688030b0a)) (q (w 0xa7c25042df8cea 0x19b414fc10908da 0x10ba1b6c675011e 0x143418787d3005e) (w 0x26a017c31d0cea 0xb7c017861d0a0e 0x19d404781e3044a 0xf2a017c36d075a))) (q (q (w 0x19b4047802f053e 0x19e2017c31d0cea 0xfe4264409b902e 0x147404d867f069e) (w 0x49c27287110f72 0x2a405d83a7029a 0x1f9c33b8333073a 0x148c1a2802f080e)) (q (w 0x17f425083cb01b2 0x253a04dc31d0f52 0x10d204dc09b063a 0xfbc068429f863a) (w 0x2404d829f018e 0x234550409b863a 0xf2c028809b0c3a 0x146017831d0a46)))))) (q (q (q (q (q (w 0x14433686750ab1 0x144213840a80a3 0x124c25a402f805e 0x27a2028c41b082a) (w 0xc9402886f505f6 0xac418086f680a3 0x106c19082ab0566 0x9401f409b8832)) (q (w 0x123432486e9089a 0x18cc1e286f50926 0x1a3404d82450d6a 0x65c0cc81931202) (w 0x1c541d886ed00a2 0x6640c989010dda 0x77c0ea4025832e 0xa2c1db89e880a3))) (q (q (w 0x9601286750232 0x12ca04dc3a91069 0x1054012841b0926 0x250a012c3c50dea) (w 0xf1437a411987be 0x9400a8675092a 0x1d741ef875e804b 0x65e12f84448327)) (q (w 0x22920ccc3a90199 0x41ff428b804a 0x8560128214853f 0xb7e01285851265) (w 0x1d5a180c0250651 0x943b2430f804a 0xc9601287da8643 0x1612005c0250015)))) (q (q (q (w 0x942434329804a 0xf16012843c86db 0xfd21fcc025110d 0x941f043f5804a) (w 0x105601288da87c3 0x143220cc0251315 0x9419f441b804a 0x109e012872c867f)) (q (w 0x89a0aec02502b9 0x942974227804a 0x111601287e8887b 0x7c2234c0251305) (w 0x940b541f1804a 0x11b6012891282d7 0x39a198c0250661 0x944c640e7804a))) (q (q (w 0xdbe012836e890f 0x22a241c0250905 0x94260408b804a 0x1ee012807a891b) (w 0xb62260c0251199 0x9408942d9804a 0x84e01282128227 0xe2126c0250499)) (q (w 0x940474039804a 0x960128558811f 0x11c2283c4930d89 0x28a238c309060e) (w 0xbbc17881cb057a 0x157429381f50ad6 0xc1c40b844d0aca 0x1af410286250616))))) (q (q (q (q (w 0x5641fc41f5892a 0xd74301805f0b3a 0xc0c183830513b2 0xf941e2843c85e3) (w 0x112c261829106a2 0xbc429b87b90886 0xc2c181830706aa 0x4ec3f542f18d5a)) (q (w 0xbc436481f506a3 0x125c24a86c50d72 0x2a0fac6510d32 0xd6428d8075006e) (w 0x10044ed81010172 0x27dc295816f049a 0x180c02c805f0b3a 0xc1c18289d906ba))) (q (q (w 0x205c35c400b8606 0xc1c29b87b9006f 0x136a05cc6bd0616 0x2e4356800b13b2) (w 0x1002005c307060a 0x2e60b781ad044e 0x125436282f10d71 0x194400586c9092e)) (q (w 0x13f435c400b83ea 0xc144ec85370f72 0x7d6341830b060e 0xd8c2ce81570fd5) (w 0x7d430184950d8a 0x55e32886bd0016 0x1a0c12382f10d91 0x1af432882050016)))) (q (q (q (w 0x1b140ab86990d72 0x2e3568497092a 0x29620abc0011055 0x1ab407a8069095a) (w 0x364164851b0c06 0xc940128803081a 0x19ac328831d0606 0x111420641f58016)) (q (w 0x102c0bb832f0a36 0xc0c18e885103ea 0xda0bbc00b0cd6 0x3641e185470f5e) (w 0xc241858307041e 0x1b24005866b0d7a 0x194201bc1770d62 0x180c0a281f588ae))) (q (q (w 0x2a405e80c90b7e 0xc1c182801f006e 0x2c33580150d32 0x180c0fe81f4806f) (w 0x2f406580c90672 0x2c3358307060a 0x7d635680a9006e 0x13a0fec4290715)) (q (w 0x144c28d848705a6 0xdc0d381fd036e 0xe2c11082570372 0xde005866b03ea) (w 0x151c29c89d90ca1 0x1a0c0bb86b108e2 0xc1c18286ad006e 0x82c29388ca83eb))))))) (q (q (q (q (q (q (w 0xf0c2f0859d0a96 0x4dc06c815302b2 0xc2418380c90e56 0x1a0c35e80150d32) (w 0x19ac0bb86b1006e 0x7d60fa86030016 0x146c3fa83630b39 0x54c099895d018a)) (q (w 0xf0c07285e101b2 0x1e0c23886030612 0x7d402c835d0a6e 0xc1c18286bd0d5a) (w 0xdc34181770d62 0x1af201bc00b0cd6 0x5434c80dd040a 0x2a40bbc00b0cd6))) (q (q (w 0xc141ae853b08ae 0x3240bb41f5860e 0xd7429d81f50c06 0x2c3358307060a) (w 0x16740ac8aba82ef 0x164034805f0c06 0x1ab4005866b02ee 0xdc1a885068017)) (q (w 0xff2005c6510016 0xcbc18040378002 0x18c074812882ef 0x2c055899880c7) (w 0x7ac147862281d3 0xa443bd41eb83c2 0x73c11a87c883eb 0x46c23b86008417)))) (q (q (q (w 0x14fc1b4808313ca 0x101c20481850aa6 0x13642a4897505b6 0x145c1e985050f5e) (w 0xaac14d88830a2a 0x7d407c85df0416 0x73c11a86ab068e 0x20e1dd80010776)) (q (w 0x284430087d10235 0x15241e083d10222 0x15942b1850909d6 0x20c22587b50f6e) (w 0xeec07c85df068e 0x18640a284228107 0x38c18885b502f6 0x153431181ed0412))) (q (q (w 0x3dc07980d900e6 0x244110801501e2 0x1ce26b81790556 0x11b2071c5250251) (w 0xdac18040f78276 0x5444888abc81f3 0x166c0a186008223 0x170208dc1470b7a)) (q (w 0x24720a3c605140a 0x3b4007800903c2 0xcfc38240ed817e 0x44158a8282a3) (w 0x2a0a0f0c09102f3 0xa0c06b41ed874e 0x41c084856681af 0x299c0e083b083eb))))) (q (q (q (q (w 0x82e30786910bde 0xec41a28a6f0891 0x2a0c0c28523080e 0x203438186f90926) (w 0x25400b87ff088a 0x3fc10584e50f72 0x19e2083c0f5020e 0x2340834185892e)) (q (w 0x4fc16c85a6811b 0x2342f7860f15c2 0x23600b80ff01ea 0x19e41b983bf0829) (w 0xdda07ac08d001e 0x3d424b83650696 0x14c2046c08d001e 0x49426d8497075e))) (q (q (w 0x26a07ac4e30cf2 0x36a07ac0f5012a 0x54c48840db84be 0x122427a829281ff) (w 0x254037872a820f 0x3c0048397027f 0x1cbc01f420b817e 0x2acc13786f90762)) (q (w 0x18ec10583a70e06 0x1a9414a82b5048a 0x3d407f85cd002a 0x1e7437c420b8016) (w 0x674176851d0af6 0x242c1d8805904be 0x82c0ac813710c6 0x2fc35282b50296)))) (q (q (q (w 0xa5407a85cd002a 0x203202cc0ff0bde 0x19e424b8a8306e2 0x1c202cc0590182) (w 0x4e40ac8ab3074e 0x3c06088cf0132 0x16602c869101fa 0x2cc1b883a9072d)) (q (w 0x3d623484008133 0xd0a07fc403002e 0x1f8c1b88a65047e 0x2a412b825d0372) (w 0x1b5209bc223002a 0x183c04686e100ba 0xfcc0dd405d80b2 0x2994348805d0e0a))) (q (q (w 0x4ec13b828103ee 0x5942d381670d4a 0x11ea02ec25f01fe 0x183c02e8679015e) (w 0x59c352816100b2 0x97c07f81650b4e 0x183c09b847a80bb 0x16c071413780b2)) (q (w 0xa320ddc3b10e5e 0x58412f805d026e 0x5942d381670d4a 0x9bc0dd405d81fe) (w 0xfac2d385cd0e06 0x4de04680590c1e 0x54615582b302a1 0x5440ddc3910761)))))) (q (q (q (q (q (w 0x5c34883eb026e 0x4ec02c860f011a 0x169c0b386a502c2 0x17602e80ff02ca) (w 0xaac0e488f50761 0x3cc2a88533003e 0x59c352813b00ba 0x17607f81650b4e)) (q (w 0x1a942e6826108f5 0x2bc0b285a702ce 0x3fc0b0805d0cf2 0x169a02ec0590c1e) (w 0x183c00b82150376 0xacc00a86a500b2 0x164307869107d6 0x3fe00a86a5011a))) (q (q (w 0x5841da82d1023d 0xa4a04fc0f3013e 0x28600b80a1084e 0x594397847f0b15) (w 0x84c12f809f0142 0xb5c0b1819d034a 0x16400b80ff0762 0x27e00a86a500ba)) (q (w 0x5c00480f304e5 0x11fc07140a1801e 0x3ce30783b10e5e 0x3cc137882b0e05) (w 0x183c1f580150d4a 0xfcc2e6808d00b2 0x85404f87050142 0x27c38289fd002e)))) (q (q (q (w 0x119400b815c813f 0x183c04f81450b9a 0x61400a86a500b2 0x3d4201405d80ba) (w 0x2861d38ab2813f 0xec2079c3a907f9 0x1a94212808d040e 0x19e402e8059002a)) (q (w 0xfb418740f5892e 0xff407a808d002e 0x5b43a140a18142 0x266050809881eb) (w 0x1be436a884f0e09 0x1e0c54183a700f6 0x5433c808709ca 0x25d2043c5cd0dc2))) (q (q (w 0x3a207fc347089e 0x1594275812700c6 0x14a4296840901fe 0xf541b4853d0a82) (w 0x213c3f083c307a6 0x28bc2f7863b00fa 0x17457085cd0c1e 0x28437c834700b2)) (q (w 0x18e36a808d0dc2 0x152c275822d1169 0x183c2f786e100c6 0x16402e8ae1011a) (w 0x133a02cc0990daa 0x2c002405d8016 0xfe005803e800b 0x122030c00b00c1))))) (q (q (q (q (w 0x2c1e640498016 0x2e005820280c7 0x1f1a039c0730a65 0x2a406583390772) (w 0xbb44fd820e80fb 0xdd41ca408d80fa 0x26625884af0842 0x230c066815b123d)) (q (w 0x1afc205839b03c2 0x22241f082c7044a 0x206449940e9843a 0x12ac0eb8375054e) (w 0x3a419984210316 0x1afc44483e1058e 0xb52074c225043a 0x3a207fc8190d7e))) (q (q (w 0x2a0c00a83a701ea 0x1642b340e9802a 0x222404c83bc81eb 0xea454184810512) (w 0x3d400a800f019a 0x29941d388888133 0x5454180ff058e 0x26604c8819058a)) (q (w 0x2c2066c1f50835 0x1c5a067c0cf02d2 0x33c57040f581d2 0x3a43b683b1040e) (w 0x264066812501ea 0x3a43dd860e81d3 0x1afc04340e98132 0x2064067860f0bde)))) (q (q (q (w 0x26406680e90706 0x128400a81ec810f 0x24003810d010e 0x78204cc125010e) (w 0x266043809901f6 0x264307810503c1 0x7840434099810e 0x31c16f8a82819f)) (q (w 0xc7420d88030176 0x21c0048099019e 0x1b52043c6bf002a 0x941ca832b0312) (w 0x1afc1e783cb068a 0xc7408c85ef0282 0x7b204cc0870d4a 0x2640fa84a10196))) (q (q (w 0x9408940998152 0x31c40c87a91006 0xc7435f80990c1e 0x26421a80cc8133) (w 0x25641494099863a 0x97402782570e4a 0x21c54184950442 0x2640f085670e06)) (q (w 0x13e1d483a700b2 0x13e0278099006d 0x13c204cc09902f1 0x7fc133826f09de) (w 0x51439f808d0366 0x173430781c10556 0x2f406483390762 0x1b5404c82450196))))))))) (q (q (q (q (q (q (q (q (w 0x21c352804f0152 0xbaa027c63b0dd6 0x5401a4087824a 0x23600a81ea806b) (w 0x115204cc01501a5 0x9441b740bb802a 0x18540da85d48197 0xc741e540cd8c02)) (q (w 0x34e0db808e819f 0x1922074c2810c91 0x48c16882cd09d2 0x48a07ac6cb005a) (w 0x9fc32481e70122 0x174c03980f504ea 0x4943658145003a 0x1a5a039c0150d56))) (q (q (w 0x24417940f583fa 0x8f432481b905ae 0x3f452e40fb83f6 0x2d41c5820f0202) (w 0x127400a80fb0fc6 0x1f8c05e80f481f7 0x3d634b849d002a 0x6e41c5807d003d)) (q (w 0xec40fd823d0c92 0x1aac07d861501ea 0x1f634b825f002a 0x2ac071806109e5) (w 0x126c14185d308a6 0x191c12f807d0cb2 0x18600a86ab048a 0x1c4428e845305dd)))) (q (q (q (w 0x18412b80a9024e 0x65416882e501b2 0xec400a86ab0442 0x1482030c2ab052a) (w 0x13840d286490486 0x8f407440f58442 0xa5403080f500fa 0xb419c825680c3)) (q (w 0x94c38240e98442 0xec400a86ab0db6 0x3a426b825f0392 0x129c1cd406180c2) (w 0x1d5452e8031096a 0xe2c107810101fa 0xa5403e80610c2a 0xb4408082e481eb))) (q (q (w 0x2fc06283390eaa 0x192407a8221002a 0xa5403e82770502 0xa8203ec0610c2a) (w 0xaa40e483b108a6 0x6743aa82ab0202 0xcc270802d01d2 0x884030861500fa)) (q (w 0x1d52030c0150d56 0x884019802d0ee2 0x18403986150276 0x12c45582e4805b) (w 0xaa410787991356 0x185400a82210d96 0xb6016806100e6 0x7bc062855f0ba5))))) (q (q (q (q (w 0x3f42fa87550296 0x185401680f10202 0x54355806100e6 0xce054873e805b) (w 0x105a030c7e50d45 0xbec1cc4073894a 0xc4438f80a9038e 0x66a03ec319061a)) (q (w 0x10bc20b843f038a 0x224a05fc30d062e 0x1f40a380e9817a 0x5417b80bf033a) (w 0x15340c0830d0762 0xcdc0e4818f12e2 0x1f60ec817d03b6 0x63c0d4843f085d))) (q (q (w 0x66420b40bf83b2 0xd0207ac77901e3 0x6a421789bf00e6 0x1f405f81d9031e) (w 0xc3418883170302 0x64c3d0407382fa 0x1d7c1f4821680fb 0x25440684da817f)) (q (w 0x494135810f0262 0x23e24b808e81f7 0x53409d87810302 0x11d408b881481ff) (w 0x3fc07d8265092e 0x4ec3318015029a 0x3fe000840081f7 0x604047810d892e)))) (q (q (q (w 0x53407d87bb0182 0x3ee09d8663002a 0x23dc3dd87a113e1 0x233c039810d020a) (w 0x53409d80fb0cc6 0x1141384073802a 0xa3c46987f50172 0x11609d80730026)) (q (w 0x1ce1d084690111 0x22600a84950299 0x1fac2f981490b55 0x22409d8045030e) (w 0xbec20b40398072 0x22401c80458632 0x22624a80448073 0x2e630281430b3d))) (q (q (w 0x854006801701e9 0x28ca07ac039002a 0x3d40c38015027a 0xe94117880a81eb) (w 0x1fac01c80f51272 0xfc423640f58276 0x8340c380b90276 0x4ec200803901ea)) (q (w 0x53201cc13b0162 0xdc4049408f811e 0x6040bf849e8127 0xe6c1be839c8173) (w 0x4ec012840081eb 0xccc07a83e7001a 0x3fa07dc009018e 0xe7418e810d8276)))))) (q (q (q (q (q (w 0x3ee07d80c70666 0x189c2cd81490bbd 0x44e10a811a821f 0xe4254811783ca) (w 0x14a07dc0fb001a 0x188c2a681450712 0xf7c07d80390276 0xf7c09d838880a7)) (q (w 0xe402980130226 0x4400982d880a7 0x1532008c03903ca 0xe40298011096e) (w 0xe4173401181f6 0xea408d4053802e 0x14c1ef821507fe 0xe409d8011002e))) (q (q (w 0xf2431386228023 0x24d419280250fa2 0x118c265878101f6 0xe409d8133016e) (w 0xb240c0808e80a7 0x1e0407d80530206 0x11bc20040538276 0x14e029831d0276)) (q (w 0x15a40a5895b0265 0x23e09d878101f6 0x23c3a388d30c4d 0x234c2cd408f8276) (w 0x188c3a381870292 0x3ec01c808f0bbe 0x14c231813b0f02 0x10ac10440118022)))) (q (q (q (w 0x20c35140539216 0x1e40df803a8107 0x53c468403b80ea 0x1a6c2cf87790136) (w 0x3ec01c83110026 0x1e6087818680eb 0xea4077805700e5 0x15c3d1862280af)) (q (w 0x244420283a90036 0x3ec01c813b07e2 0xea4087801a80af 0xe403c401b8072) (w 0x4ec00d840280e7 0x6c02b80f68037 0x52c25e401b80ea 0x5c17e84690876))) (q (q (w 0x43451083a70072 0x61c07d8935074e 0xea008c0110952 0x100c1d2832500aa) (w 0x1ac00980fb0162 0x4600d80110276 0x6e2548147022d 0x6a008c0390022)) (q (w 0x1d144d6401b8072 0x63404e818b029e 0x188c03a801900de 0x4ec008801b119e) (w 0x11d201dc0fb0072 0x1f443f5841f1442 0xe4311803b0952 0x6c09d88cf01f6))))) (q (q (q (q (w 0x27c03940398022 0x4043fa8133016e 0x4400d80390026 0x3041cb40118276) (w 0xc7c21e401b86e6 0xc8201cc3290116 0xee11985430872 0x15e16e825b05fd)) (q (w 0x86a035c05d09f5 0x28441d8406f82ca 0xc6c28e871100e7 0x258410a85f30562) (w 0x146424986c70e06 0x10ec00889d5139e 0x1e611b83b080eb 0x1b8437c8703092a))) (q (q (w 0x22e03a86d50d22 0x292047c215010d 0x115c3c7832b01d2 0x4941d88a75040a) (w 0x26e34783470116 0x16641ce808f0825 0x152c4ec83630656 0x29d410280490a76)) (q (w 0xd1c04d80a90762 0x1a14345861f0d1e 0x17b2047c08b024a 0xac455a85cb13fa) (w 0x1bf443589cb04de 0x814034871d13be 0x1c4428e83b1046e 0x23c12280750116)))) (q (q (q (w 0xec2039c08f00e6 0x1b6c03785a11492 0xec2047c2b307f6 0x1474288829b039e) (w 0x484369808f0636 0x22c09280730d0e 0xd8c03785a280e7 0x1cc415980870dce)) (q (w 0x81403481cf0f3e 0x1b3434486df0762 0x17ca037c08b00e6 0xcc410a82630216) (w 0x1c4426e851d14e2 0x1742039c67d0d8e 0x258403984df1436 0x23e07587630cfa))) (q (q (w 0xf5c44c833114e1 0xac407585450cb2 0x20dc1bd807e8137 0x143a585410256) (w 0x2b41cf851d03a6 0xff408582850156 0xd1c19882630b72 0x176c30d866d01d6)) (q (w 0x19c33f400587de 0x165c2ed809b000a 0x23c24a866d07de 0x9f453e834706c6) (w 0x1bc4848a6b0ec6 0xa6a002c0750116 0x104422c40678f4e 0x8dc351406f881e))))))) (q (q (q (q (q (q (w 0x1a0434f82450746 0x1403a869d0ef6 0xf7c17e40058022 0x1474288806680eb) (w 0x1a5406f82b10636 0x10340c0838480cf 0x78a03fc32308ce 0x119c206817f0302)) (q (w 0xba045c31d07d2 0x2fc27b408f892a 0xb8c225838c8137 0xab406c80a30e16) (w 0x1cc42b882af0566 0x94c10980490f3e 0x1e9c2f98069040a 0x1a5438180670762))) (q (q (w 0x146437986430d8e 0x19e21d80050926 0x30c17c87e304b1 0xea4068880505c2) (w 0xff404587b30992 0x2044428840d0fce 0xf7404d831d019e 0x22e092800500ce)) (q (w 0xf641ed80250879 0xbe42478258804b 0x34455482230126 0x33c206807f070a) (w 0xc7442880250646 0x14033808b0136 0xc5425e4067824a 0xa5a03fc13b0282)))) (q (q (q (w 0x14092807f062a 0x7203fc0670276 0x14033807f00ea 0x1d61088067824a) (w 0x2a405783a90ac1 0xd8c2d58073024e 0xbc01280cf01b2 0x1d8c53e808f1506)) (q (w 0x1403a809b00ce 0x44033877b024a 0x1aac39d84c8800b 0x19dc4b9866e80cf) (w 0xea414f40738ce2 0x142452a804880eb 0x22e1d5887080ff 0x84201dc3c50075))) (q (q (w 0x202c2d54093802a 0x1d8c541809b86c6 0x24c00a8001092a 0x199c03c8676813b) (w 0x24c04e86710cde 0x9404d4079802a 0x5404787631506 0x49403c809300fa)) (q (w 0xf5c22e80d480f3 0xc3c4154093899a 0xd9c049809b8cfe 0x19c43368241072e) (w 0x5433384730bb6 0x160c22f809a8127 0x8e4272874f0f06 0x176c1f680930152))))) (q (q (q (q (w 0x90433686710cce 0x1e400a849708e6 0xe2049c07902ae 0x1f401cc31d0866) (w 0x1e60498079024a 0x24e4458407d892e 0x1f433780150482 0x21b203cc01500f2)) (q (w 0xcac19789d90642 0xe6c1b5817680fb 0xecc2224093872e 0x1e204dc9391016) (w 0x25c01a40798022 0xa1a01ac48907ee 0xd41aa841d00ae 0x15e03c84da806b))) (q (q (w 0x25e34a8ac90e15 0x2761d380011029 0x2522052c09b11fd 0x125c01a40ab80f2) (w 0x15c26080ab02b6 0x212c21385d48157 0x183c0528609033e 0x183c2518615056e)) (q (w 0x2ac03c85ff0c0e 0x125c04e40a580ae 0x2ae24b8038813b 0x27402b40ad80ae) (w 0x126c02280ad014a 0x904201405780ae 0x225204ec15b002a 0x142a04dc66d0136)))) (q (q (q (w 0x29633880e507ae 0x17f40ad866d0919 0x2b602b801500f2 0x19bc0528015005d) (w 0x124c056867f0572 0xfbc2ed86670cf2 0x5402b86770cfa 0x26e00a809a814b)) (q (w 0x19bc04d89570ce1 0x27401a867f089a 0x56c05286790cee 0x199c1f785fd0bb6) (w 0xd600a807900ae 0x109a00ec16b0039 0x54c213405782ca 0x26e0ac848c80f3))) (q (q (w 0x27622682c10145 0x136a052c03902ad 0x1ea056c035000a 0x11405240bf874e) (w 0x2b624b80ad0936 0x272030c03500c1 0x10e4045409d8462 0x34624c86868117)) (q (w 0x28e406883fb117d 0xb22068c0350d0e 0x32418e841b10a2 0x14441c3825481ab) (w 0xa8428e825f033a 0x73c10289df007e 0x3ae01a890281d3 0x3be196822f1435)))))) (q (q (q (q (q (w 0x18044798a670bbd 0x2ea07bc0350d02 0x5644d988d31572 0x40e50a870481f7) (w 0x23407d80830d3d 0xac401f40838fae 0x3bc10a81f30baa 0x81430688ff0bee)) (q (w 0x17fc30086070926 0x1405686130c1e 0x22fa01fc3b1006a 0xac433889c501ca) (w 0x84410285db005e 0xd4334866707de 0x10ec041408d815a 0x23401a86810d3a))) (q (q (w 0x17ca041c3b1007e 0x25e07d8111012e 0x25c077c3631485 0x147c288874b0b06) (w 0x234385886b0a3a 0x124c34a8519040a 0x25c04d80ee812f 0x14c1ce40978a32)) (q (w 0x14e23b822306e2 0x23406488e702b2 0x564064805281df 0xfc0418097011a) (w 0x6744f940538762 0x17c28e877f0a22 0x1b7c15888cb01ca 0xa8202fc5ed0b4a)))) (q (q (q (w 0x73c10280e902e6 0x394158899081cb 0x81405680d100be 0x9741a6842e80bf) (w 0xac0148851038a 0xbd427c8875004e 0x32402f80ed02a6 0x3bc029805f81aa)) (q (w 0xec40468083012e 0xacc0814053807e 0xba4537879f056a 0x1a4402c84770f86) (w 0xfc02986790d4a 0xfe05680350762 0x299a029c4451055 0x155c2ed82b1025e))) (q (q (w 0x19a433383ef0bfa 0x19a02cc0ad006a 0x118415580850896 0xa7414d82bf0ada) (w 0x1d3c3dc80610d46 0x3dc2ef84e501be 0x1a04300869d11e6 0x18602b83a7006a)) (q (w 0xafa033c053007d 0x29d4344868f010e 0x284436f40838bfe 0x14740e787110c1a) (w 0x21610289df117e 0x17b42f38069057d 0x8ac04282b10baa 0x22c03380d10106))))) (q (q (q (q (w 0x15c03082050692 0x18601f83a70762 0x5c4033c2131055 0xe9c06b80610fd6) (w 0xec402c803f006a 0x164052803e80b3 0x186045805280b3 0x23c2041c03f0692)) (q (w 0x23d408e85a700ae 0x1ec53787050566 0xd4352803f0106 0x70430786d50d22) (w 0xfa041c0590762 0xafc37c4085874e 0x21404186e107d6 0x1b5430783b10382))) (q (q (w 0x2b444b405980b2 0x245c1c980928107 0x6c0d680830192 0x16401f83a707ce) (w 0xfc13c80588037 0xd4c007813e810b 0x21404180c9101a 0xfc1d383e70036)) (q (w 0x11143e8401b80b2 0x732041c1ad0766 0x19bc2cb85db138a 0xd4334866707de) (w 0x17c4734087815a 0x6c1d8808701d6 0xad200dc059010a 0xec453788f500f2)))) (q (q (q (w 0x1a9436a80850b4e 0xd401f80590036 0x144b886048037 0x2b400d866d006a) (w 0x16008801b0bf6 0xb3c002401b852a 0xfe0848004806b 0x1202cc1050009)) (q (w 0x3f4002405f8202 0x216151800480f3 0x12043c2a70009 0x6c0ea408d854a) (w 0x25e11080048127 0x12056c2cb0009 0xde400240d183ae 0x37e1c5800481ab))) (q (q (w 0x12072c8ad0009 0x1ef400240e9869e 0x3b6467800481d7 0x12077c49d0009) (w 0x12d400240f78832 0x3f6270800481f7 0x12080c5030009 0x1314002410382c6)) (q (w 0x2460488004820b 0x12084c1230009 0x18e4002410b9032 0x43e29a8004821b) (w 0x12088c1f10009 0x10b4002411384da 0x7e00f8004822f 0x12073c0e70009)))))))) (q (q (q (q (q (q (q (w 0x83c00241198336 0x4762aa80048237 0x1208fc1f70009 0x19400240318062) (w 0x4860fd800480cb 0x12091c4510009 0x87c00241278702 0x6e00d80508257)) (q (w 0x12028c1dd0009 0xb4002412f86fe 0x160278004805b 0x34c23584bb0171) (w 0xeb4206404f863a 0x12cc18e804f0922 0x217419d404f88d6 0x6a042c3e3010a))) (q (q (w 0x29b200dc1df09a2 0x2e60ca812b0476 0xcac03e889f13b1 0xdb203ec3b10736) (w 0x364039861d020a 0x1f41b3809508de 0x19dc120885f072e 0x14ec1a4808b0cde)) (q (w 0xc3c26440738a96 0xaac11880a30896 0x10c3c7873f0396 0x1242b880730152) (w 0x124c339861b040a 0x8441d883490116 0x176a039c6770cf2 0xf941fa86711462)))) (q (q (q (w 0x1cd4074830107a2 0x229c08780d103d2 0x19a405680b91112 0x19bc108808b00e6) (w 0x17f433b82410692 0xec424b8557092e 0x6e00d80a280e7 0x13fc0d081830125)) (q (w 0x38c020805d09f6 0x1061028253098e 0x1aa02ec0530d3d 0x184108406b8102) (w 0xfbc2ed40618692 0x18403ec671146a 0x155c33b866f0cfe 0x1cc24b85fd0762))) (q (q (w 0x3ac06d810280c3 0x6bc00d40738186 0x10c3c782bd0582 0x1242b8873f13c6) (w 0x10200dc069040a 0x38c2c580810042 0xbb2020c20500d2 0x9ea021c2690576)) (q (w 0x46402b819d11d2 0x131a024c0150762 0x206102877f013a 0x814034803304b9) (w 0xd448089b5090e 0x19407b81130556 0x28d402e4033802a 0xec403480570bbe))))) (q (q (q (q (w 0x1aac04587d90d46 0x541d880e70066 0x24e030834900bb 0x1114206810501f1) (w 0x38414585f4812b 0x1d5404a86e7057e 0x2761d880690dfe 0x2a402081971019)) (q (w 0x126c2ba803d0036 0xf6193882a8037 0x1134020c4d50862 0x1fc2b880530036) (w 0x8141d3809d00d2 0x197406e401b8762 0x5d4317407f89d6 0x1cc30b80530036))) (q (q (w 0xd2412283a70116 0x1fc2b8806f0aca 0x6e1d8820500d2 0x156c23c88490971) (w 0xd7c21b81b10006 0x113404084d506c2 0xcc00d80928007 0x6e1d8806101ce)) (q (w 0xa62020c3a70081 0x2c18d85a100ae 0x2a5402085710a4e 0x6c367862b0d3a) (w 0xec400a80e70066 0x5421d400b80c2 0x4a200dc0610016 0x8438881a100d6)))) (q (q (q (w 0x1dfc39f851d03a2 0x140415582ef0f3e 0x19401981910356 0x190c37e8069048a) (w 0x1c2a010c2050926 0x190c37980210006 0x124c2b885890dfa 0x814122806900fe)) (q (w 0xec4030801b0a32 0xcf453240038016 0x17ba005c065025e 0x2543708a3500ce) (w 0xe9c04586170ace 0xd24073800b0e0a 0x2acc37c80a10daa 0xec403080030382))) (q (q (w 0x2e01a833c8007 0x12200dc06511fa 0x1424066871d04be 0x113402085710a4e) (w 0x1834073801b0c2a 0xc30780150c02 0xc24580610762 0xccc07a40038022)) (q (w 0x8a40ca81d88037 0x6a010c10d023a 0x21a019c05900f2 0x31c019404183b2) (w 0x32400d80a68067 0x91403c805900be 0x126025811c8037 0x82025c06d0269)))))) (q (q (q (q (q (w 0xaac47a40498092 0x234334866f0b2e 0xec40058229092e 0xc04d811d0392) (w 0x22c04a400b8422 0xf2010c3490042 0x45433c403d874e 0x176c33886770cfe)) (q (w 0xec401084970cd2 0x27a005c2110016 0x2e001800b02a6 0x3b406081591239) (w 0xc005800f801e 0x14641b18ab28017 0x44407380219486 0x3c06486191236))) (q (q (w 0x108401e40538e56 0x8406483a70736 0x1cac007891b00a6 0x9a005c0030016) (w 0x4e4108800f874e 0x860058003018e 0x4e2013c1590095 0x102007c0c5001e)) (q (w 0x97406587e31182 0x1c03880f5128a 0xac02880270012 0x3c06281390052) (w 0x1e001800b0042 0xc00381550e8d 0x1eec0608048800f 0x2e001801513ee)))) (q (q (q (w 0x1e0058011000d 0x2e24b803301c9 0x5640058ab9122d 0xc003807900be) (w 0xc0058006801f 0x641b1810a8017 0x6603c805f0c5a 0xd4c00c80c51019)) (q (w 0xc003805900f2 0x842005c00f0016 0xc003800b0036 0x2a406c811a8007) (w 0x7c1d887c70252 0x7c1d880690006 0xc01d40078006 0xc05f877a8017))) (q (q (w 0xec41278004801f 0x10c10040198006 0x1474031867d06ae 0x2a6c3888335074e) (w 0x38445a86bb057e 0xfbc33885db068e 0x186c3398677005e 0xec400180690032)) (q (w 0x6c05f87628037 0x1dea007c003001e 0x1f200dc003014a 0x6433b867f005e) (w 0x6600183b100d2 0x6c00c80a50ec5 0x3e0088003001e 0x3c00180a50ecd))))) (q (q (q (q (w 0x97c0ce80fc801f 0xec4102871d03f2 0x6f402340198006 0x24040d280df01fa) (w 0xc0328121006a 0x101c096869e8043 0x7c352805d0072 0x4400384e50f72)) (q (w 0x602013c0030d46 0xc740f18117081a 0x212014c003004a 0x4b422384070392) (w 0x1a7c3528347089a 0xb401380910052 0x7c04b86a30042 0x1c27287b90006))) (q (q (w 0x86300800f0022 0x1c44282851d0031 0xec4003806909ce 0xd6a00cc003003e) (w 0x40403b84bf009a 0xff4192838f00aa 0x3f42c881c3037a 0x8640d2836301be)) (q (w 0xd4014854d11fa 0x19408f81210122 0x1400c801f012e 0x29200fc0110006) (w 0x4242ea40278006 0x57c15582c30122 0xb422680270c26 0x81400c860d003e)))) (q (q (q (w 0xec400880050042 0x11f2007c00f0006 0x240d18a5d020e 0x32409380df04ae) (w 0x6c01380970246 0x55a004c00f0006 0x20c458401b8006 0x8600780ab0cde)) (q (w 0xa60018025019d 0x49400184db005d 0x6c010c021001e 0x134c44a87628037) (w 0x3c00180050136 0x4542ed402b8036 0x24245358a7107de 0xac541812509b6))) (q (q (w 0x84004800f0762 0x41a004c0110036 0x95c03c8a5d0372 0x48c064810d01be) (w 0xc0048097001e 0x11f425384408037 0x5ec52e803101f6 0x43406f825700f2)) (q (w 0xc04b81230192 0x26004800f0036 0xc287800b0001 0x258c24a86208003) (w 0x2e4002809902de 0x2400a80ad0002 0x12141e340018006 0x13c012831d080e))))))) (q (q (w 0x8542d5400b8006 0x1b9451a83631466 0x279c53884950016 0x1ee40348003000a) (w 0x2bc1d887c709ca 0x543b18009002a 0x2e00480270002 0x176c51a808f0ce1)) (q (w 0x19f433f867707de 0x5400585570cde 0x2401383b10002 0x2400a87670006) (w 0x1804e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,106663232340000),(1,1589363),(2,934000),(3,1288136158337040415),(4,13020692632),(8,33),(12,7158160921457884135455),(14,7158201478599448346657),(15,1139517370634846273),(17,14496768135),(19,2040002),(20,14698430618),(27,14631501938),(31,14698111115),(34,1597560),(39,76171477238716123273674866),(44,14698143899),(47,10671579275),(58,119857506099314),(60,10671579283),(61,1139547609419497586),(68,1597495),(75,12282388594),(83,716152614362857526),(88,1310873),(93,74960558977053760920043654),(106,124258908299378),(107,136903694672025),(111,100616455241842),(119,9298276030114432475250),(120,7195049930750459789446),(121,1802393),(127,14631043186),(141,100615649935474),(192,124804368777350),(293,19647073926784454924361742),(351,534822439094622193466812350478),(380,986386186137419890),(408,139101241286801),(440,14161174642),(472,46),(557,12766128799737138642970),(577,986388384623804530),(630,1121496924475826326),(784,12214992950),(947,136351656951838),(954,14508844000472858901004302),(961,3416411),(967,19647110820264355939139598),(993,105562780344367),(1052,118760544854169),(1140,86871082655759),(1214,101167352135833),(1278,16979828889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x56c07f80590051 0x4400080090006 0x1dd4124878e8003 0xdc405983968013) (w 0x22005c0030002 0xbe406f40098496 0xc04b8001017a 0xc1db807a801f)) (q (w 0x3cc00040158002 0x27f4000401b87ba 0x38415f869c8043 0x177c34f805b0752) (w 0xcc41d886a30b36 0x6e00d80210002 0xec447487c30011 0x188400d80010662))) (q (q (w 0x1d9a004c0010662 0x602004c009002a 0x8c0058029007e 0x400183a9009e) (w 0xc01b80270012 0xc00e80010752 0xedc06b40098002 0x36422d400b8002)) (q (w 0x1408d83970032 0x1e0c1d480bd001e 0x24000800709ca 0x3ba002c0110006) (w 0x7c41c80df0856 0x41d480bd12fa 0x240058003012e 0x120a002c0050c02)))) (q (q (q (w 0x140008003016e 0x40018074800f 0x40028155000e 0x1e40d380ba800f) (w 0x37c08d84ed00be 0x140038097016a 0x2c2001c0010006 0x6001800102da)) (q (w 0x3400040038626 0x1e1888000800b 0x2004c30d0001 0x5c000400b8026) (w 0x34078839c801b 0x240038001000a 0x124c0224009848a 0x2433680d50002))) (q (w 0xe00380030002 0xc05380890001 0x5800d000a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h59 h95 h107 h112 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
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
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2575148 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1187,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3966⟩,⟨(R u1 Z417 1),Z1429,Z2995,Z4050⟩,⟨Z658,(R (R Z1657 u95 95) u128 128),Z3536,(R Z4162 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2151 98),Z3873,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z102 1),Z1274,(R u119 (R u115 Z2626 115) 119),Z3986⟩,⟨Z491,(R Z1494 u95 95),(R u59 Z3080 59),Z4072⟩,⟨Z721,(R u98 Z1737 98),Z3616,Z721⟩,⟨(R Z941 u51 51),(R u112 (R u107 Z2250 107) 112),(R Z3906 u103 103),(R Z941 u51 51)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1331 82),Z2710,Z4012⟩,⟨(R u107 Z551 107),Z1515,Z3222,Z4097⟩,⟨Z780,(R u98 Z1840 98),Z3706,Z780⟩,⟨(R u82 Z1009 82),(R (R Z2300 u47 47) u61 61),Z3927,(R u82 Z1009 82)⟩⟩,⟨⟨Z314,Z1400,(R u59 Z2927 59),(R Z4031 u87 87)⟩,⟨Z622,Z1547,Z3439,(R Z4129 u120 120)⟩,⟨(R u112 Z816 112),(R u40 Z2017 40),Z3806,(R u112 Z816 112)⟩,⟨(R u18 Z1087 18),Z2361,Z3947,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1200,(R Z2512 u51 51),Z3971⟩,⟨(R u65 Z434 65),Z1439,Z3004,Z4055⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),Z3543,Z4166⟩,⟨(R u82 Z901 82),(R u98 Z2158 98),Z3879,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1285,(R u119 (R u115 Z2633 115) 119),Z3992⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),Z3117,Z4077⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),Z3620,(R (R Z748 u31 31) u47 47)⟩,⟨(R Z964 u87 87),(R u112 (R u107 Z2256 107) 112),Z3915,(R Z964 u87 87)⟩⟩,⟨⟨(R u65 Z231 65),(R u59 Z1350 59),(R (R Z2726 u55 55) u61 61),Z4016⟩,⟨(R u107 Z557 107),Z1529,(R (R Z3227 u125 125) u128 128),Z4101⟩,⟨Z788,Z1887,Z3739,Z788⟩,⟨Z1023,(R Z2324 u111 111),Z3933,Z1023⟩⟩,⟨⟨Z320,Z1407,Z2958,Z4035⟩,⟨Z633,Z1623,Z3465,(R Z4144 u117 117)⟩,⟨Z820,(R Z2088 u43 43),Z3823,Z820⟩,⟨(R u82 Z1109 82),Z2365,Z3953,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1230 u87 87) u120 120),(R u34 (R u18 Z2560 18) 34),Z3978⟩,⟨(R u65 Z447 65),Z1445,Z3017,(R Z4061 u120 120)⟩,⟨Z687,(R u98 (R u65 Z1694 65) 98),Z3589,Z687⟩,⟨(R u82 Z907 82),(R u107 Z2205 107),Z3897,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1299 18),Z2647,Z3998⟩,⟨Z539,Z1503,(R (R Z3122 u123 123) u128 128),Z4083⟩,⟨Z761,(R u107 Z1781 107),Z3649,Z761⟩,⟨(R u18 Z974 18),(R u112 Z2261 112),Z3919,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1370,Z2799,(R Z4020 u87 87)⟩,⟨Z588,Z1534,Z3327,(R Z4107 u103 103)⟩,⟨Z805,(R u98 Z1936 98),Z3771,Z805⟩,⟨Z1039,Z2329,Z3938,Z1039⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z1418,(R Z2962 u123 123),Z4040⟩,⟨Z647,(R (R Z1631 u31 31) u64 64),Z3493,Z4148⟩,⟨Z824,(R u107 Z2102 107),Z3832,Z824⟩,⟨(R u82 Z1119 82),(R u112 Z2370 112),Z3958,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1262,(R u98 (R u82 Z2586 82) 98),(R Z3982 u87 87)⟩,⟨Z455,(R (R Z1470 u31 31) u61 61),(R u59 (R (R Z3042 u43 43) u51 51) 59),Z4065⟩,⟨Z713,(R u98 Z1731 98),Z3596,Z713⟩,⟨(R u82 Z914 82),(R (R u107 Z2220 107) u123 123),Z3902,(R u82 Z914 82)⟩⟩,⟨⟨Z186,(R u82 Z1322 82),(R u115 Z2681 115),(R Z4008 u117 117)⟩,⟨Z546,Z1510,(R (R Z3199 u61 61) u64 64),(R Z4093 u117 117)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1827 98),Z3684,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z998 82),Z2269,Z3923,(R u82 Z998 82)⟩⟩,⟨⟨Z300,(R Z1391 u123 123),(R (R Z2881 u55 55) u64 64),(R Z4026 u87 87)⟩,⟨Z618,Z1539,Z3337,(R Z4112 u103 103)⟩,⟨(R u112 Z812 112),(R u98 Z1949 98),Z3794,(R u112 Z812 112)⟩,⟨(R (R Z1072 u87 87) u117 117),(R u112 Z2356 112),(R Z3943 u87 87),(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R Z403 u104 104),Z1425,Z2971,(R Z4046 u120 120)⟩,⟨Z653,Z1646,Z3500,(R (R Z4158 u117 117) u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2115,Z3860,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2380,Z3962,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1190,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3967⟩,⟨(R u1 Z421 1),Z1430,Z2997,Z4051⟩,⟨Z659,Z1659,Z3538,(R Z4163 u120 120)⟩,⟨(R u18 Z890 18),(R u98 Z2152 98),Z3874,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z115 65),Z1277,(R u119 (R u115 Z2627 115) 119),Z3988⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),(R Z3097 u64 64),(R Z4074 u117 117)⟩,⟨Z723,(R u98 Z1739 98),Z3617,Z723⟩,⟨Z951,(R u107 Z2253 107),Z3908,Z951⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1332 82),(R (R Z2721 u55 55) u61 61),Z4013⟩,⟨(R u107 Z554 107),Z1516,(R (R Z3224 u125 125) u128 128),Z4098⟩,⟨Z782,(R Z1850 u104 104),Z3733,Z782⟩,⟨(R u82 Z1010 82),(R (R Z2302 u47 47) u61 61),(R Z3928 u103 103),(R u82 Z1010 82)⟩⟩,⟨⟨Z315,Z1401,Z2946,(R Z4032 u87 87)⟩,⟨Z627,Z1551,Z3460,Z4130⟩,⟨Z817,(R u40 Z2021 40),Z3808,Z817⟩,⟨(R u18 Z1094 18),Z2362,Z3948,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1202,(R Z2539 u117 117),Z3974⟩,⟨(R u65 Z440 65),Z1441,Z3013,Z4057⟩,⟨Z665,(R u34 (R u1 Z1669 1) 34),Z3553,Z4167⟩,⟨(R u82 Z902 82),(R u98 Z2160 98),Z3881,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1286,(R u115 Z2636 115),(R Z3993 u103 103)⟩,⟨Z513,Z1500,(R (R Z3118 u123 123) u128 128),Z4078⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,Z3632,(R (R Z749 u31 31) u47 47)⟩,⟨Z970,(R u107 Z2257 107),Z3916,Z970⟩⟩,⟨⟨(R u65 Z232 65),(R u59 Z1351 59),Z2753,(R Z4017 u87 87)⟩,⟨(R u107 Z558 107),Z1530,(R Z3229 u128 128),Z4102⟩,⟨Z789,(R (R Z1901 u103 103) u117 117),Z3741,Z789⟩,⟨Z1027,(R (R Z2325 u111 111) u125 125),(R Z3935 u117 117),Z1027⟩⟩,⟨⟨Z328,Z1411,(R (R Z2959 u123 123) u125 125),Z4036⟩,⟨Z634,(R (R Z1628 u31 31) u64 64),Z3467,(R Z4145 u120 120)⟩,⟨(R u112 Z821 112),(R u107 Z2091 107),Z3826,(R u112 Z821 112)⟩,⟨(R u82 Z1113 82),(R u112 Z2367 112),Z3954,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1231 u87 87) u120 120),(R u34 (R u18 Z2561 18) 34),Z3979⟩,⟨(R u65 Z449 65),Z1446,(R u63 (R u59 Z3019 59) 63),Z4062⟩,⟨Z700,(R u98 (R u65 Z1695 65) 98),Z3591,Z700⟩,⟨(R u82 Z909 82),(R u107 Z2211 107),Z3899,(R u82 Z909 82)⟩⟩,⟨⟨Z146,(R u18 Z1306 18),Z2664,Z4002⟩,⟨(R u107 Z542 107),Z1504,(R Z3123 u128 128),Z4084⟩,⟨(R (R Z773 u95 95) u111 111),(R u115 (R u107 Z1792 107) 115),Z3651,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z981 18),(R u112 Z2266 112),Z3920,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1375,(R (R Z2802 u117 117) u120 120),(R Z4021 u87 87)⟩,⟨Z590,Z1535,Z3328,(R (R Z4109 u103 103) u117 117)⟩,⟨(R u112 Z807 112),(R u98 Z1937 98),Z3773,(R u112 Z807 112)⟩,⟨Z1043,Z2336,Z3939,Z1043⟩⟩,⟨⟨Z400,Z1421,(R (R Z2964 u123 123) u125 125),Z4042⟩,⟨Z650,(R Z1632 u64 64),Z3495,Z4149⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2103 107),Z3855,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),(R u112 Z2371 112),Z3959,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z88,Z1265,(R u98 (R u82 Z2587 82) 98),Z3983⟩,⟨Z460,(R (R Z1471 u31 31) u61 61),Z3071,Z4066⟩,⟨Z718,(R u98 Z1732 98),Z3613,Z718⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3903,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1323 82),(R u115 Z2682 115),(R Z4009 u120 120)⟩,⟨(R u107 Z547 107),Z1512,(R (R Z3200 u61 61) u64 64),(R Z4094 u117 117)⟩,⟨Z777,(R u98 Z1828 98),Z3688,Z777⟩,⟨(R u82 Z1000 82),Z2276,Z3924,(R u82 Z1000 82)⟩⟩,⟨⟨Z308,(R (R Z1392 u95 95) u123 123),Z2912,(R Z4027 u87 87)⟩,⟨Z619,Z1540,Z3339,(R Z4113 u103 103)⟩,⟨(R u112 Z813 112),(R Z1955 u104 104),Z3800,(R u112 Z813 112)⟩,⟨(R (R Z1075 u87 87) u117 117),(R u112 Z2357 112),Z3944,(R (R Z1075 u87 87) u117 117)⟩⟩,⟨⟨(R Z405 u104 104),Z1426,Z2978,Z4047⟩,⟨Z654,(R (R Z1654 u95 95) u128 128),Z3505,(R Z4159 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2122 34),Z3861,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2474 112),(R Z3963 u87 87),(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1191,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3968⟩,⟨(R u1 Z423 1),Z1433,Z2998,Z4052⟩,⟨Z660,(R u34 (R u1 Z1663 1) 34),Z3540,(R Z4164 u120 120)⟩,⟨(R u18 Z891 18),(R u98 Z2154 98),Z3875,(R u18 Z891 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1280,(R u115 Z2630 115),Z3989⟩,⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),Z3111,(R Z4075 u120 120)⟩,⟨Z724,(R u98 Z1740 98),Z3618,Z724⟩,⟨(R u115 Z952 115),(R u112 (R u107 Z2254 107) 112),(R Z3913 u117 117),(R u115 Z952 115)⟩⟩,⟨⟨(R u65 Z225 65),Z1341,(R (R Z2722 u55 55) u61 61),Z4014⟩,⟨Z555,Z1527,(R (R Z3225 u125 125) u128 128),Z4099⟩,⟨Z783,Z1852,Z3735,Z783⟩,⟨(R u82 Z1011 82),Z2309,Z3930,(R u82 Z1011 82)⟩⟩,⟨⟨Z317,Z1404,Z2947,(R Z4033 u87 87)⟩,⟨Z628,Z1552,Z3462,Z4131⟩,⟨(R u112 Z818 112),(R u40 Z2030 40),Z3809,(R u112 Z818 112)⟩,⟨(R u82 Z1103 82),Z2363,(R Z3949 u103 103),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1222,(R u34 (R u18 Z2551 18) 34),(R Z3976 u117 117)⟩,⟨(R u65 Z443 65),Z1443,Z3015,Z4058⟩,⟨Z666,(R u98 (R u65 Z1689 65) 98),Z3560,Z666⟩,⟨(R u82 Z903 82),(R u98 Z2161 98),Z3895,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u119 (R u115 Z2639 115) 119),(R Z3994 u103 103)⟩,⟨Z517,Z1501,(R (R Z3119 u123 123) u128 128),(R Z4079 u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1770 u43 43) u51 51),Z3633,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z971 18),(R u107 Z2258 107),Z3917,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u59 Z1356 59),Z2755,(R Z4018 u87 87)⟩,⟨Z559,Z1532,Z3317,(R Z4104 u103 103)⟩,⟨Z791,(R (R Z1904 u103 103) u117 117),Z3756,Z791⟩,⟨Z1032,(R (R Z2326 u111 111) u125 125),(R Z3936 u120 120),Z1032⟩⟩,⟨⟨Z331,Z1412,(R (R Z2960 u123 123) u125 125),Z4037⟩,⟨Z645,(R (R Z1629 u31 31) u64 64),Z3488,(R Z4146 u120 120)⟩,⟨(R u112 Z822 112),(R u107 Z2093 107),Z3829,(R u112 Z822 112)⟩,⟨(R u82 Z1114 82),(R u112 Z2368 112),(R Z3956 u117 117),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,(R u98 (R u82 Z2577 82) 98),Z3980⟩,⟨(R u65 Z450 65),Z1447,(R u63 (R u59 Z3025 59) 63),Z4063⟩,⟨Z701,(R u34 (R Z1729 u2 2) 34),Z3594,Z701⟩,⟨(R u82 Z910 82),(R (R (R u107 Z2217 107) u111 111) u123 123),(R Z3900 u87 87),(R u82 Z910 82)⟩⟩,⟨⟨Z159,(R u82 Z1316 82),Z2665,Z4004⟩,⟨Z544,Z1507,Z3177,Z4088⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 (R u34 Z1800 34) 40),Z3680,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z985 18),(R u112 Z2267 112),Z3921,(R u18 Z985 18)⟩⟩,⟨⟨Z277,(R (R Z1389 u95 95) u123 123),(R u40 Z2871 40),(R (R Z4022 u87 87) u103 103)⟩,⟨Z604,Z1536,Z3331,(R (R Z4110 u103 103) u120 120)⟩,⟨(R u112 Z810 112),(R u98 Z1938 98),Z3774,(R u112 Z810 112)⟩,⟨Z1048,Z2338,Z3940,Z1048⟩⟩,⟨⟨(R Z401 u104 104),Z1423,Z2965,Z4043⟩,⟨Z651,Z1643,Z3496,Z4150⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2106 107),Z3856,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2374,Z3960,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1268,(R u119 (R u115 Z2621 115) 119),Z3984⟩,⟨Z472,(R (R Z1473 u31 31) u61 61),(R u59 Z3073 59),(R Z4067 u103 103)⟩,⟨Z719,(R u98 Z1735 98),Z3614,Z719⟩,⟨Z917,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3904,Z917⟩⟩,⟨⟨Z194,(R u82 Z1325 82),(R u115 Z2683 115),(R Z4010 u120 120)⟩,⟨(R u107 Z548 107),Z1513,(R (R Z3201 u61 61) u64 64),(R Z4095 u120 120)⟩,⟨Z778,(R u98 Z1829 98),Z3703,Z778⟩,⟨(R u82 Z1007 82),(R (R Z2297 u47 47) u61 61),Z3925,(R u82 Z1007 82)⟩⟩,⟨⟨Z309,(R (R Z1393 u95 95) u123 123),(R u59 Z2916 59),(R (R Z4029 u87 87) u117 117)⟩,⟨Z620,Z1541,Z3341,Z4126⟩,⟨Z814,(R (R Z1984 u47 47) u55 55),Z3801,Z814⟩,⟨(R u18 Z1081 18),(R u112 Z2358 112),Z3945,(R u18 Z1081 18)⟩⟩,⟨⟨Z406,Z1427,Z2992,Z4048⟩,⟨Z656,(R (R Z1655 u95 95) u128 128),Z3517,(R Z4160 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2145 98),Z3866,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3964,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,Z2488,(R Z3969 u103 103)⟩,⟨(R u1 Z426 1),Z1438,Z3003,(R Z4053 u103 103)⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),Z3542,Z4165⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2157 98),Z3877,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1282,(R u119 (R u115 Z2632 115) 119),Z3991⟩,⟨(R Z511 u66 66),(R (R Z1497 u95 95) u125 125),Z3113,Z4076⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1742 98),Z3619,(R (R Z747 u31 31) u47 47)⟩,⟨(R u115 Z963 115),(R u112 (R u107 Z2255 107) 112),(R Z3914 u120 120),(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z226 65),(R u59 Z1345 59),(R (R Z2724 u55 55) u61 61),Z4015⟩,⟨(R u107 Z556 107),Z1528,(R (R Z3226 u125 125) u128 128),Z4100⟩,⟨Z785,Z1866,Z3738,Z785⟩,⟨Z1021,(R (R Z2323 u111 111) u125 125),Z3932,Z1021⟩⟩,⟨⟨Z318,Z1406,Z2948,Z4034⟩,⟨Z631,Z1606,Z3464,Z4132⟩,⟨(R u112 Z819 112),Z2064,Z3814,(R u112 Z819 112)⟩,⟨(R u82 Z1107 82),Z2364,Z3951,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1225,(R u34 (R u18 Z2557 18) 34),(R Z3977 u120 120)⟩,⟨(R u65 Z446 65),Z1444,Z3016,(R Z4060 u117 117)⟩,⟨Z669,(R u98 (R u65 Z1692 65) 98),Z3582,Z669⟩,⟨(R u82 Z906 82),(R u107 Z2200 107),Z3896,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1293 18),(R (R u115 Z2644 115) u123 123),Z3997⟩,⟨Z518,Z1502,(R (R Z3120 u123 123) u128 128),(R Z4080 u103 103)⟩,⟨Z751,(R u115 (R u107 Z1780 107) 115),Z3639,Z751⟩,⟨(R u18 Z972 18),(R u107 Z2259 107),Z3918,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u59 Z1361 59),Z2779,(R Z4019 u87 87)⟩,⟨Z565,Z1533,Z3325,(R Z4106 u103 103)⟩,⟨Z794,Z1905,Z3763,Z794⟩,⟨Z1038,(R (R Z2328 u111 111) u125 125),Z3937,Z1038⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1413,(R (R Z2961 u123 123) u125 125),(R Z4038 u103 103)⟩,⟨Z646,(R (R Z1630 u31 31) u64 64),Z3489,Z4147⟩,⟨(R u112 Z823 112),Z2096,Z3830,(R u112 Z823 112)⟩,⟨(R u82 Z1115 82),(R u112 Z2369 112),(R Z3957 u120 120),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1259,(R u98 (R u82 Z2583 82) 98),(R Z3981 u87 87)⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u59 Z3031 59) 63),Z4064⟩,⟨Z709,(R u98 Z1730 98),Z3595,Z709⟩,⟨(R u82 Z912 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3901,(R u82 Z912 82)⟩⟩,⟨⟨Z173,(R u82 Z1319 82),(R Z2671 u51 51),(R Z4007 u117 117)⟩,⟨(R u107 Z545 107),Z1509,(R (R Z3198 u61 61) u64 64),Z4090⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1811 34) 40),Z3682,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z997 82),(R u112 Z2268 112),(R Z3922 u87 87),(R u82 Z997 82)⟩⟩,⟨⟨Z282,(R (R Z1390 u95 95) u123 123),(R u40 Z2875 40),(R Z4024 u87 87)⟩,⟨Z614,Z1538,Z3335,(R Z4111 u103 103)⟩,⟨Z811,(R u98 Z1948 98),Z3793,Z811⟩,⟨Z1057,Z2339,Z3942,Z1057⟩⟩,⟨⟨(R Z402 u104 104),Z1424,Z2966,(R Z4045 u117 117)⟩,⟨Z652,Z1644,Z3498,Z4152⟩,⟨(R u18 (R u1 Z838 1) 18),Z2109,Z3857,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2375,Z3961,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1273,(R u115 Z2623 115),Z3985⟩,⟨Z486,Z1479,(R u59 Z3075 59),Z4069⟩,⟨Z720,(R u98 Z1736 98),Z3615,Z720⟩,⟨Z922,Z2223,Z3905,Z922⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1329 82),(R Z2699 u120 120),Z4011⟩,⟨Z550,Z1514,Z3221,(R Z4096 u120 120)⟩,⟨Z779,(R u98 Z1839 98),Z3704,Z779⟩,⟨(R u82 Z1008 82),(R (R Z2299 u47 47) u61 61),Z3926,(R u82 Z1008 82)⟩⟩,⟨⟨Z310,Z1394,Z2922,(R (R Z4030 u87 87) u120 120)⟩,⟨Z621,Z1542,Z3432,(R Z4128 u117 117)⟩,⟨Z815,(R u40 Z2014 40),Z3803,Z815⟩,⟨(R u18 Z1083 18),(R u112 Z2359 112),Z3946,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z415 1),Z1428,Z2994,Z4049⟩,⟨Z657,(R (R Z1656 u95 95) u128 128),Z3524,(R Z4161 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2148 98),Z3868,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1184,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3965,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
