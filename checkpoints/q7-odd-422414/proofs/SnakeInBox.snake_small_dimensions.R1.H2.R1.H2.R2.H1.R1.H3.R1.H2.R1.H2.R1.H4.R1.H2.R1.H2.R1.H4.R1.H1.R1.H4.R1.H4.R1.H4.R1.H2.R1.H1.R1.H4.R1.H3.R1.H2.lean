import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16913318012) (lf 155655) (lf 155655)) (lf 7315267629) (lf 119311441748167) (lf 3178821)) (node (lf 3422740499) (lf 4094074931) (lf 139103053652125) (lf 9663963152)) (node (lf 103914654638221) (lf 103916399665309) (lf 110016382146554406048989228) (lf 10604027934)) (node (lf 8265006124671624773784) (lf 129207314800843) (lf 1843393) (lf 119859653066816))) (node (node (lf 1663117) (lf 1360113478899417126) (lf 119311441764505) (lf 3473755)) (node (lf 118209782161559) (lf 101717107957911) (lf 1594329250314862626) (lf 138548129792016)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 1974385) (lf 15704342563)) (node (lf 125356406571176) (lf 15906611405) (lf 3375385) (lf 1982531))) (node (node (lf 112711552966797) (lf 35737416622097) (lf 120960977617098) (lf 3309929)) (node (lf 119309428007049) (lf 106115288719513) (lf 127008828350631) (lf 128653061865496)) (node (lf 53328528793625) (lf 1876169) (lf 8389566549) (lf 16241770542)) (node (lf 11879653543) (lf 7584096335) (lf 3260709) (lf 1884374))) (node (node (lf 13892837519) (lf 106114751733905) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 10671595675) (lf 103366643761306) (lf 1630362445917470762) (lf 15369207836)) (node (lf 106113677910173) (lf 14564270279) (lf 1711436585663037500) (lf 105565599039546)) (node (lf 10994520702001000833058) (lf 1744981) (lf 3522863) (lf 131956428636256)))) (node (node (node (node (lf 2617368583) (lf 16242311280) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 118761685926086) (lf 3342663)) (node (lf 5570453523) (lf 4094074901) (lf 9298167940976811278492) (lf 105562780467216)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 132507057873101) (lf 131951999451166)) (node (lf 417827) (lf 1053962173398221003) (lf 3260675) (lf 128655746220096))) (node (node (lf 1400987) (lf 97318524510375) (lf 123709622493337) (lf 3318163)) (node (lf 117659959279767) (lf 101167352135830) (lf 133056612303075) (lf 95667712540696)) (node (lf 720663361889681550) (lf 12953559217) (lf 16175177961) (lf 102266258800686)) (node (lf 100617059377319) (lf 1695823) (lf 3375389) (lf 123159127523406))) (node (node (lf 43433863553039) (lf 62126769446953) (lf 1810525) (lf 3457387)) (node (lf 7969822186296669536392) (lf 864792845495992488) (lf 127008761233574) (lf 86871887822876)) (node (lf 18143888220177) (lf 1630279) (lf 139104664576181) (lf 1491011)) (node (lf 12416589993) (lf 6510190609) (lf 3211559) (lf 16913186940))) (node (node (lf 79724190736521) (lf 8855301943827363070096) (lf 123709890977949) (lf 3187075)) (node (lf 14698127515) (lf 35738222026797) (lf 130307900137643) (lf 16241623068)) (node (lf 123705863954585) (lf 14564270217) (lf 16980549821) (lf 119859250413626)) (node (lf 12550774955) (lf 7852433429) (lf 3391803) (lf 1884389)))) (node (node (node (lf 110511187435657) (lf 12685025453) (lf 118211594469526) (lf 3457359)) (node (lf 116560313385109) (lf 16443154611) (lf 6510321753) (lf 119856431841296)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 130307900154029) (lf 1490979)) (node (lf 434221) (lf 5167996941) (lf 3482023) (lf 13825065027))) (node (node (lf 1207006483456327693) (lf 96768768688270) (lf 1794139) (lf 3473761)) (node (lf 84122774184073) (lf 1515577) (lf 893029) (lf 10201096216)) (node (lf 87421510402190) (lf 869298094524989600) (lf 134706483716307) (lf 14362722350)) (node (lf 100067236446375) (lf 113813011087502) (lf 3408159) (lf 128656685744206))) (node (node (lf 9961593105863934074886) (lf 132503030849709) (lf 53332555816989) (lf 3342701)) (node (lf 17044376608787) (lf 1414163272303001642) (lf 13282160193960214593576) (lf 102265050841116)) (node (lf 53328528777233) (lf 127008023060679) (lf 958569) (lf 15033876576)) (node (lf 15637881001) (lf 1728595) (lf 3309867) (lf 15436824666))) (node (node (lf 720655664502898824) (lf 133602945179827) (lf 121510733389981) (lf 3416479)) (node (lf 120409073901723) (lf 68723570860077) (lf 1062978719843958954) (lf 12215107614)) (node (lf 88521223381137) (lf 58829979639883) (lf 139104664527037) (lf 15436562490)) (node (lf 129205167055019) (lf 14295916693) (lf 3350935) (lf 16108003440)))) (node (node (node (lf 109962438312073) (lf 15906218125) (lf 6510288969) (lf 3293523)) (node (lf 17044108140551) (lf 12685058197) (lf 15101272225) (lf 15436218384)) (node (lf 17044242358287) (lf 1581121) (lf 9298240007368016167116) (lf 14630469667)) (node (lf 1876137) (lf 7315628109) (lf 3293453) (lf 1876035))) (node (node (lf 11611119757) (lf 35737416622125) (lf 1558295504352788506) (lf 3162467)) (node (lf 119307280507017) (lf 4362543129) (lf 1941733) (lf 123155503644696)) (node (lf 35736342749213) (lf 811075) (lf 134156727894194) (lf 15369355310)) (node (lf 3288670247) (lf 6510207053) (lf 3522847) (lf 14631485530))) (node (node (lf 96217938927759) (lf 106114751783057) (lf 53332555767837) (lf 3457393)) (node (lf 32437673615379) (lf 103916399648923) (lf 8855486620552901755048) (lf 14362574876)) (node (lf 53330676293657) (lf 126458200129735) (lf 729145) (lf 15704965226)) (node (lf 32438747504683) (lf 133605361361107) (lf 3408175) (lf 138553095848026))) (node (node (lf 792721505079361672) (lf 133053122248883) (lf 139103322218701) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 62129722712109) (lf 113260301500446)) (node (lf 123705863938193) (lf 13893214411) (lf 2072801) (lf 138550948364346)) (node (lf 3288703019) (lf 16443482325) (lf 3473729) (lf 16913309820))))) (node (node (node (node (node (lf 1161964990027153414) (lf 131957099724906) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 7315365933) (lf 119311441748119) (lf 3227973)) (node (lf 5570224147) (lf 4094107701) (lf 9298167940976811344076) (lf 95667175669776)) (node (lf 121508719763613) (lf 139100906021045) (lf 110016824868412175078228012) (lf 15369224222)) (node (lf 8265006124671490523280) (lf 14698537163) (lf 138554573062336) (lf 123158187999296))) (node (node (lf 1269903) (lf 1360113478899417102) (lf 123709622509769) (lf 3490139)) (node (lf 118209782210711) (lf 101717107859607) (lf 133606435250403) (lf 85772107743256)) (node (lf 88521357615255) (lf 1441187618913386528) (lf 7584194665) (lf 16107044899)) (node (lf 1368103) (lf 14832738445) (lf 3424537) (lf 16912449603))) (node (node (lf 1171471) (lf 62126769446959) (lf 120960977617050) (lf 3342697)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 127558852821190) (lf 131951596797976)) (node (lf 35736342749201) (lf 1745101) (lf 8389566517) (lf 138550143057966)) (node (lf 12416524455) (lf 6510206993) (lf 3309861) (lf 15705227370))) (node (node (lf 13892968591) (lf 132503030800529) (lf 123709890978005) (lf 3375481)) (node (lf 102815008792731) (lf 102816283967642) (lf 1630362445917274154) (lf 15436316700)) (node (lf 123705863954589) (lf 15638012103) (lf 1711436585662906428) (lf 12482797626)) (node (lf 10994736874783114616866) (lf 7852433491) (lf 3162419) (lf 16242180192)))) (node (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 118761685926038) (lf 3293515)) (node (lf 1220629) (lf 12416622771) (lf 9298154428528259072156) (lf 9664225296)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 132507057873069) (lf 16241639454)) (node (lf 811043) (lf 1679437) (lf 3293443) (lf 131954281152576))) (node (node (lf 1663131) (lf 97318524477583) (lf 123709622395033) (lf 3375457)) (node (lf 1253401) (lf 828762948696850582) (lf 1876069) (lf 12215058456)) (node (lf 87971601793174) (lf 12953559201) (lf 16175177905) (lf 105564793733166)) (node (lf 127005338443943) (lf 1504245711217672206) (lf 3391773) (lf 13825253454))) (node (node (lf 43432789794823) (lf 62126769446929) (lf 53332555817045) (lf 3539307)) (node (lf 7969822190145161576584) (lf 864792845361676440) (lf 1908841) (lf 10469269532)) (node (lf 35736342732825) (lf 1468213065706651654) (lf 134706483601589) (lf 13825917006)) (node (lf 11879653513) (lf 7584096329) (lf 3309863) (lf 123159932829786))) (node (node (lf 97316511015049) (lf 1466419) (lf 139103053766869) (lf 3219847)) (node (lf 120409073885339) (lf 35738222026781) (lf 129758144512202) (lf 138548935098396)) (node (lf 106113677910161) (lf 15638012041) (lf 16980484317) (lf 123157785346106)) (node (lf 129205167038635) (lf 14564368595) (lf 3473723) (lf 15704342629)))) (node (node (node (lf 110512261177481) (lf 15906250925) (lf 1777753) (lf 3539279)) (node (lf 116560313417877) (lf 12685090997) (lf 1585320401323098144) (lf 123154966773776)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 139104396091597) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 761933) (lf 3514795) (lf 1753155))) (node (node (lf 10537279629) (lf 96768768655502) (lf 1558296054712647754) (lf 3490145)) (node (lf 101715094462613) (lf 35737953542169) (lf 958565) (lf 113259898847256)) (node (lf 1318945) (lf 581699) (lf 134706483585203) (lf 119858445107246)) (node (lf 126455515512999) (lf 13893189774) (lf 3440927) (lf 131955220676686))) (node (node (lf 10671497359) (lf 106114751783081) (lf 68725718605909) (lf 3285391)) (node (lf 32437673631771) (lf 1414163272303001626) (lf 132506789404873) (lf 105563585773596)) (node (lf 53330676293661) (lf 127008023109831) (lf 958553) (lf 1491045)) (node (lf 15637749897) (lf 1522262859110170642) (lf 3326251) (lf 128657491050586))) (node (node (lf 792713258540826760) (lf 133603213615283) (lf 139103053766813) (lf 3473789)) (node (lf 14698373275) (lf 68723570860061) (lf 129207784521898) (lf 102265185058846)) (node (lf 106113677893785) (lf 12175256455500821782594) (lf 139104664395965) (lf 128655343566906)) (node (lf 15772016811) (lf 14832836821) (lf 3375425) (lf 1982565)))) (node (node (node (lf 1171597) (lf 8707709976289488486540) (lf 53332287234073) (lf 3342675)) (node (lf 1252013892092182534) (lf 16443220149) (lf 123709823844512) (lf 128652524994576)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 9298240007368016167084) (lf 15033172003)) (node (lf 1482925) (lf 7315496973) (lf 3162383) (lf 1884227))) (node (node (lf 13758603405) (lf 62125695688749) (lf 121510733439179) (lf 3228003)) (node (lf 101715094446217) (lf 106115288719541) (lf 2007269) (lf 10201374744)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 134156727763122) (lf 15436464174)) (node (lf 3825541159) (lf 7583948877) (lf 3178789) (lf 15034138720))) (node (node (lf 113810124972175) (lf 132503030849681) (lf 68725987057741) (lf 3482023)) (node (lf 50029859659795) (lf 103916399583387) (lf 1080992018976014504) (lf 119857237147676)) (node (lf 53330676293649) (lf 1646665) (lf 1693417238545760312) (lf 16107618416)) (node (lf 58827026571307) (lf 133605361377491) (lf 3440943) (lf 15369764960))) (node (node (lf 1543675923) (lf 133053390684339) (lf 123709890863261) (lf 83572547584016)) (node (lf 85837127663781805736280076) (lf 106115557187765) (lf 68726792478765) (lf 14362591262)) (node (lf 123708011454621) (lf 129207314784459) (lf 2072769) (lf 12885450816)) (node (lf 4094009387) (lf 14832803989) (lf 3506497) (lf 15705358442))))) (node (node (node (node (node (lf 1006706695) (lf 16242262122) (lf 1006706695) (lf 1006706695)) (lf 7315234829) (lf 119311441649815) (lf 3293509)) (node (lf 3422773267) (lf 3825639445) (lf 8265136760400524181660) (lf 12214992912)) (node (lf 121508719730837) (lf 103916399599773) (lf 110016824881924623227781164) (lf 15436333086)) (node (lf 319523) (lf 15772278987) (lf 3162371) (lf 15369502784))) (node (node (lf 1400975) (lf 1360113478899384334) (lf 123709622509721) (lf 3539291)) (node (lf 100066162573463) (lf 100617327796375) (lf 128658297356515) (lf 86871619387416)) (node (lf 88521357615247) (lf 1441187618644951072) (lf 62129722695729) (lf 1982499)) (node (lf 25841275035655) (lf 15906480269) (lf 3490073) (lf 14362984526))) (node (node (lf 25840603766799) (lf 62125695688721) (lf 120960977551514) (lf 3359083)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 127558852821158) (lf 16241590296)) (node (lf 53328528793617) (lf 1876173) (lf 13724936101521842143284) (lf 12483739706)) (node (lf 11342766217) (lf 7583948817) (lf 3326245) (lf 16107880560))) (node (node (lf 113811198828687) (lf 8855301943827497320616) (lf 123709890977997) (lf 3424633)) (node (lf 120407194837147) (lf 1548349) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 88521357598865) (lf 13490512009) (lf 1711436585126035516) (lf 113262180548666)) (node (lf 102816082665643) (lf 5973385237) (lf 3309875) (lf 138553498501216)))) (node (node (node (node (lf 4764917767) (lf 16913416316) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 972895731106496662) (lf 3359055)) (node (lf 99516339658901) (lf 12685058227) (lf 9298167940976408625308) (lf 113259361976336)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 139104127639757) (lf 138549069316126)) (node (lf 434211) (lf 630859) (lf 3326211) (lf 16241918016))) (node (node (lf 1663147) (lf 792729753094504590) (lf 1008925627905638600) (lf 3408225)) (node (lf 84628054252200188107210772) (lf 101167352037526) (lf 827491) (lf 102264782405656)) (node (lf 87971601793166) (lf 12953526449) (lf 16175145137) (lf 11677491246)) (node (lf 127005875314855) (lf 113813078204559) (lf 3490077) (lf 15369617486))) (node (node (lf 43433863536647) (lf 106114751783085) (lf 53332555817037) (lf 3244397)) (node (lf 7969822190145161560200) (lf 1531963) (lf 7584161865) (lf 95667980976156)) (node (lf 53328528777241) (lf 118211393167559) (lf 1103514964915290292) (lf 1753270)) (node (lf 15637815465) (lf 6510157841) (lf 3326247) (lf 14630559834))) (node (node (lf 97316510998665) (lf 1378130076700524562) (lf 121510733455517) (lf 3375485)) (node (lf 12550660251) (lf 68723839311931) (lf 129758144512170) (lf 10603487262)) (node (lf 123705863954577) (lf 1044953874296258696) (lf 16980484285) (lf 12483076154)) (node (lf 15772000427) (lf 14832804051) (lf 3506491) (lf 15705350250)))) (node (node (node (lf 110512261243017) (lf 12684992653) (lf 6510288981) (lf 3162451)) (node (lf 1237015) (lf 12416622741) (lf 15101305049) (lf 9664503824)) (node (lf 1302559) (lf 9298010295745849426076) (lf 139104396091565) (lf 13825064995)) (node (lf 1417385) (lf 893005) (lf 3547567) (lf 14630469699))) (node (node (lf 11611021453) (lf 96218677297294) (lf 1558296054712647706) (lf 3514795)) (node (lf 119307280507029) (lf 4362543157) (lf 1876195) (lf 14362542104)) (node (lf 18144022470681) (lf 614467) (lf 133605898215603) (lf 123156980039726)) (node (lf 126456052383911) (lf 13893157006) (lf 3473695) (lf 16242032718))) (node (node (lf 11745239183) (lf 97318524493969) (lf 68725718605853) (lf 3375473)) (node (lf 50029859676187) (lf 1414163272302936090) (lf 132506789404841) (lf 10469531676)) (node (lf 35736342700049) (lf 117661570236615) (lf 958521) (lf 1876150)) (node (lf 8560118009301034123400) (lf 120410953392339) (lf 3391789) (lf 131956025983066))) (node (node (lf 792721505079378060) (lf 133603213631667) (lf 139103322218709) (lf 3506557)) (node (lf 981886983952629915) (lf 68723839311925) (lf 1941613) (lf 105563719991326)) (node (lf 123705863938201) (lf 120410416455883) (lf 1139544861982818492) (lf 131953878499386)) (node (lf 15772115115) (lf 16443449557) (lf 3408193) (lf 1982693)))) (node (node (node (lf 1269901) (lf 1433647) (lf 6510288921) (lf 3359067)) (node (lf 100615985504407) (lf 16443154581) (lf 1859683) (lf 131951059927056)) (node (lf 1288047087694594062) (lf 35737953509409) (lf 9298226494919463764140) (lf 1876003)) (node (lf 1876141) (lf 14832738507) (lf 3162391) (lf 15704342595))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 121510733439131) (lf 3309923)) (node (lf 119307280490633) (lf 101717107974297) (lf 128108608643271) (lf 15369175064)) (node (lf 18144022437905) (lf 1679561) (lf 133605831098546) (lf 128654538260526)) (node (lf 3825606697) (lf 6510207049) (lf 3195173) (lf 1753189))) (node (node (lf 113811198713999) (lf 106114751766673) (lf 53332555702301) (lf 3539313)) (node (lf 50031738740763) (lf 103366643826858) (lf 1925227) (lf 123155772080156)) (node (lf 88521357631641) (lf 729161) (lf 2072701) (lf 1982646)) (node (lf 58827831877675) (lf 119861130461395) (lf 3457327) (lf 15436873824))) (node (node (lf 1812111379) (lf 1482805) (lf 139103322218653) (lf 85771570872336)) (node (lf 121506840682651) (lf 106115557187757) (lf 68727060930637) (lf 119857371365406)) (node (lf 106113677861009) (lf 14698520779) (lf 1974497) (lf 113262583201856)) (node (lf 4094042157) (lf 16443416725) (lf 3522881) (lf 16108011632))))) (node (node (node (node (node (lf 1543626759) (lf 138554169589866) (lf 1543626759) (lf 1543626759)) (lf 90673421238059478307651596) (lf 118211661586583) (lf 3342661)) (node (lf 5570256915) (lf 7852204085) (lf 9298167940976811344028) (lf 102264245534736)) (node (lf 121508719730829) (lf 139100906021037) (lf 139104396091627) (lf 128653464518686)) (node (lf 352291) (lf 15772377291) (lf 3187075) (lf 15436611648))) (node (node (lf 1663119) (lf 1360112928808026126) (lf 119311441666201) (lf 3244381)) (node (lf 117658348617879) (lf 101167352135846) (lf 133056343867619) (lf 10200834072)) (node (lf 720663361889681550) (lf 12953559225) (lf 1657386792527921200) (lf 12215238702)) (node (lf 1324080283297005574) (lf 1062970472097464460) (lf 3522841) (lf 119860592590926))) (node (node (lf 43432789811215) (lf 62126769446957) (lf 120410617757850) (lf 3391851)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 127558852591782) (lf 138548666662936)) (node (lf 53330676293663) (lf 125358554317000) (lf 139104664576213) (lf 12886392896)) (node (lf 15637749927) (lf 7584096333) (lf 3162407) (lf 1982678))) (node (node (lf 1187857) (lf 8855234388183685070992) (lf 139103322218715) (lf 3449251)) (node (lf 12550643867) (lf 35738222026805) (lf 130307900334251) (lf 131951865233436)) (node (lf 106113677910169) (lf 15638143177) (lf 16980549869) (lf 14362820666)) (node (lf 11745468587) (lf 6241820693) (lf 3359035) (lf 1884261)))) (node (node (node (lf 92919001391241) (lf 15906218155) (lf 118761685827734) (lf 3408207)) (node (lf 117108525703317) (lf 12148170901) (lf 1843297) (lf 14362476560)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 139104127639725) (lf 11677319203)) (node (lf 434217) (lf 6241755211) (lf 3350935) (lf 138551351017536))) (node (node (lf 909820593553129612) (lf 96768768688294) (lf 1008925627771322520) (lf 3440993)) (node (lf 84628054252200188107210760) (lf 100617260679318) (lf 860261) (lf 105563317338136)) (node (lf 87971601760398) (lf 12953526433) (lf 132506990739632) (lf 113261375242286)) (node (lf 127005875364007) (lf 13893189830) (lf 3359007) (lf 15436726350))) (node (node (lf 43433863667727) (lf 97318524526737) (lf 68725987057755) (lf 3309933)) (node (lf 1269787) (lf 33539064422427) (lf 7584161833) (lf 12215091228)) (node (lf 35736342732817) (lf 127007486189767) (lf 1135041811574325428) (lf 14631223386)) (node (lf 12416524425) (lf 7584096273) (lf 3244331) (lf 15369715802))) (node (node (lf 6493974569610265067656) (lf 102816619602099) (lf 139103053766861) (lf 3391869)) (node (lf 14698143899) (lf 68723570860085) (lf 129758144315562) (lf 95668115193886)) (node (lf 123708011454623) (lf 1663051) (lf 16980353213) (lf 15369453626)) (node (lf 12550791339) (lf 16443416787) (lf 3522875) (lf 16107044965)))) (node (node (node (lf 109962438246537) (lf 15906349229) (lf 53332287332377) (lf 3277139)) (node (lf 17044108140563) (lf 16443187381) (lf 15101304993) (lf 15369109520)) (node (lf 18144022454287) (lf 9298023808193998979228) (lf 132507057627309) (lf 1753123)) (node (lf 1482921) (lf 630797) (lf 3383707) (lf 15033172035))) (node (node (lf 13758505101) (lf 1450033) (lf 1558296054712582170) (lf 3539297)) (node (lf 101715094462601) (lf 4362543145) (lf 1908965) (lf 119856968712216)) (node (lf 18144022470673) (lf 680003) (lf 134156727894226) (lf 11677769774)) (node (lf 1384489) (lf 113813011087502) (lf 3490079) (lf 138552290541646))) (node (node (lf 13892722831) (lf 132503030849705) (lf 68725987057749) (lf 3408241)) (node (lf 50031738724379) (lf 1414162721943142426) (lf 128108608430249) (lf 113260167282716)) (node (lf 53328528744465) (lf 126457663258823) (lf 860217) (lf 1884342)) (node (lf 1400875) (lf 133605092925651) (lf 3359023) (lf 16242131034))) (node (node (lf 792721505079378056) (lf 102266796671155) (lf 123709890928797) (lf 3539325)) (node (lf 1286173) (lf 68723839311917) (lf 68727060930667) (lf 10603749406)) (node (lf 106113677893777) (lf 129206509478091) (lf 2072817) (lf 16241868858)) (node (lf 1417261) (lf 14564368533) (lf 3440961) (lf 16912449637)))) (node (node (node (lf 1400973) (lf 26941189349391) (lf 123709622509781) (lf 3391835)) (node (lf 118208171548823) (lf 101717107957927) (lf 13060772240729089523746) (lf 16241524752)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 9298240007367613317292) (lf 1884195)) (node (lf 1876149) (lf 15906480331) (lf 3277079) (lf 16107044931))) (node (node (lf 112710479126669) (lf 62125695688745) (lf 121510733373595) (lf 3342691)) (node (lf 119309428007061) (lf 106115288719529) (lf 128108608413863) (lf 15436283928)) (node (lf 35736342749209) (lf 1745097) (lf 2007157) (lf 131953073193006)) (node (lf 3288670217) (lf 7583948873) (lf 3227941) (lf 1876182))) (node (node (lf 11745353871) (lf 132503030833297) (lf 68725987057693) (lf 3178869)) (node (lf 50031738707987) (lf 103366643826842) (lf 1630362445917470794) (lf 10469810204)) (node (lf 88521357631633) (lf 598025) (lf 1711436585663037532) (lf 16912924796)) (node (lf 58827831894059) (lf 133055538430163) (lf 3506479) (lf 128657893703776))) (node (node (lf 1812127763) (lf 3825639475) (lf 139103053717661) (lf 86871082516496)) (node (lf 121508719730843) (lf 106115557187741) (lf 68727060930605) (lf 123155906297886)) (node (lf 123705863905425) (lf 15772262603) (lf 1974465) (lf 14362869824)) (node (lf 3288702989) (lf 9003002018649834406036) (lf 3547567) (lf 1982694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd2407c3db0811 0x140a408c693048a 0x92c39545038962 0x90c3444813848a) (w 0x102a409c8130d06 0x16ba40ac2a90a66 0x205e2f985af8cf2 0x941d948198236)) (q (w 0x207620e86be9037 0xc8a40fc6790be5 0x10743614821902e 0x37408d48238fc2) (w 0x209e02e83b2904b 0x1f722fec5950bf9 0x164c2fd481d903a 0x1992414c5b7064a))) (q (q (w 0x3743b546658cce 0x20b625184c29057 0x175a417c427068d 0x16bc31548318cf2) (w 0x179a41ac11f1067 0xf3c34c48378cf2 0xf3c33f48398ffa 0x18a42e1483b8e12)) (q (w 0xcec41ec1930c0a 0x175e40f85d6907f 0xaa2420c4a30f81 0xd4c1d748438562) (w 0x211e0e384da908b 0xed2424c3db0881 0x21361d7884b804e 0x8c1d9484f86a6)))) (q (q (q (w 0x16e62ca85b890a3 0xb82429c1f10469 0x9d4154485583ae 0x21661e787d490af) (w 0xb7242dc8310ca9 0x90c192485d84ea 0x1f5422886e690bf 0x177432d85b490c3)) (q (w 0x219617586e690c7 0x219e19082eb0db5 0x21a637781f10de5 0x51c435c0dd0239) (w 0x1ff40d6875a90db 0x21c60ef822290df 0x21ce0a381430d25 0x1f4243ac16d025d))) (q (q (w 0x178a43bc7d70946 0x64c13685bb0cd2 0x21e605181308bc7 0xf5c20583f50a6d) (w 0x21f6176831e90f7 0x158243fc2970a9d 0x149a440c54305de 0x472441c23f099e)) (q (w 0xa2c13b488590c6 0x222641b85f2910f 0x51c176832105a2 0x189c33086029117) (w 0x1312230c4610676 0x205c08f4627835e 0x19c4316488d8646 0x27c097488f8cde))))) (q (q (q (q (w 0x224e04f812a9123 0x1d3244ac6ef0e62 0x4ac04e8897813e 0x226e02f87429133) (w 0x17ec319c6350c65 0x184632d8610913b 0x227e33786710be9 0x18ac450c6790c39)) (q (w 0x22962c985ec9147 0x16c4453c6710bd1 0x229645286229153 0x22ae07380e90ed1) (w 0xd1a456c8a10cd9 0x111223ac47908ea 0x20ba457c46f06ea 0x16442ee482f8842))) (q (q (w 0x22c62fc82250bbb 0x1782459c26b05a5 0x79c11845e18b2a 0x22de0d782ae916b) (w 0x19ba45cc46f068d 0x164c2db466f8ce2 0x16de030812c8b27 0x68245dc5790ebd)) (q (w 0x180419d48bd8f7e 0x23063fc81a0917f 0x1712461c4250e99 0x20f22c7c1930b1e) (w 0x8d2142c33b050a 0x8c11a45c580c6 0x231602f812c907b 0x12d4463c4bb0a71)))) (q (q (q (w 0x111c20383b69193 0x233601482dc9197 0x9417148cf85be 0x234e076812d11a3) (w 0x1cba46ac89d0645 0x8ba46bc06100be 0x17c09848d983e2 0x13ba46ec0ed11b7)) (q (w 0x128c27648df83e2 0x238e458832291c3 0x1832472c1af0465 0x19c430f460d8cf2) (w 0x23a6251853c91cf 0x16d2475c3530769 0xde41d948ed8c22 0x23c61c1844091df))) (q (q (w 0x8d2479c1af098d 0xd6401688f5835e 0xd6603183b50766 0x23de17682eb0dd5) (w 0x1dc447cc2eb0dc5 0x1b3417c874291f7 0x23fe414811e91fb 0x14da480c28f0125)) (q (w 0x8c2481c4b50976 0x241e031890583de 0x24261128863023d 0x1dc438280d30dc5) (w 0xbec13782dc9217 0x16462c88658921b 0x1b743f284550f95 0x82c10b84ee8cb3)))))) (q (q (q (q (q (w 0x244633c8644921f 0x244e17981df05a9 0xc9248ac2410649 0x216c29349179162) (w 0x7c012806e90b7 0x27c0ae812a9233 0x191640f86449237 0x207e0ca819b0591)) (q (w 0x19b248ec89f0641 0xf3c3e2491f9222 0x248e25c851c9243 0x2496145829305bd) (w 0x249e190888905a5 0x16ec494c6690b09 0x76c495c1930006 0x24be0ef8226925b))) (q (q (w 0x24c611185d70645 0x16162c385850005 0x195a2c3c3830765 0x19c42ec49338cde) (w 0xc8249bc5e9126b 0x222416a49399112 0x24ee07884429113 0x17ba49ec02d05c5)) (q (w 0x12d425345958b2a 0x17be41b866c894f 0x24fe014802b09e5 0x13ca4a0c3810765) (w 0x1a324a1c025004e 0xf3c3d94945879e 0x25260f88230928f 0x1c224a5c3cf0d85)))) (q (q (q (w 0x2484347494d879e 0x22e623588b89243 0x25163d489450f65 0x17ac4a7c65b0c91) (w 0x82c108823092a3 0x25560e0823092a7 0x138a4abc0290469 0x254416a495983be)) (q (w 0x19c4323495189c6 0x191e49a864692b7 0x185630086690c29 0x1a7249ac381088d) (w 0x874121873f0482 0x257e27b856492bb 0x2586211834d081d 0x111a4b1c3c50f15))) (q (q (w 0x216c112496587b6 0x6cc0e182a890b7 0x25a61a983b692cf 0x11024b5c465068d) (w 0xbcc369496d88ca 0x25c61f9834692df 0x1a224b9c0650765 0xd842054975878a)) (q (w 0x25e64ba878a92ef 0xd1a4bdc19b04d1 0xd1a4bec3f506d2 0xaba4bfc41f0846) (w 0x654165498184d6 0x26161f683469307 0x4b24c3c46312d5 0x19c43074989892e))))) (q (q (q (q (w 0x7cc11a45e98bd2 0x26364b382ae9317 0x165e2cb866d0ac9 0xcec00189290c01) (w 0x15cc14d854e8c03 0x24a6029812c8ae7 0xb8a4c7c275055d 0xbf4170499184ea)) (q (w 0x14c0b6812c9327 0x129625a84a4932b 0x124a4cbc36106a9 0xd0c24448d591aa) (w 0xf6c2054487890e 0x26661fc85368913 0x10424cdc3d90886 0x81441f497792ee))) (q (q (w 0xad415b83e90736 0x3e407d85630aca 0x17cc2d4866d0642 0xe6e4198492840b) (w 0xe7422145a98236 0x9d429e499d888e 0x129e26084a6933f 0x11024d0c6710b61)) (q (w 0xc824d1c4430056 0x14cc2a649a585f2 0xe8428e45338522 0x15362cb861c8a3b) (w 0x10141ff45978866 0x13dc26f4405880e 0x269e1b280188c3b 0x268430f49a9839e)))) (q (q (q (w 0x37421b88250c3f 0x10ac21483469343 0xdc406a84368853 0x111c01682e08857) (w 0x196c31049ab81d6 0x139421986498c92 0xb724d6c3710cb7 0x46a4d7c2910536)) (q (w 0x6403c49b181a6 0x26d61a984109367 0x8d24dbc44f086d 0x15e418b495592aa) (w 0xac42849b98b02 0x26ee451849290a3 0x143427549bd886a 0x27060b2812e937f))) (q (q (w 0x149a4e1c3cf0d05 0x9d429c49c58492 0x271626789c4938f 0x136a4e4c0e50259) (w 0x272e2a581a10a16 0x49e0298165024d 0x1b324e6c3c10e7d 0x26424e7c6ef01c2)) (q (w 0x135426249d183ea 0x107424949d3835a 0x275e019807093ab 0xab24ecc1c10365) (w 0x181c19d49db8586 0x277605086a88c0f 0x15924efc0610261 0x15c1d949e1913e))))))) (q (q (q (q (q (q (w 0x27962bc874293c7 0x279e31b85fd1349 0x4b24f4c3c10e5d 0x5fc24d49eb804e) (w 0x279e4f3849293db 0x1c9a4f7c2f305a5 0x68426a84c5035a 0x1ce41e0873f0a16)) (q (w 0x131415281b093e3 0x147a4e5c4a31396 0x1cd44e581950afa 0x102c1a9872f13e2) (w 0x152c39c83430812 0x14dc2a3853d07ea 0x272e398873b0946 0x270a4f8c3570811))) (q (q (w 0xa9a4e1c3b300ae 0x65c0d949f38366 0xa442a749f5854e 0x128c4fbc5370a7a) (w 0xd1c286873b13f3 0x1a0a4e5c7391396 0x5fc35449fb878a 0x27fe0e482ac93fb)) (q (w 0x1112500c2bf054d 0xe84501c4f30052 0x28161ec8347073e 0xcea503c1ad0989) (w 0xe141aa46038c06 0x83c26d84f30986 0x270c39f4a09832a 0x282e1aa84c29387)))) (q (q (q (w 0x1cfc4f483851385 0x130c42384c89387 0x27a62aa8560908f 0x19e42f9866d0642) (w 0xbb406e82d50bce 0x1ca4098872b0dde 0x7d401485810266 0x1d0c24d81d7004a)) (q (w 0xe7c28683a109e6 0xf5c2008407068e 0x128c4e584f50e72 0x19e614d82de8bcf) (w 0x179c21883dd1395 0x128c42389c30e6a 0x147a506c73b0e72 0x28341a18a090af2))) (q (q (w 0x211c4e187350bce 0x179e39d87390946 0x1ce42f38a050e65 0x179e39d84a31396) (w 0x206e1c2881b09e5 0x6c426449c38946 0x13540d0827106aa 0x14e44e184a31416)) (q (w 0x14241a383d707de 0x272c39c85e70a16 0x13c22f3c73b0946 0x37416b44f186fe) (w 0x25b61bd896c9397 0x1a0a26cc1c709b1 0x37421b4a0582f2 0x1816302833a9413))))) (q (q (q (q (w 0x283615c814b0641 0x51c0a989cf1129 0x185419d48958266 0x185631a86228677) (w 0x1b32311c0f3088d 0x23c1ff49cf934a 0x283e20f89f087ff 0x13b4508c02d09d5)) (q (w 0x1c9c15c89dc9427 0x128c50849dd8e56 0xd4c2044a1191c2 0x284250bc731142b) (w 0x11c08e4a198bce 0x28760e280189437 0x153a43fc4bb10fd 0x12dc26d454f8976))) (q (q (w 0x147e25c851e89b7 0x146a28cc4b90a31 0x12ec4be451b8972 0x14ce25d853292fb) (w 0x78a2b9c3f90ae5 0x12bc26841e3830e 0x13462598544895f 0xdca1a5c3330695)) (q (w 0x6241364373866a 0x1416258850484db 0xf4a280c4b10a01 0x61c0f043d3866e) (w 0x69e0c281a683c3 0x127a250c18b0941 0x17c4c5449f8316 0x178e0c485e28a8b)))) (q (q (q (w 0xa496c1871259 0x1634001458b8b16 0xe2c480028b1b 0x64a2c4c5bb0325) (w 0x16fc0c945bb8b7a 0x16fe2e081928b7b 0x81a0c9c5c30325 0x19c42d542078baa)) (q (w 0x81e33882068b57 0x16922d1c6670b45 0x18d42d645a58c6a 0x169e2ff85a68b5b) (w 0x166a2e0c6690c71 0x19a42ce459b8cd2 0x170e33485c68b3b 0x18ea2ddc66b0b75))) (q (q (w 0x19842de45c78cc2 0x175633086028b7b 0x16fa001c6530005 0x18a42cc45bf8ca6) (w 0x17fe314860a8b33 0x162a301c6290c31 0x18a4302458b8c52 0x17362f885cc8c0b)) (q (w 0x16322e9c5f10ba5 0xce4250458d8be2 0x127e19c849e8943 0x127a250c4ad0941) (w 0x12d4254449f895a 0x14ce1f785328953 0x1cea2b9c4bb0ae5 0x35c4f745f19432)))))) (q (q (q (q (q (w 0x186615088868c17 0x18a616985ef0ac1 0xc9231ac2eb0641 0x162c2f246398572) (w 0xfb44cc463b84da 0x14e41f7853c8ca7 0xeac476811c8cc3 0x159448f861c8ccf)) (q (w 0x1ccc47e849d06e2 0x112423184770ca6 0x273a334c74309ee 0x126c341813f02f2) (w 0x2841e286ef0d52 0x192c2fe87270146 0x1d0c2be873f0c3a 0x2774395873d0af2))) (q (q (w 0xbb4314466b8b02 0x28c39486ef01ba 0x9ac29f8727133e 0x19ac24e86610a6e) (w 0x1ccc1b887310816 0x19a43a184f71346 0x1cac2be873f0e5e 0x1ce41a385790b02)) (q (w 0x1cc2314c5f10e7a 0x107c398466987ae 0xd1c33486290cd7 0xbdc2c746298e72) (w 0x19ae3358a168ce3 0xc8a443c36f0765 0x19aa4c5c81311fa 0xd1c39d86290cd2)))) (q (q (q (w 0x22b421b46298e72 0xbcc22a80d70aca 0x133c266883e8cd3 0x266615c83208cd7) (w 0x137a4e7c4550855 0x19b44fb8911093a 0x23f42cb856507a2 0xd0c39c844908f6)) (q (w 0x153421549dd8aba 0x157436688fd08aa 0x27be0bc89fa8a9b 0x5b42fe88130645) (w 0x11542b286ef0cee 0x27bc36688fd0a9a 0x13dc4ee849b0266 0x16042be872b0e7e))) (q (q (w 0x17c439e862906e2 0x213c398454d8aba 0x153639d854d0e5e 0x2424eec49d0a79) (w 0x42c4f7c10f0532 0x24ce499856093f7 0x1aa415c814b1349 0x19dc2fe8731084a)) (q (w 0x1cac22a82f90aca 0x21143974a178b02 0x271a50cc36f06e2 0x158424e87270a7e) (w 0x17d4488866f0c3a 0x287e27b83210be6 0xb94510c275119d 0x287e39e8a1f1447))))) (q (q (q (q (w 0x220400380970c75 0x19bc08d811d05a6 0x17cc2fa85af106e 0x1ca406e82ed0642) (w 0x1cb409f8727143e 0xae439f84f70e1e 0x27ea31dc73d1432 0x125424c83430076)) (q (w 0x1bba387c0e1084a 0x1094354870f0c76 0x1cac50b86cd0e62 0x1534314873b0b02) (w 0x17c439e873f09ee 0x18ee1e8853a8a9b 0x27722a6c57d0a99 0x2792387c26b07a2))) (q (q (w 0x9ac421454d8a9a 0xbb407587289087 0x27764d283210d9a 0x4fc36680e50ddd) (w 0x277615c89dd0296 0x1aa421280a10815 0x192c2fe872713ba 0x27dc1b7849d09be)) (q (w 0x1cc41ed899d0882 0x1cac3a1873f09ee 0x1ce42c085790afa 0x11941a185f10e7a) (w 0x1536314854d0e66 0x165a2f8c5fd0641 0xeaa314c4f706e2 0x205c19049dd8c22)))) (q (q (q (w 0x285e107851e93cb 0x2542074a1989e6 0x1404302864e943f 0x289601584428c9f) (w 0x20fa448c1691121 0x158227ec4ff09fa 0x33c2224a278cde 0x115421a4a2986de)) (q (w 0x18e43544a2b81aa 0x5ec0ba872b1026 0x18120bdc1790266 0x1ce40d0445388a6) (w 0x28b60a988d48c73 0x10ca19dc33b07a5 0x27c2054a2f86e2 0x11fc24083469463))) (q (q (w 0x151c1eb83fe9467 0x28d60ac832087ff 0x102244ac8950d51 0x134c2614a3787be) (w 0x56444a4a3986a2 0x28ee2518a38912b 0x276c31c4a3d8bce 0x14ec20682710982)) (q (w 0xd1c2a383d70a6e 0x28439c85130a2a 0xf4c301863c8a27 0x10cc26f80870942) (w 0x19b44508911136e 0xaf415446038abe 0x10340d685350c72 0x134c51c8351098e)))))))) (q (q (q (q (q (q (q (w 0x180c3a185150a26 0x13d451e873d06e2 0x1036050873b0e82 0xc8427282ed03c1) (w 0x18f42fe894f0942 0x189431084fb0b9e 0x10cc30185d50c0a 0x1cf41a383710716)) (q (w 0x28441a883d107ae 0x284206840f0816 0x15642a9873b0e4e 0x15dc3958743112a) (w 0x107435489cd0afe 0x104c3988419082a 0x1d0439687370e72 0x15fc44a872a83c3))) (q (q (w 0x144e51e8a10881b 0x124a28ac5410abd 0x215439445d5881a 0x158c17684e505ca) (w 0x27dc3958743093a 0x2444337857f0aee 0xf8c2ea862b0c5a 0x21c1e8833b07c2)) (q (w 0x1ce421b8433019e 0x1cf41b8872d0e6e 0x18ac45087410a26 0xef41dc840d0926) (w 0xf0439f87310e76 0x128c275408783c2 0x151c1eb853683c3 0x1d0c2bb89cc8a27)))) (q (q (q (w 0x21e043844f0a8f 0x14e22eac0a1081d 0xdec27546038a92 0xf6c4d146398a12) (w 0x1cc422487410e6f 0x137a39cc0870e66 0x10221c7c399071e 0x223c249439986a2)) (q (w 0x26ac39448558ac6 0x158c17282ed11fa 0x1cac249862d0cde 0x15741ed857f081a) (w 0xc8444e8492911f 0xbb42f88636912b 0x103439584930be3 0x14ec13a87290afe))) (q (q (w 0x1c9c447853f0aaa 0x1ce44e6874107b6 0x151c04387330e62 0x151e0748964881b) (w 0x1c9c3a080a10911 0x104c398841d0d52 0x21e0438733081a 0x3220eac00f03a9)) (q (w 0xcf428f440d9202 0x78427985e7041e 0xe1c50147398946 0x13241b184c4911f) (w 0x153c43f89f4913b 0x27361758a2c9357 0xb824edc29b0a9d 0xeec23049f581ce))))) (q (q (q (q (w 0x92415b887c8777 0x262e4c5872a88c3 0x23f636688fd1419 0x1b34395814f1315) (w 0x23f44fe46838d06 0xc7a341c72b0d06 0x150427e82b70492 0x13f62b285630a86)) (q (w 0xb820bdc17b0d05 0x126a341c2fd03d6 0xd4451b48fd884a 0x11c502498b867e) (w 0x1bbc515811f0d9a 0x103c1e880950146 0x1cec39383510812 0x5ec2f985af1142))) (q (q (w 0x1ccc39f849b0266 0x108c3a187370afa 0x1cd439887410a9a 0xd4439d417b810e) (w 0x1b362a68423101e 0xac4d089d10e51 0x1ca239bc73906de 0x13dc4d085971446)) (q (w 0x4fc39b873d06e2 0x28405186a90dde 0x102420783d1012a 0x1ccc39d872706a2) (w 0x1d0c2be873f0d9a 0x1d042a684230e56 0x112404387350e62 0x21c39a858102f6)))) (q (q (q (w 0x1b3613a82a682f7 0x21c39a857902f5 0x11c42368346810f 0x13cc1d08a1682f7) (w 0x173c0f1472989d6 0x6c426245cf8b7a 0xab4145827a8e67 0xbb41904735855e)) (q (w 0x1ce617683228e6f 0x28c21bdc37b137d 0x3c065473d87a2 0x26fe45284348e7f) (w 0x158a4fec2ed11a9 0x7ac16e491d923a 0x9d416f4a0384ea 0x283613a89f2940b))) (q (q (w 0x162250bc1190869 0xeba511c49f0b82 0x57c0964a2d86ee 0xd4c2614a3780b6) (w 0xd4c1c183ae9473 0x212e4258844947b 0x211251fc17b0889 0xcfc2424a41870a)) (q (w 0x91c124858e9487 0x9fc2f14a45864a 0x29260d982ac948f 0x25c2525c0430769) (w 0x16e44124a4d873a 0x29461c283b2949f 0xde44224a5380ae 0x1cbc427873a94ab)))))) (q (q (q (q (q (w 0x2132043c731010e 0x2144096472f869a 0x26161ce89848e77 0xf7a52bc26b0a71) (w 0xd9c4234a5987d6 0x7040d84a5b8986 0x297e17684fc94bb 0x203a530c8a505a9)) (q (w 0xd342044a63869a 0x299e13582a694cb 0x211a534c0d70869 0x66c28f4a6b8946) (w 0x1d2a536c5670a9e 0x3840964a6f8786 0x1b3c22f875e94e3 0x1a143ad815f0aee))) (q (q (w 0x1d72539c3c30782 0xb843a24a7587b6 0xf3c3424a7785ca 0x13bc295823094f3) (w 0x27f622789fc94f7 0x29f63a683530ead 0x29fe3a6884f0ead 0x1d2a540c1ef05c1)) (q (w 0x2a1653f8a838782 0xf0c53989290d09 0x29ce53f874b0926 0x1d7c19085550ac5) (w 0x18b42bb85fd0cde 0x2a14249875b0c6e 0x1144076874505d6 0x38436780ef0e9e)))) (q (q (q (w 0x1aac39e8434950b 0x1d34102841d1142 0xf043ad85770ebe 0x104c1ae88510e96) (w 0x1d3c1758451150a 0x3b407786cf0e8a 0x1c443a480cf01c2 0xf94142473d8ea6)) (q (w 0x3e40de81ff072e 0x14c53841ff81f6 0x1a1436786f1050b 0x4cc0ad8153028e) (w 0x13dc277875887cb 0x1ce453b4a8589ea 0xf143ad4a778646 0x75c1114a878afa))) (q (q (w 0x2a2e212840e9513 0x2a363a583c50d09 0x17f42f08a8914ed 0x113c222874e94ef) (w 0xf3c3ad4a898892 0x1d6c1e08750951f 0x279e22f89e69523 0x1a12549c3c10eb5)) (q (w 0xf143a54a958786 0x8c4ca868500c2 0x1aaa54bc57d0eb6 0x29bc3424a99813e) (w 0x1d44029806114df 0x225c3554a97952e 0x18cc249814d112f 0x2a142b24a9b8cea))))) (q (q (q (q (w 0x2a6c2bd875f05e6 0x27343a3857f0eb6 0x1d3420e8a989537 0xac2288a9b1533) (w 0x3bc3a780e10d9e 0x2a6e07680290e8a 0x225a54ec4a309e5 0x19dc2fe87390296)) (q (w 0x1d6c22a8a850aca 0x15f43a3875f11ee 0x2a6c3a885810af2 0x3bc3a286cf0e9e) (w 0x3b407080290056 0x115445d8750912f 0x7403a4a9b88a2 0x2a861798564953f))) (q (q (w 0x48c44b8237153d 0x1d6a091c685152e 0x1cf43a348979506 0x1a1443a875102d6) (w 0x2a5c091812f0266 0x48c2bf8a8e8247 0x1ce239ec73d0e8e 0xac3a28a8513c2)) (q (w 0x1d6c12580ed0052 0x1d3c54d81230afa 0x16043a382f901de 0x1cf43a885790ebe) (w 0x1d4239ec0e10d9e 0x53c0a887470b02 0x48c39e80e10d9e 0x1d4453c875a8247)))) (q (q (q (w 0x4b42c0857f02d6 0xed239eca970246 0x2a163a58a7994fa 0x5b43ad8685078a) (w 0x2a5c091812d0afa 0x2a6e2bb8a92951f 0x2a3c3a88a7f0e96 0x17f44cc86aa953f)) (q (w 0x29cc3a68637013e 0x4b409981311532 0x48c5478751152e 0x2a524ccc73d0e8e) (w 0x1d7c17c86cf02be 0x29fc3a58999153e 0x1cf43a38a8f0ea2 0x48e54b8123025a))) (q (q (w 0x17cc24985590649 0x88c53b88310c6e 0xf941d9874b009e 0x940eb81230de2) (w 0xb454481ef0e4e 0x1b3c07382e505c2 0x1cf6176874505f2 0x1994257c4af0ab5)) (q (w 0x10742a084930c5e 0xef41dc86ab0c0a 0xecc03a874b02e2 0x163c32187530e92) (w 0xc6c11e86850326 0x1cf411b82410486 0x7c0f787271512 0x39c1708025005a))))))) (q (q (q (q (q (q (w 0xbdc17686cf0e8a 0x1c4417282f905ea 0x178a321c3e50ea6 0x18c1d9473d810a) (w 0xb5441b82049333 0x248c297420581a6 0x5c450e833d06d6 0x1cc3a282050d9e)) (q (w 0x7bc0f381f300ea 0x8c411981d7003e 0x1a143ad805504b6 0x1d2c1e183c1077a) (w 0x1d4c38887491332 0xf942ae81230de2 0xae444a41e78c86 0x175c1114923883a))) (q (q (w 0x10542a08854943b 0x68413e81930c0a 0x1b3c102874503d2 0x1d40398171001e) (w 0x24c411b8239047a 0x1d540eb8025003e 0x1aac3a987110e92 0x1bc41f286431246)) (q (w 0x2c49542058246 0x47408f82b500fe 0x17842dc8321044e 0x24c411e82390bfa) (w 0x64c2a1856294e7 0x19dc24984150c0a 0x8e411e8a730c6e 0x150c48e4a739262)))) (q (q (q (w 0x6942c64a8f856a 0x20c408e822500fe 0xc8c44685f30b5e 0x9e20d2c04f047a) (w 0xb84205828d0a6a 0x1d14279809505c6 0x7e40ec8759111a 0x2a3c0d2819303b6)) (q (w 0x1d3420a86050c0e 0xf0c34282050826 0xef41dc804f14e6 0x190c54481e70e4e) (w 0x1d4c09186f107ca 0x158a0d2c7490e22 0xad40c986050a82 0x18b42fe866f0642))) (q (q (w 0x124c11c823d0c6e 0xef41dc81a511aa 0xf943a987110e92 0x2a240f387270c86) (w 0x1d344228756834b 0x6960d2874b03b7 0x20fa102c02714f1 0xc8424982b5082a)) (q (w 0x64a13cc5f30c56 0x344006858b151e 0x183408e811f0756 0x5c436782790b5e) (w 0x1d2449186ab00ea 0x190c1f287530e22 0x13c010802706de 0x48c37882050e96))))) (q (q (q (q (w 0x1a1411e8239046e 0x29d43a640d18482 0x1124227874f1346 0x115c46a40d181a2) (w 0x1fc2c68607082a 0x16bc1d5811d001a 0x29dc44685f30c26 0x1d2c02780d10646)) (q (w 0x1d4c3888749040a 0x190c09186f107ca 0xee43a5400d86de 0xef454240d194fe) (w 0x36068800d004e 0xf04342825b0eb5 0x8c41c1874b0786 0x682068c02d004e))) (q (q (w 0xb84102c3050602 0x35406e86cf0e8a 0x2284068874f136e 0x8dc0e083230be6) (w 0x343938231046a 0x6941b78027005a 0xf9409186f10eaa 0x3a43a7400d8c86)) (q (w 0x34622f844f0d9e 0xc8c11c823d04f1 0xef408e85af0be6 0xecc3a583b9009e) (w 0xac06881e70e4e 0x190c00680cf0046 0xf943a987110e92 0x1632006c1230de2)))) (q (q (q (w 0xbd419040d181b2 0x158a0f3c2b5034b 0x9e617a8321050e 0xa1e11c823d0b11) (w 0x190e17688890e71 0xd1a06dc0db0b15 0x2732539c47b08ee 0xacc1904a7588a2)) (q (w 0x8f40c94a7785ce 0xa341714a798472 0x682544c2e1150b 0xadc2c74a8f8eaa) (w 0x29761158a5c952b 0x2a5e1fa83eb0a6d 0xfac1ee4a9f8946 0x25540da82349547))) (q (q (w 0x25ae1f9896a836b 0x10ca552c1ab0989 0xb72553c4931146 0x72c4d34aa984e6) (w 0x2a3a555c07100ea 0x26ca556c30d0616 0x2abe03c81d306d6 0x28660f084a31431)) (q (w 0x244a558c1ab045d 0xb1c5474ab381ae 0x35408e4ab5858a 0x22bc1a78346956f) (w 0x2aee2bb87089573 0x257a55ec1510d91 0x17be17989130bde 0xbac55fc8890645)))))) (q (q (q (q (q (w 0x2b0e14683169583 0x29642074ac58422 0x14dc148827694b3 0x13ec2b04ac78a7a) (w 0x102c1b083569593 0xf143494acb8822 0x2b3e1ed853c959b 0xf6c29b82910a79)) (q (w 0x2b4e0fd892a95a3 0xf6c56882770a79 0x2b560d782ac95a3 0xb9417682df0ecd) (w 0x13240e381b095af 0x53c1914ad98986 0x23bc1a34adb85d6 0x2b7649b82d091df))) (q (q (w 0x131a56fc64709c5 0xd4c2644ae186ce 0x2b96077812c95c7 0x2b62573c351068d) (w 0x9ec1544ae986a6 0x1cd40d981970386 0x2bb627a84ee95d7 0x232a499c9330a4d)) (q (w 0x28e43f448cb8706 0x882577c4b5096e 0xdbc27245d78bae 0x2bce1a984c695e3) (w 0x147a57ac7290889 0x2b741134af7842e 0x2be6265852695bb 0x24c257dc351081d)))) (q (q (q (w 0x104c2074afd85ca 0xb440d18a6695ff 0x2c062f085950442 0x2b82581c39d0765) (w 0x68c4c04b05869e 0x2c2610d81a0960f 0x2c2e276839f09e5 0x2c363b283c50d0d)) (q (w 0x1e0c587c3c10ef9 0x124027867e9623 0x1be4022868c9627 0xf043c14b139626) (w 0x2c5e56687a8962b 0x1e2a58cc3c10f15 0x5143444b119622 0x1bfa58dc7830dea))) (q (q (w 0x2c7e37c8b1d8782 0x1eea590c3c10f59 0x2a443a54b238782 0x1f741e087fc964b) (w 0x1be406986d6964f 0x34c3734b298eca 0x124a595c7750e12 0x142c2764b2d88be)) (q (w 0x2c7e58f8708965f 0x4cc03c88731635 0x2cce1e086f89663 0x1f1459ac3c10f49) (w 0x13b457b82e0966f 0x13c37a4af79616 0x1fd40d04b398efa 0x94c12681a09677))))) (q (q (q (q (w 0x2cfe3b781a0967b 0x1a1a5a0c0230461 0xf043b24b438786 0x2d1e5a082e0968b) (w 0x2d2638181a103ca 0xf7e21e83ed07bd 0x68221ec7030341 0x198443f4b4b8f0a)) (q (w 0xf0c3c14b4d8a72 0x1e0c1e1877c969f 0xf0c3444b518d12 0x2d5644e835496a7) (w 0x13125abc4a30991 0x2d4c3be4b598946 0x2d7614982dc96b7 0x8ba5afc5770f15))) (q (q (w 0xf725b0c1c90386 0xf0c3b24b6387da 0x13b25b2c6870ed6 0x254c1704b678a1e) (w 0xa2c5ae4b6983ca 0x7240e1822c96bb 0x251e1e18946845b 0x2dae37383cf0cf9)) (q (w 0x2db622784510dd5 0x1e9c5b7c3c10fa9 0x2dce20e86a296e3 0x1b425bac41d0d6d) (w 0x12825bbc76b08a2 0x1e2a5bcc58f0c7e 0xf0434e4b7b961e 0x2dfe1e087da96fb)))) (q (q (q (w 0x10cc1a489dd0c41 0x3c607882e093bb 0x1f625c0c3c10d65 0x2db65b686db08be) (w 0x1a7a5c1c3c30f4d 0xb825c2c809079e 0x2e1e076812d004a 0x1aca5c4c02712c9)) (q (w 0x14fc31d4b8b878a 0x2b3656687e08c77 0xf0c3474b8d8f52 0x251c5be868c971f) (w 0x122a5becb8d128f 0x1e2a5c8c33d067e 0x2db432c4b938afa 0x2e5627b87068cb3))) (q (q (w 0x8c25cbc0a50815 0x18725ccc1ef00aa 0x66c5a44b9b92b6 0x2e7610b8213032a) (w 0x8ca5cfc0e90889 0x7240e18b61004a 0x97c131843c9743 0x2e961e1867e9747)) (q (w 0x110a5d3c371086d 0x63c1364ba981d6 0x162c2e585e5034e 0xb4416a8009010a) (w 0x20c441b82210446 0x2160ef831f0be6 0x1bf20c7c1df09c1 0xd844164bab889e))))))))) (q (q (q (q (q (q (q (q (w 0x6b413b4bad86ce 0x2ec61c284f2975f 0x10f426a8baf0989 0x13cc50c820f03ea) (w 0x14ba5d9c4a303c2 0x4443644bb589aa 0x147c3348219042e 0x1cca5dbc70d09ea)) (q (w 0x7441564bb989b6 0x2ef61c383dc9777 0x6b401582e104ed 0xa442878571087a) (w 0x2ef429b853d13ee 0x1c0c19f8351113a 0x15c6251802d09da 0x1bcc5ce82750e65))) (q (q (w 0x10f459784db176e 0xd1c330865309da 0x2ede25187031616 0x135426281ad0de1) (w 0xff45db81950a3e 0xf5c28985370a96 0xe1c37e802b06aa 0x13b45858571068e)) (q (w 0x128c381836f005a 0x152c5d945719386 0x19841eb85130a6e 0x20525d9c4a30686) (w 0x1ccc1388539169a 0x131240ac19709b6 0x14e413b81ad1776 0x100440a854f087a)))) (q (q (q (w 0x142428689f7080e 0x7d41aa8bb3068e 0x83c4e1870303e6 0x128c2b884f303c2) (w 0x15c41a886fa8ae3 0x205615682768ae3 0x270e28484d3068d 0x270c26d833d1431)) (q (w 0x9c429c86610a92 0x7b40f08ad9087a 0x71c381802d03e6 0x15c441684a30992) (w 0x14e413886f09767 0x71c287843d0a92 0x13b42b8882d0992 0x9da5dbc4a31766))) (q (q (w 0x2e760cd81af173a 0x19fc589824510b5 0x132c4a1838500e6 0x15c426481a3105a) (w 0x2ecc27684f509e6 0x14e45ce86ef0946 0x136c19f836b0a9e 0x15c441684c9038e)) (q (w 0x864109819b0e12 0x13b45db8b0b0a3e 0x20b429484a31766 0x128c5d984ed0ae2) (w 0x1eec20e86b48ae3 0x216e20e86a48ddf 0x27c25cec371100d 0x21e25d9c40906c6))))) (q (q (q (q (w 0x941174bb780be 0x2ef61e087089777 0x8ca5dfc27b054d 0x15c43854bbb9776) (w 0x21e25e1c7051783 0x17c4824bc581da 0x252e4a5867a920b 0x2f1e22484430cb1)) (q (w 0x103c0658365002d 0x19fc0ad86fe9793 0x984547487390e6 0x13c3a54bcb84ba) (w 0x25ae211896a979b 0x1472201c4031545 0x12dc26c451d8972 0x2ad61608ab489b3))) (q (q (w 0xffa439c8731635 0x12e44e143ff8842 0x27de48189f69387 0x2cc219dc3370675) (w 0x11fc1ff4b1b822a 0x248e0ac892287ff 0x2cc6330854f0a71 0x20fa5e7c3551059)) (q (w 0x18cc24942038406 0x1edc1e186a097a3 0x2f5615d81a097a7 0xdc43344bd7857e) (w 0x2f6e25c8a1297b3 0x103a5eec28d0551 0x19bc4af4bdf86ae 0xb41d94be18c5a)))) (q (q (q (w 0x2f960a686d297c7 0x136a5f3c0291681 0x1bfa5f4c4c5113a 0x2740954beb8b02) (w 0x2fbe02c887497db 0x2fc62768b0b0a3d 0x10e25aacb550991 0xdc42724bf386e2)) (q (w 0x2fde2be8b4e97eb 0x2fe651588ad0ac5 0x2fee17e82fb0341 0xaa25fec2fb119d) (w 0x9d45a64bff8142 0x192632484e49803 0x300e59881ad0949 0x25fa602c2750d9a))) (q (q (w 0x7043664c0788f6 0x12d45eb4c09941a 0x1a7c1e287b497af 0x303625a81a09817) (w 0x19f2607c26f0341 0xac1704c11878a 0x30561ed85369827 0x1c2a60bc0990b19)) (q (w 0xe1c3114c198a76 0x307612d82309837 0x25c24a6c57f1299 0x307e205841106c2) (w 0x254a610c2e505b9 0x308e16e82e30046 0x13b2612c0a10d49 0x2fa2613cbf10426)))))) (q (q (q (q (q (w 0x6bc1534c29839a 0x2f8e0128be29857 0xaa415681ad181d 0x30be0d68b54985b) (w 0xbec21e81ad0e09 0x18ec2b14c3185fa 0x30c4153463b886a 0xbf417d843d057e)) (q (w 0x30c413a870a9863 0x30ce1298ab09863 0x30d638585710e0d 0x2b52618cc310de1) (w 0x2d846064c378146 0x19e44e34c3996ba 0xa401689648cf3 0x30f62bc86c69877))) (q (q (w 0x682458c8b1063d 0x1fb40d04c3f8d7a 0x310e6068b309883 0x1eb40d04c45857e) (w 0x312606986da988f 0x21c2625c11d10d6 0x1b9256fc1df15be 0xb4416981df01a6)) (q (w 0x313662585b1114e 0x1f2a4a8c1df12a1 0x3122627c7a906e2 0xdc44d04c4981ba) (w 0x314e0eb822e98a3 0x31563a281df0eb1 0x315e0a8814d0cf5 0x316606b80dd0d91)))) (q (q (q (w 0x316e09e81410d25 0x3176111886310d5 0x317262fc7db0341 0x307c2214c61808a) (w 0x203a631c3db133a 0x2eca632c36306ce 0x194c40784bd0706 0x25946328347149a)) (q (w 0x12f61ed8443133a 0x180a281c5030a4d 0x7ac5b34bb384e6 0x3196121832296cf) (w 0x309e276852b184d 0x147a633c1e305a1 0x13c3d443a5874a 0x31ae027890898d3))) (q (q (w 0x434084803f0905 0x90402288fe98db 0x9400d8b0898df 0x2574409878a9613) (w 0x25764f0887c9027 0x63a4f0c1c904c9 0x72c1324c7189ee 0x1c12132c07500e2)) (q (w 0x8ba639c6bf027e 0x217263ac2dd053e 0x2fe263bc2fd03d2 0x14ea5fcc2f908aa) (w 0x66c4c14c7984ea 0x31ee53084369307 0x31f617382b50109 0x31fe10c821300e9))))) (q (q (q (q (w 0x320606e80450239 0x4ba630c1df18c1 0x2722641c09d00a6 0x150c51149c980a6) (w 0x158c2b282011447 0x321622b86048403 0x19c2643c2b91469 0xf1c101467185ea)) (q (w 0x85c5a342038a4e 0x7c42768bf1184e 0x322e27a8a129913 0x272436c4c8d8a4e) (w 0x2726227845f0f72 0x233a647c2750ecd 0x32464e382750ad2 0xa44d74c938e9a))) (q (q (w 0x325e5108766992b 0x326622d84570c0d 0x2fc252bc53f14ad 0x319c16881f703ae) (w 0x7dc0f98bf098cf 0x21f423082b50b1e 0x157424e87170f7a 0x1f1424f863f0f86)) (q (w 0xe4c3024c9b8afa 0x15942938541099a 0x164450984f50ac2 0x32762fa85f90cde) (w 0x6bc1358b4d054d 0x1f0424e873118ce 0x127c31f85d30f86 0x1ef43c98c9c8ba7)))) (q (q (q (w 0x127c31e87c3093a 0x19da633c57d0f8a 0x76464fc5611602 0x15542c7873109fe) (w 0x118464d82b1056a 0x1d9c1768c6710fa 0x127c31f87170f7a 0x13fe3a6857d0f8a)) (q (w 0x9d459881f5135d 0x1f1c27f8c67938e 0x1f0c2ae849d0e9a 0x321622d8c8489ff) (w 0x158264dc2711179 0x38444c4c8b9916 0x8cc1d68b549133 0x14a429684c909d6))) (q (q (w 0x160c3a68627035e 0x15743e0849d0e62 0x6dc45e43ad8f86 0x75c0ec8b2f1446) (w 0x14e4135827105a2 0x127438b87bd0a7e 0x160c3a68c8b0f86 0x20dc33783ad0f8e)) (q (w 0x157424e85f30bea 0x1b62511c7670f86 0x54c35a86fb1132 0x4cc0ac8899828e) (w 0xbb4511873916ab 0x13fc3dd83190ece 0x1d3463387c689ff 0x157424e84ff1447))))))) (q (q (q (q (q (q (w 0x15f42e944ff8f86 0x20dc2ae83ad0e9a 0x14021d6c7c70be6 0x1eec100888108b6) (w 0x8e414387c50afa 0xbb41d68243047a 0x170418c87170f7a 0x13fc24f85c70c9a)) (q (w 0x2eea100c5f50cde 0x14063e083ad835e 0x4cc3dd8c871131 0xa1c3e281e70afa) (w 0x1d3428087310486 0x288c3b382ed0402 0x127c2e084ff046e 0x127438b87bd0f86))) (q (q (w 0x18f425042018aba 0x13fe2a18b78893f 0xeb431381af1851 0x88c00481a68b8f) (w 0x112424d45d38442 0x30a62e3874c9133 0x327a650c7c1093a 0x1d3404282b10aaa)) (q (w 0x3284398824303be 0x1c5c3c9876705da 0x327e10087c509ee 0x2cc4650c29b119d) (w 0x1f1c651c9c704ea 0x157424e8c9f0e9a 0x189c2968500993f 0x2b22652c7c1093a)))) (q (q (q (w 0xadc580858f0cee 0x31f404282b10aaa 0x2722564c1df05da 0x19b419085630266) (w 0x222c41b86fb0be6 0x1a3c598826b05a2 0x90413e82b50a86 0xbb40ef8ac9050e)) (q (w 0x127438b87bd0f26 0x18fc2be87bb0402 0x329439884a10b82 0x157464f874d0f8e) (w 0x80465187668403 0x12742ae874d0f8e 0x222e24e85c68403 0x2ec24e4c5770f82))) (q (q (w 0x14e413582d103ae 0x68c0db8be89593 0xb9c56487a49603 0x174c0ec858f0782) (w 0x14e413888bd036e 0x20dc508850f0ace 0x127438b87bd1062 0x1f1c2bc87bb0f82)) (q (w 0x1d344e487310486 0x18fc2e685770f8a 0x1d9c10087c90942 0xba41738a9483b3) (w 0x2a56121832310be 0x77c1108b010ba5 0x17cc41881d90f86 0x1c5c3de8767152a))))) (q (q (q (q (w 0x1cc412187c1093a 0x15dc3e2874d1392 0x2d54250863f0b9a 0x8043e485790f76) (w 0x1f243a687c71922 0x32320ecc49d0402 0x1bea100c4c50996 0x174c39849c9809e)) (q (w 0x7345f8850103ae 0x13145f48195036e 0x15fc2bd87c1093a 0x128431f85cd0e9a) (w 0x2722580c1d90efe 0xe1401587a50262 0x2fc40cd8b31054a 0x8940eb804309e6))) (q (q (w 0x68c0d787310442 0x15ec3e0849d1602 0x1dfc3e3874d0afe 0x15042ad49c983b2) (w 0xf1c1e58605082a 0x3214291855e9603 0x199458084cd0aa2 0x27242ec85db0cde)) (q (w 0x16043dd87bd0f26 0x15fc3e2857b0f92 0x7643bf84a10c7a 0x1cc40ef85d28a47) (w 0x74460285010ece 0x2fa40cb81b7039a 0x15ec3e0849d098a 0x17343e3874d0afe)))) (q (q (q (w 0x7643bf84a10c7e 0xfbc2a745cd8f86 0x1d9c4e3899f121a 0x1cc411081d703be) (w 0x12742e681a3035e 0x1f1c3a6857b0f82 0xfbe3e181d90efe 0xf2c2a88c850abd)) (q (w 0x20c433786550a4e 0x1f0c27b83ef0bb2 0x16043dd87bd0f26 0x15fc3e2857b0f92) (w 0x7643bf84a10c7a 0x155c32a8c8c87df 0xfbc4e485231062 0x1dfc2bf87c5093a))) (q (q (w 0x2ec43d243ef83b2 0x75c0ef83c10f86 0x9d43b382ef05a2 0x163c13e8b3104d6) (w 0x18fc398823f0476 0x1d343e384a10a02 0x1eec24e87170f7a 0x1f142bd87c90b02)) (q (w 0x8dc0ec877f0afe 0x3212291c83707de 0x14942b1855b0832 0x9d43b3888105de) (w 0x13fc2c7827d1662 0x18fc398823f0476 0x1f1c25085010c7a 0x1c5c3de87930e9a)))))) (q (q (q (q (q (w 0x1f242c087bb093a 0x1dfc2bf87c50af6 0x198c1f7823703b2 0x1f0a11fc5230cda) (w 0x158427a84f71426 0x1cc411d858f0506 0x155425085010c7e 0x19b411f81bd0e9a)) (q (w 0x1f141f782370a46 0x1dfc2bd857f0f92 0x127438b87bd03b2 0x8fe29f8ac883b3) (w 0x1f02177c1ef1845 0x19aa1f7c5210b8e 0x220429381dd0a82 0x1644270838f0ac2))) (q (q (w 0x17d42fc89110cde 0xbb443e895d0be6 0xfbc3a6438f89ee 0x132c26287c087df) (w 0x32740c945018346 0x220c2fa866f1102 0x2bda291c5f90b22 0x7dc29187670056)) (q (w 0x8840eb84f317e2 0x16443e082010346 0x1c5c3de87930bf2 0x148e2ae87310a42) (w 0x14962ab85551265 0x284c27a8523063e 0x1574511876705da 0xc7c2ab8c8c8a47)))) (q (q (q (w 0x148c41885f30caa 0x1dfc511876705da 0x422291c55d07de 0x148c3e145cd8066) (w 0x176e0eb885c8a47 0x271c13a89af1661 0x31c4270876703ae 0x18fe27b855d03b2)) (q (w 0x88417285db0ecd 0x155c2808561071e 0x195433685270aa2 0x18fc32589110bc2) (w 0x1c5c3de87930f8e 0xfbc398877f03b2 0x148e3a6852309ee 0x209435a809d0df5))) (q (q (w 0xc9404a87b90572 0xd1c2fe82ad07b2 0x131444e865d03a2 0x9c445e81ad0402) (w 0x143c2b385390a6e 0x1efc3b38a110a1a 0x1eec5aa87c10e9a 0x8062d787c70af2)) (q (w 0xba42ab86510a05 0xc8c1928a95078e 0x1d9c10085f30caa 0x1d345aa87c71922) (w 0x1dfc38b87bd0f86 0x15e43dd83ef0e62 0x174a100c5230f92 0x6dc281c5890b86))))) (q (q (q (q (w 0x88427c81a317d2 0x14840ef818f18fa 0x1d9a2b3c9111062 0x1f043e385671922) (w 0x76438b87bd0f26 0xfbc3bf874d0e62 0x159e10085230f92 0x17644ad837309c9)) (q (w 0x77c2ff85c30ba6 0x112c3b381930b12 0x80c2498c9309f2 0x155c2ac87c70a4e) (w 0xadc1e383cb0782 0x2d5442f8323056a 0x76438b87bd0f26 0x18ac2f985790f76))) (q (q (w 0x1f2410085670caa 0x1dfc1f787310a46 0xdce0f985c48403 0xed402ec05d0d1d) (w 0x3ac36c43ef879e 0x1e9227cc2f915ae 0x21043e345239646 0x176e10087c30acf)) (q (w 0x68c2608a4b0449 0x19461c189e28bff 0xbb427b8525071d 0x1c5c3de8793071f) (w 0xd3c1ac452583b2 0xd661e087a507de 0x21c42728043110d 0x1e941ac873103be)))) (q (q (q (w 0x15e43dd874d0782 0x7643b385250f92 0x19bc4f4831e86b3 0xfbe32e86570bfa) (w 0x155c2b0889f063d 0xb941f785270aa2 0x13840eb874d10ba 0x137425481d909ee)) (q (w 0x14960eb8af087df 0x15c428893d0765 0xf041e787a50d1e 0x15e43dd874d04ea) (w 0x12941ac83ef0f92 0x24442ed84dd0952 0xd66100877f1062 0xbdc3dc84530325))) (q (q (w 0x158427c839305ea 0x133c26682750abe 0xe3c29387670aa2 0x1c5c3de879309ee) (w 0x14c4478438f83b2 0x112c22487b90aea 0x149c101849309ea 0xadc2ab85590f4a)) (q (w 0xf2c1e082e50506 0x1eec5aa8323064a 0x1d341c787c90af2 0x19b42ed84dd0952) (w 0xd642f9862b0caa 0x1c5c3de87930402 0x16409642018efe 0xd660f982308407)))))))) (q (q (q (q (q (q (q (w 0x159c2e3438f9286 0x14843e1874d0f82 0x1dfc10082430e62 0x1cc42908c288727) (w 0x1f043bf82010486 0x114e02a88b487df 0x1294267c3ad0e99 0x90c398823707de)) (q (w 0xe4c26e877f0402 0xf3c02e87a48403 0xa9a02ec2330782 0xcb4129824d1936) (w 0x1f040d787c700ba 0x8042c087bb0e9a 0xe4e2c0852280bb 0xbfc4af845f0db1))) (q (q (w 0x206c1c943ef85ca 0x282a1c9c2010ace 0x21743b344f989b6 0x88417281d703be) (w 0x149c2a885010ac2 0x195432585e109ee 0x1f0c31f89110cda 0x1cc43e3874d0726)) (q (w 0x8042bd87c900ba 0x181464285148a03 0x145633683c70796 0x9f44408c8f1661) (w 0x140411d85150326 0x244432a866d1106 0x1c5c3de87930c7e 0x17439885810f76)))) (q (q (q (w 0x1f0c27b87c70e9a 0x8042bd87c90726 0x157c64285ca8a03 0x24442f0866d0ba6) (w 0x13dc63881df0c96 0x217410689b28a47 0xcbc1968c45069e 0x131c50083270582)) (q (w 0x174e13a857b0d9a 0xebc2ec836f1735 0x2ff42e984c10bfe 0x1a3c291876704ea) (w 0xf3c26585510f4a 0x220c29383cb0782 0x1eec0ec87bd0f26 0x1d3402e87310b02))) (q (q (w 0x1f0c27b87c70f82 0x8042bd87c90726 0xfbc42e45238a02 0x31c4270876703ae) (w 0x195432b89110cde 0x13dc2c087bb03b2 0x64a1f7c57b0f92 0x244433685151102)) (q (w 0x145611d84f718e2 0x311442e820d155d 0x174c19382c1065e 0x174e13a857b0d9a) (w 0x13042edc0570769 0x1eec1e087a50ba6 0x1d9c13a8bfd0b02 0x8dc122868f0a2a))))) (q (q (q (q (w 0x14041f788830a46 0x1f1c1c987c309ee 0x174398874d0f82 0x16042bd87bb0f92) (w 0x1c5c3de87930402 0x14ac1c7405d83b2 0x80602e87c51426 0x105420c833b0865)) (q (w 0x27f422780df072a 0xe040eb87b90c86 0x13d427584ed06de 0x22842be87bb0f7a) (w 0x15dc3e487390be6 0x1743e2857f0efe 0xe3e12d8b8e8677 0x20dc337823f0ac1))) (q (q (w 0x1ce419d85f30bea 0x1f242bf877f05da 0x8fe02e87c50aee 0x1bec36c80e1146d) (w 0x56c0a381530d1e 0x1dfc2be87bb047e 0x8fe02e87c50afe 0x14b426281c10e65)) (q (w 0x6bc1588a668677 0x80625182008727 0xe5646a85530ac5 0x75c6178b2f0341) (w 0x14e4135827105a2 0x1f0411f874d0f7e 0x1ce43e385f3106e 0x1dfc5aa8a230ece)))) (q (q (q (w 0x1f242be87bb0afe 0x1743e285670aee 0x8fc29f8c8a847f 0x1f2439c85f50cde) (w 0x1dfc2be87bb16aa 0x159c51187670afe 0x1743e285770f86 0x14a41c08a0a847f)) (q (w 0x13b427987b906b6 0x29e40eb844f190a 0x18cc39882d10926 0x17cc2fd8201106e) (w 0x154c29c832104d6 0x1e4c29f85550a86 0x1f043e487170f7a 0x1dfc2be87bb16aa))) (q (q (w 0x288c3b387c70afe 0x1f142bb87c30ace 0x206a1f7c23f00ba 0x1f02280c7c30ace) (w 0x2f42100c7c70402 0x158c48e86750ab2 0x15841de864e8a47 0x282a2e9c5f50cde)) (q (w 0x32141ad8a130a52 0x115c2e981e714f2 0x1cc411c852308b6 0xfbc28087a50402) (w 0x1e4c3e18567047e 0x15dc3e487170f7a 0x15f43dd8b550f82 0x1743e2857f0efe)))))) (q (q (q (q (q (w 0x8fe1c189988403 0x8fc3d2838f1775 0x1ee43e0874d035e 0x1f242be87bb089e) (w 0x8fe02e87c50aee 0x190c16882b70e79 0x31f40ef808509f6 0x1d9c11f8731031e)) (q (w 0x76438b87bd0f26 0x17cc48888370402 0xc8c2fa866f072a 0x1f242bf877f16aa) (w 0x1f142be87bb0aee 0x1494222423f80ba 0x8fc13a80eb05c6 0x113c22f87b90db2))) (q (q (w 0x244433783950892 0x76419185f30bea 0x2d543a685770f92 0x15fc3bf857d0f76) (w 0x80402e87c50f8e 0x15542a98894847f 0x133c3e0438f8a46 0x13921cac23f046e)) (q (w 0x20dc48882d51452 0xef432887a487df 0x17cc0f38193190a 0x8e40ef868f07de) (w 0xe543988241047a 0x1c5c3de87930ece 0x112411f820103b2 0x2d541c7844f0f72)))) (q (q (q (w 0x15f43dd857f0efe 0x1743e285770f92 0xb8c016844483b3 0x1b640ec827501d6) (w 0x1124227845f0f72 0x1d342bb87c9071e 0x1dfc2be87bb16aa 0x1743e287c70afe)) (q (w 0xb941768c9681d7 0x1dfc3a687c701d6 0x1f142bb857f0f92 0x7bc61c405d80ba) (w 0xddc27740eb9306 0x19841ee41d98a12 0x239c31d42018a7a 0xd74300423f8cde))) (q (q (w 0xe5c1f4807b000e 0x47408d84930ac6 0x18cc33680fb01f2 0x17b441b85ad0b26) (w 0xbcc069845f05a6 0x3e630f842a80f7 0x161207dc45114d1 0x13d457c40d981b2)) (q (w 0x5f41984377898a 0xe5e4318222872b 0xfa622780dd047d 0x29e21f7cb4d0551) (w 0x22cc1f444cf990a 0xdc450443e981ba 0x82410984ee89f7 0x148e0ef82d08a03))))) (q (q (q (q (w 0x1d2292c0951049 0x7445034529807a 0x16b613886028acf 0x149a2e9c171021d) (w 0xa4c15345ff8aae 0x13c4354601851a 0x18ee1b889588c07 0xb5231fc1a9177d)) (q (w 0x190e0ef8871126e 0x193e227839b1901 0x195e1808305151d 0x89a331c1ef13e9) (w 0x16c2335c11f10c6 0x8cc0434675847e 0x1cc612089308e2f 0x158a39ec01f0221))) (q (q (w 0x11444647bd889e 0x144628884ee8f7f 0x1a7a3dfc2410f7d 0x16a2420c7b50786) (w 0x113c5c145a981aa 0x2f3437848878926 0x22d615c86aa912b 0x8ca486c04f023d)) (q (w 0x317a499c2550352 0x29e249bc3070606 0x11442d4493d81b6 0x256648187f48b53) (w 0x266612080491261 0x1f524cfc371136d 0x1a424dbc80b089e 0x1c324e4c6a1089e)))) (q (q (q (w 0x112408849f59756 0x1b9c06a87d493fb 0x282e07c8ab6940f 0x16e455b4a2388a2) (w 0x1e9c06b86d69453 0x292e0d68bbe946f 0x17b4191821f05a9 0x6b4366421f8bf6)) (q (w 0x2a562c8852694cf 0x2b2622583cb0c0d 0x1d2294c25f0a51 0xf40874ad7846e) (w 0x2be6007807095e3 0x1ba2580c03300f1 0xa440d04b2388be 0x2d56172821a8523))) (q (q (w 0x42a5c1c0dd0e89 0xc445784b9b807e 0x2eae01583a695e3 0x2ec6236808f0215) (w 0x2ffa39fc2c30e7d 0x32625dfc2bd04e2 0x2eac0874bcd877a 0x54c0ad867c9757)) (q (w 0x30a61e087749847 0x10f2645c44f1001 0x1eca646c3050602 0x311a647c7b109ee) (w 0x49a648c6d70602 0x54c36b412781c2 0x1c643ca883e9927 0x1e7c41f4c978f9a))))))) (q (q (q (q (q (q (w 0x6ca41fc7230fde 0x113c3e94c9b838a 0x37c2c54c9d900e 0x327e19e8a6a81bf) (w 0x272a651c13b0da5 0x114436949cb83be 0x16762ce88be994b 0x10aa653cb150f15)) (q (w 0x19245044ca988a2 0x8240d0464983be 0x32b6069811c9957 0x28a43124caf8276) (w 0x32a6654813b1453 0x1dcc3838c810d35 0x1b940278cae9963 0x32be3b987b10e0e))) (q (q (w 0x1b6c027813b1895 0x32ce3b487a70dfa 0x32d609d81450cf9 0x32ca0d8c1b117d1) (w 0x1b41d34cb7956e 0x1dd40ef88029973 0x1de4435870c9977 0x28a651489ce997b)) (q (w 0x1036050840d17fd 0x2af665a8abd0cfd 0x32fe3b2804f0de5 0x1a3256ec1df15b9) (w 0x682660c7b3048a 0x32dc3684cc38972 0x1f4a662cc4b196f 0x5143274cb19962)))) (q (q (q (w 0x1b0c0ac878a8c9f 0x51c0a086ae998f 0x51c0ac86a49993 0x50409d86a29997) (w 0x1a940a686c8999b 0x1fc40d04ccd999a 0x334620e86b2999f 0x251a669c8230782)) (q (w 0x180c3484cd582ee 0x180c3ea4cd78d0e 0x1f3c0d04cd98eea 0xf0c20e867a99b7) (w 0x19f266ec49319a2 0x315e62b86a302ae 0x337e54e820f03c1 0x32da670c41d0d8d))) (q (q (w 0x1ab265bc6f3197e 0x117c3db4ce3883a 0x113c5e94ce58dae 0xf3c4db4ce78926) (w 0x113c67049b79392 0x2ada673cce719ba 0x33a637587b7009e 0x334e2478cd30925)) (q (w 0x33ae0a281570d49 0x2ace36c8ab30f85 0x33b63d380490d21 0x1a4467682450449) (w 0x2acc3b34ced8faa 0x2fa2559c7b90f92 0x53436b4cef853e 0x5343734cf18d66))))) (q (q (q (q (w 0x323c2b24cf38d86 0xfec0484cf58f6e 0x209267bc109021e 0xaa267cc44f0736) (w 0x9741984cfb814e 0x202a67fc17719fb 0x34063db83c10afe 0x33e63b28cf90f4d)) (q (w 0x340e0d680a70559 0x157422788591391 0x319e2518c6690b3 0x1ca2682c2fd1405) (w 0x341e22284470a6a 0x27e443d82a5159d 0xf6c48184a317d2 0x46c4198cd29a13))) (q (q (w 0x20ce22080cf0892 0x2b2c04a83871a0e 0x1741ed8d0913e6 0x87405581410afe) (w 0x20ce41984469a0f 0x251c0bb83f30919 0x25f44a38071091e 0xdf401380211346)) (q (w 0x2542608833101e 0xaa4153853d0a76 0x13c594497d87b6 0x5ec2dc811f0236) (w 0x131c66983510c6e 0x318c25e8449054a 0x240c419802b1346 0x2a5c4fb4d0b87b6)))) (q (q (q (w 0xab424484110982 0xf6c4be8d0b012a 0xcfc1fa89f092fb 0x129460a89f71a17) (w 0x1741ed8d0d92fa 0x2ac0a0857f1a0e 0x2a5e54b842e9a0f 0x2b2a685cd0b10fd)) (q (w 0x342e685853b0542 0x343e43f83f91345 0x110410d83a1183d 0x318c61d802b003a) (w 0x14dc29d8c0d0542 0xc9c1ed89031a1e 0x341c15d805d065a 0x2cde2bf8b369a0f))) (q (q (w 0x6542518c3b17e1 0x2541c388329a1f 0x20ce1ed8d0f1596 0x15fc59b83db1a1a) (w 0x5040558d07057e 0xe0442889649a0f 0x27dc32988f09a1b 0xf6c6868a3d094a)) (q (w 0x341e683805d11e3 0x16e465b88251965 0x113c4d04cb78c6e 0x343666d88c1167e) (w 0x123c32c8cb719a5 0x335c1228cd8996f 0x331450b8cb299af 0x18dc31585b91142)))))) (q (q (q (q (q (w 0x123c32c8cb719a6 0x32ce66a8112942f 0x32cc24183a109e1 0xc34247803903da) (w 0x31041b88d0c89e3 0x221a662ccdb188e 0x339c4e487d916ea 0x18ac4ea488799ba)) (q (w 0x275624786590b5e 0x113c06e841d1379 0x50466d88c1167e 0x32f665e87d899ab) (w 0x251c12e81771365 0x26ce6598483067a 0x14e42038c9f14d9 0x12e425183d70552))) (q (q (w 0x68404884f0993f 0x284c25c8c9f04e2 0x13c61eb857f0946 0x20d65898835110d) (w 0x33463db8cd119f1 0xcc4186830b1989 0x5dc6688c6b046e 0xa9c04a81a3106a)) (q (w 0xe44d94c6b8552 0x9c466a8091061a 0xf5c24784f118d6 0x15fc1e88a17166e) (w 0x13c605581411a0e 0x20d4263803d155d 0x26ce1578095080e 0x10bc659833d0905)))) (q (q (q (w 0xa8c260840f0072 0x2442478b4d1366 0x33ba4d9c3d70576 0xc9c66a89b30a6a) (w 0x13c415d832f065a 0x2cdc05583d1142e 0x13c62bf81411a0e 0x2542518c6b196d)) (q (w 0x2fa24d9c2a90a7a 0x27e4251887b054a 0x31ae1868cfe955f 0xab4659c4c10821) (w 0x32dc6358834998b 0xd4454b4cd98afe 0x254208840b198a 0x26cc13881a119b2))) (q (q (w 0x26ce481857f091e 0x25458480771069 0xfd400c85190816 0x128c43f833f0686) (w 0x21fe4818b4d0a76 0x14645848077128d 0xd444d3842f0686 0xa8455784110816)) (q (w 0xcbc196832710fe 0x13c448189b30576 0x341c59b80ab091e 0x251a278c57f0282) (w 0x2ac50b8cd518d6 0x336228cc57f0282 0x240c56581a1012a 0x27cc138851907a2))))) (w 0x341c59b80ab043a 0x28cc4f10282 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(6,100063947530305),(46,214),(61,20771215915279992755492794126762762269),(66,2170381255323172849328379369218082),(67,1425454),(104,123615100291544634567647238),(108,117570471193471488694116358),(109,122407096840658888262115334),(111,122407096840672632358789126),(117,8375686603409345339544),(120,986391685037899935),(124,86744375574962615928217629),(125,12765583798204147130397),(145,1491103),(147,716158662683574417),(189,1026942225773822109),(199,13355929156955920621615),(201,14905419600110310195234),(210,11806479192865420779552),(211,161630893957126),(216,8855477611151536537768),(218,1035927981598785678),(234,70124486732194071539032209),(236,1085496716705767594),(237,13893189814),(240,1094504467595583690),(241,1342130966160048171),(243,1441220604597805088),(255,25942769225122153478127861994331950864809295323162),(256,1094498968896454834),(257,788217906391629969),(258,1026924631440031901),(259,126034501461787381667807244),(271,1059696320886729280101571313679),(278,833262149740863630),(287,1032515441575152628765896966170),(306,594269253716565678909459382412),(310,168228769128466),(316,114859759342597481028821024),(322,87971601817745),(323,117269494144196338226946082),(328,1103507265045233832),(375,102816284008621),(413,8892371099298955665582),(421,179225227747334),(428,129204428857486),(441,129206509232294),(443,111229920201692592277954608),(445,1139539913509396685),(455,4612122918173140287520),(457,1040432130981044275),(458,7121289990348714746001),(459,1292559484488859662),(460,1040450275608510665),(461,1292586425544015904),(466,1135039063398908045),(470,127005875372207),(477,18777373919134900260700001432492326940),(489,185823102918674),(495,133055739748507),(498,100062068219937),(500,8458542304514273450104985848602655),(503,9298253512116161364118),(511,9335146994218279608473),(513,119861331779735),(514,73752592532275843088703636),(518,534855084556336815274632355976),(532,1026944424662892697),(533,104576031414278396255133725),(542,810742502202261534),(553,96768768712849),(560,11806479219254303875113),(570,1139536065151606984),(579,1135030266232520860),(580,1094495120471548054),(591,3309667),(592,2900067),(594,15705358563),(595,133056142303399),(596,16242262243),(599,931039717146520359992090361896),(606,8966167083895043580058),(615,170157800778040553344717729201773397532706),(616,1675407238955171892),(620,1080992019110232231),(621,131957033337000),(632,23021360642958481003223957042878612918463677849625),(636,72544072590570981651185832),(637,104576031414278396255363103),(638,517282369375238866231122870084985850134562),(639,37783248851484801260388386),(640,129206173704365),(641,6125535304028468298201679662481442),(642,13429788193594314162220),(648,1058458625931321514),(649,1139544311555875029),(650,1393950400318465137780649390790041596313534498),(652,23021360608928084173655141222528849000083545645081),(653,1135039063399415980),(654,1135037413930541228),(655,1135039063399170220),(657,11585037196439035723823),(658,10552217703737335218207),(660,8892109854235006476430),(665,16443400371),(674,129204361674911),(675,1094495120404332701),(678,1094498417932353582),(679,138554908508340),(691,1040455771153162409),(696,1094503917570736158),(697,16443482301),(706,1751936541212688390),(707,14698537102),(708,14315123789751604543522),(709,1823994135250616326),(710,1842008533760098310),(711,15089887040847405711394),(712,3481969),(713,3514655),(714,3547451),(715,37782916774058281973399612),(716,3318029),(717,3186959),(718,10293733599277256081474),(721,3449113),(722,3514649),(723,3547417),(724,29319808829410534100279318),(725,3416349),(726,1139544311555612853),(727,3383583),(731,113810192195738),(732,3547423),(733,14499591230488700059682),(734,14647165183078376472610),(735,14794739135668052885538),(736,3187043),(737,3186983),(738,113811198918822),(739,1080990919330029743),(742,6936696433977169445009),(743,262473513392659557448776220706),(745,66497856761726133561598092),(746,972895730301067417),(747,1445681871819456550),(749,13893157009),(750,3481903),(752,3547439),(753,3689583029963033214994),(755,8966185102140568354862),(756,2744635),(759,309519165923766777377276010522),(760,13023964301730452537376),(766,3547457),(767,1657386792527536176),(768,103916131229862),(769,86441553765684210439553055),(770,14942313105852063088706),(771,15052993570294320398402),(773,11585118278274758623261),(774,3383631),(776,3481935),(778,3514715),(780,102266997989527),(782,13356005721448725102666),(783,2842911),(785,120410617757883),(787,1044962122311065775),(788,309519165923766794971811274812),(793,3514721),(794,11806208973589243494429),(796,1085496717980950733),(797,109411771653779054783848495),(799,73146875104243433854066857),(801,32340979549718945017839630),(802,2974017),(803,2973999),(804,264948790484262715057731133471),(807,309514329630174494103362068497),(808,14698537105),(809,133605831188693),(811,851283146125410461),(812,1135030266030686301),(813,32342381650910976496189482),(816,133605831123122),(817,103366643802269),(818,3449209),(819,23879015370781403396653070),(820,4612172457219889520669),(821,14206428078128464511811598),(823,3416445),(824,123617277192009961460531234),(826,710651031360953757292124667930),(828,73450582312183786861117594),(833,1058452027854921882),(870,1094477526137757862),(887,123159664853081),(903,133597307232307),(907,96768164479022),(916,9298240006267967611082),(919,14430101705),(920,19647258389718843613388814),(921,8560329705972183711912),(922,1089973376687325334),(923,11806479192865622130720),(924,11806479192865622065184),(925,113810192195726),(926,8117414163180929892500),(927,65288746528717261354746001),(990,14020088509750865256508),(991,19647258389713345988182033),(1031,1094495120471548102),(1032,8264925050529462878257),(1033,8855301942176215605295),(1034,6863017556719449718934),(1035,2629919),(1036,1445673074652561430),(1037,15772434639),(1038,126458870825049),(1039,105565532897453),(1040,1292568831210160160),(1041,1080987066072694873),(1042,10551947470165694996502),(1043,113813010899089),(1044,1292568830941724704),(1045,8264979067335235330075),(1046,1094503917638443206),(1047,1026940026482163865),(1048,3383599),(1049,2810224689357112450107045802756553639628898335),(1050,343040851497758723477770765057758400339990),(1051,3383611),(1052,131956831551585),(1053,1080950781651984414),(1054,96218677297307),(1055,594245071879327059109264850984),(1056,133054732566625),(1057,100615380738099),(1058,127008023109834),(1059,8855477612254001168582),(1060,1094495670428688586),(1061,127008023109830),(1062,1695942),(1063,15503909071),(1064,1695899),(1065,1058448728514674830),(1066,37783211944482009621430304),(1067,1094477526137757846),(1068,8855419019272578146397),(1069,711652310518538270),(1070,1094478076094898346),(1071,11806425149669892284448),(1072,8855419025868775497821),(1073,2482463),(1074,8855139778499468304443),(1075,792347517355601883927392223264),(1076,8670739917045080899614),(1077,10551947470165694996494),(1078,86441775180659589822799886),(1079,131952738099312),(1080,11142315338119512449038),(1081,1008911880251637793),(1082,1013397337400287374),(1083,129207851761754),(1084,968374535870169230),(1085,1094498968695120022),(1086,11806479192865622130736),(1088,1711436585125765173),(1089,1657386792527454249),(1090,1364608281359892494),(1091,871585958027251676400140951584),(1092,1445688469694529562),(1093,1080990916444282979),(1094,19647258394216945615552526),(1095,129207784669403),(1096,1013428124329910414),(1097,968361891486449817),(1098,927841589400035343),(1099,131955221250145),(1100,123709554950237),(1101,1134994526869356590),(1102,127008761258150),(1103,3121473),(1104,3383643),(1105,2892123),(1106,2842939),(1107,3416379),(1108,2580767),(1109,86322065391674),(1110,3121499),(1111,1139531116141191322),(1112,19647258430254539801411598),(1113,1414228693312036890),(1114,100065759207481),(1115,1040432131183337622),(1116,1139536064883155144),(1117,15100985468),(1118,117659825176744),(1119,14315123807345938333762),(1120,1135006073687965820),(1121,123709622239385),(1122,96218006151322),(1123,133606032556210),(1124,16309330098),(1125,8080642292014457741454),(1126,103366643826843),(1127,12617998514),(1128,102816283836559),(1129,102816283885727),(1130,29319845722916825407553568),(1131,87420771614766),(1132,1058448728581857446),(1133,96217939001494),(1134,102816082550934),(1135,1062978718233223343),(1136,1094504467595583658),(1137,19647258394225192422604814),(1138,1040432131049119886),(1139,3416411),(1140,1094503917571162290),(1141,127008023109774),(1142,2744607),(1143,1026937277166190734),(1144,1135040711458742479),(1145,1044962120432017583),(1146,1040432130981970062),(1147,1134992872366907451),(1148,1035913680564756539),(1149,1035930179346112573),(1150,1013430876867133593),(1151,19647110820264355939139598),(1152,116560246309013),(1153,16309330130),(1154,102816149790879),(1155,113812004274351),(1156,14508844000472858901004302),(1157,1035930179481075739),(1158,10551893420373096783894),(1159,129206173802669),(1160,3383659),(1161,94905289007684416478355482),(1162,11806208971939372072977),(1163,19647110820272602746191886),(1164,792727553399988360),(1165,968361341596418201),(1166,37783211921949166198521888),(1167,3121515),(1168,131955757809761),(1169,436899745752383513),(1170,102816753819802),(1171,19647258443769736931311642),(1172,87971601793169),(1173,247607957051759260403119570950),(1174,2170465435547780508135207559380998),(1175,11142315338119445266446),(1176,19647258394225192691040270),(1177,824254950418817166),(1178,1058466323049865370),(1179,9335061411529963667552),(1180,1418669620776599584),(1181,990912328639144095),(1182,136128068075627420567365118791552516448262),(1183,15772434587),(1184,129207314800782),(1185,15772434575),(1186,1080987069696835662),(1187,131955220938849),(1188,1058448728581857422),(1189,1080947483117101080),(1190,869281596010905617),(1191,3481963),(1192,32644945066126123295170586),(1193,103915594293390),(1194,96218677321870),(1195,96218408771726),(1196,1876178),(1197,3416427),(1198,309517654212968340240143417392),(1199,14020088508102268911676),(1200,1013428127551529110),(1201,1080969468987310097),(1202,1094495120404332698),(1203,8486326530506415726742),(1204,1040449725315760270),(1205,8412728729038447386839),(1206,1058469622188753101),(1207,7084252354570109820987),(1208,1026942225639637192),(1209,113813010899103),(1210,864770300876283968),(1211,118211594494102),(1212,1080969473349509184),(1213,8855301946026721869968),(1214,103678991268378166322772931350024205930316853639926165134182187039),(1215,1026944424662982860),(1216,100616455241779),(1217,105565532823704),(1218,1026942225236975816),(1219,1026944424931451080),(1220,1013431422864801934),(1221,8929264583050610270409),(1222,1035928531555958934),(1223,1094477526070509718),(1224,1094477526070542490),(1225,869297544030929050),(1226,123705729695889),(1227,119311374598343),(1228,23878683284360327426474001),(1229,1094498968963555482),(1230,120410617782426),(1231,104576695564622343550132250),(1232,27808651491856696322809878),(1233,14765744338),(1234,11806479192865420607517),(1235,109412682498185),(1236,109413823348873),(1237,76171366576262230496919726),(1238,32342381650910976496230442),(1239,134702725243050),(1240,10551803340134145040406),(1242,1040449725517127830),(1243,9298239996916614832221),(1244,1013413832088191132),(1245,1562802403186245664),(1246,29319845736440270149648410),(1247,1418684466264162330),(1248,716156463458951310),(1249,8892398125847945208020),(1250,1657386792527601705),(1251,1099011914909311159),(1252,9298140877039728304144),(1253,94904624852840169098043423),(1254,29319845722916825340444701),(1255,104576695564619044209549341),(1256,1094503914618151066),(1257,1085494518957400233),(1258,86749725698233280082739225),(1259,720662261774008456),(1260,126455716888743),(1261,138554908508349),(1262,60147454136610015368790030),(1263,113810125045910),(1264,8855301948225745174700),(1265,13893189777),(1266,1292568831210225696),(1267,37782510927659966457446429),(1268,1711436585125773369),(1269,111611168940186),(1270,1013430876934185105),(1271,544757696257672149703024877708),(1272,8486475169637500305608),(1273,8486331036855090659496),(1274,9298140884736309698590),(1275,1135040711928479954),(1276,76171292811814382176207058),(1277,66498742218954119836795020),(1278,6936682921528617173085),(1279,824256049930616982),(1280,869295345343209638),(1281,8966176069101918019757),(1282,1094478076094898330),(1283,8855419025868774957083),(1284,12765561280205473407007),(1285,264946977058585738679398146062),(1286,73450729886136926427529384),(1287,69521536631065378811396296),(1288,133606502392039),(1289,15839617250),(1290,1040450275608510671),(1291,23021327174145999985354244610604197159515120205855),(1292,76171292834334579537576138),(1293,10551893412126692425745),(1294,1445681871819456526),(1295,118761685827607),(1296,133603280773303),(1297,264948488215860256965866528782),(1298,120960977617099),(1299,1878069771875745852),(1300,309517351944682983435171766286),(1301,12765709898993713274909),(1302,129206509478086),(1303,12765628834750780817487),(1304,972895731106177177),(1305,1139536064882999453),(1306,11806353092076122865689),(1307,8043708243427744768027),(1308,1044962122311327951),(1309,8966203116541158547657),(1310,127008291610831),(1311,8412701696994047139994),(1312,129208120172751),(1313,8265136760399987286172),(1314,8296297843674519892463142905856032),(1315,3689605547961170067474),(1316,8486331036854822174870),(1317,73148535320217816925634729),(1318,1026942225639629000),(1319,15975290227836303171606),(1320,15772278926),(1321,15772278929),(1322,127008023109837),(1323,133605830336563),(1324,8929206034605851328662),(1325,8855477612254001307846),(1326,100067437764751),(1327,517282369375238866231122870084985850126370),(1328,1562782060006162458),(1329,8966104026902922125513),(1330,972895731106570441),(1331,8966158054153451397289),(1332,12765561280206010277917),(1333,73451099037217024275710150),(1334,1103513866007642316),(1335,113261912653921),(1336,87971601817742),(1337,1026944424931295389),(1338,29319808829428677921341469),(1339,11806208973589042167833),(1340,122105197422654854925770786),(1341,8892389100502855794830),(1342,13893165238),(1343,1695926),(1344,103366643802266),(1345,113261912399969),(1346,851283146058317978),(1347,123707272585233),(1348,102816485294234),(1349,1013428126947156118),(1350,113261912653937),(1351,100067639132328),(1352,131956429209679),(1353,131953609941071),(1354,1914091971288039472),(1356,819742553490071641),(1357,139100435521615),(1358,1094503917571096746),(1359,1094503917571219669),(1360,14020088505352482938909),(1361,119861331804371),(1362,1044962122311000233),(1363,29319845736440270149992480),(1364,1094478076094881962),(1365,7342524800849396482188),(1366,869298644146520221),(1368,1040428282691272873),(1369,777502515631912663149721124911),(1370,106115288629401),(1371,10551947455322220896270),(1372,626467483757186866425871523994),(1373,139098825031710),(1374,711654512695975969),(1375,19647258443765338347929626),(1376,19647221500734295821754394),(1377,9298023808193931870364),(1378,9298023808193931911324),(1379,1094498968359354550),(1380,1010193227901060132631034298434),(1381,1035946125889749142),(1382,1080987065535692879),(1383,1094498968963571890),(1384,8966135553749580988598),(1385,2028404386888390116774549011972102),(1386,1040432681274695830),(1387,720655664502898737),(1388,1040455772025569454),(1389,11806208973588706598929),(1390,32340979549720044529565710),(1391,32644945066125572801159182),(1392,1040450824424702118),(1393,1040455773166624934),(1394,120407261962382),(1395,8523422700980582056135),(1396,8523413693780991590574),(1397,8929260061856581927062),(1398,129206173646957),(1399,15369691343),(1400,76472675437228434505547921),(1401,1044962121573064870),(1402,76171182131347190535766170),(1403,76171182131347188388020378),(1404,6235720156976579199116),(1405,1040450275608436886),(1406,57124143269719434202447886),(1407,118210788769881),(1408,792721505884709000),(1409,121509928083598),(1410,1040450824827379878),(1411,100615380688935),(1412,71335035919336430667890831),(1413,129207784546474),(1414,927843787484307514),(1415,927847083938684992),(1416,1080987069697228864),(1417,927828394320977935),(1418,1008911877231206464),(1419,1008919575893254240),(1420,1080969470195392576),(1421,67706930240854047609593887),(1422,1008893185533534238),(1423,1080987069696950302),(1424,125907906732129),(1425,1089956880120029277),(1426,131956429406390),(1427,131956832206927),(1428,7600896314770914394139),(1429,8855274911783164182555),(1430,12987070831177165439005),(1431,1085496717980573866),(1432,1135040711928217778),(1433,927828392241012766),(1434,117661569523809),(1435,117661570179169),(1436,7600923336362504347663),(1437,133052987965608),(1438,1026926829993599151),(1439,837768498281513018),(1440,96768768688283),(1441,837748702038319162),(1442,927843785403801658),(1443,846779546095444138),(1444,465521978694990563564387024926),(1445,864790096045736000),(1446,1135040711928258738),(1447,1008911874949382161),(1448,1008919579114733632),(1449,864770299802542144),(1450,8707655931444491026493),(1451,1094503917571063974),(1452,1094503917638443174),(1453,927847086019059776),(1454,102816753819818),(1455,139101106733120),(1456,101716571013289),(1457,121510666354899),(1458,1008919578712080442),(1459,1139539913509134509),(1460,842269349196808334),(1461,1080949682140356636),(1462,1135026963334570077),(1463,1080983763846643791),(1464,1080983771161567322),(1465,702645111263797276),(1466,981868288160776281),(1467,8264979100320718872634),(1468,3689794699695275442210),(1469,1080977173152276544),(1470,131956429406352),(1471,125909114691663),(1472,927825093706129432),(1473,837769592356200475),(1474,133057014268001),(1475,103366643679391),(1476,1094495120403939471),(1477,927825093705531409),(1478,1080987069696835680),(1479,117657408643151),(1480,1135028616763613340),(1481,123707943944256),(1482,8633787863964255625246),(1483,7969961829223346978968),(1484,102816149790865),(1485,66498483964537087903039633),(1486,9298212923638247186507),(1487,120960977551517),(1488,12416573609),(1489,8892141388778314014750),(1490,711647912471945246),(1491,12765628834750780792858),(1492,990912328639144093),(1493,71334740847996841953042572),(1494,1094503917571219657),(1495,8523233530552564129959),(1496,66196547657538609962229900),(1497,1139544311555645621),(1498,1085497268071956649),(1499,968374536943952026),(1500,72544072590563283458965672),(1501,11812593830),(1502,1080950778497720350),(1503,1094492919233421465),(1504,129208119705630),(1505,15771877406),(1506,968376736504078478),(1507,9298167934925336166493),(1508,534855083523247076908274466960),(1509,869294795721678993),(1510,123315045737123898500702274),(1511,73450914556265487358607560),(1512,1932097572630626336),(1513,1135020365459718241),(1514,8412584594056745943208),(1515,1022423230701822124),(1516,37782916841612276182507549),(1517,15772459234),(1518,851281496925184150),(1519,8486475169637231820950),(1520,13023964328121953124412),(1521,1695915),(1522,7084252339176946802713),(1523,11812593819),(1524,1080990919329906854),(1525,106113476067358),(1526,824246703410593945),(1527,1013406134097330321),(1528,9298240006267967209642),(1529,12765628834200420999194),(1530,13355924648408021327914),(1531,1085473068614680593),(1532,37783211917454912755327005),(1533,1026926830597660840),(1534,106115422920882),(1535,968375087236792473),(1536,9298253512116429856951),(1537,623995230677273731467394228391),(1538,623995230677291748065262600361),(1539,8412728729038313152669),(1540,73450729886136926427553966),(1541,133054732566641),(1542,124806650757288),(1543,8412557571359201657000),(1544,702640714290946076),(1545,111613048217770),(1546,1099011914909573335),(1547,123615100178952994213257234),(1548,1098993769745989662),(1549,129207314825403),(1550,1085463728873414798),(1551,8412710711340798935190),(1552,102816283967549),(1553,702640713217089569),(1554,7932924197298468274200),(1555,1135036313881682090),(1556,1080966171660509242),(1557,1040432681274720431),(1558,69823878640316744065187990),(1559,8523413693231168676009),(1560,869298644481982494),(1561,1040437628540108969),(1562,127004197077022),(1563,8523364137141049614495),(1564,8375664084311025746090),(1565,133605361377451),(1566,123705259687960),(1567,810742502202212376),(1568,1053941280395296874),(1569,9298253486827058331816),(1570,623995229164649726271867469996),(1571,927840490828922958),(1572,981870484633411611),(1573,86446239585456102966550542),(1574,38884340828257813667862648739894386702),(1575,8265123242997524987979),(1576,264946977058585753522872246294),(1577,96768768655403),(1578,1053944579600277547),(1579,702645114417979425),(1580,711654509138894875),(1581,1008885483583037465),(1582,225322920576877649162462814222),(1583,1008905284121591904),(1584,264946673646399610962649014289),(1585,8966144560948835467414),(1586,11806425149670160719904),(1587,9298253517067184988343),(1588,8265069139324829949967),(1589,869295894763380881),(1590,41875225666782005104206695762565955729),(1591,19647110815760756311769105),(1592,109412398870107956040917039),(1593,1035914785914888225),(1594,56826413437437686773571754),(1595,1094480824873967789),(1596,1099011913835569335),(1597,27808651491857247890653210),(1598,264939118081437491310331551778),(1599,1067448230181216398),(1600,86441553675605619815735313),(1601,824246703410585745),(1602,122408351372412926619615298),(1603,1441205211435073561),(1604,9298240006267967332527),(1605,1135033556444880987),(1606,6973711525362110013470),(1607,8855491110951476633678),(1608,62266653421680964301078556),(1609,7600761173241754034209),(1610,134702725243035),(1611,539769061058762446553242501160),(1612,123315045737123898500644930),(1613,126455515504777),(1614,9298212975316300472413),(1615,40380168737126307576891648547046744242),(1616,134702725243058),(1617,7084252339176946802719),(1618,7084252339178893434944),(1619,1080987068756779072),(1620,32342344752912628957028366),(1621,1026919682966642856),(1622,10551803340134145040398),(1623,5801348564849305909820899254345775),(1624,5801348568476083368658189708288032),(1625,8523418197380820164758),(1626,702640713216827423),(1627,23021327174145999985354244610604197140272660078614),(1628,71334740848004539675189385),(1629,8855491099955487432747),(1630,708177872841491411418101317646),(1631,7600896314764337471503),(1632,8855364976073895190575),(1633,130304208896168),(1634,69823841872943679930818710),(1635,8855301930079440609313),(1636,864774697848676383),(1637,711652310518341665),(1638,711654513232846881),(1639,1080962878159519856),(1640,41875103942605962905058186869334073366),(1641,106394327491067840591265824),(1642,41875103893086548683103082900248322073),(1643,47524769167413696349268834398075355167),(1645,981883686357368922),(1647,1094503917571096749),(1648,1134990677303369817),(1649,837753100084912186),(1650,9298086840441269624910),(1652,5801393130689613225708247631265823),(1653,711652310518079505),(1654,747788327321254800621033611302),(1655,72544072590555037188907176),(1656,7600761203479598972961),(1657,8855139800492855271457),(1658,940910601039015841510602686524),(1659,56826155070416369027842188),(1661,7896035226496384876696),(1662,7121289990348513476753),(1664,1135020368748052577),(1665,69823362117971330620178584),(1666,8966176071850697089197),(1667,343045005599003542267403869094542378786841),(1668,5111768931523533828692627145810088),(1669,623995230529843910560347267255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa40118c7f0435 0x2444a3803d18da 0xf441eb8a1719aa 0x341c59b80ab091e) (w 0xcbc15d857f0282 0x342c28c8327065a 0x13c659b84f10a32 0x202c3ea83e90ee9)) (q (w 0x16c417288a70782 0x13c0bb811f0662 0x20d46688cb704c2 0x6b415680950afe) (w 0x5dc5804519857e 0x7142bf8cb710ff 0x26ce41a82611402 0xb4c3bc844f1155))) (q (q (w 0xfdc4f84a97819e 0x42c048833f07ae 0xcc19882e5152e 0x334c65b844902ee) (w 0x18ac4d9826b0afe 0x47c2d885af114e 0x20d46688261009e 0x146415f8197012a)) (q (w 0x89466b8cc0906b 0x221c31b85e10b72 0x15fc50b887f1626 0x68c0e281c107a2) (w 0xafc41a82ad1596 0x2cdc27885198a32 0x13c668381410156 0x1a6a41ac9b70925)))) (q (q (q (w 0x11434886871396 0x18dc2dc8595023e 0x3743ec487f906a 0x107443f48878ef2) (w 0x242c08d487f8282 0x213c41c49b393aa 0x26de2bf84f100ba 0x1ca4eac3530bb5)) (q (w 0x240c0d0825d006a 0x15c2ed8407134e 0x26dc4ea89f304e2 0x13c402e80ab043a) (w 0x269e52d840e8bb7 0x26d41a98aef0a6a 0xab42bf81b3142f 0x87402e85db0552))) (q (q (w 0x5044d945db89e2 0x1f5412286909367 0xb5c08c80dd0446 0x20d208cc5e10b2a) (w 0x77c08c4245883a 0x18dc2dc8cb10ee2 0xfbc135887f048a 0x4662528d070282)) (q (w 0x68466a83d11205 0x26a41b4840e848b 0x196424948358032 0xfe43158111083a) (w 0xd1c29d85af07fa 0x10c1a68407023e 0x123c528884d10a2 0x13bc10c80950282))))) (q (q (q (q (w 0x12941c281ed0a22 0x2d3462284b5109e 0xff619382bb0542 0x26a61f784a31319) (w 0x18dc2dc8c4b0ee1 0x44c02186590926 0x307c1fb8a510826 0x14d410c83470816)) (q (w 0x144427984ef069a 0x123c1c281ed109a 0x9140ce89a9142e 0x10bc20743f78282) (w 0x4644da835307ae 0x2ac24783f70e5e 0xc9c197857f0576 0x13c42ed805d07fa))) (q (q (w 0x1ba1fbc21d1a0e 0x91441a8057006a 0xcb41fe83f70156 0x176c15d805d065e) (w 0x26da122c4f11a0e 0x28021fbc4f114a6 0x21fa1fec1971806 0x144604a826b13aa)) (q (w 0x26cc0bb803300e9 0x21fc13080570a22 0x1742788d07012a 0xfdc1fe826b0afe) (w 0x15c4774511848a 0x1cbc252811910f6 0xfdc1fe8511142e 0x9140cc857f00ba)))) (q (q (q (w 0xaec622411989e2 0xfde5288946848b 0xcac00e802300de 0x302446789d1038a) (w 0x9143668c6713e6 0x13c613a857f1a0a 0x2ff45988c771819 0xafc602451184ea)) (q (w 0x13c42edcbfd0a22 0x46610e811904ea 0x13c622f80d30bdd 0x20d624983c119c9) (w 0x21fe1a98aef134d 0x23be3bc81df100d 0x1ed24d3c84f128d 0x275440489a98782))) (q (q (w 0x28f44c549a7934e 0xd4c5778a5b108e 0x4644d387fe908f 0x292a08cc05d0afe) (w 0x13c51149a7832e 0x26de1378bfc9367 0x1a0e3418c0d15ed 0x13cc2538a591989)) (q (w 0x7d434180f30056 0x129e15482ad04de 0x124a341c4b70985 0x103a500c45f17c2) (w 0x7d42794a2386a6 0x29660278adc9497 0x13c65f80dd0f4d 0x1f4254bc11f0236)))))) (q (q (q (q (q (w 0x10ba2d4c6e30b52 0x2abe205841106c2 0x17b250fc351143d 0x2ddc3b44b3797a2) (w 0x4662bd811896ef 0x46437c857f1779 0x2f866778b4c97a3 0x257c2af82f109fd)) (q (w 0x16443378c711106 0x18ac318862d1222 0x1bea316c4f70926 0x1c1c31689f5147a) (w 0x1c3438086ed0ae2 0x107438587050e12 0x1bb64ea86fa8c63 0x15fc3188ceb0cfe))) (q (q (w 0x2ac08c86f317a2 0x18c62bd81190e0a 0x1c2c13a8c31119d 0x300208cc1190c62) (w 0x29a318ca03094a 0x9c4154853d193e 0x1c062518c3f1426 0x1a8c5e8c26b00f5)) (q (w 0x1c040cd8c6b1662 0x1aec25183cf0cf6 0x1b1c35686b10d4e 0x25f2380c57f0d86) (w 0x9c467d88f191e2 0x113c63586b7187e 0x13c4316867b0d46 0x1aec38086c1079e)))) (q (q (q (w 0x1b0c36386ad0d4e 0x1462380c1190afe 0x128c6818ae31066 0x23c435a4519835a) (w 0x1b04316844f0d6e 0x1a9c35d87010a32 0x1ab4363857f0d86 0x27545c045198232)) (q (w 0x4642bf86c30d6a 0x14640a2867b0d6b 0x2efc27c45198232 0x147c0d0881b067a) (w 0xe5227cc4b90946 0x337c1c2894704ba 0x128c50984f9042e 0xf3c34b43958afe))) (q (q (w 0x17234bcccf0342 0x28402e4701977e 0x3a4631805c9067 0x202c3ba864f0faa) (w 0x43a327c833079e 0x18b4224885901d2 0x1a1c34a86810d3a 0xe4327869b0d42)) (q (w 0x6742bf8173061a 0x1fbc03d86e68073 0x1dd4327c79f0e46 0xaa413583cf1016) (w 0x13c434e46819066 0x1a6c33e86a10d0e 0x1c0434b80390d02 0xe628c83950afe))))) (q (q (q (q (w 0x3054222838306a9 0x112422787cf01d2 0x12dc38e84c30c5a 0x6841a084bb0956) (w 0x333c59f88c11882 0x130e2bf8701181a 0x31040d084f10dc1 0x1c046678b3f1182)) (q (w 0x14641ca857f0986 0x16542918cae8987 0x193c41a86370b72 0x1745ff89d504d6) (w 0xb9463583950afe 0x5f4261825d0662 0x1b42316c5190072 0x18b43ba87731402))) (q (q (w 0xb9463583950afe 0x5f4261825d0662 0x20d2316c5190072 0x1742f689d50c66) (w 0x1bac0ef80d305aa 0x18b43bc88071016 0x31ac12e833105ca 0xe5401c817d0986)) (q (w 0xcc201cc5190afe 0x284c27c82170426 0x251a261c57f0946 0x2845ff84f9942e) (w 0x333a316c57f00ba 0x18ea327c57f0e02 0x89c66d85d912b6 0x77c27b804f182a)))) (q (q (q (w 0x310462381a30976 0x275415681a1181a 0x193c02e80a1177e 0x1d9a327c4c318d6) (w 0x31ac3278b3f177e 0x23045df87c88c9f 0x2962327cc6b0c9e 0xab413586d70346)) (q (w 0x1740508bff13aa 0x68412e833105ca 0x1b9436886e10e02 0x4ec261862d0c9e) (w 0xe628c80390266 0x18b6251881b185d 0xab218ac3150661 0x146401c81ad1066))) (q (q (w 0x1b4406a87688073 0x1ddc5e886e88a33 0x2ffc3d087250fe6 0xf7c662464f8f8e) (w 0xdfc08481130e52 0x31c061882f00da 0x2ffc3fa8b3b051e 0x2e1463587c70142)) (q (w 0x5cc2bf89a70662 0x30346618a1287bf 0xc36185830d0d03 0xe436289a707be) (w 0x193c40643df8232 0x193c09d86e88c9f 0xf7c08c80390d8a 0x28443f89a887bf))))))) (q (q (q (q (q (q (w 0xf7c25487c71012 0x46401c857f0d8a 0xf7e0508bc88073 0xf043598a410ddd) (w 0xe408c848f0d86 0x284156464f8afe 0x130c316c1ad0c5a 0x31c046827a8987)) (q (w 0x1a5602e80a117fe 0x1c0620981730986 0xe56327862d0729 0x9ec00b828f0191) (w 0x2845ff840f06a2 0x193c209805d04f7 0xa3e1ca89a70072 0x102c06383f11201))) (q (q (w 0x1f1c316c0a117fe 0x1c041ca828f02fa 0xa3e01c84130c9e 0xd440b980170819) (w 0x103c1eb81ad07be 0x2484050840b055a 0x1ad41cac4131296 0xf7e08c857f0072)) (q (w 0xdc41d585e91395 0x311c1a48cdb009e 0x12241358c41167e 0x2ffc5df89d5081e) (w 0x31ac209805d0142 0x1034419873e881b 0x1d9a206c17d0826 0x1f1436c87c909e2)))) (q (q (q (w 0x10342f4c62d0f86 0x4641ca83df02fa 0xa3c2bf80390826 0x252c13d8920872b) (w 0x1a5213dc9a70826 0x5f42f4817d0826 0xa3c1ca827b0d8a 0x46401c84130afe)) (q (w 0x1f040508a488073 0xa3e2bf883884f7 0x82461343958072 0x99e186833104ce) (w 0xc3601c81190d7d 0xf7e4f982710d01 0x103600782611601 0x874635817d07be))) (q (q (w 0x87401c827a87bf 0x98418a427b861a 0x9ec18ac197032a 0xc340be803907be) (w 0x9ee01c87ff072a 0x27cc13887e90341 0xa3c635840d043a 0xa3e186803902e6)) (q (w 0x1c743cc807b0dc1 0x68459f88c10956 0x13c4371430d84d6 0x1ff43b888010ff6) (w 0x9ec01c828f0afe 0x9ec01c87fe84f7 0xab40d681a08073 0x1be213dc0a1177e))))) (q (q (q (q (w 0x1c2441d83c10dda 0xe438280390afe 0x220428a85028073 0x178432a866d1106) (w 0x13dc638864b1222 0x127425186c103be 0x1ac435386bb17c2 0xafc15d8c3f03ee)) (q (w 0x15fc36186ad0d8e 0x1afc08c80390582 0x1b1408c80390582 0x15ec08c80390582) (w 0x7de1e087ae8073 0xa3e4d888250db5 0xe43628a670a21 0xe5608c86bf0232))) (q (q (w 0xe5415f85110071 0x176a1cac1190d8a 0x103613a83df98ce 0x30b40f480e71325) (w 0xb043e387f50142 0x6b40e684c48957 0x1f5c4d987b489e3 0x12a440280f310fe)) (q (w 0x6b40f484a71326 0x1ba405082ad185a 0x10342bf87c70fea 0x97403a44a78582) (w 0x103425584a684bb 0x88a253c3950072 0x2ffc3e04503910a 0xcc2288c2c104ea)))) (q (q (q (w 0x1ffa0b9c2ff02e6 0x129c01c83950a22 0x144617e8cfc894f 0x32d400e802300dd) (w 0x12940e2817313a2 0x10345988a0d1812 0xb0413a86cd136e 0x12ac37441738266)) (q (w 0x129c10e81730276 0x5cc3ff8039072a 0xe410e8395094e 0x253433f41738af6) (w 0x26dc21e439582e6 0x1444618833104c2 0x1a941ca82c102fa 0xe608c803902e6))) (q (q (w 0x196455986ef166d 0x1841d94119891e 0x257c3ea41738706 0x129e1da8946872b) (w 0x182a255c0e10b6d 0x14465ba80fb114a 0x251a28ac0e10255 0x38409685b780c2)) (q (w 0x58601c857f02c2 0x21e40d0802b19bd 0x6b450989430972 0x28c15482ad04e2) (w 0xe402e85db8946 0x2b2c0308a508bd3 0x29a4348464f8146 0x22841e786870cfa)))))) (q (q (q (q (q (w 0xf6c32c84930c56 0x1f043fe864f07a2 0x58462b8039091e 0x144232ac57f0bd2) (w 0xaa424483d104d6 0x338c37780a30c9e 0x19542098ce116e6 0x58401c848f0bd2)) (q (w 0x4640b989468a23 0x17a62bf8c570072 0x17a405184f90551 0x15fc28881610072) (w 0x2e120b0c57f1072 0xa120b0c1610afe 0x16c39d44f982d6 0x46467983c119e2))) (q (q (w 0xa94077820080b7 0x2fa4029812f025a 0x2b9208cc4a30bb6 0x31fc28d451180a6) (w 0x4bc051805a8bb7 0xc5408c80530a22 0x58401c816b09f2 0x28c3e0405b8afe)) (q (w 0x16c0d982ad0233 0x5ac10e84f9062a 0x4ba02dc03902c2 0x1f1c0d9c0530146) (w 0x58401c816b00b6 0x4ac011812e80b7 0x16c0b3809d02c3 0x128c5f0405b8072)))) (q (q (q (w 0xc5603088ea82cf 0xf6c077890318c5 0x16e197805a89f3 0x1742f4c0a302c1) (w 0xe9202dc05b0072 0x87440942198432 0x12f625b84bc874b 0x2cf2229c24f08a5)) (q (w 0x57c142464f8fd2 0x19561378678850b 0x13fa33cc29317b9 0x50c3df44ff8316) (w 0x1a560a18c6e8d03 0x1ea0c6c18d18f9 0x65c602407b8276 0x1ad625185368d4f))) (q (q (w 0x257227fc4b309fd 0x54c4f346bb85da 0x1c06076812a8ddb 0x283407689d107f9) (w 0x8743e38275081a 0x9121fec05b0072 0xff43e3827518ee 0x16dc43c43fd80b6)) (q (w 0x4945e2440d82d6 0x15fc02d8039081a 0x28c02d870107fa 0x68201cc03907fa) (w 0x15ec01c405b841e 0x83e2c087bb024b 0x1f8a1fec0d70dd5 0x2de2206c1250b02))))) (q (q (q (q (w 0x31c44418881095a 0x2e2c33d473b89ee 0x1f0e1e287a48f7f 0x1c6e38d873b0fbd) (w 0x2fc239dc7c30d1d 0x35c3e847c3842e 0x6a446c48138dc6 0x20d60d78be89067)) (q (w 0x9d425289b71661 0x25b44bf89f09077 0x65c31f485987b6 0x1f8418a8b168c7f) (w 0x21220b7c16f02d6 0x2544224865906de 0xbcc06984f70bde 0x1b743b586ff0fbe))) (q (q (w 0x221606982d29103 0x22043f048a585e6 0x28f43e548818fca 0x23663ef8b1718c2) (w 0x1f8a1ccc399068d 0x109431648f1928e 0x1d0c09287e49203 0x24862dc85248e87)) (q (w 0xf6c4d1865313ed 0x172400081a69297 0x60c485bb0bc6 0x425684b1031d) (w 0x89c0fe82810372 0x77c43889cb05aa 0x229c4ad85dd0003 0x62606e85b10b6a)))) (q (q (q (w 0x1daa0dcc26b1395 0x228c5d34281968a 0x16ee06b8ba68963 0x172602781890c05) (w 0x1f72206c40d010d 0xcf42f388a3824a 0x274401584ef0a3e 0x15ec41d8d0503ea)) (q (w 0xf7c20685810afe 0xf7e2bd840d04ea 0x179e2c088a3010d 0x2a820b7c57f02dd) (w 0x16c4509866f09ea 0x180a41dc095051e 0x9ac3d488a51152 0x20ee41d82a910fe))) (q (q (w 0x128c4a587cb0cb2 0x1dac2bf88810dba 0xcbc099857b0e86 0x10342f3816f0dfe) (w 0x21c0928581041e 0x23643f0487f87be 0xdda451c6930ed6 0x16d40d18a130b22)) (q (w 0xdde04a811f1212 0x177c3e585931901 0x68c0d682251a12 0x228c2518377055a) (w 0x5dc3498811008a 0xcbc0b786ff10fe 0x1f84107857b0266 0x21c092876b0afe)))))))) (q (q (q (q (q (q (q (w 0x179c206858107be 0x196409a883a82df 0x130c4a586b90f96 0x1dac44086dd0946) (w 0x5bc2f486ff0e86 0x83c2bf85e7081a 0x21c09285810af6 0x316c451432f87be)) (q (w 0x1ea241dc7e11022 0x47c3e5804f147a 0x1664018487f904a 0x8ec103863d0722) (w 0x138c38d84a105e2 0x256c337859118e2 0x77c27b85b10b6a 0x27543d440318fbe))) (q (q (w 0x2b7a103c121009e 0x25941b7802715ae 0x33c08b80dd0f96 0xcc018887f040e) (w 0x28435c883b00ce 0x3dc3b58087012a 0xc63f087df09ee 0x9c40d08c6b162d)) (q (w 0xab415481ad142e 0xc63ed87e10062 0x204462d804506ed 0x2aac53540678d26) (w 0x19c635851f067a 0x15ec4a18a130432 0x128c3ed857f0fc2 0x19e09285810d72)))) (q (q (q (w 0x9c40d08c6b04cd 0x19c15682a9035a 0xcbc01884a30986 0x17a437f87db0e86) (w 0x15fc2f3840d02de 0x4942c0857b041e 0x33da018c3df010e 0xb0415d80750046)) (q (w 0x1ae4440883b007a 0xafc5ea8167064e 0x1bfc018832d0582 0x10342f3816f0bd2) (w 0x21c092820f0fb6 0x16042bf857b07be 0x19e0f281a08063 0x233c17d82fd1885))) (q (q (w 0x15ec13a86cd0352 0xc9c3188244822f 0x1ffc2bd8275022e 0x9bc59e41178062) (w 0x59e0d782a7075a 0xc9c5eb81e518e9 0x171c25a8167065a 0x45e018857f022e)) (q (w 0xa9c203822b094d 0x193c13882a90a7a 0xc412c84a50f82 0x1a5a0b3c7ff0afe) (w 0x94c12c824d04e2 0xa9c11583f682df 0x9643ff816702de 0x8c20b3c0310afe))))) (q (q (q (q (w 0x18c1d9816f805a 0xc40b38207928e 0xc3421e420f8afe 0x29a115c27108a6) (w 0x6a411582a902fa 0x83c0bb816b1776 0x59c19881330ffe 0x8ee2bd8031022e)) (q (w 0x16e43b8828f0e09 0x101c1db8cd30c6e 0xb42528b6d0a7a 0x15411881f31876) (w 0x8ac15480950476 0x5ac0be8bbb0352 0x4cc3ff820f02ee 0x15fc2bd81670662))) (q (q (w 0x2eea08bc1170062 0x2d045c441678352 0x1d20bbcc3b0462 0x8ae02a8231003e) (w 0x8aa11dc05506b1 0xc408b83290656 0x45e2c087dd041e 0x9642c0837311e1)) (q (w 0x12d459e82710952 0x6bc2e382a7075a 0x45e08b857f0062 0xa7c1228453040d) (w 0xc42bf857b1776 0xeb43ff8117065a 0x1f7408b832d0062 0x45c19683ad0b02)))) (q (q (q (w 0x332c37a40318062 0x55c34441179992 0x1d840ac86ac82af 0x83e32a8b30840f) (w 0x8ae13a89d1094a 0x91613a8967131d 0x4ba129c0530b6d 0x99e099809d00be)) (q (w 0x2702147c0330ba5 0xbb43bb429f80b2 0xb060748a3e857f 0x160a14fc29f128d) (w 0x1b32186c48f0062 0x8c0d081a9045a 0x21741718303060e 0x232a116c27503de))) (q (q (w 0x5c42e6432780ae 0xcae01887868653 0x46409880531071 0x1c1415c8694865b) (w 0x27f2197c6bf0d32 0xc24019808b8116 0x18cc2d480ad0926 0x17dc2fd83270b46)) (q (w 0xae41e0885f0f5e 0x29c19786bf0e0a 0x9143ff4359812a 0x21c1968359048b) (w 0x1c121acc32b061a 0x25412243738b52 0x3b407380f306e6 0x22bc1a3435986b2)))))) (q (q (q (q (q (w 0x20741ac4373869a 0xc245c34359891e 0x54c0ac81170d46 0xc3401883590266) (w 0x75c57e432b8656 0x1f021acc2e305be 0x91419583778142 0x3b407386c88657)) (q (w 0xede2eb83228723 0x217a195c32b0ff9 0x1f4415c8825102e 0xf7e3b887050d7e) (w 0xf7c197832703ed 0xc408c80a70f0e 0xddc04a832b010e 0x18dc2fe885e8233))) (q (q (w 0x4c61298130864f 0x25c249858d1591 0x18cc1e38253883a 0xae404c885f0bf6) (w 0x1f9c35f87050fa2 0x21c1ef871f0f36 0x445198af0865f 0xcc1bbc07104ca)) (q (w 0x1fa441c805702e2 0x1b8c1e087af07bf 0xfde043824314ea 0x1fec30a821f0c85) (w 0xf7c529843511f6 0x1ebc3b884911072 0x17420583d10782 0x1f4406e83f70826)))) (q (q (q (w 0x90c19787710e0a 0x4c404380310f0e 0x4c6186832b0232 0x112423988fb11a9) (w 0x11141c181f687bf 0x7da1fbc24307be 0x102c20783d506e6 0x1fa41fb841300ba)) (q (w 0xc408c81310f0e 0x4661958087061a 0x4c6019805706ed 0x1bd409d86d3161e) (w 0xf3c3448929022e 0x19ea1bbc1330f0a 0x2cca1fbcbed1252 0x21cc36487030262))) (q (q (w 0x51c0ac83f7022e 0x123c1bb815302b6 0x55c35741318266 0x4cc5f6892902af) (w 0xc4098811886ef 0x102c02e4119861a 0x1aba1fbc4130263 0x4bc369809d029a)) (q (w 0x536011813301c2 0x32e2206cca30de9 0x99451983470426 0xec41a6807500e2) (w 0xf0441c87af02e2 0xcbc3e087ff07fe 0x1f4453a86e301c2 0x8c00e802b0486))))) (q (q (q (q (w 0x4643c387710fd2 0xcac18680870062 0x1f041ed87fe84cb 0x90c13283df0882) (w 0xcac08c87870056 0x99618680870062 0x305416b89bf0fa1 0x2bac0ef826b0a66)) (q (w 0x294c25287fb131a 0x124420587af07a2 0x17405083c11072 0x1dc41328413103a) (w 0x4640678087091e 0x27435142658656 0xcae38282d781c2 0x4cc195812f0e09))) (q (q (w 0x9940ac814702a6 0x46401180310f0e 0x28433d41198ffa 0xb8c13a87fe84cb) (w 0xb94045432b83de 0xcc19080ad0926 0xae42d185f30c56 0x1afc2d985af1072)) (q (w 0x25405085a90236 0xf840558aae8117 0x186c2cf83d30136 0x1c041858d0006) (w 0xf442dc882510d6 0x123c24989bd0c6e 0x29dc522408381ba 0x16bc1e585f30c0e)))) (q (q (q (w 0x13442ad432f8236 0x17f433284cd14ee 0x18dc317865f117e 0x25c04c82530b0a) (w 0x94e06e82b9065e 0x2bc4038800f0341 0x20e402a803302e2 0x1b8c12986bf177e)) (q (w 0x112422684510896 0x1f4406e808b0106 0x1c7c3ff87c10aba 0x22e3f487e70f36) (w 0x11cc35f88fb1245 0x318c22180a10892 0x1622129c7e907b6 0xb9c00380510b36))) (q (q (w 0xf041258249048e 0xc94190882510d6 0x10d431285fd0b72 0xf44248805181ba) (w 0x156440e80a107ee 0x1f9c12987d10116 0x1ffc3b887050e3e 0x123c01887870f82)) (q (w 0xc34196832b043a 0x21443d7408b8232 0x422045c08b0782 0x32943c0425382e2) (w 0x54c0a386c8861b 0x51c37c432b881a 0x11cc221432d8efa 0x1e1c0a38704865f))))))) (q (q (q (q (q (q (w 0xc409988c50763 0x1a8a1efc08b0232 0x534070815302b2 0x2fcc3be426784ce) (w 0xec21ffc7890f02 0x46404583df04ce 0x8dc5dd41198062 0xf7e008807084cf)) (q (w 0x1ff2206c2eb1245 0x15dc40641198232 0x129e2bb88008923 0x4643ff85770455) (w 0x250c61382308987 0x12942bb820e899b 0x83e13a82e303e2 0x113c268c2ed071d))) (q (q (w 0x1dc43c384a70a67 0x130c253c1190062 0x20c49086368987 0x95c0b3455b8926) (w 0x13360f984cc82cf 0x8ba2ccc5770231 0x1f422cdc2570352 0x79c26744c38986)) (q (w 0x110c1ed87c0899f 0x2002261c4c30ffe 0x1dc42d4c78709a2 0x130c224822b0b6f) (w 0x4642bb87ff0062 0x173611b8b408987 0xa44d785771661 0x130c08c8275138e)))) (q (q (q (w 0x1f422e9c4a50ffe 0x1f42253c5d3094e 0x252a2dbc5b71916 0x129c08c87c10aee) (w 0x2832253c7ff094a 0x243c18b819716ba 0xac01480e7119e 0x16da2e9c2750aee)) (q (w 0xac01484ef0a0e 0x130c3ff84a70ba6 0x29ea2e9c0310232 0x175e01580230052) (w 0x129c08c84c30ba6 0xfcc4a089f08ba7 0xf6c220848d067e 0x13bc28385090f82))) (q (q (w 0xac011802901d2 0x129c08c84c3091e 0x19ea220c5d30ffe 0x24a4246c15b02b2) (w 0x4ac0998377013a 0x56416b43778266 0x8c0a6812f02a6 0xddc1d8414d8266)) (q (w 0x53216bc4410062 0xec4220414d8062 0x110416b814d0062 0xb5e3298482829b) (w 0x308c36981510d11 0x1c0c0a3878482a3 0xc8442182d286ef 0x148a220c5fb0bda))))) (q (q (q (q (w 0x15e438644a784d6 0x8d40e480668987 0x7bc17140678466 0x174e3418a5a8a0f) (w 0x23422f3c9eb0889 0x186e5e2827501da 0x18be0eb8c210ac1 0x211c42283810951)) (q (w 0x27dc4c287288703 0x2a343ad46318ca6 0x193e0a7867a8c87 0x17be3e985ef0ed1) (w 0x19560a581550cf9 0x257a327c64f0d45 0x2b9c407465f85f2 0x1dd432f87788d07))) (q (q (w 0x6d234bc6d10ee6 0x1fc41a3471b83de 0x204607689948e87 0x31406582950125) (w 0x207647a80868127 0x1d6a327c6550c9d 0x8dc11880870486 0x1edc5d387d89073)) (q (w 0xff43ec483b900e 0xe561ca87d287fb 0x19bc473883b086a 0x185c0de85be9087) (w 0x1ce413c81f90966 0xc842b183e307a6 0xf8e27b8bd887a7 0x1e043c4877d0f1e)))) (q (q (q (w 0x1c22259c78b0da6 0x1be438386c907c6 0x2241e943e38dfa 0xb5442182d3030e) (w 0x17cc33788a711ee 0x312c1e9c5b10b5e 0x19f22dfc3e31892 0x10d230bc1430272)) (q (w 0x209430f887f81ba 0x92c15c86ba9103 0x1ecc346877d0d66 0x297c40146bb991e) (w 0x17cc39087eb0f12 0x16bc19b83710cde 0x209444089a10b62 0x1a24176895e9147))) (q (q (w 0x19b450d869b0d3a 0x21fc31288a10b72 0x228c04a840b07a2 0xbb449148a381ba) (w 0x22be0518bde914b 0x1a92465cbd30fc9 0x229637f86f5114a 0x1e22196c32d0f51)) (q (w 0x1e02468c7df028e 0x56c34648d9828e 0x178a478c7a90efa 0x6f4123827f0102) (w 0x1ce4190882505a6 0x19dc2fe85b90b2a 0x1df406e82ed19ea 0x1be43d587b30f4e)))))) (q (q (q (q (q (w 0x2824456895e91f7 0x1f7c62786ff05da 0x243e3c187e10f96 0x248604a86150881) (w 0x1c1a46cc8d90df9 0x22845d3492991a2 0x1ce436785f301ae 0x18540eb84411072)) (q (w 0x282463d8043012a 0x316417685bf18a2 0x16fe1b884b307c6 0x20e61b88c5918f5) (w 0x250637e81390db5 0x1b4c35781350de9 0x252e09f86a2826b 0xdc406b82f318f5))) (q (q (w 0x23c614288f0929b 0x25763c082ed0729 0x23ee3db832d11f5 0x13ee3ea84fb0e11) (w 0x56c04f81270d0d 0x1daa103c761040e 0x194c24549678782 0x25b650884a30742)) (q (w 0x20e24bec1df1299 0x9ac33a483983be 0x13c09c8c4d0c06 0x316441c87070dca) (w 0xbb44cc467585da 0x12d45ed483983be 0x22ce459823e931b 0x264e19e833f0905)))) (q (q (q (w 0x5744d0c09f0a29 0xbb449186b3134f 0x121c22487a90efa 0x1c3c21949a98afa) (w 0xdc40ef852309ca 0x139648888a1106e 0x17cc27285330fbd 0x48a272c2ed0e72)) (q (w 0x48a291c0fd176e 0x15f424385230bd2 0xa1429986928a47 0x148c04384e50482) (w 0x26a42be84870892 0x13941c787ca89cb 0x1396176857d0892 0x123435c81550d25))) (q (q (w 0xa1409989a1091b 0x13962be848709ca 0x1abc0ae80e117d9 0x102c1e88aa7083a) (w 0xdc43c187470146 0x6cc3a345238f02 0x148c0998b4f0d12 0x11244d484e50f12)) (q (w 0xd5a272c57d090e 0xfb424183a11422 0x264c051840b081e 0x15fc272857d0246) (w 0x121c14288ca86af 0x1ea21abc3570afa 0x187c5d344e5871e 0x21aa387ca1b0a47))))) (q (q (q (q (w 0x189430a85b9043e 0x1f2a10fc0dd10fe 0xe8416b48cb91b2 0x22ca16bca110946) (w 0x22ce2f985f5106e 0x2e9a4d0c5330dfd 0x1f7c3a88c511242 0x13941c7892181ba)) (q (w 0x10f24d0c2ed1342 0x18441d580430a52 0xf441a484330c42 0x2efc205840f0e7e) (w 0x22941b886f10142 0x21cc09984870e0e 0x229622489a1065a 0x21c4d4c25b0759))) (q (q (w 0x1d440ef87dd1367 0x3740a3837118f6 0x21cc19688a511a2 0x229622482ed1342) (w 0xf0c30189b30d11 0x13c04348d18f06 0x6841a484530756 0x2845df840f0e7e)) (q (w 0x23440998873022e 0x16e430887470f0e 0xdc45d386250c42 0x1e0c37a878901ba) (w 0x112445287850efa 0x374530887e8e7f 0x1e1c1768705114b 0xe841ce84ef03ae)))) (q (q (q (w 0x27c41e883ed0906 0x264c224873f05ae 0x134239fc57d06ae 0x1cfc3e5878111b2) (w 0x15fc1ab857d0892 0x1d7c47285b68e7f 0x180c021808704b6 0x20ec31285b9197a)) (q (w 0x51c1e186a1059a 0x1c343ec80dd0f1e 0x234622487e50f6e 0x2344472c2d71001) (w 0x15fc39f83570afa 0x1df41768cf486af 0x5a40b686ba8e7f 0x1aee37c874b0bd2))) (q (q (w 0x190c468c4970bd1 0xe6648183988c87 0x2b9a321c3570c85 0x240c204847708f6) (w 0x18a433483d10d9e 0xbb43ac837109ee 0x268622487470eb6 0x190c4d9c16d0bd1)) (q (w 0xd5c22486bb1342 0x18a41e883988c87 0x1c1c23b847b05da 0x190c1f187090dea) (w 0xf8e1ab84490d76 0x178c1fc827d0a9d 0x9ac04483d10a76 0xb54169887f03ba))))))))) (q (q (q (q (q (q (q (q (w 0x17f42ca88a108c2 0x1cfc17686770cda 0x1eac3d987b10efa 0x1a6a044c0dd0892) (w 0x185c1e98a1b0b7e 0x9920eec0dd022a 0x228c2078143027e 0x12d41a3835b06a2)) (q (w 0x158c135853f0a72 0x22842ca866d05a6 0xe641e8887f0c4a 0x11240ee847708f6) (w 0x77617680dd06ae 0x7c4798bbf1555 0x95447a84db181a 0x125c5dd845300aa))) (q (q (w 0x19d404385c7035e 0x2072132c4491722 0x2540908043009e 0x12d45398351081e) (w 0x158c135853f0a72 0x16c42ca866d05a6 0x210c31288a103ae 0xe641e8887f114a)) (q (w 0x774132847708f6 0x4541ab844905da 0x6dc41a41dd81ba 0xbc424e84ff010e) (w 0x18a426f863b0abe 0x22841e8894f0cda 0x13dc5d383990c42 0x1e2423b847b06e2)))) (q (q (q (w 0x26840ee84b30f16 0x11241f180dd0112 0x2e44457408986ae 0x7740b1851483bb) (w 0x295c2b141dd8146 0xbb43c3426585a6 0x22842ca866d04ca 0x1c1406e887f0c4a)) (q (w 0xf443ab81dd04cb 0x224252865313ee 0x6bc15540898892 0x9ac04382b1012a) (w 0x17bc09c89a51362 0xb3462486db05a6 0xae439b42ab85da 0x103c05086b7027e))) (q (q (w 0x1bf41558a7306a2 0x16543a787d111a2 0x257433b85fd0b72 0x2243e787d50f02) (w 0x1d2a044c3570892 0x23ec27281330bd2 0x14cc5c642ab85da 0x2a442f4813302be)) (q (w 0x2ef40a3838e85e3 0xbb415582f1121e 0xaae5888449090e 0xaac178cb710f95) (w 0x1604044c3570112 0xf4e018874a8557 0xaac1e980311521 0x1f2a044c08906ae))))) (q (q (q (q (w 0xf8e2c082ab8782 0x114e1e8836f0b2d 0x4e45fc85550e6d 0x7743128bc30bfa) (w 0x1b8c3c383d114d2 0x2e444b689f10eae 0x114a230c0890892 0x27e4229ca1909ea)) (q (w 0x1e2c3fe82ed1422 0xe62259c4490fe2 0x114e2248a1108a6 0x2540508c731049) (w 0x228421a83d10816 0x13f433b866d0b72 0x37438f879b0fce 0x2f0c06e88b30f0e))) (q (q (w 0x1fa453981dd06b6 0x12cc22484530eae 0x224230847708f6 0xa9459841dd86ae) (w 0x147c44e840f0336 0x114e50884a306a2 0x1e143a3878714e6 0x118423d81dd05da)) (q (w 0x1a620eec3570112 0x56c09983b10366 0x1d5c3ee87870b6e 0x2240ee82d7059a) (w 0x67c25a8b3083bb 0x12ce2c081dc88c3 0x12cc16b80310ead 0x33b20eec08903ba)))) (q (q (q (w 0x9c043821300e6 0x20b433b836b0bc2 0x68c0d785650a3e 0x13d41d0821906a2) (w 0x28443188729113a 0xbb443b874f0fa2 0x1e9a10cc7cf0892 0x22410c878107c6)) (q (w 0x2260ee83570faa 0x2e9a0eec05f14e1 0xfa210cc95f115a 0x14e21b5c5b1114e) (w 0x189424e85950372 0x3741b88ba70c92 0xf8e5ca87088373 0x226c04a81210e19))) (q (q (w 0x6bc47a82af0086 0xb4c043826b0ebe 0x16e42ca81d711de 0x20ec1b8862518f6) (w 0x25b41fe88f7100e 0x1edc3ec82cd0892 0x4fc44041218112 0x28405186c70e1a)) (q (w 0xf44207875f012a 0x11ec539839906a2 0x1fe4224812108ee 0x1f92090c0890fb2) (w 0x1edc09083e98782 0xd5c044880b0f1e 0xfa42c080891002 0x2243db83571016)))))) (q (q (q (q (q (w 0x48609c894a8113 0xe3a1abc4950111 0xbb43d489a7065a 0x14d415743e98efa) (w 0xe3c49086fe87fb 0xf943a844b385da 0x6bc12d8c5289bf 0x6e41b8808718f6)) (q (w 0x13f637f87df01ba 0x9ac0d18add010d 0x3045ff82ad15aa 0x2e8c03a80790086) (w 0x153c27e81470e0e 0x21cc26f80a1177e 0x160c17684b30266 0x96c0608b1a8967))) (q (q (w 0x18ac043849315aa 0x153c45086890372 0x2845df8a090786 0x1e2437a874706e2) (w 0x160c20984b30f06 0x121c22483e9134e 0x10bc16b84830746 0x2241ab899307e6)) (q (w 0x269c46c838e8183 0x3043c087cb05da 0x264c2438449085e 0x3061ab808907e6) (w 0x14520dccb6f0f95 0x129413243a382ba 0xf4420187d10746 0x99621784a513ee)))) (q (q (q (w 0x5742778025025d 0x5761f9842f013e 0x5743ee83b10b51 0x9941ce83a10892) (w 0x120c4c984870892 0x3041ab808907e6 0x57651787068183 0x28c43c80fd025d)) (q (w 0xe8e018875084cb 0x3021d8c3d30181 0xc41d88a930afe 0x3061ab80c10746) (w 0x200a1d8c4f70c75 0xdc430e43d389f6 0x51c4dd8a0887d3 0x100c4d3870c8807))) (q (q (w 0x1e3c3db880706e2 0x10bc47287d90fca 0x264c24384130892 0xd5c060808907e6) (w 0x30468087e48113 0xb52044c08906ae 0x52c15c81df1272 0x1b5c35987b105d6)) (q (w 0x2b1a060c77d146e 0x1be21abc40b0146 0x1a32201c7a71102 0x12ce3be86f90286) (w 0x3ea27dc5790111 0xb541e885ed0c2a 0x30417581df1462 0x1df451b86d70f62))))) (q (q (q (q (w 0x1d62060c7a90f4e 0x22843a786cf0b76 0x1d1c0a986ce81f7 0x12dc39944fd8ea2) (w 0x27722d4c4b50332 0x9941b8840f0086 0x11243ab87fb0146 0x15dc04445b78fa2)) (q (w 0x2edc01488f48b77 0x30404388d70e96 0x6bc1fe85c68183 0x1b74175844087fb) (w 0x18543158cd30f06 0x21e406784351142 0x17a41e8818300a6 0x60e54880a30816))) (q (q (w 0x16fe06b82eb18f5 0x1f7c36e8c4f03be 0x59465389470bc7 0x2a441fe80870bd2) (w 0x3040c18a31013e 0x1b72060c0c10372 0x17a427e41658782 0x30606081838266)) (q (w 0x121419e88af0ead 0x112406084a50a26 0x3062dd84fb0112 0xd4420780a30e95) (w 0x1d0a0dcc7ad1466 0x103c1a88a3316fe 0x120423f8a910146 0x3042dd84fb0372)))) (q (q (q (w 0x16dc3d741b98112 0x12941ab83d10182 0x142060c2cd0372 0xf44041821f0ab2) (w 0x1d2c35980a10816 0xcb43d982eb1246 0x1c543be86d70df2 0x1463d487ab0f22)) (q (w 0x1b7437f82eb1241 0x103436040838f06 0x18ac4508ba70dca 0x156419041b999a6) (w 0x17f41e086e705d6 0xf4421a89bd0c4a 0x2c640dc80a10816 0x20e62c8a910106))) (q (q (w 0x1e0c36e81390dfd 0x20c02841b98656 0x11242dd82f10372 0x3142028c0c109f6) (w 0x1f7c37f8a33143e 0x20e22487db0f52 0x1eb42018a1f1465 0x21fc0ae421f8892)) (q (w 0x28457d874282bb 0x22843158cd30782 0x20c10f8a9102ba 0x120423f839907a2) (w 0x1eba041c4490112 0x20e041815d964e 0x4fc1a885d50d71 0x1d443c186ff1466))))))) (q (q (q (q (q (q (w 0x51c3a3421f8fb6 0x103c050832b8de2 0xddc08b8a3306a2 0x51c3ee421f843e) (w 0x87c1abc7050f0e 0x30427d80890106 0x16ec17885bb00a2 0x284220405189f6)) (q (w 0x2e9c49186150d4a 0x1bd438386f105d6 0x8ca041cc590d92 0x15ac50840c184b6) (w 0xe842898484843f 0x290a1feca110946 0xf045af4403867a 0x16643ab440d8efa))) (q (q (w 0x15e43ee447f843e 0x144044821f090b 0x146044805108fe 0x55e24681570f05) (w 0x2b6210fc1df1359 0x13ee251847f86a2 0xf4a2b5cc5905a5 0xf4e31588a10782)) (q (w 0x146044857b00a1 0x1df22ccc5e30f05 0x3ec31545b79926 0x3ee27e874b0926) (w 0x8bc2fe8237063d 0x6bc31281d70562 0x1f745d38c7b15aa 0x35c17580870142)))) (q (q (q (w 0x16643a8842f189e 0x1f7c3d487830dba 0x12541f984490806 0x18cc22044fd80a2) (w 0x1b5c2db82eb0926 0xa7a2ccc77d146e 0x1c842ad429f8142 0x18ac19b88a1174e)) (q (w 0x316424989bd0106 0x2842cc829f0372 0x19f2041c41301f6 0x33c06b887900a6) (w 0x29d214fcba70786 0x1e2437288030486 0x18ac450829e8ab7 0x21943c5429f8926))) (q (q (w 0x2fb406783c118f6 0x77c1b8829f0266 0x31642588492853f 0x21c2ad829f0372) (w 0x3ec05085990106 0x16ec209844909fa 0x12541f98403085e 0x7dc3fe408380a2)) (q (w 0x20c1fe815c81f7 0x14404484950b76 0x28456a808a8107 0x17f419082b10e9e) (w 0x124c1218637010e 0x1f540a982eb139a 0x20c3c087cb0db6 0x112424a8403085e))))) (q (q (q (q (w 0x16ec02883f30826 0x9940298b168107 0x1bfc09f85c882bb 0x1f74479808702ba) (w 0x1ae43d487df0ea2 0x5745d687dc82bb 0x28cc417836706c2 0x1443ed87830fc2)) (q (w 0x20c240847d0b76 0xc9c043415d8112 0x56415c88f30926 0x1df43d986b30f5e) (w 0x9940298946853f 0x332c1e9849284cb 0xa7c58c844904ca 0x10bc1b38361112e))) (q (q (w 0x9961f984130892 0x240c3f484010ba5 0x144132882f096a 0x20c240847d0b76) (w 0x3ea132c15d0112 0x3ee1f9842f175a 0x20bc25c8a110fd1 0x1440ae826501f6)) (q (w 0x20c240847d0b76 0x20c23e82f10112 0x2242bd80890b76 0x271c13a89aa80a3) (w 0x2262be84868107 0x24444fb849d07d1 0x18a433683d101f7 0x1d843ba82f90d2e)))) (q (q (q (w 0x1d943b987790da2 0x1d6c32f86ce82bb 0x17d4337875f0eb2 0x9963a388b50642) (w 0xae44d2823f0be9 0x1b9c3618709140e 0xf8c0278358853f 0x8fc67a8565019e)) (q (w 0x90c19185f50cde 0x3e4674429f853e 0x1edc37588070e1a 0x1bd406a821881f3) (w 0x1df43c587890da6 0x19ea07cc0f9053e 0xa7e0a5814f1022 0x1a8c1c889950ca9))) (q (q (w 0x1b2214fc115053e 0x1d1a193c6a50296 0x4841934367853e 0xb945c34121826a) (w 0x1d7a09ac5e904ca 0x994193c6cf05f2 0x26e2132c4490e8e 0x233c0d782ef0c02)) (q (w 0xbbc07c854c85df 0x99413a88cf05ca 0x2240ae8b91026a 0x121c24b844900a2) (w 0x271c64a8b3081f3 0x129413282750456 0x144044815d01f2 0x6cc1b340f98892)))))) (q (q (q (q (q (w 0x1abc36981490d12 0x125c07c8121053e 0x144044815d090e 0x27c38040f98892) (w 0x121a0b4c16904cb 0x8643ad429f892e 0xbbe3a5875f0eb2 0x1bc417780d50d9d)) (q (w 0x1124177c747064e 0x103c26083ee864f 0xc9c13a80a1055e 0xc9e2438169084a) (w 0x12943ab8c010c59 0x3e4212829f064e 0x121c044805102ba 0x4e437840f98892))) (q (q (w 0x197a0aec7470d9e 0x1d843ba83e9123e 0x1d943b987790da2 0x4d609a8b96864f) (w 0x4d609a816905dd 0x4d40ae8a3106cd 0x12741938c79053e 0xfb41fc8653083e)) (q (w 0x144224808901f2 0xfb450740f9890e 0x25b40288770826b 0x7d4277415d81f2) (w 0xe841ce815d02d3 0x121c4b681350916 0x140a07cc0f91722 0x8dc1d6413583ae)))) (q (q (q (w 0x31942a683230e9e 0x19dc2fe84871722 0x1f6436d82f9072a 0x5763ea84490f02) (w 0x52c37e82650d6d 0x5743e842658272 0x1da4044829f04ca 0x3e43c086db00a2)) (q (w 0x2244b687d08113 0x10ac386408981f2 0x3e63db86eb100e 0x22624385810111) (w 0x48a0aec89f18c9 0x10ba132cb650c36 0x99214fc99307e6 0x2242be805102be))) (q (q (w 0xbbe3318b6484cb 0x96c33183ad0e89 0x15f4081805105de 0x26406d43278112) (w 0xc9454b811d14f2 0x124c31b85fd0b72 0xe3c67182b905ea 0x1bcc65f876b0d5a)) (q (w 0x1c4c3b687630ec2 0x25408f86f086cf 0x14d42ef840b0b26 0x21c11b833b0446) (w 0x14745da81a08677 0x9d42d4833b03d2 0xb8416f81d704e6 0x4cc0288b1316ca))))) (q (q (q (q (w 0x2242be80fd0206 0xa1a19dc265010e 0x17f4336832504f2 0x128431288a10b82) (w 0x26b4219818b095a 0xf4445a875906e2 0x9d45cb87470e96 0xd9c17082df03ae)) (q (w 0x144224833b02e2 0x15f407e81030266 0xc9c13280870112 0x1da4502874e8317) (w 0x3f408180510316 0x144177418b8112 0x15f414f81710206 0x1d4213cc18b0112))) (q (q (w 0xb7e2ef86330926 0x75c11182410d09 0x28145a882df05c2 0x21c209844916ca) (w 0x5c413c80871626 0x4cc028818b053e 0x2242be80fd0206 0x28143af418b84ca)) (q (w 0x40c07e818b0ef2 0x1d1207ec08900a2 0x1dac1e186871352 0x62e02887650afa) (w 0x1d42132c0e31189 0xa7e2be827994de 0x1b3405080eb1801 0x3ae13a81af055e)))) (q (q (q (w 0x2eea14fc18b053e 0xe3c62f42df8356 0x112416f88c11696 0x198c182830105ca) (w 0x62c2be829f04b6 0xddc62f429f8112 0xc0418282df0342 0xa7c439825b0cc6)) (q (w 0x15f407e818b04ca 0x15f45b2418b8112 0x1d7c1c78750853f 0x2e1c30d82e516a2) (w 0xd64067870e85bf 0x1bfc13c824104ea 0x1ea43ef87830d26 0x33c09a42ef9626))) (q (q (w 0x904172835910ba 0x2c4c37c868d09ca 0x148c34d413584ea 0xe3a193c3c3023a) (w 0x33c502833b85ca 0x2c4c09a8ba5064e 0xbbc13c8b5b17a6 0xa7c2be82df010e)) (q (w 0x62c07e80510892 0x9e60d98744826b 0x2cfa14fc5230239 0x9ea12fc25f04c6) (w 0x2efc3b78b3f0586 0xe84584852884f7 0xf408483fb0906 0x2efc12f827b032a)))))))) (q (q (q (q (q (q (w 0x1d1414f80cf0ede 0x32fc1b3838f05ca 0x3f422482790de6 0x1dcc0c58087026a) (w 0x1dac3b087790eca 0x62e02880890afa 0x102c20783d113b9 0x15f4006875084bf)) (q (w 0x9e6209825e801b 0x363af800d0e8d 0x1a9c13181cf00dd 0xc1417181a1004a) (w 0x288407f8301020e 0x224006827508c2 0x360c5813501fa 0x1da43a7833b1441))) (q (q (w 0x1f643c0857d0f96 0x360288449001a 0x1dac0a382070de5 0x27c246406f8ec2) (w 0x1d42083c2850256 0x23c419641358afa 0xa140838b528317 0x342be818b01c6)) (q (w 0x4d4195808901fa 0x34028857d00de 0x73c48c41078112 0x186c35381c910e6) (w 0xc0418282e30342 0x9d42308a2101fe 0x3407e806f020e 0x3602880890afa)))) (q (q (q (w 0x39c107406f8eae 0x144044877100de 0x20c3ab406f801a 0x14403787710107) (w 0x3600684a50ca6 0x32037c0e31235 0x271427f400d8afe 0x253c33683e90abe)) (q (w 0xbdc31088a10b22 0x13dc1b886290866 0x11ec603839881fb 0xf444b3810788ee) (w 0x1de43b0877501fa 0x11243b787650ee6 0x18844a783e8826b 0xdc4219875b0317))) (q (q (w 0x12743a5875f0eb2 0x198a103c3d10892 0x29cc44e81ab040a 0x1e1407e87f0841f) (w 0x1d7c10780fd8fda 0xe641e882070e96 0x11dc22480eb092a 0xc7c4bc40eb88f6)) (q (w 0x20c433785f319ea 0xe9458982230bb2 0xac44f081cf1232 0xb8c0d081d70d4e) (w 0xc041828103010e 0x28c51080e705ca 0xd4429a840f040e 0x12d46038a73020e))))) (q (q (q (q (w 0x29ca081c0eb0892 0x3f408180eb08fe 0xf44224874b0ebe 0x3ae23b810313ee) (w 0x3ac4e385731441 0x3409a85830206 0x1dd2075c0510112 0x141a07ec76512ce)) (q (w 0x323c270410381fe 0x257a083c7b70f62 0x28843a7413582ba 0x1a44009836c82bb) (w 0xc1466d83c509ae 0x29cc1a8815d0602 0xaac3ea87cf180e 0x3ac3d387d50ed2))) (q (q (w 0x4e006808900a2 0x160407e82ff0cc5 0x21c01c874481d7 0x288459240398ed6) (w 0x1604075803905fe 0x2240098051001a 0x343318770801b 0x1d5a009c0510112)) (q (w 0xe62528573138e 0x1dc401c80130105 0x14400684a50ca6 0x9d40818a20801b) (w 0xe616b87708027 0x15f43b884530019 0x11ec6038a730e8a 0xe4028876f0112)))) (q (q (q (w 0x27c201cc051001a 0x332041c3ed07e6 0x4c29a8b97002a 0x2bdc1718c0d1872) (w 0x3fc1808105060a 0xd1c24b82650cc6 0x11ec2be898d12fe 0x340f8808908ee)) (q (w 0xe841ce88de8027 0x540418482802b 0x34009899305ae 0x13ec31840138072) (w 0x15f43ab84a30b52 0x8aa009c00d0026 0x2240098c6701ce 0x5a2009c039001a))) (q (q (w 0x20c24183a1073a 0x4c00682d71326 0x4e2bc800d8072 0x1dac3b285771851) (w 0x560098051001a 0xe63698a0b0f11 0x2c92028c5770019 0x1d42009c0510026)) (q (w 0x53c33f40519536 0x54c3f040838d92 0x51c37840898dce 0xc2433140cd8ea2) (w 0x3f6206878281d7 0x2b3207fc37104bd 0x25140b5894702d6 0x15bc467410382d6)))))) (q (q (q (w 0x4c006801504ea 0x4e40b8c64801b 0x20a00ac2e51119 0x301c4c540838c2e) (w 0x9ac493410594e6 0x6bc56a82af0562 0x5a60e48b3a82bb 0x2b7a0b5c231010d)) (q (w 0x282c368420786e2 0x83e3b487650ee6 0x42a115c047023d 0x92c44642638066) (w 0x8c0954265808e 0x416234810484f7 0x106c30342ab8fea 0x205c39b42d7882e))) (q (q (w 0xeb404342df90d6 0xc8c632823705df 0x103c24c8160864f 0x1d7405187ff06a6) (w 0x26cc3ae41618f8e 0x584605432b8f8e 0x586195857d1012 0x90c195c57d1011)) (q (w 0xd9e2bc880c8677 0x260c60781b7034d 0x162c15682af0b96 0x26441882250346) (w 0x1a542f98095012e 0x50c0228241064a 0x6db 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60153936233631115725027925917840916494),(1,1805979736741134342),(6,1094496220117393614),(9,10588940040805330313248),(10,57124143269711187126960142),(24,1581239),(28,38883813485617791311710777597212483598),(40,139103254790223),(45,1067478468093370536),(46,214),(51,68915671633582329186009230),(55,968376734893449369),(61,2535548817783202240660741470543901),(65,711654512695713825),(66,2170381255323172849328379369218082),(67,1425454),(68,8855446047466539458593),(69,8855473083907778027552),(73,65289816399338940839149704),(96,1085463728604979342),(102,1008906382692851745),(104,123615100291544634567647238),(108,117570471193471488694116358),(109,122407096840658888262115334),(111,122407096840672632358789126),(117,139100771704989),(120,986391685037899935),(124,7018337715373039016012984512905307),(125,68626507051319342068935786182552019023),(126,1139533864853045312),(127,534855082268593722931198681102),(129,8855446074959766757535),(130,73148535509391543813988509),(131,896344759624742151614636867626),(139,864778000075071521),(140,131956831871073),(144,864778000343957537),(145,1491103),(146,106115153797167),(147,716158662683574417),(152,14497235094),(154,309519165923766780676683456544),(166,15436537953),(168,864776900026572833),(171,1008911879848984609),(174,4685689757393953241241532473016346),(176,16242188447),(178,1008892086021906460),(179,132503433502889),(180,1089972826730274988),(181,96768432914478),(183,111612242813070),(185,14698537119),(187,1094495120404119727),(189,1026942225773822109),(193,8265109724505551634465),(196,86744375570441421967319054),(197,104878927046553096636031055),(198,32341200937675475013468207),(199,13355929156955920621615),(201,14905419600110310195234),(210,11806479192865420779552),(211,161630893957126),(216,8855477611151536537768),(217,968374535937319057),(218,1035927981598785678),(220,1008911880251736097),(234,70124486732194071539032209),(236,1085496716705767594),(237,13893189814),(238,96218006151325),(240,1094504467595583690),(241,1342130966160048171),(243,1441220604597805088),(251,126457662546017),(255,25942769225122153478127861994331950864809295323162),(256,1094498968896454834),(257,788217906391629969),(258,1026924631440031901),(259,267427390608980068933149515790),(263,38884340952089902338576044580126580750),(268,309519165923766794971609792538),(271,264948790484262719457119920175),(277,10551893412126692392977),(278,9335147001363360571567),(285,129204428857489),(287,1032515441575152628765896966170),(290,1035930730914758806),(297,56825306493165181198278796),(302,7121222423158084190348),(303,534855082268526168386226962446),(305,8117288054694580748433),(306,279798327561780294207553060881),(307,11745411121),(310,168228769128466),(316,532359555005559852862892752910),(317,87971601760399),(320,1008919578711826490),(322,10671595665),(323,117269494144196338226946082),(327,8117414155484147163281),(328,1103507265045233832),(335,264946977058585738679398121486),(341,8929264586899236511901),(351,1089973372794183741),(352,1026941125121343645),(363,123314123386405014953541657),(367,309512515282083774287235506190),(375,127005875372078),(376,1080987070502649946),(390,8043645193034236928064),(394,127008023109791),(403,96722588789153246367678496),(404,6936682921528952782993),(405,16242188400),(406,8265069192108837552161),(407,1139531116342124698),(413,1089994809244262447),(421,179225227747334),(427,1035951072483721249),(428,463043377573595008880301309966),(435,16242188412),(437,710651029405472784137509625887),(438,20828539458066045154579334403708478616392851202065),(441,626466576730762747728709083290),(445,1139539913509396685),(448,8929305122594283512015),(455,4612122918173140287520),(457,1040432130981044275),(459,1292559484488859662),(461,1292586425544015904),(465,15033966688),(466,1080969473349263407),(470,127005875372207),(472,896306371543924372040243961903),(475,19647258394225192691089440),(477,18777373919134900260700001432492326940),(495,7416311777693990502540),(497,8855491084563197567006),(498,100062068219937),(500,109412398870107956041179215),(503,9298253512116161364118),(507,14094090329),(511,856725237389638869256136818714),(514,73752592532275843088703636),(532,1026944424662892697),(542,810742502202261534),(544,1059731987518848873676346228762),(570,1139536065151606984),(578,16980426848),(580,1094495120471548054),(582,1008889889078911009),(584,16242319484),(591,3309667),(592,2900067),(594,15705358563),(595,11585361481450796834863),(596,16242262243),(597,113810192195741),(599,931039717146520359992090361896),(601,7600923336367873310753),(606,1094502817254269082),(609,123705662341150),(614,138554237534383),(615,3568289389565677743199059641352937964952633376),(616,4612122918173140279328),(620,1080992019110232231),(621,131957033337000),(623,123157516656673),(632,1040455771018895529),(636,1094495120403980438),(640,129206173704365),(641,14508844018487257410519054),(642,13429788193594314162220),(643,102816284008602),(648,120407261962385),(649,1139544311555875029),(650,87971601817750),(652,8043618171433854951451),(653,1135039063399415980),(655,1135039063399170220),(658,10552217703737335218207),(665,4612122917623384465440),(674,129204361674911),(675,1094495120404332701),(679,138554908508340),(691,1040455771153162409),(693,94906506713487256108621874),(696,1094503917570736158),(697,16443482301),(706,1751936541212688390),(707,14698537102),(708,14315123789751604543522),(709,1823994135250616326),(710,1842008533760098310),(711,15089887040847405711394),(712,3481969),(714,3547451),(715,37782916774058281973399612),(717,1085468127255675049),(718,10293733599277256081474),(721,3449113),(722,3514649),(723,3547417),(725,3416349),(726,1139544311555612853),(727,3383583),(732,3547423),(734,14647165183078376472610),(735,27808651491859996669722653),(736,3187043),(737,3186983),(738,113811198918822),(739,1080990919330029743),(740,32342123337929554871451679),(742,96218677207089),(743,262473513392659557448776220706),(746,972895730301067417),(747,132506923163803),(749,76171182140358783877128334),(750,3481903),(752,3547439),(755,990912325283471514),(756,118209782218911),(760,13023964301730452537376),(766,3547457),(767,1657386792527536176),(768,103916131229862),(769,86441553765684210439553055),(770,14942313105852063088706),(771,15052993570294320398402),(773,11585118278274758623261),(774,3383631),(776,3481935),(778,3514715),(780,102266997989527),(781,1094492919501873311),(782,13356005721448725102666),(783,2842911),(785,120410617757883),(787,1044962122311065775),(788,309519165923766794971811274812),(790,65289927187904618030137497),(791,114854852747382799903588395),(793,3514721),(794,11806208973589243494429),(796,1085496717980950733),(799,8929061902373466005673),(802,2974017),(803,2973999),(807,702645114417717281),(808,14698537105),(811,851283146125410461),(812,1135030266030686301),(813,32342381650910976496189482),(815,114852565058373786924490781),(816,133605831123122),(817,103366643802269),(818,3449209),(819,23879015370781403396653070),(820,4612172457219889520669),(821,14206428078128464511811598),(823,3416445),(824,123617277192009961460531234),(828,103916131229846),(832,2398346971400487747601),(833,601708682971479263127449272524),(842,2398328957001978265617),(851,76171292807286590339997865),(858,1099011915513651410),(870,1094477526137757862),(886,4612122915974116999197),(887,123159664853081),(907,96768164479022),(909,1035930730847658126),(916,9298240006267967611082),(919,14430101705),(920,19647258389718843613388814),(921,8560329705972183711912),(922,1089973376687325334),(923,11806479192865622130720),(924,11806479192865622065184),(925,117661569777777),(926,8117414163180929892500),(990,14020088509750865256508),(991,927825095786635288),(993,76171182140359338062487722),(1031,1094495120471548102),(1033,1035947771532107803),(1034,6863017556719449718934),(1035,2629919),(1036,1445673074652561430),(1037,15772434639),(1039,105565532897453),(1040,1292568831210160160),(1041,1080987066072694873),(1042,10551947470165694996502),(1043,113813010899089),(1044,1292568830941724704),(1045,8264979067335235330075),(1046,1094503917638443206),(1047,1026940026482163865),(1048,3383599),(1049,8670811988390934077609),(1050,8855477611151603654824),(1051,3383611),(1052,309517351501898090115840081937),(1054,96218677297307),(1055,594245071879327059109264850984),(1056,133054732566625),(1058,127008023109834),(1059,8929305122594753274063),(1060,1094495670428688586),(1061,127008023109830),(1062,1695942),(1063,15503909071),(1064,1695899),(1065,1058448728514674830),(1066,37783211944482009621430304),(1067,1094477526137757846),(1068,4929207435027467398317500863725768),(1069,711652310518538270),(1070,1094478076094898346),(1071,11806425149669892284448),(1072,8855419025868775497821),(1073,2482463),(1075,792347517355601883927392223264),(1076,8670739917045080899614),(1077,10551947470165694996494),(1078,86441775180659589822799886),(1079,131952738099312),(1080,11142315338119512449038),(1081,1008911880251637793),(1082,1013397337400287374),(1084,968374535870169230),(1085,1094498968695120022),(1086,11806479192865622130736),(1089,1657386792527454249),(1090,11584825526706189361181),(1091,9298140900131283918875),(1092,1445688469694529562),(1093,1080990916444282979),(1094,19647258394216945615552526),(1095,129207784669403),(1096,1013428124329910414),(1097,968361891486449817),(1098,927841589400035343),(1099,131955221250145),(1100,123709554950237),(1102,127008761258150),(1103,3121473),(1104,3383643),(1107,3416379),(1108,2580767),(1109,86322065391674),(1112,19647258430254539801411598),(1114,100065759207481),(1115,1040432131183337622),(1116,1139536064883155144),(1117,15100985468),(1118,117659825176744),(1119,14315123807345938333762),(1120,1135006073687965820),(1121,123709622239385),(1122,96218006151322),(1123,133606032556210),(1124,16309330098),(1125,8265123235304366096417),(1126,103366643826843),(1127,12617998514),(1129,102816283885727),(1130,29319845722916825407553568),(1133,96217939001494),(1134,102816082550934),(1136,1094504467595583658),(1137,19647258394225192422604814),(1139,3416411),(1140,1094503917571162290),(1141,127008023109774),(1142,2744607),(1143,9298212957725321977899),(1145,1044962120432017583),(1146,1040432130981970062),(1147,1134992872366907451),(1148,1035913680564756539),(1150,1013430876867133593),(1151,19647110820264355939139598),(1152,68010010282037533673226393),(1154,102816149790879),(1155,113812004274351),(1156,14508844000472858901004302),(1157,1035930179481075739),(1158,10551893420373096783894),(1160,3383659),(1161,94905289007684416478355482),(1162,11806208971939372072977),(1163,19647110820272602746191886),(1164,792727553399988360),(1165,968361341596418201),(1166,37783211921949166198521888),(1169,436899745752383513),(1170,102816753819802),(1172,8634085138376321482785),(1173,247607957051759260403119570950),(1174,2170465435547780508135207559380998),(1175,11142315338119445266446),(1176,19647258394225192691040270),(1177,824254950418817166),(1178,1058466323049865370),(1179,9335061411529963667552),(1181,990912328639144095),(1182,136128068075627420567365118791552516448262),(1183,15772434587),(1184,8043492070646436339745),(1185,15772434575),(1188,1058448728581857422),(1190,309517351981630540618521722909),(1191,3481963),(1192,32644945066126123295170586),(1193,103915594293390),(1194,96218677321870),(1195,96218408771726),(1196,1876178),(1197,3416427),(1199,14020088508102268911676),(1200,1013428127551529110),(1201,1080969468987310097),(1202,1094495120404332698),(1204,1040449725315760270),(1205,8412728729038447386839),(1207,7084252354570109820987),(1208,1026942225639637192),(1209,113813010899103),(1210,864770300876283968),(1211,118211594494102),(1213,8855301946026721869968),(1214,309517351981630540618521763869),(1215,1026944424662982860),(1216,100616455241779),(1217,105565532823704),(1218,1026942225236975816),(1219,1026944424931451080),(1220,1013431422864801934),(1223,1094477526070509718),(1224,1094477526070542490),(1226,123705729695889),(1227,119311374598343),(1228,23878683284360327426474001),(1229,1094498968963555482),(1230,120410617782426),(1231,104576695564622343550132250),(1233,14765744338),(1234,11806479192865420607517),(1239,134702725243050),(1240,10551803340134145040406),(1241,1013428125940572305),(1242,1040449725517127830),(1244,1013413832088191132),(1249,8892398125847945208020),(1251,1099011914909311159),(1252,9298140877039728304144),(1253,94904624852840169098043423),(1255,104576695564619044209549341),(1256,1094503914618151066),(1257,1085494518957400233),(1258,127008023109777),(1259,720662261774008456),(1260,126455716888743),(1261,138554908508349),(1263,113810125045910),(1265,13893189777),(1266,1292568831210225696),(1268,1711436585125773369),(1270,1013430876934185105),(1271,544757696257672149703024877708),(1274,9298140884736309698590),(1275,1135040711928479954),(1276,76171292811814382176207058),(1277,66498742218954119836795020),(1279,824256049930616982),(1281,8966176069101918019757),(1282,1094478076094898330),(1284,12765561280205473407007),(1286,73450729886136926427529384),(1288,133606502392039),(1289,15839617250),(1290,1040450275608510671),(1292,76171292834334579537576138),(1294,1445681871819456526),(1296,133603280773303),(1297,1040450275608486038),(1298,120960977617099),(1299,1878069771875745852),(1300,309517351944682983435171766286),(1301,12765709898993713274909),(1302,129206509478086),(1304,972895731106177177),(1306,11806353092076122865689),(1307,8043708243427744768027),(1308,1044962122311327951),(1309,8966203116541158547657),(1315,3689605547961170067474),(1317,129207784521915),(1318,1026942225639629000),(1319,15975290227836303171606),(1320,15772278926),(1322,127008023109837),(1323,133605830336563),(1326,100067437764751),(1329,8966104026902922125513),(1330,972895731106570441),(1332,12765561280206010277917),(1333,73451099037217024275710150),(1334,1103513866007642316),(1336,87971601817742),(1337,1026944424931295389),(1338,29319808829428677921341469),(1339,11806208973589042167833),(1340,122105197422654854925770786),(1342,13893165238),(1343,1695926),(1344,103366643802266),(1345,113261912399969),(1346,851283146058317978),(1347,123707272585233),(1348,102816485294234),(1349,1013428126947156118),(1351,100067639132328),(1352,131956429209679),(1354,1914091971288039472),(1355,5801308950768048777592174132060182),(1356,819742553490071641),(1358,1094503917571096746),(1359,1094503917571219669),(1360,14020088505352482938909),(1361,119861331804371),(1362,1044962122311000233),(1364,1094478076094881962),(1366,869298644146520221),(1368,1040428282691272873),(1370,106115288629401),(1371,10551947455322220896270),(1372,626467483757186866425871523994),(1373,139098825031710),(1374,711654512695975969),(1375,19647258443765338347929626),(1376,19647221500734295821754394),(1377,9298023808193931870364),(1378,9298023808193931911324),(1379,1094498968359354550),(1381,1035946125889749142),(1383,1094498968963571890),(1384,8966135553749580988598),(1385,2028404386888390116774549011972102),(1386,1040432681274695830),(1388,1040455772025569454),(1389,11806208973588706598929),(1392,1040450824424702118),(1393,1040455773166624934),(1396,8523413693780991590574),(1398,129206173646957),(1399,15369691343),(1401,1044962121573064870),(1402,76171182131347190535766170),(1404,6235720156976579199116),(1405,1040450275608436886),(1407,118210788769881),(1409,121509928083598),(1410,1040450824827379878),(1411,100615380688935),(1413,129207784546474),(1414,927843787484307514),(1415,927847083938684992),(1416,1080987069697228864),(1417,927828394320977935),(1418,1008911877231206464),(1422,1008893185533534238),(1423,1080987069696950302),(1424,125907906732129),(1425,1089956880120029277),(1426,131956429406390),(1428,7600896314770914394139),(1429,8855274911783164182555),(1430,12987070831177165439005),(1431,1085496717980573866),(1432,1135040711928217778),(1434,117661569523809),(1436,7600923336362504347663),(1437,133052987965608),(1438,1026926829993599151),(1440,96768768688283),(1441,837748702038319162),(1443,846779546095444138),(1444,465521978694990563564387024926),(1445,864790096045736000),(1446,1135040711928258738),(1448,1008919579114733632),(1450,8707655931444491026493),(1451,1094503917571063974),(1452,1094503917638443174),(1456,101716571013289),(1457,121510666354899),(1459,1139539913509134509),(1460,842269349196808334),(1461,1080949682140356636),(1462,1135026963334570077),(1467,8265123232005697019962),(1469,1080977173152276544),(1470,131956429406352),(1473,837769592356200475),(1474,133057014268001),(1477,927825093705531409),(1478,1080987069696835680),(1479,117657408643151),(1480,1135028616763613340),(1481,123707943944256),(1483,7969961829223346978968),(1484,102816149790865),(1485,66498483964537087903039633),(1486,9298212923638247186507),(1487,120960977551517),(1488,12416573609),(1491,12765628834750780792858),(1492,990912328639144093),(1493,71334740847996841953042572),(1494,1094503917571219657),(1495,8523233530552564129959),(1496,66196547657538609962229900),(1497,1139544311555645621),(1499,968374536943952026),(1500,72544072590563283458965672),(1501,11812593830),(1503,1094492919233421465),(1504,129208119705630),(1505,15771877406),(1506,968376736504078478),(1507,9298167934925336166493),(1509,869294795721678993),(1510,123315045737123898500702274),(1511,73450914556265487358607560),(1513,1135020365459718241),(1521,1695915),(1522,7084252339176946802713),(1523,11812593819),(1524,1080990919329906854),(1525,106113476067358),(1527,1013406134097330321),(1529,12765628834200420999194),(1530,13355924648408021327914),(1531,1085473068614680593),(1533,1026926830597660840),(1535,968375087236792473),(1536,9298253512116429856951),(1539,8412728729038313152669),(1541,133054732566641),(1542,124806650757288),(1543,8412557571359201657000),(1544,702640714290946076),(1545,111613048217770),(1546,1099011914909573335),(1547,123615100178952994213257234),(1548,1098993769745989662),(1549,129207314825403),(1550,1085463728873414798),(1551,8412710711340798935190),(1554,7932924197298468274200),(1556,1080966171660509242),(1557,1040432681274720431),(1558,69823878640316744065187990),(1560,869298644481982494),(1561,1040437628540108969),(1562,127004197077022),(1563,8523364137141049614495),(1564,8375664084311025746090),(1565,133605361377451),(1566,123705259687960),(1567,810742502202212376),(1571,927840490828922958),(1572,981870484633411611),(1573,86446239585456102966550542),(1576,264946977058585753522872246294),(1578,1053944579600277547),(1580,711654509138894875),(1582,225322920576877649162462814222),(1585,8966144560948835467414),(1586,11806425149670160719904),(1588,8265069139324829949967),(1601,824246703410585745),(1602,122408351372412926619615298),(1603,1441205211435073561),(1604,9298240006267967332527),(1606,6973711525362110013470),(1607,8855491110951476633678),(1608,62266653421680964301078556),(1611,539769061058762446553242501160),(1612,123315045737123898500644930),(1613,126455515504777),(1614,9298212975316300472413),(1616,134702725243058),(1619,1080987068756779072),(1620,32342344752912628957028366),(1621,1026919682966642856),(1622,10551803340134145040398),(1625,8523418197380820164758),(1629,8855491099955487432747),(1631,7600896314764337471503),(1635,8855301930079440609313),(1636,864774697848676383),(1637,711652310518341665),(1638,711654513232846881),(1639,1080962878159519856),(1645,981883686357368922),(1648,1134990677303369817),(1649,837753100084912186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7242b388330951 0x2b541578983181e 0x10c47f4377835e 0x2eec0f7823711ea) (w 0x21c0d78377012a 0x1fd436282b906da 0x50c3ff87250f42 0x1c2c3ae80310f1a)) (q (w 0x8c170436d82c2 0x2cec03381ef0422 0x2b545dd82bd0586 0x1d7405087f5035e) (w 0xcaa033c7c70ffe 0x28454583531816 0x17cc39b83668657 0x58438581430b5e))) (q (q (w 0x1e3436282b90eee 0x1cd21bbc75d0062 0x68c39a4391835e 0x17cc4188225072b) (w 0x1d040228241122a 0x1c2c0a187ff0722 0x1e3436282b902c2 0xe4634f875d0062)) (q (w 0x10c3eb838312d1 0x8ac08f88250f6a 0xddc1c88777012a 0x1a7c0a187ff06da) (w 0x1d743e380310f1a 0x1ffc19581610e16 0x1f5a115c75d0f8e 0xaac4c386e9156e)))) (q (q (q (w 0x1c2c3fa85af0936 0x1094115817f02c2 0x1d740508a8b06a2 0xbba195c7c70ffe) (w 0x1e341b6c2370486 0x1ffc2be88090062 0x39c08743778eba 0x18b401a82ab0723)) (q (w 0xac41728777185a 0x1e3419283230e72 0x203405084250062 0x1f1c115817f0af2) (w 0xddc3fa875d0ffe 0x6bc033873486ef 0x1f1c3ae80a10ffe 0xddc19585f280cf))) (q (q (w 0x1ed40338741009e 0x1d740508a8b06a6 0x58438587c70ffe 0x1ba4155849a80cf) (w 0x5fc21280670272 0x1f1c018878d0ffe 0x8ac0b0870b0eba 0xc419d878c80cf)) (q (w 0x1d743ff81af0e82 0x13c47587b48657 0xcac48b833b8086 0xae40b0870b027e) (w 0xc43c680670d8a 0x6bc3a081a30f8e 0x242195c75d0ffe 0x33c085810f0c02))))) (q (q (q (q (w 0xe443bb4377823a 0x17cc190873705ca 0xfc40683770b5e 0x126c20f897f0af2) (w 0x1ffc3fa81790556 0x584385813f0456 0x1e3403386c50572 0xcac3ae87c70062)) (q (w 0x261c2118afa8557 0x47c55b80950fae 0x1c2c3e387ff0fea 0x26941b3437782c2) (w 0xae40b0870b027e 0xd9e3ae80310f1a 0xdbc1d583bf0695 0xe0422286090f6a))) (q (q (w 0x1fc04c87d70b1a 0x47c55b8377019e 0x17cc2d7860d023a 0x1e8415586e906ce) (w 0x1b1409f87ff0e4a 0x1e340b0870b00ce 0x20243ae87c70062 0xaae02180678afa)) (q (w 0x96c5f481f30951 0x21c49988f50466 0xcac15580670676 0x1c2c3e387ff0eba) (w 0x1e32033c22b02c2 0x1f8c3ae81250486 0x1fc04d416180ce 0x47c112811d0016)))) (q (q (q (w 0x8ac1c6859c8457 0xd4c3da804f0756 0x16bc418860d0692 0xc9405085f3081e) (w 0x1ffc20e85590d8a 0x1f1c20987a10fe6 0x1d74092878d028e 0x49603387e30e16)) (q (w 0x1d74115c0310f19 0x9441278b848557 0xd2e0e4863e8657 0x45c36282b911fd) (w 0x30dc04a80a10e16 0xc6403387e315aa 0x23d402187c70556 0x1ffc0d7822f046e))) (q (q (w 0x45c47f43678eba 0x25405180a10e16 0xc6403387e30eba 0xcac59d43778556) (w 0xddc15781c90516 0x10c11b83670562 0x19c3f188f5045e 0x1d743ff81af0f8e)) (q (w 0x5a610481688657 0x6bc19581e50e69 0x20221b3c75d0ffe 0xd4c3da83c10a5e) (w 0x74425488f309ce 0x1f8c1b38b3b0ace 0xa2c0b487c700ce 0x1ffc0d782ad055e)))))) (q (q (q (q (q (w 0x1a7a0b4c32b0eba 0x20d43da804704b6 0x8dc4b482b911fe 0x1b1408b834b0952) (w 0x7cc5dd802d0e16 0x28c050802503de 0x6bc1958169012a 0x1f8c3ae87ff0f8e)) (q (w 0x5a6155831900ce 0x114195c397023d 0x1c2c04e86c48697 0x1f8c3ae814702b2) (w 0x1f1a1b3c2ab00ce 0xe063ae870b0146 0x1f8c20d84170249 0xe360b4874100ce))) (q (q (w 0x1ffa1c8c2e10eed 0xe040b487410676 0x27543e343978f8e 0x2b41448a788733) (w 0x1c9415c8c8706ee 0x168c0b487410556 0x16bc20e85f30b66 0xe5c1c08095023e)) (q (w 0x1d7405086c506ce 0x1fcc03387e30f8e 0xf9c15c80ac86ef 0x107424983770c0a) (w 0xe643da83bd0772 0x19c3f187a10fe6 0x1f1c05086c50556 0x18ac2d985a30eba)))) (q (q (q (w 0x2541cb811f0b5e 0xdde3ff838106ce 0xf8422583730fad 0x181c406884d10a2) (w 0x124c42083cd190a 0x1fd405086c5071a 0x19c3f1875d0f42 0xa0c0c9858f022a)) (q (w 0x1c9434a89090376 0x1a04120834b03f6 0x16bc31587f30556 0xddc34f8045023e) (w 0xd9c04a81690e82 0x1a7c1e487c70702 0x7ee03387e306ee 0x1fc00581bb15a5))) (q (q (w 0x47c08e82250446 0x6ee14185b90bc2 0xa0e3e388eb0ffd 0x90434f83990ffd) (w 0xaac0b487410697 0xaac17a849086cf 0x243403f858a86e7 0xb3c1c843778b72)) (q (w 0xddc005822703ae 0xc84172837314f2 0x13c39287a10fe6 0x24342f080cf0556) (w 0x1ed40b487410b72 0xdce64c838e859f 0x1f8c3d087f30922 0x1fcc2c782ab00ce))))) (q (q (q (q (w 0x1d0411c823d0e4a 0xad4155831b02d2 0x1ed41de82ab059e 0x1242167c0670fc6) (w 0xb3c31b8493099e 0xaac39287a10fe6 0x1ed41de81690e82 0x12ba167c0670fc6)) (q (w 0x163c32082b50a86 0x15dc4068c99190a 0x1f8c39287a10fe6 0x8e411e852100ce) (w 0x124c15581690e82 0x17ec33286330637 0x1ed41de82cf0bee 0xc6a167c0670fc6))) (q (q (w 0x16cc2d786650c56 0x1d0402782cf023a 0x1f8c3da83bd02d2 0x2c2c642cf80ce) (w 0x243408e822500fe 0xc6e02785af1062 0x1c943f982b70ce1 0x326415583250646)) (q (w 0x1e843f98577101a 0x12421bbc0670fc6 0xddc2f9831b1932 0x1d0439287a10fe6) (w 0x1f8c3da83bd02d2 0xc9218dc2cf00ce 0x235431b85fd0376 0x13c167831b0926)))) (q (q (q (w 0x1c943d087f30f6a 0x1d0415580670fc6 0x10c14142cf82d2 0xd9c46a83250376) (w 0x1fcc24986370bfa 0x19c3f187250f42 0xb3c0b487410556 0x1f5c22784908507)) (q (w 0x103c362882f06ea 0x1f1c42283530572 0x7ec03387e30fea 0xc943858283059e) (w 0xd1a141c7ff0556 0x2b8c58284a903b2 0x103c0d181d707d6 0x26d41a982250446))) (q (q (w 0x5a43a087f50676 0x20c43ff87c703f6 0x1c2c16782830be6 0x1d0415582cf0696) (w 0x1ffa0ecc70b02d2 0x104c0fd840f06a6 0x492111c1d90f8e 0x19c3f18419082a)) (q (w 0x3fa092c1690e82 0x20141ea87d7089e 0x1fd428b850b068e 0x7ec20580670fc6) (w 0x30b415f837281ff 0x2cec13e82bd0b1e 0x1c943d087f30fea 0xaac03387e30eba))))))) (q (q (q (q (q (q (w 0x2c8c48e427d83f6 0xd410d82e5060a 0x14bc25f873503d2 0x1ed4027875d01fe) (w 0x90434f870b0446 0x154c2ac82ab0e82 0x49411b840f06a2 0x7ec0b480670fc6)) (q (w 0x7643e387ff0826 0x135416181d4806b 0x9f424840ff835a 0x3fc20c8239047a) (w 0x19c3f1841d0d8a 0x5a43a082410d3e 0x76409282370556 0x124207fc75d0ffe))) (q (q (w 0x22c201ac0ff006a 0x1a7c15c8241072a 0x246c021815f0d8a 0x3bc37488790256) (w 0x14cc1c787d708be 0xaac03387e305da 0x1d740fd81690e82 0x3fe2488777006a)) (q (w 0x38e071815f0255 0xbe4092c45f071d 0x4ae15580670fc6 0x19c3f183151081) (w 0x203409586e901c6 0xd407f87ff0aee 0x245a01ac7c703f6 0x1b1458282b90346)))) (q (q (q (w 0x28b441783eb068e 0xd4c51184a90086 0x1ed442388eb136a 0x1f8c3fa87c70782) (w 0x5840fd82ab00ce 0x5a43a080351012 0xc940dd8322806b 0x1f408d40e38bfa)) (q (w 0x1ffa03ec097015a 0x49c34f4035806a 0x56c38586c50dd2 0xd40a3815902a6) (w 0x19c3f182ab03f6 0x42c05e8078806b 0x136a07fc03f00cf 0x62c4e74127832e))) (q (q (w 0x56e2bb8ca68257 0x6820b0c77d0af2 0x5a60f7895516d2 0x8c20c5c1af0991) (w 0x187c21c41bb958a 0x2f8c031802e83ab 0x1d1a0ecc38310a2 0x75443541fb916a)) (q (w 0x22a416a41d581ba 0x8fe22a823e8447 0x192c33b862f020d 0x2e6a13ec7b7191e) (w 0x113c249428388f6 0xafe414811c8557 0x83a167c1c900f1 0x9345a3420f96ee))))) (q (q (q (q (w 0x2872126c1e505fa 0xc6e121885f009e 0xed219dc5af0239 0x514378434b94ba) (w 0xd9e4338780828b 0x140fe82891255 0xc9403e80ad037e 0x18d2002c11f015e)) (q (w 0x4643f0407d8272 0xdd60d7857906e7 0xdde1818307199d 0x303c66782930551) (w 0x254a1c0c1a90fe2 0x17cc2d7811d0086 0x4e415482b1134a 0x33c16c80ed0e12))) (q (q (w 0xbf43c583751016 0xb661c083050dce 0x82c16c89911011 0xdd654082d98702) (w 0x79416c885d1011 0xe0460788cc8703 0xdd416c81a90fe2 0x333a1bac2ad05b3)) (q (w 0xa4c1178b610422 0xdd40f782d90703 0x8d40118a8086eb 0xb6616c81ef06ea) (w 0x141a002c0050641 0x7245dd437581da 0xe4617289e4871b 0x333c16c82a30719)))) (q (q (q (w 0x8d402a8268872b 0xaec0cb81ef1776 0xaee16c82a3072a 0xb721cac8190641) (w 0xa8415d81e50702 0xa8615382d90546 0x4e415dc8190645 0x68411b82fb0f16)) (q (w 0xb943f889531682 0x8c37380cf0e12 0xb8c15081a901ce 0xa8616c809506ea) (w 0x1e2c38481431119 0x8dc59e805f0d3a 0x8d4117804300aa 0xb94150826f054a))) (q (q (w 0xa8616c80950fe2 0xb7417082a51079 0xa860f782d90542 0x126a16cc9410f01) (w 0x282436843758852 0xd9a1c0c6c90db6 0x4c216cc76905b2 0x18b402e4131816e)) (q (w 0x26141da813114fa 0x10a4008849b14e6 0x9c010837900e2 0x3743ba413193c6) (w 0x33243c143678faa 0x1d4405187ba872f 0x88612182208733 0x10e21dac2571561)))))) (q (q (q (q (q (w 0x70442943bf87a2 0x25c2118c1f10462 0xda606180c706d2 0x1c5a1e4c04f0755) (w 0x9921e6c2370486 0x9440d042658286 0x9bc2cd822f07a7 0x1bfc09f839684df)) (q (w 0x1ef208bc1170d72 0x1e3a1cbc323113e 0x1bfa1eac80b0486 0x23b41e443e193ea) (w 0x90c1cb43eb921a 0x1edc3d4877d0f4e 0x39c32c43978f66 0x25f436e43f381e6))) (q (q (w 0x1f2c3ef87e50f52 0x4721fec6590ed6 0x28820c4c0dd0312 0x24940d04403860a) (w 0x2f8c4c8440d8386 0x105e25f84d8882b 0x1bb460684030dad 0xc43be82b10586)) (q (w 0x1e9c1ed8ba88807 0xb944918449089e 0xae437686d71442 0x1066018877d083a) (w 0xabc20184c115fd 0x2efc5ff80a11662 0x1e940a684190d66 0x15f413a87a90f6e)))) (q (q (q (w 0x214420a44038aee 0x1e92201c403082b 0xb2c18385831516 0x130451082930342) (w 0xa8c0e187ad138e 0x127413e44198062 0x238418f8c010bfa 0x7a41728569042e)) (q (w 0xc43be82751442 0xa5c0d0853f0562 0x22dc04382430832 0x9d415181c30f5e) (w 0x1df420187b30f5a 0x10243d2427d8062 0x153c260853107ea 0x66c51085691662))) (q (q (w 0x3284623419b84ea 0x66e0d682750336 0x1ecc1108647020d 0x115409c8134820f) (w 0x3cc07687a70df2 0x41c0eb82e3026b 0x311c64883030f6e 0x41e17287b10f66)) (q (w 0xb8c3db81350dad 0x41c0f48307060a 0x128c3d88a2105ca 0x1ecc13a89c7093a) (w 0x6b40d180310efa 0x100c0cd81af010e 0xc8c2e68086820f 0x46c2d785f318ca))))) (q (q (q (q (w 0x3b436b86f90272 0x9d417180cf01ce 0x4d604a80310efa 0x9448c812d0965) (w 0x90c1db819b8266 0x7bc0438c9b13b2 0xb9409a81d705b6 0x68c018877d0f66)) (q (w 0x41c13a827d0552 0x41e13a88cf0806 0x46c61d80db0f4d 0x1c543c886f9014e) (w 0x28c3d240db812a 0x16bc0d385cb01b6 0xedc2f989310012 0x66c0438c650486))) (q (q (w 0xb0c0e481cf071a 0xb6c1058c47036e 0xb94149813503ae 0x41c4c786cd119e) (w 0x9d401887b30efa 0x303446340098806 0x9d44c8820b081a 0x1c3206dc2930386)) (q (w 0x47437e86c9047e 0x41e2f985f50b5e 0x2812004c4150011 0x9d415482af01b6) (w 0x16e25c805a81b7 0x129209ac3db014d 0x66e56783db1966 0x6de13082c70661)))) (q (q (q (w 0x1b4c37a81370d11 0x5f40db41cf8106 0x8860bc8282836f 0x4c2130c4551299) (w 0x45454b413182fe 0x9f60c385ce82ff 0x3fa0b4c0ed02d1 0x17c0b440ff82e2)) (q (w 0x606e800082d3 0x11412088210239 0xa8e0e884c68507 0xb1e18383031819) (w 0x1b7216dc0f30a0d 0x34c111438d81ae 0xd8c20b43f5995a 0x100e024869c86c7))) (q (q (w 0x1e0c3be830d0071 0xdac43640398f02 0x434090430d85da 0x3e43ec436b8266) (w 0x3d400e811281f3 0x1f642e4877881eb 0x10363db870d100e 0x5a20ac2b90d59)) (q (w 0x5e06480c702fa 0x32655281cd1561 0x1be43d380dd0ec9 0x105e06e8bf282fb) (w 0x47220cc4511245 0x27fa20dcc4b0a32 0x3d41b5442b8382 0x2e743ec436b8266)))))))) (q (q (q (q (q (q (q (w 0x4cc08781b8885f 0x1ce0398b7c88a7 0x38a22fca4f0c95 0x13c04c811d127a) (w 0x18dc17a85b902fe 0x338c22782ab071e 0x1c4c3b1876d0d5a 0x1b32230c7690eca)) (q (w 0x11de0d488330392 0x1eda23fcc690dfd 0x13c3d94481889e 0xc943a344838e12) (w 0x28aa243c6370bfa 0xbe43bc449187a2 0x44224bc8f70da2 0x43200dc01b0046))) (q (q (w 0x12043d340f581ea 0x44612b83d2821b 0xf4e0b8803f021d 0x16e275805b09e5) (w 0x1e0a160c3830581 0x90c0434481829a 0x1e0c0a786928933 0x151a0a7c1510dba)) (q (w 0xe1c4244151870e 0x12b65e684928953 0x28c257c2b90d49 0x12c615882a917fe) (w 0x7fa259c0a31849 0x95421e41ff86ba 0x30c40db435d849e 0x3c02a8076836f)))) (q (q (q (w 0x333203bc13306ba 0xbfe37f811705fe 0x2eec64681a90de1 0x1604090830106ba) (w 0x1c2a17fc66305fe 0x2faa25fc2dd04e6 0xbfe17f8121199a 0x132619882c51691)) (q (w 0x132417d82fd0879 0x30620dbc259036e 0x96622a862907a2 0x112424d84250df5) (w 0xbfc0cb807685fb 0x16442ff831e80ef 0x10f633b86730bfa 0x1bd421e82fd0ac9))) (q (q (w 0x1c241f1870d036e 0x6dc37a870d05f2 0xbf443484be85fb 0x8dc2bc82cd043a) (w 0x1bc217ec35d04b6 0x1bf2114c2290c02 0x1c1c386825901e6 0x1be4384822905c6)) (q (w 0xa3417287030262 0x96c1ae83030536 0x6e45cc82fd1786 0x4cc17f81b70d92) (w 0x1dc64686628263 0x77c39840778262 0x15c043867f10e6 0x4c637a804300c6))))) (q (q (q (q (w 0x10944b08a730935 0x20c0aa86a50966 0x90409889310266 0x15c043867f03be) (w 0xc64381804300c6 0x4c62b887048107 0x1bd437984970105 0x1c1c1d480310012)) (q (w 0x29cc23a81310de2 0x20e3818987001a 0x20a098c8eb0e09 0x1c12041c1310e5e) (w 0x119423184230d06 0x1c0c041800d130e 0x4c638580838df6 0x31606582950189))) (q (q (w 0x6de06a8c590da1 0x8a623e86e108e9 0x6de62481b70ed1 0x96636b82eb0ef9) (w 0xe9a17ec1df0f61 0x50c34242ff804e 0x2e0c3a7435d8e8e 0x6b415186cc88cb)) (q (w 0x1c2409c86e68547 0x1b3c01886d288eb 0x83442e447d8572 0x7fc249420d842a) (w 0x17cc31583230642 0xbac2d885af0b56 0x8564b2800c83ff 0x2df223ec47d0d45)))) (q (q (q (w 0x12ce2c0857f0752 0x1a1445b80a3039d 0x1a3c2aa8699134a 0x158c135868901ee) (w 0x17f42ca866d0c16 0x2e9c04386251142 0x115413080d703be 0x3de259868905f2)) (q (w 0x24fa259c13300e9 0x222403e44bf8946 0x1084205407d85d6 0x37c24f44c987ae) (w 0x21c416a8bf5009a 0x77c41888371222 0x1ae40a986ae809b 0x52c36e40df8d46))) (q (q (w 0x54e42889de8297 0x2aa224fc2bd1695 0xd7437842fb85f6 0x2a7c5d6834686bb) (w 0xa6614c810e899f 0x10e226ac03313dd 0x205c41244d781ba 0x8dc5aa44d98e6e)) (q (w 0x43a270c3250642 0x106020821b0742 0x1b82087c0630e35 0x86e3c287030272) (w 0x261401a89e30019 0x126c10d81cf130e 0x48421280a10816 0x86e01881b90266)))))) (q (q (q (q (q (w 0xfb410d83650125 0x2a2c212849b0816 0x4840dc81330142 0x2f8c01740938062) (w 0x15c4288379006e 0xd9604986d88437 0x21a1bccbe7010d 0x2dac36e43a180be)) (q (w 0x139e1d986d689cb 0x1116224844516d9 0x13ae5b683db178d 0x13ce11b824302d5) (w 0x266c1a3835b0775 0x1b7c370843106fa 0x30421adc02b0daa 0xd6c36d856b132a))) (q (q (w 0xc642908583091e 0x9ac2a088a70056 0x256c30e849d0a72 0x1584374853f06de) (w 0xd6e37584f70cde 0x1b441ddc9910d9d 0xb401586e906b6 0x13ee049832686b7)) (q (w 0x265436786d90dc6 0xd6c2fa83c50cfa 0xac18c85210b06 0x1b8c43c84fa86b7) (w 0x13ee2fa86cf0db2 0x4cc09683750241 0x180c368412d8dc2 0x1ba443c89d10d92)))) (q (q (q (w 0xc8c2f986d90b5e 0x23d40438243025a 0x9c016802b0632 0x4b61c386db06fe) (w 0x13f636788f50dc5 0x4b6367812d0dc5 0x160c224835b0dca 0xe021adc3190a42)) (q (w 0x1b941c3812d1312 0x13ec473866f12be 0xdbc29085830dd6 0xc641ad80270056) (w 0xac01686e90776 0xc9c32283e8825b 0x127425183650dca 0x25945db85c70db6))) (q (q (w 0x148436c86e90dc6 0xd6e09686cf0dd6 0x9416a887918b1 0x1343728a9d03ae) (w 0x1b6c36a86cb106e 0x240423e404d92ca 0x319418f81330562 0x1ba4371804d0be6)) (q (w 0xc6429085830db2 0x21c121812d0d9e 0x10f44f4404d86b6 0x2a7437284f7010a) (w 0x13f404386e90dc6 0x134014802309e6 0x4b437586d50d96 0x33c0798106809b))))) (q (q (q (q (w 0x13c049835918ca 0x1ba430d82750d92 0x13436886cf0db2 0x8c27e41078486) (w 0x41c043835b03de 0x25ea026c04d0da2 0x2a240b44107832e 0x304a096c1ef01da)) (q (w 0xd6e4708a9d0ada 0x5640a78c830d45 0x5921b2c1330372 0xd92026c04d0af2) (w 0x1ba21b2c6dd0632 0x1b742bc84971442 0x1b3c02682e50782 0x1b4c2c08164809b))) (q (q (w 0x596273804d809a 0x111c37483db0db1 0x1b920b2c1650046 0x264454e86d10312) (w 0x1b240e786cf0dd2 0xe062c084e48313 0x21c1c081890dc5 0x94031805700c2)) (q (w 0x1b5c29080430046 0xecc0b286db009a 0x1b620b2c04d0dae 0x59401386e311d6) (w 0x125a026c04d0dae 0x21220b2c2e51442 0x11245b684eb0056 0x1ba41b28165071e)))) (q (q (q (w 0x15f436e86cf0db2 0x15fc36985770dd6 0x1312026c04d0dce 0x7445f441898a5a) (w 0x1f0c27641d1898a 0x30542b982e086cb 0xe061ed8443158e 0x2b1a1ddc0530251)) (q (w 0x2a1223ecad9080e 0x5a6540816903de 0x2b8a262c4f70cd1 0x321a5c3530696) (w 0x214449a44e5909e 0x19f2275c4a509cf 0x80a07bc69101ee 0x185421944ed82da))) (q (q (w 0x80613882008867 0x19a072c0e51235 0x22a4656406782e2 0x13f62bc8b7c89f7) (w 0x131a27fc28b116d 0x30e20e0c1cd0382 0x8bc61582dd0422 0x14ac1344507835e)) (q (w 0x8bc01884ef0a02 0x1546158b61035e 0x9a60f988f5004e 0x32ac5a5821311c1) (w 0x2d6413883ad039a 0x9a40d780310f0a 0xc439580310f1a 0xc4031872a84d3))))))) (q (q (q (q (q (q (w 0x6c2be80388a03 0x29c09e821512ca 0xa5415e88b70d5e 0x9440d082710c02) (w 0x59c5dd80270046 0x17c37a82690f0a 0x140439581af0456 0x44200dc0310d12)) (q (w 0x59e61583ad04e2 0x8ac39587850036 0x14043be89630062 0x1df200dc0310d12) (w 0x1a243c583c517c6 0xc4395801b11ea 0x25a44b980a68a03 0x2fdc3be40a7805a))) (q (q (w 0x59c15e8689014e 0x2d2c13888b70f0a 0x23d4104850104ae 0x8ac0d7801b0466) (w 0x1df200dc0310e56 0x72424f4257808e 0xc43bf449f8062 0x1bd41a982568a03)) (q (w 0x10ac0e680a311e6 0x6bc02182330062 0x1df402386f484af 0x2efc45b80a70146) (w 0x140412b8b4b04e2 0x10c47a82330412 0x1cac0d786890036 0x2fd200dc22b0062)))) (q (q (q (w 0x1e043be836b08be 0xb461d8969042a 0x1d8447a81d70052 0x28c51086f500aa) (w 0x25430082690f12 0x127414a849f116e 0x9c461581af03a2 0x93c12a8b4b0456)) (q (w 0x6c018872b04b6 0x1cac1d680310efe 0x295435f401b8062 0x29e35e86b312fe) (w 0x1b14535840113f1 0x107c21186bd0aba 0x82661e857d0d7e 0x10f42fe831d064d))) (q (q (w 0x8ae2aa85610cee 0x15842fc85511529 0xdb421e887d04af 0x1b0427b86ab0456) (w 0xa8a134c6ad05da 0x271c29d8c0d0802 0x28844ed83050602 0xa5601a86ab04ea)) (q (w 0x19b41e880fb0069 0x115417c865f0c52 0x3ec14a86a281f7 0x1abc053841f04d2) (w 0x1b1c2be86c30b02 0x29e10486c10af2 0x25fc01a837d1091 0x29c35b84950d7a))))) (q (q (q (q (w 0x1a9c50640a78d7e 0x8260308b8a81f7 0x19ec1048bc50d55 0x15f436180ed132a) (w 0x3423186828413 0x115461e4269909e 0x2b6c2f988a114d2 0xf4435b86a30496)) (q (w 0x102c07780e10cf6 0x1aac05188791366 0x1b0c10486ad0d5e 0x1efa104c0a70afa) (w 0x1b0c104805300c2 0x22644af42098afa 0x4cc2be86c3052b 0x29c2bc86c705da))) (q (q (w 0xb4a151c6af0d5a 0x13d406e856114ae 0x128c0a88a130d6e 0x1b1c17682a30d82) (w 0x1a9435f86ad0af2 0x1b1410481210d5e 0x90c115831e8547 0x171c50986a909ea)) (q (w 0x1afc35786c30946 0xa54360431d8d56 0xa8c41b85f3063a 0x1b1c176857d0d86) (w 0x4cc35786ad0af2 0x10f214ac6c5014e 0xc7436084f706da 0x1aac14a86770bfa)))) (q (q (q (w 0x1b142be86c30d7e 0x1ab42bc86c705da 0x128c36042958d5e 0x734293883509ee) (w 0x17e45dd8591046e 0xbb43558327035e 0x73626586c30d5e 0x1b1414a857d187a)) (q (w 0x212435b42a38d5a 0x1acc30e83e906de 0x2bcc24e89110d82 0x6bc31385f316b2) (w 0x1b1c17686ab064e 0x1ab435782a30af2 0x15f436186c5052a 0xd444c3800c8547))) (q (q (w 0x1aac0d788f315e6 0xa542be86bd039a 0x73615186ad0d8a 0x734363847904d1) (w 0x29c36286bd0546 0x1adc04a8488839b 0x1ada151c603121a 0x285404a8135104a)) (q (w 0x16bc15186b31446 0x15e436387390be6 0x1abc0e686a90486 0xa5435682090d4a) (w 0x29c2be86c30d8a 0x306c36041358d7e 0x46c2d8866f12be 0x122423480950242)))))) (q (q (q (q (q (w 0x15f436180a707b6 0x112409a82090d4a 0xea400486aa839b 0x4d40e68295801a) (w 0xa520e6c6c50d8e 0xb6a14ac13508d2 0xfac0438b9704ea 0xd3404a836f0d66)) (q (w 0x12244c389650692 0x35435b880f07b6 0x1a9435e86a30242 0x29c06781350412) (w 0x3560e686c5052a 0x35417c82950d45 0x1afa0e6c6c70d5e 0xbe435181cd020a))) (q (q (w 0x1abc35e86c701aa 0x8ec04340d58af2 0x1ada082c2370486 0x9d425488e90922) (w 0x17cc01a86bf1142 0xbe436181050646 0x10f412b41058d8e 0x2e6404341cd8646)) (q (w 0x13dc0e682370486 0xbe435581050d82 0x126c09981790d46 0x4d410486a50d5e) (w 0x15e4363857d0d86 0x22053c0a701aa 0x1aac01a86c3078a 0x15f409a80a70cf6)))) (q (q (q (w 0xd206ac581014f 0xa14665410596ae 0x123435c831901be 0x4d6567803481bf) (w 0x82634280470e95 0x110a11dc4bb0521 0x88c656425788ce 0x11602280d3026e)) (q (w 0xd209bc53d0069 0x23d43ff42919422 0x23ac3a642959322 0x21440318295021e) (w 0x1d1c049805c852b 0x1bec04188fc8127 0x4e402640838266 0x6e409080830547))) (q (q (w 0x37c35740838126 0x19fc09f867a81bf 0x5540a186a4863b 0xbb41694155863a) (w 0xbb416a431d81ba 0x27e42a586b4863f 0xd4e20187b2869b 0xd21b5c8e10069)) (q (w 0x9c401a436d87b6 0x9ce139803484e3 0xd21d6c5490069 0x14dc01a43db8a72) (w 0x100e29d80348803 0xd2215c4a30069 0xf5c01a443d8a6a 0xf661ec803487af))))) (q (q (q (q (w 0xd213ac2750069 0x259401a445f90f6 0x12364fb803488f3 0xd2248c98f0069) (w 0x144c01a449f93f2 0x132e51d80348947 0xd2280c82d0069 0x78401a45138cc2)) (q (w 0x145e407803483c3 0xd228cca0d0069 0x298c01a451d94d6 0x14a656880348a47) (w 0xd2295ca190069 0x300401a452d969a 0x14c659880348a5f 0xd229acbcf0069))) (q (q (w 0x271c01a4537982a 0x14ee42e80348a73 0xd229ec6cd0069 0x2b1c01a45418d4e) (w 0x151e61d80348a87 0xd22a4c8570069 0x122401a454b9406 0x12f625e80348913)) (q (w 0xd22a6cc630069 0x16b401a454f9766 0x154e54e80348aa3 0xd21f7c3ef0069) (w 0x1ad401a455b977e 0x158642c80348abf 0xd227cc4f90069 0x5dc01a422d845a)))) (q (q (q (w 0x159630d803482ef 0xd2006c00d0069 0x288401a45679092 0x15ae34180348ad3) (w 0xd22b6c9910069 0x281401a456f96b2 0x2600480348ae3 0xd211fc23f0069)) (q (w 0x66c01a40db81b6 0x15ce46480348337 0xd2254c4a90069 0x54401a4215842a) (w 0x836106803482a3 0xd223bc4770069 0x139401a430d861a 0xd6e1ad803489cb))) (q (q (w 0xd20b2c1650069 0x80401a42fb85f6 0x133e26780348403 0xd225fc4bf0069) (w 0x132401a447d88fa 0xe061c080348993 0xd20b3c1670069 0x9a401a40fb81f6)) (q (w 0x20e041803484d3 0xffa01ac34d0069 0x80c5be434d87a2 0x1604081857f0b02) (w 0x23ac08741038afe 0x3b4018810300ca 0xdb44ac816880cb 0xd6c266410381da))))))))) (q (q (q (q (q (q (q (q (w 0x8c40da8b69181a 0x43e0f78a8900be 0x12d41a2834b0711 0x40c0968905036a) (w 0x4040178bb7021e 0x17c07688c505c2 0x17c03281bb03de 0x3b40f782e105c6)) (q (w 0x336c20c8c3e805f 0x1344aa89371696 0xbc07583071372 0xb84544810305ca) (w 0x3b402f81ef00ca 0x682017c8dd013e 0x236a032c255049e 0xa439e40eb81c2))) (q (q (w 0x1df413086d28203 0xf4420b41038f12 0x4b609186f0821f 0x1c20dac5810e8d) (w 0x5040964203817a 0x1d4409d86f08463 0x1e2130c5810246 0x98436743459796)) (q (w 0xd0c1fd836884c3 0x1d1c09c812c8697 0x275a130c6cf04c2 0x9821c4c2610266) (w 0x85408543fb8066 0x15c01380230152 0x30c029803307ff 0x30e1c482610266)))) (q (q (q (w 0x1d1c06682150935 0x9c01180791796 0x4cc05a80a90066 0x30c02b8053011a) (w 0x1e205ac38904c2 0x33220bc13307f6 0x2345e587471186 0x2d4065841704c2)) (q (w 0x4cc1c480c300a6 0x4cc1628344816b 0x7241498a8e8187 0x11ec40f80790226) (w 0x1c2162c2610266 0xb141c4c0cd00a6 0x1d1c05a80bf0266 0x2fc2148388817f))) (q (q (w 0x2fe3a381330eaa 0x2fc01f842909bd 0x2fe13087550e8e 0x2fc55a803d0185) (w 0xc4a05fc0b504c2 0x14c1ff40c38422 0xfec05982610266 0xfec0998071016a)) (q (w 0xc6416782c88167 0x2cc06283fb016a 0x1d1a05ac0bf0266 0x2cc06280b5068a) (w 0x2ce09980bf07f6 0x23c1a380250081 0x98409987550212 0x2ab41f287468083))))) (q (q (q (q (w 0x1063a882610082 0xc2c3a380530199 0x104547808d04a6 0x3c008802304c2) (w 0x106059806900d6 0x29cc24d802300cd 0x1d5403580690082 0x2cc00882610266)) (q (w 0x100c0748aa28083 0x2a3c212829b051a 0x3c25982110936 0x4453981330082) (w 0x19e3aa82610166 0x4453980bd0935 0x29cc01f837480d3 0x19c085406b8022))) (q (q (w 0x29cc034806b0226 0x4413081330eaa 0x29c406640678166 0x9840998aad0e8e) (w 0x19c02080b3001e 0x4a4058832880d3 0x2cc130813301c2 0x2a2035c0690082)) (q (w 0x1b40848851001a 0x1d1c05b80b10662 0x4cc033806b019a 0x1d54130817b00d2) (w 0x2ad2058c0b30022 0x10b205ac13304ba 0x1d5405a80170696 0x2c0c1a340178266)))) (q (q (q (w 0x3c00b800d0992 0x1ac06687470082 0x1d54130817b00ce 0x5e05880b30022) (w 0xfc01e8ab506d1 0x9840998755002e 0x19c03580cd0e8e 0x2f2c19840178162)) (q (w 0x984099808d0176 0x1b455a83308083 0x10400b8113007a 0x1a403580cd0e8e) (w 0x98409980b300ce 0x48c0a28750802f 0xf600b86850b02 0x5c01e812306b9))) (q (q (w 0x1bc409f81b4802f 0xf600b86ab0246 0x1d42020c26b0805 0x5c355803d0462) (w 0x1d1c0fd8004802f 0x1d1c0fd8736800b 0x343a6403d802e 0x1a6234800c80cf)) (q (w 0x1ae3a68a7d1095 0xfa4136819103c5 0x20dc488831d05aa 0x26c055803d0be6) (w 0x17442f2859f0942 0x1c442c580030c7a 0x3743a382ed0e92 0x1aac461849a8007)))))) (q (q (q (q (q (w 0x1d6c0338003012e 0x82402581790afa 0x10c4301886b104a 0x1d1409186f1002e) (w 0x110a001ca7f0e96 0x174033c36d01d2 0xe001874f08d2 0x5d402e806911f9)) (q (w 0xc2d785f3007a 0x22ec2c0874514fe 0x1b664487328007 0x1d2a04dc42b1911) (w 0x69a058ca8714fe 0x23fc48b85c30016 0xbd417b85570b12 0x19740e685271106))) (q (q (w 0x90c3a9874901c6 0x1d62059c711002e 0x1d6c27a84f70522 0x2cc53f8894816b) (w 0x16043a381230de2 0x1d7c3ab80b50eb6 0xf32059c57d0af2 0xb9432b81cd0356)) (q (w 0x16043a3875f002e 0xc2bc857d0eb6 0x15f43af80b50cc6 0x1c9c02a80030af2) (w 0x1d5c05886850166 0x2c611485748007 0x2b82059c38d0f95 0x5640a540b586c2)))) (q (q (q (w 0x2dc5f28782816f 0x15e424640b781be 0x2fe07985288177 0x2fe05f85470701) (w 0x3161b68a250acd 0x2154169853f0081 0x1d7c00b874505e6 0x3144b58a908083)) (q (w 0x1b3a066c74b0eaa 0x307c238846f0082 0x48c378811b012a 0x16542dc836d019e) (w 0x25ac3a884930c6e 0x112420980170eaa 0xf43af4041818a 0x26c436784730afe))) (q (q (w 0x254417812d002e 0x1d14020854d133a 0x18dc2dc85fd06da 0x1d544b587510926) (w 0x3142248413002e 0x15fc002403d819a 0x153441780950d56 0x1c443a9843f073a)) (q (w 0x169c2dc85fd0e92 0x25ac3a884930c6e 0x112420980170eaa 0x33409186f1018a) (w 0x161b6803d0c46 0x214423c403d8706 0x16002803d0083 0x2fc1b68a1509d5))))) (q (q (q (q (w 0x119c028403d800a 0x16c43378aa10ebe 0x1b3c27789b109ea 0x5442a387450de2) (w 0x5c21f8c1b01de 0x122404a80c50892 0xdb4002803d0e96 0x1441c3847880a3)) (q (w 0x26c454c86f080a3 0x158c42a86770b72 0x122404a8449002e 0x1b3c17989870ea2) (w 0xd4445c875f02f6 0x1428b80bf094a 0x4b2066c0c50eaa 0x14fc201826b00f6))) (q (q (w 0x1c443a98745019a 0x5ec367836d0e92 0x22e43af89870ea2 0x145c05f84a506a2) (w 0x1440628755000a 0xfac11a872680f7 0x188c2a3836f004e 0x130403d81230de2)) (q (w 0xdb400b8051094a 0x25428b8349017e 0xf43a580050912 0x125c4b7878e800b) (w 0x12d425d8538807b 0xbac05887f880a3 0x12ec1a082e505da 0x8ac042407b8972)))) (q (q (q (w 0x284c46087ed09ee 0x12d431380870af2 0x1e6438e84b9096e 0x6645a5876f00f6) (w 0x1fc4028819d033e 0x1fa441a84990afa 0x2d2c25a857d0fe2 0x1d540ce819f0332)) (q (w 0x1ee2128a3080a3 0x1d52058c4691751 0x2fe25d84b50a72 0x113c1b884330bd9) (w 0xf443e787ad05a2 0x256429b8aef04d6 0x1fb40ef88bd0ae6 0x12e425d80871426))) (q (q (w 0x1dbc17680510fb6 0x6644608b4b017e 0x2fe25a819f033a 0x1fa405f86270ea9) (w 0x2fe2bb84b7096a 0x12d445e8a391641 0x66402887db096e 0x2fc3f8819d033e)) (q (w 0xc43aa40518fd2 0x15c439405180a2 0x84015810a817f 0x2134203805c8043) (w 0x37e0b88262819b 0xf601e84970ec1 0x10d2094ca6d07b5 0x6e20a2c659036e))))))) (q (q (q (q (q (q (w 0x2d8a010c1330042 0x334532414b8876 0x5460288346819b 0x22e20acc051105d) (w 0x1444bf417180a2 0x646028849e82eb 0x5ea0ccc0510341 0x14428e417b80a2)) (q (w 0x67e0288ab8833b 0x2fea0d0c0511499 0x1442a641b580a2 0x826028856083c7) (w 0x261a114c0510ad5 0x144603422b80a2 0x94e0288a728463 0x32aa102c0510409))) (q (q (w 0x144137425d80a2 0x98e02882c084c3 0x133a088c0510221 0x1440b4426f80a2) (w 0x9a6028826882d3 0x8b201ac0510069 0x1440b3422d80a2 0x196028806482cf)) (q (w 0xc82028c05112d5 0x15f43cb428d8ce2 0x135a160c44f0523 0x12a2162c337066a) (w 0x18e429b815107f2 0x1e5a164c42b0996 0xf043cb42cf8af2 0xb3e1e082ce85a3)))) (q (q (q (w 0x1e7a179c42b15d1 0x3240cc42cf859e 0x26c0f8854f16ce 0x8ac4d1409b8856) (w 0x3261b6851706a2 0xdb406484951345 0x1b540ef8ac08193 0x3cc07480830ec6)) (q (w 0xc43bd80cf01de 0x1e4a0f8c79d0e92 0x206a17ac79b0192 0xbd416842f78856) (w 0xdb4273430b8f3e 0xc4e18587910f26 0x764396824303e1 0xc4c1c18479003a))) (q (q (w 0x1e7c3c9830b0f22 0x7663a480310ef6 0x1cb2020c3830081 0x199c02781f1983a) (w 0x33c01183c30d16 0x51c0ec83350666 0x1d24018877b0dee 0x7c2185c2f50f2e)) (q (w 0x9c1e1868b07d6 0xc2c0f18479012a 0xcd419986f7028e 0x1e5c3a480310ef6) (w 0x1e442a381d905ea 0x28c27c40418082 0x1e4c3a4804103b3 0x7c6227838e8083))))) (q (q (q (q (w 0x1bdc3cb82e5028e 0x1e8c2b2857d0ad2 0x1e54018877b0aee 0xbd63c987490082) (w 0x284c27a82c10b2d 0xcdc19a87a305da 0x1e543a480310ef6 0x10ac17a87630082)) (q (w 0x17c37b42c18aee 0x75c396814711ea 0x113c32d821f071e 0x1e5419b8339066a) (w 0xc43bd82ed0082 0x15dc3d182910e92 0xbd43b182c10f3a 0x213c3c9421f8f22))) (q (q (w 0x1e7a10fc79b043e 0x1e72148c21f05a2 0x253c30e879b0856 0xfbc06784390c42) (w 0xcdc19c833501b6 0x1d2413a821f0f3e 0xb0602087950f46 0x1543cd81ef11e9)) (q (w 0x9941f5868b0e5a 0x1ac437b82e5027e 0x25405080a30ad2 0xccc3c980090582) (w 0x1d24018877b066a 0xb3a132c21f0f3e 0x1d22132c265043e 0x1a2a132c2650012)))) (q (q (q (w 0x50e37b81d50286 0x1e4c3c888eb0f35 0x18402b814283ab 0xcdc19a81d50086) (w 0x1e543a480310ef6 0x1e4413287630082 0x1e8c0eb831e80c3 0xc43bd857911ea)) (q (w 0x1e5c312859501ba 0x1cb410f879f0782 0xb1431086110792 0x9943b180410f2a) (w 0x1d2419a833300c2 0x17f456d41438f36 0x1b5434586250496 0x33c0b1816d0872))) (q (q (w 0xcd40518879025e 0x1e7c018877b066e 0x1e541328763043e 0x50c37b87490082) (w 0x1e7c1688060825f 0x4bc3c94143843e 0xf14345412f8286 0xcdc21c80cf132a)) (q (w 0x183c47382c50dee 0x18409780430756 0xcd4199821f0f3e 0x9943b180410f2a) (w 0x2212020c0610522 0x15e4266406185d6 0x642097c42b15b2 0x2cbc287819d067e)))))) (q (q (q (q (q (w 0x10ac20081370476 0xdac0828501038e 0x664597819c8287 0x10ac19f83d70402) (w 0x50c0828501038e 0xa94094419d825e 0x6741ee89c3081e 0xdac585826f0286)) (q (w 0x4bc28081050856 0x136c19e852a8253 0x9c42a885131386 0x4a401681e100b6) (w 0x41428081c70856 0x15e40c84105825e 0x2c2c0a8835107ba 0x14d2094c1050856))) (q (q (w 0x147c0ca84db070a 0xdac1eb857d025f 0x4a419f8b0b0aa6 0x1b42a141438856) (w 0x102c5f484db054a 0x15f428f812f032a 0x2c2c137855306d6 0x10ac0948513067e)) (q (w 0x782036c5790286 0x14aa094c06d005a 0x15e41a1812f8afa 0x50e036812909d2) (w 0x10ac0cb82710e65 0x6745d7805a833b 0x20520cec42b0ade 0xd8c26d81d1032e)))) (q (q (q (w 0x2ee20e3c42b033a 0x71c29883ef032e 0xd5420384cd03ea 0x10ac0a885090322) (w 0x4a42748579020a 0x4ba082c14300da 0x4a42748579067a 0xbdc082406d80da)) (q (w 0x25c60b406d80da 0x5843c740978082 0xea426e81df0206 0x4160af81b28207) (w 0x1bd2094c2230235 0x5543578689027a 0x4f626a8220825f 0x50e0a8826f15f5))) (q (q (w 0x50c286837f03c1 0x6720aac42b0946 0x6c2093c277024e 0x7cc0938531032e) (w 0x50c19e8b0b073e 0x49e215854307ae 0x9bc0a183d70815 0xe7c52581268287)) (q (w 0x49e0a1842b0a12 0x67427881d300e5 0x250c03685310332 0x218c20d40738856) (w 0xf41cb804f044e 0x276c14e84530202 0x2fa41ed81a30a7e 0x2f04039819704e2))))) (q (q (q (q (w 0x1424093803110f2 0x250c00f8215010e 0x7b40fa81e11036 0xd0c014802d03e6) (w 0x10ac0a18b0b03ae 0x2c2c2a3815500da 0x157a00fc42b0286 0x1e2a01ac035075a)) (q (w 0x1d6a039c7e10b02 0x4ec03941018062 0x1ce373870908ea 0x1cc0a380b10fc1) (w 0x15e440540738e12 0x50e212840a824f 0x162a0afc0411259 0x10430241618082))) (q (q (w 0x6c602088be833b 0x3420d9c0410b09 0x10404240d18082 0x636020818c810b) (w 0x3620e3c0411931 0x10407140d98082 0x74e02082d681c7 0x7fa0eac0410959)) (q (w 0x3b40b440418082 0x786073856c82d3 0x7b601882b90f15 0x2542b483911219) (w 0x17cc067833a83ff 0x87e0ff832101b6 0x1c24172813f0572 0x21c2b284830ad2)))) (q (q (q (w 0x1ecc01882a10f16 0x8ee07981e28447 0x3c436182e51245 0x1f84080878b013e) (w 0xdb422184490476 0x5da078c0f30a8e 0xfac0438a8900ca 0x56434e84090692)) (q (w 0x1c2403980a50786 0xe0c2b687b301e2 0x267404a854706de 0x1f84079823b088e) (w 0x1961b681010f16 0x21c16d81bb1501 0x1ecc1f58547004e 0x8ac20485230692))) (q (q (w 0x110c12b836f00a2 0x2c43738139088e 0x4043c5836d00ca 0x1ff2039c09501e6) (w 0x24ec4ce805104d2 0xdb4039870901da 0xb2a028c23b00ca 0x15a4154886f0cf2)) (q (w 0x4043ad8275055e 0x88c3ad4065884a 0x1ce36187fd109e 0x21bc26083770a61) (w 0x9d42ad82af0ad2 0x1cc032840f0eb6 0x213c3fe40658ffa 0x51c037870880e7)))))))) (q (q (q (q (q (q (w 0x1f843c58089198e 0x218414f870880df 0x39c07688030906 0x36c00f8087019e) (w 0x1ecc3ad87fd0542 0x1bc3f080510faa 0x1d6a028c10100ca 0x14602883a90012)) (q (w 0xb9409f81ed043d 0x21c36187090906 0xa8405080a30ad2 0x14403987b30eb6) (w 0x6da028c1010f16 0x345b14065822a 0x1ce0fa835a80df 0x161a044c5210115))) (q (q (w 0x34c141408b8046 0x1b6437d868f0ece 0x77c02240f1810e 0x1e2437a87610da6) (w 0x20c01e80f10d12 0x154c0cf834f04c6 0x5cc1d480090062 0xebc5f1865108f2)) (q (w 0x18c043844707b2 0x11e43e083830766 0xe0c0ed808b0706 0x18e1b68442808b) (w 0x22e1ac80cf057d 0x3c601881ff0f1d 0x1f24654819b0fb1 0x124406d80e70dd6)))) (q (q (q (w 0x2004215880701e2 0x13c13a82b10a5e 0x3e2078c7790012 0x3cc01583f30aa6) (w 0x239c2b681e1029a 0x243433585b103ae 0x152429e80950346 0xea408a848f01e2)) (q (w 0xae3bc8009009e 0x1f242a480a10d8d 0xf5404582b10572 0x9d401587e50afa) (w 0x2402780310f1e 0x1504460402b8ef2 0x15a40fa83050602 0x82c2b4408b83c2))) (q (q (w 0x22c15e82c31182 0x4fc04186c703c2 0x22e018878f022a 0x2002015c02b010d) (w 0x3c63bc852f0856 0x141a07cc5650f91 0x794283410183de 0x14bc25282750056)) (q (w 0x4e63bc80f90e1a 0x40625282750201 0x70c24881ff0011 0x21c2b482931182) (w 0x3e438681390202 0x14bc15880310f1e 0xaa078c0f10ef2 0xefc09b402b859a))))) (q (q (q (q (w 0x8dc4a484a5085e 0x1f6447385f30646 0xb6c01185b10b5e 0xb942b680cf0236) (w 0x15a4615809503de 0xc43c782750552 0x2416680f10056 0x3c616680f08057)) (q (w 0x26543f284451245 0x21c4cc86a1050a 0xb8c0eb81ef005a 0x27417280ed0d8e) (w 0x2407882a90ad2 0x1e3c13a802b0e1a 0x9d4469402b8062 0xac045870d0266))) (q (q (w 0x17c47a88008057 0x291a02fc75f0052 0x15c2045c1bd03f2 0x28d4067836705ca) (w 0x16942d785fb0236 0x1e2c21881410b42 0x1443e240f18062 0x3e6218870906ce)) (q (w 0x6fc226844b107d 0x18ac192849303fa 0xd7c2d782890be6 0x2b407c811b072a) (w 0x1c240a080f1015e 0x2be018878b083a 0x3c63b081470de5 0x2b52054c0a90195)))) (q (q (q (w 0x25400a40f989fe 0x8dc53c82ee802b 0x1e0406e87608203 0x4e60188016826f) (w 0x4fe14b828b0805 0x27ea0a0c0d50d71 0x21a0b9c41f0462 0x2724349419f83be)) (q (w 0x1a240a486d2836f 0xa6411041bb8c9e 0x3c43b541bd807e 0x8d40e4825c81e3) (w 0x2e7c0dc41bf8466 0x3a410a41c38272 0x70c09c81b9008a 0x2ec41ef81508387))) (q (q (w 0x4cc019802706fa 0x4e443981b9022e 0x4e40dc81c301d2 0x11a409988fc8387) (w 0xfc44d141db8386 0x4bc019810b09aa 0x4cc23480e903b6 0x20a0e1c1c30272)) (q (w 0x193a0e1c1c30272 0x76e09988930a22 0x3540a485110d11 0x4e40ed86d31126) (w 0x11a42f341498266 0x52609980ef0292 0x394099851102ad 0x3960e181490272)))))) (q (q (q (q (w 0x2dc0a7809f0775 0x524099813901ca 0x2de0e180ef0386 0x60a072c1030f11) (w 0x53e14281498272 0x1c403a81cb0031 0x27c09985148033 0x5240a7813902ae)) (q (w 0x3560dd80d48293 0x4e424583ed00f6 0x4cc255800c80f7 0x15e40ba849b00f6) (w 0xec0b9407b8266 0x11ec24d842501c2 0x4e406a403b8266 0x27c13d889081ab))) (q (q (w 0x1ea06ac13301aa 0x52405b80d50076 0x1ee04f88748077 0x26245c8801d0031) (w 0x6204fc0530936 0x27c2118175006e 0x14c2bc807b050a 0x2dc0a4803b0266)) (q (w 0xc441878198806f 0x14e1eb84088077 0x94c03dc0cd12c1 0x73c212809f8936) (w 0x4e4099812f10e6 0x94c1518092819b 0x4cc24d807b0262 0xdc1ab80370272)))) (q (q (q (w 0x10941ab40938272 0x24e01b81390126 0x48410d8175013d 0x4cc0668093022e) (w 0x242049c0370272 0x64011810b037a 0x107c2118175007e 0x4cc05b800d0936)) (q (w 0x24c08b812f0242 0x42a048c139006e 0x64011809f89aa 0x4e41ab4019807e) (w 0x24400688fd006e 0xfe05b81330126 0x2dc099800d0935 0x1392048c03f109e))) (q (q (w 0x14a049c03f016e 0x96c0434053880a 0x176c06ac951019b 0x14c0a883a709ea) (w 0xdc414d8293018e 0x844494803b0332 0x1d42a9800f0022 0x8c01482e500e2)) (q (w 0x42c01080f5019e 0x2dc46580f10266 0xcc01f884f065a 0xdc04888730372) (w 0x14c0930272 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7343009794144423306277822988017678),(1,15100985501),(2,14698602678),(4,12550856782),(6,121510666363086),(9,10588940040805330313248),(10,57127316186261854995341326),(11,1490977),(12,544757697918072774419731906705),(13,127005874454574),(15,129208120172694),(16,67707963380147954063147041),(20,7969961816027261206561),(21,138551015956604),(23,118210050777247),(24,1581239),(26,129208120131765),(27,14429708321),(28,38884462676264131148999594988861120526),(29,139100905865373),(30,1135012671697158205),(31,15436800033),(32,47688082829932397421023843468236267546),(34,1794255),(38,1277980),(40,131955825270896),(45,1058470170803470504),(46,214),(47,1135003324036374652),(48,11584848044704326213661),(49,120960977658010),(50,981886983817388059),(51,120960977658013),(52,1013431426623324317),(53,15503843510),(54,129208120254682),(55,121510666330318),(57,139103993389243),(59,6899870500373311791134),(61,1013428677844263113),(62,19647221536763092773609498),(65,105563720744993),(66,264938815665515148565209800738),(67,1425454),(68,1035928527193251872),(69,3689605547961505636370),(72,123709555400737),(73,14832820257),(75,1841990941372784663),(77,1080993118688862383),(79,544757696257672149703024844940),(83,1013428126544494616),(84,534854781291855223646099546248),(87,4868231438687481733277512120868886),(88,1013430326775996573),(89,8265123215508995792923),(90,127008157278374),(91,14698602529),(93,124259915170002),(95,8265073695708465455137),(96,1085463728604979342),(97,9298023808194401697969),(98,14765744343),(100,127008694296791),(102,132503030603822),(104,15089702383366206349318),(106,4888498989081505536464676782039066),(108,14351832620417824284678),(109,102816619380886),(111,8117274542246364086417),(113,8782530966035846037480816169443342),(114,579413972580693492851651600431),(117,96217939026070),(120,8265006138415519318049),(123,539789010548616072404778049552),(124,1040432131384664214),(125,76170960747878865058586798),(126,1139533864853045312),(127,544759209075239204665674637457),(128,1000325373960628733631382560802),(129,475416127140564098874016751663),(130,968374535870193809),(131,1080969475833340048),(134,9298140911124588765262),(135,104579868404599722252656671),(136,132503232192687),(139,1008911880251703329),(140,131956831871073),(144,864778000343957537),(145,1491103),(146,4612122903329397538845),(147,131956495843440),(148,18136064199188913963876374),(149,309519165923793816569373777949),(150,1490974),(151,864778000075456545),(154,124259512541362),(155,8043645209524696244251),(156,1581089),(158,4564086918519543738016916707672209),(159,14094377141),(160,118207701319704),(161,1013428127752462486),(162,57494222539580762643956300438370402335),(165,121510397894859),(166,15436537953),(168,14228750536),(169,13892837526),(170,1139539913844908182),(172,119311441690777),(173,1139533863912595520),(174,4685689757393953241241532473016346),(175,264949393471234821048244518918),(176,222653386473478),(178,1135007721880821821),(179,1085494516138827951),(180,12550791327),(181,96768432914478),(183,111612242813070),(184,139103053766856),(186,123709622509772),(187,120410953089199),(189,121510733349021),(190,8043708259925788049435),(191,708167596529302768272017711126),(196,1085494518957351078),(197,1040455772025577647),(198,3947895998188773310511),(199,13355929156955920621615),(200,1135036314217513170),(201,14905419600110310195234),(204,12081004712),(205,8634062633023911026838),(206,1824012830304206920),(207,95664692748331),(208,121510599155912),(210,11806479192865420779552),(211,161630893957126),(216,1747451636638908488),(217,213857293451270),(218,106115557187752),(219,9298167939322576871440),(220,1008911880251736097),(223,833264898855452814),(224,127006882013353),(227,15053106169082507141192),(230,37783101313542317979074592),(232,1080990919330046118),(233,15052993577442018426905),(234,1010265462141132823407404638240),(236,120410953146527),(238,96218006151325),(240,102816619511965),(241,120410952908950),(243,1441220604597805088),(248,4612122917623384473632),(251,126457662546017),(253,105565331324985),(256,1017933376915955893),(257,65590129361329886120231052),(258,103916399558813),(259,267427390608980068933149515790),(260,71032878418063697519427784),(262,102816619536525),(263,38884462676264130927638662805811617806),(268,309519165923766794971609792538),(276,8523382169133892927692),(278,139100771770543),(280,1013431426757615773),(287,126037084298715317290639386),(290,1035930730914758806),(294,106115422871725),(297,123709890822301),(300,7600923335263932358715),(303,534855082268526168386226962446),(304,72844680538322124993282214),(307,11745411121),(310,168228769128466),(311,129208120189132),(312,12282405043),(313,12550840499),(314,12550856883),(316,532359555005559852862892752910),(318,32040223802814887383883816),(320,1008919578711826490),(322,10671595665),(323,117269494144196338226946082),(326,8296297847301297351307029624668192),(327,8117414155484147163281),(330,113812004266154),(335,264946977058585738679398121486),(341,12987070831177367224352),(349,19647258394216945615585302),(351,19647110820264355939172366),(355,1139535512979595432),(356,1085496718316495063),(364,792347518684199853932508037176),(365,120409074057391),(367,309512515282083774287235506190),(375,127005875372078),(376,1080987070502649946),(377,8671010164368804855982),(381,106115422920874),(382,8634004010904221769771),(383,1062970472096981132),(390,37782510941170765540876302),(394,127008023109791),(397,279798327561762288056119066655),(398,94905288935630121780789279),(403,96722588789153246367678496),(405,14508844018487257410486286),(406,8265069192108837552161),(407,1139531116342124698),(422,856725237389661394958237040666),(425,8855364976076176875535),(434,9298240006267967348906),(437,129758144553130),(438,14698602707),(441,1080990369439998064),(444,11812429870),(445,1139539913509396685),(455,4612122918173140287520),(457,1040432130981044275),(458,19647258430245742634549270),(460,123155973857376),(461,1292586425544015904),(464,10671480878),(465,15033966688),(466,1080969473349263407),(472,896306371543924372040243961903),(474,1085494515534741673),(475,19647258394225192691089440),(479,1558361475654434842),(484,12322780866295170981919),(486,747675611052908593),(489,66498484090637877469454481),(493,16376414386),(496,9298167939323516395550),(497,8855491084563197567006),(500,109412398870107956041179215),(501,23879015370789649801011222),(505,1135030263950303325),(506,18136064199188913963900942),(507,14094090329),(510,5111746643766496111482519551737903),(513,16376283314),(518,5111746641952664570115418902356000),(522,837753097937174585),(525,86446239720617418101612558),(533,15772475619),(535,9298212975317508284491),(542,15235440819),(544,1059731987518848873676346228762),(553,554663635604325655665584472097),(559,124259244089494),(560,296760455348854359557454209243388305473567),(562,981886985562218523),(571,1058448729051619497),(572,120410953302170),(574,69823804979442338237890711),(575,8265069173412978876431),(576,1035951072483926080),(578,16980426848),(579,13024266107226715193376),(580,120411020517526),(582,138553633439954),(584,102816619479190),(592,2900067),(593,139103389278421),(594,15705358563),(595,11585361481450796834863),(596,129207382008023),(599,711652308370792478),(600,7932924208287813410846),(606,128107803238554),(607,15772475547),(609,123705662341150),(610,37783101309053012942479389),(614,138554237534383),(616,4612122918173140279328),(620,309512515282083774287235506198),(624,792352958149339777467081490464),(626,127008425853143),(630,1013406134097363089),(632,1040455771018895529),(633,765690009562390577),(637,11621714496409299034126),(638,139104328728720),(641,14508844018487257410519054),(642,13429788193594314162220),(643,69823841746828046554751146),(648,120407261962385),(649,15168348338),(652,8486344548204064129192),(653,1135039063399415980),(658,10552217703737335218207),(660,1017933926738903222),(662,138553633218738),(663,1135031363462176951),(665,4612122917623384465440),(668,134155586724023),(669,103366643867818),(670,102816686727334),(672,9298212958279105437865),(674,129204361674911),(675,14698602667),(677,1058449279075934381),(681,129208120066218),(690,118210050842783),(691,120960977658058),(692,12617998519),(694,102816619511962),(695,129208187412646),(711,15089887040847405711394),(727,3383583),(732,3547423),(734,14647165183078376472610),(735,27808651491859996669722653),(736,3187043),(737,3186983),(738,113811198918822),(739,1080990919330029743),(740,32342123337929554871451679),(746,972895730301067417),(747,132506923163803),(750,3481903),(756,118209782218911),(760,13023964301730452537376),(766,3547457),(769,86441553765684210439553055),(778,3514715),(780,102266997989527),(782,13356005721448725102666),(793,3514721),(802,2974017),(812,1135030266030686301),(819,23879015370781403396653070),(821,14206428078128464511811598),(823,3416445),(886,4612122915974116999197),(887,123159664853081),(916,9298240006267967611082),(923,11806479192865622130720),(924,11806479192865622065184),(925,117661569777777),(1033,1035947771532107803),(1037,15772434639),(1041,1080987066072694873),(1042,10551947470165694996502),(1043,113813010899089),(1045,8264979067335235330075),(1048,3383599),(1050,8855477611151603654824),(1051,3383611),(1052,309517351501898090115840081937),(1058,127008023109834),(1063,15503909071),(1064,1695899),(1069,711652310518538270),(1071,11806425149669892284448),(1077,10551947470165694996494),(1081,1008911880251637793),(1084,968374535870169230),(1091,9298140900131283918875),(1093,1080990916444282979),(1095,129207784669403),(1096,1013428124329910414),(1098,927841589400035343),(1099,131955221250145),(1102,127008761258150),(1104,3383643),(1107,3416379),(1109,86322065391674),(1115,1040432131183337622),(1125,8265123235304366096417),(1137,19647258394225192422604814),(1139,3416411),(1141,127008023109774),(1143,9298212957725321977899),(1146,1040432130981970062),(1148,1035913680564756539),(1151,19647110820264355939139598),(1155,113812004274351),(1157,1035930179481075739),(1158,10551893420373096783894),(1161,94905289007684416478355482),(1169,436899745752383513),(1172,8634085138376321482785),(1175,11142315338119445266446),(1176,19647258394225192691040270),(1183,15772434587),(1185,15772434575),(1191,3481963),(1194,96218677321870),(1195,96218408771726),(1197,3416427),(1210,864770300876283968),(1211,118211594494102),(1216,100616455241779),(1227,119311374598343),(1228,23878683284360327426474001),(1231,104576695564622343550132250),(1233,14765744338),(1239,134702725243050),(1241,1013428125940572305),(1252,9298140877039728304144),(1253,94904624852840169098043423),(1257,1085494518957400233),(1261,138554908508349),(1270,1013430876934185105),(1274,9298140884736309698590),(1289,15839617250),(1299,1878069771875745852),(1300,309517351944682983435171766286),(1307,8043708243427744768027),(1317,129207784521915),(1320,15772278926),(1338,29319808829428677921341469),(1339,11806208973589042167833),(1345,113261912399969),(1348,102816485294234),(1349,1013428126947156118),(1368,1040428282691272873),(1373,139098825031710),(1374,711654512695975969),(1375,19647258443765338347929626),(1376,19647221500734295821754394),(1377,9298023808193931870364),(1381,1035946125889749142),(1386,1040432681274695830),(1388,1040455772025569454),(1389,11806208973588706598929),(1398,129206173646957),(1402,76171182131347190535766170),(1404,6235720156976579199116),(1411,100615380688935),(1414,927843787484307514),(1415,927847083938684992),(1416,1080987069697228864),(1417,927828394320977935),(1418,1008911877231206464),(1422,1008893185533534238),(1423,1080987069696950302),(1426,131956429406390),(1428,7600896314770914394139),(1429,8855274911783164182555),(1430,12987070831177165439005),(1431,1085496717980573866),(1434,117661569523809),(1436,7600923336362504347663),(1440,96768768688283),(1441,837748702038319162),(1448,1008919579114733632),(1456,101716571013289),(1460,842269349196808334),(1469,1080977173152276544),(1470,131956429406352),(1478,1080987069696835680),(1479,117657408643151),(1481,123707943944256),(1487,120960977551517),(1488,12416573609),(1493,71334740847996841953042572),(1499,968374536943952026),(1501,11812593830),(1505,15771877406),(1513,1135020365459718241),(1527,1013406134097330321),(1530,13355924648408021327914),(1535,968375087236792473),(1542,124806650757288),(1544,702640714290946076),(1549,129207314825403),(1556,1080966171660509242),(1557,1040432681274720431),(1561,1040437628540108969),(1562,127004197077022),(1564,8375664084311025746090),(1576,264946977058585753522872246294),(1578,1053944579600277547),(1582,225322920576877649162462814222),(1586,11806425149670160719904),(1603,1441205211435073561),(1611,539769061058762446553242501160),(1614,9298212975316300472413),(1620,32342344752912628957028366),(1622,10551803340134145040398),(1629,8855491099955487432747),(1631,7600896314764337471503),(1648,1134990677303369817),(1649,837753100084912186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x32a029c0a1002d 0x1e600780790392 0x30c10b82ff00e9 0x54403c803b0332) (w 0x4cc029840f06a2 0x24c4398033007e 0x6e4014808f011a 0x14e01b81390122)) (q (w 0x6640a882131755 0x1c403a800f0022 0x23c02984530046 0xcc0498029011a) (w 0x4cc04881b910e6 0x80a008c0370272 0x4cc22981130046 0x32014c8730372))) (q (q (w 0xfc01481a1108a 0x6e401980b7084e 0xdc008842510e6 0x8dc10340298272) (w 0xe9c07f892909ea 0xcb4043800d0aa6 0x9c01280550046 0x3c401f8043017e)) (q (w 0x109c0a880b71196 0x21cc0dc80330842 0x4e401b8011084a 0x13d406a851a80a7) (w 0x24a406783a706e2 0x3400f80df0042 0x21cc0dc80331196 0x84401d8139065a)))) (q (q (q (w 0x1d400780b9017a 0xb9402988eb00e2 0x3c40a880330052 0x108421381b910e6) (w 0x4e40998011084a 0x3e01f8037016e 0x107c21182310031 0x484097809102ea)) (q (w 0x4cc01b800f022e 0x78400b400f8272 0x4609c800f0372 0x6604683010211) (w 0x7a40128af90331 0x39c43980330032 0x3c09c81170372 0x27a008c0110266))) (q (q (w 0x66019841f0462 0x94c234807b00dd 0x1ec00640218936 0x84058802584a6) (w 0x3c09980e70032 0x4e40558121025e 0x39c00c849b0022 0x4cc0558121025e)) (q (w 0x6609c8011001e 0x8405880250935 0x44212800f0266 0x4400c80a70106) (w 0x21a007c0370272 0x934043401184a2 0x865b480868033 0x962dc890d010d))))) (q (q (q (q (w 0xee408083e70339 0x29dc19280ad0926 0xa62f985a10c56 0xb2a019c5f10555) (w 0x112424940379742 0xfe04d80868077 0x89a029c82b0f95 0x2b52037c187030a)) (q (w 0x1c60d780f9037e 0x1c40ae8043041d 0xac41ca8095003e 0x874032801b02ce) (w 0x1d1c1c7875e80f3 0x196401e80790ea2 0x15dc08a81b900ba 0x114402040798752))) (q (q (w 0x43f586e50fbe 0x229c032820f0072 0x177403785b112b6 0x4540dc841b0b6a) (w 0xdbc01a805a8003 0x11f421b83d113a6 0x7c2bb8659028a 0x21c03280010856)) (q (w 0x6e420d85b111ce 0x4041914001822a 0x18413f845d033a 0x1041de845905d6) (w 0x1e043a786db05b2 0x43e687cb0ed2 0x229c2ee85f300de 0x106c2d885b50b5e)))) (q (q (q (w 0x17403c8087009e 0x19408a81b90752 0x25402180708003 0x7c30c852c806b) (w 0x96c5dd40398856 0x11940d783c30d0e 0x30202dc05301ba 0x1dcc343829f0086)) (q (w 0x59c22780390786 0x1d9c3a28779035e 0xe41aa40618ed6 0x6bc0b3818b113a) (w 0x7c43a840398856 0x1e63a3875f05da 0x2361588267057d 0x25434d81b718a1))) (q (q (w 0x10c02380710182 0x6c0b38039011a 0x16c0308079035e 0xe61d4821d0aee) (w 0x97c34383d302b1 0x7c3b983710786 0x118400682e50142 0x221c3b3844f071e)) (q (w 0x14c09b80dd08ca 0x11e02783a9019e 0x1de400f80a108c1 0x1dac3b087670e8a) (w 0x1b1c15c802880a7 0xef418687f719c2 0x1e3c20e82aa8053 0x25405080290d5e)))))) (q (q (q (q (q (w 0xa6315805d003e 0xb7c05082b90281 0x1e0c3dd87e5003e 0xea402980790052) (w 0x267c3b94029809e 0x327426840538ed6 0x14c2e487df0f12 0x17740378029081a)) (q (w 0x16c42da85af11ce 0x13c2bb8047023a 0xea408a8039010e 0x3c02e40018002) (w 0x2eea000c0010053 0x47c04a80f90222 0xe5201cc1af0096 0x3440d982d30102))) (q (q (w 0xef40d881c70072 0xc842f985af106e 0x1f3438c81670562 0x116c22b876905da) (w 0x17cc64340398fb2 0x2840bf86b70b5e 0x36416a4047812a 0x20dc0bf892f0016)) (q (w 0x79c2f985af1062 0x8e41de81b1192e 0x1f4c0ef8931047a 0x21c0278047003e) (w 0xe3c22b845b0072 0x1d3c2bb87d905da 0x1f3438c83a90f72 0x1f2c46587810ed2)))) (q (q (q (w 0x572000c1150002 0x15f4000400b812a 0x13641c9831c8003 0x2c41285b1114e) (w 0xe3a01cc0dd05da 0x1ea2023c7b7021a 0x1edc17680470afa 0x15dc00087650efa)) (q (w 0x1eea000c05d109e 0xa4000404b801e 0x14e2bc87b68003 0x16e17685790fb1) (w 0x10c2d7852500e1 0x37419282bf0be6 0x2b5407c803680c3 0x55440185c9010e))) (q (q (w 0x2bc01980951016 0x45441186c30572 0x1d6c3f087d50eea 0x1c2019c0010f8a) (w 0x1724043803780aa 0x28400f880300df 0x1d6c3e28b7d0066 0x43ea87750f66)) (q (w 0x21c01c81268067 0x1b4401875b0b92 0x1ecc3ba87d50066 0x1c404340338002) (w 0x75c02a88f480f3 0x10ac3ef8b8d17ea 0x502046c5c7093a 0x1f7c15c801f0142))))) (q (q (q (q (w 0x23404385c910be 0x16bc4ad85f30782 0xa0402e88250b62 0x1f7c0378b8c811b) (w 0x23404a801f0782 0x182037c28100ba 0x1acc5dd82b9046e 0xde01b81af0142)) (q (w 0x124c0c9844b0339 0xf1c1e58559056e 0xb9c01b808710be 0xf3c193868d05d2) (w 0x1c543d585f30c56 0x9b40b085e4806f 0x90c4e5818d0102 0x7c3d88071010e))) (q (q (w 0x20940218007012a 0xdc2d7883710d6 0x17403787150f52 0x2a0c3a840078502) (w 0x401982f1000e 0x107c09e8174800f 0x1940bc849b084a 0x222c30e4037819e)) (q (w 0xdc08d85b112b6 0x1dcc1b883c50d0e 0xcc2bc877900da 0x196003800d0002) (w 0xd2420a80a11515 0x32fc12183eb11fe 0xcc08a8065010e 0x1c036877306e2)))) (q (q (q (w 0x10f40a182ca80cb 0x3e445b81d11742 0xefa037c1af15aa 0xd243438411006e) (w 0x184c31283c9078a 0x21c65f824301c6 0xdc4032809500de 0x1c4c3b38773001a)) (q (w 0x401981150eda 0x18201bc00700da 0x29c02a82b9079a 0xf1403786a10142) (w 0x6bc01c85790f92 0xdc00380330002 0x31742bc88ee8073 0x21c121804f0e72))) (q (q (w 0xcc2d785f30072 0xe601b800700da 0x21ac4128035010d 0xd601b80390c06) (w 0x21a01bc2ed00a5 0xb5404a81df00de 0x17cc2d78837104a 0x1e943d88037064e)) (q (w 0x45401a876502fa 0x1c03680330002 0x2eec11b81cc806b 0x15e43ec82ed09ee) (w 0x1b43e98769035e 0x77c02d8930806f 0xdc0438243009e 0xd43d387690fa6))))))) (q (q (q (q (q (q (w 0xd6003806d0066 0x1b3c2bc84c50ebd 0x1d2c3a283710006 0x1b401a87590e9e) (w 0x172003c033000e 0x1e0038033909e 0x2c5201ac2ed024d 0x6c2e4878900da)) (q (w 0x1df43a387610f02 0xcc00080070f16 0x1e0a3804a8003 0x752000c0290001) (w 0xacc2c7803383a6 0xb2402e40378772 0x128c11440398002 0x10ac1bd826f00ba))) (q (q (w 0x12e01c85830002 0x12f2029c0cf157d 0x4d4152856f127e 0x64202ac42b003e) (w 0x10ac23187290296 0x15401c8579111e 0xe621580010096 0x10ac01c85290e99)) (q (w 0xf409240398002 0x1dac2bb86d10ef2 0x23d401286368097 0x151c0138ce30926) (w 0x18c04a80a10892 0x10c4455847903c6 0x402587670eca 0x1d943b58c290ed6)))) (q (q (q (w 0x1340698394804b 0x268a013c1670562 0xc842ac84930892 0x24342d785f30c56) (w 0x15dc01e8027010e 0x12e000836d004a 0x9640948027033d 0x45402587b11652)) (q (w 0x159a025c0250072 0x16bc1b7862b0076 0x21c027811d0cce 0x942bb803d02ba) (w 0xd240f180cf07ee 0xdb402580950822 0x14140c7403b8002 0x193459684a10716))) (q (q (w 0x253c31985c102b2 0x8e414386b30b7a 0xae415a85eb0bda 0x1f416a8abf056e) (w 0x9640ae808703be 0x1eac38a87b10dae 0x78c1fb80cf0076 0xe402580950912)) (q (w 0x41b68521004a 0x28407481e28077 0x59c5d0813f0596 0xe6c486404b86da) (w 0x25dc11480950826 0x11240bd846d08e2 0x1eda02ac36d1346 0x18c197844909a2))))) (q (q (q (q (w 0x12c043805501d2 0x41b680250076 0x2e00580268077 0x21c23f84fb1225) (w 0x45436e80d30016 0x68c335400b85da 0xd444bb84c7012a 0x5ec23f81df09a6)) (q (w 0x2c02589a3010e 0xec3ef85770fca 0x401c811506da 0x8a2005c05d004a) (w 0x11bc0b8846b016a 0x174013c36d1346 0x1124020403b835e 0x1b9c59589a3195a))) (q (q (w 0x13c1e087230fde 0x90c55f4041822a 0x2ca412c87b303be 0x10608a80410f62) (w 0x1041b684731345 0xec043805d06da 0x942c180390002 0x9c3dd403b8016)) (q (w 0x33c0f14027835e 0xcac28187bb012a 0x45423f81df0486 0x21c01385828083) (w 0xec3ef87e10082 0xe400080250016 0x143a68007800e 0x1d32003c0070002)))) (q (q (q (w 0x114003400b800a 0xfd436940078002 0x42bb8055007a 0x1e243b081df0f06) (w 0x45459c877d0072 0x2dec02e80070036 0x11401480070f06 0x1e00387470002)) (q (w 0x400380c900b9 0x1e21284888003 0x1ea012c4510b7d 0x1dc2013c2530462) (w 0x3743e840398002 0x121404487fc8077 0x43ab85770002 0x9f2020c0011002))) (q (q (w 0x319413f82470492 0x229c2f9831d0e72 0x209409485b10b5e 0x11606e82ed09b2) (w 0x1cdc39c80810115 0x229c2f9831d05aa 0x37417685b10b5e 0x4740218a508097)) (q (w 0x1dc202ac0450096 0x7c43ee405b8076 0x15f43e8806185da 0x4c08e40658ee2) (w 0x732009c04f0ffa 0x10e4279836f15da 0x18541e8804303e6 0x12c2208acb023a)))))) (q (q (q (q (q (w 0x1ff43f38045012a 0x21c3e882ed09ba 0x1dc417680650026 0x4020805b0752) (w 0x1ebc3f380548027 0x1943e884dd0ffa 0x402d80130ee2 0x1f0400087570082)) (q (w 0x289c2d840138002 0xbb426c88250aaa 0x1854087848c808b 0x11404a844108be) (w 0x15742be87fd09ee 0x209a022c7d105da 0x1a64043805702de 0x73411b824b0486))) (q (q (w 0x1ebc2be87fd09ee 0x1fec3e88061008a 0xe401d82ed094a 0x1f0400980410002) (w 0x4e00087570002 0x242c3ee802700d1 0x1f040678063029a 0x9e08a80130002)) (q (w 0x14fc25484490ac5 0x9ac09a8403094a 0xdb4453866f05a6 0x25400381408077) (w 0x16c439b811b0572 0x5343ee803b0bea 0xe401387c105da 0x1d5c00980410002)))) (q (q (q (w 0x6a40cc40078002 0x4e15482ad04e2 0x9e1b689770411 0x1e00080070f0d) (w 0x1c00780010f81 0x1e00787c08003 0x225a01cc177010d 0x160401887510afe)) (q (w 0x106018874c8077 0xee018806b0075 0x1d5a020c84f0081 0x21a01dc0310076) (w 0x7cc04340458352 0x15611780868097 0x21a02bc1ef010d 0x164043405b835e))) (q (q (w 0x1860d5808680b3 0x21a031c255010d 0x241c0434065849e 0x1be2a2808680d3) (w 0x1462038c955010d 0x87456c407b843a 0x206558808680fb 0x21a044cb41010d)) (q (w 0x2eec043408b96c2 0x23e5f78086811b 0x21a048cc39010d 0x2edc0434093906a) (w 0x27e2eb80868137 0x21a053c4cd010d 0xb6c04340ab876a 0x2be6158086815b))))) (q (q (q (q (w 0x21a058c261010d 0x1714043407780ee 0x2de0888086816b 0x21a05cc21d0489) (w 0x87423e40bd88ee 0x3060b48086817f 0x21a061c1dd010d 0x141c04340c789da)) (q (w 0x34611680868197 0x3ea069c295010d 0xbc04340d5843a 0x3660758086805f) (w 0xbca06ec957010d 0x17c04340df843a 0x386619808680bf 0x862009c013010d))) (q (q (w 0x2fc00f408788aa 0xec00040bf8856 0xe1c0778af481c7 0xec000870481d3) (w 0x38e071812c81d7 0x54a077c12301d5 0x3ac07787c10146 0x3c442786fa81e3)) (q (w 0x1bea07ac03b0002 0xc5402e40f9801e 0x2c7a078c0f501e2 0x3d601d80f10002) (w 0x1d9207dc0f1112d 0x2afa07fc0f105fa 0x1d9451b80ff04b2 0x2df2080c0f10076)))) (q (q (q (w 0xe8403c4109820a 0x42e051811900f3 0x3ea086c36d1595 0x3c459a80f50216) (w 0x44607881f6821f 0x44e01d80f1161d 0x78a086c0a30219 0x414080825900a6)) (q (w 0xec3b280ff16fa 0x28c00f824301e2 0x3d4087811301f6 0x1e92029c3c10222) (w 0x14e02983c101e2 0x14c3ad810b0f89 0x28c03c40fb81ea 0x42e02987fc81ff))) (q (q (w 0xdc401281090dcd 0x7c3ea88031976 0x1e2c3ad80a303b2 0x3c43d987750076) (w 0x3d4029810b0f8a 0x3ee3ee805381f6 0x1d4407a839900f1 0x2b02084c0fb00a6)) (q (w 0x2df408286dd0166 0x76400f87df03be 0x1eec3f082430146 0xec3c180fb0212) (w 0x3d402987510ed6 0x19141d8405381e2 0xa9a059c2430e72 0xac40d18837094e)))))))) (q (q (q (q (q (q (q (w 0x319404283b70be6 0x2c32042c1df0486 0x43400240f581e2 0x3ee07587c101e2) (w 0xb2a061c1630185 0x1140b582a9020e 0x12c053843d1122 0x15e456583a100de)) (q (w 0x28c04780f10076 0x1be1e280f6808b 0x26c037857900bd 0x23c06180450ff6) (w 0x1f043fe87710146 0x14c07880ef0f5e 0x1442022c0fb01d6 0x129405d405f82da))) (q (q (w 0x28c2448027083e 0x58c2f4402786da 0x3bc3e0805300df 0x2c1c471408f81d6) (w 0x1a64409804905a6 0x23e463285f3106e 0x9c12189b3011e 0x1e1c3fe87710146)) (q (w 0x14c01d87c10f5e 0x3bc075804501e2 0x31c02c80dc804f 0x116013805b00a6) (w 0x17c3c0806d01c9 0x3a202cc975050a 0x14c215806d0af2 0xf8c0e6405f804e)))) (q (q (q (w 0x234386823705da 0x1bd45e1805b0af2 0x14c37887090de6 0x23e013803b0002) (w 0x11403c80a30e75 0x23c01380f10246 0x1d6c07f87c4808b 0x116013808f008a)) (q (w 0x30d437e80b30985 0x1bcc37a86f90192 0x14c07886fb0e12 0x11401d8001004e) (w 0x315406b8abe811f 0x1405f82eb0e9e 0xc3a682430d9e 0x26e01d87470e8a))) (q (q (w 0xec3b080590ef9 0x9c022808f01e2 0x26cc07a405980a6 0x23a053c09b0ece) (w 0x26cc02e405f80be 0x9c022808f0136 0x260416940b380a6 0x17cc47188370346)) (q (w 0xbac56d80d70092 0x126372869b0fa6 0x90c0428185076d 0xbac608408583be) (w 0x90c0808049010a 0x14c0ec80a300de 0x29c02f80b30e76 0x14c078809b00b2))))) (q (q (q (q (w 0x1260478045004e 0xd4c65d80351261 0x7644d9806d074a 0x1d6c3c587750f8a) (w 0xec022808f0092 0xa4013805301e2 0xf8201ac577004f 0x1bec1c78449018a)) (q (w 0x1bd4379870d05da 0xd401d80010dfe 0x407c80270afa 0xee401940018076) (w 0x1160ef89988067 0x126078803b16a1 0x362029c2850001 0x1f4202cc0010146))) (q (q (w 0x1f7401a88010a66 0xec07d87870ee2 0x66201ac0270afa 0x284c43c850b0402) (w 0x10ac25f89d31286 0x17202fc001004e 0x1be00080e303b2 0x2163dd8b8f0f49)) (q (w 0x38c02980f100b2 0x126029804880b3 0x212047c0a3003d 0xbb4023408581e2) (w 0x11e07887650f6e 0xe3c64e80451391 0x11c5a18bd305da 0x20e43ef404581e2)))) (q (q (q (w 0x1dac3d487e50d26 0x124042808f008a 0x15dc078805300b2 0x40718027006a) (w 0x29d436c404580de 0x8dc3dc87670dde 0x2341cc809d0146 0x400d805b00f2)) (q (w 0x1e24047805c8037 0x1d843be87810206 0x600080f10076 0x92024c38f0ef1) (w 0x1bac3ec842f11de 0xff40238049071e 0x196400d800100be 0x15dc0378045007a))) (q (q (w 0xd4078803b01c6 0xa4013857d004e 0x2af409d80768003 0x9cc000401b8002) (w 0x9e1818000804b 0x201ac1eb0001 0x3cc000403d83ea 0x11e0768000808b)) (q (w 0x2024c0e70001 0xb84000405385ba 0x17e184800080b3 0x2037c2e30001) (w 0x15c000407784ea 0x1e6183800080af 0x2042c3050001 0x1244000406980d2)))))) (q (q (q (q (q (w 0x23e4d78000811b 0x203dc07b0001 0x14bc00040218042 0x28e60d80008137) (w 0x2053c5390001 0x14f400040b38a76 0x2fe2a080008177 0x2061c1b50001)) (q (w 0x24400040c58a96 0x31e2b480008123 0x206bca4b0001 0x81400040d98ada) (w 0x6600c800081bb 0x2004c0090001 0xb1c00040ad815a 0x2c6058800081c7))) (q (q (w 0x206dc0db0001 0x2e400040e587e6 0x39e10680008173 0x205ec0bd0001) (w 0xbec000407380e6 0x306060800081d3 0x2075c5650001 0x2a2400040cb8196)) (q (w 0x346068800081db 0x2069c0d30001 0xbc00040d581aa 0xfe01f8000805f) (w 0x2077c1e10001 0x144000402b8056 0x8403881988003 0x27c2c1402181da)))) (q (q (q (w 0x2f4059893f01c6 0x1d5c018804b01b2 0x31c06889da80a3 0x129403b80a70a26) (w 0x1f02028c75700a2 0x276c1ed402f805e 0x1462bc805080e3 0x27e0e581c500a9)) (q (w 0x1d5a038c07100a5 0x1e1a05ec04b01b2 0x4c04a87050576 0xde411b82110122) (w 0x124059808305ca 0x12c3ab8031127e 0x1c2009c0bd019e 0x14403b804b8a26))) (q (q (w 0x15c00984a50eae 0x15c0374013805e 0x2c514874e805f 0x1bc43af87590e96) (w 0x844042804d00d2 0x10c02c803f00f2 0x14600980570042 0x18405a806309f9)) (q (w 0x9402881990102 0x1be02b8013005e 0x1bc2c180031585 0x94028819901c2) (w 0x4c02b8059005e 0x1be07080c280a3 0x70409789970151 0x22c04f80b500c6))))) (q (q (q (q (w 0x2140cc80610102 0x4cc007806f0106 0x15c012805900a2 0x172017c013005e) (w 0x32a43a840398072 0x1bc43ac874b0e9e 0xdac02680690072 0x2dc0218217010a)) (q (w 0x16407680210332 0xbc2be80570156 0x4ac3a740218026 0xbe3af87590e96) (w 0x1342c0801b0745 0x640cc401b8106 0x6600980e101d2 0x8201cc8510041))) (q (q (w 0x1d6a021c0570112 0xf6c013849d005e 0x664012808f00a6 0x124026806300ca) (w 0xe402b80430de2 0x4c01f8021008a 0x21a013c03909fa 0x1d2c3a7874705f2)) (q (w 0x9c3ad875f0eb2 0x33c0248045009a 0xfc02b80190042 0x34a013c0390026) (w 0x10d43a7402f80ae 0x2d4419185f31142 0xb941e880ad01ca 0x9404780530806)))) (q (q (q (w 0x8dc06680110332 0x2ac00c80cf0086 0x4c01385770afa 0x66017802100ae) (w 0x8400c80490035 0x24c27882ee8033 0x1dc02b80ca8037 0x6e00980190036)) (q (w 0x4405780910311 0x16c02b80550162 0x30400980190036 0x4e0af82268023) (w 0x8e411e80370519 0x662f9862b0066 0xa1c2e181a70025 0xacc0d24013847a))) (q (q (w 0xcc31b85fd0026 0x243403f8099012e 0x13c00c85af023a 0x1202009c0191062) (w 0x29400f40198062 0x36200dc74d0eae 0xc6c15f81d7019e 0x90c0048b1d009e)) (q (w 0x13c00a40218022 0x8425780b9018e 0x1ff400480110486 0x36a00ac1171622) (w 0x243408e8095019e 0x4402780090022 0x15e400a40218012 0x5600d857700e6))))))) (q (q (q (q (q (q (w 0xa6c1b28b2f0331 0x2ec063803d035a 0x9621580a70136 0x9e00a801b0f0e) (w 0xc5c11381d701dd 0x31c0cb81950346 0xbe008807b0176 0xc84019c2e5018d)) (q (w 0x17742f9802f0562 0x13c01085b50b5e 0xde01280110012 0xdc01cc0250e09) (w 0x5400d8117004e 0x217c00087c0806f 0x17742f9802f0562 0x13c01085b50b5e))) (q (q (w 0x9c01c80090022 0xdc2be8015004a 0x6c01280070036 0x15dc5924007802a) (w 0x107424382aa802b 0x1aac00280130e9e 0x1d643af87110ea6 0x1d2c00881fb0ea2)) (q (w 0x543a38117000e 0x15dc000401380ba 0x4e00986f0802b 0x28a4367401b8af2) (w 0x1d7c00280030e9e 0x1d2c008804f0eb2 0x1d3400980070036 0x2aea002c6f1002e)))) (q (q (q (w 0x2ea009c009163a 0x217c11282b10346 0x1f1200dc0110486 0x6c00ac0150aee) (w 0x16bc2ee85f301fa 0x44010804f0b6a 0x9e08b80050012 0x4e01380130009)) (q (w 0x1b4c3c0844900cd 0x107459682ab0926 0x4c01587830d5e 0x45c01085af0c56) (w 0x1d43484027800a 0x11400e8023047e 0x1340eb80d9019e 0x68c06e82270302))) (q (q (w 0x8dc12080bb017e 0xb9419083230562 0x16c40158077018e 0x16d42ee85af0be6) (w 0x24008804f0042 0x4c0038027022e 0xb45cf401d800a 0x1343dc844901de)) (q (w 0x1eec59682ab0926 0x16bc315801d0dde 0x4c01581170042 0xf84491401d800a) (w 0x3bc063854705ca 0x12c442d86ed0d92 0x1bfc352802b00ee 0x4c00e86f50df6))))) (q (q (q (q (w 0x75c0254013800a 0x13dc1f484e3093a 0x3243c08b9306e2 0x1e242bc802b0f0e) (w 0x256c009800900ee 0x1400780210b62 0x6a00ec6f5000e 0x16d42d785dd0be6)) (q (w 0x240088021009e 0x13dc01981cc8037 0x6c38385790056 0x15f4000801d0486) (w 0x1c0028011001e 0x48c002c05d0026 0x14075805c800f 0x1e4278005800e))) (q (q (w 0x141d480090ead 0xea4004874d000e 0x1e2c08005800a 0x15fc00083c10745) (w 0x14018874d000a 0x1c00280310e96 0xc43ab80050082 0xdb40514005800a)) (q (w 0xdbc1f540078e9a 0x1d6c06f8a82801f 0x1d5c008874d0ea2 0xea400d8b108027) (w 0x1cc1b98b1f0012 0x160c00980090752 0xd2400780d68027 0x1d2c00f809500fa)))) (q (q (q (w 0x206c21580110e9a 0x3e37887570856 0xd428584e10031 0xaf404d8c0d01ce) (w 0x17cc01782b10586 0x13c2da85af0bba 0x2400280110042 0x3c0098577004a)) (q (w 0x3c2bb80250e0a 0x4e2bc800f8026 0x3c003806d0ead 0x85c2708786800f) (w 0x30340738035018a 0xac416182bd0136 0x16bc2ee85f3005e 0x14010804f0b6a))) (q (q (w 0x1c1401280110012 0x1e0038013004a 0xf4077400f802e 0x1e0038083001e) (w 0x15dc3a8806b112d 0x1a14067828e801f 0x22543a583c3053e 0x213c22780050022)) (q (w 0x1b3c3a6874f09ca 0x113c1c782e505f2 0x1d443ac875f0e9e 0x1c007800b0e8e) (w 0xf0455d400b8eae 0x2e00586f0801f 0x52009c15b0011 0x4e00580130036)))))) (q (q (q (q (w 0x14050819b0119 0x6602e801580ee 0xdc422780a104f1 0x1e243c0805d0556) (w 0x594190401d8f06 0x2ffc06d82b10092 0x17403b80050142 0x4c0158019003a)) (q (w 0x13c2d785f30c56 0x2400380050042 0x1bea009c0110016 0x3c0044019802a) (w 0x27d4019838e801f 0x1bfc00c800f0056 0x1c00580130dea 0x31a007c0170017))) (q (q (w 0x2c041800f00be 0x1416180be8027 0x4e0098007001e 0x2c04180dd018d) (w 0x15e4005c013001e 0x2c064874c801f 0x213c00689ec8027 0x4c0058005084a)) (q (w 0x28a400186ce801b 0x1d643a7875f0e96 0x44427800d1626 0x4c007800b000e) (w 0x5c37887570e9a 0x6c067834c8007 0x5400080db0816 0x239c02e84250142)))) (q (q (w 0x2c00280210b62 0xc00483a9000e 0x6005857d0052 0x175404684c10135) (w 0x10940508bff0af2 0xc37d8077000a 0x352000c0010016 0x425285790a5a)) (q (w 0x1c005800300ee 0xe09180018022 0xc04e804701b5 0x1d80050002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h40 h59 h60 h69 h95 h124 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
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
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u51 := (R u63 (R u60 (R u59 Z3023 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4157 u51 51),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1089 18),Z2198,Z3632⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2375,Z3898⟩,⟨Z711,Z1532,Z2776,Z3973⟩,⟨Z826,Z1892,(R u128 (R u127 Z3300 127) 128),Z4069⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1151 u31 31) u55 55),Z2253,Z3738⟩,⟨Z548,Z1370,(R (R Z2512 u51 51) u57 57),Z3917⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2859,Z4007⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1948 98),Z3432,(R Z4097 u57 57)⟩⟩,⟨⟨Z293,Z1190,(R (R Z2323 u111 111) u125 125),Z3799⟩,⟨Z611,Z1426,Z2636,Z3935⟩,⟨Z784,(R u98 Z1737 98),(R u60 Z2977 60),(R Z4031 u57 57)⟩,⟨(R u82 Z997 82),(R u40 Z2019 40),Z3493,(R (R Z4118 u43 43) u51 51)⟩⟩,⟨⟨(R u69 Z341 69),Z1225,Z2351,Z3854⟩,⟨(R u69 Z646 69),(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3954⟩,⟨Z806,(R u98 Z1827 98),(R (R Z3199 u61 61) u64 64),Z4050⟩,⟨(R Z1044 u5 5),Z2117,Z3543,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4162 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),Z2379,Z3903⟩,⟨Z718,Z1536,Z2782,Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1899 u97 97),Z3323,Z4074⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1156,Z2262,Z3756⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1390 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3922⟩,⟨(R Z772 u111 111),(R u128 Z1647 128),(R u128 Z2896 128),Z4018⟩,⟨Z948,Z1958,Z3451,Z4105⟩⟩,⟨⟨Z310,Z1200,Z2329,Z3806⟩,⟨Z615,(R Z1442 u124 124),(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨Z788,Z1746,Z2998,(R Z4036 u27 27)⟩,⟨(R u82 Z1007 82),(R u40 Z2026 40),Z3500,(R Z4123 u43 43)⟩⟩,⟨⟨Z380,Z1234,Z2359,Z3866⟩,⟨(R u69 Z653 69),Z1502,Z2736,(R Z3958 u57 57)⟩,⟨Z810,(R u98 Z1840 98),(R u128 Z3216 128),Z4055⟩,⟨(R u69 Z1057 69),(R u34 Z2137 34),Z3591,(R Z4142 u51 51)⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3684⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1323 82),(R u40 Z2446 40),Z3908⟩,⟨Z722,Z1546,Z2789,(R Z3983 u27 27)⟩,⟨(R u18 Z894 18),(R u34 Z1912 34),Z3335,Z4079⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z1179 u95 95) u119 119),Z2276,Z3761⟩,⟨Z593,Z1394,(R u34 (R u18 Z2560 18) 34),Z3926⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1653 u95 95),Z2946,(R Z4023 u43 43)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2006 u104 104) u111 111),Z3462,Z4109⟩⟩,⟨⟨(R Z323 u5 5),Z1212,Z2333,Z3817⟩,⟨Z619,(R (R Z1469 u31 31) u61 61),(R Z2670 u51 51),Z3945⟩,⟨Z792,Z1780,(R u60 (R u59 Z3073 59) 60),(R Z4041 u27 27)⟩,⟨(R u82 Z1011 82),Z2064,Z3524,(R Z4127 u51 51)⟩⟩,⟨⟨(R Z401 u104 104),Z1265,Z2364,Z3875⟩,⟨Z660,Z1509,(R Z2751 u125 125),(R Z3964 u27 27)⟩,⟨Z814,Z1866,Z3221,(R Z4059 u51 51)⟩,⟨Z1064,(R u98 Z2152 98),Z3613,Z4146⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1121 82),(R u60 Z2240 60),Z3704⟩,⟨Z517,(R u82 Z1331 82),(R u128 Z2480 128),(R Z3912 u51 51)⟩,⟨Z735,Z1606,Z2800,Z3997⟩,⟨(R u82 Z909 82),(R u34 Z1922 34),Z3378,Z4088⟩⟩,⟨⟨(R u69 Z281 69),Z1184,(R (R Z2302 u47 47) u61 61),Z3765⟩,⟨Z600,(R u60 Z1413 60),(R u98 (R u82 Z2586 82) 98),Z3931⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4027⟩,⟨(R u18 Z971 18),(R u40 Z2013 40),Z3467,(R Z4114 u43 43)⟩⟩,⟨⟨Z334,Z1216,Z2342,Z3829⟩,⟨Z630,Z1479,Z2696,(R Z3950 u43 43)⟩,⟨Z796,(R (R Z1796 u67 67) u97 97),(R u60 (R u59 Z3081 59) 60),(R Z4045 u27 27)⟩,⟨Z1025,Z2096,Z3538,Z4132⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1285 u73 73) u81 81),Z2369,Z3881⟩,⟨Z694,Z1516,Z2757,Z3969⟩,⟨Z818,(R u69 Z1882 69),(R u128 (R u127 Z3293 127) 128),Z4064⟩,⟨(R u18 Z1077 18),(R u98 Z2160 98),Z3617,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4158,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z1094 18),Z2200,Z3635⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2376,Z3900⟩,⟨Z713,Z1533,Z2778,Z3974⟩,⟨Z829,(R u69 Z1893 69),(R u128 (R Z3316 u124 124) 128),Z4070⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1153 u31 31) u55 55),Z2254,Z3739⟩,⟨Z557,Z1375,Z2525,Z3918⟩,⟨Z751,(R (R Z1630 u31 31) u64 64),(R u40 Z2871 40),Z4009⟩,⟨Z917,(R u98 Z1949 98),Z3434,Z4101⟩⟩,⟨⟨Z300,Z1191,(R (R Z2325 u111 111) u125 125),Z3800⟩,⟨Z612,Z1428,(R (R Z2641 u119 119) u123 123),Z3936⟩,⟨Z785,(R u98 Z1739 98),(R u60 Z2978 60),Z4033⟩,⟨(R u82 Z998 82),(R u40 Z2020 40),Z3495,(R Z4119 u43 43)⟩⟩,⟨⟨(R u69 Z342 69),Z1227,Z2356,Z3858⟩,⟨Z647,(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z3955 u51 51)⟩,⟨Z807,(R u98 Z1828 98),(R (R Z3200 u61 61) u64 64),Z4051⟩,⟨(R Z1046 u5 5),(R u34 Z2125 34),Z3553,(R Z4138 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3668⟩,⟨Z459,(R u82 Z1316 82),Z2380,Z3904⟩,⟨Z719,Z1538,Z2783,(R Z3978 u57 57)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z3325,Z4075⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1161,Z2267,Z3758⟩,⟨Z565,(R Z1391 u123 123),Z2541,(R Z3923 u27 27)⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 Z1648 128),(R u128 Z2900 128),Z4019⟩,⟨Z950,(R (R Z1984 u47 47) u55 55),Z3452,Z4106⟩⟩,⟨⟨Z318,Z1202,Z2330,Z3809⟩,⟨Z616,(R Z1446 u124 124),Z2647,Z3941⟩,⟨Z789,(R (R Z1770 u43 43) u51 51),Z3001,(R Z4038 u27 27)⟩,⟨(R u82 Z1008 82),(R u40 Z2028 40),Z3505,Z4124⟩⟩,⟨⟨Z385,Z1235,Z2361,Z3868⟩,⟨Z654,Z1503,(R (R Z2747 u119 119) u125 125),Z3960⟩,⟨Z811,(R u98 Z1841 98),(R u128 Z3217 128),Z4056⟩,⟨Z1058,(R u98 Z2145 98),Z3594,Z4143⟩⟩⟩,⟨⟨⟨Z186,(R u82 Z1115 82),Z2223,Z3688⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1325 82),(R (R Z2458 u47 47) u64 64),Z3909⟩,⟨Z723,Z1548,Z2793,Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1916 34) 40),Z3337,(R Z4081 u43 43)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1180 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3762⟩,⟨Z594,Z1406,(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2948,Z4024⟩,⟨(R (R Z966 u67 67) u81 81),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3463,Z4110⟩⟩,⟨⟨(R u69 Z328 69),Z1213,Z2335,Z3823⟩,⟨Z621,(R (R Z1470 u31 31) u61 61),Z2679,Z3946⟩,⟨Z793,Z1789,(R u60 (R u59 Z3074 59) 60),(R Z4042 u27 27)⟩,⟨(R u82 Z1012 82),(R (R Z2088 u43 43) u57 57),Z3525,Z4128⟩⟩,⟨⟨(R Z402 u104 104),Z1268,Z2365,Z3877⟩,⟨(R u69 Z664 69),Z1510,(R (R Z2752 u119 119) u125 125),Z3965⟩,⟨Z815,(R Z1874 u5 5),Z3222,Z4060⟩,⟨(R u69 Z1065 69),(R u98 Z2154 98),Z3614,(R Z4147 u57 57)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1126,Z2241,Z3706⟩,⟨(R (R Z536 u27 27) u43 43),(R u82 Z1332 82),(R (R Z2483 u104 104) u111 111),Z3913⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,Z2801,Z3999⟩,⟨(R u82 Z910 82),(R u34 Z1924 34),Z3382,(R Z4091 u51 51)⟩⟩,⟨⟨(R u69 Z282 69),Z1186,Z2307,Z3769⟩,⟨Z605,Z1421,(R u98 (R u82 Z2587 82) 98),Z3932⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),(R (R Z2961 u123 123) u125 125),(R Z4028 u51 51)⟩,⟨(R u18 Z972 18),(R u40 Z2014 40),Z3488,(R Z4115 u43 43)⟩⟩,⟨⟨Z335,Z1218,Z2343,Z3830⟩,⟨Z631,Z1481,(R Z2699 u124 124),Z3951⟩,⟨Z797,Z1799,(R (R u60 Z3097 60) u64 64),(R Z4046 u27 27)⟩,⟨Z1027,Z2102,Z3539,Z4134⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1286 u73 73) u81 81),Z2370,Z3895⟩,⟨Z695,Z1527,Z2762,(R Z3970 u43 43)⟩,⟨Z819,Z1886,(R u128 (R u127 Z3294 127) 128),Z4065⟩,⟨(R u18 Z1081 18),(R u98 Z2161 98),Z3618,(R Z4153 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4159 u57 57),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1095 18),Z2205,Z3639⟩,⟨(R u1 Z423 1),(R u18 Z1302 18),Z2377,(R Z3901 u27 27)⟩,⟨Z716,Z1534,Z2779,(R Z3975 u51 51)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u69 Z1894 69),Z3317,Z4072⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1154 u31 31) u55 55),Z2256,Z3741⟩,⟨(R (R Z559 u67 67) u73 73),Z1381,(R (R Z2537 u81 81) u97 97),Z3919⟩,⟨Z752,(R (R Z1631 u31 31) u64 64),Z2872,(R Z4011 u57 57)⟩,⟨Z923,(R u98 Z1950 98),Z3437,(R Z4103 u43 43)⟩⟩,⟨⟨Z308,Z1192,(R (R Z2326 u111 111) u125 125),Z3801⟩,⟨Z613,Z1432,(R (R Z2642 u119 119) u123 123),(R Z3937 u57 57)⟩,⟨Z786,(R u98 Z1740 98),(R Z2990 u57 57),(R Z4034 u27 27)⟩,⟨(R u82 Z999 82),(R u40 Z2021 40),Z3496,(R Z4120 u43 43)⟩⟩,⟨⟨Z346,Z1230,Z2357,Z3860⟩,⟨Z648,Z1500,(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨Z808,(R u98 Z1829 98),(R (R Z3201 u61 61) u64 64),Z4053⟩,⟨Z1051,(R u34 Z2132 34),Z3560,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4166 u57 57),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),(R Z2220 u123 123),Z3680⟩,⟨Z497,(R u82 Z1319 82),Z2381,Z3906⟩,⟨Z720,Z1540,Z2787,Z3980⟩,⟨(R u18 Z887 18),(R u40 (R u34 Z1906 34) 40),Z3327,(R Z4076 u57 57)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R Z1176 u95 95),(R Z2270 u124 124),Z3759⟩,⟨Z588,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨(R (R Z774 u95 95) u111 111),(R u128 Z1650 128),(R u128 Z2903 128),Z4020⟩,⟨Z952,Z1997,Z3456,Z4107⟩⟩,⟨⟨Z319,Z1210,Z2331,Z3813⟩,⟨Z617,Z1447,(R u60 Z2664 60),Z3943⟩,⟨Z790,Z1777,(R Z3015 u124 124),(R (R Z4039 u27 27) u43 43)⟩,⟨(R u82 Z1009 82),(R u40 Z2029 40),Z3506,Z4125⟩⟩,⟨⟨Z391,(R (R Z1259 u27 27) u57 57),Z2362,Z3873⟩,⟨(R u69 Z658 69),Z1504,(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨Z812,(R Z1850 u104 104),(R u128 Z3218 128),Z4057⟩,⟨(R u69 Z1059 69),(R u98 Z2148 98),Z3595,Z4144⟩⟩⟩,⟨⟨⟨Z187,(R u82 Z1119 82),(R u60 Z2235 60),Z3697⟩,⟨Z512,(R u82 Z1328 82),(R u128 Z2473 128),Z3910⟩,⟨Z724,Z1551,Z2794,Z3993⟩,⟨(R u82 Z906 82),(R u40 (R u34 Z1917 34) 40),Z3339,Z4083⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1181 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3763⟩,⟨Z595,(R u60 Z1407 60),(R u98 (R u82 Z2577 82) 98),(R Z3929 u43 43)⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),Z2958,Z4025⟩,⟨(R (R Z967 u67 67) u81 81),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3464,(R Z4111 u57 57)⟩⟩,⟨⟨(R u69 Z329 69),Z1214,Z2339,Z3826⟩,⟨Z622,(R (R Z1471 u31 31) u61 61),Z2680,Z3947⟩,⟨Z794,(R (R Z1794 u67 67) u97 97),(R u60 (R u59 Z3075 59) 60),(R Z4043 u27 27)⟩,⟨Z1021,Z2091,Z3528,Z4129⟩⟩,⟨⟨(R Z403 u104 104),Z1274,Z2367,Z3878⟩,⟨(R Z667 u73 73),Z1513,Z2753,Z3966⟩,⟨Z816,Z1880,(R Z3228 u125 125),Z4061⟩,⟨(R u69 Z1069 69),(R u98 Z2157 98),Z3615,(R Z4148 u57 57)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1129,(R u60 Z2242 60),Z3733⟩,⟨Z544,(R u82 Z1334 82),Z2488,Z3914⟩,⟨(R (R Z748 u31 31) u47 47),Z1623,Z2804,Z4002⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z3422,Z4093⟩⟩,⟨⟨Z287,Z1187,Z2309,Z3773⟩,⟨Z606,Z1423,Z2623,Z3933⟩,⟨Z782,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z4029⟩,⟨(R u18 Z981 18),(R u40 Z2016 40),Z3489,(R Z4116 u43 43)⟩⟩,⟨⟨Z336,Z1222,Z2344,Z3832⟩,⟨Z634,(R (R Z1495 u95 95) u125 125),Z2700,Z3952⟩,⟨Z804,(R u40 (R u34 Z1810 34) 40),Z3177,(R (R Z4047 u27 27) u57 57)⟩,⟨Z1032,(R (R Z2112 u73 73) u97 97),Z3540,(R Z4135 u51 51)⟩⟩,⟨⟨(R u1 Z411 1),Z1288,Z2371,Z3896⟩,⟨Z701,Z1528,Z2767,Z3971⟩,⟨Z820,(R u69 Z1887 69),(R u128 (R u127 Z3298 127) 128),Z4067⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z3619,(R Z4154 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4161,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1100,Z2211,Z3641⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),Z2378,Z3902⟩,⟨Z717,Z1535,Z2781,Z3976⟩,⟨(R u18 (R u1 Z836 1) 18),(R u69 Z1898 69),Z3318,(R Z4073 u51 51)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1155 u31 31) u55 55),Z2258,Z3745⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1389 u95 95) u123 123),(R (R Z2538 u81 81) u97 97),Z3920⟩,⟨(R Z771 u95 95),(R u128 Z1645 128),(R (R Z2881 u55 55) u64 64),(R Z4017 u27 27)⟩,⟨(R (R Z941 u27 27) u51 51),(R Z1955 u104 104),Z3439,Z4104⟩⟩,⟨⟨Z309,Z1197,(R (R Z2328 u111 111) u125 125),Z3803⟩,⟨Z614,Z1437,(R (R Z2645 u119 119) u123 123),Z3939⟩,⟨Z787,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2997,(R Z4035 u27 27)⟩,⟨(R u82 Z1000 82),(R u40 Z2025 40),Z3498,(R (R Z4121 u43 43) u57 57)⟩⟩,⟨⟨Z353,Z1231,Z2358,Z3861⟩,⟨(R u69 Z652 69),Z1501,Z2733,Z3957⟩,⟨Z809,(R u98 Z1839 98),(R u128 Z3214 128),(R Z4054 u43 43)⟩,⟨(R u69 Z1052 69),(R u34 Z2135 34),Z3589,(R Z4141 u51 51)⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3682⟩,⟨Z498,(R u82 Z1322 82),Z2435,(R Z3907 u43 43)⟩,⟨Z721,Z1545,Z2788,Z3981⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z3328,Z4078⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1177 u95 95) u119 119),(R Z2275 u124 124),Z3760⟩,⟨Z590,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3925⟩,⟨(R (R Z775 u95 95) u111 111),(R u128 Z1651 128),(R (R Z2908 u104 104) u119 119),Z4022⟩,⟨Z961,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3460,(R Z4108 u51 51)⟩⟩,⟨⟨Z320,Z1211,Z2332,Z3816⟩,⟨Z618,Z1455,(R u60 Z2665 60),(R Z3944 u27 27)⟩,⟨Z791,Z1778,(R Z3017 u124 124),(R Z4040 u27 27)⟩,⟨(R u82 Z1010 82),(R u40 Z2031 40),Z3521,Z4126⟩⟩,⟨⟨Z400,Z1262,Z2363,Z3874⟩,⟨(R u69 Z659 69),Z1507,(R (R Z2750 u119 119) u125 125),Z3963⟩,⟨Z813,Z1852,(R u128 Z3219 128),Z4058⟩,⟨(R u69 Z1063 69),(R u98 Z2151 98),Z3596,Z4145⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1120 82),Z2236,Z3703⟩,⟨Z513,(R u82 Z1329 82),(R u128 Z2477 128),Z3911⟩,⟨Z726,Z1552,Z2795,(R Z3995 u43 43)⟩,⟨(R u82 Z907 82),(R u40 (R u34 Z1918 34) 40),Z3341,Z4085⟩⟩,⟨⟨(R u69 Z277 69),Z1182,(R (R Z2300 u47 47) u61 61),Z3764⟩,⟨Z599,(R u60 Z1412 60),(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4026⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z3465,Z4113⟩⟩,⟨⟨(R u69 Z330 69),Z1215,Z2341,Z3827⟩,⟨Z628,(R (R Z1473 u31 31) u61 61),Z2683,Z3949⟩,⟨Z795,(R (R Z1795 u67 67) u97 97),(R u60 (R u59 Z3080 59) 60),(R (R Z4044 u27 27) u51 51)⟩,⟨Z1023,Z2093,Z3536,(R Z4130 u57 57)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1282 u73 73) u81 81),Z2368,Z3879⟩,⟨Z671,Z1515,Z2755,Z3967⟩,⟨Z817,Z1881,(R u128 (R u127 Z3292 127) 128),(R Z4062 u57 57)⟩,⟨Z1076,(R u98 Z2158 98),Z3616,Z4151⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1132,Z2250,Z3735⟩,⟨Z545,Z1369,(R Z2511 u51 51),(R Z3915 u57 57)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2805,(R Z4005 u51 51)⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),Z3427,Z4095⟩⟩,⟨⟨Z288,Z1189,Z2311,Z3774⟩,⟨Z607,Z1425,Z2630,(R Z3934 u51 51)⟩,⟨Z783,(R u98 Z1736 98),Z2965,Z4030⟩,⟨(R u18 Z982 18),(R u40 Z2017 40),Z3491,(R Z4117 u43 43)⟩⟩,⟨⟨(R u69 Z340 69),Z1224,Z2345,Z3842⟩,⟨Z637,(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3953⟩,⟨Z805,(R u40 (R u34 Z1812 34) 40),(R (R Z3198 u61 61) u64 64),(R Z4049 u27 27)⟩,⟨Z1038,(R (R Z2115 u73 73) u97 97),Z3542,Z4136⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1290 18),Z2374,Z3897⟩,⟨Z707,Z1529,Z2768,Z3972⟩,⟨Z821,(R u69 Z1888 69),(R u128 (R u127 Z3299 127) 128),(R Z4068 u43 43)⟩,⟨(R u18 Z1088 18),Z2166,Z3620,(R (R Z4155 u51 51) u57 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
