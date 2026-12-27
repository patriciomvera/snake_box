import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2521467 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4362543129) (lf 7583965233) (lf 141838208024582)) (node (lf 12013756563) (lf 5973286983) (lf 3440955) (lf 12013756563)) (node (lf 10671562897) (lf 132506252353681) (lf 85771570872336) (lf 10671562897)) (node (lf 15906250925) (lf 139103053766813) (lf 1785946) (lf 15906250925))) (node (node (lf 13355901063) (lf 103366643761306) (lf 16913440980) (lf 13355901063)) (node (lf 87421443301511) (lf 981897982156300426) (lf 3342663) (lf 87421443301511)) (node (lf 1008893188419813520) (lf 14832804051) (lf 123155503644696) (lf 1008893188419813520)) (node (lf 96768768655502) (lf 123709823844560) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 17043571204107) (lf 139100906021037) (lf 3350935) (lf 17043571204107)) (node (lf 87421711769747) (lf 5302214727) (lf 3408225) (lf 87421711769747)) (node (lf 12416524455) (lf 123159866671304) (lf 102265185058846) (lf 12416524455)) (node (lf 132503030849681) (lf 131957033337000) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113811198828687) (lf 630857) (lf 3227941) (lf 113811198828687)) (node (lf 8043492070650799079562) (lf 62128917192783) (lf 3391859) (lf 8043492070650799079562)) (node (lf 129205167022219) (lf 53332555817045) (lf 1523770) (lf 129205167022219)) (node (lf 7852204085) (lf 132507057873069) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 9799024774) (lf 33539064422427) (lf 132506789224625) (lf 9799024774)) (node (lf 117108257235091) (lf 13490512009) (lf 3350935) (lf 117108257235091)) (node (lf 15100797073) (lf 1728595) (lf 113259361976336) (lf 15100797073)) (node (lf 3288719403) (lf 139103053652125) (lf 1835104) (lf 3288719403))) (node (node (lf 900812294115631238) (lf 35738222026797) (lf 68727329235005) (lf 900812294115631238)) (node (lf 48932092846101) (lf 6241787981) (lf 3457359) (lf 48932092846101)) (node (lf 1417385) (lf 16443482325) (lf 138548666662936) (lf 1417385)) (node (lf 35737416622121) (lf 1908963) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 43433863553039) (lf 139101174472861) (lf 3383707) (lf 43433863553039)) (node (lf 102814874558611) (lf 114912858300615) (lf 3539297) (lf 102814874558611)) (node (lf 11879653513) (lf 1558296054712647754) (lf 131951999451166) (lf 11879653513)) (node (lf 132503030800529) (lf 130307900137643) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 10035389090457605750796) (lf 1745101) (lf 3211559) (lf 10035389090457605750796)) (node (lf 14832607389) (lf 53331750363153) (lf 3342709) (lf 14832607389)) (node (lf 1053944578930204810) (lf 68725718605853) (lf 128655746220096) (lf 1053944578930204810)) (node (lf 16443154611) (lf 139104396091565) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 4764917767) (lf 1414163272302936090) (lf 132506990543024) (lf 4764917767)) (node (lf 2080579607) (lf 8560262142083443769480) (lf 3473729) (lf 2080579607)) (node (lf 12953297041) (lf 120410819158163) (lf 131951059927056) (lf 12953297041)) (node (lf 3154468879) (lf 9298167940976408625308) (lf 138554169589866) (lf 3154468879))) (node (node (lf 10403045515) (lf 68723839311901) (lf 139104597409980) (lf 10403045515)) (node (lf 32437673631771) (lf 15906480331) (lf 3490135) (lf 32437673631771)) (node (lf 1368103) (lf 188022394503190) (lf 113260167282716) (lf 1368103)) (node (lf 62126769446929) (lf 15637995687) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 35738222010417) (lf 3522845) (lf 96216999387271)) (node (lf 120409073885339) (lf 114363102478534) (lf 3342691) (lf 120409073885339)) (node (lf 58827831894059) (lf 121510733373595) (lf 123156980039726) (lf 58827831894059)) (node (lf 8855301943827363070096) (lf 129758144315562) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 5570207763) (lf 5302181895) (lf 3326251) (lf 5570207763)) (node (lf 157232243326990) (lf 123709085573321) (lf 3219847) (lf 157232243326990)) (node (lf 3020251149) (lf 123709890978005) (lf 119860592590926) (lf 3020251149)) (node (lf 9002857885867424759956) (lf 925803) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 10134610055) (lf 102816351084699) (lf 203416228479026) (lf 10134610055)) (node (lf 2080563207) (lf 129206509478091) (lf 3178821) (lf 2080563207)) (node (lf 15100747921) (lf 6241853525) (lf 86871619387416) (lf 15100747921)) (node (lf 97318524477583) (lf 193520556802128) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 13624369291) (lf 139101174472891) (lf 3187075) (lf 13624369291)) (node (lf 32437673615379) (lf 1695823) (lf 3490139) (lf 32437673615379)) (node (lf 95668787273862) (lf 6510288969) (lf 131951865233436) (lf 95668787273862)) (node (lf 106114751783081) (lf 1630375) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 113811198697611) (lf 175926222979120) (lf 3490079) (lf 113811198697611)) (node (lf 120407194820747) (lf 113813011087502) (lf 3244399) (lf 120407194820747)) (node (lf 129205167038635) (lf 120960977617050) (lf 105565599039546) (lf 129205167038635)) (node (lf 12081062034) (lf 68726792233005) (lf 12081062034) (lf 12081062034))) (node (node (lf 14161191059) (lf 13490512007) (lf 3506487) (lf 14161191059)) (node (lf 10671595673) (lf 132505178595473) (lf 3506557) (lf 10671595673)) (node (lf 11879686315) (lf 139103053766869) (lf 1687630) (lf 11879686315)) (node (lf 170427658059798) (lf 876591) (lf 170427658059798) (lf 170427658059798))))) (node (node (node (node (lf 1138823) (lf 106115288703129) (lf 132507057856721) (lf 1138823)) (node (lf 14161240211) (lf 14027399367) (lf 3473723) (lf 14161240211)) (node (lf 12953313433) (lf 8265082710607389065360) (lf 86871082516496) (lf 12953313433)) (node (lf 15906349229) (lf 139103322218709) (lf 138553095848026) (lf 15906349229))) (node (node (lf 13356032135) (lf 102816283967642) (lf 16913440948) (lf 13356032135)) (node (lf 83573018345606) (lf 1053962173263995018) (lf 3162443) (lf 83573018345606)) (node (lf 1008911880251736208) (lf 16443416787) (lf 128653061865496) (lf 1008911880251736208)) (node (lf 96218677297294) (lf 1859683) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 17043571204103) (lf 139100906021021) (lf 3449251) (lf 17043571204103)) (node (lf 87421711769739) (lf 5302214671) (lf 3440993) (lf 87421711769739)) (node (lf 11342766217) (lf 123159866671256) (lf 113260301500446) (lf 11342766217)) (node (lf 132504104607917) (lf 1925227) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 6420178585566483398790) (lf 178126521466952) (lf 3260709) (lf 6420178585566483398790)) (node (lf 10478164998020038606868) (lf 53331750412305) (lf 3424627) (lf 10478164998020038606868)) (node (lf 837765199746654346) (lf 53332555817037) (lf 138550948364346) (lf 837765199746654346)) (node (lf 12416622771) (lf 139104127639757) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 2617368583) (lf 32439015923739) (lf 132506990739664) (lf 2617368583)) (node (lf 117108525703317) (lf 14564335817) (lf 3375425) (lf 117108525703317)) (node (lf 15101075615) (lf 696403) (lf 119856431841296) (lf 15101075615)) (node (lf 3288719399) (lf 8265136760400524181660) (lf 138553498501216) (lf 3288719399))) (node (node (lf 2885902347) (lf 35738222026781) (lf 1711436585662906428) (lf 2885902347)) (node (lf 14564139161) (lf 7315529805) (lf 3359063) (lf 14564139161)) (node (lf 1482921) (lf 9003002018649834406036) (lf 86871887822876) (lf 1482921)) (node (lf 35737416622097) (lf 15638225095) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 43432789794823) (lf 139100905971869) (lf 3178765) (lf 43432789794823)) (node (lf 120407060603027) (lf 114912858300559) (lf 3162467) (lf 120407060603027)) (node (lf 15637815465) (lf 1558296054712647706) (lf 1294366) (lf 15637815465)) (node (lf 132504104607889) (lf 129207851638955) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 10035389090457605750792) (lf 14228750536) (lf 3309863) (lf 10035389090457605750792)) (node (lf 1302559) (lf 62128917192721) (lf 3252619) (lf 1302559)) (node (lf 1417261) (lf 68725987057749) (lf 131954281152576) (lf 1417261)) (node (lf 12685090997) (lf 1080994218401956012) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 4765048839) (lf 1414162721943142426) (lf 132506722107568) (lf 4765048839)) (node (lf 204823) (lf 1663051) (lf 3506497) (lf 204823)) (node (lf 15100780689) (lf 14228807826) (lf 1179664) (lf 15100780689)) (node (lf 3154436111) (lf 1843297) (lf 1966192) (lf 3154436111))) (node (node (lf 11476787339) (lf 106115557187765) (lf 139104597278908) (lf 11476787339)) (node (lf 50029859676187) (lf 14832771277) (lf 3539287) (lf 50029859676187)) (node (lf 1324083581899038726) (lf 188021991850006) (lf 119857237147676) (lf 1324083581899038726)) (node (lf 91882494582086001678942224) (lf 1859783) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 113810124972175) (lf 1441187618913452080) (lf 3359007) (lf 113810124972175)) (node (lf 102815008776339) (lf 936862535504150670) (lf 3309933) (lf 102815008776339)) (node (lf 10994736874783114616842) (lf 120410684874907) (lf 128654538260526) (lf 10994736874783114616842)) (node (lf 1466419) (lf 129207784521898) (lf 1466419) (lf 1466419))) (node (node (lf 1812127763) (lf 1468216364308684806) (lf 3211569) (lf 1812127763)) (node (lf 1288046537603203086) (lf 132505178595529) (lf 3375485) (lf 1288046537603203086)) (node (lf 7315234859) (lf 123709890977997) (lf 123159127523406) (lf 7315234859)) (node (lf 170428060811302) (lf 925775) (lf 170428060811302) (lf 170428060811302)))) (node (node (node (lf 11208351879) (lf 846779546229620890) (lf 2007157) (lf 11208351879)) (node (lf 253975) (lf 129207314784459) (lf 3195205) (lf 253975)) (node (lf 15101075609) (lf 7852466261) (lf 95667712540696) (lf 15101075609)) (node (lf 96218744414351) (lf 193520556769360) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13624500363) (lf 103916399665309) (lf 3195139) (lf 13624500363)) (node (lf 32437673615371) (lf 5436465227) (lf 3539291) (lf 32437673615371)) (node (lf 3825541159) (lf 6510288921) (lf 1277980) (lf 3825541159)) (node (lf 132503030849705) (lf 127558517047462) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 96217938911367) (lf 12953559217) (lf 3522847) (lf 96217938911367)) (node (lf 120409073901723) (lf 1712209) (lf 3285391) (lf 120409073901723)) (node (lf 102816082649227) (lf 120960977551514) (lf 113262180548666) (lf 102816082649227)) (node (lf 1482805) (lf 13429734148749316948012) (lf 1482805) (lf 1482805))) (node (node (lf 10403111059) (lf 13893165191) (lf 3522871) (lf 10403111059)) (node (lf 10671595665) (lf 132506252353741) (lf 3539325) (lf 10671595665)) (node (lf 12684992683) (lf 121510733455517) (lf 123159932829786) (lf 12684992683)) (node (lf 1515577) (lf 647215) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 106115288604825) (lf 132507057856689) (lf 1204359)) (node (lf 14161436819) (lf 14564270279) (lf 3506491) (lf 14161436819)) (node (lf 15100797081) (lf 8855378520966094717072) (lf 102264245534736) (lf 15100797081)) (node (lf 1433647) (lf 139103322218701) (lf 128657893703776) (lf 1433647))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 16443408564) (lf 7305658333200028598407)) (node (lf 86871553228934) (lf 5436448843) (lf 3342667) (lf 86871553228934)) (node (lf 1008911880117485712) (lf 14832836821) (lf 131951596797976) (lf 1008911880117485712)) (node (lf 1450033) (lf 23757406307) (lf 1450033) (lf 1450033))) (node (node (lf 25840603766799) (lf 139101174472885) (lf 3514795) (lf 25840603766799)) (node (lf 102815008792731) (lf 5302181903) (lf 3490145) (lf 102815008792731)) (node (lf 15637749927) (lf 123159866572952) (lf 123155906297886) (lf 15637749927)) (node (lf 106114751733905) (lf 7181262891) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 7600770206283894702214) (lf 1679561) (lf 3309861) (lf 7600770206283894702214)) (node (lf 10478164998020038606860) (lf 62127843434513) (lf 3506547) (lf 10478164998020038606860)) (node (lf 1053944579064430763) (lf 68725987057755) (lf 119859653066816) (lf 1053944579064430763)) (node (lf 12685058227) (lf 139104127639725) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 4764852231) (lf 1414163272303001642) (lf 132506990739632) (lf 4764852231)) (node (lf 1237015) (lf 15638077641) (lf 3408193) (lf 1237015)) (node (lf 12953297049) (lf 745555) (lf 123154966773776) (lf 12953297049)) (node (lf 3288719375) (lf 9298167940976811344028) (lf 131957099724906) (lf 3288719375))) (node (node (lf 5033385995) (lf 68723839311931) (lf 1711436585126035516) (lf 5033385995)) (node (lf 7969822186296669536392) (lf 14027432139) (lf 3408215) (lf 7969822186296669536392)) (node (lf 1482925) (lf 188022394601542) (lf 102265050841116) (lf 1482925)) (node (lf 35737416605713) (lf 1908935) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 43433863667727) (lf 139100905906333) (lf 3457297) (lf 43433863667727)) (node (lf 102814874558603) (lf 114912858267791) (lf 3228003) (lf 102814874558603)) (node (lf 15637881001) (lf 1558296054712582170) (lf 138549069316126) (lf 15637881001)) (node (lf 7084346957107568115856) (lf 129758144512202) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 11879456911) (lf 1630279) (lf 3244331) (lf 11879456911)) (node (lf 157232243359766) (lf 132505178595533) (lf 3449251) (lf 157232243359766)) (node (lf 3288703019) (lf 68725987057741) (lf 1572928) (lf 3288703019)) (node (lf 16443187381) (lf 1135037413930401964) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 9597689991) (lf 103916399648923) (lf 203417436569650) (lf 9597689991)) (node (lf 2080563219) (lf 12175328513094859710474) (lf 3522881) (lf 2080563219)) (node (lf 15101075613) (lf 1744981) (lf 138548129792016) (lf 15101075613)) (node (lf 97318524510375) (lf 1585320401323098192) (lf 2064508) (lf 97318524510375))) (node (node (lf 13624270987) (lf 106115557187757) (lf 139104060407996) (lf 13624270987)) (node (lf 50029725442059) (lf 15906513101) (lf 3359067) (lf 50029725442059)) (node (lf 11745435815) (lf 1777753) (lf 123155772080156) (lf 11745435815)) (node (lf 106114751783085) (lf 1859751) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 113811198713999) (lf 175926223011896) (lf 3408159) (lf 113811198713999)) (node (lf 120407194820755) (lf 114363102478478) (lf 3162479) (lf 120407194820755)) (node (lf 102816082665643) (lf 120960977617098) (lf 131953073193006) (lf 102816082665643)) (node (lf 483379) (lf 1941613) (lf 483379) (lf 483379))) (node (node (lf 10403094675) (lf 13893181639) (lf 3359031) (lf 10403094675)) (node (lf 10671579279) (lf 114912858284177) (lf 3391869) (lf 10671579279)) (node (lf 3288702989) (lf 139103322218715) (lf 128656685744206) (lf 3288702989)) (node (lf 170428060811286) (lf 925743) (lf 170428060811286) (lf 170428060811286)))) (node (node (node (lf 13355835527) (lf 103366643826858) (lf 1675407238955171892) (lf 13355835527)) (node (lf 188423) (lf 129207314800843) (lf 3293509) (lf 188423)) (node (lf 15101075601) (lf 5973385237) (lf 113259898847256) (lf 15101075601)) (node (lf 96768768688294) (lf 15101305049) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 9887797121271134789642) (lf 139100906021045) (lf 3293443) (lf 9887797121271134789642)) (node (lf 50029859659787) (lf 5436465223) (lf 3318163) (lf 50029859659787)) (node (lf 3825606697) (lf 123709622493337) (lf 138548935098396) (lf 3825606697)) (node (lf 106114751783057) (lf 16175145161) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 113810124955783) (lf 12953526449) (lf 3178789) (lf 113810124955783)) (node (lf 120409073868947) (lf 53331750412365) (lf 3482023) (lf 120409073868947)) (node (lf 129205167055019) (lf 120410617757850) (lf 123157785346106) (lf 129205167055019)) (node (lf 4094107701) (lf 139104396091627) (lf 4094107701) (lf 4094107701))) (node (node (lf 12013723795) (lf 113263121064070) (lf 3359035) (lf 12013723795)) (node (lf 12953313437) (lf 132506252353737) (lf 3383707) (lf 12953313437)) (node (lf 15906218155) (lf 139103053766861) (lf 128657491050586) (lf 15906218155)) (node (lf 4362543157) (lf 1648379043382935598) (lf 4362543157) (lf 4362543157))))) (node (node (node (node (lf 1204363) (lf 101716906541208) (lf 132507057660081) (lf 1204363)) (node (lf 10182981059645284720658) (lf 15638012103) (lf 3522875) (lf 10182981059645284720658)) (node (lf 12953313425) (lf 8855446076609772716176) (lf 105562780467216) (lf 12953313425)) (node (lf 26941189349415) (lf 139103053717661) (lf 131956428636256) (lf 26941189349415))) (node (node (lf 756688309946753158) (lf 35738222026805) (lf 2072701) (lf 756688309946753158)) (node (lf 48929945346057) (lf 6241755211) (lf 3359055) (lf 48929945346057)) (node (lf 160532187676712) (lf 16443449557) (lf 1245208) (lf 160532187676712)) (node (lf 35737416622125) (lf 1917155) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 43432789811215) (lf 139101174472877) (lf 3547567) (lf 43432789811215)) (node (lf 120407194837147) (lf 12322785372643846045710) (lf 3514795) (lf 120407194837147)) (node (lf 12416589993) (lf 1794139) (lf 128653464518686) (lf 12416589993)) (node (lf 132504104607913) (lf 130307900334251) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1187857) (lf 1745097) (lf 3326245) (lf 1187857)) (node (lf 14832345243) (lf 53331750395921) (lf 3539315) (lf 14832345243)) (node (lf 1053937981860438154) (lf 53332555816989) (lf 123158187999296) (lf 1053937981860438154)) (node (lf 12148170901) (lf 139104396091597) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 2617434119) (lf 1414163272303001626) (lf 1085497268139327664) (lf 2617434119)) (node (lf 2080579607) (lf 15638143177) (lf 3440961) (lf 2080579607)) (node (lf 15100780697) (lf 679955) (lf 128652524994576) (lf 15100780697)) (node (lf 3154468903) (lf 9298167940976811278492) (lf 1917034) (lf 3154468903))) (node (node (lf 5033517067) (lf 68723570860061) (lf 139104597410012) (lf 5033517067)) (node (lf 1269787) (lf 14832738507) (lf 3424599) (lf 1269787)) (node (lf 12081004712) (lf 188022394601494) (lf 105563585773596) (lf 12081004712)) (node (lf 35737416572945) (lf 1908903) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 113809185431691) (lf 9298023808193998979228) (lf 3277077) (lf 113809185431691)) (node (lf 120407060603019) (lf 113813078204559) (lf 3309923) (lf 120407060603019)) (node (lf 1400875) (lf 1558295504352788506) (lf 119858445107246) (lf 1400875)) (node (lf 8855234388183685070992) (lf 129758144512170) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 14027202705) (lf 43435608825863) (lf 3309867) (lf 14027202705)) (node (lf 157232243359758) (lf 114912858316945) (lf 3187075) (lf 157232243359758)) (node (lf 4094009387) (lf 68725987057693) (lf 138551351017536) (lf 4094009387)) (node (lf 16443220149) (lf 1135039063399170220) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 11208302727) (lf 103916399583387) (lf 203417436438578) (lf 11208302727)) (node (lf 188435) (lf 120410416455883) (lf 3547567) (lf 188435)) (node (lf 12953264273) (lf 7852433491) (lf 85772107743256) (lf 12953264273)) (node (lf 97318524510351) (lf 193520556802136) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 11476885643) (lf 106115557187741) (lf 3162371) (lf 11476885643)) (node (lf 50031738724379) (lf 15906611405) (lf 3391835) (lf 50031738724379)) (node (lf 11745419399) (lf 6510288981) (lf 128653330300956) (lf 11745419399)) (node (lf 132503030849709) (lf 15235342503) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 96217938911371) (lf 175926223011888) (lf 3440927) (lf 96217938911371)) (node (lf 102815008776331) (lf 114363102445710) (lf 3211631) (lf 102815008776331)) (node (lf 129204361732267) (lf 990912328639266970) (lf 1425454) (lf 129204361732267)) (node (lf 102816485367955) (lf 68726792478765) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 12013707411) (lf 113812943986823) (lf 3424567) (lf 12013707411)) (node (lf 87421510402190) (lf 132506252353743) (lf 3416479) (lf 87421510402190)) (node (lf 7315267629) (lf 123709890977949) (lf 131955220676686) (lf 7315267629)) (node (lf 170428060712982) (lf 876623) (lf 170428060712982) (lf 170428060712982)))) (node (node (node (lf 11208417415) (lf 103366643826842) (lf 139104664330421) (lf 11208417415)) (node (lf 87421443301523) (lf 120410416439435) (lf 3342661) (lf 87421443301523)) (node (lf 864778000343957648) (lf 14564368595) (lf 119856968712216) (lf 864778000343957648)) (node (lf 96768768688270) (lf 15101305041) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1171471) (lf 103916399599773) (lf 3326211) (lf 1171471)) (node (lf 50031738740763) (lf 5436465167) (lf 3375457) (lf 50031738740763)) (node (lf 11879653543) (lf 123709622395033) (lf 95668115193886) (lf 11879653543)) (node (lf 132504104607919) (lf 16175145129) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 113811198697607) (lf 106115490054320) (lf 3195173) (lf 113811198697607)) (node (lf 120409073868939) (lf 53331750412361) (lf 3359091) (lf 120409073868939)) (node (lf 129204361715851) (lf 1810525) (lf 128655343566906) (lf 129204361715851)) (node (lf 3825639445) (lf 132507057873101) (lf 3825639445) (lf 3825639445))) (node (node (lf 14161207443) (lf 5436416071) (lf 3391803) (lf 14161207443)) (node (lf 15100797085) (lf 132505178546321) (lf 83572547584016) (lf 15100797085)) (node (lf 12685025453) (lf 121510733389981) (lf 131956025983066) (lf 12685025453)) (node (lf 4362543145) (lf 1974385) (lf 4362543145) (lf 4362543145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c2cbc3f30af1 0x166e145826a8b33 0x167616c828305a9 0x122c229c4fd08a5) (w 0x3b22d0c2570b3f 0xcc03145a3817e 0x169e03d821e8b4b 0x12522d4c2ef05a9)) (q (w 0x11142494495888e 0x130a2d5c45904b2 0x114c25f45ad89da 0x11f22d8c39b0b5f) (w 0x16ce25f847d89fa 0x9aa2dac29d06a9 0x116a177c2ef05ea 0x5740d142f5888e))) (q (q (w 0x15fc1b3853888b7 0x16e604d85a28b6f 0xe6a2ddc26d05ad 0x2fc07745bd85d6) (w 0x170611682528b7f 0xf840cf803507a1 0x10c22e1c157036e 0x122a2e2c17b02fa)) (q (w 0x172610685c788fa 0x3c22e5c22d04aa 0xdd42b745cd88ae 0x102a2b3c5650ace) (w 0x167c07845cf87ba 0x80c09745d184ae 0x13d427b84c08ba7 0x131c26245d58732)))) (q (q (q (w 0xe642ecc4930baf 0x12a626e84a88bb7 0x7dc221c44308ed 0x177e2d783988bbb) (w 0x178627a84f70919 0x12fc25ac4fd0969 0x179622284848bc7 0x115423fc4f708fd)) (q (w 0x17962f284b88bcf 0x118a2edc5db04ad 0x21c093844f09b6 0xdcc178826a810f) (w 0xe141c1826a85e3 0x81610285d2889f 0x118e1be829706b5 0x11d226dc5d904ad))) (q (q (w 0x174e245847589fa 0x111423c45d983ee 0x17ae22c81f70bd3 0x115c2f6c4ed095d) (w 0x12aa2f8c3310bdf 0x110c22b44ab89fa 0x17d603d80a48be7 0x12fa2fbc37d04d5)) (q (w 0x13dc27a45f98956 0x116622284588bf7 0x111622284c50731 0x98a262c061033d) (w 0xfcc2a144998932 0x110423345fd8a92 0x1fc1ac4441824e 0x17fe11c821e88cf))))) (q (q (q (q (w 0x3da300c15b0011 0x181606b860380ae 0x3da303c15d07a1 0x6fc12f460980c2) (w 0x183606a80088c17 0x12da253c4fd094d 0x12b6256860f89ee 0x1732308c30d0695)) (q (w 0x151a23bc47709da 0x14f22e6c54307ee 0x3c2309c22d0456 0x56c0cf45ab8b56) (w 0x16341fc85548c2b 0xfd41f885528aab 0xda42bd45538aaa 0xa422aac5350b16))) (q (q (w 0xf4230bc2f3077a 0xc1a30cc17b0306 0xb5a30dc26704d2 0x4b4103461d84f6) (w 0x6ac12c461f8252 0xb26164840a8c43 0x137a271c4ed09c5 0xad41f644ed89fa)) (q (w 0x73227ec413081a 0x7ac10f4623828e 0x13dc270462583c6 0x112426f841489c3) (w 0x10e421b80008893 0xc00380a2886f 0x137e01082d68873 0x119e06a846701ed)))) (q (q (q (w 0x68c0d0817902d1 0x18a619083908c4f 0x842315c2010a4d 0x5442ab45c78b8e) (w 0xbcc13541518ac2 0x111e22384868c5b 0x121e01b803907a5 0xc0a317c29d05b1)) (q (w 0x18c62068411051a 0x18ce019803507a5 0x67a31ac3dd079d 0xf74217463782ba) (w 0x17de1bc85f68c73 0xc9c212463b86aa 0x9542e981f48c7b 0x190602a81208c7f))) (q (q (w 0x10ba321c1e90865 0x67a322c43503de 0x67a323c17b02fe 0xdc0d14649827e) (w 0x19360ea820e8c97 0xb5a327c3230625 0x101c1f5465185e6 0x19561de840a8ca7)) (q (w 0x128a32bc3290869 0x18342c044a389de 0xbc61b882f08c1b 0x10ca32cc2f70741) (w 0x7c07b465b8472 0xdcc135465d80ba 0x19861b983548cbf 0xb52331c22f0a5d)))))) (q (q (q (q (q (w 0x4b40e8466580c2 0x197e1b8865e83a3 0xb620afc15f0345 0xbdc168466780c2) (w 0xbf617e826a8cd3 0x10ba335c2250869 0x111c107466d864e 0x136e26d83968cdf)) (q (w 0xe361c68269071d 0x10ca1c7c29d05a1 0x17bc197467186ea 0x19d604880ec8ce7) (w 0x3ba33bc4f708a9 0x19e6116820f0bce 0x95223bc47703e9 0x7a4212467b8462))) (q (q (w 0x19fe15b83ec8cfb 0x1032340c0db043d 0x19dc25b4683838e 0xcfc19e826a896f) (w 0xbee17d82fc867b 0x104c20581810cfd 0x7a40f7821c85fb 0x16c62d880ee867f)) (q (w 0x3b233bc04705c6 0x19240d1467f8162 0xe401882d48c93 0xd2c2f183968d0b) (w 0x10fc24484a48bc7 0xf32343c001052a 0x17a4258468987c6 0x3b42f981f48bd3)))) (q (q (q (w 0x12bc2d683968be7 0x16b62f780f0895f 0x17c4076468b865e 0xe5a346c09b0be3) (w 0x13d627a84f70982 0x10b224fc49f04c5 0xb6c1cc44f78bc2 0x12c626384b08bc3)) (q (w 0xb4223dc49708f5 0x83a347c2d5003a 0xbdc3474691845e 0xe642d780ee8d27) (w 0x1a5617583988b5f 0x3b22eac5d50859 0x17b419746978136 0xa6c33046998986))) (q (q (w 0x127624e82628cc3 0xd7225cc4c70971 0x26c0fa44c781be 0x22e045832a8d37) (w 0x16d234ec22504bd 0x8dc10f437186e2 0x185e13a86168d3f 0x221ec43d0001)) (q (w 0x10ec000443f887e 0x10ee22e81268003 0x49a22ec45f024d 0x1194093445f88c2) (w 0x98e24d8262824f 0xff2230c4d907f9 0x13541fe446589ae 0x113626e844c87fb))))) (q (q (q (q (w 0x132a228c49708a1 0x13bc1fe449789de 0x6278800087fb 0x98a22ec4f108b9) (w 0x13ac266426389e2 0x117e275845e8937 0x127221ec4bd0879 0x1224238449d897a)) (q (w 0x10fe244843e88e3 0x194a244c3230cf9 0x9b416844bd856a 0x133605b86908997) (w 0x59a26ac22b04a9 0x5ec0b344d7806e 0x3ba26cc223043e 0x2cc34b44dd896e))) (q (q (w 0xb4401a82a289d7 0x6041f6403585ae 0xd3a277c40b0826 0x10fc26844f1896e) (w 0x1a4611c84348ca7 0xd2a34ec1fb0d39 0xc8c21946a1896e 0x1a960be83ee8d47)) (q (w 0x22353c093065d 0x127426946a98036 0x194c1d243db87b6 0x194e14e835a89a7) (w 0x222ddc03f0b75 0xd4e1a986850d1e 0xd2a342c0290159 0x10d2355c0b306d2)))) (q (q (q (w 0x7bc21246ad83de 0xe6a0f7c42f086a 0xe24135442f8bae 0x1abe21a8387870e) (w 0x102a336c3250cd9 0x1032358c2870506 0x7ba359c411051a 0xa6c1e646b587ba)) (q (w 0x13d421546b787be 0x111622284e489eb 0x87a35cc46b0265 0x8e411046bb86a2) (w 0x1a6634c83968d7b 0x1afe11081e503b1 0x177c07646c18446 0xa2c14785ce8d87))) (q (q (w 0x1b160668220851f 0x1b1e1ad80830625 0x9a41b9829b0cc2 0x8d40ac822086e7) (w 0x9941de84ee8cc3 0x115430786aa89df 0x1b2e1f381ee8d93 0x9aa366c3bd0b9d)) (q (w 0x1a921bdc37f06f6 0x1a961e683d3056e 0x117e22f846d02a5 0x11b61b7822f0ba9) (w 0x166a2eac3df0799 0xd522cdc3250566 0x8b412a46c78d8e 0x1b4611682568d9f))))))) (q (q (q (q (q (q (w 0x10d2344c29b0d11 0x762369c3e50482 0x1b5610e82210102 0x88236bc2b304d5) (w 0xfa421846d981b6 0x1b7611a825e8db7 0xcb41a482930995 0x16d2265c4ab096a)) (q (w 0x98413946df863e 0x1cc21f86870942 0xd241a58011005a 0x58a008c32f065a) (w 0x1174239426182fa 0x128c14a41b38366 0xc8c2da42738932 0xcec35343238652))) (q (q (w 0x11ce1bd835a865b 0xd02008c30d0021 0x12861ee828f0cda 0xb42251c3250dbd) (w 0xa642ea468784ea 0xd6c04183528bab 0xe2a1a9c29d0b6a 0x26c07846a784ce)) (q (w 0x132e18684ca8dbf 0x1b862fb83230c71 0x18b22d4c2990b51 0x19b4135462d85da) (w 0xd02147c3dd051e 0xb621a0c26504d2 0xefc341466d8526 0x12ac25a80108d07)))) (q (q (q (w 0xd2a008c397097e 0x9ec16c44dd89ba 0x1b2e13486ca8dc7 0x9aa372c13f0271) (w 0x9a41f542b5856a 0x1ba6186832e8dcf 0x246048830d0d15 0x12b61a484ad0665)) (q (w 0x11da375c26d0cd1 0xadc20546ed811e 0x21418946ef84d6 0x1bce1ba86588de3) (w 0x21a37ac0b70695 0x2a418e81df00e2 0x38c1a5813d02ea 0x12d412a825701ca))) (q (q (w 0x132425f849508a2 0x57411140718456 0x2a61158256810f 0x1b42071c22f0859) (w 0x58411140e589ee 0x69c0d4843a82eb 0x69c0d4812683bf 0x8840f28222834f)) (q (w 0x6c0cc86e48353 0xc7615882d28333 0x672228c3670bc5 0x57411044f7875e) (w 0xc3433985a28dcb 0xf161e282128ce7 0x67a37bc4090341 0x27c07b46f9836e))))) (q (q (q (q (w 0xebc37b46fb81aa 0x1bf602c82d88def 0xd5237fc3b90345 0x682041c35b0106) (w 0xc7c1ac43558382 0x18416b431f864a 0x1c0e15682a28e03 0xf4c1e782b10541)) (q (w 0xd0c13383448e0b 0xd1609a819c8687 0x1c1e11080810439 0x9aa384c17f0821) (w 0x118e231870b84ea 0xb42386c5f706b1 0x7a40ec470f85e6 0x171e2e382568e23))) (q (q (w 0x5fc389c1e5049d 0x17662ec82588e2b 0x1b5a38bc07d0011 0x1b5e1ae835b0642) (w 0x1c0c16b47198506 0x1b0238dc6670e07 0x6fc092471d82b6 0x176610085d88e3f)) (q (w 0x9861e982610799 0x1c6616c871905a9 0x10cc21882b70715 0x1c8e0ea84168e43) (w 0x7ca392c2b3060d 0x60c1f741f383aa 0xc4c190835a8e4f 0xc8418944c7898e)))) (q (q (q (w 0x9de13b86508627 0x99c1bc86a30e19 0x194602e861c8643 0xf4a351c275089d) (w 0x140a386c3cf0562 0x1422024c049009a 0x1260248543008a 0x14c2026c09b065d)) (q (w 0xcbe2ad85430162 0x11da281c3e1079d 0x1c9c110455b8136 0x4ba393c70d079e) (w 0x5a2394c1b9036a 0x1aa2395c19d02f6 0x1aa60cf819d0062 0x882396c30d0bc5))) (q (q (w 0x1c1c354472f81ae 0xca421247318442 0x1cd621a87338862 0x1cde04f80d301ed) (w 0x87239cc08506b9 0x5040ce473b83d6 0x1ccc3694147828e 0x1b521f2c24107ca)) (q (w 0x195c21246d38482 0x17162e2817d0caf 0x108a399c1e30e75 0xbac2bb46578cae) (w 0xd9c29e473b85c6 0x34c004453d86ca 0x104a39fc0d70e7b 0xf74206474185f6)))))) (q (q (q (q (q (w 0x14cc1b785828e87 0xb8c289453d8a7a 0x12be25786e88e8b 0x86a3a3c2b707d5) (w 0x6e4097823303ae 0x1c1210dc197036a 0x5741e9470582ba 0x155629e85548e93)) (q (w 0x1d1e21887470865 0xe2a3a5c1370341 0xe1c159844f0bee 0x55c281474d8652) (w 0x1d4613483028e9f 0x1d4e0d0803302d1 0x13ba3aac23904bd 0x18e217dc26705f6))) (q (q (w 0x10d2277c3dd0d5a 0x150a31cc4310e9a 0xf7421846ad87f6 0x1d5e06883588e9b) (w 0x14fc3acc3f50a91 0x1d6e14e82d48a7f 0x16221e0c28d0781 0xc123aec5270676)) (q (w 0x1472182c26704d2 0xcc0ce451d8676 0xc0402440338342 0x5140d0430185ee) (w 0x15c30a41458296 0x18560eb821e80af 0x87c110815b0e2d 0x11c623884a48ebf)))) (q (q (q (w 0x9aa252c15d067d 0x8ac2ed4761883e 0x12f60c084bc8bb7 0xa821f2c12d07c9) (w 0x1d8e1e683cf0076 0x1c6a38ec0070e39 0x2dc038471b80c2 0x1d960be83ea80e3)) (q (w 0x1d9e01c83510545 0x1da61b380b70e59 0x97a3b5c29d0e31 0x5f40b4476d8c3e) (w 0x1dbe1e4803b02fb 0x5f60ce803302f9 0x1aa23b8c2ad0541 0xec0b14773806e))) (q (q (w 0x9da3bac3cf079a 0xb942b9477780ba 0x16400442e58a1a 0xfba3bdc05f0ef3) (w 0x15ea1f7c3cf0e1a 0x1ec070477d8dd2 0xbe417b81208eff 0x1e0e01880648f03)) (q (w 0x1e1611a8233025d 0x1a423c3c4d7043d 0xf74348478986ea 0xfa432b86da8f17) (w 0x1b760da86dc8db7 0x1e3629d83690b01 0x1c1c110803901c1 0x37439c821e8f1f))))) (q (q (q (q (w 0x1b8e02f86e28e73 0x67a3c8c15d0e61 0xe741a147938382 0x1cd437384248f2b) (w 0x1e5e0f686e78e8e 0xf3a3ccc3510f1d 0xd123cdc3ef0302 0x374354479d8372)) (q (w 0x1e860ae879c8f3f 0x87a3d1c1d503e9 0x138c22b47a5847a 0x1ea611c821c8f4f) (w 0x6723d5c2390861 0xe523d6c131029e 0x24c19d86e90bf2 0x6c0b4819e872b))) (q (q (w 0xbe4209401b8006 0x4ec0f081268bf3 0x7861938420824f 0x1c8a193c3fb0ae5) (w 0xfe42ba4421861a 0x19242ab472387f6 0x1ec61b5849c8f5f 0x127a3d9c1830e61)) (q (w 0x1ec21b5c36d06d6 0x32430a47b186da 0x194e06886528c2b 0x20a3dac059033d) (w 0x17c3134083853a 0xa7434747b7826e 0x13c14f82d48d1f 0x1ee605d8436809f)))) (q (q (q (w 0xf42349c29d0d25 0xa6c1e847bb8532 0x4c40fc47bd87be 0x10de04c84368f7f) (w 0x78e0f281e30c15 0x1bd23e0c3bf0e85 0xc5c20e47c386ce 0x10763d6820c862f)) (q (w 0x7ca321c1e50c85 0x193220ec1d5083a 0xb523d6c48b08fa 0x17e2392c59d0e4a) (w 0x2e43dc47c58396 0x25604a84368f73 0x94a21bc4970749 0xc5c20c42538b92))) (q (q (w 0xc5e27483a5082a 0x13a621d8441092e 0x104218bc4d1062d 0xbdc20945c987ba) (w 0x18cc01b87188f8f 0x6041e8463387a6 0x7ac218418182f2 0xbfc32a41eb83da)) (q (w 0xef417f84128f93 0x1abe3e486ae85ff 0x1f2e2c783f70af1 0x16023e6c3fb0af1) (w 0x13f23e7c59506ca 0x56c36247d182aa 0xb601682728d8b 0x1f4e1cc82e30af1)))))))) (q (q (q (q (q (q (q (w 0x10b23eac3bf0bf1 0x7f40d3849d0556 0x140e2818726834f 0x3ba393c3f90b1d) (w 0x6842ab459f8b3e 0x1d2e02f874a8faf 0x155a3ecc19d0aad 0x26c2f947db87f2)) (q (w 0x1f7602c86488be7 0x68a2b5c3f10ad5 0x74c3df47df80be 0x144a3f0c223033a) (w 0xfc42bb47d38fa6 0xdbc2ca47e387ee 0x1f4e3e987e58a76 0x1cec28482e10a21))) (q (q (w 0x14261fa855685c3 0xbae1cc82eb0b25 0x163239dc3f30b0d 0x15b22bac57507e6) (w 0x24c28c458d8c56 0xf8c3dd45198136 0x15241ee85468f77 0x1c1a3f3c3f507f2)) (q (w 0x1fa60ec800702ce 0x15da3c3c7870439 0x144a2bbc3fb07ea 0x8940d5c2570356) (w 0x19ae1af866a8fd7 0x145628a83650a15 0x15fa3f6c03101c1 0x95a29cc5390166)))) (q (q (q (w 0x11fc24582110312 0x17720c4c45508a6 0x3820c5c4570316 0x163a070c003000a) (w 0xa94016415182a2 0x8461df8412805b 0x220e4c1c90fa9 0x10622eec0cd0192)) (q (w 0x13f23eac1d5061a 0x4ba3f7c40d0306 0x1b6a3f8c14b02f2 0x43429a47f3848e) (w 0x1fde05880ee8feb 0x91e1238245025d 0x1fe6095812d039d 0x1ab617a80ef0d59))) (q (q (w 0x1a0a3fdc3f50b0d 0x2fc2b047fd87ba 0x1d1428e47ff8b02 0x165228ec3970732) (w 0x982400c51d06ca 0x1140484261853a 0x1fce09687f28123 0x1bc23bac3dd0ee9)) (q (w 0xe043ab821f0642 0x2fc28240d181a2 0x3c407680450a16 0x1bc61f8858e8a0b) (w 0x164a3abc3b10825 0xefc27e480387ea 0x148a094c129038e 0x45c289452387f2))))) (q (q (q (q (w 0xd6c314835c900b 0xa6c35286c68c53 0xabc3b3429b84d2 0x185611d86148d4b) (w 0x1b6a03ec07d0b4d 0x90c06845a7825a 0x1b6e3cc822081a3 0x1d4214dc6b70535)) (q (w 0xd9c280475184ce 0x2dc22847678a16 0x10cc365876088a3 0x59a3b0c5f70867) (w 0x19bc25d417982f2 0xe8419183048cdf 0xdd4338863d084a 0xc8e0c183ee860b))) (q (q (w 0x143a019c0330e55 0x2c410743ef808a 0x15ca31ec22f0a1f 0x6722c2c58507ee) (w 0xd7c2da472b8ea6 0xd9c2c047538612 0x201e1b384ae8f33 0xd6c184835f0d31)) (q (w 0xe041ac469986ba 0x202e1c0853a9013 0x1dd431a817b0b4d 0xa1414480ac8eeb) (w 0x203631682d08513 0xe3a027c2f9009d 0x18ba36bc29d0dae 0xe74148480f84f6)))) (q (q (q (w 0x1c06f84c6873b 0x2046057864c898f 0xf4a0e1c1c3025d 0x52401343d38f1e) (w 0x1d8a148c4130522 0x5f4208481387ba 0xd2e05f834a82fb 0x15c225bc5a3096e)) (q (w 0x15d21fbc57d07ee 0x17ac07645718fc6 0x15f60e082fe8aeb 0x1a9a2f5c3dd0d65) (w 0x18ac12c46a784ca 0x69411287308d67 0x176212cc25904aa 0x71c0e145d9834a))) (q (q (w 0xb0c15d85ae8387 0x3bc15f83988577 0x12ec25a82f5097e 0x155a15dc2bb069a) (w 0x6fc2ab42bf833e 0x16be2f783328977 0xf4a2f7c5e50de9 0x167c05443d382ba)) (q (w 0xfa438440a98162 0x5d606b81748b3f 0xe3a37ac0070ee5 0x1e92142c28b050a) (w 0x1f7c3bc428b81ba 0x1c0e38182d88e13 0xcc2079c5af01e5 0xc341a747738bd2)))))) (q (q (q (q (q (w 0xa8615782a08ef3 0x1b52351c6a30069 0x179c34b47e38e66 0x2cc27884ea902b) (w 0x59c01d84c689d7 0x205e0498526898f 0x155a40cc3850d95 0xe7c366481b88b6)) (q (w 0x131c0b2481d889e 0x131e1ee863882cb 0x1d8e1e682ad0ec5 0xa9c14a847102a5) (w 0xd2c1a7816f005e 0x111c25c8213041e 0x2fc20c84e709ca 0xa560598674805f))) (q (q (w 0xd721a5c2f90821 0x6d4398434f853a 0x9f20dac155046a 0xa5c385401d803a) (w 0xbbe17782d505ae 0x1f8a238c08503b1 0x4dc3ef45c58b8a 0x1d1c0f486e68ceb)) (q (w 0x104c16683ba8e17 0xcfc21842cd8342 0x7ac39a4731847a 0x207e0f6865a8fbf) (w 0x1d02410c3b905b1 0xe0e2278383077a 0x6841dd82830039 0x761df81350422)))) (q (q (q (w 0xa0e20687b309f9 0x18438d83b10341 0x194e1bd86528e83 0x1ece1dd819905ad) (w 0xb5a411c41f0f55 0xf7426b482580a6 0x135e0f587330c4a 0x182a141c7d10505)) (q (w 0x8ec09742038406 0xeb4334423f847e 0x209e15782d08fa3 0x127e19b8339093d) (w 0xf02414c3a70775 0x20ae1dd8409028a 0x1bfa416c27b0e35 0xe7422746ff80c2))) (q (q (w 0xed40ce439d873e 0x181e1ee8606905f 0x20c617382e90931 0x196c1ac8489043d) (w 0x1afa244c3750472 0xeea0bac17502c2 0x1b2414a427984f2 0x1afe2f3863c852b)) (q (w 0x1e8a364c1bb0689 0x24c2f4c3310bd2 0x1e8c2e986ce9067 0x1c3e13a870e906b) (w 0x1b8617986e10c59 0x173a319c29d0c65 0x155a41bc5c90296 0xa742ce48398346))))) (q (q (q (q (w 0x67c09f845a9077 0x2043f6483d82ba 0x1bb610086ec8fdb 0x1cba41fc1a50f81) (w 0x5742ab472f82c2 0x26c2d786de9083 0x21160db812e9087 0xb8617082e50b0d)) (q (w 0x12da172c4af0afd 0xcc22bfc30d06ca 0x2032423c33b0126 0x9a42ea82990766) (w 0x190c07386da9093 0x1b6e11c87a90d7a 0x167416a84bd0c71 0x1a441588764897b))) (q (q (w 0x7a410f84bd0d4a 0x5743a381a10e52 0xb5a0dac239036a 0x19fa156c2d9055a) (w 0x11428944bd8d7e 0xbcc13a87008d7f 0x1b4e09686d285e7 0x210a1bec37d0d95)) (q (w 0x17407b46cb8612 0x1f603e80f68e53 0x135a14dc6890535 0x6ec00e44d7825a) (w 0x5d60038174803b 0x69a2e2c2410b89 0x57428141a784a2 0x171609685c48a07)))) (q (q (q (w 0xfb22d0c5a101dd 0x8f409741838306 0xb523b2c2410d13 0x147a15ac59d056a) (w 0xe6419d859506ca 0x190c09747a98736 0x10443b883d09097 0xf840ab85c3036e)) (q (w 0x10443f8840a8b87 0xf7e38683df0ec6 0xa605681170051 0x196002800700c9) (w 0x158a386c3f30b25 0x14b6309852d0462 0x68a2b1c1bb1089 0xc4c1ae46138e12))) (q (q (w 0x8b4072431386b6 0x9ce152827281cb 0x9b416a803f01e5 0x22079c66905ee) (w 0xa9622d80d30046 0x1314384c76f0819 0x20aa31bc0610c6e 0xf3a3b1c3cb032a)) (q (w 0x101c3b181a3076a 0x1c0437b86670c6e 0x166c377440780c2 0xb7c1b5459b864a) (w 0x117a31bc3970736 0x83c106802b02da 0x17962f2864c88bf 0x8721e9c3d30aad))))))) (q (q (q (q (q (q (w 0x3b2333c2210fda 0x71c10846a18d42 0x1e8c34e864c8423 0x115c221845508fe) (w 0x1bbe0dd87c08d3b 0x1d8e00280e10d81 0x9aa1efc6b707bd 0x155a142c4a3050a)) (q (w 0x20dc0e644a3832e 0x17c2ab46b78b92 0x1fb601f88428edf 0x14ba3f8c4c70b9d) (w 0x1142a441138226 0x1a842a245498a22 0x154a257c4af061a 0x6426f484582b2))) (q (q (w 0x1fc03d834e89bf 0xacc15b840e80f7 0x74609581d08567 0x184a15bc26d0fd9) (w 0xc8c1e7440f876a 0x5f60df817c8647 0x187c081810d0ccd 0x55436e82350df2)) (q (w 0x80c097461f89fa 0x199c37c46dd8f0a 0x4340818155046a 0x4a436e4235868e) (w 0x3b2094c427046a 0x2211ac0af0a32 0x20042c246dd826e 0x1b740d085dd00be)))) (q (q (q (w 0x32411a8453097e 0x243a585cc846b 0x1a7c36280c9046a 0x534094820703c6) (w 0xd1c30f82370c16 0x4a60948121084e 0x4a402b87410f95 0x15e21383470c3e)) (q (w 0x14ec2a5830d0529 0x45c08381110a4e 0x5ec27b405780ae 0x8d626287ca8253) (w 0x164a11bc151029e 0x8dc0df829587e2 0x8de2a581510b1e 0x23412b85d303f1))) (q (q (w 0x1f2c0d186090262 0x187e03087ca8b0b 0x8d42a581a50b0a 0x53c2a582370ada) (w 0x82410580af02a2 0x10c3dc41518ac2 0x1f3a021c0f101da 0x1e42104c35f09de)) (q (w 0x82e0ae83230f36 0x19a211ac2db0d1d 0x18cc13042378792 0x1adc2cf85a684c3) (w 0xb641e5882a8b0b 0x9ec09b86750c3a 0x1b522cfc05f0e96 0x1a3e0ae87490db6))))) (q (q (q (q (w 0xd560d083550e3d 0xefc09a81bb0599 0x7c00c845a859b 0x7e1da874e8033) (w 0x1a7e31e85e70fed 0x1ade0d0875705ad 0x1c0a362c5eb098d 0x172201dc2d90076)) (q (w 0x7c0ce47038d8a 0x1a3a00fc157036e 0x13f20abc10b0472 0x1c7e0df87ef0eda) (w 0x12623a0c4950d65 0x8321b0c36106c6 0x61e0ea81f3030e 0x81c37382cd0039))) (q (q (w 0x1d1a103c3a70b8a 0x11c2bc43638f2e 0xa9416b40478a26 0xa8407a87210c36) (w 0x55c3a4868f06a2 0x8e437280e7090e 0x57420741578cb6 0xc41da815e8543)) (q (w 0x15ca0afc2390dca 0x16c2152c5430b62 0xa942fe873b066a 0x48417080ad066a) (w 0x3d400a876306ea 0x6409b845b007e 0x55c150815f0012 0x39c10e870703ce)))) (q (q (q (w 0x1d1c372815d015e 0x9740de82390cb6 0x55e0df81b9025e 0x55c25281bf0ae1) (w 0x6540da81b9025e 0x4bc0ab833f032e 0x6820abc1bf0372 0x3d4320415f9042)) (q (w 0x196c35280e702be 0x814103862503da 0x55c12f87e302ba 0xe0c40f415f8472) (w 0x57c3e3814d025e 0x97c3f1815d06c6 0x196a0afc23902ae 0x12bc1fb41b58706))) (q (q (w 0x146409082ff0ec2 0x1b740d0425d8eba 0x6d412e80f501a6 0x2bc32d835f01ce) (w 0x56c103862503da 0x1f8c0ae8363040a 0x57c11c815704be 0x39c0aa86d281cf)) (q (w 0x1fcc42286d281cf 0x1fe43aa415781ce 0x57e11c86d50fc6 0xc1c1e486a70d21) (w 0x3d416b82d9055a 0x3f410f8787043a 0x14920dac1070472 0x1c2c3c341ed8126)))))) (q (q (q (q (q (w 0x36c39c8312840f 0xcc4136882884bb 0x74c0fa84790962 0x1f9a150c7c10f0e) (w 0x74c10f80af0d2e 0x12cc17a847b03ea 0xf1c1dd826d0662 0xa841b187e30fbe)) (q (w 0x97c0fd8141029a 0x5362ab8239038a 0x152a0e2c68d0a95 0xb442bb41f58aea) (w 0x7d409883bb0782 0xf241e381c504da 0x189439981eb015e 0x716097810703f6))) (q (q (w 0x15da0f5c3c90db5 0x7d62f8826d05a6 0x7d60fa83f50a71 0x1d740fa875b0aed) (w 0x39c0ab82070aae 0x1aec1c541f58472 0x10c441182af03d2 0x7ae11c81eb0d22)) (q (w 0x1d54037806d03e9 0x81c0f58557038a 0x14640a6812f0472 0x41c0ab80e70eba) (w 0x41c2a5811d0222 0x72c26b825e80db 0x14640a6812f00da 0x8e408e81070eba)))) (q (q (q (w 0x1602036c15701ce 0x16b2037c5130122 0x147c27f86e9008a 0x3442a5806f80de) (w 0x1b407381210aae 0x201c2c040918eba 0x1d742c480fd0a76 0xf243d5414d8122)) (q (w 0x1b6412e81e902ca 0x8e4048814d0d02 0xa82048c15701ce 0xefc12f81fb0282) (w 0x8e4048812f038e 0x2463ae815701ce 0x5060e387c10a45 0x147a0a6c5230a35))) (q (q (w 0x87c34080af0e5a 0x1e2c3a6835f03d2 0x146c0a0812f029a 0x24428c80930a42) (w 0x55c07382390eba 0x24440e878a8123 0x5361ba86a28283 0x71617a86df0a95)) (q (w 0xccc0fac30d0b01 0xe7400b82908543 0x9b4414839f089e 0x1240e284b30542) (w 0xe7c3d58405029a 0x212c0f4879506ea 0x1b409584d70eaa 0x206408585190aae))))) (q (q (q (q (w 0x55c0a087870122 0x1e1c3f4823901ce 0x55c07382390282 0x24623b854a802f) (w 0x50607380170aa5 0x12cc17a86df0fcd 0xf1c1dd826d0542 0x73c09f814b0e6a)) (q (w 0x7ec04841c58ff2 0x57c11c81c504be 0x2441fa85488123 0x5040af82190912) (w 0x5c036815703a6 0x42c28c80e70aae 0xf2416c85768123 0x1afc0e2825f0fbe))) (q (q (w 0x384150806304da 0x155c08a801700da 0x8740b0810b0a32 0x17b407381570f0e) (w 0x87c057869708ae 0x1b1a0a0c2390122 0x1e24182841f0792 0x58611c83750ce2)) (q (w 0x8740b081410eb1 0x42c2ab80910f0e 0x1b40ab80e70472 0x1d9c1cb4091802e) (w 0x24c3be41418b7a 0x5042db41618a42 0x12c42eb8161072e 0x6d413d873e838b)))) (q (q (q (w 0x8e410f85570aee 0x7b42db82e4836b 0xfd42a741ed8b0e 0x145c05a84d28523) (w 0x178c20c809d012e 0xa4418686e9065a 0x7d420b40b58eba 0x2d41af865b0836)) (q (w 0xf0c0a084bf0956 0x8e40738157040e 0x7b403681c509ca 0x2d600b80910eba) (w 0x7b405a83f50aa1 0x14fc07e81b503a6 0x2443ae815701ce 0x19f421840b5802e))) (q (q (w 0x1a0412e83210792 0x2d4068812101b6 0x39c11c820702be 0x24400b806d02ae) (w 0x26c3ae806e802f 0x24400b80e70aae 0x3ac09080d100da 0x5e0368091002e)) (q (w 0x1b61ee81eb0799 0x1d841da82770e46 0x4bc0e7813901c2 0x155c0868199027e) (w 0x40c08b811b0eaa 0x39c11c8157040a 0x9e43b0406f802e 0x166c014409181c2))))))))) (q (q (q (q (q (q (q (q (w 0xeec04885f50512 0x190c0f38731080a 0x4bc03687870432 0x46c3aa810d038e) (w 0x55c102806f0206 0x1b600b80e70472 0x169413e830705a9 0x1b541dd83e30792)) (q (w 0x10943904091840e 0xfac243800901ba 0x1fe4048826504ce 0x196a048c1cf0296) (w 0x9e42fb863b0c9e 0x73c0a583c9000a 0x40c037809101c2 0x4343aa811b022e))) (q (q (w 0x8e40ab820500da 0x1fe436a801701ce 0x45c3aa80e700da 0x5c11c8157040a) (w 0x39c11c8157040e 0x204388406d80da 0xabc353826a80df 0x1bc3c383cd06a2)) (q (w 0x1b434884310652 0x8e40ab811b021a 0xc9a036c01701ce 0x1ab416d84c90732) (w 0x7ac40685cf0092 0x1cd41af83290ff2 0x155c08686910862 0x40c08b811b0eaa)))) (q (q (q (w 0x39c11c8157040a 0xf1c0af4049802e 0xea41d9804907ba 0x39c08b806d074e) (w 0x16da024c0af002e 0x12fc1758471069e 0x3c422985770aa6 0x142428885490136)) (q (w 0x1d643fd85ff0aae 0xa2036c5570ff2 0xe2c35380a5064a 0xf9c0bc81650006) (w 0x75c0f387ab0e9a 0x71c0e1884b03d2 0x12435e85ff00da 0x1d5408d81170206))) (q (q (w 0x55c00b810d040a 0xd6200bc23901ce 0xbdc16a402986ea 0x1b634e80ec8093) (w 0x160a037c6ab0a75 0x13aa048c58b072a 0x2c429d40a5861a 0xfb41588668816b)) (q (w 0x6e43c2821c81a3 0x7dc0e98131033a 0x38622b84430d36 0x1c1c0e987bf0c25) (w 0x39e3d08785043a 0xa5436487850c15 0x3840fd80e70b1e 0x1f42070c4570886))))) (q (q (q (q (w 0x13f41a680570526 0x164c3c68581037e 0x241f880c901ba 0x5540ae815b0b1e) (w 0x2bc00b80e10b2a 0x164a02bc4550c1e 0x6fc0ae80e18de2 0x152c02b874b0cea)) (q (w 0x18641a2868880af 0x1aac14981a50b2a 0x894186877904ae 0x3cc2c440e78e0e) (w 0x1de4350829306ce 0x163c1f88593061a 0x183c245856d01ce 0x1a5c22a845300ae))) (q (q (w 0x152c29d85810136 0x2bc06980c901ba 0x17b4186833280af 0x9b404d869708ae) (w 0x16401c858105b2 0x1cfc004854b01be 0x178201cc0af0cea 0xb5c2c485d70aaa)) (q (w 0x8c0828493047a 0x36c0d18257025e 0x6940bf873f018a 0x3b4354854b0ef6) (w 0x15b411280af00ae 0x152a011c7850b1a 0x39e01f806101e2 0x11d40fb80230445)))) (q (q (q (w 0x95c0f2848b08a6 0x191c0d28131025e 0x15b4112819f0346 0x6943f040238f0a) (w 0x115c02b85d10886 0x17c07380090a96 0x8c01f805900c2 0x8843c2856d044a)) (q (w 0xe602b80388047 0x89438340238046 0x15b40d2803f0ba2 0x2402b819d0436) (w 0x1842a587dd00be 0x1842a5809b0c92 0x8a076c1350c92 0x1c5c304854b0136))) (q (q (w 0x1400380570446 0x17c004402381da 0x4bc0bf86470f6a 0x8c07681a90442) (w 0x90409740238072 0x165a01cc1a90442 0x20da02bc15d0046 0x3b630387650ee2)) (q (w 0x76c21681770365 0x3b42ca824f06d2 0x122c12c8257027a 0x89422a84530bf6) (w 0x1e4407785810b86 0x1e4c0e0803f0f3e 0x6142b680570b26 0x14ec0ae802300ce)))))) (q (q (q (q (q (w 0x1e1202bc0af0a96 0x15c0de87910f42 0x3b6364870c80af 0x3ce0ae80230af2) (w 0x884097817f105d 0x140c079815d0352 0x5740d48039025e 0x574011857901da)) (q (w 0x3b6087853a8073 0x95c33b82310b12 0x114c056848b066a 0x165437680ef0a4e) (w 0x164c0f1874d0ada 0x1c443f181e707e6 0x57401185790daa 0x643c881a503a6))) (q (q (w 0x14400a85130a96 0x854040800900b6 0xe401880af007e 0x662d0856c802b) (w 0x1662040c05b0e7d 0x15a077c15d0046 0x20401880510bba 0x6fc00c40518072)) (q (w 0x14403286a9034a 0x2bc011803f01de 0x57400a821d044a 0x5601c80810a96) (w 0x543e540198c3e 0x6404d854a80a3 0xfc4166859280af 0xcf437983ec80cb)))) (q (q (q (w 0x1f4416782b1006a 0x20617b87c70822 0xac401a828b07d9 0x75c16782cb0822) (w 0x1ce411f812281df 0xd7c32287ce81e7 0xeec16d84030732 0xc34199826d05a2)) (q (w 0x1e1407941178b02 0x2042c481170e72 0x4bc1f8859301de 0x163c00c805500ca) (w 0x16402f8009074e 0x8c0aa81970336 0x12fc22b85ed002a 0x14402b80e708a6))) (q (q (w 0x15b42c6867a8033 0x8fc3c285950a76 0x75c06e87390f4a 0xa8437585888103) (w 0x12fc00c8081022e 0x115c22985ed0916 0xfc42c980ef01ce 0x163c02b8065025e)) (q (w 0x16402f8009074e 0x8c0aa81970336 0x53200cc01500a2 0x7f422f4057870a) (w 0x153202fc13d03aa 0x1e642c44065845e 0x39e03083028103 0x180a077c5ef0999))))) (q (q (q (q (w 0x6942ed40c38186 0x11d43d140f385c6 0x1c41cc41178916 0x15b429d836708a2) (w 0x142a038c5610b12 0x1f0c29d411b8b7a 0x42c2c641398b12 0xc741f6414d820a)) (q (w 0xbe42fc834b0762 0x10320abc0550342 0x169c0bf83e90252 0x57e3ed858e8253) (w 0x13dc2ab41298252 0x4a41d483ce82cb 0x169c0bf817b081a 0x2dc2c0412987d2))) (q (q (w 0x6fc38140b78a76 0x1df4374811a82f3 0x4ba08dc4b10bae 0x35c38e4145828a) (w 0x16c09b81a2832f 0x175c1cb81608333 0x1f3c2c441618962 0x1c1c0cd807c833b)) (q (w 0x24344819b81a6 0x6d609a8137032e 0x560da801508b5 0x6ee2b881bb025d) (w 0x8f410f81d70011 0x4bc00e8570837b 0x1cf40de8061074e 0x1f2a00ec19700b6)))) (q (q (q (w 0x20b439f405b802a 0x1d0425941bd81b6 0xc3430083330e6e 0x1c6c2c0826d04f6) (w 0x70e0de80f7011a 0xa41bc82ef0249 0x3dc39b807f08ce 0x10240a583c08053)) (q (w 0x1fe328827b0776 0x1d7c0e182430051 0x65c2b681bd01ee 0x69402d807f0c02) (w 0xe9c00e81a30342 0x5c2ab81b5002a 0x1d2c09b807e802b 0xed4203820a803b))) (q (q (w 0x1840ae845b0dfe 0x70c32f84668053 0x8ec0d08355034a 0xbcc0fb812f0262) (w 0x122c2c98475059a 0x8942c6825507e2 0xe9c004875f0e6e 0x2342c7856d0046)) (q (w 0x1840cb81bd01ee 0x7601483a7003a 0xa630281030871 0x6fc0ae83c11051) (w 0x19d413d81370372 0x4ba02dc74b0ca2 0x8cc12d81a1026a 0x24069806100fa))))))) (q (q (q (q (q (q (w 0x7600e802900b6 0x66c014c1990011 0x5400e805080b7 0x35c10b802880a3) (w 0x21c3e5402981a6 0xa600e802903ca 0x20f409a81bb0341 0xa600e8029025e)) (q (w 0x57422d872f00b5 0x16c00e87ca80b7 0x155c00a80510052 0x14b4331856e802b) (w 0x168c05f84f0803b 0x155c3ed83ee8053 0x74296855880a3 0x143428a8398803b))) (q (q (w 0x1f615182d880b7 0x180a043c5d507bd 0x6c00386f50146 0x18426281a102d2) (w 0x28e1af86c28037 0x143a07bc0570741 0x197c32c415d8456 0x9d414c826a832f)) (q (w 0x3c40c585aa8337 0x68e19d839a8317 0x6d63b582b7071d 0x23e100808f1069) (w 0x57633f85e702b9 0x1c6208bc11709a9 0x16437e83b90c96 0x16bc34b4059853e)))) (q (q (q (w 0x14434f41b98136 0x157c2a3853703aa 0xc4a028c7db0b22 0x177a003c29f000e) (w 0x6d60da86df05b6 0x111c32687e700c9 0x11b42a2406589ce 0xc2431d83710a9a)) (q (w 0xf5415a80650832 0x151c31983d10746 0x1642ab83f903aa 0xb6c2ce8037015e) (w 0x14ac018829f05aa 0x37c06c8541019e 0xc240dc4065800e 0x9b42ce80af0c76))) (q (q (w 0xc414f806505b2 0x13c02841bb800e 0x33c02c81bb0aa6 0x13e00380d901be) (w 0x15742c581d50979 0xdc41af86c30a6a 0x6e4184863b0b6a 0x37c06780af0136)) (q (w 0xb6c16c826d0b3a 0xf4415a806505aa 0xc414f804f006e 0x20c0044007800e) (w 0xac1074037800e 0x1eb412b402b841a 0xa423f83c4809f 0x10404a405188aa))))) (q (q (q (q (w 0x1661c384328083 0x189c2ab40658496 0x36602a8556819f 0xe6a0ddc1c10aad) (w 0xdac24f833104fe 0x2c0fc41bd86da 0x26c22984750dbe 0x68e2eb81a28383)) (q (w 0x155a0e1c1d503f1 0xb040dc415582aa 0x15e418680bf0052 0x127426741c58b02) (w 0x73e3748580838f 0x1e8c15e81a308f1 0xb6c21741a39066 0x1be42ab41d38926))) (q (q (w 0x4cc21e846a83c7 0x17e128805e83cb 0x1a820f3c5ed039d 0x26c18680bf06c2) (w 0x70a0f4c5810672 0x26c2bf41c38136 0x19ca0f5c5950a96 0x7142b041ed8136)) (q (w 0x19e42a541c58136 0x4ac0e641f58ac2 0x1c0c3a686af0cae 0x4ba102c3dd0b4e) (w 0x92c1268257107e 0x1932103c205044a 0x82e2b68595045a 0x83e2c4819d0575)))) (q (q (q (w 0x4a4104c209025d 0x16243e582bb0dde 0x2fc1fd85570572 0x158405f820f0ac2) (w 0x4bc40e84ee841f 0xae43e586ef0252 0xd3210ac3fb0aae 0x43c2df878d0586)) (q (w 0x121429384590972 0x15b42ca820b011e 0x83c2b08215017e 0x19ac0c4420f8b02) (w 0x62605f85bf09ba 0x140419485a90715 0x8ac102874d086a 0x64402285c7044a))) (q (q (w 0xf740c4803f031a 0x15e20c4c0bf0aae 0x7540174191841e 0x614230849b074a) (w 0x85618683c307fe 0xc3410a81890ad9 0xa3c22786588313 0x62417b88190caa)) (q (w 0x64410783dd0ac2 0x75404d80508313 0xc3405f858f0b72 0x16e2028c1890ac2) (w 0x2fc105848508b2 0x14602885610313 0x160201ac8270069 0x15e4386805180a2)))))) (q (q (q (q (q (w 0x66e18a819a8323 0x168a028c0510b25 0x139c17a85bf0082 0x1060ea843b09d2) (w 0x89c02081ff0be5 0x2fc0d8804f0452 0x10dc0f4404183aa 0x162418681ed005e)) (q (w 0xfc415c81b183aa 0x644028856107ea 0xfc402041918b02 0x16342f940418ac2) (w 0x109c02085130232 0x15840c480bf03aa 0x15b42c0819100a2 0x146220849e8083))) (q (q (w 0x62616e836d0731 0x16141c0875103dd 0x202c277419187ba 0x6dc023812f0152) (w 0x18c40d285610dde 0x6de020837d07ba 0xd7c2b985db0a61 0xb6c3a886b507f6)) (q (w 0x6dc2ab85850322 0xdf41ee8631034a 0xf20c8c5610082 0x1a40c4844b02e2) (w 0x11342eb8095041a 0x124424980bb08fa 0x1b440fa85d10916 0x75417180a9045a)))) (q (q (q (w 0x3ac28980470b2a 0x254021403d8af2 0x7f4242843b08b2 0x1a60d781ad00be) (w 0x2640a9843d08dd 0x1a441a85cb012b 0x6b40fa80bb0172 0x144c023859503aa)) (q (w 0x15841e1803d01d6 0xf62c487cd0322 0x155c034c6ef025d 0x13bc2bc83fb0252) (w 0x2661ee87c90bee 0x12c16f826f058d 0xe94267843d0f62 0xd6c18482930832))) (q (q (w 0x12e1e1835f06b2 0xc6c0b982df07b5 0x136c21580e50732 0x175c10681890096) (w 0x11f425384ed0bf6 0x124c05780bb0172 0x1b44027848b091a 0x2a611681d50786)) (q (w 0x13cc0bb804b0859 0x11f40d984a909c6 0x17c0fe84830902 0x8b40ea83c3027a) (w 0x12e05c80bb015e 0x172c41a816d0129 0xf0c05d80b90096 0x82a025c0a903aa))))) (q (q (q (q (w 0x16540258095902a 0x19c1ff857907f6 0x10401e85610132 0xf62bc870d0b12) (w 0xd4c05786e10129 0x57429d837b08e6 0x1c3c2b081d50136 0x12e01e8041053a)) (q (w 0x19e37085f706a5 0xd7401f83090369 0x14ec1bd80cb1076 0xdc1af809b02ba) (w 0x75428486e30012 0xa742b085890b26 0x200c2ab4095800e 0x252054c6e30133))) (q (q (w 0x15b4020803d0096 0x1654023869e807b 0xddc1ba857d0a76 0x13bc03440478cbe) (w 0x3b4293404b8252 0x165404784bd00d3 0x7542ab80470096 0xf42b087cd0136)) (q (w 0x65a023c5990082 0xbc4343404b8e1e 0xbdc054408f8cbe 0xa740478353006e) (w 0xf6020803d008e 0xddc2b384bd0a5d 0x15b2023c393068e 0x2563e5803d807a)))) (q (q (q (w 0x118c1de87b30825 0x2024188862d04d6 0x19d400440a98196 0xdf409481690152) (w 0x70a054c007074e 0x11d40e0843d0d72 0x95c027848b0176 0xf5c02840ed83aa)) (q (w 0x13241cc842d0556 0x55c289405189f6 0x4f60d2816b035a 0x12fc0de8051072d) (w 0x115c22982f50bda 0x110421d81b30086 0x26c2c783ff027a 0x7f40ff8595045a))) (q (q (w 0x13c05c80ec8087 0x165411681ff0086 0x14ec0548595106a 0x1f6c0ea809b02ba) (w 0x15842c4858f07f2 0x384020803d012a 0xfc3654043807a 0x203416a835704da)) (q (w 0x9a414b82ed06fe 0x10e021856c80a3 0x7542f485bb0ab5 0xcf42c6809b0ac2) (w 0xbdc1be86f3066a 0x3840218041012a 0x26c31f40a9807a 0x2c434640ed8b1a)))))))) (q (q (q (q (q (q (q (w 0xa5c168853b04da 0xbdc00e80ed067a 0x19642b081d5066a 0x2a401e82fb0cbe) (w 0x7602180950082 0x163404d88350b29 0x10c2b0801d021e 0x7601e80e10152)) (q (w 0x1964028831f04d5 0x14bc065856b05f6 0x2404d8047097a 0x15bc1fc85570f6e) (w 0x1c02181d50152 0x15a42ac8041012a 0x2b200ec01d007a 0x4ec0f24041867a))) (q (q (w 0x7543d180b903f2 0xaa424e86b88087 0xe5c185827f0026 0x11e34583310736) (w 0x3840df80330c15 0xce098858f0fb6 0x1463458753072d 0x10640578309069d)) (q (w 0x9840c783a30426 0xff441840958aae 0xd7c40283990d2a 0x2540c286e3006e) (w 0xa74028875d066e 0x12fc0e180330786 0x7ec23f84e10886 0x156c22a845708a6)))) (q (q (q (w 0x26c1c982b90dbe 0x108c045403383aa 0x4b419a875d06be 0xe6418883210a76) (w 0x2c40b4817b0736 0xb6c31685d7015e 0x1adc23c806d033e 0x4c42c981c3037e)) (q (w 0xfc43db86270012 0xe4c003858f0fb6 0x28c01b408b8136 0x1dac13d82db015e) (w 0xfc045862f0eb6 0x5f2019c09b0066 0x1f6c1f8859305ee 0x110c0e181310b1e))) (q (q (w 0x45429d408b88ae 0x162404d867f0147 0x22e01985890116 0x1b8c01b808f0b11) (w 0x138422181c3012a 0x1b7c22a845708fe 0x18f204ac29d03aa 0x11542c5853508fe)) (q (w 0x1a5c04785f706f6 0x20ec13d80af006e 0x25401f862f0ed6 0xcc0ea808b053a) (w 0x4ec02340338ac2 0x110c2f684bf0386 0x1b7c23b845708a6 0x7e2023c1d50136))))) (q (q (q (q (w 0x2e005800d0ee6 0x2bc1d787090d31 0x6fc03681a1033e 0x11c01f85990136) (w 0x3601987cd0aae 0x6fc08680b500d9 0x1d742bc83f30b26 0x1f342ab809b001a)) (q (w 0x362b083930066 0x84c0ee816f08b9 0x11a400080bb0056 0xcc4009813b0266) (w 0x11fc22185ed0386 0x11dc22a8457061e 0x75404d86df0d16 0xd641bb832e8003))) (q (q (w 0x1341988309058a 0x2ec02184790962 0x75400580eb015e 0xb142bc400b8136) (w 0x404d800b0be2 0x1d72000c7cd0b12 0x2c4051800b8fea 0x42cc81bf00da)) (q (w 0x158404d87cd0aae 0x1602000c033001a 0x164c1f883f50362 0x158400082b90726) (w 0x6fc3ff806c801b 0x1ff410440138136 0xc340f584b70252 0x4c3ed858f0b02)))) (q (q (q (w 0x4006809b01d6 0x3600081c50ac2 0x4a019c2450405 0x45429940138002) (w 0x7542c1857b097a 0x1084214858a8087 0x11fc27086590c9a 0x12dc19a845506be)) (q (w 0x2fc18681ed0b72 0x1412021c09b0086 0x106c0e584150f4e 0xe8c12384310e06) (w 0x10c1ee87fd0eea 0x7540af85570136 0x1584000800d0132 0xa9c18c81c6801b))) (q (q (w 0xa425b8281074a 0xc340f681b9005e 0xae404d8581017e 0xf0c006818503aa) (w 0x4c2b0800101c2 0x712006c561001a 0x3ba000c00d0002 0x15435b400d86d2)) (q (w 0x6fc3e3401385f2 0x197c08e828700c6 0x1a4c3ad838f06a6 0x1f52014c2f7000e) (w 0xe3a017c09d09a6 0x1b8403383dd0d62 0x11e000854a8087 0x203a026c7d50b01)))))) (q (q (q (q (q (w 0x1c9401b405580ba 0x26414e80610dc6 0x145a031c047020e 0x1604186832d0f86) (w 0x50425f84ab096a 0x41c08185610eba 0x14ca033c59301fa 0x18c033406d8022)) (q (w 0x155a031c589008e 0x1edc00440678cca 0x166403180e08117 0x51404380e680c7) (w 0x9142e485eb0e86 0x21e3ba8179037e 0x10c21a86a70fe1 0x1ff404382470752))) (q (q (w 0x2204ac12907ba 0x35407a862f04f6 0xa7400388490c52 0x1b43b485808133) (w 0x40c1e185610eba 0x25404c853d0572 0x18c023810701fa 0x12fc0ea8448812b)) (q (w 0xd7c20d851d0ac2 0x91c1d184ef0e9a 0x4a43fe8087025e 0x11c03181070206) (w 0x10f40934087812a 0x9c401581a3061e 0xcb4423817303f2 0x15e427a820d0126)))) (q (q (q (w 0xdbc11780e30a4e 0x12ac2fd85950a76 0x12fc260847b088e 0x7543ae87d30992) (w 0x3f408381030ac2 0x21e0238087012a 0x2560df80610d6d 0x9c1a1861700b1)) (q (w 0x1d2c3958135025e 0x9243ed85cd037e 0x21c2c7810d0222 0x9e03181290002) (w 0x4d409780330241 0x17340df872b0026 0x163c00080270fb6 0x60318129010e))) (q (q (w 0x1f6c0df801b0f95 0x21c2c780010206 0x1c7a000c0630252 0x403080950dee) (w 0x21c2c787db0206 0x21c3e58063008e 0x4dc2ab40018b12 0x9e0c281628037)) (q (w 0x732019c18502cd 0x56c2ab4059830a 0x186030855680c7 0x188a043c1950aad) (w 0x1bdc2ab4095830a 0x2a60a385568133 0x155a058c7050aad 0x1c042ab40b58c12))))) (q (q (q (q (w 0x2ee0c282608173 0x136205fc1850ee9 0x80c2ab40cb830a 0x39e141855681c7) (w 0x155a075c6c90aad 0xbcc2ab40ed8cea 0x3d6309855681df 0x155a086c5630aad)) (q (w 0x7c2ab4111859a 0x4560c28584803f 0x155a08ec59f0aad 0x642ab40398072) (w 0x8e01185568033 0x155a093c6010aad 0x6642ab4133883a 0x30e0618556826b))) (q (q (w 0x155a09bc79d0aad 0x614103413b8dde 0x4e0098556827b 0x155a0a0c1850409) (w 0x1b8c2ab408b8116 0x51e1d187d4828b 0x6000810b008d 0x2d2023c0f90c55)) (q (w 0x122c046847d1022 0x54e11686cf106a 0x19b205ec0bd04e5 0xccc1a4803f04da) (w 0xbd425584b501e2 0x4a078c4c9097e 0x24c41a40138376 0x3543b541578402)))) (q (q (q (w 0x5142a580610012 0x30a06ac007053a 0x46c23c40c38872 0x30405a808d0f46) (w 0x30c00480fb0b26 0x47407c858d0eba 0x8ac200804e816b 0x164c29d80b700e2)) (q (w 0x2d42c0830d0002 0x158406a854b0ada 0x13e2cc8001007a 0x1c6000803d0a95) (w 0x14ec0828817022d 0x41431540b581fe 0x15842b680b50183 0x13e027800100e2))) (q (q (w 0x1f5c0a781a504a5 0x42b640d59072 0xb6c22281468237 0x3bc36685811026) (w 0x1941af83810712 0x4a409d812f09de 0x1ac053852680cb 0xfc17180f90c6e)) (q (w 0x1cc06a8513087e 0x4c400781a50376 0x7cc099802b0416 0x11d423e844d0bae) (w 0x15e424584910926 0x7540a986cf106a 0x1940238595045a 0xac21f8316801f))))))) (q (q (q (q (q (q (w 0x27404b847d09da 0x75412a81170916 0x3cc31840478456 0x1624021837d0af2) (w 0x1842032c51307ba 0x1942c080b70bca 0xd7c023862b0202 0x4ec09781db09de)) (q (w 0x8ac1e184270252 0x6ec3a240478a76 0x11f42eb81330732 0x15e4245849308ea) (w 0x17a032c1530d9e 0x17e2ed83990b66 0x19c05c819b04c5 0xb8c174857908ca))) (q (q (w 0x144c02f82db05ce 0x1f94032862b0202 0x14ec11580470b2a 0x158408d8589001e) (w 0x13c1ff80010786 0x2d42b6400f80e2 0x4038800f0ac2 0x1c4000856d0182)) (q (w 0x11e401800f801e 0x13e063829d0625 0x11ec22381870b81 0x12a02fc22d092a) (w 0x12e1b9829d050a 0x125425c813d0271 0xc343ea84e709ca 0xe8c2bc80430b02)))) (q (q (q (w 0xfec2b0811b017e 0x196000800f008e 0x11ca033c2f91049 0x604013406b818e) (w 0x18a41d587bd0566 0x15401b860d0dae 0xa7405d870f00d6 0xba013c347000e)) (q (w 0x25c273847d0056 0x1b3c41a805f0916 0x392015c22d03aa 0x127422081df07b2) (w 0xbe26784d1092e 0x1b4401bc1a70731 0x13b424a85d709e6 0xe9402684e709ca))) (q (q (w 0xac0ff81fd005e 0x67400883370672 0x15e42ca80270b02 0x158403280710b12) (w 0xfec08d80470786 0x42408a4027801e 0x34034402b85ee 0x16042ca830d02ae)) (q (w 0x15e40ea804b0056 0xfec01385610a96 0x3c000803d0236 0xdc12b400d808e) (w 0x3e24584bf09e6 0x382013c0f90185 0x1bec045402b801a 0xafa017c061000e))))) (q (q (q (q (w 0x33c0b481310bb2 0x742a54037801a 0x19bc308403d8002 0x2042c080b70456) (w 0xbe07c802f0a76 0x45c01b80270a75 0xbc2c685270126 0x4a400087cb00c2)) (q (w 0x754006811b0056 0x20ca013c03d0ac2 0x3dc293826d066a 0xbdc082814d0172) (w 0x1584006802b0f96 0x34393803d004e 0x19340a8820c804f 0x34367848b08fa))) (q (q (w 0x8b40ea8001003a 0x18ac01787ca8057 0x9c2ca802b0a96 0x46c000801d001a) (w 0x34393856103aa 0x9e0138594801b 0x152c08d814d0055 0x400e8561004e)) (q (w 0x2240564001801a 0x760eb8000801b 0x2013c2330001 0x564000402b847a) (w 0xde4208000805f 0x201ec0df0001 0x36c000404781ba 0x15606b8000809b)))) (q (q (q (w 0x202fc2190001 0x3140004061819a 0x1a6069800080cb 0x2035c0c90001) (w 0x87c00040718442 0x226121800080e7 0x2045c2230001 0x18c000409382aa)) (q (w 0x25e10b800080c7 0x204ec6610001 0x2c400040a78e0e 0x2c61f28000815b) (w 0x205ac81b0001 0x1e3c00040b78c4a 0x2ee39c80008173 0x205fc7a50001))) (q (q (w 0x1cfc00040c18c2a 0x31606580008187 0x2063c6d50001 0x1cc400040c987a6) (w 0x33632980008197 0x2067c0e70001 0x1b0400040d382ea 0x35e369800081ab)) (q (w 0x206dc6670001 0xe40004017802e 0x3760d480008073 0x200cc0190001) (w 0x49c00040238046 0x600a800081bf 0x2b200ac7af025d 0x50c3ec40ad890e)))))) (q (q (q (q (q (w 0x74412740e58292 0x3be00c87d681cf 0x47a070c03701c1 0xed43ec40418082) (w 0x3de070802281e7 0x45e06b80dd025d 0xe601c80f70ae1 0x1dbc1dd809905ad)) (q (w 0x3ba04cc01b04f6 0x3be01b87ef075e 0xb5a07bc2c90775 0x3dc204811b875a) (w 0x21c38c82970306 0xe9c07780370946 0x6e2043c039006e 0x160429d830d0166))) (q (q (w 0x152c251803b04da 0x44409780c101de 0x21c01b83a70126 0x2fc04c80df00e6) (w 0xdc1d38111025e 0x37c00e80930072 0xe4088812f0132 0x1f2c01b83a70126)) (q (w 0x7c097403b806e 0xec01c80eb01ba 0x4340b287ee803f 0x3ac08b807101ba) (w 0x7e00f803b0072 0x11c06f80990f95 0x38401b83a7003e 0x15c38784328077)))) (q (q (q (w 0x48c40c82f70546 0x4c04b8063002e 0xec0498111025e 0xe9c04c80df00d6) (w 0x15e00f80e1006e 0x104409083ad01a1 0x12ec0718781019e 0x1c6308858080c7)) (q (w 0x155434b84550c1e 0xd41d682fc810f 0x47c05581f0806b 0xbdc01a865903c2) (w 0xd4043854a806b 0x1ac03a805700c6 0x44404c812f01be 0x25c04980af0026))) (q (q (w 0xdc1d3801f00be 0xdc3e5803b01c2 0x11c01e80088027 0x1ac0308008806b) (w 0x5406c8122806f 0x35c00b80370056 0xee00980ed003e 0x2e407a83b705b1)) (q (w 0xf606480a701b6 0x1dfc03a80410075 0x36405480e50012 0xac00a812f0062) (w 0xf400b80d70f76 0x7c0768035006e 0x9c09740158026 0x3640bf80e7026e))))) (q (q (q (q (w 0xc8c1da88390fb2 0xd401b803d002a 0x56009801f01da 0x20e2018c035003d) (w 0x4c00dc01b0032 0x542cc40318062 0xd61da80b4802b 0x15c4011c0130045)) (q (w 0x32c0974015802a 0x3cc056403787ba 0x7c00980230062 0x16042aa86108077) (w 0x6ec3c18034807b 0x8c01880ad0076 0x4c00d8015003e 0x56015812e8027))) (q (q (w 0x4e01180130f95 0x15404981350011 0xe4000801300d2 0x640f1401b8026) (w 0x6c00980010126 0xc0417c805a8003 0x2dc12f401385b6 0xc8c0634019804e)) (q (w 0x7e39380008037 0x1b12011c7cd0001 0x563e085c9002a 0x2018c0170ad9) (w 0x19a404040359006 0x13ac13686a10526 0xc3429d88430166 0x114c2458581027a)))) (w 0xe604d80170dbe 0x6340fb85d30d65 0x1dc62b0326 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(3,14698537099),(5,1008912425846251548),(6,65289853400911829846352008),(7,68457777324311799927941266106827087919),(8,3911146643373922385998),(9,58491143578509411733107989949089710095),(10,1139543212647907500),(11,2072769),(12,106115020226714),(13,9298240006267967275178),(14,12148170899),(15,234),(17,206),(19,12953559221),(20,72846451614926377840025758),(21,16980091061),(22,32039633637626512138633243),(23,15772000427),(24,2072640),(25,1053936882281431087),(26,240),(27,9335137998011389788328),(28,5132046387855243785607617479696398),(29,684582880642514959),(30,12766281929273040404506),(33,1139543212648259791),(35,14698111123),(36,1085491219147604110),(37,1085496717913841871),(38,14698143899),(39,8670956116772008468626),(40,7139990078500178130803642557710350),(42,10671579275),(44,7084346956007787855919),(50,10671595675),(51,1085481322938622097),(54,539789009146537413767552679964),(55,12765849529274463830047),(56,190230142091290),(57,12617924762),(61,1058466322848080019),(62,70730204160229230425260170),(63,8338860663757503455367),(65,1058466873409659027),(68,16980091037),(69,11946770586),(71,1013431426891768010),(72,76170591758919554547974169),(74,7084382987553854324783),(75,12684976283),(78,129205569691802),(81,15101075484),(82,50032745373725),(88,16980467885),(91,12416622746),(93,120410080772243),(94,2150160748464657939917601346150427),(97,10671579270),(98,1053940179675463727),(99,12617941162),(102,1058466322848481437),(105,129203287834763),(106,11409768594),(110,12148097178),(120,106695340947418739422519318),(137,1013415479005937692),(138,76473450479729097831481391),(141,128107064975502),(148,16980517037),(160,76473450479720301470130223),(176,15828315341416295006296),(197,2398328957001978265614),(206,138553499271261),(213,1441231049958326319),(228,132505044066449),(231,188031118802966),(233,176485642805336),(243,231461828100118),(264,132505111371945),(282,1058466322847948881),(283,72846525446941967486861483),(333,129207784661197),(336,188031118655510),(342,113813212414094),(416,15034163405),(417,15034163352),(423,1058466323049865370),(454,1135030266232520860),(553,3383583),(586,3547457),(592,1139543212648300761),(597,3383639),(598,3394610782213591580694),(602,3383643),(611,9335137998013873062076),(613,15237947467412210933848),(623,114363102060679),(629,409872651033763869),(631,1139543212648267957),(670,1135026963334570077),(682,1135030266030686301),(710,12886147129),(724,1058459725644046478),(747,3514721),(758,3449175),(775,3416411),(780,129206173802669),(782,114363101986951),(784,1441187618644942865),(788,76170591763467142023053466),(789,10201079865),(790,132505379938511),(794,1139543212648317098),(796,1139540462124204220),(808,114363102126215),(814,932336942758183047),(833,132506990420137),(834,4381495706021261461097490666356870),(848,3394610782210705539094),(853,12765709898993713274909),(857,175932061524016),(875,8670956116774760267930),(879,19193389070),(903,132505044336841),(905,9298023808193931870364),(906,9298023808193931911324),(916,932332544376094855),(934,1139544862318485692),(941,1058466322915647630),(942,15033630809),(949,1058466322848104590),(955,1085481323139948679),(958,12618581872587074895894),(980,12987642854854590472272),(992,1139543212647907497),(994,1085495067438227601),(995,1085495068646301872),(996,132506990485649),(1010,138548934877277),(1013,1441255794271592495),(1025,1966127),(1035,1245207),(1051,1139543212648169641),(1057,45084674613262),(1060,132506923425997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521467,get4 s2521467 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521467 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x9ac015841f0e99 0x16a40e487c9025e 0xfc02283dd0a26 0xd409480430072) (w 0x42a580230062 0x2f41cc4031803e 0xd9419b86a10692 0x1d6c17c81228073)) (q (w 0x10614e870f019a 0x8c419c8337001d 0x162429d80510fca 0x3342ca856d0316) (w 0x414e804b0e1e 0x1b7c22984bf0136 0xa0401c8588801f 0x16542c0830d1086))) (q (q (w 0x115422984bf0c1e 0x1b7c22b809b03ce 0x43c186806e80a3 0x15b40c5862b0b02) (w 0x183c00780510b2a 0x404d86df08aa 0x8c01a83c30572 0x12c020400f8062)) (q (w 0x12b2020c03f0046 0xb5416b829304da 0x11401f80f10026 0x26c2c0830d033a) (w 0xc3427581128027 0x1402025c5650a0e 0x464087850b014a 0x124149804b0076)))) (q (q (q (w 0x11404d80410026 0xd4000800f007e 0xe62007c0310046 0x1c3f28009046a) (w 0x33431480470b12 0x8c424829d0e1e 0x1b7c22984bf0062 0xc3401c4007806a)) (q (w 0x115430783390b02 0x17b40e78453097e 0x1aac005401388ae 0x4c2bd877d061a) (w 0xf0c15c80070b2a 0x183c01880230136 0x1b7c22b85ed08aa 0x1aac0514007801e))) (q (q (w 0xa42ca8581061a 0x1b7c22a860f000e 0x3c01a80230062 0xbe408d87c4800f) (w 0x1c01f80450a26 0xd40118001001e 0x502003c54b003e 0x4b4019400b8112)) (q (w 0x3e06280d503b2 0x2600380d30011 0xd0409580b70d09 0x10c1c8824f04ca) (w 0x1e430c80e9024a 0x20c05d80530622 0x1dac1a7807b053a 0xa604484c68027))))) (q (q (q (q (w 0x234050875d03cd 0x18e417c87ea8063 0x1ddc00083dd0c3a 0x1f2019c00700ba) (w 0xe630e827b05da 0x2540a4800d0c59 0x40400a811500b2 0x8c000875d013e)) (q (w 0x3601a80070162 0x72441b81d30355 0x13bc21a812f044a 0x724097401587ba) (w 0x1254112802b0356 0xe5c19484c90e9a 0x3400a835f0716 0x15b401188490162))) (q (q (w 0x162401a80010016 0xe62005c0350942 0x175c01e8349005a 0x6ac2458493096a) (w 0x40429d830d0462 0x1d7419b85810b2a 0x3629e856d0672 0x12fc17c84cb0b01)) (q (w 0x442c14015872e 0x125400a81ab0462 0x341cb806d0992 0x144a006c56d0a7a) (w 0xe5c26484950c42 0x3e43ae858d033a 0xfec2b6800d01f6 0x1c005858907f2)))) (q (q (q (w 0x4c0118001006a 0x8c01a80070012 0x2e00083f90b1e 0x2843d480310985) (w 0x1ca426f82db0b12 0x494007804f0052 0x28401084df00ce 0xc00287770e52)) (q (w 0x401a80070016 0x30c00340038046 0x52401880248017 0xdc24783b50f82) (w 0x15b404b80330c6a 0x1ddc02680b1098e 0x2c02e827b0c3a 0x1c00180350046))) (q (q (w 0x12fc1cc8588801b 0x342aa803d096a 0x134057861d05b6 0xc005805d00ca) (w 0x17401c80070046 0xc02a804d0016 0xe01a80070046 0x99414d83b30dad)) (q (w 0x2e00b829d0c52 0x108c108832b0c59 0x740428077025e 0x10b40488528801b) (w 0xf540b082db09f2 0x9c09786830422 0x164c0068073044a 0x43ae834307ea)))))) (q (q (q (q (w 0x2c2aa838d013a 0x40c00b80fd0046 0x2e00480070006 0xc1c3418019025d) (w 0x41c1dd807f051a 0xab426f865d013a 0x8416c83c90796 0x1406a805d0e52)) (q (w 0xc01180070016 0x12d40384005803e 0x16243ae8397097e 0x19408180170aaa) (w 0x1c00280af009a 0xf8438940038006 0x22c06383cf0036 0x23c041400581ba))) (q (q (w 0x260048003053a 0xc17b81150001 0x1c541d487c68017 0x37404580c7000a) (w 0x10441d68236800b 0xa82006c2f70f8e 0x12ac1dd826d102e 0x4fc205848b078e)) (q (w 0x69402c814b0d66 0x15b4002802f001a 0x164c17b800b0012 0x8c084800107ea) (w 0xc07f80070006 0x200a002c01f000e 0x8c39484df05ee 0x1400180070002)))) (q (w 0x60018007020a 0x4001810b000d 0x1c32880070186 0x8c001803505ee) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h60 h80 h95 h115 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u121 := (R u127 (R u123 (R u115 Z3055 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u27 := (R (R (R Z4048 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u43 := (R (R (R Z4122 u60 60) u107 107) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u57 := (R (R (R Z4165 u60 60) u121 121) u124 124)
  have good : Claims4 f s2521467 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u27 Z1400 27),(R u55 Z2869 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R u34 Z1801 34),Z3593,(R u65 Z449 65)⟩,⟨(R u80 Z808 80),Z2057,Z3896,(R u80 Z808 80)⟩,⟨(R u82 Z1115 82),Z2365,(R (R Z4131 u60 60) u124 124),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1497 u95 95) u125 125),(R (R (R Z3012 u114 114) u121 121) u124 124),(R u65 Z129 65)⟩,⟨Z543,(R Z1900 u97 97),Z3651,Z543⟩,⟨(R u80 Z825 80),(R u98 Z2148 98),Z3931,(R u80 Z825 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2482 u111 111) u128 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z302,Z1535,Z3328,Z302⟩,⟨Z645,(R u55 Z1970 55),Z3759,Z645⟩,⟨(R u82 Z998 82),(R (R Z2270 u107 107) u124 124),Z3965,(R u82 Z998 82)⟩,⟨Z1218,(R (R Z2699 u114 114) u124 124),Z1218,Z1218⟩⟩,⟨⟨Z346,(R u34 Z1719 34),Z3491,Z346⟩,⟨Z666,Z2019,Z3835,Z666⟩,⟨Z1069,Z2330,(R (R Z4063 u60 60) u124 124),Z1069⟩,⟨(R u18 Z1303 18),Z2783,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1455,Z2904,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z489,(R u98 Z1829 98),Z3613,Z489⟩,⟨(R u80 Z812 80),Z2064,Z3906,(R u80 Z812 80)⟩,⟨(R u55 Z1133 55),Z2375,(R (R Z4139 u60 60) u124 124),(R u55 Z1133 55)⟩⟩,⟨⟨(R Z190 u66 66),Z1502,Z3196,(R Z190 u66 66)⟩,⟨Z581,(R u34 Z1916 34),Z3684,Z581⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),Z3939,(R u82 Z906 82)⟩,⟨Z1187,(R u123 (R u115 Z2622 115) 123),Z1187,Z1187⟩⟩,⟨⟨Z310,Z1542,Z3341,Z310⟩,⟨Z650,Z1985,Z3764,Z650⟩,⟨(R u82 Z1008 82),(R (R Z2297 u47 47) u61 61),Z3977,(R u82 Z1008 82)⟩,⟨Z1227,Z2736,Z1227,Z1227⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1739 98),Z3500,(R Z377 u16 16)⟩,⟨(R u80 Z713 80),Z2029,Z3849,(R u80 Z713 80)⟩,⟨(R Z1074 u81 81),Z2339,Z4074,(R Z1074 u81 81)⟩,⟨(R u82 Z1323 82),Z2794,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1471 u31 31) u61 61),(R (R Z2909 u119 119) u128 128),(R u1 Z103 1)⟩,⟨(R u43 Z519 43),Z1850,Z3617,(R u43 Z519 43)⟩,⟨(R u80 Z817 80),Z2097,Z3914,(R u80 Z817 80)⟩,⟨(R u55 Z1145 55),Z2381,Z4161,(R u55 Z1145 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1516,(R (R Z3225 u125 125) u128 128),(R u65 Z231 65)⟩,⟨Z621,(R u98 Z1937 98),Z3722,Z621⟩,⟨Z917,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3949,Z917⟩,⟨Z1202,(R u115 Z2630 115),Z1202,Z1202⟩⟩,⟨⟨Z332,Z1617,Z3458,Z332⟩,⟨Z654,(R (R Z2005 u111 111) u119 119),Z3774,Z654⟩,⟨Z1038,Z2311,Z4025,Z1038⟩,⟨Z1234,(R (R Z2750 u119 119) u125 125),Z1234,Z1234⟩⟩,⟨⟨(R u1 Z415 1),(R u43 Z1764 43),Z3525,(R u1 Z415 1)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2042,Z3868,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1082 18),Z2356,Z4104,(R u18 Z1082 18)⟩,⟨Z1337,(R u63 (R u55 Z2808 55) 63),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1490,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z125 65)⟩,⟨(R u27 Z529 27),Z1881,Z3632,(R u27 Z529 27)⟩,⟨(R u80 Z821 80),(R u34 Z2128 34),Z3919,(R u80 Z821 80)⟩,⟨Z1161,(R (R (R Z2459 u16 16) u47 47) u64 64),Z1161,Z1161⟩⟩,⟨⟨(R u65 Z238 65),Z1530,Z3318,(R u65 Z238 65)⟩,⟨Z630,Z1958,Z3739,Z630⟩,⟨(R (R Z964 u81 81) u91 91),(R u43 Z2228 43),Z3957,(R (R Z964 u81 81) u91 91)⟩,⟨Z1213,(R u123 (R u115 Z2640 115) 123),Z1213,Z1213⟩⟩,⟨⟨Z342,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3465,Z342⟩,⟨Z659,(R (R Z2010 u111 111) u119 119),Z3821,Z659⟩,⟨Z1058,(R (R Z2325 u111 111) u125 125),Z4050,Z1058⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),Z2773,(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩⟩,⟨⟨(R u65 Z441 65),(R u115 Z1782 115),Z3578,(R u65 Z441 65)⟩,⟨(R u80 Z804 80),Z2047,Z3878,(R u80 Z804 80)⟩,⟨(R u82 Z1103 82),Z2361,(R (R Z4112 u60 60) u124 124),(R u82 Z1103 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 (R u55 Z2821 55) 63),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1432,Z2897,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u98 Z1826 98),Z3594,(R u65 Z450 65)⟩,⟨(R u80 Z809 80),Z2059,Z3897,(R u80 Z809 80)⟩,⟨(R u82 Z1120 82),Z2367,Z4132,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1499 u95 95) u125 125),(R (R (R Z3013 u114 114) u121 121) u124 124),(R u65 Z130 65)⟩,⟨(R (R Z562 u91 91) u107 107),(R Z1903 u97 97),Z3661,(R (R Z562 u91 91) u107 107)⟩,⟨(R u80 Z827 80),(R u98 Z2151 98),Z3935,(R u80 Z827 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2488,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z305,Z1536,Z3333,Z305⟩,⟨Z646,(R u55 Z1974 55),Z3760,Z646⟩,⟨(R u82 Z999 82),(R (R Z2272 u107 107) u124 124),Z3969,(R u82 Z999 82)⟩,⟨Z1223,Z2700,Z1223,Z1223⟩⟩,⟨⟨Z347,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3493,Z347⟩,⟨(R Z694 u16 16),Z2020,Z3837,(R Z694 u16 16)⟩,⟨(R Z1070 u81 81),Z2331,Z4064,(R Z1070 u81 81)⟩,⟨(R u82 Z1316 82),Z2787,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1464,(R (R Z2906 u119 119) u128 128),(R u1 Z100 1)⟩,⟨Z498,(R u98 Z1836 98),Z3614,Z498⟩,⟨(R u80 Z813 80),(R u57 (R u43 Z2067 43) 57),Z3908,(R u80 Z813 80)⟩,⟨(R u55 Z1136 55),Z2377,Z4140,(R u55 Z1136 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1503,(R (R Z3200 u61 61) u64 64),(R u1 Z211 1)⟩,⟨(R u80 Z610 80),(R u34 Z1917 34),Z3716,(R u80 Z610 80)⟩,⟨(R u82 Z907 82),Z2166,Z3940,(R u82 Z907 82)⟩,⟨Z1190,(R u115 Z2623 115),Z1190,Z1190⟩⟩,⟨⟨Z318,Z1545,Z3372,Z318⟩,⟨Z651,Z1988,Z3765,Z651⟩,⟨(R u82 Z1009 82),(R (R Z2299 u47 47) u61 61),(R (R Z3979 u60 60) u124 124),(R u82 Z1009 82)⟩,⟨Z1228,Z2745,Z1228,Z1228⟩⟩,⟨⟨(R Z378 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3505,(R Z378 u16 16)⟩,⟨Z724,Z2031,Z3854,Z724⟩,⟨Z1076,Z2341,Z4075,Z1076⟩,⟨(R u82 Z1325 82),(R Z2802 u114 114),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1473 u31 31) u61 61),(R (R Z2910 u119 119) u128 128),(R u1 Z104 1)⟩,⟨(R u43 (R u27 Z522 27) 43),Z1852,Z3618,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u80 Z818 80),(R (R (R Z2114 u97 97) u107 107) u121 121),(R (R Z3916 u60 60) u124 124),(R u80 Z818 80)⟩,⟨(R u55 Z1148 55),Z2435,(R (R Z4163 u60 60) u124 124),(R u55 Z1148 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1527,(R (R Z3226 u125 125) u128 128),(R u65 Z232 65)⟩,⟨Z622,(R u98 Z1942 98),Z3724,Z622⟩,⟨(R (R Z940 u17 17) u51 51),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3951,(R (R Z940 u17 17) u51 51)⟩,⟨Z1205,(R u123 (R u115 Z2634 115) 123),Z1205,Z1205⟩⟩,⟨⟨Z335,(R (R Z1628 u31 31) u64 64),Z3460,Z335⟩,⟨Z656,(R Z2007 u119 119),Z3816,Z656⟩,⟨(R Z1046 u17 17),Z2320,Z4029,(R Z1046 u17 17)⟩,⟨Z1235,(R (R Z2752 u119 119) u125 125),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1769 u33 33) u51 51),Z3546,(R u1 Z417 1)⟩,⟨(R (R Z750 u31 31) u47 47),Z2043,Z3873,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1083 18),Z2357,Z4105,(R u18 Z1083 18)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R u63 (R u55 Z2814 55) 63),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1494 u95 95),Z2965,(R u65 Z126 65)⟩,⟨(R u43 (R u27 Z531 27) 43),Z1886,Z3633,(R u43 (R u27 Z531 27) 43)⟩,⟨(R u80 Z822 80),(R u34 Z2131 34),Z3922,(R u80 Z822 80)⟩,⟨Z1167,(R (R (R Z2460 u16 16) u47 47) u64 64),Z1167,Z1167⟩⟩,⟨⟨(R u65 Z239 65),Z1532,Z3319,(R u65 Z239 65)⟩,⟨Z632,(R u55 Z1961 55),Z3741,Z632⟩,⟨(R u18 Z972 18),(R u43 Z2230 43),(R (R Z3959 u60 60) u124 124),(R u18 Z972 18)⟩,⟨Z1215,(R (R u115 Z2643 115) u119 119),Z1215,Z1215⟩⟩,⟨⟨Z343,(R u80 Z1646 80),Z3467,Z343⟩,⟨Z660,Z2011,Z3823,Z660⟩,⟨Z1063,(R (R Z2326 u111 111) u125 125),Z4053,Z1063⟩,⟨Z1288,(R Z2776 u50 50),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z443 65),(R u115 Z1791 115),Z3579,(R u65 Z443 65)⟩,⟨(R u80 Z805 80),Z2051,Z3879,(R u80 Z805 80)⟩,⟨(R u82 Z1107 82),Z2362,Z4124,(R u82 Z1107 82)⟩,⟨Z1394,(R u63 (R u55 Z2826 55) 63),Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1437,Z2898,(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u98 Z1827 98),Z3595,(R u65 Z452 65)⟩,⟨(R u80 Z810 80),Z2060,Z3902,(R u80 Z810 80)⟩,⟨Z1129,Z2369,Z4136,Z1129⟩⟩,⟨⟨Z139,Z1500,(R (R (R Z3015 u114 114) u121 121) u124 124),Z139⟩,⟨(R (R Z564 u91 91) u107 107),(R u34 Z1906 34),Z3670,(R (R Z564 u91 91) u107 107)⟩,⟨(R u80 Z829 80),(R u98 Z2154 98),Z3936,(R u80 Z829 80)⟩,⟨Z1182,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z1182,Z1182⟩⟩,⟨⟨Z308,Z1539,Z3337,Z308⟩,⟨Z647,(R u55 Z1977 55),Z3762,Z647⟩,⟨(R u82 Z1000 82),(R (R Z2274 u107 107) u124 124),Z3972,(R u82 Z1000 82)⟩,⟨Z1225,(R u55 Z2716 55),Z1225,Z1225⟩⟩,⟨⟨Z348,(R u98 Z1735 98),Z3495,Z348⟩,⟨(R Z695 u16 16),Z2021,Z3840,(R Z695 u16 16)⟩,⟨(R Z1071 u81 81),Z2332,Z4069,(R Z1071 u81 81)⟩,⟨(R u82 Z1319 82),Z2788,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1469 u31 31) u61 61),(R (R Z2907 u119 119) u128 128),(R u1 Z101 1)⟩,⟨Z512,(R u98 Z1837 98),Z3615,Z512⟩,⟨(R u80 Z815 80),(R u57 (R u43 Z2076 43) 57),Z3909,(R u80 Z815 80)⟩,⟨(R u55 Z1139 55),Z2378,Z4158,(R u55 Z1139 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1504,(R (R Z3201 u61 61) u64 64),(R u1 Z212 1)⟩,⟨Z615,(R u98 Z1932 98),Z3718,Z615⟩,⟨(R u82 Z910 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3945,(R u82 Z910 82)⟩,⟨Z1196,(R u123 (R u115 Z2628 115) 123),Z1196,Z1196⟩⟩,⟨⟨Z320,Z1546,Z3395,Z320⟩,⟨Z652,Z1991,Z3769,Z652⟩,⟨(R u82 Z1011 82),(R (R Z2300 u47 47) u61 61),Z3980,(R u82 Z1011 82)⟩,⟨Z1229,(R (R Z2747 u119 119) u125 125),Z1229,Z1229⟩⟩,⟨⟨(R u80 Z387 80),Z1746,Z3521,(R u80 Z387 80)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2040,Z3861,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),Z2343,(R (R Z4077 u60 60) u124 124),(R u18 Z1077 18)⟩,⟨(R u82 Z1329 82),(R Z2804 u114 114),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1479,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z115 65)⟩,⟨(R u27 Z524 27),(R Z1875 u33 33),Z3619,(R u27 Z524 27)⟩,⟨(R u80 Z819 80),Z2117,Z3917,(R u80 Z819 80)⟩,⟨Z1156,(R (R Z2457 u16 16) u47 47),(R (R Z4167 u60 60) u124 124),Z1156⟩⟩,⟨⟨(R u65 Z233 65),Z1528,(R (R Z3227 u125 125) u128 128),(R u65 Z233 65)⟩,⟨Z627,(R u98 Z1943 98),Z3733,Z627⟩,⟨(R u115 Z950 115),Z2223,Z3952,(R u115 Z950 115)⟩,⟨Z1210,(R u123 (R u115 Z2635 115) 123),Z1210,Z1210⟩⟩,⟨⟨Z336,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3462,Z336⟩,⟨Z657,(R (R Z2008 u111 111) u119 119),Z3818,Z657⟩,⟨Z1051,(R (R Z2323 u111 111) u125 125),Z4030,Z1051⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2753,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),(R u115 Z1778 115),Z3572,(R u65 Z437 65)⟩,⟨(R u80 Z752 80),Z2044,Z3874,(R u80 Z752 80)⟩,⟨(R u18 Z1088 18),Z2358,Z4109,(R u18 Z1088 18)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R u63 (R u55 Z2815 55) 63),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1495 u95 95) u125 125),(R (R Z2991 u50 50) u60 60),(R u65 Z127 65)⟩,⟨(R u43 (R u27 Z532 27) 43),Z1892,Z3639,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u80 Z823 80),(R u34 Z2132 34),Z3928,(R u80 Z823 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u80 Z2474 80),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z272 u2 2),Z1533,Z3325,(R Z272 u2 2)⟩,⟨Z633,(R u55 Z1964 55),Z3756,Z633⟩,⟨(R u18 Z981 18),Z2262,Z3960,(R u18 Z981 18)⟩,⟨Z1216,(R u115 Z2679 115),Z1216,Z1216⟩⟩,⟨⟨Z344,(R u80 Z1649 80),Z3488,Z344⟩,⟨Z663,Z2013,Z3830,Z663⟩,⟨Z1064,(R (R Z2328 u111 111) u125 125),Z4056,Z1064⟩,⟨(R u18 Z1299 18),Z2781,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1794 u97 97) u107 107),Z3589,(R u65 Z446 65)⟩,⟨(R u80 Z806 80),Z2054,Z3881,(R u80 Z806 80)⟩,⟨(R u82 Z1109 82),Z2363,Z4128,(R u82 Z1109 82)⟩,⟨(R u27 Z1395 27),(R u55 (R Z2829 u51 51) 55),(R u27 Z1395 27),(R u27 Z1395 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1444 u91 91) u124 124),Z2901,(R u65 Z28 65)⟩,⟨(R Z483 u2 2),(R u98 Z1828 98),Z3596,(R Z483 u2 2)⟩,⟨(R u80 Z811 80),Z2063,Z3903,(R u80 Z811 80)⟩,⟨Z1130,Z2374,Z4137,Z1130⟩⟩,⟨⟨(R Z188 u66 66),Z1501,Z3177,(R Z188 u66 66)⟩,⟨Z574,(R u34 Z1910 34),Z3680,Z574⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2157 98),(R (R Z3938 u60 60) u124 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1184,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z1184,Z1184⟩⟩,⟨⟨Z309,Z1541,Z3339,Z309⟩,⟨Z648,(R Z1980 u47 47),Z3763,Z648⟩,⟨(R u82 Z1007 82),Z2276,Z3976,(R u82 Z1007 82)⟩,⟨Z1226,Z2733,Z1226,Z1226⟩⟩,⟨⟨Z353,(R u98 Z1736 98),Z3496,Z353⟩,⟨(R u80 Z701 80),Z2026,Z3841,(R u80 Z701 80)⟩,⟨(R Z1072 u81 81),Z2333,Z4070,(R Z1072 u81 81)⟩,⟨(R u82 Z1322 82),Z2793,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1470 u31 31) u61 61),(R Z2908 u119 119),(R u1 Z102 1)⟩,⟨(R u27 Z518 27),(R u98 Z1839 98),Z3616,(R u27 Z518 27)⟩,⟨(R u80 Z816 80),(R u57 (R u43 Z2080 43) 57),Z3913,(R u80 Z816 80)⟩,⟨(R u55 Z1142 55),Z2379,(R (R Z4160 u60 60) u124 124),(R u55 Z1142 55)⟩⟩,⟨⟨(R u1 Z213 1),Z1510,(R (R Z3224 u125 125) u128 128),(R u1 Z213 1)⟩,⟨Z618,(R u98 Z1936 98),Z3719,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3946,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1199,(R u123 (R u115 Z2629 115) 123),Z1199,Z1199⟩⟩,⟨⟨Z330,Z1552,Z3417,Z330⟩,⟨Z653,Z1997,Z3773,Z653⟩,⟨Z1023,(R (R Z2302 u47 47) u61 61),Z4024,Z1023⟩,⟨Z1231,(R (R Z2748 u119 119) u125 125),Z1231,Z1231⟩⟩,⟨⟨(R u80 Z399 80),Z1753,Z3524,(R u80 Z399 80)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2041,Z3866,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),Z2345,Z4078,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R Z2805 u114 114),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1481,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z117 65)⟩,⟨(R u43 (R u27 Z528 27) 43),Z1880,Z3620,(R u43 (R u27 Z528 27) 43)⟩,⟨(R u80 Z820 80),(R u34 Z2125 34),Z3918,(R u80 Z820 80)⟩,⟨Z1158,(R (R (R Z2458 u16 16) u47 47) u64 64),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z237 65),Z1529,Z3317,(R u65 Z237 65)⟩,⟨Z628,(R u98 Z1948 98),Z3735,Z628⟩,⟨(R u115 Z962 115),(R u43 Z2224 43),Z3956,(R u115 Z962 115)⟩,⟨Z1212,(R u115 Z2636 115),Z1212,Z1212⟩⟩,⟨⟨Z340,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3463,Z340⟩,⟨Z658,(R (R Z2009 u111 111) u119 119),Z3820,Z658⟩,⟨Z1053,(R Z2324 u111 111),(R (R Z4032 u60 60) u124 124),Z1053⟩,⟨Z1267,Z2762,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z440 65),Z1779,Z3575,(R u65 Z440 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2045,Z3875,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1089 18),Z2359,Z4110,(R u18 Z1089 18)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R u63 (R u55 Z2820 55) 63),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1496 u95 95) u125 125),Z3010,(R u65 Z128 65)⟩,⟨Z539,Z1893,Z3641,Z539⟩,⟨(R u80 Z824 80),(R u98 Z2145 98),Z3930,(R u80 Z824 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u80 Z2476 80),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1534,Z3327,Z300⟩,⟨Z634,(R u55 Z1968 55),Z3758,Z634⟩,⟨(R u82 Z997 82),Z2267,Z3963,(R u82 Z997 82)⟩,⟨Z1217,(R u115 Z2680 115),Z1217,Z1217⟩⟩,⟨⟨Z345,(R (R Z1654 u95 95) u128 128),Z3489,Z345⟩,⟨Z664,Z2016,Z3833,Z664⟩,⟨Z1065,Z2329,Z4060,Z1065⟩,⟨(R u18 Z1302 18),Z2782,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1800 34),Z3591,(R u65 Z447 65)⟩,⟨(R u80 Z807 80),Z2056,Z3895,(R u80 Z807 80)⟩,⟨(R u82 Z1113 82),Z2364,Z4129,(R u82 Z1113 82)⟩,⟨(R u27 Z1399 27),Z2859,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
