import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2570564 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 100617260679318) (lf 7852679251) (lf 141838208024582)) (node (lf 14161240211) (lf 1581121) (lf 3482023) (lf 14161240211)) (node (lf 10671595665) (lf 63228026200147) (lf 3342691) (lf 10671595665)) (node (lf 15906250925) (lf 105181121517887267174711324) (lf 133051511095326) (lf 15906250925))) (node (node (lf 13356032135) (lf 136901614297257) (lf 136905641320661) (lf 13356032135)) (node (lf 10671546503) (lf 13490512007) (lf 3522847) (lf 10671546503)) (node (lf 15101075609) (lf 14832836821) (lf 3309941) (lf 15101075609)) (node (lf 4362477585) (lf 139103053652125) (lf 138550948364346) (lf 4362477585))) (node (node (lf 9887797121270329483274) (lf 102816351084699) (lf 8121131065) (lf 9887797121270329483274)) (node (lf 50029859659795) (lf 8560262142083443769480) (lf 3473723) (lf 50029859659795)) (node (lf 100616656707719) (lf 12691900403601361141784) (lf 102264245534736) (lf 100616656707719)) (node (lf 133602945163411) (lf 1908963) (lf 138554706460786) (lf 133602945163411))) (node (node (lf 86871083442314) (lf 106115557187757) (lf 1711436585663037500) (lf 86871083442314)) (node (lf 8043492070650799079562) (lf 15906611405) (lf 3244363) (lf 8043492070650799079562)) (node (lf 3959791659) (lf 1558296054712647706) (lf 86871887822876) (lf 3959791659)) (node (lf 9002857885867424759956) (lf 199018853187658) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 9799024774) (lf 35737953542169) (lf 134706483716275) (lf 9799024774)) (node (lf 1237015) (lf 175926222979120) (lf 3244301) (lf 1237015)) (node (lf 15100797081) (lf 16309248211) (lf 3359083) (lf 15100797081)) (node (lf 8707709976289488486540) (lf 123709890977949) (lf 105565330604086) (lf 8707709976289488486540))) (node (node (lf 1812062219) (lf 136902151184553) (lf 139104933028053) (lf 1812062219)) (node (lf 1253401) (lf 5436416009) (lf 3309861) (lf 1253401)) (node (lf 1008911880251736216) (lf 16443416725) (lf 3449251) (lf 1008911880251736216)) (node (lf 97318323159184) (lf 9298167940976811278492) (lf 136352327729216) (lf 97318323159184))) (node (node (lf 95118293082253) (lf 102816283967642) (lf 13872496542763149099064) (lf 95118293082253)) (node (lf 102814874558611) (lf 13691871370) (lf 3375425) (lf 102814874558611)) (node (lf 1384489) (lf 15101272265) (lf 133050571571216) (lf 1384489)) (node (lf 1089973376486105234) (lf 15637995687) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 10035389090457605750792) (lf 103916399599773) (lf 139104664395965) (lf 10035389090457605750792)) (node (lf 10478164998020038606868) (lf 1712209) (lf 3490139) (lf 10478164998020038606868)) (node (lf 102815948431499) (lf 120960977617050) (lf 1277980) (lf 102815948431499)) (node (lf 3825655831) (lf 1941613) (lf 3825655831) (lf 3825655831)))) (node (node (node (lf 2617434119) (lf 66524816023577) (lf 134156727894194) (lf 2617434119)) (node (lf 100615985504407) (lf 106115490054320) (lf 3391773) (lf 100615985504407)) (node (lf 10537345169) (lf 1089990970819895442) (lf 3285391) (lf 10537345169)) (node (lf 166029477330958) (lf 121510733389981) (lf 136351656640566) (lf 166029477330958))) (node (node (lf 11476770955) (lf 9150449853405299277976) (lf 1135041812513849524) (lf 11476770955)) (node (lf 10330573028832560988168) (lf 14564270279) (lf 3359023) (lf 10330573028832560988168)) (node (lf 160532187676712) (lf 14497235142) (lf 3391869) (lf 160532187676712)) (node (lf 11289920813158069854226) (lf 193520556802136) (lf 1982578) (lf 11289920813158069854226))) (node (node (lf 918820095555379338) (lf 35738222026781) (lf 136905574121688) (lf 918820095555379338)) (node (lf 102815008776339) (lf 5436448781) (lf 3522881) (lf 102815008776339)) (node (lf 11879653543) (lf 14564270233) (lf 86871619387416) (lf 11879653543)) (node (lf 7852236853) (lf 1630375) (lf 7852236853) (lf 7852236853))) (node (node (lf 1812127763) (lf 139101174472885) (lf 139104060407996) (lf 1812127763)) (node (lf 8117414155484147122316) (lf 6510223377) (lf 3375457) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 53332555817045) (lf 136349911810076) (lf 4094042157)) (node (lf 101717107957927) (lf 16913375404) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 11208351879) (lf 106115288719529) (lf 2007157) (lf 11208351879)) (node (lf 100615985488019) (lf 1745097) (lf 3408159) (lf 100615985488019)) (node (lf 15100780689) (lf 7852433429) (lf 3482023) (lf 15100780689)) (node (lf 401425) (lf 139103322218701) (lf 119859250413626) (lf 401425))) (node (node (lf 11476885643) (lf 1414163272302936090) (lf 942135) (lf 11476885643)) (node (lf 1269787) (lf 15638077641) (lf 3162419) (lf 1269787)) (node (lf 12081004712) (lf 1777753) (lf 3383707) (lf 12081004712)) (node (lf 133603213615283) (lf 123709823844560) (lf 136354072559706) (lf 133603213615283))) (node (node (lf 2080497671) (lf 68723839311917) (lf 136904768684216) (lf 2080497671)) (node (lf 120409073901723) (lf 14832738507) (lf 3227973) (lf 120409073901723)) (node (lf 12416524425) (lf 136904298930377) (lf 119856968712216) (lf 12416524425)) (node (lf 16443154611) (lf 16712016073) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403111059) (lf 139100905906333) (lf 3227907) (lf 10403111059)) (node (lf 157232243326990) (lf 114912656949392) (lf 3514795) (lf 157232243326990)) (node (lf 12684992683) (lf 68725718605853) (lf 105563719991326) (lf 12684992683)) (node (lf 101167352135846) (lf 202317387923504) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 64329148424243) (lf 1138823)) (node (lf 14161436819) (lf 1441187618913452080) (lf 3514795) (lf 14161436819)) (node (lf 12953313437) (lf 14698586323) (lf 3211625) (lf 12953313437)) (node (lf 12684992653) (lf 123709890978005) (lf 136350046027806) (lf 12684992653))) (node (node (lf 900812294652502150) (lf 136901614297241) (lf 136905641320629) (lf 900812294652502150)) (node (lf 12282224791) (lf 1630343) (lf 3178789) (lf 12282224791)) (node (lf 15101075601) (lf 16443449557) (lf 3211639) (lf 15101075601)) (node (lf 106114751766673) (lf 9298167940976811344076) (lf 1572928) (lf 106114751766673))) (node (node (lf 86321394720907) (lf 103366643826858) (lf 8121032793) (lf 86321394720907)) (node (lf 50029859659787) (lf 1663051) (lf 3506491) (lf 50029859659787)) (node (lf 12282306727) (lf 15101272277) (lf 105562780467216) (lf 12282306727)) (node (lf 133603213598867) (lf 15638225095) (lf 138555109113976) (lf 133603213598867))) (node (node (lf 86871083442310) (lf 106115557187741) (lf 1711436585662906428) (lf 86871083442310)) (node (lf 8043618171440365453450) (lf 14832738445) (lf 3211609) (lf 8043618171440365453450)) (node (lf 368683) (lf 1558296054712582170) (lf 100066027552796) (lf 368683)) (node (lf 1499191) (lf 199018853187626) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1006706695) (lf 66524816023605) (lf 134706483585203) (lf 1006706695)) (node (lf 17044108140563) (lf 1441187618913452080) (lf 3490065) (lf 17044108140563)) (node (lf 12953313425) (lf 14698569875) (lf 3391851) (lf 12953313425)) (node (lf 3288686607) (lf 139103053766869) (lf 1490998) (lf 3288686607))) (node (node (lf 2885902347) (lf 136902151184537) (lf 139104933028021) (lf 2885902347)) (node (lf 48929945346057) (lf 7047159881) (lf 3326245) (lf 48929945346057)) (node (lf 1008911880117485712) (lf 14564352151) (lf 3187075) (lf 1008911880117485712)) (node (lf 105564995944592) (lf 9298154428528259072156) (lf 138551351017536) (lf 105564995944592))) (node (node (lf 112710479126669) (lf 1548349) (lf 136905641238745) (lf 112710479126669)) (node (lf 120407060603027) (lf 14631395466) (lf 3408193) (lf 120407060603027)) (node (lf 3825541159) (lf 16711950553) (lf 136349106503696) (lf 3825541159)) (node (lf 1482805) (lf 1859783) (lf 1482805) (lf 1482805))) (node (node (lf 7674638247921714299016) (lf 139100906021037) (lf 139104597410012) (lf 7674638247921714299016)) (node (lf 10478164998020038606860) (lf 6510223437) (lf 3539291) (lf 10478164998020038606860)) (node (lf 11544125578) (lf 120960977551514) (lf 119857237147676) (lf 11544125578)) (node (lf 3691405351) (lf 1024109) (lf 3691405351) (lf 3691405351)))) (node (node (node (lf 11208302727) (lf 106115288719541) (lf 134156727763122) (lf 11208302727)) (node (lf 10671562903) (lf 696393) (lf 3490077) (lf 10671562903)) (node (lf 12953297049) (lf 6241853525) (lf 3375473) (lf 12953297049)) (node (lf 1450033) (lf 139103053766813) (lf 138550679928886) (lf 1450033))) (node (node (lf 10403045515) (lf 1531963) (lf 1135043461982617780) (lf 10403045515)) (node (lf 12416393367) (lf 15638012103) (lf 3408175) (lf 12416393367)) (node (lf 1417385) (lf 14497235094) (lf 3416479) (lf 1417385)) (node (lf 102816619602099) (lf 193520556802128) (lf 2031736) (lf 102816619602099))) (node (node (lf 1171471) (lf 68723839311931) (lf 136905574121656) (lf 1171471)) (node (lf 120407194820755) (lf 7315628109) (lf 3547567) (lf 120407194820755)) (node (lf 12416524455) (lf 16711884953) (lf 100065759117336) (lf 12416524455)) (node (lf 12416622771) (lf 127558517047462) (lf 12416622771) (lf 12416622771))) (node (node (lf 3422740499) (lf 106115557073053) (lf 1139544861982818492) (lf 3422740499)) (node (lf 1302559) (lf 123709085556881) (lf 3408225) (lf 1302559)) (node (lf 7315365933) (lf 53332555817037) (lf 138548935098396) (lf 7315365933)) (node (lf 101717107957911) (lf 15906472108) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 13355835527) (lf 106115288719513) (lf 68727329415253) (lf 13355835527)) (node (lf 10671546515) (lf 1745101) (lf 3440927) (lf 10671546515)) (node (lf 15101075613) (lf 14564368595) (lf 3506545) (lf 15101075613)) (node (lf 3288702993) (lf 123709890863261) (lf 123157785346106) (lf 3288702993))) (node (node (lf 13624369291) (lf 1414162721943142426) (lf 205616728391734) (lf 13624369291)) (node (lf 32437673631771) (lf 15638143177) (lf 3309875) (lf 32437673631771)) (node (lf 1368103) (lf 53332287332377) (lf 83572547584016) (lf 1368103)) (node (lf 133602810945683) (lf 1859683) (lf 138553095848026) (lf 133602810945683))) (node (node (lf 87420906365067) (lf 68723839311901) (lf 68727329366077) (lf 87420906365067)) (node (lf 120409073868947) (lf 15906480331) (lf 3293509) (lf 120409073868947)) (node (lf 15637881001) (lf 136903761928345) (lf 133051108442136) (lf 15637881001)) (node (lf 12685090997) (lf 16712016041) (lf 12685090997) (lf 12685090997))) (node (node (lf 12013723795) (lf 7084401006900703232156) (lf 3293443) (lf 12013723795)) (node (lf 10671579287) (lf 123159329734800) (lf 3539297) (lf 10671579287)) (node (lf 15906218155) (lf 68725987057749) (lf 1294366) (lf 15906218155)) (node (lf 101167352135830) (lf 202317119488048) (lf 101167352135830) (lf 101167352135830))))) (node (node (node (node (lf 1204359) (lf 35737953558553) (lf 7718330419) (lf 1204359)) (node (lf 1220629) (lf 175926223011896) (lf 3547567) (lf 1220629)) (node (lf 15100797085) (lf 16309199059) (lf 3309929) (lf 15100797085)) (node (lf 15906349229) (lf 123709890977997) (lf 138549069316126) (lf 15906349229))) (node (node (lf 1006739467) (lf 136902151184565) (lf 139104664576213) (lf 1006739467)) (node (lf 12282159239) (lf 5973352521) (lf 3195173) (lf 12282159239)) (node (lf 864778000343957648) (lf 14564368533) (lf 3252619) (lf 864778000343957648)) (node (lf 106114751733905) (lf 8265136760400524181660) (lf 119859653066816) (lf 106114751733905))) (node (node (lf 95117487743115) (lf 103366643826842) (lf 8121032761) (lf 95117487743115)) (node (lf 50031738740763) (lf 1486237360156401674) (lf 3522875) (lf 50031738740763)) (node (lf 12282290311) (lf 16711885013) (lf 1179664) (lf 12282290311)) (node (lf 837769598330101906) (lf 1908935) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 86871016292486) (lf 139101174472891) (lf 1711436585126035516) (lf 86871016292486)) (node (lf 8043618172539877081226) (lf 15906480269) (lf 3359067) (lf 8043618172539877081226)) (node (lf 3959791659) (lf 121510733439131) (lf 102265050841116) (lf 3959791659)) (node (lf 3825655859) (lf 199018852991018) (lf 3825655859) (lf 3825655859)))) (node (node (node (lf 1543626759) (lf 35737953443865) (lf 133605898215603) (lf 1543626759)) (node (lf 17044108140551) (lf 12953559225) (lf 3522833) (lf 17044108140551)) (node (lf 15100797073) (lf 16309182611) (lf 3457387) (lf 15100797073)) (node (lf 166029477363750) (lf 121510733455517) (lf 119858981978166) (lf 166029477363750))) (node (node (lf 9597722763) (lf 136901614182553) (lf 1135043461982863540) (lf 9597722763)) (node (lf 48932092846103) (lf 5973286921) (lf 3162407) (lf 48932092846103)) (node (lf 368681) (lf 14564253847) (lf 3219847) (lf 368681)) (node (lf 105564995911824) (lf 9298167940976408625308) (lf 1785946) (lf 105564995911824))) (node (node (lf 112711552966797) (lf 35738222026805) (lf 136905641238713) (lf 112711552966797)) (node (lf 102814874558603) (lf 1679437) (lf 3473729) (lf 102814874558603)) (node (lf 7046766631) (lf 15101272217) (lf 138548129792016) (lf 7046766631)) (node (lf 7852171315) (lf 1859751) (lf 7852171315) (lf 7852171315))) (node (node (lf 1543675923) (lf 139100906021021) (lf 139104597409980) (lf 1543675923)) (node (lf 14832345243) (lf 6510223433) (lf 3244381) (lf 14832345243)) (node (lf 1417261) (lf 120410617757850) (lf 123155772080156) (lf 1417261)) (node (lf 3691405335) (lf 139104127393965) (lf 3691405335) (lf 3691405335)))) (node (node (node (lf 13355786375) (lf 101717107974297) (lf 1099011914909499570) (lf 13355786375)) (node (lf 10268893319) (lf 178126521466952) (lf 3522845) (lf 10268893319)) (node (lf 15100780697) (lf 7852466261) (lf 3408241) (lf 15100780697)) (node (lf 4362477585) (lf 139103322218709) (lf 105565599039546) (lf 4362477585))) (node (node (lf 11476787339) (lf 1414163272303001642) (lf 991347) (lf 11476787339)) (node (lf 14563877015) (lf 13490512009) (lf 3457327) (lf 14563877015)) (node (lf 1482921) (lf 14497136790) (lf 3506557) (lf 1482921)) (node (lf 100617462112403) (lf 193520556769360) (lf 2064508) (lf 100617462112403))) (node (node (lf 2080514063) (lf 68723570860061) (lf 136905573990584) (lf 2080514063)) (node (lf 102815008776331) (lf 7315496973) (lf 3178821) (lf 102815008776331)) (node (lf 15637749927) (lf 136904298930389) (lf 102264782405656) (lf 15637749927)) (node (lf 12685058227) (lf 1908841) (lf 12685058227) (lf 12685058227))) (node (node (lf 3422773267) (lf 139101174472877) (lf 3162371) (lf 3422773267)) (node (lf 157232243359766) (lf 123709085524113) (lf 3473761) (lf 157232243359766)) (node (lf 7315234829) (lf 68725987057755) (lf 100066161770526) (lf 7315234829)) (node (lf 101717107859607) (lf 202317388120144) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 11208417415) (lf 136902151184567) (lf 13724918087124272185396) (lf 11208417415)) (node (lf 12282159251) (lf 14228750536) (lf 3473695) (lf 12282159251)) (node (lf 12953264273) (lf 14832804051) (lf 3539313) (lf 12953264273)) (node (lf 4362477609) (lf 139103322218653) (lf 133053390143546) (lf 4362477609))) (node (node (lf 13624500363) (lf 103916399648939) (lf 2039929) (lf 13624500363)) (node (lf 50029859676187) (lf 14564270217) (lf 3359035) (lf 50029859676187)) (node (lf 3691323431) (lf 53332287234073) (lf 85771570872336) (lf 3691323431)) (node (lf 102816619585683) (lf 23757471843) (lf 138553498501216) (lf 102816619585683))) (node (node (lf 87420906365063) (lf 68723570810909) (lf 68726792364093) (lf 87420906365063)) (node (lf 120409073868939) (lf 14832771277) (lf 3342661) (lf 120409073868939)) (node (lf 15637749897) (lf 9150593986187708924056) (lf 136349643374616) (lf 15637749897)) (node (lf 16443187381) (lf 136355079848104) (lf 16443187381) (lf 16443187381))) (node (node (lf 14161207443) (lf 9298010295745849426076) (lf 3326211) (lf 14161207443)) (node (lf 10671579279) (lf 123159329702032) (lf 3195235) (lf 10671579279)) (node (lf 12685025453) (lf 68725987057741) (lf 119857371365406) (lf 12685025453)) (node (lf 828762948696850582) (lf 1990771) (lf 828762948696850582) (lf 828762948696850582))))) (node (node (node (node (lf 1204363) (lf 66524816023607) (lf 134706483716307) (lf 1204363)) (node (lf 954862087250813074) (lf 175926223011888) (lf 3383707) (lf 954862087250813074)) (node (lf 12953313433) (lf 133605361361107) (lf 3342697) (lf 12953313433)) (node (lf 15906218125) (lf 139103322218715) (lf 102266795671606) (lf 15906218125))) (node (node (lf 2885787659) (lf 136901614280857) (lf 139104664576181) (lf 2885787659)) (node (lf 6715326495144419672198) (lf 7047094345) (lf 3260709) (lf 6715326495144419672198)) (node (lf 1008893188419813520) (lf 16443482325) (lf 3424633) (lf 1008893188419813520)) (node (lf 105564995944616) (lf 9298167940976811344028) (lf 123158187999296) (lf 105564995944616))) (node (node (lf 95118293049483) (lf 103366643761306) (lf 8120901689) (lf 95118293049483)) (node (lf 87421711769747) (lf 120410282221707) (lf 3350935) (lf 87421711769747)) (node (lf 100066833784966) (lf 14564368537) (lf 119856431841296) (lf 100066833784966)) (node (lf 1089971177462849682) (lf 1908903) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 1187857) (lf 139100906021045) (lf 139104664527069) (lf 1187857)) (node (lf 1286173) (lf 8707854109071898132620) (lf 3391835) (lf 1286173)) (node (lf 483371) (lf 120960977617098) (lf 105563585773596) (lf 483371)) (node (lf 3825655847) (lf 199018181902378) (lf 3825655847) (lf 3825655847)))) (node (node (node (lf 2617368583) (lf 66524816023593) (lf 134156727894226) (lf 2617368583)) (node (lf 30238650343447) (lf 12953526449) (lf 3490073) (lf 30238650343447)) (node (lf 15101075615) (lf 133605361344659) (lf 3539307) (lf 15101075615)) (node (lf 166029477363726) (lf 139103053766861) (lf 133053121708086) (lf 166029477363726))) (node (node (lf 10403029131) (lf 7084382990303170461848) (lf 1117027414004367540) (lf 10403029131)) (node (lf 10330573028832560988180) (lf 14027399367) (lf 3309863) (lf 10330573028832560988180)) (node (lf 434217) (lf 14161600663) (lf 3375485) (lf 434217)) (node (lf 1466419) (lf 1843297) (lf 1835104) (lf 1466419))) (node (node (lf 774704907479523466) (lf 35738222026797) (lf 136904835801273) (lf 774704907479523466)) (node (lf 120409073885339) (lf 6241787981) (lf 3506497) (lf 120409073885339)) (node (lf 7046897705) (lf 16711885001) (lf 85772107743256) (lf 7046897705)) (node (lf 4094107701) (lf 15235342503) (lf 4094107701) (lf 4094107701))) (node (node (lf 1812111379) (lf 106115557138589) (lf 139104597278908) (lf 1812111379)) (node (lf 14832607389) (lf 5436416017) (lf 3318163) (lf 14832607389)) (node (lf 4094009387) (lf 1810525) (lf 133051376877596) (lf 4094009387)) (node (lf 3691307031) (lf 16913375436) (lf 3691307031) (lf 3691307031)))) (node (node (node (lf 10134610055) (lf 136901614297269) (lf 133605831098546) (lf 10134610055)) (node (lf 12282175639) (lf 1679561) (lf 3359007) (lf 12282175639)) (node (lf 12953297041) (lf 6241820693) (lf 3457393) (lf 12953297041)) (node (lf 532529) (lf 123709890928797) (lf 1523770) (lf 532529))) (node (node (lf 13624270987) (lf 1414163272303001626) (lf 991287) (lf 13624270987)) (node (lf 14563877013) (lf 14564335817) (lf 3522863) (lf 14563877013)) (node (lf 1482925) (lf 14094483606) (lf 3539325) (lf 1482925)) (node (lf 133602945179827) (lf 15101305049) (lf 123159932829786) (lf 133602945179827))) (node (node (lf 2080497675) (lf 68723839311925) (lf 1121530463204868280) (lf 2080497675)) (node (lf 120407194820747) (lf 14027432139) (lf 3195205) (lf 120407194820747)) (node (lf 12416589993) (lf 136903762026649) (lf 1245208) (lf 12416589993)) (node (lf 12148170901) (lf 1621361843598065704) (lf 12148170901) (lf 12148170901))) (node (node (lf 5570453523) (lf 139100905971869) (lf 3187075) (lf 5570453523)) (node (lf 157232243359758) (lf 123159329734856) (lf 3490145) (lf 157232243359758)) (node (lf 11879686315) (lf 53332555816989) (lf 102265185058846) (lf 11879686315)) (node (lf 100617327796375) (lf 202317388120112) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 13355901063) (lf 101717107875993) (lf 139104933028083) (lf 13355901063)) (node (lf 100615985488007) (lf 1646791) (lf 3490079) (lf 100615985488007)) (node (lf 15100747921) (lf 16443416787) (lf 3277173) (lf 15100747921)) (node (lf 3288670225) (lf 139103053717661) (lf 136351925076026) (lf 3288670225))) (node (node (lf 7453250302387237781643) (lf 103916399648923) (lf 8121131097) (lf 7453250302387237781643)) (node (lf 50031738724379) (lf 15638012041) (lf 3391803) (lf 50031738724379)) (node (lf 1324087979945549830) (lf 66526963769369) (lf 86871082516496) (lf 1324087979945549830)) (node (lf 133603213631667) (lf 1982691) (lf 136355683172466) (lf 133603213631667))) (node (node (lf 79174434898054) (lf 106115557187765) (lf 1711436585663037532) (lf 79174434898054)) (node (lf 6862900449933387776138) (lf 15906513101) (lf 3162443) (lf 6862900449933387776138)) (node (lf 1400875) (lf 1794139) (lf 138548666662936) (lf 1400875)) (node (lf 16443220149) (lf 7315480619) (lf 16443220149) (lf 16443220149))) (node (node (lf 12013756563) (lf 9298023808193998979228) (lf 3350935) (lf 12013756563)) (node (lf 87421510402190) (lf 1728595) (lf 3309923) (lf 87421510402190)) (node (lf 11879686285) (lf 68725987057693) (lf 123155906297886) (lf 11879686285)) (node (lf 101167352037526) (lf 7852679267) (lf 101167352037526) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a2e2c3090661 0x125a2a1c199032e 0x172626485c78a72 0x9122e5c0c501e9) (w 0x121426845cd80f2 0xa2424184ce8b9f 0x14a429345d1893e 0x14a615b835c8a4f)) (q (w 0x12c21a8c3510539 0x171c27844b18a72 0x17561da80f90ba7 0x7ea25ec5390979) (w 0xc241b345d78406 0x128624284a08bb3 0x122e28d84f90915 0xa222edc4b10a25))) (q (q (w 0x146424e45dd832e 0xbc41da45df896a 0x178e04a83348bc3 0x63a2f2c0c501ed) (w 0x70c00445e782ce 0x128c29584b88bd3 0x3fa25cc1310362 0x94c14145eb8146)) (q (w 0x17be0ee84328bdb 0x3da2f8c3d10669 0x23c07c45f38bbe 0x17de0e981c48beb) (w 0x17e60bc817b08d9 0x6422fdc4bd0991 0x12742fec481096a 0xd4c22c45ff81f2)))) (q (q (q (w 0x180e20f84128c03 0x181614385c901f1 0xecc298853309e5 0x121e243852e8c0f) (w 0x133c304c4f909ed 0x121e24384968c17 0x132a24bc5d30765 0xa1a306c5310a66)) (q (w 0x183e27b8483099e 0x13c4272c53909c9 0x184e29984be8c23 0x185606480cd0011) (w 0xa7230bc4e50a5d 0xd4230cc399072a 0x120425a4347868e 0x12d62fe84cc86a3))) (q (q (w 0x14722fec1af046d 0x134626883fb090a 0x16cc30dc4370b15 0x12de24284b68c3b) (w 0x14c230fc38f0539 0x120c24f46218a66 0x127e1a984548907 0xa520aac1550271)) (q (w 0x10dc2c1462389aa 0x11fc25546258aea 0x107c22a447f8262 0xa440bb82428957) (w 0x108c0aa462784c2 0x9120aac45508b2 0xe4121462984ca 0xd4124462b848a))))) (q (q (q (q (w 0x18be25884f08c5b 0x34400446318322 0x16a231ac0d50c67 0x10422d4c589086e) (w 0x12d41434637883e 0x18ee29984e68c73 0x15ca31ec41f08a1 0x3e231fc25304a2)) (q (w 0x6cc12146418ba2 0x120428b464384be 0x16f41bc85b68c8b 0x14e428445b78ada) (w 0x14e60b382388a13 0x12d4144464784aa 0x192e30682848c93 0x19360e981db0489))) (q (q (w 0x128c327c52b08e9 0x2328c1310002 0x145223ac47708ea 0x34c00444778c42) (w 0x12fc29984b28a2b 0x12fe12582848967 0x81e10282070ab9 0xa142fdc5fb0471)) (q (w 0x121624284c48ca7 0x117a262c4bd0a5d 0x1204266465586fe 0x195e14484818a2e) (w 0x10ba30fc38b0c3d 0x146428646598646 0x77c23544c18982 0x130411c450d88e2)))) (q (q (q (w 0x14cc28544c187ca 0x176e2ed818e8a17 0x137a32dc32708e1 0xa5416284d50a56) (w 0x19761f5846489bf 0xfe232fc30906d9 0xe1414e466187d6 0x199612a85668cc7)) (q (w 0x199e00e8021066d 0xa72334c3210539 0xa72335c323057a 0xa72336c3430692) (w 0x4cc118466f86b2 0x11640ee84308463 0xe0c331467188a2 0x6b409981aa8ce7))) (q (q (w 0xf5420c84508357 0x80c1ea8458835b 0x432784d48ceb 0x77c21944d5852a) (w 0x6fc100464f88d2 0x19e60df82488cef 0x11aa33dc261048d 0x183c1d8467d8646)) (q (w 0xe9c14d83a88c1f 0xea627c851a874f 0x178a28dc3090665 0xc9c20745e3868e) (w 0x1a0618383690cff 0x1a0e228815b08a9 0x1a1619b82b10665 0x1a1e16e82e300d5)))))) (q (q (q (q (q (w 0x1a2607a85d30761 0x1a2e1b380b906de 0x1a361b682d906d1 0x1a3e03f823f01bd) (w 0x1262348c1bf082d 0xd2c19946938a66 0x1a5e0c2846a8d2b 0xda41b3803b0591)) (q (w 0x764205842e8d33 0x1a761f583e08d37 0x5600a82b50045 0x19ba15ac69309cd) (w 0x2ec07a435586aa 0xd8430883b089cf 0xea61d484f68c23 0xec227bc1bf0821))) (q (q (w 0x14c6298853309e6 0x119226ec4dd0529 0x7c199466f8c1a 0x174c07b401f8662) (w 0x1a7e19c83b08d27 0x1192350c34b0771 0x13d41d946078c0e 0xee228bc5170a32)) (q (w 0x146614e82e105be 0x1842351c21903f1 0x136414a46a5818a 0x1a9e20f846a89b3) (w 0xa5211dc0c50475 0x13e427444db89b6 0x1aa606e836c89d3 0x1152355c2050511)))) (q (q (q (w 0xa042a146ad843a 0x193e193864e8503 0x223dc47b0001 0x11e4000447d88fa) (w 0x11e625181308003 0x4c2251c4a50261 0x12a409844a5894e 0xa5626b82948263)) (q (w 0x124221dc5230875 0x13e424744918a66 0x124e27c8492891f 0x1252246c4d30919) (w 0x14ac256449589a6 0x12a629684fc894f 0xa52251c52d0945 0x149400042958a5a))) (q (q (w 0x12b629284d88003 0x11ea252c5110949 0x13bc26d447b89de 0x11f6263847c89a7) (w 0x22263c31f0d35 0x136604184d78546 0x5aa26dc1f30bed 0x5e40b544ef8072)) (q (w 0x20427cc249048a 0x12041fc44fd800e 0xc7433f4511850e 0x104418f84168a47) (w 0xd0c1e583308a4b 0x11bc0c283f28687 0x14b612c847e8a57 0xfe2243c48708c9))))) (q (q (q (q (w 0xd40b545338c8a 0x11de23b84608cff 0x1a8234dc2ff0825 0x6bc2eb46af85be) (w 0x1ac613284708baf 0xe1435082d70bb1 0x1ad618683368d67 0xcc235bc2a3066d)) (q (w 0x173c14546b9878a 0x1724142428b8a6e 0x22419a45c981ea 0x1af61f583f48d77) (w 0x10a4295c52b08d5 0xb0c05c836a8d7f 0x134626882888d83 0x1b0e05e837906c1))) (q (q (w 0x11ac23881df085d 0x1b16049833288d7 0x1b1e1cf83a10539 0x11ae23583210cf9) (w 0xc4233ec3eb08bd 0x1b2619a833100fa 0x103a365c6090761 0x1b3e19186cd860a)) (q (w 0xe02366c4250d99 0x1ada1c0c4ad09da 0x11fc28344ed814a 0x1ade14f83308a0f) (w 0xa14368c60b0761 0x1b560a286768da7 0x1b5e124826b02d5 0x183a36cc265048d)))) (q (q (q (w 0xdfc1d846db84a2 0x1b7e15183348dbb 0x92412381d5038d 0x125e24b80f48dc3) (w 0x6760ce820f0bd9 0x1b2227ec08309f9 0x7e2371c299053e 0xe3414e46e5837e)) (q (w 0x28436f46e78722 0x1bae15083348dd3 0x181a376c21d0521 0x722303c37f04aa) (w 0x74e10081ff03a6 0xcd2377c09f028a 0x114a378c29f069e 0xd1414e46f38406))) (q (q (w 0x29436f4345869e 0xd6c1ab829c8deb 0xd6e193867086af 0x2ae03480ab01f1) (w 0x7fa37bc2530509 0xda237cc3350792 0x94c14340cb8196 0x54c0fa81468df7)) (q (w 0x51e19a83d3003a 0x114a0fac3c50669 0x116237ec42b042e 0x1c0614f86ff828e) (w 0x1c0e215826708dd 0x19c2382c05300d5 0x80215cc2990572 0x1c2604e8707837a))))))) (q (q (q (q (q (q (w 0x191422f81ad07e9 0x6b6279862109ea 0x10c2385c21708a9 0x88422c470d83be) (w 0x11c2388c3db0e1f 0x108c385471387da 0x1c5632584628e17 0xf5a38bc3d908a1)) (q (w 0x147c281841d0526 0x3d2149c4a50946 0xb6c1b344a3811e 0xe3c35344a585c2) (w 0xc2425283448a3f 0x1c6e0df82448e33 0x1c7621181b90825 0x147e1a287190a3d))) (q (q (w 0x29a38cc2610521 0x1afc14e471f8006 0x1c861d483f88d7f 0x1072391c2990749) (w 0xc5420ec4d30a42 0x274199431583a2 0xc5422f4521861a 0xc34199431588ca)) (q (w 0x1c9e0ea81c48e4b 0x1b7a162c2c507c1 0xc3c06543e1802e 0xc3e18d83108197) (w 0x1ca61ed822108a5 0xfea395c29b07e5 0x10ac22a472d8752 0x1cc6213846e8e5f)))) (q (q (q (w 0x11b2399c22908b1 0xb402747358302 0x1ce619184308e6f 0x1c842f0473b88a6) (w 0x1cb41da472185e2 0x1cf605f83608e5b 0x2239fc2110b21 0x96c2c947418072)) (q (w 0x1d1612a84648e87 0x1b4a3a3c4810cc1 0x11ea3a4c33f0422 0xa723a5c0c10186) (w 0x1b6a3a6c39b072e 0x1d0c2b146db86ee 0x91a3a1c39b0732 0xc84331474f84da))) (q (q (w 0x6ee0dd84148cc7 0x10423a8c1c30489 0x90a3a9c1b90846 0x3da3aac24700fe) (w 0x131432e4757817a 0xda2262c2550c8e 0xd6c22847598c3e 0x19840b385da86b7)) (q (w 0xa7419083688bb7 0x17ee2fd82868eb7 0xcd23aec1d504fd 0x1ec004475f861e) (w 0x103c0ec81c48ec3 0xc2420b4763882e 0x103c0ec84168ecb 0x5bc32847678612))))) (q (q (q (q (w 0x1d9c0e2841682df 0x1a343ad46518612 0x6843a386fa8eb7 0x1d9e25982388e8f) (w 0x8d228ac0d70a29 0xa7c14e44b38966 0x11b417083a48ed3 0x104411f876b88de)) (q (w 0x1dbe1bf84c48edb 0xf5420c847707ed 0x1aaa23bc45908aa 0xacc19a46ab832e) (w 0x122402047718576 0xa3411740018002 0x10622a868303b6 0x1d6a244c4690e19))) (q (q (w 0x1c3619b8333053e 0x9123adc35d0665 0x6041f946d78dae 0x1d823b9c29108da) (w 0x1dd60ff81f9013e 0x1dde14e83070eb1 0x15123bcc1890271 0x15b23bdc57b00aa)) (q (w 0x2ec2b4477d84b6 0x195a3bfc5970af6 0x65c2d14657832e 0xc423c1c3f70f03) (w 0x19723c2c365063a 0xa2e12d83790516 0x1e1e20885250bdd 0x5aa32dc65b085d)))) (q (q (q (w 0x5ec1f945f98bf2 0xa6c19384710f13 0x196c216478b8bf2 0xdd41bb8572885b) (w 0x145e28b83fa8cb7 0x1e362b8833f0a9d 0x1e3e2dc833f0ab1 0x199e33380210ebd)) (q (w 0xb261b6868d0591 0x2216dc2db0cd9 0x1e4602d875f80ba 0x1d843c9c05f01fd) (w 0xa6c188875a8f2b 0xdfc2dd475b852e 0x11b23cbc65b0ad6 0xb841f94799883e))) (q (q (w 0x1a6e20c869a8f37 0x1e7614b82990755 0x11ba2dbc7970b6d 0x1c823cbc46d0f36) (w 0x7c053479b867e 0xbd414e479f8666 0xa5c17e47a185e6 0xe412242fb85f6)) (q (w 0x1e8e132829085fb 0x114a3d2c03b01bd 0x9dc23747a78452 0x56c15d83dc84ef) (w 0x4bc0d8415b889e 0x11ec25784bb027e 0x8d411c800f00ea 0x12c425e818d031e)))))) (q (q (q (q (q (w 0x1d60b382830992 0x12f40c780290471 0x1d426480298962 0xa203ac1670506) (w 0x59c1f1402982ce 0xaee1868416825f 0x1c621eec3d90539 0x9e423947a9843a)) (q (w 0x87422c42798d8e 0x102c04181c88f57 0xa6c17c47ad83b2 0x1ec0e447af8532) (w 0x11ca3d8c1ff03f2 0x18d42f543f387e6 0xcc4159845888e7 0xf5c14a85028567))) (q (q (w 0x10640f0414d829a 0x8dc2318085035e 0x1244309862101d2 0xd24331408584aa) (w 0x1226193848883c3 0xaca248c0810f09 0x1437742b3869e 0x18400180628a07)) (q (w 0x18e0d0828a80c3 0xa2e29284330821 0x7fa292c2130521 0xbe41dc4017802e) (w 0x198e14c829b063a 0x1042283c50707ad 0x7640fd46ef879a 0xc7c199478588a6)))) (q (q (q (w 0x1b0c30b84628f67 0xafe15f80228c2f 0x190c277c4ef0489 0x7ea321c25f026e) (w 0x6fc3c346c3812e 0x1ede0a186e48f6b 0x6223dcc39b0cd9 0x1a2028c3ef00a2)) (q (w 0x6cc09c40698916 0x122e18f843087df 0xfba3ddc309081d 0x1ef6124824704d2) (w 0x1efe0d181a507dd 0x7ea3e0c1bf0485 0x1f0e0df86e5003a 0x740a083ef03f5))) (q (q (w 0x1f163138138803b 0x11b23e3c1170351 0x1244237442d885a 0xac433444c7898e) (w 0x622334c333066e 0x1cac21747c9805e 0x5a395c797085a 0x6cc21840178032)) (q (w 0x60421647cb837e 0x66429f47cd8e56 0x1f3e04e81fa8a7f 0x7ec0ff814307dd) (w 0x1f4e0a181388fa3 0x118a3eac26104be 0x7e234dc3610d36 0x97c09c82190faa))))) (q (q (q (q (w 0x1cec3d547d584c2 0x1f6605281fe8faf 0x160c1ed873b0e21 0x4e42c08219086a) (w 0x9940df826104be 0x160e21a85828e77 0x116239dc73b0fa9 0x189411483db0d3e)) (q (w 0xdfc32e85350c12 0x98c2b0824b0afe 0x97c09c82650b0a 0x1162131c73b04c2) (w 0xf6c34fc4530e72 0x4e2114c2290e73 0x1cee22987a7044a 0x1e9e10b82210271))) (q (q (w 0x9123eac17b02d5 0xf432f47db84ce 0x8bc22a465f8072 0x1f7e27e84128fbb) (w 0x4e234bc69708dd 0x2ec2b547e18432 0x1f9607b85e50fc7 0x114a3f3c1670469)) (q (w 0x59c26047e9883e 0x1f8e06287e28983 0x16423f5c26508d9 0x163a2c8c5bf0872) (w 0x163e2c88435086e 0x15822c8c4350ab5 0x15922dfc0bf018a 0x177c2f247ed817a)))) (q (q (q (w 0x18bc0c745df831e 0x177e02a85de8c5f 0x177a3f7c0550bc9 0xc2438645df82ce) (w 0xabc15b85c48fe3 0x1fce0cb8286855f 0x7e23fac2050509 0xf6c39947f7843a)) (q (w 0x65402a86408e67 0xd401687788ff3 0x19be33785ec805b 0x1f023bcc157034d) (w 0x185a3fdc26102d2 0x4e230bc25b06f2 0x104a3fec227045a 0x4dc11847ff837e))) (q (q (w 0x93410580748463 0x134a03ac435086e 0x95c296420b86f6 0x82e1be820a8a5b) (w 0x1ec2259c4b30319 0x1a0414e480187fa 0x63c007813e8d03 0xaac1da400f831a)) (q (w 0x137a09fc2ed07ea 0x4fc1ba837d06f6 0x188432286090cba 0xa1c26584cd099e) (w 0x32412243f587d6 0x11e4253800e89bf 0x129e04480f488f3 0x1a4a325c64b08c1)))))))) (q (q (q (q (q (q (q (w 0xeca349c3b30172 0x10fc231480386ea 0x14d422386ca900b 0x1b4a29ac4630e2a) (w 0x10fe29a8441087e 0x142411c86c107cd 0xf7c1b143e7897a 0x18ec34d436388ca)) (q (w 0x89422a43df8c42 0xbc440144418846 0x3415284d48a6b 0xb44012831900da) (w 0x3d41d883b308c6 0x14bc07580e901ee 0x12f424984830c12 0x2ec1bf82370986))) (q (q (w 0xdd424b402584aa 0x13243fa406d818a 0x1cf2074c4a30b8e 0x2ec11b42a586ee) (w 0xc6620f846e85a3 0x124e14281e5046d 0x7ae0c681eb0469 0x7aa34dc3e9025d)) (q (w 0x12ca0f5c4b1097a 0x13242f681e503ce 0x118a0f5c25303d6 0x20c0e2446386ea) (w 0xfdc15383d68967 0x5c60b8817307f2 0xf7a1ebc3bf07a5 0x3142fe8375018a)))) (q (q (q (w 0x17f61b182388bdb 0xa5614a84e30681 0xfac01483f507c9 0xa1c264850902ce) (w 0x1e5a014c253032e 0x76c0fc43418856 0xde41ef43e583aa 0xfd621587b087bf)) (q (w 0x10ae0b387670bcd 0xb5401381750001 0x8e4232808b011a 0x121431084e701d6) (w 0x13ec27984a1092a 0x1ef2000c0bb04aa 0x5e413f4027819a 0x3c2046c2450492))) (q (q (w 0x15a2075c2470062 0xbc42a2417584b6 0x1c640bb867a84ff 0x119605e868885ab) (w 0x91224ac0590e95 0xc9c3e544e381da 0x1b061ed84528d13 0x1b2e1d883750b59)) (q (w 0x81e103873f0aa5 0xfda2a9c1970c1d 0xddc23244818902 0x13be277824288cb) (w 0x642299c5330939 0x7be26484b103de 0x1632305c60b0bb9 0x164a2c6c5b9086e))))) (q (q (q (q (w 0x15c22c9c5c3086e 0x2fc2b446d3886e 0x50c3d847158b5a 0x4ec10181fe8e7b) (w 0x8e239fc1910512 0x133c26182870316 0x158e36985628317 0x382369c1af0d85)) (q (w 0x1f6a3b3c003000a 0x223edc13907de 0x170a3fac0dd01b6 0x392401c57104b6) (w 0x177a072c003000a 0x10d42d845df832a 0x184c2648492900f 0x1b0a249c4990b8e))) (q (q (w 0x2210ac215036e 0x6e41224809828a 0x1b0611686c08373 0x114a405c39308e1) (w 0x1024229480d8846 0x8ee0b3823a901f 0x4e22b3c3770acd 0x9d409c481182ee)) (q (w 0x15ec3f785449027 0x9d413881388fdf 0x1e5a40bc3db102b 0x14fa40cc13704e2) (w 0x12dc250819101ee 0x206e05d86468a7f 0x153240ec7570b59 0x6a240fc5410bb6)))) (q (q (q (w 0x1512410c135026e 0x20742b248238332 0x2096250881d8fca 0x6642a080bb0a79) (w 0x20a60a181f8904f 0x20ae2ab833f0b65 0xec2416c33f0b3d 0x1234055482f9056)) (q (w 0x85c39740ab8942 0x157c19f85c2891b 0x20b641685549063 0x16d2419c37f0ae1) (w 0x16d241ac56906fe 0x20e61d8883786ea 0x20ee2b480010b69 0x16142b080850271))) (q (q (w 0x155c2cb85bf1076 0x20c232dc4f30cb6 0x170a41dc82f06ea 0x20ec41c48339066) (w 0x201e40385b29073 0x16d241dc3eb0b69 0x1264253483d8cba 0x21605d808503f6)) (q (w 0x129e3bd827f0ba9 0x49a2eac1350e79 0xa440d181811016 0x3d42e9882e8e7b) (w 0x202e1b380b906de 0x1fdc41fc3cd082d 0x203e1e0880e9083 0x210e3d583c50b89)))))) (q (q (q (q (q (w 0x7fc422c3d1066d 0x212619683d2908f 0x1eec421844b03ee 0x1eee1848841101e) (w 0xdb241fc83f03f1 0xc841d6436d9016 0xebc19c84a7022e 0xa7c1e58680875b)) (q (w 0xec34c83ad0b8a 0x20fc3b0836d058e 0x13b442380890f76 0x1dfc07a43ad8612) (w 0xeb605483ac8d03 0xf2c2f783230b89 0x1eee18487870826 0xa7c1e586cf06b9))) (q (q (w 0x1b3e0f983370666 0x8741d783090f76 0xa6c19386989017 0x202c1d648438bde) (w 0x6642ed43ad8152 0x49a2edc05505e2 0x4d413e8291034a 0x172c2d6427d8266)) (q (w 0x13ec250880b8b2e 0xa440bf80f09097 0x60c148417f84e6 0x49a0c1c1a300d6) (w 0x60c1d1817f82fe 0xd7429482970272 0x7fc0108013066a 0x4e07280a5002e)))) (q (q (q (w 0xebc2db884b105d 0xed441c878e8043 0x9fc07b85c709e2 0x3c405c81170ef6) (w 0x20c4036878e81cb 0x45c13f84a7105a 0xf1c3d5484b8042 0x8740fd87f70656)) (q (w 0xcac1e381fe909b 0x21343d686ad08a6 0x1ae43d5484f843a 0x2144225884890a3) (w 0x20fc0fb880f081e 0x203e10e884f108e 0x20e42dd878f0d95 0x13ec02988249073))) (q (q (w 0xce415e83b100d6 0x165c35285ac857b 0x2a41d785b71056 0x77c3e385248d4b) (w 0xf341458411026e 0xb6401f47c783f2 0x1840bb83a301da 0x11c08b829101ca)) (q (w 0x4c004813904e6 0xebc3e381b7010e 0x1a94182830d0152 0x4e1d6880f05fe) (w 0x129c02981a30d0d 0x8c250882b01f2 0xe8c417829709f6 0x2402380e506de))))) (q (q (q (q (w 0x9cc1008089014a 0xebc3c387e1079a 0x63a01fc213010e 0xb840c4815f1046) (w 0x9cc1d780e50746 0x20e427d84b70ef6 0x3963b883d280c3 0x134023829d09b2)) (q (w 0x45c1478060809b 0x7c40f98139009a 0x84c043803f081a 0xc1418680a90026) (w 0xeb440782ff0d4a 0x13ec055881e8027 0x9fc41c84a70326 0x9cc08b82910ef6))) (q (q (w 0x2240db81390042 0x203c0548847107e 0x1f82010c013075a 0xc8c198403f8426) (w 0x1e1c20983cb0866 0xebc01082130d9e 0x4e009880f0152 0x863bd88230321)) (q (w 0x1052026c3cf066d 0x45c25340618646 0xebc399827d0672 0x50c0ff80891096) (w 0x1eb422940ab8432 0x2a4055801284fb 0x176c2a54013875a 0x20b4418833f0157)))) (q (q (q (w 0x9cc02380f0875b 0x9ce0a186a2808f 0x10560df884d1081 0x1e426cc0a50011) (w 0x4e413087fb048a 0x1ed2351c1bf0c86 0x7ec33b821d079a 0x1362351c6a3037e)) (q (w 0x9cc35144d9813a 0x4e0098273837e 0x6a4093826f0a49 0x2142b4426f826e) (w 0x45c2cb85b5106a 0x1f5c229826f03be 0x1fdc10e83af078e 0x1a962628568810b))) (q (q (w 0x1b3e1bf80bb0989 0x21600980a90109 0x1a2e34682c70d15 0x16dc1d8865b0b59) (w 0x45c00483450d16 0x8741d7826f00ce 0xcac3568339026e 0x7540ec86ad014a)) (q (w 0x2a4042807b0392 0x20ba042c0890026 0x1a042e384f1106a 0x2a41d641d5822e) (w 0xeb604484a704df 0x2241d680a903a9 0x1e143eb4085810a 0x7fc0eac3c7043a))))))) (q (q (q (q (q (q (w 0x1fbc2d643ad843a 0x196e27d84a10b2e 0xbdc0c147859072 0xa7c1ae829b0272) (w 0x19419b8333002a 0x7ec0e480070106 0x19641a83b0802b 0x170c41980010ae1)) (q (w 0x4ec01041838b3e 0x804041870c8043 0x3dc05c802103a6 0xed427d84b70942) (w 0xeb4137877b04fe 0x2010c013010a 0x16742e0856f06fe 0x20ca000c183086a))) (q (q (w 0x44178065067e 0x2141d68067022e 0x1e12000c0130152 0x2141d680010042) (w 0x170a000c0a90026 0x1682010c59f0156 0x8642ea406782ce 0x190a000c0130002)) (q (w 0x1efc3d440858366 0xf1c3eb40ab87de 0x1fdc0c1c21d010a 0x9be04484a70156) (w 0x9bc10e818303fd 0xfbc3df87188307 0xf4a17bc7c504df 0x2415186df02b6)))) (q (q (q (w 0x91c0de81f102d2 0x60c403433f848a 0x1fda0c1c0130002 0x8a440340ab8156) (w 0x60e0098183026a 0x214218831f10a1 0x20ac19c821d08aa 0x60c00080130152)) (q (w 0x3b41b287668003 0x7fc195840e8027 0x1fa425583c70782 0xec3b04183883e) (w 0xc2441f836d06d2 0x15a21b2c0a50112 0xd941d6c5ad08ca 0x171c27883b106de))) (q (q (w 0x22425381170d02 0xc2442343658306 0xa5c40987728863 0x211c36687ad06ba) (w 0x50c1e883cd066a 0xd940fd81ff036e 0x1aa0dbc3af0306 0xdc3bb866b055e)) (q (w 0x104c0d180450076 0x4e41b6868b0662 0x1d9418483cb09b2 0x1a6c2cb40458112) (w 0x13c41d8836f08e2 0x1a0424c85c70a16 0xabe25383bb022e 0xd962cb80c50b59))))) (q (q (q (q (w 0xcbc22483d5028d 0x11bc20b84190656 0x126c2938203055e 0x171c27883b106de) (w 0x11440980891016 0x84c04481f3094e 0x1160db8219043a 0xac41e586cd06b9)) (q (w 0x14fa0a3c333066e 0xed402384fb0172 0xebc13f81270ef6 0x16b41bb8568808f) (w 0x61c0238117057a 0x11e13a8471051e 0xe941d881170cb5 0xa5c09c804706de))) (q (q (w 0x242f8835d0a52 0x864100813b028a 0x84c18280870612 0xebc10e8147061a) (w 0xa7414f80e4808f 0x9d4237846d05c2 0x7c420687ad0272 0x1140a38305008e)) (q (w 0x84c10e82190b66 0x405483af036e 0x11e39a8796808b 0xccc19b82b106b9) (w 0x61e2f881fe81cb 0x20aa0dbc1831055 0x2a40db81f1843a 0xfd2022c001008a)))) (q (q (q (w 0x6de3d58455078e 0xd143ac868b01bd 0x2240db834f0656 0x45c1d68807013a) (w 0x201a06fc089094e 0x406f8275843a 0xf1c13e40df808a 0x37c0ff81fb108e)) (q (w 0x4dc13883f284fb 0x5403f817e855f 0xc8415781c90272 0x39414d8323064a) (w 0x5140fd85d50666 0x11c292401583fe 0x20c3d681c904e2 0xebc0fd827d002a))) (q (q (w 0x406f80450152 0x6da00ac04504ea 0x37e054882b0672 0x37a0bfc29f0d75) (w 0x400a80a903e2 0x1ecc2174015808a 0x13f407240458cb2 0x22433b81450012)) (q (w 0xec427d84a101ea 0x1e2c358879906de 0xe405c83af0faa 0x9943e081bf048a) (w 0x148437a800881bf 0xe405480df0672 0x9943e081bf048a 0x1ac4009800881bf)))))) (q (q (q (q (q (w 0x406f80148027 0x129c0d282f681bf 0xc420dbc0850112 0x7ec423873d037a) (w 0x11c21481b70fa2 0x9941d7821d0dda 0x114334846e836f 0x90c36c81f3098e)) (q (w 0x10b43d183ed02f6 0x6dc0f8c7cd0e56 0x1ac20dbc08504ca 0x5dc0c087bd01da) (w 0x1fdc05583ef024e 0x1bb439987ab078e 0x131c19940ab84ca 0x5ec12186d903e6))) (q (q (w 0x1f34395842d0f46 0x2140db83390156 0xfba055c265075e 0x1e8c0fd81ff02a2) (w 0x5405480aa836f 0x62bd80df0002 0x90c0fd80790e81 0x6fc3e18263048a)) (q (w 0x5ec0408012802b 0x1fec3e08691048a 0x153a009c265037e 0x176c29d86cf022e) (w 0x4054c5550abe 0x1504367853c81bf 0x1782131c3eb0e42 0x15340b380550c5e)))) (q (q (q (w 0x64c08e82630b42 0x9f608986ed04eb 0x209c2a0876f0a79 0x10aa131c2630332) (w 0x153405d80550332 0x98e13185a10ae6 0x9f41258113023a 0x9d4148427d81be)) (q (w 0x1f9c2cb42758226 0x13ec24286c3035e 0xebc08985b70762 0x9d606f82750496) (w 0x128434080890861 0x9d4089806509f6 0x664318406581be 0x9206fc0550bc2))) (q (q (w 0x6040d44275835e 0x167413a856e855f 0x37a13ac4350d86 0x9d43d8854d0276) (w 0x98a010c0211042 0x44c01082910496 0x9f408e80010152 0x8603280010152)) (q (w 0x1522032c0df0a95 0x37e032843501be 0x40548097030d 0x14ea010c0210672) (w 0x2a62aa855f0bb6 0x8400081130aa1 0x121436987e6823b 0xdfc12a865d0a6e))))) (q (q (q (q (w 0x42a8811d0ac2 0x8601085770b0a 0x47604b86f90c01 0x16042c1826386a6) (w 0x154408b80a884eb 0x2a600080210436 0x182429788050761 0xdfc32384c3097a)) (q (w 0x2a42a780bb04aa 0x15442aa855f0aba 0x4010821b043a 0x408985568043) (w 0x9f600085568153 0x1eb418488130ed5 0x7fc4238143060a 0xebc04b86c3042a))) (q (q (w 0x8413e80a90436 0x1eb402382908153 0x25c3618847102a 0x15aa023c21b0baa) (w 0x11a10ac4e70b96 0x86010827d0152 0x4e2023c21b04c5 0xce42f840a9810a)) (q (w 0x4cc09d826f00ca 0x25c36187d103fe 0x9f402380210436 0x156c3db86a2808f) (w 0x40238021086a 0x11c351859080cb 0x401080650432 0x2141e6828a80cb)))) (q (q (q (w 0x37a13ec1bf0dca 0x4ec2f8826f0672 0x1b0c3e881ff0266 0x10f410d827d012e) (w 0x11e010804700ca 0x1b62032c5f3031d 0xabc0bb86b101da 0x37e09387a30352)) (q (w 0x1b9401080ab008d 0x1e8c1d780df02a2 0x1a4a055c021008e 0x5dc35886d906de) (w 0x6a4157827f0ef6 0x37e01080470f46 0x1f443e680b50e65 0x1b94099813504ca))) (q (q (w 0x37c05587a302a2 0x2a2055c0470042 0x1e8c05581a3034a 0x155a023c0470042) (w 0x11e00080470436 0x154410d801504e9 0x11c1d780210002 0x1e6a00ac1030003)) (q (w 0x92c32e402187d6 0x20d433081930522 0x191431085b504fe 0x9fc1da84f509e6) (w 0xce40518186808f 0x11e00a8001008e 0x82054c3eb0c0d 0x15542a0859f0332))))))))) (q (q (q (q (q (q (q (q (w 0x5143ba40218b42 0x42c02340ab8012 0x28c00040478002 0x3941e78060816b) (w 0xc342908201066e 0x86c1d780090382 0x18605a8047043a 0x18842b487450b69)) (q (w 0x35c3f840df89e6 0x8041e6878681cb 0x17ac01c87c8824f 0x37c1f48139005a) (w 0x8407285b71072 0x8741098001075e 0xa3410d80150432 0x18405a8047051e))) (q (q (w 0x56c20683d2802b 0x80437a82a309da 0x5404f8047028a 0x201c000810b0002) (w 0xafa00ac047043a 0x1ec2e6402182ba 0x11e09a8228805b 0x1f7a030c31b0cc5)) (q (w 0x4b40b840b58386 0x4b615b82b881bf 0x1f4a09ac2530cdd 0xd40d981ff0cf6) (w 0x7ec0de80170012 0x11ca00bc5eb0146 0x28c07e80d90cce 0x7ec0de801702a3)))) (q (q (q (w 0x19fa00bc0a303fe 0x17ac0518247067e 0x4e20b8c3bf02bb 0x1d6c100824100a2) (w 0x36406a80d102a2 0x40c05183af02e2 0x84c10c81070216 0x5c146821d051e)) (q (w 0x18ca00bc0150002 0x1fec1228051828a 0x19dc0fd803f04c2 0x540518017037e) (w 0x5ec09c40158002 0xfe41087cc802f 0x5c613888210a49 0x19a20bbc1990bcd))) (q (q (w 0xb840ae81878922 0x10b41df846f0522 0x5c40518045007e 0xe4028403f84ca) (w 0x6fc33b87c1048a 0x42c0518265007e 0x1c03f8794807f 0x16b41528568808b)) (q (w 0x165c1da84f109ca 0x51c17f830904fe 0x41c08581030146 0x201c1d78001007e) (w 0x13c44174051802a 0x1e3c152837709ca 0x20b419982ff0612 0x201c02883390f1a))))) (q (q (q (q (w 0x40c0518015007e 0xb52028c001020e 0x7ec0db81bd02a2 0x112083c0a303fe) (w 0x7ec08381c9000a 0x42c0b880a3043a 0x54028821d0306 0xf3410040018002)) (q (w 0x11605f84c4802b 0x1762028c10f0b5d 0x13041b785b70586 0x95405d83eb098a) (w 0x41e2b6859b0afe 0x1f9424c86131035 0x95416841478ad2 0x5440bb853c82a3))) (q (q (w 0x126424e861306a2 0x20fc04481af0d02 0x165c0a38309108e 0x1120a8c77b0af6) (w 0x15dc2b0857d06f2 0x41c0918150808b 0x201c139800100a2 0x66402a806482a3)) (q (w 0x161405d81230a9a 0x15cc03385bd0177 0x402881510b42 0xcda0a8c80704e6) (w 0x210c0f9840f0796 0x1dec0a383090f76 0x41c091857b0b2e 0x9cc000805102a2)))) (q (q (q (w 0x43c05d4051900e 0x16842b980670b7a 0x201c139800100a2 0x14408d85ae80a3) (w 0x1adc14e40518002 0x99404281f080cf 0x16fc3f1857c810b 0x21604280508177)) (q (w 0xf2c26c8407066d 0x5ac2fc803f0026 0x6fc3e082450072 0x4e0288265010a) (w 0x19201fc0010b5d 0x2163bd877f1046 0x59c042810f0af5 0x165c08781230236))) (q (q (w 0x4e01f8013010b 0x4a2083c1bd0f9d 0x74a021c06b0086 0x1f6a041c2010106) (w 0x1f6a0a3c24704d6 0x4aa0a3c14702d2 0x3fc02d80350e9e 0x11142e785dc82a3)) (q (w 0x65c1da872d09f6 0x110c22384d082bb 0xc142094171832e 0x60e2b385a482ef) (w 0x105a088c1110a89 0x8da0d1c07f0102 0x133c26182850bae 0x70e163836a834b)))))) (q (q (q (q (q (w 0xaea0bbc42502ed 0x6f436b41c98382 0x84e163836683e3 0xbe210cc2550ad1) (w 0x35c0e1412d825a 0xb1c06e836a8387 0x17740cb84b48437 0x2426c86b48453)) (q (w 0x84c34c4261877e 0x9be0cb83f68427 0x11cc0df80d50c59 0x13e017804e84eb) (w 0x1a6213ec4c50b31 0x1c92145c29b060e 0x96c32e428f8136 0xac63b485c4855f))) (q (q (w 0x134215bc0b9046d 0x188441e42b9832e 0xaf606283608577 0x4d215ac5cb056a) (w 0x168c2ab81a10422 0x4d61f585450b66 0xafe2d7806d0b59 0x20f2163c103074d)) (q (w 0xb462d182530a62 0xbde2d282530cb9 0x23c0c986ed0b15 0x155c32282bf07f2) (w 0x44c27a827f06ba 0xdbc1d880ef022e 0xe8c14b83a70672 0x16d41f58321075e)))) (q (q (q (w 0x10fc2d941938af6 0x179215fc2530b5e 0x13ac27484a10316 0x20f20c5c0c5057a) (w 0x4d217cc5a304a6 0xdbc2bd8109021a 0xc9c0e58432826b 0x1dc17f84130972)) (q (w 0x8dc15e8165035e 0x1214272819d0472 0x10dc29b852f0b9e 0x168c2d982f904a6) (w 0x4d406283fd06de 0x43414086fa80ef 0x1f8c13e856a826b 0x84437b41658466))) (q (q (w 0xa7c19a80970ab2 0x4d42be81650e9a 0x16e429b85cf0b1a 0xdbc03b85a505ee) (w 0x168c1b782be80ef 0x4c30e407780ee 0x71203bc077026b 0xf742284165861a)) (q (w 0x1a920cec3970736 0x1bfa0d7c36f0e2a 0x19c1ec829f080e 0xe6c0cec19d0e9a) (w 0x6be03b81af072e 0x6bc2d780290b45 0x72e03d84da835f 0x6bc163810f035d))))) (q (q (q (q (w 0x16fc1b786a484fb 0xafe0d7811b04fa 0x103a163c6130bd9 0x19f217bc4510786) (w 0xcc417b82f98832 0x18ec31082bd05fe 0x15ec3bd85e50932 0xafc1d3836f022e)) (q (w 0x1de13e8077035e 0x103c208822502c9 0x14d20b2c6ad08aa 0xfac2a2827f035a) (w 0xbdc19841ad8b5e 0x9f618e8327035f 0x1de2da80770b59 0xb442d742bf876e))) (q (q (w 0xafc03b833906de 0xe9c081819285a3 0xb4403b82bf0b5e 0x59c32940778b6a) (w 0x15a42ab82510422 0x64e2d185b30e2a 0xafe03b839d0212 0xad62d682b50af5)) (q (w 0xa7c17f83350112 0xe641b782bf00ce 0xafe03b8619072a 0xa92150c2a10bc5) (w 0x8e417f84c309d2 0x64c12881670d8a 0x16b42d187150ad2 0x5c40ae41938b5e)))) (q (q (q (w 0x5c615f819282bb 0xa7c19a80a30c39 0x5c603b81710d8e 0x25c19982ff0315) (w 0x9443a4861d0aae 0x168c2d985690af6 0xafc1b785ad0b5e 0x5fc363418b82e2)) (q (w 0x19c17f836f056a 0x5c403b83a1073e 0xa5c39141718316 0x62e0e2841082ff) (w 0x18620c9c0a50dd5 0xa9620f845107b2 0x8ba0fac0a303e9 0x1dac19a81db0126))) (q (q (w 0x17dc31b81770786 0x1a0c22884ab03ea 0xcd2049c28f083e 0x17dc31b83c30166) (w 0x6bc18681290446 0x24c20f84510956 0x8cc03b8171054a 0x24c1ec86c68127)) (q (w 0x1dc0b8841f08a2 0xcc2059c1350127 0xf641e1829d063a 0x59440a879905c2) (w 0x2cc20f84510d06 0x24e03b82330126 0x15a2059c3490c31 0x2cc2d741658db6))))))) (q (q (q (q (q (q (w 0x6920b8c0770126 0x15a412883b10c12 0x187404b85a30e2a 0xd7419c836f02e2) (w 0x1dc059832102fe 0xe742d741718126 0xec20bbc07702e2 0x16cc2ab82110c16)) (q (w 0xd1c19c836f0b46 0x1dc0b883a10126 0x16ba0b8c13502ee 0x1c5411c41778696) (w 0xec40b384fb090a 0x92c19c836f02ee 0x1dc20f83210ed6 0x1b1c04981710696))) (q (q (w 0x24c0b8834f00ee 0x24e085827e80ef 0x5c63a184371005 0x18842c982af0ac5) (w 0x16a410382850996 0x5dc0b885a882ef 0xaec265417186de 0x168c0bbc197050e)) (q (w 0x92c17e87c082ff 0x1bd40df800902fe 0x165c1d581710a42 0xedc1d3836f00ee) (w 0x5d42da4171874e 0x25c09386c282eb 0x165c0b8861d037e 0xd0c291412780ee)))) (q (q (q (w 0x49e1d38127063a 0x167c02884370b0d 0x1872028c12700ee 0x146093805104e6) (w 0x15ea093c0bd0945 0x18a0b8c5690eae 0x155c2c58545040a 0x18e2da85a30ad2)) (q (w 0x18c0bfc2750011 0x43414786e90b2e 0x5c2031c34b0212 0x168c1f58175090e) (w 0x3a20d2c5b50ef6 0x15ec2c58175017a 0x7d62d185690aae 0xe4343817d0f81))) (q (q (w 0x8c07081390066 0x6fc29086f5011a 0x47c0fa87110e16 0xdbc0318597034a) (w 0x9f41d5879d00ee 0x18e1d380510696 0xabc0d2c60d0fe5 0x16ec2b585a504b6)) (q (w 0x141a031c36f00c6 0x19841fb81d105de 0x191409e836308be 0x17fc0b1863b0c42) (w 0x23c0328499093a 0x208c2a28171017a 0xfac2ab857b0b16 0x165c20a877b0ad2))))) (q (q (q (q (w 0x48c2d6843d0b6a 0xdbc031810f0242 0x1461d3805100ee 0x13e2031c0950dbd) (w 0x29433b40958bd2 0x324004413d828a 0x3263e0871b0072 0x165c30e813d01de)) (q (w 0x6720b1c07700a2 0x5c61cb839b0696 0x6762da83eb07c5 0x143c2ab85cf0d55) (w 0x57c22b819d045a 0x33431582470812 0x4e41dd802d0012 0x91c06685e883a3))) (q (q (w 0x137c00441f58486 0x7440fa81690bd2 0xccc38e85a30b16 0x7c06483310786) (w 0x58c03b80510b2e 0x155c36886aa803f 0x7462d785a30b16 0x5c41b781f58192)) (q (w 0x742103c3530672 0xd4c1038211827a 0x5c42cb801f0672 0xdbc03b805102c6) (w 0x132c3108314803f 0x155c0e886ab067a 0x16d42d183eb0b16 0x103427142078b5e)))) (q (q (q (w 0x1dc0288597003e 0x6fc3d38828803f 0x144077801e845b 0x115c29782f8803f) (w 0x4e43fe850907b6 0x240af8169033a 0x8be2da8751048e 0x14b20d2c1a50cb9)) (q (w 0x5a428081390292 0x91c1178009077a 0x16d41fe86150ea2 0xff410381a500c6) (w 0x168c2da8753087a 0x18c09e80c880c7 0x165c0b8836f01de 0xce40fa4063859a))) (q (q (w 0x5c41b7821106a6 0x18c07783530672 0x7c29183a30b2e 0x14403b816302e2) (w 0x208c19c8720803f 0x16d41f58545035a 0x5c41b781170b5e 0x14400f81630b5a)) (q (w 0xc7419387fe803f 0x1c7434187dc80a3 0x1c5a031c31d064e 0x1dc2cb40ef868a) (w 0x58e250850e80ef 0x18a0b8c34b0549 0x1e4403540638642 0x4e43f4877902b2)))))) (q (q (q (q (q (w 0x5443af41ad8782 0x103c3b6832b01fe 0x99c0958041035a 0x2d420f876b04d6) (w 0xe9417182dd083e 0x18740b8807700c6 0x18740b88129003e 0x9ac09c4041803e)) (q (w 0x89c0d7831d0ed6 0x1041a984ab0d06 0x187420f807702e2 0x29c3b84041803e) (w 0x18e08786190ece 0x18c3b5831d035d 0x8ac00b86d90eaa 0x12ac2288683044a))) (q (q (w 0x9943f582e1068a 0x187420f80770082 0x107c0774017803e 0x187400b86c70742) (w 0x64c3a04017803e 0x1864059871b0f82 0x1060e484f70c9e 0x150c2d186410af5)) (q (w 0x56416087a10ef6 0x8c43cb82670272 0x1b9404480970406 0x14840bf8335080e) (w 0xa7c03383cd0782 0x10430c80b3027a 0x5c028801f0732 0xe43e0404180ee)))) (q (q (q (w 0x87c09440398e36 0x9ac37781390dca 0x2401c846904ce 0x6fc00f813d02fe) (w 0x10600b80770082 0x1c0e483cb04c1 0x10600b8041000a 0xa740b582a10461)) (q (w 0x3243e080390f86 0x14402083a104da 0x4c00b801f00ee 0x8b409c4041802e) (w 0x2401c826704d6 0x107c3ff830d027a 0x7c00b804100ee 0x1d343dc86e2802f))) (q (q (w 0x3d42e587ec803f 0x1460f782888083 0x137200fc389003d 0x1f3a031c33b067a) (w 0x1240944067836a 0xdbc32e404980d6 0x29e045847c80ef 0x135205ac14b0319)) (q (w 0x5ba037c31700de 0x1c401580110296 0x3e407b8191031e 0x460e784a1096e) (w 0x11e2038c14f0a0d 0x4ec32440b5816a 0xa2400882868193 0x12dc39f40118b9e))))) (q (q (q (q (w 0x2dc04340ef8b9e 0xc4078832503ae 0x3340038247048a 0x21e1bb85528063) (w 0x1e60de80790491 0x1f606d807d0591 0x51a03bc24b00ed 0x1042cc40b781aa)) (q (w 0xf0c2284041842a 0x1460f4805081e3 0xa4209ec2251019 0x4dc1a0414b844a) (w 0x2ce059846a829f 0x5461b387a506d1 0xb22022c0450b09 0x5be00380db09fa))) (q (q (w 0x220b8c32d07ad 0x3b4094417f837a 0x20440c0824708e2 0x1e8a076c26b0092) (w 0x3b60d980ed0f7e 0x4e20c6c3d908b1 0x2940bf418f87b6 0x6460cb866082ff)) (q (w 0x6b61cc826b0e25 0xc20d7c31f0621 0x51c38883450742 0x112c1eb4031819a) (w 0xa6c1c7876b036b 0x7240da846e8393 0x4e20dac345065a 0xf740d983ed0e22)))) (q (q (q (w 0x6d422c84550852 0x6fc0fb817f0062 0x3b20e4c47103e6 0x25c0d981390042) (w 0x16bc00081f30356 0xb7438881390312 0xcc06e802f074a 0x11642148003048e)) (q (w 0x7dc0da845508ce 0x6cc0f980310392 0xbe0df817f0146 0xbc1208711028d) (w 0x7dc0df8031036a 0xcac354402f82fe 0x6cc0f987388063 0x1e0a019c1bf005e))) (q (q (w 0xfac000849d0c8a 0x15ec2da85af01ea 0xf5404482470172 0xcc09c869f02d2) (w 0x28c0bf81b3037e 0x11da017c02f03e6 0x20ec2da85a302ea 0x1a82019c34b0f02)) (q (w 0xa443df80ed825a 0x11543e5829b0d12 0x7cc0df802f0696 0x7cc019802e825b) (w 0x334075412d825a 0x1f2c344812d0652 0x5fc0f9834b08aa 0x1abc3c440eb805e)))))))) (q (q (q (q (q (q (q (w 0x4b601780eb08e2 0x6bc1a582b30a31 0x10a4096824701ba 0x6f40df846f08e2) (w 0x3ac01781f302fe 0x18641ac818c825b 0x7cc01780eb025a 0x9c01883a6805f)) (q (w 0xd2c16c83db028e 0x122422a8453068a 0x11540a3848a8063 0x86c1b483450e22) (w 0xc3c0d7845481d7 0xc407584590d72 0x5fc017823f047a 0x7cc0df81bd0366))) (q (q (w 0x65c30785ae825b 0x4b419c824b0b46 0x8f401880eb0b6e 0x6fc0bf802f047e) (w 0x63a0c4c1b303e6 0x8f434f81890cf6 0x6cc0f9802f047e 0x11942d64189837e)) (q (w 0x15f20c6c5690b5e 0x15fc2bc8561010e 0xce40c48265031a 0x3ac1258089025a) (w 0xbc11f823d0062 0x6cc0f9817f0146 0x1ce43de4087837e 0x8fc0d9808704da)))) (q (q (q (w 0x6fc0f9802f047a 0xcc1ed87bc810f 0x8f404381b30d3e 0xbc11f81bf03e6) (w 0xcc09180ec8067 0xd2c22a87cb0536 0xbc11e823f0062 0x21c0df81f302fe)) (q (w 0x51c1a587108063 0xbc11f80870062 0x1df42d3402f82fe 0xce13f85ae8063) (w 0x17fa043c5d30db9 0x8843db40eb8ef6 0xfdc153807081db 0x54c326813880e3))) (q (q (w 0x1dec0b38064825b 0x46c087857b0efe 0x208c00085af0b2e 0x43c075857a82ff) (w 0x16bc091817e81d7 0x208c07540018002 0x100c23140eb8b5e 0xbc0ff417f857a)) (q (w 0x63610e87f70313 0x60416a818708e1 0x9940db87a3035a 0xfc10e802f03aa) (w 0x61e0008013031a 0x61c0fd808901d5 0xfc091821d075e 0x4009818d0276))))) (q (q (q (q (w 0x189c1a5815481d7 0x8740c680eb037e 0x6000803f0026 0x4e03c81790059) (w 0x3d432f874b0b59 0x4b201fc0890af6 0x22075c67902f2 0x4c0b5402d805a)) (q (w 0x1c6a009c00700f2 0x6fc0fd820101d6 0x1e41e681a280f3 0x4e0df80130402) (w 0x15ea00ac1bf0029 0x168c2da85690c2e 0x35406e826b0b5a 0x2409c8039019a))) (q (q (w 0x1e400980010daa 0x1a4417f820102a6 0x5420881dd0832 0x1f0a00ac1bf03f6) (w 0x16b425f87f50406 0x12642e383df0992 0x15a42da857b01ea 0x23405c824b0b46)) (q (w 0x4dc13581bf04d2 0x23605180890002 0x3360ef86ef07c9 0x3a075c0a30029) (w 0x19e40af803f095e 0x181407a80590172 0xa0c26485c70962 0x5240a186e50406)))) (q (q (q (w 0x4e42bd8009032e 0x40f180cd0b46 0x92c0448013037e 0x2940758015011a) (w 0x294016400f802a 0x3e00a800f0072 0x1f4200ac0db03e1 0x1c441ed814302e2)) (q (w 0x7e2016c2210266 0x1c00a403f8312 0xa741a28192802b 0x504110803e811b) (w 0x1d94184804c814b 0x33620f840e809b 0x9d206dc3850385 0x1c03e40eb8006))) (q (q (w 0xb6076802c80fb 0x7fc1e9832d0e1d 0x3b61ed81430442 0x1fc419b80d309ad) (w 0xdaa072c30901ca 0x2ce1c380b305b6 0x104a096c2710e61 0x108417b41338396)) (q (w 0x50e1b2857a8283 0x1a9a0a4c0370595 0x16820a9c319030a 0x55631f856504b6) (w 0x16b20b8c42704ed 0x20ec1fb4179906e 0x61e0c98008830b 0x166405e85bf0ac9)))))) (q (q (q (q (q (w 0x107c34141898fc6 0x15a412885a2831b 0x156410285a4831f 0x1a5c0d786948327) (w 0x5ec121802f0eaa 0x61a017c26b08e2 0xbc06e86bf06aa 0x5ec1238755035a)) (q (w 0xfe2017c26b08e2 0xbc4034187832e 0x186433686e2805f 0xbe0178387035a) (w 0xe1c118810901c1 0x11c43cc87c3073a 0x1c6c009817b0012 0x9ac01787c10072))) (q (q (w 0x1a41fd40138002 0x4e2017c2ab055a 0xc64255818d03b6 0x1a60b381ea8073) (w 0xe2037c2a900dd 0x97c0dc403982a6 0x5ee2a1866081c3 0x1560ca80550021)) (q (w 0x1cea0c6c1970e59 0x10dc2d94195902e 0x6b6086805e8357 0x6ce17486a10065) (w 0x6ea0dac2530925 0xc3439341b7861a 0x6e620f80cd0822 0x13cc310867d0b69)))) (q (q (q (w 0x6720ddc5b70762 0x1a340dd41c382ce 0x180c20c810301f6 0xf0409e81c50826) (w 0xd2c19c8763068a 0x8cc0d5809b0656 0x4f60f184390b62 0x16dc2da82191079)) (q (w 0x62e186818a838b 0xed427986210389 0x33408180e50696 0x8cc09e83390316) (w 0x10e42d881ab03c6 0x6ac1a5810b0066 0x107c08181ba8317 0x3941a5818b0832))) (q (q (w 0x16c40d5813d0672 0x1cdc173418b8872 0xec17341498292 0x52407f804f01c6) (w 0xec09683f08077 0x40c0db810b05f6 0x5c0c581370846 0xd2c11980e5068a)) (q (w 0x10e42d8813d0356 0x13e30385688077 0x16d4027845b0575 0x42c27980330376) (w 0x54c08185b70762 0xf2c19b84070e76 0xec07280170782 0xce421c85b1027a))))) (q (q (q (q (w 0x153a01dc1ab0696 0x64c1028237017e 0x173c242828503ca 0x168c1d8863f09f6) (w 0x5942d6404f8b6e 0xce40e88183032e 0x78c0d583530696 0x35c00440e38076)) (q (w 0x39434680a10136 0x14240e140d78612 0x39601983b509e2 0x13c41f48509025d) (w 0xcc07283b50d4e 0xeec1a583390202 0xd1406b801701c6 0x35e21c85b10356))) (q (q (w 0x1bdc14481a10a99 0x157c3a3853a81c7 0xc62072c0e3040a 0x404027412d8372) (w 0x6ac1a9834b0672 0x26c386404f8076 0x34e184865101a6 0x34c00b812d009d)) (q (w 0x16c411981ab01ae 0x16aa027c1e30872 0x173c32280e502f6 0xcc1da84fb09ea) (w 0x34c00b812d009e 0x10e42d8803b01ae 0xd4c1a583390466 0xd2c2d781e30356)))) (q (q (q (w 0x3c4198403b8356 0x34e0998456809f 0xd1414e81410661 0x29e053806281af) (w 0x91a072c0010b45 0xb0c0af836b00ee 0x1de1f5869d07c6 0xe2078c3e100bd)) (q (w 0xdcc311412d854a 0xd14158412f86e2 0x16c2099c391071a 0xb1c2d8413d8eca) (w 0x52604785568283 0x20620b2c26509dd 0x5c353417b884e 0x62e0ba883c8307))) (q (q (w 0x64e0628253046d 0x16c20d0c3090b61 0xff41df41b78826 0x6ee1fe81c68373) (w 0x16c20e1c3fd0621 0xc142d841c5883e 0x72618685b0838f 0x16c20e5c40b0b61)) (q (w 0x10842d841bf837e 0x7060e085b083a3 0x16c20eac3fd0ce1 0x19dc2d841d78d4e) (w 0x77635985b083b7 0x16c20efc3fd0d91 0xff437141e98a46 0x7be2e285b083d7))))))) (q (q (q (q (q (q (w 0x16c20f8c3fd0a05 0x32c2d841f38a3e 0x7d632885b08197 0xd6a0e9c3fd03a5) (w 0x18dc2d841f787fa 0x7fe3cc85b083f3 0x16c2023c3fd008d 0x1fc42d842078fd2)) (q (w 0x85618c85b08423 0x20a10cc3fd100d 0x3ac2d8408387fa 0x68e0d185b081d7) (w 0x16c210dc3fd0b1d 0xa2c2d84017802e 0x87e2ec85b0843b 0x16c2110c2b10b61))) (q (q (w 0xff41eb4095812a 0x33606685b0844b 0x16c2113c63d0b61 0x3c2d8422d8882) (w 0x2ce1fe80b2801f 0x1b8203cc0790b61 0xff4187422f87fa 0x13602685b08467)) (q (w 0x16c20d7c3fd035d 0x5c42d8415382a6 0x38607085b082e3 0x16c206bc0d70b61) (w 0xe42d840d381a6 0x8e628d85b08073 0x16c200fc3fd003d 0x4cc2d8412d825a)))) (q (q (q (w 0x5ee0bd85b08267 0x98a0c1c1830b61 0x1840e1423d8446 0x70e0d082c880c3) (w 0x2fc1bc82550bf9 0x4860908148817f 0x9e2038c07107f1 0xb5c34c423f87da)) (q (w 0x6da10fc21f0342 0x65c240407f80fe 0x1ec10841b78fe6 0x1ee0fa813d0346) (w 0x4f60aa86650b55 0x17ea0d1c2230c01 0x5542ca41f58172 0xea429a413d827a))) (q (q (w 0x2c20aac2f10cc2 0x1be16780af00de 0x4dc10b801d007d 0x2be1c586be803b) (w 0x3da052c0a50271 0x27438640f78ba2 0x4043c942178616 0x2640638007000a)) (q (w 0x3e424a80f4818f 0x7600e80a481f3 0x17aa052c2030191 0x622040c08100be) (w 0x6841b440c981e6 0x8d401582368313 0x2c061806e8057 0x3d42fa83b1076a))))) (q (q (q (q (w 0x123c24186090162 0x44c2b4400b811e 0x2c621c858a80df 0xcda03fc1c900fd) (w 0x1a2061c3350466 0x88c08e4113832e 0xc2c04d8332823b 0x35c14c82208393)) (q (w 0xf6430f4223868a 0x37606e8146846b 0x8d601c8235044d 0x326064813d0b91) (w 0x8de098837109a5 0xbb4223820f0762 0x9340ae85dd05d6 0x132427887f3049e))) (q (q (w 0x6c423d84ba841f 0x15c11d807500e6 0x17942e5800d032e 0x16bc10785c7097a) (w 0x18740f185970b66 0x1512006c2190b5a 0x1ce0c781190bbe 0x1fcc26484bd0a71)) (q (w 0x165c0a1807300eb 0x168c2d6800d01e6 0x1ce1978082801b 0x20e06582130011) (w 0x3cc3bf818f00e9 0x6841c9808280eb 0x68427680750197 0x94c2da41b1801a)))) (q (q (q (w 0x20bc2798621107a 0xdbc3738685012e 0x68427680750106 0x165c10c800d0362) (w 0x168c2d9861b0b5e 0x13411881fc80eb 0x544347827b013a 0x32c2868471069a)) (q (w 0x13b410984a50772 0x68410f81890d32 0x3410c8075070e 0x784110409781e6) (w 0x7f2065c383070a 0x70403f804d0bde 0x84c041815109b2 0x13b4065821d0312))) (q (q (w 0x86403a80970342 0x3630e80f3001a 0x64a026c37309b9 0x12f4272862102fe) (w 0x1d612984c90996 0xf2421c88010b15 0x1154397842903be 0xa04268407f801a)) (q (w 0x1fe1ea807f0406 0x4ec04480730665 0xa043bd82290c82 0x77c058820301e6) (w 0x1fc22c84510852 0x42039c00d0066 0xed414084fb0ef6 0x3cc03983390b5e)))))) (q (q (q (q (q (w 0x5e428b40738066 0x17fa03fc0330502 0x53414a8649015a 0xecc16982ab0626) (w 0x13ec28e8187076a 0xa0403f877b0022 0xcc2d7843d01e6 0x2002039c073001a)) (q (w 0x10a422681df0792 0x63c024818104f2 0x59c03285fb00a6 0x65c2cb81430272) (w 0x841ec82e901e6 0x123408e83db0dea 0x3403984390b16 0x8438280648093))) (q (q (w 0x19c11984ed02ce 0x8fc02581a70272 0x65c1a286db0ad2 0x3cc2d685970286) (w 0xce41ed83d905d2 0x341a9844f0896 0x2c402480730b5e 0x11d409783b08043)) (q (w 0x18242e5808b014e 0x133c02b80590b8e 0x50c2ab80f70992 0xbb40cb85dd0b2e) (w 0x4742d6804981e6 0x116410185af001a 0x10a40f5829d059a 0x2c4006802108a2)))) (q (q (q (w 0x183c0b082368043 0xdc4308404b8bf6 0x93c23f84dd0602 0x12410682090096) (w 0x65c2cb81430aae 0x16b407982eb05da 0x841a985af0672 0x11fc0264021801a)) (q (w 0xcec10682090a2e 0xae40cb816d067a 0x16b42ab8139031a 0x12e08e848d0e22) (w 0x182440580a70769 0x133c02b80590b8e 0x65c2ee80f70992 0xa7416681430aae))) (q (q (w 0x116422882030852 0x7ac079804b07aa 0x2d2025c5af023a 0x73c0b9859702ce) (w 0x65c2ee87f3030e 0x13d42e784b70c8a 0x13619c83b509f6 0x2c40f1804b0b5e)) (q (w 0x1fca010c00d0042 0x16d40bc825300ea 0x842d785ad0b2e 0x1241ea86f28043) (w 0xfa41a9824b036e 0x5c0c18039042a 0x1262d682eb038a 0x12400b804d0071))))) (q (q (w 0x155a024c1e30b5e 0x8541a9824b01d2 0x165c06280170072 0x126024858b0b5a) (w 0x94c3f981410995 0x16bc2d685970b6a 0x8600680210092 0x4e2024c34f0e01)) (q (w 0x12e0a7847107da 0x12f41f384050fcd 0x12c12587f30992 0x6e4076861f0d7e) (w 0x4d82ce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(5,1062181873515685699593299025945),(6,136352328269855),(7,12550856818),(8,1950094376000806926),(9,1139534413333717165),(10,1139531114798833811),(11,14832844914),(14,1121499123834781831),(15,123709890470003),(16,8265123235306244939807),(18,4612122900030191558685),(19,6899906535768945041547),(20,68725986828347),(21,1414163272303001611),(22,136901748514985),(23,3283880773225885605902),(24,8265006121920630620221),(25,15033565265),(28,1139547609688113266),(29,119307682406455),(31,1121499123901980838),(32,10552519497145680912406),(33,37222603098597377640259602120770150536),(34,9298140900133566644254),(35,1135044008248418419),(36,136904768766153),(37,9335174018564286283944),(38,626472923591248154588372017211),(39,1121530462869323986),(40,292764215570259982),(42,238048629743633),(48,8302016733896340799603),(49,1837521980254421017),(52,562985691509088304),(54,37782510941179011878084630),(55,12953264156),(56,111225603109543673692815404),(59,114861309292490270379581538),(60,842273745968218226),(61,1017933924792713330),(62,120409073836179),(64,63777589209155831182999686),(66,15101075642),(67,1292601819042349085),(70,1121512869139505287),(73,106113543184465),(74,842257801975742578),(82,833257744646930446),(84,563003285104451613),(85,828762947421618314),(87,9335174018015067472072),(88,1491059),(89,76473708689116182483255411),(90,91276002552951875981115434),(91,9334894775043940933771),(93,981871590654828571),(95,114860719424487787185266717),(97,981893580485443699),(99,100615985537171),(100,5111707020012651605529463437385750),(102,1139547610090717298),(105,616567892599378012461369319538),(107,1121511769628016754),(109,1013430326440222859),(110,9335038892432046751883),(111,1657522583018905645),(112,869297544567668850),(113,11807051193449410158648),(114,1499200),(116,2398346975798534291481),(117,842273746303672434),(119,15975704609032015052814),(120,118756920647818),(123,2398328957551734112270),(124,1824115085354983446),(131,102816686727315),(136,10537345040),(137,68723839295543),(142,136903694672025),(144,1013416022721683479),(147,10551947467966604615705),(150,1139547610023657586),(152,222104838832168),(153,1121517817948250226),(154,2031809),(158,1135012671697158205),(159,1657518184167383113),(163,9334894775043940892811),(164,83566574952471),(165,1121502422705283248),(166,4427691501835755520039),(167,139104932561077),(169,1139547609687761010),(170,563003285842558993),(173,15638143161),(174,66526963695681),(177,2973983),(178,1139516821147631788),(183,14698373267),(184,1139531664151781490),(186,138548934615101),(187,138544639647804),(188,138553095626845),(189,139101174407282),(193,1139547610761871474),(194,202327051796528),(195,202317387923521),(196,120960977158258),(197,1711506407335624769),(199,105563585749051),(200,202318528774209),(202,9335174031757620519084),(206,199028516864042),(208,14698569842),(209,136904768413849),(210,68725651284028),(213,2031671),(214,1013397336930467974),(215,1103501769634365555),(217,136903962787921),(218,10588994084000791715866),(219,59380607754300),(220,1859699),(221,819754100241612915),(223,102816619585650),(225,120406859137138),(226,139104933027954),(227,14295916658),(228,120411020058771),(229,134704335839346),(232,136905641074802),(233,6863013045421294633075),(234,9298280537014675341427),(235,1139547610761887858),(237,842273746773524594),(238,1121520016971898994),(239,981903480251269235),(244,124259646742642),(247,120411020378226),(248,837770146676269171),(249,1139547609621012594),(250,5718783429815048732714),(251,9298280537015010918515),(252,1139547610090455154),(255,1139547610761625714),(259,1139547610493157490),(261,1824026575072108616),(264,120406859235442),(266,1139547609687883890),(267,120408805425299),(268,2031731),(269,16644489331),(272,986407079878688882),(273,1121516717833027698),(274,127556637737075),(275,1139547610493419634),(276,35737886310414),(278,1121515067424546930),(279,6899902032168378056819),(280,1116998273120706712),(281,981904029939548275),(282,1139547609621004402),(284,120411019985010),(286,16711606425),(311,202317388120129),(319,9664471121),(329,36272091640020208646979624),(347,1414215499172503602),(354,109419962012655230481170442),(394,7707625170669437038695704552898632),(418,16711885004),(427,136903761952921),(448,37480131907821365445066780),(496,14496686215),(503,842273747646120104),(526,36272091640008665385730100),(541,215512333041718),(562,3579078226246335963158),(573,222652312666118),(574,224851335921670),(578,3547451),(582,1139547609419407541),(587,3579082725447916797974),(591,136905573728409),(592,3547423),(596,3219811),(598,218258695880776),(600,3383599),(601,950361788171845811),(603,3547439),(606,3383611),(626,3383643),(630,14094360711),(631,103366643826860),(636,102816283836554),(638,14161502355),(644,3383659),(648,486432744583692336),(650,120407194820742),(661,139104597278924),(665,157787166998576),(673,12886081585),(731,1135030266030686301),(739,3383583),(741,1288079525166702614),(743,3547457),(750,21475369016),(755,166030215610382),(757,100615985512590),(765,2398346977998698528794),(767,216193674915266574),(768,136904768422041),(772,3514721),(775,3579082729848245289008),(777,3416379),(778,102814874558598),(782,2031798),(783,139103053766856),(784,3416445),(786,136351656951838),(787,869297544769192109),(788,1139516821147631770),(794,102815008776326),(796,292766964349452302),(797,3416411),(800,2398328957551734079502),(802,3481969),(805,4612208495362153349176),(810,14020088509751603503133),(811,24763703352),(814,208915598639164),(816,202318528774192),(825,123709890977992),(826,136903694032953),(829,869297544030929050),(830,208915598835804),(838,120410617782426),(842,136904298872982),(844,120960977617100),(848,136904298954960),(853,175926222970905),(862,202318528970832),(864,136905573605529),(869,1585386923991244888),(884,14496817287),(888,16711753878),(890,14497013895),(894,1139547610493149365),(897,1139547609687875765),(899,842273746773524627),(900,102816619479187),(906,119857236893723),(911,6715326495144419672203),(916,136905573720233),(921,136903694753961),(925,1121530463204679852),(940,1139531116342476954),(942,9298023808193931870364),(948,14228750535),(957,10604380175),(960,1572913),(968,87420973490319),(975,7969939295830436675730),(976,123709286916241),(983,14295900304),(990,6899906535768945041562),(1004,101167352037511),(1017,21475369020),(1018,120409073868934),(1020,292764764185214993),(1028,100616522317962),(1029,1288149352677892118),(1036,139104597057717),(1038,10552519497145680912398),(1039,76169189473079387987509262),(1041,1179697),(1050,138548934877277),(1053,2064493),(1054,208924121464892),(1058,14094229654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570564,get4 s2570564 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570564 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x134024c3d90091 0xa42da404d8372 0x165c010800d009a 0x1960f98234809b) (w 0xa5c14c834f0441 0xe4c0c7860e80cf 0xf540db407386de 0x4e412583e90dfa)) (q (w 0x1cc0a9821503ae 0x8d43948339032e 0xac1624073838a 0x13fc27081cd077a) (w 0xdec10584ad083a 0x20f4230813f06fa 0x142431086450c12 0x132c26684cf097a))) (q (q (w 0x94c1f587f30992 0x165c02680730b6a 0x841af800d087a 0x136058802b8b5e) (w 0x1ce34680b901d1 0x7943468485056d 0x118432582210a6e 0xf0c069841903a2)) (q (w 0x94c0d0823903de 0xd14039855680eb 0x94c1f5807506a6 0x1ec03285970b6a) (w 0xac01081a10b16 0x102010c00d009a 0x162a020c11b0242 0x1ce21c804d8002)))) (q (q (q (w 0x16d403ac0bf0ad1 0xd2c08d812d0b5a 0x1264310863b0c26 0x165c09a80730082) (w 0x88a020c0010b16 0x4d403fc1a103ba 0x42c584390082 0xec41f583148083)) (q (w 0x12642e3862109e2 0x1b41ba82eb05da 0x16b42d785b50b96 0x652036c43d0082) (w 0x20e0e2821502a6 0x16d42ab802500dd 0x1b404781ed0b5e 0x165c00b80830082))) (q (q (w 0x162c21c804d026a 0xc0c3b440258002 0x8e2020c333066a 0x224047855706a6) (w 0x3d40b1819c80db 0xeec34680b902ce 0x1ec032806701ae 0x1b42cb80010342)) (q (w 0x13401281350872 0x18ec3098074804b 0xbac18a406d8c42 0x16b403685b480df) (w 0x1d60cc815480db 0x332036c06d0b2d 0xd1203dc1f90966 0xa340a981ff05c2))))) (q (q (q (q (w 0xf0410382270e76 0x40bd81c500f6 0x15ea03dc4390356 0x9741494025804a) (w 0x195432e819f0336 0x191431086bd0cc2 0xbc41d984f509e6 0x16842a083eb06fe)) (q (w 0xcc05485b48107 0x40c21e85690106 0x6ac03d80250216 0x42c585af0872) (w 0xa640574025810a 0xfac12c807080f7 0x168c012802080e3 0x8d400b4083804a))) (q (q (w 0x20c2bd803b0072 0x20e0d584390b2e 0x16d2042c0250b45 0x165c0cb80690106) (w 0x6d440e4069810a 0x16d402285a30176 0x9408f81150ef6 0x165c03f834b025a)) (q (w 0x11603481ab0872 0x171c08c84c901c5 0x940a4880b0192 0xd2c0428205025a) (w 0x6ac21c859700fe 0x11603480450aae 0x21402281130b09 0x10e40d5834b025a)))) (q (q (q (w 0x132a022c0690b2e 0x4f42d1828700da 0x1fc08681050a86 0x1140d5803b025a) (w 0x1a42cb8439004a 0x11614d807a8077 0x15d2034c1cf00e1 0xec01285890042)) (q (w 0x9401585a28043 0x162a010c57b0042 0xdc004402b8076 0x187c3ac836b0616) (w 0xb4c22e8380806f 0xfe401780e70626 0x4ac31c83b50766 0x1e4409d8033103e))) (q (q (w 0x68c1af802503a6 0x147427d818507aa 0x17ac01b805301de 0x7c405186f10a2a) (w 0xac04281970042 0x7c428a82170432 0x165a017c02b0042 0xf44061403782ce)) (q (w 0x17ea036c0a303a6 0x165c38a8037031e 0x1b40638071804a 0xac042802f032e) (w 0x1452017c5af0042 0x1b60d0821109da 0x1c40c781f50421 0xdc0ae80330202)))))) (q (q (q (q (q (w 0x65c01285970b66 0x84042802b0146 0x28c036407b805e 0x5c4394813880db) (w 0xa42da81c502a6 0x5c0cb859700e2 0x1ec042802b00da 0x862d7802f0042)) (q (w 0x36012800d0af5 0x1b4082819700e1 0x21410c80298042 0x1a62006c00d0056) (w 0x1a843d082f30606 0x1c4010800d0ce6 0x2140cb81b90092 0xbe010800d0232))) (q (q (w 0x144c2ee867507f5 0x12c42f3406d8992 0x49400f81b300da 0x150c3bd80850b2e) (w 0x941a5811d005e 0x7e010802b001a 0x1b428480370339 0x1a841de819705d2)) (q (w 0x4b400b84a9010a 0xec1a5807f0876 0x7c010800d087a 0x2406d8040803f) (w 0x1ba40e4802b0146 0x7c010800d0696 0x84086801e804b 0x1840038080805f)))) (q (q (q (w 0xbc01580a30d2a 0x341a586e9004a 0x212006c01f0042 0x7c006802b0052) (w 0x3200fc25f001b 0x33c006402184ce 0xa606c800c804b 0x32015c0d50019)) (q (w 0x91c006402f81a2 0xee136800c806f 0x32020c1bf0019 0x6f4006406184ca) (w 0x1c60b4800c80db 0x3203dc26b0019 0x189c00640818c6a 0x2160ed800c8107))) (q (q (w 0x32044c4fd0019 0x19ec00640978e06 0x2a6383800c814f 0x32056c3ef0019) (w 0x1fd400640af8f7a 0x2fe0a3800c8177 0x32062c1070019 0x13e400640c78c2a)) (q (w 0x25604a800c8193 0x32065c7090019 0x2dc006407d80fa 0x336277800c816f) (w 0x32067c16f0019 0x3c0064027804e 0xb6016800c801f 0x3201fc03f0019))))) (q (q (q (q (w 0x8bc006407980f2 0x5600a800c81a3 0x32009c0130019 0x18a400640d381c2) (w 0x366075800c81ab 0x3203bc0770019 0x7400640db82ca 0x3606e800c803b)) (q (w 0x4dc06d81d91031 0x7e00f814a81b7 0x37628280df0261 0x27405480a50189) (w 0x6bc18e846e814b 0x12a06fc33103be 0x24046801d00f6 0x3600680450c3e))) (q (q (w 0x3dc1e2820308b1 0x2fc03d80b901be 0x1bd424680090272 0x12c01d8568803b) (w 0xd141d8836f06ee 0x342d6801d0672 0x65c00880a509f6 0x760dc8049005a)) (q (w 0x4a2006c0150019 0x1bd400480bf018e 0x5f409c40158002 0x8c02180970096) (w 0x13b4174836f0012 0xd1411983b50762 0x8f400080150672 0xb4024800d0b5e)))) (q (q (q (w 0x32a00ac0b10372 0x8e04e8089108a 0x37423d808b01f1 0x1fcc2ee81cf041a) (w 0x13d42e784a10c8a 0x16b4011801509f6 0x1dec02b8059001a 0x16bc2ab801d00a6)) (q (w 0x10f4072823d0092 0x86405881b9005a 0x18e40348228801b 0xdec22f4015832e) (w 0x54175814d0836 0x14dc0c28187027e 0x4600884fb0a3a 0x560a282a30449))) (q (q (w 0x20d41b5803d004d 0x1dc1ff845f06de 0x16d406780090176 0x10040608360803b) (w 0x5e4031867d08fa 0x5400e85ad0d96 0xf5417581a30aae 0x147429b8185030e)) (q (w 0xb427584fb0a1e 0x20ec008805900ae 0x42d187810b5e 0x22008c43d0b6a) (w 0x3140af8145004e 0x96410180b5007e 0x1fcc2ee825702ea 0x78c00885cf096e))))))) (q (q (q (q (q (q (w 0x1e042d185b5005a 0x86400680b10002 0x3340108138801b 0x1a82008c013015a) (w 0x9bc17483d503ee 0x5d2009c34b0322 0x1543f985450232 0x20ec009851d0b9e)) (q (w 0xb400885b50b46 0x864058800d0002 0x840a7400d8af6 0x30c15180808023) (w 0x30a009c0fb005e 0x7600480158546 0x5aa009c0290025 0x32406881bb026e))) (q (q (w 0x2404d80fe8043 0x4aa011c00d00be 0x16c01a823d015e 0x9e01685eb0012) (w 0x14c101822901c9 0x2a42f581fb0276 0x9e013806d0132 0x6c112815b0dd1)) (q (w 0x140a280ab0bd6 0x2c400680270006 0x34051801c804f 0x9c0158029005e) (w 0x7610c800d0162 0x56014802f0029 0x52013c16b006d 0x6ec06a40158142)))) (q (q (q (w 0x4e201ac00101b6 0x11c00fc1a9003e 0x29c00f403780e2 0x8c10d8047006e) (w 0x3400080350216 0x42c02f401f803a 0x7c003809b01fe 0x8200fc01d001a)) (q (w 0x14001801d0002 0x34040801d803e 0x3400a801c803f 0x6b407f4015803e) (w 0x7543d786a0803b 0x7200fc34b03ee 0x862003c0070136 0x1c00480b7005a))) (q (q (w 0xcd41e2801e803b 0x17ac3c880a30696 0x2c4003801d0432 0xf82003c00d002a) (w 0x3fc10d801d8696 0x1c00a800d0142 0x27c00e80fe803f 0x8c43ae8026803b)) (q (w 0x30c3ec82010166 0x434002800301e2 0x3fc00c801b020a 0x1c00f801d013e) (w 0x340848015001a 0x340098073002a 0x162a002c00f0007 0x192003c557040a))))) (q (q (q (q (w 0xce4005400d8006 0x3400b85ad0072 0x187400386ab099e 0xc2d785570b16) (w 0x1f438f400b8b46 0x1b2a009c2110386 0xbac0098179062a 0x3d4330813f0172)) (q (w 0x171c31086450c12 0x132426584cd099e 0xc3c0883b0d56 0x23c2da85af0b46) (w 0x2c2c584370aae 0x71c06b400b8af6 0x1a843d082f505e6 0x1fc3fc80170a8a))) (q (q (w 0x162c30e80070292 0x1e00580030b46 0xba41f58657030d 0x4b400b85850772) (w 0xc312834b00fe 0x15e42ba8551040a 0xc007800b000e 0x16c02e8094800f)) (q (w 0x5640ab806b01fa 0x14441ed81b3040e 0x92c09c82e505be 0xfa423781530a56) (w 0x440068183002e 0x2e0018197038a 0x9fc08088350315 0x133431086450cc2)))) (q (q (q (w 0x162c2da86ab0996 0x1c00585af0aae 0x3e30e85a3032e 0x1874007800300fd) (w 0x191433085b4802b 0x65c35582e9099a 0xc2ab80170d42 0x1c2d1800f0016)) (q (w 0x2e30e858b002a 0x214007c02f1011 0x1c06c80a30192 0x1e001800b0082) (w 0xc10a800d002d 0x1c03081350017 0x15a419c8086802b 0x2e4012879f01ea))) (q (q (w 0xc00980cf0342 0x542da80070002 0x125c310806e8027 0x119405e8499067a) (w 0x151408b8569024e 0xc2d6817900ea 0x4c2da808f087a 0x5404780070b5e)) (q (w 0x49c41185328027 0x46c17485690246 0x1fc00b85ad0d42 0x5441d80130006) (w 0x15ec2c58557000e 0x1a000c0070002 0x35a000c001026a 0xc03381a10d1a)))))) (q (q (q (q (w 0x2e030800a8027 0x29a009c0290025 0x1ba404a813900e2 0x5600180d30e66) (w 0xcc2da88230cc1 0xec427a86450216 0x4c2db80150672 0xeca00ac00b0206)) (q (w 0xd842a340178126 0xcdc33082ff0332 0x42c05082a30066 0x139432285b50012) (w 0xbc00b84f109ea 0x16dc00a80b90056 0x16bc00581030026 0x43c0d580070002))) (q (q (w 0x1a000c0070002 0x1902000c001009a 0x622003c5ff03ce 0x2601280030266) (w 0x2e0ba883502ed 0x168c00485af001a 0x7a418e804e8013 0xd5c11383d9053a)) (q (w 0x54c03d81ff05c2 0x440e286c10272 0x2c006c0030002 0x16f401881a48017) (w 0x342d185b70016 0x1d4088400b8012 0x3400085b50b5a 0x26004800b0b5e)))) (q (q (w 0x1872003c051000d 0x2e00280098012 0x47c3bd8543000d 0x162c2d1800b0002) (w 0x22002c0050af6 0x1e00280010212 0x21403c802b001d 0xc00280070122)) (q (w 0x1e09a80058002 0x4e419881cb0105 0x127c1168733078a 0x8ac00183530c02) (w 0x38001000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h80 h95 h107 h115 h119 h125
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u23 := (R (R (R Z4022 u39 39) u87 87) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u53 := (R (R (R Z4109 u39 39) u103 103) u117 117)
  have u56 := (R (R (R Z4110 u39 39) u103 103) u120 120)
  have good : Claims4 f s2570564 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1393 u95 95) u123 123),(R u59 Z2915 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z450 65),Z1606,Z3335,(R u65 Z450 65)⟩,⟨(R u80 Z805 80),Z2070,Z3774,(R u80 Z805 80)⟩,⟨(R u82 Z1115 82),Z2354,Z3978,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1429,Z2994,(R u65 Z130 65)⟩,⟨(R u107 Z556 107),(R u107 Z1781 107),Z3467,(R u107 Z556 107)⟩,⟨(R u80 Z822 80),(R u98 Z2154 98),Z3848,(R u80 Z822 80)⟩,⟨(R u56 Z1202 56),Z2375,Z4064,(R u56 Z1202 56)⟩⟩,⟨⟨(R Z270 u2 2),Z1490,(R u59 Z3075 59),(R Z270 u2 2)⟩,⟨Z631,Z1850,Z3594,Z631⟩,⟨Z951,(R Z2247 u43 43),Z3902,Z951⟩,⟨Z1277,(R u119 (R u115 Z2621 115) 119),Z4166,Z1277⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z1528,(R (R Z3199 u61 61) u64 64),(R (R Z350 u87 87) u103 103)⟩,⟨Z666,(R u98 Z1948 98),Z3665,Z666⟩,⟨(R u23 Z1025 23),(R (R Z2299 u47 47) u61 61),Z3940,(R u23 Z1025 23)⟩,⟨Z1337,(R (R (R u53 Z2721 53) u55 55) u61 61),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1406,Z2947,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z512,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3375,Z512⟩,⟨(R u80 Z810 80),(R u107 Z2102 107),Z3801,(R u80 Z810 80)⟩,⟨Z1126,Z2359,Z4035,Z1126⟩⟩,⟨⟨(R u1 Z205 1),Z1438,Z3003,(R u1 Z205 1)⟩,⟨Z565,(R u34 Z1812 34),Z3495,Z565⟩,⟨(R u80 Z826 80),(R u98 Z2163 98),Z3861,(R u80 Z826 80)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2379,Z4077,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨Z287,(R (R Z1499 u95 95) u125 125),(R Z3097 u64 64),Z287⟩,⟨Z650,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3614,Z650⟩,⟨Z970,(R u107 Z2254 107),Z3915,Z970⟩,⟨(R Z1286 u81 81),(R u115 Z2630 115),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R Z378 u16 16),Z1534,Z3222,(R Z378 u16 16)⟩,⟨(R Z694 u16 16),Z2011,Z3739,(R Z694 u16 16)⟩,⟨Z1057,(R (R Z2325 u111 111) u125 125),(R (R Z3949 u39 39) u103 103),Z1057⟩,⟨(R u59 Z1351 59),Z2753,(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1413,(R (R Z2960 u123 123) u125 125),(R u1 Z102 1)⟩,⟨Z544,(R (R Z1654 u95 95) u128 128),Z3452,Z544⟩,⟨(R u80 Z814 80),(R Z2115 u97 97),Z3823,(R u80 Z814 80)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2364,Z4048,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z226 65),Z1446,(R Z3016 u114 114),(R u65 Z226 65)⟩,⟨(R Z590 u16 16),(R u98 Z1827 98),Z3536,(R Z590 u16 16)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3874,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1259 u17 17),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z4111 u39 39) u103 103),(R Z1259 u17 17)⟩⟩,⟨⟨(R Z295 u66 66),Z1503,(R (R Z3118 u123 123) u128 128),(R Z295 u66 66)⟩,⟨Z656,(R u34 Z1918 34),Z3619,Z656⟩,⟨(R u82 Z997 82),(R u107 Z2258 107),Z3919,(R u82 Z997 82)⟩,⟨(R u18 Z1306 18),(R u119 (R u115 Z2639 115) 119),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1539,(R (R Z3227 u125 125) u128 128),(R u1 Z417 1)⟩,⟨Z722,(R u56 Z2031 56),Z3758,Z722⟩,⟨(R u18 Z1087 18),Z2330,Z3959,(R u18 Z1087 18)⟩,⟨Z1369,(R (R (R Z2801 u114 114) u117 117) u120 120),Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1425,Z2965,(R u65 Z126 65)⟩,⟨Z550,(R u98 Z1736 98),Z3462,Z550⟩,⟨(R u80 Z818 80),(R u34 Z2137 34),Z3830,(R u80 Z818 80)⟩,⟨(R u56 (R u23 Z1192 23) 56),Z2369,Z4055,(R u56 (R u23 Z1192 23) 56)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u31 31) u61 61),(R u63 (R u59 Z3031 59) 63),(R u65 Z237 65)⟩,⟨Z618,(R u98 Z1837 98),Z3553,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2223,Z3881,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1268,(R (R Z2482 u111 111) u128 128),Z4131,Z1268⟩⟩,⟨⟨(R u23 Z317 23),Z1515,(R (R Z3122 u123 123) u128 128),(R u23 Z317 23)⟩,⟨Z660,(R u98 Z1936 98),Z3635,Z660⟩,⟨(R u82 Z1010 82),Z2266,Z3930,(R u82 Z1010 82)⟩,⟨(R u82 Z1323 82),(R u115 Z2681 115),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1546,Z3321,(R u65 Z443 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z2060 u103 103) u120 120),Z3763,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),Z2339,Z3966,(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,Z2922,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R (R Z1628 u31 31) u64 64),Z3337,(R u65 Z452 65)⟩,⟨(R u80 Z806 80),(R u107 Z2091 107),Z3794,(R u80 Z806 80)⟩,⟨(R u82 Z1119 82),Z2356,Z3979,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1430,Z2995,(R Z191 u66 66)⟩,⟨(R u107 Z557 107),(R u115 (R u107 Z1792 107) 115),Z3488,(R u107 Z557 107)⟩,⟨(R u80 Z823 80),(R u98 Z2157 98),Z3852,(R u80 Z823 80)⟩,⟨Z1222,Z2376,(R (R Z4067 u39 39) u103 103),Z1222⟩⟩,⟨⟨Z275,(R (R Z1495 u95 95) u125 125),(R u59 Z3079 59),Z275⟩,⟨Z633,Z1852,Z3595,Z633⟩,⟨(R u115 Z952 115),(R u107 Z2250 107),Z3903,(R u115 Z952 115)⟩,⟨Z1280,(R u115 Z2623 115),Z4167,Z1280⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z1529,(R (R Z3200 u61 61) u64 64),(R (R Z351 u87 87) u103 103)⟩,⟨Z669,(R u98 Z1949 98),Z3726,Z669⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z2300 u47 47) u61 61),Z3944,(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1341,(R (R (R u53 Z2722 53) u55 55) u61 61),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1407,Z2948,(R u1 Z89 1)⟩,⟨Z513,(R (R Z1632 u16 16) u64 64),Z3397,Z513⟩,⟨(R u80 Z811 80),(R u107 Z2103 107),Z3803,(R u80 Z811 80)⟩,⟨(R u23 Z1132 23),Z2361,(R (R Z4038 u39 39) u103 103),(R u23 Z1132 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1439,Z3004,(R u1 Z211 1)⟩,⟨Z574,(R u34 Z1813 34),Z3496,Z574⟩,⟨(R u80 Z829 80),(R u107 Z2200 107),Z3866,(R u80 Z829 80)⟩,⟨(R (R Z1232 u87 87) u120 120),Z2380,Z4078,(R (R Z1232 u87 87) u120 120)⟩⟩,⟨⟨Z288,Z1500,Z3111,Z288⟩,⟨Z651,(R (R (R Z1904 u97 97) u103 103) u117 117),Z3615,Z651⟩,⟨(R u18 Z972 18),(R u107 Z2255 107),Z3916,(R u18 Z972 18)⟩,⟨Z1288,(R u119 (R u115 Z2632 115) 119),Z1288,Z1288⟩⟩,⟨⟨Z402,Z1535,(R (R Z3224 u125 125) u128 128),Z402⟩,⟨(R Z695 u16 16),(R u56 Z2025 56),Z3741,(R Z695 u16 16)⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R (R Z2326 u111 111) u125 125),Z3951,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩,⟨(R u59 Z1356 59),(R u56 (R u53 Z2755 53) 56),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1421,(R (R Z2961 u123 123) u125 125),(R u65 Z117 65)⟩,⟨(R u107 Z545 107),(R u34 Z1720 34),Z3456,(R u107 Z545 107)⟩,⟨(R u80 Z815 80),(R u34 Z2128 34),Z3826,(R u80 Z815 80)⟩,⟨Z1182,Z2365,Z4049,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1447,(R Z3017 u114 114),(R u65 Z231 65)⟩,⟨(R u80 Z597 80),(R u98 Z1828 98),Z3538,(R u80 Z597 80)⟩,⟨(R u82 Z906 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3875,(R u82 Z906 82)⟩,⟨Z1262,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z4112 u39 39) u103 103),Z1262⟩⟩,⟨⟨Z300,Z1504,(R (R Z3119 u123 123) u128 128),Z300⟩,⟨Z657,(R u34 Z1922 34),Z3620,Z657⟩,⟨(R u82 Z998 82),(R u107 Z2259 107),Z3923,(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R (R u115 Z2644 115) u123 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1540,(R Z3229 u128 128),(R u1 Z420 1)⟩,⟨Z724,Z2052,Z3759,Z724⟩,⟨(R u18 Z1094 18),Z2331,Z3960,(R u18 Z1094 18)⟩,⟨Z1370,(R (R (R Z2802 u114 114) u117 117) u120 120),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1426,Z2971,(R u65 Z127 65)⟩,⟨(R u107 Z551 107),(R u98 Z1739 98),Z3463,(R u107 Z551 107)⟩,⟨(R u80 Z819 80),(R u98 Z2145 98),Z3831,(R u80 Z819 80)⟩,⟨(R u56 Z1198 56),Z2370,Z4056,(R u56 Z1198 56)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1473 u31 31) u61 61),(R u59 (R (R Z3042 u43 43) u51 51) 59),(R u65 Z238 65)⟩,⟨Z621,(R u98 Z1839 98),Z3560,Z621⟩,⟨Z917,Z2236,Z3895,Z917⟩,⟨Z1271,Z2488,Z4132,Z1271⟩⟩,⟨⟨Z328,Z1516,Z3195,Z328⟩,⟨Z663,(R u98 Z1937 98),Z3639,Z663⟩,⟨(R u82 Z1011 82),Z2269,Z3937,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),(R u115 Z2682 115),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1547,Z3325,(R u65 Z446 65)⟩,⟨(R u80 Z751 80),(R (R Z2061 u103 103) u120 120),Z3764,(R u80 Z751 80)⟩,⟨(R u82 Z1109 82),Z2341,(R (R Z3969 u39 39) u103 103),(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1400,(R u59 Z2927 59),(R u65 Z25 65)⟩,⟨Z459,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3339,Z459⟩,⟨(R u80 Z807 80),(R u107 Z2093 107),Z3799,(R u80 Z807 80)⟩,⟨(R u82 Z1120 82),Z2357,Z3980,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z195 1),Z1433,Z2997,(R u1 Z195 1)⟩,⟨(R u107 Z558 107),(R u34 Z1810 34),Z3489,(R u107 Z558 107)⟩,⟨(R u80 Z824 80),(R u98 Z2158 98),Z3854,(R u80 Z824 80)⟩,⟨Z1225,Z2377,Z4069,Z1225⟩⟩,⟨⟨Z276,(R (R Z1496 u95 95) u125 125),(R u59 Z3080 59),Z276⟩,⟨Z634,(R (R Z1874 u33 33) u39 39),Z3596,Z634⟩,⟨(R u115 Z963 115),(R u107 Z2252 107),(R (R Z3906 u39 39) u103 103),(R u115 Z963 115)⟩,⟨(R Z1282 u81 81),(R u119 (R u115 Z2626 115) 119),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z1530,(R (R Z3201 u61 61) u64 64),(R (R Z352 u87 87) u103 103)⟩,⟨Z670,(R u98 Z1950 98),Z3733,Z670⟩,⟨(R u53 Z1032 53),Z2309,Z3945,(R u53 Z1032 53)⟩,⟨(R u59 Z1345 59),(R (R (R u53 Z2724 53) u55 55) u61 61),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1411,Z2958,(R u1 Z99 1)⟩,⟨Z517,(R u80 Z1644 80),Z3399,Z517⟩,⟨(R u80 Z812 80),(R u107 Z2106 107),Z3806,(R u80 Z812 80)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2362,Z4040,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),Z1440,(R Z3013 u114 114),(R u65 Z221 65)⟩,⟨Z575,(R u34 Z1814 34),Z3498,Z575⟩,⟨(R u18 Z890 18),(R u107 Z2205 107),Z3868,(R u18 Z890 18)⟩,⟨(R (R Z1233 u87 87) u120 120),Z2381,(R (R Z4104 u39 39) u103 103),(R (R Z1233 u87 87) u120 120)⟩⟩,⟨⟨Z293,Z1501,Z3112,Z293⟩,⟨Z652,Z1905,Z3617,Z652⟩,⟨(R u18 Z974 18),(R u107 Z2256 107),Z3917,(R u18 Z974 18)⟩,⟨(R u18 Z1297 18),(R u119 (R u115 Z2633 115) 119),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z408 1),Z1536,(R (R Z3225 u125 125) u128 128),(R u1 Z408 1)⟩,⟨(R u80 Z701 80),(R u56 Z2028 56),Z3745,(R u80 Z701 80)⟩,⟨Z1076,(R (R Z2328 u111 111) u125 125),Z3952,Z1076⟩,⟨(R u59 Z1357 59),Z2799,(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1423,(R Z2962 u123 123),(R u65 Z118 65)⟩,⟨(R u107 Z547 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3458,(R u107 Z547 107)⟩,⟨(R u80 Z816 80),(R u34 Z2131 34),Z3827,(R u80 Z816 80)⟩,⟨(R u23 Z1190 23),Z2367,Z4050,(R u23 Z1190 23)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u59 Z3019 59) 63),(R u65 Z232 65)⟩,⟨(R u80 Z598 80),(R u98 Z1829 98),Z3540,(R u80 Z598 80)⟩,⟨(R u82 Z907 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3878,(R u82 Z907 82)⟩,⟨Z1264,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z4113 u39 39) u103 103),Z1264⟩⟩,⟨⟨(R u23 Z308 23),Z1510,(R (R Z3120 u123 123) u128 128),(R u23 Z308 23)⟩,⟨Z658,(R u34 Z1924 34),Z3632,Z658⟩,⟨(R u82 Z1000 82),Z2261,Z3924,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2647,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1541,Z3317,(R u1 Z423 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2055,Z3761,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1095 18),Z2332,Z3964,(R u18 Z1095 18)⟩,⟨Z1375,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1427,(R Z2989 u50 50),(R u65 Z128 65)⟩,⟨(R u107 Z554 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3464,(R u107 Z554 107)⟩,⟨(R u80 Z820 80),(R u98 Z2148 98),Z3832,(R u80 Z820 80)⟩,⟨(R u56 Z1200 56),Z2371,Z4062,(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z239 65),Z1478,Z3071,(R u65 Z239 65)⟩,⟨Z622,(R u98 Z1840 98),Z3589,Z622⟩,⟨(R u23 Z922 23),Z2241,Z3896,(R u23 Z922 23)⟩,⟨Z1273,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z4140,Z1273⟩⟩,⟨⟨Z331,Z1519,Z3197,Z331⟩,⟨Z664,(R u98 Z1942 98),Z3641,Z664⟩,⟨(R u82 Z1012 82),Z2275,Z3938,(R u82 Z1012 82)⟩,⟨(R u82 Z1329 82),(R (R Z2699 u114 114) u120 120),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z447 65),Z1551,Z3327,(R u65 Z447 65)⟩,⟨(R u80 Z752 80),(R (R Z2062 u103 103) u120 120),Z3767,(R u80 Z752 80)⟩,⟨(R u82 Z1113 82),Z2343,Z3971,(R u82 Z1113 82)⟩,⟨(R Z1391 u123 123),Z2912,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1401,Z2946,(R u65 Z28 65)⟩,⟨(R Z509 u66 66),(R (R (R Z1630 u16 16) u31 31) u64 64),Z3341,(R Z509 u66 66)⟩,⟨(R u80 Z809 80),Z2096,Z3800,(R u80 Z809 80)⟩,⟨(R u82 Z1121 82),Z2358,Z4034,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1436,Z2998,(R u1 Z200 1)⟩,⟨Z559,(R u34 Z1811 34),Z3493,Z559⟩,⟨(R u80 Z825 80),(R u98 Z2160 98),Z3860,(R u80 Z825 80)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2378,Z4070,(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨Z281,(R (R Z1497 u95 95) u125 125),(R u59 Z3081 59),Z281⟩,⟨Z645,Z1887,Z3613,Z645⟩,⟨(R (R Z964 u81 81) u87 87),(R u107 Z2253 107),Z3908,(R (R Z964 u81 81) u87 87)⟩,⟨(R Z1285 u81 81),(R u119 (R u115 Z2627 115) 119),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z353,Z1533,Z3220,Z353⟩,⟨Z671,Z1955,Z3735,Z671⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z2323 u111 111) u125 125),Z3946,(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u59 Z1350 59),(R (R (R u53 Z2726 53) u55 55) u61 61),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1412,(R (R Z2959 u123 123) u125 125),(R u1 Z100 1)⟩,⟨Z518,(R u80 Z1649 80),Z3437,Z518⟩,⟨(R u80 Z813 80),Z2109,Z3809,(R u80 Z813 80)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2363,Z4047,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z225 65),Z1441,(R Z3015 u114 114),(R u65 Z225 65)⟩,⟨(R Z588 u16 16),(R u98 Z1826 98),Z3505,(R Z588 u16 16)⟩,⟨(R u18 Z891 18),(R u107 Z2211 107),Z3873,(R u18 Z891 18)⟩,⟨Z1235,Z2435,(R (R Z4105 u39 39) u103 103),Z1235⟩⟩,⟨⟨(R Z294 u66 66),Z1502,Z3117,(R Z294 u66 66)⟩,⟨Z654,(R u34 Z1916 34),Z3618,Z654⟩,⟨(R u18 Z985 18),(R u107 Z2257 107),Z3918,(R u18 Z985 18)⟩,⟨(R u18 Z1299 18),(R u115 Z2636 115),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1538,(R (R Z3226 u125 125) u128 128),(R u1 Z411 1)⟩,⟨(R u80 Z713 80),(R u56 Z2030 56),Z3756,(R u80 Z713 80)⟩,⟨(R u18 Z1081 18),Z2329,Z3958,(R u18 Z1081 18)⟩,⟨(R u59 Z1361 59),(R (R (R Z2800 u114 114) u117 117) u120 120),(R u59 Z1361 59),(R u59 Z1361 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1424,(R (R Z2964 u123 123) u125 125),(R u65 Z125 65)⟩,⟨(R u107 Z548 107),(R u98 Z1735 98),Z3460,(R u107 Z548 107)⟩,⟨(R u80 Z817 80),(R u34 Z2135 34),Z3829,(R u80 Z817 80)⟩,⟨(R u56 (R u23 Z1191 23) 56),Z2368,(R (R Z4053 u39 39) u103 103),(R u56 (R u23 Z1191 23) 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u59 Z3025 59) 63),(R u65 Z233 65)⟩,⟨(R u80 Z604 80),(R u98 Z1836 98),Z3543,(R u80 Z604 80)⟩,⟨(R u82 Z910 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3879,(R u82 Z910 82)⟩,⟨Z1265,(R u80 Z2474 80),Z4124,Z1265⟩⟩,⟨⟨(R u23 Z314 23),Z1513,(R Z3121 u123 123),(R u23 Z314 23)⟩,⟨Z659,(R u98 Z1932 98),Z3633,Z659⟩,⟨(R u82 Z1007 82),Z2265,(R (R Z3928 u39 39) u103 103),(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),(R (R Z2671 u50 50) u51 51),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1545,Z3318,(R u1 Z426 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z2058 u103 103) u120 120),Z3762,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2333,Z3965,(R u82 Z1103 82)⟩,⟨Z1381,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1428,Z2992,(R u65 Z129 65)⟩,⟨Z555,(R u115 (R u107 Z1780 107) 115),Z3465,Z555⟩,⟨(R u80 Z821 80),(R u98 Z2151 98),Z3847,(R u80 Z821 80)⟩,⟨(R u56 Z1201 56),Z2374,Z4063,(R u56 Z1201 56)⟩⟩,⟨⟨Z244,Z1479,(R u59 Z3074 59),Z244⟩,⟨Z628,(R u98 Z1841 98),Z3591,Z628⟩,⟨(R (R Z941 u17 17) u51 51),Z2242,Z3897,(R (R Z941 u17 17) u51 51)⟩,⟨Z1274,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4165,Z1274⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1527,(R (R Z3198 u61 61) u64 64),(R (R Z349 u87 87) u103 103)⟩,⟨Z665,(R u98 Z1943 98),Z3661,Z665⟩,⟨Z1023,Z2276,Z3939,Z1023⟩,⟨(R u82 Z1332 82),(R u53 Z2710 53),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1552,Z3328,(R u65 Z449 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2064,Z3773,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2345,Z3972,(R u82 Z1114 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u59 Z2914 59),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
