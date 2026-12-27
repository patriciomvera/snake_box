import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2360860 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469720092) (lf 90119) (lf 90119)) (lf 35736342732817) (lf 127008023044231) (lf 16175177933)) (node (node (lf 918828891648401546) (lf 12214288438) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825541129) (lf 15101206729) (lf 3260675)) (node (node (lf 10182981059645284720658) (lf 131956428636256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62126769446929) (lf 66526963769431) (lf 3178821)) (node (lf 7969822190145161560200) (lf 66524816023593) (lf 123709622460577) (lf 3309941))) (node (node (node (lf 4764917767) (lf 10603937822) (lf 4764917767) (lf 4764917767)) (lf 123705863905425) (lf 15638077641) (lf 13577312604388730732592)) (node (node (lf 96217938911371) (lf 737338) (lf 96217938911371) (lf 96217938911371)) (lf 11745468587) (lf 63228026216531) (lf 3424537)) (node (node (lf 47830836387863) (lf 15436054630) (lf 47830836387863) (lf 47830836387863)) (lf 63225878437907) (lf 136904298930391) (lf 3162451)) (node (lf 87421711769747) (lf 1414163272303001626) (lf 2007269) (lf 3539325))) (node (node (node (lf 92919001325703) (lf 1335360) (lf 92919001325703) (lf 92919001325703)) (lf 1384611) (lf 7315529805) (lf 2007157)) (node (node (lf 97317584773263) (lf 16107044928) (lf 97317584773263) (lf 97317584773263)) (lf 11879686285) (lf 6241820693) (lf 3260709)) (node (lf 118208171548823) (lf 16443154611) (lf 51133398278171) (lf 3440993)) (node (lf 8117288054694580748428) (lf 12684984476) (lf 127558852821158) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 1015843) (lf 10403029131) (lf 10403029131)) (lf 100617059377319) (lf 14027382927) (lf 1693419988130267192)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 97318524477583) (lf 1540278906820018198) (lf 3506487)) (node (lf 48932092846101) (lf 101167352135846) (lf 68725987057741) (lf 3178861)) (node (lf 87971601760398) (lf 1745101) (lf 9150634525732254580904) (lf 10201374744)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 5973286983) (lf 1080994217999302828)) (node (node (lf 17043571204103) (lf 12214550582) (lf 17043571204103) (lf 17043571204103)) (lf 11342766217) (lf 15101206673) (lf 3449251)) (node (node (lf 117108257235091) (lf 15436914790) (lf 117108257235091) (lf 117108257235091)) (lf 97318524493969) (lf 66526426882073) (lf 3293509)) (node (lf 32437539397651) (lf 101717107974297) (lf 123709823778976) (lf 3408249))) (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 1008894837687255184) (lf 15638012041) (lf 132506789224625)) (node (node (lf 10671480967) (lf 15435874362) (lf 10671480967) (lf 10671480967)) (lf 3288703019) (lf 118211795902611) (lf 3375389)) (node (node (lf 47830836371475) (lf 16643981426) (lf 47830836371475) (lf 47830836371475)) (lf 819754100241744018) (lf 136903762043033) (lf 3490135)) (node (lf 85772310036618) (lf 35738222026805) (lf 57731273482279) (lf 86871082516496))) (node (node (node (lf 756688309946753158) (lf 737315) (lf 756688309946753158) (lf 756688309946753158)) (lf 1482921) (lf 14027432139) (lf 68727329415253)) (node (node (lf 114910844559497) (lf 14362001475) (lf 114910844559497) (lf 114910844559497)) (lf 15906218125) (lf 14295916693) (lf 3244331)) (node (lf 100615985488019) (lf 12685058197) (lf 1558296054712582170) (lf 3539297)) (node (lf 8117414157133615890572) (lf 1441187618913452064) (lf 1908841) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 11677466670) (lf 13624270987) (lf 13624270987)) (lf 100617059360903) (lf 13960265870) (lf 136905574121688)) (node (node (lf 5570453523) (lf 14362312790) (lf 5570453523) (lf 5570453523)) (lf 96768768655502) (lf 118211661586583) (lf 3391803)) (node (lf 101715094462613) (lf 100617260679318) (lf 123709890928797) (lf 3162479)) (node (lf 18144022470673) (lf 1630279) (lf 1941707) (lf 10201481240)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 88521357631633) (lf 7047159881) (lf 201218144911406)) (node (node (lf 96216999387275) (lf 126456051843126) (lf 96216999387275) (lf 96216999387275)) (lf 15637815465) (lf 132505178579089) (lf 3383707)) (node (node (lf 117108525703317) (lf 1876082) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 66526963769417) (lf 3342663)) (node (lf 32437673615379) (lf 136901614297241) (lf 126459139874978) (lf 3539321))) (node (node (node (lf 11208417415) (lf 10604216350) (lf 11208417415) (lf 11208417415)) (lf 811043) (lf 1679563) (lf 132506990543024)) (node (node (lf 1187857) (lf 1015866) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 14363025554) (lf 3359007)) (node (lf 47832447049751) (lf 7852171315) (lf 136904298930377) (lf 3440987)) (node (lf 51131384569877) (lf 68723570860085) (lf 6913024039) (lf 9664151568))) (node (node (node (lf 2885787659) (lf 15435874339) (lf 2885787659) (lf 2885787659)) (lf 1876149) (lf 14832771277) (lf 112434528969722038816768052)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719403) (lf 16443482325) (lf 3162419)) (node (lf 118208171532423) (lf 31339772796951) (lf 53332555817037) (lf 3260771)) (node (lf 1288047087694561294) (lf 614467) (lf 136905372803303) (lf 95667712540696))) (node (node (node (lf 7453250302387237781643) (lf 123156980039726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6715398561535624495238) (lf 53331750395921) (lf 1711436585663037532)) (node (node (lf 10403111059) (lf 15435874394) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 972895731106496662) (lf 3350935)) (node (lf 101715631349897) (lf 35737953558569) (lf 1843297) (lf 3342703)) (node (lf 35736342749209) (lf 14430052551) (lf 1859755) (lf 10469269532)))) (node (node (node (node (lf 1543577607) (lf 10603675678) (lf 1543577607) (lf 1543577607)) (lf 123705863954577) (lf 14564270279) (lf 7584194609)) (node (node (lf 9731956871) (lf 12214829110) (lf 9731956871) (lf 9731956871)) (lf 8560118009301034123400) (lf 132506252353681) (lf 3178773)) (node (node (lf 17044108140563) (lf 1876092) (lf 17044108140563) (lf 17044108140563)) (lf 1466419) (lf 123709622509781) (lf 3244363)) (node (lf 50031738740763) (lf 1116994424628740264) (lf 958565) (lf 3391869))) (node (node (node (lf 40133315338247) (lf 12215148598) (lf 40133315338247) (lf 40133315338247)) (lf 1859747) (lf 5436448843) (lf 1666395641519816786)) (node (node (lf 82209907429036952849072136) (lf 15033172032) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315234829) (lf 6241853525) (lf 3522847)) (node (lf 100615582834835) (lf 7852236853) (lf 9150593986187843240136) (lf 3244381)) (node (lf 86322065875085) (lf 68723839311917) (lf 128108608643239) (lf 9664413712))) (node (node (node (lf 2885902347) (lf 933923) (lf 2885902347) (lf 2885902347)) (lf 56628540153895) (lf 15906480269) (lf 134705476960436)) (node (node (lf 1204243) (lf 14362034262) (lf 1204243) (lf 1204243)) (lf 3154468879) (lf 48934106587159) (lf 3326259)) (node (lf 7895918115861830975622) (lf 1396146124410372118) (lf 68725718605901) (lf 3178857)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 136904835915945) (lf 10201096216))) (node (node (node (lf 112709673787531) (lf 131953073193006) (lf 112709673787531) (lf 112709673787531)) (lf 3288670247) (lf 12396716465226405969936) (lf 3162371)) (node (node (lf 14161240211) (lf 1015898) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 53332287348821) (lf 3473729)) (node (lf 7969714099905612644488) (lf 66524279136281) (lf 1585320401323098144) (lf 3391859)) (node (lf 53330676293663) (lf 118210990497927) (lf 1941613) (lf 10469457948))))) (node (node (node (node (node (lf 155659) (lf 123155772080156) (lf 155659) (lf 155659)) (lf 53328528777233) (lf 1035945575462789254) (lf 16175177901)) (node (node (lf 918828892453707914) (lf 12214337590) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046897705) (lf 16174948553) (lf 3293443)) (node (node (lf 10182981059645553156114) (lf 15033319520) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 91882494582086001678942224) (lf 53332287348761) (lf 3195205)) (node (lf 1269787) (lf 66524816023577) (lf 123709823844560) (lf 3342709))) (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (lf 725166411895472272) (lf 14027399305) (lf 132507057856721)) (node (node (lf 10671480971) (lf 15033172026) (lf 10671480971) (lf 10671480971)) (lf 11745452171) (lf 63227757748243) (lf 3490073)) (node (node (lf 47830433718279) (lf 16107061360) (lf 47830433718279) (lf 47830433718279)) (lf 92484965266054652776169490) (lf 123709622509721) (lf 3359063)) (node (lf 87421711769739) (lf 1414163272302936090) (lf 1892455) (lf 3383707))) (node (node (node (lf 110511187370119) (lf 1335363) (lf 110511187370119) (lf 110511187370119)) (lf 1417379) (lf 5436448781) (lf 68727597867123)) (node (node (lf 114908697043081) (lf 933952) (lf 114908697043081) (lf 114908697043081)) (lf 15906250925) (lf 14564368595) (lf 3309861)) (node (lf 100615582834823) (lf 12685090997) (lf 1558296054712647754) (lf 3473761)) (node (lf 8117414157133615939732) (lf 35738222010417) (lf 1044962122311188646) (lf 9664610320))) (node (node (node (lf 13624254603) (lf 1335420) (lf 13624254603) (lf 13624254603)) (lf 127005338443943) (lf 13960298694) (lf 1693419988130136120)) (node (node (lf 3422740499) (lf 131955757547606) (lf 3422740499) (lf 3422740499)) (lf 96768768688294) (lf 119311441748167) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 101167352135830) (lf 68725987057693) (lf 3244397)) (node (lf 87421510402190) (lf 1876173) (lf 9150666052578913616040) (lf 15369175064)))) (node (node (node (node (lf 1335431) (lf 10469916700) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 7047028807) (lf 925799)) (node (node (lf 25840603766799) (lf 123157516910646) (lf 25840603766799) (lf 25840603766799)) (lf 15637749927) (lf 16174948497) (lf 3482023)) (node (node (lf 99516339626131) (lf 16107044965) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 66526963769429) (lf 3342661)) (node (lf 32437539397643) (lf 136901614297269) (lf 123709555343520) (lf 3424633))) (node (node (node (lf 10134610055) (lf 131951999451166) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 8560262142083443769480) (lf 132506990739664)) (node (node (lf 11745222791) (lf 16107044922) (lf 11745222791) (lf 11745222791)) (lf 4094009387) (lf 14363033811) (lf 3391773)) (node (node (lf 47832446984211) (lf 1015922) (lf 47832446984211) (lf 47832446984211)) (lf 98968060313746) (lf 136904298930389) (lf 3539287)) (node (lf 86871821664394) (lf 35738222026797) (lf 7047274567) (lf 10939924496))) (node (node (node (lf 900812294115631238) (lf 1335386) (lf 900812294115631238) (lf 900812294115631238)) (lf 1876137) (lf 14832738507) (lf 68727329415221)) (node (node (lf 114910844690577) (lf 737347) (lf 114910844690577) (lf 114910844690577)) (lf 8707709976289488486540) (lf 14832836821) (lf 3309867)) (node (lf 118208171532435) (lf 16443220149) (lf 1558295504352788506) (lf 3162467)) (node (lf 1302559) (lf 1441187618913386528) (lf 66527500755017) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 11677491246) (lf 11476885643) (lf 11476885643)) (lf 127005875364007) (lf 13557612686) (lf 136905574121656)) (node (node (lf 10134659219) (lf 15033172058) (lf 10134659219) (lf 10134659219)) (lf 96218677297294) (lf 118761685926086) (lf 3440955)) (node (lf 101715631349911) (lf 1515577) (lf 123709890863261) (lf 3211631)) (node (lf 35736342749213) (lf 56630687899719) (lf 1941675) (lf 136349643374616)))) (node (node (node (node (lf 89070240874630) (lf 10940039198) (lf 89070240874630) (lf 89070240874630)) (lf 123705863954589) (lf 7047028745) (lf 1974385)) (node (node (lf 9731956875) (lf 131953610063926) (lf 9731956875) (lf 9731956875)) (lf 12416524425) (lf 132506252353737) (lf 3211529)) (node (node (lf 954862087250813074) (lf 16643981413) (lf 954862087250813074) (lf 954862087250813074)) (lf 797232803100295312) (lf 53332287234073) (lf 3457353)) (node (lf 50029859659795) (lf 136901614280857) (lf 827491) (lf 3187075))) (node (node (node (lf 13355901063) (lf 11677319203) (lf 13355901063) (lf 13355901063)) (lf 1368227) (lf 13758980235) (lf 132506722107568)) (node (node (lf 26939175854093) (lf 548928) (lf 26939175854093) (lf 26939175854093)) (lf 3288702989) (lf 1744981) (lf 3408159)) (node (lf 47832446984199) (lf 3825639445) (lf 123709622395033) (lf 3473755)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 6912794663) (lf 9664200720))) (node (node (node (lf 5033271307) (lf 15436374118) (lf 5033271307) (lf 5033271307)) (lf 1026919682631073954) (lf 15906513101) (lf 112434676543674628493180980)) (node (node (lf 7674638256168252850316) (lf 933955) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189316623) (lf 14832803989) (lf 3227955)) (node (lf 118209782210711) (lf 1396146674501828646) (lf 68725987057755) (lf 3309923)) (node (lf 1288046537603203086) (lf 680003) (lf 132506789404873) (lf 100065759117336))) (node (node (node (lf 15944059559947) (lf 11677769774) (lf 15944059559947) (lf 15944059559947)) (lf 8486285992611741450374) (lf 62128917192777) (lf 1711436585663037500)) (node (node (lf 12013723795) (lf 16107044954) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 118761685827734) (lf 3375425)) (node (lf 119309428072601) (lf 35737953558553) (lf 53332555800657) (lf 3457393)) (node (lf 53328528793625) (lf 15503794375) (lf 15235375275) (lf 10940022812)))) (node (node (node (node (lf 1543626759) (lf 10603724830) (lf 1543626759) (lf 1543626759)) (lf 88521223381137) (lf 15638012103) (lf 7584161873)) (node (node (lf 96217938927759) (lf 524346) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 8855446076609772716176) (lf 3277077)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 63225878454323) (lf 136903762043093) (lf 3342667)) (node (lf 50031738707987) (lf 1116994424494424216) (lf 1876195) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 475171) (lf 22541666230281) (lf 22541666230281)) (lf 368681) (lf 6241755211) (lf 1666395641519816754)) (node (node (lf 79724190736521) (lf 827456) (lf 79724190736521) (lf 79724190736521)) (lf 11879686315) (lf 7852466261) (lf 3178789)) (node (lf 118207768879251) (lf 12416622771) (lf 8265118743802991411352) (lf 3318163)) (node (lf 121506572230805) (lf 68723839311901) (lf 128108608413863) (lf 123154966773776))) (node (node (node (lf 5033385995) (lf 1335410) (lf 5033385995) (lf 5033385995)) (lf 30239724199943) (lf 8707854109071898132620) (lf 2039929)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 3154436111) (lf 1540279456911474758) (lf 3359031)) (node (lf 1253401) (lf 101717107957911) (lf 51133398229021) (lf 3211625)) (node (lf 720663361889681550) (lf 1679561) (lf 136905372803273) (lf 117657945423896))) (node (node (node (lf 112710479093899) (lf 11677876270) (lf 112710479093899) (lf 112710479093899)) (lf 3825606697) (lf 15101206733) (lf 3187075)) (node (node (lf 14161436819) (lf 15033213024) (lf 14161436819) (lf 14161436819)) (lf 62126769446957) (lf 66526426882133) (lf 3506497)) (node (lf 7969822190145161576596) (lf 35737953542169) (lf 1585320401323032608) (lf 3424627)) (node (lf 18143888220177) (lf 15503909063) (lf 68727060930637) (lf 10469507100))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369207836) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293661) (lf 1646665) (lf 15906480301)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 11879653543) (lf 14027399313) (lf 3326211)) (node (node (lf 86321931657363) (lf 136354475212896) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 66526426882121) (lf 3227973)) (node (lf 32437673631771) (lf 94298575369917379513745432) (lf 1013430876934635680) (lf 3252619))) (node (node (node (lf 9597689991) (lf 10604027934) (lf 9597689991) (lf 9597689991)) (lf 1008894837821505680) (lf 15638143177) (lf 132507057856689)) (node (node (lf 11745222795) (lf 827450) (lf 11745222795) (lf 11745222795)) (lf 783720904639398026) (lf 63228026183699) (lf 3522841)) (node (node (lf 47832447000599) (lf 136355548954736) (lf 47832447000599) (lf 47832447000599)) (lf 92487031301390908245950482) (lf 136903762043081) (lf 3408215)) (node (lf 86871888846994) (lf 1414162721943142426) (lf 7047274595) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 14362001443) (lf 92919001391241) (lf 92919001391241)) (lf 1482915) (lf 7315628109) (lf 66528306159701)) (node (node (lf 114910844559501) (lf 16643981376) (lf 114910844559501) (lf 114910844559501)) (lf 12684992653) (lf 14832804051) (lf 3326245)) (node (lf 118207768879239) (lf 12416622741) (lf 12765561280206010400794) (lf 3490145)) (node (lf 8117414157133615939724) (lf 35738221944865) (lf 127558852591782) (lf 136349106503696))) (node (node (node (lf 10403045515) (lf 100067235512366) (lf 10403045515) (lf 10403045515)) (lf 100616656707719) (lf 114362766901390) (lf 1693419987324829752)) (node (node (lf 5570224147) (lf 14362230870) (lf 5570224147) (lf 5570224147)) (lf 792729753094504590) (lf 119311441748119) (lf 3211577)) (node (lf 84628054252200188107210760) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3309933)) (node (lf 1318945) (lf 1876181) (lf 1941731) (lf 126454038577176)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 53330676293649) (lf 5973352521) (lf 925743)) (node (node (lf 9961448974183116652550) (lf 12214640694) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12416589993) (lf 132506252353741) (lf 3514795)) (node (node (lf 117108525670547) (lf 16108003440) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849681) (lf 53332287332377) (lf 3162439)) (node (lf 50029725442059) (lf 101717107875993) (lf 1859683) (lf 3449251))) (node (node (node (lf 11208351879) (lf 10604134430) (lf 11208351879) (lf 11208351879)) (lf 352291) (lf 1663051) (lf 132506990739632)) (node (node (lf 11745353871) (lf 933946) (lf 11745353871) (lf 11745353871)) (lf 3020251149) (lf 117661972979858) (lf 3490077)) (node (node (lf 30238650327047) (lf 16644014200) (lf 30238650327047) (lf 30238650327047)) (lf 1482805) (lf 123709622493337) (lf 3359067)) (node (lf 1286173) (lf 35738222026781) (lf 7047274535) (lf 95667175669776))) (node (node (node (lf 900812294652502150) (lf 15033172003) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482925) (lf 15906480331) (lf 68727597867093)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433647) (lf 16443449557) (lf 3326251)) (node (lf 118209782145171) (lf 16443154581) (lf 1810525) (lf 3195235)) (node (lf 1288047087694594070) (lf 1441187618644951072) (lf 66527500754985) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 117659421818926) (lf 13624369291) (lf 13624369291)) (lf 127005338427527) (lf 1712209) (lf 136905573990584)) (node (node (lf 10403094675) (lf 827482) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 972895731106496662) (lf 3506491)) (node (lf 119307280507017) (lf 35737953558581) (lf 123160135106764) (lf 3244399)) (node (lf 53328528793629) (lf 56630687883271) (lf 15906463915) (lf 10201563160)))) (node (node (node (node (lf 1105927) (lf 95668115193886) (lf 1105927) (lf 1105927)) (lf 88521357598865) (lf 99135754527527676485877768) (lf 7584194665)) (node (node (lf 87420906365063) (lf 12214747190) (lf 87420906365063) (lf 87420906365063)) (lf 15637881001) (lf 123709085524113) (lf 3244303)) (node (node (lf 954862087519248530) (lf 16644874360) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080961229026328744) (lf 66526963769369) (lf 3162443)) (node (lf 32437673615371) (lf 136901614182553) (lf 860261) (lf 3219847))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (lf 1400995) (lf 1663115) (lf 64329148424243)) (node (node (lf 44533509398541) (lf 14362001472) (lf 44533509398541) (lf 44533509398541)) (lf 7315267629) (lf 5973385299) (lf 3440927)) (node (lf 84023517546404981246148614) (lf 7852204085) (lf 136904298930329) (lf 3490139)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 13208337187768711561254) (lf 9664225296))) (node (node (node (lf 2885804043) (lf 16107044899) (lf 2885804043) (lf 2885804043)) (lf 1368103) (lf 15906611405) (lf 112434676557187076642734132)) (node (node (lf 7674638256168252850312) (lf 16643981379) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719399) (lf 16443416725) (lf 3277107)) (node (lf 118209782145159) (lf 1396146674501828630) (lf 53332555816989) (lf 3342691)) (node (lf 88521357582479) (lf 811075) (lf 132506789404841) (lf 10201022488))) (node (node (node (lf 42333143965709) (lf 15369355310) (lf 42333143965709) (lf 42333143965709)) (lf 8486322021408760414342) (lf 53331750363153) (lf 1711436585662906428)) (node (node (lf 14161207443) (lf 933978) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 118211594469526) (lf 3408193)) (node (lf 119309428007049) (lf 66524816023607) (lf 53332287299617) (lf 3482023)) (node (lf 35736342749201) (lf 13490512007) (lf 1663147) (lf 95667980976156)))) (node (node (node (node (lf 2617368583) (lf 10603749406) (lf 2617368583) (lf 2617368583)) (lf 123705863938201) (lf 13490512009) (lf 7584161841)) (node (node (lf 10671497359) (lf 548922) (lf 10671497359) (lf 10671497359)) (lf 32438747504683) (lf 1728595) (lf 3326229)) (node (node (lf 17044108140551) (lf 15435972710) (lf 17044108140551) (lf 17044108140551)) (lf 63225878470707) (lf 119311441764505) (lf 3211601)) (node (lf 50031738707979) (lf 33539064487963) (lf 1908965) (lf 3441021))) (node (node (node (lf 9740205152083120300038) (lf 1335354) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 434217) (lf 7315497035) (lf 1666395641519685682)) (node (node (lf 88520417992841) (lf 1876032) (lf 88520417992841) (lf 88520417992841)) (lf 11611234445) (lf 5973385237) (lf 3195173)) (node (lf 87421443301511) (lf 12685058227) (lf 9150562459341049888920) (lf 3375457)) (node (lf 121506572181645) (lf 12685050028) (lf 127008828350631) (lf 15369109520))) (node (node (node (lf 5033517067) (lf 16643981347) (lf 5033517067) (lf 5033517067)) (lf 56628540137479) (lf 14027415751) (lf 66528305946681)) (node (node (lf 1812111379) (lf 14362124374) (lf 1812111379) (lf 1812111379)) (lf 97318524510375) (lf 1540279456911474710) (lf 3408183)) (node (lf 48929945346069) (lf 101717107859607) (lf 68725718605853) (lf 3309929)) (node (lf 87971601793174) (lf 1745097) (lf 136905372803241) (lf 10201284632))) (node (node (node (lf 95118293082253) (lf 136351119769646) (lf 95118293082253) (lf 95118293082253)) (lf 3288670217) (lf 16174948557) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 15369764960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 48934106603545) (lf 3522881)) (node (lf 7969822186296669536392) (lf 66524816023605) (lf 1585320401054597152) (lf 3506547)) (node (lf 35736342732825) (lf 14430036103) (lf 68726792233005) (lf 10469531676))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 35736342700049) (lf 5436416071) (lf 132507057627309)) (node (node (lf 17043571204107) (lf 117659958689846) (lf 17043571204107) (lf 17043571204107)) (lf 12416524455) (lf 16175079633) (lf 3350935)) (node (node (lf 99516071190675) (lf 15033401440) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 48934106505241) (lf 3260741)) (node (lf 50029859676187) (lf 94300641405253634983526424) (lf 123709823844512) (lf 3375481))) (node (node (node (lf 11208302727) (lf 15369224222) (lf 11208302727) (lf 11208302727)) (lf 1008894837821472912) (lf 14564270217) (lf 132507057660081)) (node (node (lf 96217938911367) (lf 1876026) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 102157552558725185994768402) (lf 3244315)) (node (node (lf 30238650327059) (lf 16107143280) (lf 30238650327059) (lf 30238650327059)) (lf 100617462112403) (lf 119311441666201) (lf 3424599)) (node (lf 86871888846986) (lf 1548349) (lf 57731273482311) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 14362632278) (lf 110511187435657) (lf 110511187435657)) (lf 1417385) (lf 7315496973) (lf 66528306159669)) (node (node (lf 114909770817673) (lf 1015872) (lf 114909770817673) (lf 114909770817673)) (lf 15906349229) (lf 16443416787) (lf 3309863)) (node (lf 118209782161559) (lf 16443187381) (lf 1558296054712647706) (lf 3514795)) (node (lf 8117414155484147122316) (lf 1441187618913452080) (lf 127008761233574) (lf 9664692240))) (node (node (node (lf 11476787339) (lf 11677417518) (lf 11476787339) (lf 11476787339)) (lf 127005875314855) (lf 13960298638) (lf 136904835801273)) (node (node (lf 3422773267) (lf 136353804124246) (lf 3422773267) (lf 3422773267)) (lf 96768768688270) (lf 119311441649815) (lf 3359035)) (node (lf 84628054252200188107194376) (lf 101167352037526) (lf 105181121531399715324264476) (lf 3342701)) (node (lf 18144022470681) (lf 125358554317000) (lf 15906660555) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 10469998620) (lf 1335435) (lf 1335435)) (lf 88521357631641) (lf 7047094345) (lf 843823)) (node (node (lf 87420906365067) (lf 15369420854) (lf 87420906365067) (lf 87420906365067)) (lf 11879653513) (lf 123709085556881) (lf 3547567)) (node (node (lf 99516339658901) (lf 933989) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 66526426865689) (lf 3211591)) (node (lf 50031738724379) (lf 136901614297257) (lf 13060754226330580041762) (lf 3506553))) (node (node (node (lf 13355835527) (lf 136350046027806) (lf 13355835527) (lf 13355835527)) (lf 417827) (lf 1486229663507824650) (lf 1085497268139327664)) (node (node (lf 6420178585566483398790) (lf 16643981370) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315234859) (lf 14228807826) (lf 3522845)) (node (lf 47830836371463) (lf 3825639475) (lf 136903762026649) (lf 3391835)) (node (lf 51129237069845) (lf 68723839311931) (lf 6913024071) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (lf 1876141) (lf 13758980237) (lf 68727597867061)) (node (node (lf 7674566190327676371080) (lf 15435874371) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189349415) (lf 14564368533) (lf 3211569)) (node (lf 100615985488007) (lf 1499191) (lf 53332555817045) (lf 3228003)) (node (lf 1288047087694594062) (lf 581699) (lf 108807456308923179341512744) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 11677679662) (lf 13624500363) (lf 13624500363)) (lf 127005875298439) (lf 62128917192781) (lf 136904768684216)) (node (node (lf 12013707411) (lf 1876058) (lf 12013707411) (lf 12013707411)) (lf 35737416622125) (lf 118761685926038) (lf 3522875)) (node (lf 119307280490633) (lf 66524279136309) (lf 121510263619740) (lf 3285391)) (node (lf 18144022437905) (lf 12027736542807803314182) (lf 1859787) (lf 86871887822876)))) (node (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (lf 123705863954585) (lf 14027399367) (lf 7584194641)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 15637749897) (lf 132505178546321) (lf 3522833)) (node (node (lf 1237015) (lf 1015909) (lf 1237015) (lf 1237015)) (lf 1080961228892078224) (lf 66526426767385) (lf 3195211)) (node (lf 50029859659787) (lf 833265998702641304) (lf 893029) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 12214255651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466531) (lf 1679437) (lf 63228563054643)) (node (node (lf 44533509398537) (lf 737344) (lf 44533509398537) (lf 44533509398537)) (lf 7315365933) (lf 7852433491) (lf 3490079)) (node (lf 87421443301523) (lf 4094074901) (lf 136903761928345) (lf 3539291)) (node (lf 121506840682651) (lf 68723839311925) (lf 128108608643271) (lf 117657408552976))) (node (node (node (lf 5033287691) (lf 16107462768) (lf 5033287691) (lf 5033287691)) (lf 30239724216359) (lf 14832738445) (lf 136905641074869)) (node (node (lf 7674638256168252833928) (lf 1015875) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 1761367) (lf 3309875)) (node (lf 6715326495144419672198) (lf 1396146674501730326) (lf 68725718605909) (lf 3359079)) (node (lf 87421577519247) (lf 630857) (lf 136904835915977) (lf 10201071640))) (node (node (node (lf 86321394720907) (lf 126455514972206) (lf 86321394720907) (lf 86321394720907)) (lf 1384489) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 12013756563) (lf 16643981402) (lf 12013756563) (lf 12013756563)) (lf 62125695688721) (lf 1777753) (lf 3440961)) (node (lf 6789122479188201341064) (lf 66524279136297) (lf 1585320401323098192) (lf 3359091)) (node (lf 53328528793617) (lf 127008023060679) (lf 129757540335786) (lf 100066027552796)))) (node (node (node (node (lf 2617434119) (lf 117658348077086) (lf 2617434119) (lf 2617434119)) (lf 123705863938193) (lf 14564335817) (lf 7583965233)) (node (node (lf 11745239183) (lf 14362001466) (lf 11745239183) (lf 11745239183)) (lf 10994466657705893576714) (lf 63228026200147) (lf 3211543)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 63225610002451) (lf 123709622509769) (lf 3244369)) (node (lf 85231410240267290920763402) (lf 1414163272303001642) (lf 1941733) (lf 3506557))) (node (node (node (lf 84122371432583) (lf 524323) (lf 84122371432583) (lf 84122371432583)) (lf 10773348927599370633250) (lf 5167996941) (lf 1666395090623021106)) (node (node (lf 114908697059465) (lf 15435874368) (lf 114908697059465) (lf 114908697059465)) (lf 12685025453) (lf 7852499029) (lf 3227941)) (node (lf 100615985504407) (lf 12148170901) (lf 9150593986187708924056) (lf 3408225)) (node (lf 6936696433977169445004) (lf 12685050012) (lf 127558852821190) (lf 126453501706256))) (node (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (lf 88859811084653856798556166) (lf 14027415695) (lf 1693419988130267224)) (node (node (lf 5570207763) (lf 15369683030) (lf 5570207763) (lf 5570207763)) (lf 97318524510351) (lf 1540279456911376406) (lf 3424567)) (node (lf 48932092846103) (lf 828762948696850582) (lf 68725987057749) (lf 3342697)) (node (lf 87971601793166) (lf 1876169) (lf 8855486620552901755048) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 11677958190) (lf 112710479126669) (lf 112710479126669)) (lf 7046832169) (lf 14027432081) (lf 3227907)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 53332287348809) (lf 3547567)) (node (lf 7969822190145161576584) (lf 35737953443865) (lf 123709890961569) (lf 3539315)) (node (lf 53328528777241) (lf 15503777927) (lf 13429734148748914294828) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbde17b830110d1 0xbdc3d682f50f65 0x21dc04f87be85ef 0xf9a497c60b0c1a) (w 0x105c2334931883e 0x183443b493388d6 0x183c43c49359236 0x1d5a49ac9350c16)) (q (w 0x1e8c35847578f46 0x73449cc6f3126f 0x24f628a87e49277 0xf2a49fc7a30de5) (w 0x14543f349419272 0x7324a1c9251202 0x19c05749458332 0x252623f8466928f))) (q (q (w 0x1a3c37e494b813e 0x23fa4a6c3cd0dfb 0x1bea49ec91f127a 0x253e35b83cd0d1a) (w 0x1bdc4a8c78d0f15 0xf344aac66112a7 0x25660cc88a292af 0xf9a4adc60b11fd)) (q (w 0x2ac49a495d8a4e 0x25863c6874092bf 0x198c2be89638f16 0x259e0fc857c92cb) (w 0x22a24b4c60b1051 0x1cf24b5c8f10332 0x182c415496d926e 0x25c63d1878692df)))) (q (q (q (w 0x1cf4373c7a30dcd 0x20ac23b87a892e7 0x1c2439d86c292eb 0x25e61ec8977847e) (w 0x21b24adc95b1201 0x182c470497b8c1a 0x25c64b886da92fb 0x178a4bfc36b06c5)) (q (w 0xac23449818516 0x261622489309307 0x12141f3498788d2 0x1a343c7448588fe) (w 0x2494305891e9313 0x1ae634786b89317 0x20224c6c199039e 0x77a4c7c8f30aaa))) (q (q (w 0x4c44a249918342 0x26561d688089327 0x22aa4cbc60b1201 0xd8a4ccc8a90c16) (w 0x182c45f499b822e 0x514279499d9182 0x26860cc81ce933f 0x261c23549a383f2)) (q (w 0x7e40fa87ba930f 0x269e2448468934b 0x1b424d4c21903c1 0xc9435d86d18f26) (w 0x54c0f149ab847e 0x26be1ba8352935b 0x26c620d85bb0bc1 0x18b24d9c3af078d))))) (q (q (q (q (w 0x1324dac63308a6 0x11f41f349b7804e 0x47c0e849b9882e 0xcec19449bb83e6) (w 0x26f637386f28653 0x7e41d783c9073e 0x2706243862a937f 0x1c124c2c4c31309)) (q (w 0x270e1ec87390f0a 0x9ac2e049c58aca 0xf2c49c81d0938f 0x272e299858a9393) (w 0x27363cc879b0e7d 0x7824e7c4870b15 0x5040ee49d18282 0x77a4e9c81510da))) (q (q (w 0x211c00949d5815a 0x2766056886493af 0x5da4edc6910f2d 0x1d1c3a249dd871a) (w 0x15ec4f0c6fb13bf 0x2796249858a93c7 0xd5c36fc6890dbd 0x1ac64ed86b093cf)) (q (w 0x1bd24f4c96d0af5 0xf2c4f5c7990f36 0x27be3d1872c93db 0x1a3437649f18e7a) (w 0x1ba63cd86e893e7 0x27cc39a49f58d66 0x212e425801293e7 0xf2a4fbc9ef0f2d)))) (q (q (q (w 0x218c00949f993c6 0x2106420801293f7 0x4a427c84f0025 0x6840d1883d907a) (w 0x1a6c3b786c093fb 0x118a4ffc101047e 0x11ec2c44a0187f6 0x257628e895c9407)) (q (w 0x212a502c9e10795 0x28c4274a078146 0x282e05688709413 0x6960d3800d0349) (w 0x1b6a0d3c47b07cd 0x26243314a0d8f46 0x283e4a986629313 0x1bca508c6fd0795))) (q (q (w 0x28561ab8a13941a 0x1c9a50bc68d0dc1 0x286e35a8a198f1a 0x1e8c3914a1d89be) (w 0x1ad2510c787143f 0x20e40094a238dbe 0x26264c487289073 0x22d4443837511cd)) (q (w 0x289e1358368944b 0x222c4438501112d 0x28ae50f873c9453 0x1ada3ccc79b0f31) (w 0x14a433646b78d1a 0x1c8e49f8722945b 0x222c45c83751209 0x1b943ca86bc945f)))))) (q (q (q (q (q (w 0x1d142bd4a31847e 0x28c0ef468d8d1a 0x28d605682e69467 0x211e46f884704a5) (w 0x94a51bc70107b1 0x173a431c91910c6 0x1b1251cc60d0c1e 0x25da343c23f0d0e)) (q (w 0xbaa362c3d90666 0x2840ef4977814a 0x28f609b81dc9477 0xda251fc0a31081) (w 0x78a520c233046e 0x2b40f14a438142 0x291e37486dc948b 0x1f42524c3590742))) (q (q (w 0x1e6c3974a4b815a 0x151c527c725149b 0x24842e8892694a3 0x2956250854694a7) (w 0x238252bc487124d 0x171252cc8e30ba2 0x19b252dc2630baa 0x112c2c44a5d86d6)) (q (w 0x297e056847b08ce 0x11a42318069015d 0x118c22583e694c3 0x299623d8a638b12) (w 0xbaa533c26b0b89 0xeb44074a6984d6 0xeb44034a6b875e 0xeb44564a6d9152)))) (q (q (q (w 0x12844614a6f9016 0x22c2539c8b714e3 0x21fa53ac7f90776 0x74253bc7f50776) (w 0x28c41c34a79929e 0x20d400943879226 0x290652080129463 0x3b426981bb0229)) (q (w 0x26d618389b48377 0x10c415086050bed 0x29ee25484ee8c0b 0x8cc1394a7d8a3a) (w 0x18b421085e084e7 0xd041954a7f8c62 0x16742d0866a9503 0x107c21286329507))) (q (q (w 0x107c224849a950b 0x1dca543c46908d6 0x140443e468b8d16 0x1574475477390da) (w 0x1822544c803120e 0x126a545c59f08a6 0x11a2546c3dd07c2 0xbcc1e64a8f87fe)) (q (w 0x1dee3c6877a9523 0x1e8c3bb4a938dd6 0x18b254ac6f30f47 0x83c0ee4a978bf2) (w 0x9341cc4a998282 0xa341894a9b848e 0x2a7e4f583c8953b 0x1e6c36e4aa18cea))))) (q (q (q (q (w 0x1dda552c7791547 0xa54215477793b6 0x19d4344879c93b7 0x52c00946898f16) (w 0x11b4234478b82a2 0x2aa63cc8788954f 0x2aae1e489bd0741 0x1435d87930cf1)) (q (w 0x14543314aad847e 0x2ac6321882e955f 0x12a3bcc79b0ef1 0x2ac44184ab3884e) (w 0x19ec33c80049563 0x19ee20b84028cf3 0x1b6e34886db06a9 0x18f255ac03308d1))) (q (q (w 0x19ec2334ab78c86 0x8d4175467b88d6 0xdd43f54ab98466 0x26f41d14abb86e6) (w 0x2afe0658228957b 0x1bba560c48307cd 0x17e433b468f8d1e 0x2b0e32186748ddf)) (q (w 0x1642557c379155d 0x1e5a2c8c2390b36 0x2a40f04ac58dce 0x2b2621a846a958f) (w 0xbaa565c3750799 0xd4a566c2550536 0xdd440d4acf948e 0x2b4e18e863e95a3)))) (q (q (q (w 0x2b561e48a1306a9 0xb9a523ca47073d 0xa141734ad78586 0xa14018827495b3) (w 0xe8256dc2e705d6 0x120c2344add863a 0x2b862e9862a95bf 0x1c82571c5f90c55)) (q (w 0x1c52390c7010f26 0x121c2c147158f26 0x2a40568a3095cb 0x2ba62e485c295cf) (w 0x2bae43c82f30f81 0x2baa576c2cd05ea 0xc641b14aeb85ee 0x2bc61bc88c495df))) (q (q (w 0x13bc1f8851907cd 0xfc42794af389ea 0x11742794af58a3e 0xf9c26184c50b06) (w 0x11aa57bcaf515e6 0xed43fd4af987f6 0xc401a84f495f7 0x2bfe26583e695fb)) (q (w 0x118a580c0ad08cd 0x2a451f4b0387e2 0x2c161268316947f 0x17824c2c98509e5) (w 0x2c1e31586310522 0x2c2628c851f07cd 0x1622585c3fd09e9 0x121c3184b0d8426))))))) (q (q (q (q (q (q (w 0x2c4629883e6961f 0xe6a551caa30e5d 0x2a42354b13848e 0x2c5e26283e6962b) (w 0x19a433783470cb1 0x2c6e28486629633 0xa542ef4b1d8c86 0xbaa58fc6690cda)) (q (w 0x12040d34b218546 0x2c8e056846a834f 0x9ca592c48708c5 0x2c9e1b48363050e) (w 0x19da3e7c7cf0025 0x161a348c6910f2e 0x4a594c4ef098a 0x124c1f342418482))) (q (q (w 0x19a42d08b188927 0x2cb604781de9657 0x2cbe2c584510b0d 0x2cc62c4841f0b0d) (w 0x2cce46c818f0ffd 0x15f2502ca050af1 0x25744cf4b3588ee 0x19a414a866c933f)) (q (w 0x2ce650d84dc966f 0x73259dc96d0af1 0x16f42c84b3d8242 0x2d061938362967f) (w 0x73a5a1c79b0d65 0xebc0fa83a113ea 0x151c5518354968b 0xe8a5a3c4a1063a)))) (q (q (q (w 0x14842774b4993ea 0x2d361dd83c89697 0x1cb2507ca0f0791 0x132348c5430d22) (w 0x18ca5a7c029083a 0x28ac2be4b518ba2 0xebc44c4b5389be 0x1cbe5a1872e96ab)) (q (w 0x2d0e0cc8549128a 0x2d5e299852d07cd 0x2d6617685c90c65 0x2d6e1c183cd0cca) (w 0x124a588c52b1621 0x25b42be448d891a 0x7325aec1cf0927 0x7a43e44b5f830a))) (q (q (w 0x940264b618f4a 0x13d25b1c0d701a6 0x154c2a44b6587f6 0x2b6656c82ea96cf) (w 0x2da6036806508cd 0x2dae2a389f10af1 0x1cd431c87470ef9 0x1a14378871a96db)) (q (w 0x11a25b7c005085e 0x8540f04b71813a 0x15ec1e2867696e7 0x2dd60fc8868878b) (w 0x2dde047821503b1 0x21a250bca170e51 0x7c44344b79841a 0x288e511835496f7))))) (q (q (q (q (w 0x25842bc4b7d839a 0x286c0e847278e4e 0x124c0e6496189ba 0x287650e81cc8927) (w 0x2dfe13385d50b81 0x1f42249c1210925 0x82c4344b8183e6 0x1c2e38583d89707)) (q (w 0x19da5c2c0a303c5 0x82c1e48b8793d6 0x28c2354b89875e 0x2e36236857a9717) (w 0x219a5c7c9cd0ce1 0x21a25c8c869075e 0x1d1c3944b93875e 0x1d2437e8b4c8e53))) (q (q (w 0x1b8e37f86e2972b 0x2e5e275803309dd 0x118a5ccc46d08c5 0x19da5cdc467005e) (w 0x1d163a287470f3e 0x11aa5cec3b50741 0x121c5cd4b9f8066 0x2e8e1fd84ea9743)) (q (w 0x1eb45d2c09d1029 0x118c5cd8402974f 0x2ea627b85789737 0x160a5d5c521163d) (w 0xc41394bad8a42 0x15ea5d7c36106c6 0x4c40e64bb193e2 0x115422985829767)))) (q (q (q (w 0x1d2c3c98700976b 0xa341b3470187b2 0x2ee607a8362976f 0x17642e082870cdd) (w 0x2ef613385c09777 0x171a382c70507b1 0x26042e34bbf87fe 0x174433449818b7e)) (q (w 0x2f0e01684689783 0x20525e2cb93073d 0x1e2c09d8b819702 0x2e6a5e3c8350026) (w 0xf9c0d38bc98862 0x2f3614585de9797 0x15225e7c6410ce1 0x28ac2bb4bd18332))) (q (q (w 0x1c2638483d897a7 0x2e9e0fc820d174d 0x7840d080950025 0x1fd43d681a30f16) (w 0x81410689d3102a 0x135c41a81e503f2 0x1c8639083d88f17 0x1cb239ac7470e69)) (q (w 0x4c41aa472d927e 0x24fe04081c6906b 0xc4a4e9cb071269 0x2e542bc4bd58916) (w 0x2f5e4a983c8972b 0x132c2c54bd98cca 0x17243164bdb8b12 0x2f7e2e4865e97bb)))))) (q (q (q (q (q (w 0x19d25f0c46d0af9 0x17443154be3958a 0x2f9e0f1881497cb 0x26da5f4c383141d) (w 0x8dc19549b78512 0x9c611982708657 0xa9232cc5a10cb1 0x8cc13a42a5846a)) (q (w 0x26c62ce89b084eb 0x178a2efc59d0bbd 0x167c30445e38b3a 0x17862ce85e08c13) (w 0x2a02194c2370651 0x28c5734a81846e 0xa7e116829e95cf 0x194a2e7c5950b9d))) (q (q (w 0xf4421746538b32 0x19562cc8654885f 0xc92328c5990ca1 0x8bc1914325845e) (w 0x17fe2cb85fe8647 0x97a253c3d3094d 0xf3c1f7425f8456 0x8c6118858e87df)) (q (w 0x29f22c7c5951471 0x2845904a398276 0x2ae655c8ada94fb 0xe1a117c22f1355) (w 0xf445b7438790ba 0x29961ed8a649357 0x1256dc1ef1289 0x1a1400246838d06)))) (q (q (q (w 0x19f633e80048d0b 0x1233fc67f0009 0x1aec11f40058d02 0x1aee35e823e8d03) (w 0x8fa35ec6bf047d 0x1b0c11f46bf8d82 0x1b0638183d8847f 0x10521ecc70707b1)) (q (w 0x1db430844158e26 0x1c0e3b586108d87 0x1842383c7710c21 0x1e6c35546118ed2) (w 0x1a863c686a08d57 0x1a8a20ac7750829 0x1d1c35646a38e8e 0x1a5e37f86968d5b))) (q (q (w 0x1aba352c6ff0d49 0x1e4c3a546af8dfe 0x1c363c9870c8dff 0x1d32308c7930c21) (w 0x1e5438b47138f2a 0x19f63ca867c8e2f 0x1b0235dc7950d75 0x1e143a746c18f2a)) (q (w 0x1b4e3c286d28e8f 0x1af233fc7850cfd 0x1e1438246bd8f0a 0x1d2e3b787508e0b) (w 0x1afa002c76f0009 0x1dbc1ec46bf8ede 0x1a0e39d868287b3 0x1a72384c73b0e11))))) (q (q (q (q (w 0x1bc4366469d8de2 0x1b6637886d88d9b 0x4a342c6f10d09 0x91400942338466) (w 0x8e611c8012848b 0x4a11ac2350025 0x90c0094237846e 0x1bc642180128487)) (q (w 0x4a39dc8130025 0x216c009474d90a6 0x1d4642b80128e9f 0x4a3b4c7f30025) (w 0x1eac009476b90be 0x2e00582528027 0x94a007c00f04a5 0xf5411840118022))) (q (q (w 0xa2c4d842318b26 0x164e1f18a6484a7 0x2e723b6c3e908c5 0xd6c194476f831e) (w 0x3c00582368653 0x20540cc8b3c86b7 0x79410e82130fa2 0x1dd61d683c88ee3)) (q (w 0x15ac2a3818f0fe9 0xe0c5a647858a9a 0x1e4e22a86308f1b 0x25e23cac3830799) (w 0x2c9a3cdc5cb0b9a 0x73a3d5c00901ea 0x288426e47f38e5e 0x1b8c1aa48138cc6)))) (q (q (q (w 0x214e397854a9087 0x152242bc3b90d0d 0x15740c7867713ee 0xe0c1e4485b876a) (w 0x12745b2485f875e 0x26c65c383ca92f3 0x44a532c0f50959 0x7040e280eb0692)) (q (w 0x1a143aa411383ba 0x123c10f85888693 0x1ac40e74b218ad6 0x254c33246b18cee) (w 0xbb42e48b6f879a 0x25125cec6310c56 0x28c25f5c3af1282 0x2fb600780110016))) (q (q (w 0x28425f7c0090351 0x17e4318873705da 0xc644bf4bf18a92 0x17e417689b097e7) (w 0x26c62e8862b0c66 0x2fd60a681551461 0x2fde31c87770ce1 0x13725fcc9f70a8d)) (q (w 0x4842a38bfb949e 0x21b25fec4a10a12 0x4944094bff9746 0x300639785469027) (w 0xed40c78bf90ce9 0x300e250886717f3 0x301643d887d0c86 0x132c2a6893517fe)))))))) (q (q (q (q (q (q (q (w 0x21bc2b487f5098a 0x2ffe43a83e710fe 0x119c4a281d51029 0x1e8435c85e910ce) (w 0x162c2fc81e50ce2 0x2bcc2438117160e 0x132c2a68c0510da 0x21bc2b487f5098a)) (q (w 0x21fc43d887d0c86 0x2ffe5ff887507ce 0x1fd42a68c0310d9 0x21f4321886f0ad2) (w 0x21d41f3887f10f6 0x13142658bff1746 0x21a25ffc87507ce 0x1e5c33b8619078e))) (q (q (w 0x151c39b89ef0dfa 0xdac43383b5031e 0x21fc2a688790942 0x7945a64c038fea) (w 0x1bf4243858b10d2 0x219c0c785470e6e 0x12846018c0586d6 0x1fd443f854d10da)) (q (w 0x19b443d886f0ad2 0xf9c26584d117fe 0x18d42a34c0390ea 0x2c7a603c6750ede) (w 0x19d2604c8751746 0x1b9c3cc876f0c6a 0x21a41e486f30dea 0xdac4338c05076a)))) (q (q (q (w 0x3024243858b03ca 0x21fc262854d1806 0x21ec43785690fea 0x132c2688bff0cda) (w 0xf325ffc87507ce 0xe0c09084dd0e46 0x21a43e888150a12 0x87c10e821305ee)) (q (w 0xfa4270472383ca 0xc745be4c0388d6 0x27b64f68674980b 0x3026321855d0776) (w 0x3022605cba31269 0x1e343e84c0d8402 0xbdc3d082210dfa 0x15741dd8c090cea))) (q (q (w 0x1e360f2864310d2 0x1372607c11709e5 0xb41194c11824a 0x266e18c899a9827) (w 0x1eb417b82070799 0x198c3c886fd0912 0x305643483830c86 0x198a409c3791025)) (q (w 0x15741dd86898d12 0x190431c4c178c86 0x1d76384875c9833 0x142409081ef12c1) (w 0x307609084dc9837 0x1d9260fca1f102a 0xadc610c5ff0e12 0x1aec3ad85ce9847))))) (q (q (q (q (w 0xd261a482308eb7 0x136c612c5af0c71 0x30a60348a30984f 0x2fa2615c09503c1) (w 0x7bc59e4c2d8a12 0x30c610b89d0985f 0x30ce3fa878d10fd 0x1c8e43c84a10e46)) (q (w 0x2b943918c0b10d9 0x10f44d547238b0e 0x21c04481191817 0x73c4a2854b0ce6) (w 0x1f4449b89ef0f32 0xf2c10e86f30dea 0x1e340cc83af0fea 0x20cc43f88670c86))) (q (q (w 0x161c40a886903ca 0x160c24482f70f5a 0x30ca61acae510f2 0x2b9443c8c350426) (w 0x21ec43e8723093a 0x1c8e4378bff0b0e 0x21fa5fcc55d17f1 0x21f42438879182a)) (q (w 0x14b43e884f710f6 0x162443a83e70e46 0x84c60f4c1597fe 0x305c33187f50f0e) (w 0x21fc1c184a10c86 0x1f4460a886f10d2 0x13dc28c852d10da 0x21f443a83e70e46)))) (q (q (q (w 0x1274277472390f6 0x307e320866c982b 0x63c6034c3386d6 0xfec6074c078aba) (w 0x1f4440a886d15b6 0x1fd410e82130ee2 0x1b9c4f78799180e 0xf2c37986f5126e)) (q (w 0x24d443482f7075e 0x1eb443c81e50a56 0x2b9443f848910ce 0x2ffc2c1858710f6) (w 0x1c8c43a83e70a56 0x15742a3472390de 0x3ec3d54771830e 0x2ffe3bd87308f57))) (q (q (w 0x13d2607cb6d0a85 0x21d45f64c35805e 0x30de1028a0497db 0x13ba2e7c2830b9d) (w 0x163431f4c398282 0x30f610583c89877 0x1f4261fc7990ce1 0x3d4257478b8f16)) (q (w 0x17fa620c4f309d6 0x310e3388675056e 0x2b8a3b1c7630bfd 0x311632f86710b92) (w 0x18aa3c5c20b0f15 0x13ca623c41b082e 0xf344344c498282 0x31363c588689897)))))) (q (q (q (q (q (w 0x173e32f85cf0cc5 0x18ec31c80e9094d 0x129e22780ce81d3 0x2f1c0a881451701) (w 0x310c1eb85ce9703 0x2f1e4e685788b9f 0x27842bc4c4f8cea 0x1d946214c518792)) (q (w 0x1c840744c538e12 0xa66022829881d3 0x1702390c6c704bd 0x30da62ac5c70836) (w 0x10042794c57875a 0x316e4f481cc98b3 0x162262ec0f706c5 0x14642c34c5f891a))) (q (q (w 0x163431c4c6198be 0xf7420b8c4098c7 0xf741fb8c40882f 0x1e644a88c4487ef) (w 0x19dc1768a96988b 0x1cfc37e87990796 0x26c4236857b0e92 0x1af4364829e9363)) (q (w 0x31960a88c58952f 0x26c2633c15109e5 0x1d142bd49b18ba2 0x16fc01a82708e8b) (w 0xcec1954c698b82 0x9bc635c36906ce 0xf32637c14f18db 0x52c5184c7186d6)))) (q (q (q (w 0x31d65cb84ef18e7 0xf9a63bc5db07cd 0x16fa63cc5250a36 0x55462c4c7b8bae) (w 0x157c27c857698fb 0x31c637e8c7098ff 0x320629b852f07cd 0x2f04641c4d11631)) (q (w 0xdac6254c858ba2 0x132c22889309897 0xf742ed8b189263 0x3226300862a990f) (w 0xf22645c5d71631 0x30ce1d786751866 0xf22646c28d17d9 0xebc1e54c8f875e))) (q (q (w 0xf742108b189923 0x21a417b8c909927 0x30661188c18992b 0x176464bc38f0cdd) (w 0x326e022817e9933 0x1c8a64ec2bb0625 0x2eb264fc3dd07c2 0x1962650c4490896)) (q (w 0x152a651c5df0492 0x6645f34ca5885a 0x16e62dc836697cf 0x2052653c3af1409) (w 0x27c42a44ca98332 0x16e633385b89957 0x31a2644c48d1911 0xebc4d84bbb9776))))) (q (q (q (q (w 0x32be4f0857c995b 0x15f2658c11f0399 0x277c2be4cb38416 0x32de1c8866c996b) (w 0x1f4443485031965 0x11b45714cb38722 0x1cf43cb85770ce2 0x1f40664ae38aa6)) (q (w 0x18cc3018c8c9973 0x10b43b64c8d8c56 0xaec03382a48edb 0x24d430086310bee) (w 0x10c450084670b22 0x301e1da8c069977 0x82437e8c9510cd 0x15dc43c87ad0e92))) (q (q (w 0x32ec236847d08fe 0x21d463c85290fa2 0x8440ef4c9589ee 0x19243604cbd813a) (w 0x11bc1f786710e1e 0x32fe203860b0c2e 0x27bc26d876d0a85 0x2e9c434476d943e)) (q (w 0x10c4661c4671983 0xc8a662c52f07ce 0x1f4431f8125073a 0xfbc297864b0b5e) (w 0x1b5c1f386710cee 0x10dc1eb843d0e22 0x16c4d586850d06 0x150c2a3802101c2)))) (q (q (q (w 0x1e8c3cc84db09ba 0x1cf439f8a1f13de 0x18041f34cc78aee 0x1f4429b8cc49993) (w 0x1db439e85791706 0x331625084f710ea 0x3314236841f198d 0x21d464a886d0942)) (q (w 0x21ec27b883310d6 0xfec2df4c9590de 0x21fc64a8870998b 0x118c20c8b9a992b) (w 0x1c441eb83ee998f 0xf5e07086851356 0x150c2a3802100b6 0x27bc388c4dd09b6))) (q (q (w 0x332e2bb873d143e 0x2b9c666c14b14f5 0x2141f389a1102a 0x21d4231846707e2) (w 0x127463a8814999f 0x31d65b385430332 0x27bc667842d086a 0x15e43a4873d0d72)) (q (w 0x334665d8867189a 0xe92639cc731029 0x1c5431a842f00ba 0x151c21c8a3718a6) (w 0x2b9a669c1991686 0x45c66988150296 0x32a2669c86b10e6 0x1274254854715ce))))))) (q (q (q (q (q (q (w 0x15ec2068cd309de 0x1ba452687990e7a 0x119c66786b3126e 0x118c1f883e70966) (w 0x21dc3058c4d10ea 0x9c2626c8671402 0x11a42e3802b17ea 0x2fd61fd85d909e6)) (q (w 0x3242654c6570cd9 0x1cdc37e88690f16 0x24d431882ed18ea 0x17bc2f4843517ea) (w 0x21ec4338c4d085a 0x1b3a3c5ccbb10fe 0x13ca181c3030d76 0x3342367c3fd1306))) (q (q (w 0x24d23c5c87f0f16 0x195c2638ba3191a 0x1e2c334866f1632 0x24c235478b90ea) (w 0x2fd626383e69307 0x28c604c80931461 0x10d42a18b811761 0x2a34518846b085a)) (q (w 0x13cc26384a91782 0x2e8c1fd849d1882 0x251a5c0c46d10e2 0x11ac2fb802b15ce) (w 0x12742548543085a 0x2f124a3c4eb09e6 0x20540a98865063a 0x2ec614d8117128a)))) (q (q (q (w 0x12742a3818317cd 0x17dc4338bb109de 0x27bc4a3845d08c2 0x1d2439e86b90d1e) (w 0x2de422ec46d0af6 0x188e24587ad0c46 0x117439f85f9187d 0x11765bc846d0af6)) (q (w 0xf9c31186690c82 0x24d4245847d0f5a 0x21ec43a8b810b22 0x3254438878b082e) (w 0x1c54217441790fe 0x2ab238aca370c47 0x188415382ff0266 0x21e45f6886910ca))) (q (q (w 0x2f042e483930722 0x192c334866d166e 0x138433880e10c82 0x1c541f4843d0872) (w 0x10b402d87d108c6 0x151c27f84f90a06 0x1db434587990a86 0x1d0c39f8a1f13de)) (q (w 0x20cc43588730e7a 0x77c40a47438942 0x79443481f9174e 0x219418e88668f17) (w 0x18fc320866d1966 0xf1443449478c72 0x174443c85fb0c42 0x2f3c33443c58b92))))) (q (q (q (q (w 0x1c241e287030bf6 0x251c11887530e26 0x27bc345877b0f2e 0x21ac43987330e62) (w 0x15dc27f8c7f0b46 0x150c2168cc2878b 0x1d0c250857b078a 0x1c143248bf68c43)) (q (w 0x1c0c118861708e6 0x10bc38c87170e8e 0x150c2a3843900b6 0x19b2345c86b10e6) (w 0x187c33886411896 0x1c4c60c47178c2e 0x168c43c87031782 0x13740108cbe8e33))) (q (q (w 0x1c6438b857509b6 0x1bf450c877b0f2e 0x1a2c39b873113de 0x128443588730c42) (w 0x330423446218b46 0x1a2e2bc84db07d2 0xf5a310c62110fd 0x16c26d84dd0042)) (q (w 0x86c03e81be87af 0x2fb44348a770222 0xe9c3368b370726 0x126c33886770c82) (w 0x1f4421b843d07ce 0x13fc27c85030e2a 0x60c02d861307ae 0x1e642a185470e32)))) (q (q (q (w 0x1cfc50f89ef0f46 0x21ac43988750e7a 0x168c25088711066 0x60c3c543d790fe) (w 0xf5c2bd83c50a8e 0x21c443a887f1926 0x1884236887b0942 0x325420b886d10f6)) (q (w 0x286434543c590e2 0x150c526873f0e62 0xbf434343d78942 0x21a41e483cd0772) (w 0x1c74336847906d6 0x1c2c36086410c96 0x20cc435887318a6 0x180c18786308c43))) (q (q (w 0x19b459b839317da 0x11043d686710c82 0x18862bd862108e2 0x20544348ba703c1) (w 0x16bc270811716ea 0x18840f28575128e 0xf5c27f85030fa2 0x28643bd873f0f2e)) (q (w 0x29344f784b30dfa 0x150c1f387370e62 0x321c5cd842d0862 0x21ec250887510fe) (w 0x21b443b860b126a 0x19dc1ce886687af 0xfac31f8715087a 0x12cc43588730b5e)))))) (q (q (q (q (q (w 0x21d4241847d07ce 0x2e4433b439d80b6 0x136c27f8715087a 0x150c2a3805b073a) (w 0x287c4f787a30f32 0x21ac439873d0e7e 0x11f41f384b30942 0x15ec43f88750906)) (q (w 0x11b424587ad16f2 0xf1443b893507ae 0x325420b886d10f6 0x140c608439d90e2) (w 0xe761ce886e878b 0x28043678c2908d1 0xa40be43d787f6 0x31ca014c4030066))) (q (q (w 0x13d408b802b03a2 0x1ae44f78543093a 0x2e0c2bc87490e7a 0x10d4042895d0fa2) (w 0x2804234842d0862 0x105e27b887507f6 0xfba2baccc310e1 0x188626e84db0042)) (q (w 0x10b42a187311432 0x1b0438785750c97 0x11bc30d865f0c8a 0x1e1c2bc857708e6) (w 0x21b4250876d0e7a 0x21ac43984f7082e 0x21ec1ce887d10e2 0x3d427945758b46)))) (q (q (q (w 0xf5e5d183fb07ae 0x1b04387864b1985 0x11bc30d865f0c8a 0x1e1c2bc857708e6) (w 0x1dcc250876d0e7a 0x21cc2ba83d710da 0xe7443e887110d6 0x19c21ebc5a310f6)) (q (w 0x15d6321865f0c2a 0x21fa325c4a10e21 0x1d043cc89510aea 0x21f427b85770e7e) (w 0x1a2e236887910f6 0x12a451885ef08d5 0xfdc6208981151a 0x1c4643a8ba307f6))) (q (q (w 0x21b43b984a11995 0xf5c236868b0e22 0x21c4419886b0b46 0x21e443d886f073a) (w 0x1a2e5c9867487af 0x173a1ebc3d71269 0x1d643b0887f0c86 0x1d043cc89510c22)) (q (w 0x105c23685770e7e 0x105e2d1861309ee 0x1e74338843d1885 0x8c431c8c0f0ef6) (w 0x184438187610e26 0x12742e7c87f0c86 0x21bc2d184171746 0x2b8a20bc61310f6))))) (q (q (q (q (w 0x31143a0471197be 0x1c662bc87178e7e 0x32ec4ae87d11706 0x21ec32184f710ea) (w 0x1cfc3cc868a8e3b 0x190c38e846d0aee 0x13dc43d886710fe 0xfc4620468b90fa)) (q (w 0x28e4573471d87ba 0x2e0c5ba87d1102a 0x119c3d086b9199e 0xf9c2fc85e90ce2) (w 0x219c43a8cbb160e 0x21f4345887f0c86 0x11741f3473390f6 0x1ccc245847d0f5a))) (q (q (w 0x21ec43a887f0c86 0x1176345859110fa 0x1172399c06708cd 0x21f420b868b0e3a) (w 0x1e1c388441790de 0x287c3d18c2688bb 0x1a2e250864308ba 0x128430985cf10fe)) (q (w 0xf5c20b886d0ee6 0xe7443e887110de 0x25442ba439d90f6 0x15dc39f87410f32) (w 0x199430e83cc87af 0x15d6577863a882f 0x2d922e7c9cd0ce9 0x258c2bc4711829a)))) (q (q (q (w 0x1d1e360870e8e87 0xbee17d82ff0d0d 0x186c3388aa90cbd 0xf5e32183d70c2e) (w 0x1db23acc13103a1 0xcbc11747618942 0x1e2e21684668ee7 0x20ce38487810ca1)) (q (w 0x119a439c44b15fd 0x12ec4194877810a 0x10d423343398672 0x19dc19c86708977) (w 0x20ce21889488673 0x1744500844d0c55 0x10c4231444d88fa 0x252623e8ac0928f))) (q (q (w 0x2f224b1c4831605 0x25343a449cd87b6 0x2b8e14686329583 0x2bbe1ed83e10a71) (w 0x11ac581c06d03bd 0x19dc2fc862e966f 0x2de6216846a96eb 0x192a58bc44b162d)) (q (w 0x15e439e8a1f13de 0x1fce3f985469703 0x11aa5c1c5010af9 0xc7456a4b9187fe) (w 0x9bc5df4ad5875e 0x9bc1ff85c49727 0x2ec626184ae974f 0xfec27980f51745))))))))) (q (q (q (q (q (q (q (q (w 0x2f2614285c4978b 0x2f3e07c80f116c9 0x2f7e2df84251301 0x19ba5f3c10d038d) (w 0x31ea1cac5d9072a 0xa141384bed87e6 0x114e22983e697ef 0x21c41ce855310dd)) (q (w 0x128426e439d90fe 0x30464ae8c4890e3 0x136a60cc1a103b5 0x2d0c4334c278942) (w 0x21b440a8c298242 0x10b440a8b7b187f 0x21bc2348463013a 0x2c242a684190fa2))) (q (q (w 0x2c842c4872316ae 0x21d464f81a70b16 0x283a5bdc39d043e 0xfa46134c438c86) (w 0x1c8a624c463188b 0x119c23484190862 0x21d41ce8c9f034e 0x48425089609897)) (q (w 0x21b465d8b0892c3 0xe7464f81a712c2 0x21443d84f710ea 0x312e3e8886f1896) (w 0x794109821d102a 0x327c0d385830b12 0x772626c875073a 0x12844094c538292)))) (q (q (q (w 0x314c432887b0c86 0x153461f8ae70342 0x21f427b887f10de 0x2c244368b570fa2) (w 0x118c21684691622 0x15ac391858b0832 0xe7464f81a7189a 0x81c4344ae790ea)) (q (w 0x162c5ab87d115ce 0x1eb443a8c9f034e 0xe74626856b16f6 0x150c52784e095cf) (w 0xfc4614886c987f 0x69c2338469085a 0xe743918875193e 0x12bc2764c298fa2))) (q (q (w 0xfc453080090056 0x31d61f48b2498e7 0x150c2708935085a 0x21f45268a191916) (w 0x74460d86b30d6a 0x31cc43681210942 0x21d41ce8c9f034e 0x21440a886f0f5a)) (q (w 0x20543e88c2910f6 0x7942bf8213043a 0x15ac391886f15ce 0x2dec1ce8c4d0a9a) (w 0x1eb62188a008e47 0x274a573c43108cd 0x327c0d3852107f6 0x219a4e9c875073a))))) (q (q (q (q (w 0x1c943478a4d180e 0x1db461387970e56 0xfa44e9886d0942 0x15bc1ed859308aa) (w 0x69c2c5858909ee 0x157443a839d193e 0x1c8c3fa887f10de 0x1eb63d689348b27)) (q (w 0x21d41ce8c9f034e 0x251c30089d296f7 0x69c28f8b0916f6 0x274e43a839d193e) (w 0x2bac5738c4b1749 0x21f43188b110a6a 0x19dc32182ed0bf2 0x1e5c53b86750796))) (q (q (w 0x12843b688690de6 0x69c27b89d310da 0x157443a839d193e 0x1c8c3fa887f10de) (w 0x32ea3b6c59303ca 0x21d41ce8c9f034e 0x1db42c187230ade 0xe7443a8c9f034e)) (q (w 0x2dee4f983a293a7 0x219c14d8785031e 0x21f458c85b70bee 0x118c5da88790f1a) (w 0x15bc22583db1736 0x327c0d3876d0b06 0x12844348a7710ea 0x1fd443f886f0b26)))) (q (q (q (w 0x1c8c1ce89d310da 0x21f41768c088f0b 0x21a43c28c850c62 0x2ed422589d31736) (w 0x1db42c1856f07b6 0x69c437859303ca 0x1fd443a839d193e 0xe7643d887f0e46)) (q (w 0x18aa2c9c4d107cd 0x2c42391c3e708aa 0x133432c476d88f6 0x313a3c6c66b0f0b) (w 0x782433c5630406 0xa442f14875827e 0x63c2a34879884a 0xc407a823290ff))) (q (q (w 0x27b632189ec93a7 0x224253bc3fd09e5 0x28c41c4ba58c16 0x30a62a98ca69837) (w 0x12f419980df13fd 0x151c13d82b302c2 0xf241e581b50366 0x1cf437e86af13de)) (q (w 0x1b120b0c3ad0e92 0x9ec1598443097a 0x20e2159c1b50366 0x158c5ca44438342) (w 0xeec2b18a04897b 0x27fe30689d88d8b 0x1f4a5cac383112d 0x1ac11a4c4b8282)))))) (q (q (q (q (q (w 0x154c4f18c90989b 0x28a428a8c4a98e7 0x19da625c571112e 0xa6c1734c7b876a) (w 0x261a645c3a318ff 0x2c2c1fe84f30986 0x110e0d18442991b 0x220a5c3cb871921)) (q (w 0xe0c6284c95840e 0x183c4484c9f8a2a 0x6440ca8684994f 0xdf41db83c89967) (w 0xf2419a86749977 0xbc43404cbf876e 0x2af46484cc185de 0x65c3414cc3875e))) (q (q (w 0x27c42a24ccb8326 0x7e444145458af6 0x15ac2b483e6999f 0x315a669c58319a3) (w 0xdec1e44cd58aaa 0xbc411f4cd78752 0x10c44a54cd985de 0x4400788389297)) (q (w 0x27fc2344cdb911e 0x15642ab874699bb 0x27bc50f864b0c42 0x190c31c47478942) (w 0xb41708bf699bf 0x16fc2f7846285c3 0x1064212841f1122 0x118c2f4862a97ef)))) (q (q (q (w 0x224c20f8419084a 0x1c625fbcbf70c16 0x2daa38cc6430aa6 0x2c66d4ce18aaa) (w 0x1174345874699b7 0x82c441445d8c86 0x221c4ae87d30d17 0x254432f840f08ba)) (q (w 0x1c5c33885770f3a 0x221444785530e32 0x190c27b888d106e 0x19c43b08796881f) (w 0x2584042846888bb 0x15743fb8213102e 0x1f4c44381e508ba 0x222c5ab8b090b12))) (q (q (w 0x22642658643081e 0x223c2fc860107ce 0x117644a8bf709ee 0x7943e987951105) (w 0x154c44585890a46 0xebc44147178a9a 0x1e6438b87198cea 0x197c3c887890dfa)) (q (w 0x18ac31885c905da 0x225427b845d0c86 0x31e238bc8811132 0x1c5c44b8747928e) (w 0x183c4ec4717911e 0x17446678891102e 0x17a439e862b0af2 0x154c23184690ec2))))) (q (q (q (q (w 0x17444e647959132 0x222c2958b111912 0x225427b888f0f2a 0x11a23cac717110e) (w 0x16342e382e185c2 0x197c3c387a30c72 0x18ac3188b070b92 0x1e5444b845d0c86)) (q (w 0x226438b88870942 0x22545fb84f7111e 0x1c5e0c183a288bb 0x2e0222ec45d1111) (w 0x222c0fb87958aa6 0x1ebc28d852b110e 0x27c40b83e71302 0x226444484310bde))) (q (q (w 0x2254231846919ba 0x182c306889110ca 0x2214447845d1126 0x11765fb84f7106e) (w 0xba24ecc58d19bd 0xebc5614ccf812e 0x198c1c1888299bb 0x339618682e699c7)) (q (w 0x83444c8c731101 0x339e23682ed1106 0x339c674c5f505cd 0x121c44580ad1646) (w 0x1174444848b0f5e 0x20e460d8ac899cf 0x221c27a81510296 0x1cf450f89ef0c96)))) (q (q (q (w 0x225444c85530aee 0x221467388650c1e 0x222c23684f7106e 0xf9c44484c3090e) (w 0x223c5fb845d08fa 0x1f4c1058c728c97 0x2604176852f1106 0x17bc44c888105ce)) (q (w 0x11742368bf70bea 0x2194235860b1122 0x27fc4c388890c1a 0x306e447864b1126) (w 0x60c08b8bfb0a95 0x221c0ef81e10942 0x306c4458b090b02 0xf842168889112a))) (q (q (w 0x224c4ff898708d6 0x117427b888f0c96 0x1ae456d88808c97 0x225425084dd0e56) (w 0x14b444387d30242 0x12240d387af0a32 0x205c447845d09ee 0x32ac2bb49ff8c96)) (q (w 0x226444085530332 0x2b6e23684f7085a 0x1d2435c89a11101 0x122c3d781f70afa) (w 0x27c4324bfb88da 0x2fec449849b0c1a 0x13dc56d846b010a 0x192c40b845d17ee))))))) (q (q (q (q (q (q (w 0x2b6e1f089ff1116 0x152a5fdc62705cd 0x261a60dc4a11356 0x1ae444089a1010a) (w 0x1ebc0fb8b350e92 0xf9c23e847f1126 0x11745fb84f7111e 0x222c56d864b102e)) (q (w 0x2ce44a2445d93fe 0x1174444464b8942 0x27fe18382e688bb 0xbaa56dc0a508d5) (w 0x2a2a655c45d0b7a 0xa8c65585f715ae 0x294449860b1122 0x287c613889495af))) (q (q (w 0x220c106857d0e7a 0xfec443846d07d2 0x222c444845d09ee 0x32ae24587af090e) (w 0x339e56c827505d5 0x2b5c6558ceb8546 0x10d4052800708ce 0x15342c4888a95af)) (q (w 0x26842a381e503ee 0x1cac39286b9149a 0x22240cc8c270942 0x205c3d78881112a) (w 0x12ec04280a30126 0xfec44383e909ee 0x2b5c432860f1122 0x2f4c6134cab88ba)))) (q (q (q (w 0x222444c88950aa6 0x32ac23684871116 0x224444983fb110e 0x2b5c432860f0c1a) (w 0x2b5e22e83e909ee 0x338a2bbc5530aed 0x14b444b87d30c86 0x11b42bb888b0eda)) (q (w 0x1e1c39e84f7111e 0x1f4c42f888297a7 0x14b40f2885f912e 0x32ae26585890a56) (w 0x205c23a8cbd0f5d 0x6640ce84390e2a 0x15dc2a385430306 0x2f4c655888b0aa6))) (q (q (w 0x128444688850966 0x1fdc50f873d0dfa 0x1e64395868f180e 0x13dc6138725149a) (w 0x205a5e9c45d07d2 0x7940c18199147a 0x154c29d8b810a8e 0x2fdc41b88850ae2)) (q (w 0x309c3928a4d0942 0x11741f484f7110e 0x84c4d088169957 0x119c042858903ca) (w 0x32ac445856b034e 0x1fdc5e983e70862 0x1a3c5268799180e 0x309c39587250d72))))) (q (q (q (q (w 0xfec1ff88871072 0x2fdc27b888f1122 0x226456b845d07d2 0x117644488951102) (w 0x27343008521160d 0x2f4c4434ad7890e 0x223c56b83e71612 0x2254440889917ee)) (q (w 0x182c44985a31112 0x17e42074ad788ba 0x225c5fb888f160e 0x1cfc3cc8718881f) (w 0x190c207846d0aee 0x2f4c4438c79112e 0x2fdc27b888f07ce 0x224c2d188951102))) (q (q (w 0x222c2a9845d0c16 0x103e44c888915ae 0x119c2fb82df0c61 0x103c218847d0c02) (w 0x183c2c8889310ca 0x103e22e85a30c16 0x117661384a114a1 0xbaa2bbc0571355)) (q (w 0x190c2e74719806a 0x14ac6448b108b9f 0x294618682e890cb 0x77a56bc3af1885) (w 0x2b42344bd38426 0x29962618a6497ef 0x15e44f8c9f10a85 0x152c52784da9957)))) (q (q (q (w 0x336e4478cda99c7 0x2d5a676c4890b11 0xa3c5a74cef9642 0x7225a7c0cf01a6) (w 0x9d2076c1c501da 0x24c41c4cf18516 0xb140404cf38132 0x73a67ac1c10386)) (q (w 0x2642324cf7830e 0x264234446587fa 0x320c3344cf987fa 0x33ee18e863a9907) (w 0x2c6658c8ca3163d 0x13ca651c48308c5 0x29fa67ec4eb13a6 0xf2a53fc247060e))) (q (q (w 0xdcc3ef4cff957a 0x285650a83cc9a03 0x213a681cbb109e5 0x3cc11b4d0582a2) (w 0x26164c284689a0f 0x34261fe8b0b1646 0xbaa685c26b06cd 0x3422686c2350466)) (q (w 0x2852684c0ad02a2 0x28c59b4a1586e6 0x171c1458270966f 0x173455642718b7e) (w 0x344610587dc9a1f 0x344e1d682010795 0xff458584c309e5 0x240424587ba9a2b)))))) (q (q (q (q (q (w 0xe8268bc2f505e6 0x52c0ee4acf959e 0x1f6c0a587ce9a33 0x34761fd85c69a37) (w 0xd8a68fc3fb04e1 0x9cc12482870656 0xc7431e4d2198d6 0x349618e83529a47)) (q (w 0x166c2ce8cc51211 0x2be44c28b649a4f 0x138c4c3498587f6 0xfec2e244e38986) (w 0x34ae1798c909a53 0x34b60a7814913ad 0x341a697c46d0f15 0x34c61b38361029e))) (q (q (w 0x1eea554caa90ce5 0xfd456f4d33842a 0x34d62e885c095bf 0x69a69bc4830805) (w 0x34ee2c58d398ad2 0x2a3a69ec373116d 0x21cc2c44d3f8152 0x350e5f28cc69a83)) (q (w 0x100a664ca851991 0x13442c14d458836 0x351e1f38b110cda 0x18aa6a4c4190805) (w 0x4c426e4d4b8bb6 0x206c0fb87b29a9b 0x18344604d4f9172 0x162c0db856e9aa3)))) (q (q (q (w 0x1a0c36541b78b06 0x3c005874e9aa7 0x2c41e4d559222 0x7826abc8a7001e) (w 0xb8a6acc13d014e 0x3c00582350466 0xb8c0328c129ab7 0x446ab4c1385ce)) (q (w 0x356e0088d5a9aaf 0x209c005800f0e75 0x19826aec8270022 0x444204aa99552) (w 0x357e45e800b001e 0x3586134814306d1 0x9126b1c0a71081 0x358a6b2c0a1014e))) (q (q (w 0x5cc0f04d638142 0x1d0c3314d679872 0x35ae1ff80369ad3 0x35b6146828705c5) (w 0x5e26b7c2151855 0x3dc1b440438086 0x35ce15082ea9ae3 0x35d62a98555101d)) (q (w 0x359a6bbc21703c1 0x14543e44d67827e 0x14543ee4d79901a 0x12343194d7b91ee) (w 0x228c2aa87f89afb 0x34660d08d189aff 0x29c04d80a10025 0x360e05381e29b03))))) (q (q (q (q (w 0x54c5204d8582a2 0x362613483689b0f 0xf9a6c5c55316d5 0x2545204d8d8952) (w 0x23e26c7c153011e 0x35d66ba88010ac6 0x191c430879b1241 0x23d26c8c5950c86)) (q (w 0x1c9c4384d938c86 0xf6c1ee856e8e4f 0x2a266ba8a889b2b 0xf9a598cd951661) (w 0xba26cbc48f092a 0x341c6ccc02b0062 0xc2c1838d5c9b37 0x367e2c885f69b3b))) (q (q (w 0x2056414860f1029 0x18b26d0c04702f1 0x12342c14da38ba2 0x369e24b83e69b4b) (w 0x341a4a6c2ed1299 0xd841b380a50156 0x10942f14da985d2 0x2082333c667052a)) (q (w 0x17642e04dab8aa6 0x36be306882a9b5b 0xf9a409c5091025 0x119a6d8c6010ba6) (w 0xf026d9c489013e 0x30fa1dfc3bf049a 0x14243ea43c18942 0x14243e94c3f915e)))) (q (q (q (w 0x10842f14db5912e 0x53c13480369b6f 0x14243ef4db9814e 0x140c4824dbb8a02) (w 0x1f6a6decdbb0fd6 0x314a6dfc8db0a2a 0x164a6b8c1491ae2 0x162c59785870842)) (q (w 0x177c31482e68b27 0x36fc47345df8842 0xd041b04b2f9b7a 0x370e3bb86729b83) (w 0x37163f485031205 0xcaa033c06705c5 0x371e1b3836101e6 0xba26e4c4230095))) (q (q (w 0x2d5c4f2406780ce 0x13346644dcb87b6 0xba2664c66f0cd6 0x11a2145c2910516) (w 0x32c26e6cd450bbe 0x14ec3344cb183ce 0xf7c2d083e50b3a 0x1c6e366871a87cb)) (q (w 0x208a6e7c41d0095 0x26964d287a9041a 0x162a6e8c0630105 0x43c0c04dd39612) (w 0xeb410289f89bab 0x32041c98dd493f3 0x4dc09e88389bab 0x29962728a649baf)))))))) (q (q (q (q (q (q (q (w 0x28c25e6c59d1799 0x54c6964a31813e 0x26964d28d4e9a5b 0x375a6a7cdbb1b7d) (w 0x441ad4dbb827e 0x120e2418d4a86b7 0x36226a5c13d1add 0xf7c6434d6f82aa)) (q (w 0x36262cf8db0990f 0x1c52637c00918dd 0x16742c9471587a2 0x1b1610286c48b27) (w 0x1e6a6d8c2511ba9 0x19146c8479b8b2a 0x36fe292871c9b23 0x327a53fc24f14fd))) (q (q (w 0x2b646e64c9f8416 0x5860c781609b9b 0x23633f86950119 0x30d234ac8a71aad) (w 0x9a46354c358056 0x37561dd8aa09aaf 0x262661386431311 0x33c25f7c00717dd)) (q (w 0xd8a6ebc0350b76 0x5245a04dd98716 0x2c0469b8b229bb7 0x16742cf862c9a6f) (w 0x377619e83628c5b 0x338a6efc1a118a5 0x378623383e9085a 0x304a6f1c1ff0ff5)))) (q (q (q (w 0x31542f14c1380d6 0x1b941c245e38b82 0x376c00843858d76 0x52462e8c528d77) (w 0x376e0d181de8dcb 0x37962a489f71585 0x2b7a6f3c13f03b9 0x9a41194adf8152)) (q (w 0x53c6864de99a62 0xd2c3354deb8292 0x26a604d89a88697 0x37b605580a50e75) (w 0xd8a6f7c0ab1569 0x2b0a6f8c66b0682 0x446864df3876a 0x3c008876a9beb))) (q (q (w 0x31726fbc9150016 0x10d433d4df98292 0x37e45224dfb800e 0x37e60568de91bd6) (w 0x240c475887111b5 0x37fe2fc8d9e9bfb 0x3806472864311d1 0x1992701c553118d)) (q (w 0x3c40ab47438e86 0x381e15082e29c0b 0x27de3b889f70ce9 0x20a704c4290099) (w 0x27c068445988b2 0x38360a383629c17 0x8e2707c56b1611 0x166c005800f0022))))) (q (q (q (q (w 0x384e13585e29c23 0x196270ac0110465 0x190c4914e17898e 0x157447a4e19924e) (w 0x190c44b4e1b9016 0x36d66da88869c3b 0x2e4270fc4d11631 0x56c1cd4b918156)) (q (w 0x388e032873a9c43 0x13bc27a841915fd 0x389e28488709c4b 0xd9a574c3e915d1) (w 0x19ba714c02d0056 0x388a210c421083e 0x51c3e54e238056 0x38b60a683629c57))) (q (q (w 0x2b0a717c26b06c1 0x173c2bc47778eee 0x38c618e83548b9f 0x346e26b81511a35) (w 0x38ce0a4814f0f9d 0x8d2525c60d1495 0xd8271ac0110016 0x6144004e37864e)) (q (w 0x38ee0e789a11c73 0x1ad271ec5d118d1 0x390631d8e3f8ef6 0x1f6a71cc1991c71) (w 0x213a721c131023e 0x391600780110016 0x7240e180610101 0x63c0cc87ee9c8f)))) (q (q (q (w 0x392e0c387f89c93 0x1f5440c8121113d 0x1f4c09088869c9b 0x7cc3dd4e4f9c86) (w 0x23f47224e5183de 0x44005874c9c8b 0x3552729c909001e 0x122c3194d558022)) (q (w 0x395e09883569cab 0xf2a658c1851961 0x122c3174e5985ea 0xdcc0f883c89cb7) (w 0xe8402c829e9cbb 0x183c47f4e5f873e 0xbcc0458a789cc3 0x348e2508d229cc7))) (q (q (w 0xe8431e85410ce9 0x150637487790f32 0xc9432886d90f05 0x164c33743318662) (w 0x85c2c9c5350cda 0x108c05f804a8ca3 0x16842ce86688db3 0x2bb417b88c08b43)) (q (w 0x3996146831485ef 0x1ffc733c56b16ad 0x20a2734c52311be 0x27da735c7e503e2) (w 0x34c24fbc3bb0aba 0x26c6724e6d80ce 0x272e10b89ca9cdf 0x1522589c24d1625)))))) (q (q (q (q (q (w 0x40c0b34b7b96f6 0x39ce04581ce9ce3 0x324445a4e758332 0x162c17681e51cef) (w 0x2c9420d84190c66 0x207c49b89a09cf3 0x39e410988d90de6 0x162c0f28467010a)) (q (w 0x39da73ccb250832 0xed433b87a10dfa 0x311c2fc8e790ffe 0x7946d2854d05da) (w 0x106c31984190b16 0x237c2468b2507ce 0x1d963b285fe9cef 0x277c38484710af5))) (q (q (w 0x19d41be879f047e 0x834288850b1542 0x39ee2af87089cf3 0x215a73ec3831879) (w 0x68c4eb4857876e 0x77a740cd591cff 0x182c4714e839cfe 0x15842af870a9d0b)) (q (w 0x3a1e2a988d88abf 0x238a73dc5611cf5 0x50c1b34e898c1a 0x2efa746c26f1d17) (w 0x7c12f4bbf84da 0xddc1b7868684bf 0x3a3e2168bd086df 0x25da748c1a11479)))) (q (q (q (w 0x380467d49778546 0x2645474cfb91ca 0x3a4e04d81de951f 0x15ea74ac2a305cd) (w 0x2941734e978aa6 0x3a6e2b187fe9d33 0x31a274ec60f11c1 0x9a41744e9f850a)) (q (w 0x68c5964ea18156 0x15843d180e89d47 0x1bcc28585110aa6 0x3a61e48c431542) (w 0x10e420682b51841 0x15ec2bc8677096a 0x1cd44ef87970a8e 0xe8c5bd86ed0dce))) (q (q (w 0xebc2a981991986 0x65433c44b583f2 0x3a9e2e8866a9d4b 0x36b2754c5350cd9) (w 0x1af43b14dad84c6 0x23640cc8b668ec7 0xf7473b4eab885a 0x18ca73bc4871736)) (q (w 0x32cc3aa4ead8932 0xe8467d801f0462 0x1b9c3d189af1c62 0xebc42288c9141a) (w 0x308267dc8e5063a 0x12e420884450c32 0x19845618673056a 0x1e1c3cb89b30cc6))))) (q (q (q (q (w 0x28947008cfb0de6 0xebc46e88c911ce 0x33ee44388e5116a 0x33bc757c4890b15) (w 0x161c2b48d9699df 0x33bc3ff4eb18b16 0x15345724eb38f6e 0x310c75acaa109ee)) (q (w 0x236a75bc8e51c02 0x7e40fa81eb1d66 0x393c759c8df03ca 0x1b7c3798e310792) (w 0x3ae644386eb0dce 0x3ace0f88eb30fb5 0x3ae41d0819911b1 0x221c472831d075e))) (q (q (w 0x11aa75cc8b5103e 0x19aa75dc67b006a 0x19cc23586411bae 0x3aec6d188e30c32) (w 0xba417385eb0bea 0x26841e5808505da 0x1b9c35b86f30f2e 0x23640cc83a10dda)) (q (w 0xc7440f8eb3075e 0x3ae4512836b11ca 0x3ae644388b5113e 0x45c75dc1831489) (w 0x28343738e310742 0x83c4ea4ebd863a 0x2c0275fc1831666 0x2d9c2bd842d08da)))) (q (q (q (w 0xe84376873513be 0x3afe46c85531d7e 0x3b0624382170b15 0x8043ed8e910ffd) (w 0x2843db89d7040e 0x3b0e0f2809b014e 0x1f6a762c06b13ad 0x4dc60c4ec79ab2)) (q (w 0xb9c6cc8ec49d93 0x3a043ff4ec581e2 0x3c410382010fb6 0x3b0c0f281e103be) (w 0xf2475e86f29d03 0x3afa75ec8e5075e 0x1f6c32888db075e 0x3af41b58a2506e6))) (q (q (w 0x221c472831d116a 0xdcc76389d69d7b 0x1b7c1758e3100d6 0xe8452486eb04aa) (w 0x77c08b818301e2 0x3af40f28ec303c2 0xebc75c88e5063a 0x1b7e44f8887116a)) (q (w 0x73c1d1808518fd 0x31fe04282e8910f 0x221e35c868f110d 0x19e274bc4771d2d) (w 0x11ec5ab4eb9825a 0x1edc1868ec49d7b 0x3b0c74081df03c2 0x3dc5224ebf83ca))))))) (q (q (q (q (q (q (w 0x6642a98c5a9d8f 0x11dc4f183cc9d97 0x33c60168cf09d9b 0x21fa767c1a70b05) (w 0x12dc32a4ed18aaa 0x268404282e68cab 0x3b563aa82309da7 0x23a26bec5db1af9)) (q (w 0x60c4ea46df8dbe 0x317c29585869daf 0x3b6e09e8ac69db3 0x3a0e7648d591d05) (w 0x3a0a762cec503bd 0x782741c20f015a 0x133c0e44ec59d8a 0x16242968d969dbb))) (q (q (w 0x1b9c56e4edf8b0e 0x2e343184ee18de6 0x33ee3078cfa971b 0x238c4708e871959) (w 0x2f92771c60d0c1e 0x19cc4b385f908da 0x3a9c337864109ee 0x3b9647088e314b2)) (q (w 0x238c52c8cc91b45 0x33ea664c8e111be 0x21b446d81f91dc6 0x3b9e40f88e9116a) (w 0x2eea67dccfb103d 0x121c4328be50bca 0x183c47188e114b2 0x33ec43688df0c1a)))) (q (q (q (w 0x1b7c436889f1dce 0x15843804bbb91d2 0x2a84288850b0462 0x39fa380cc4301d2) (w 0x1edc65e8d4b0342 0x82c10687ff0fb6 0x38043808cfb840a 0x23a446e88c911ca)) (q (w 0xebc46d886d0c1e 0x2894380c89f11d2 0x2eec45a86df11ce 0x21b467d8ee29cff) (w 0x227c46d8e7f1dc7 0x2eec45a88e90dbe 0x13dc2a686889777 0x3adc0f2858b0b12))) (q (q (w 0x22d44738a251c02 0x160a344c48711d2 0x1a2452c8865190a 0x183c47188e1090e) (w 0x1a2643688df0c1a 0x18c4542845507cd 0xebc3448bba944b 0x227c47486df116a)) (q (w 0xddc12b83528d13 0x1b7e0c88ea484af 0x49c75c4a598d02 0x2eee588858a950b) (w 0x39fe2b4856b034e 0x16242c5856b1621 0x1a0437f82309d4b 0x18ec32a863e9d73))))) (q (q (q (q (w 0x1a1c37f87830462 0x12642c446558d02 0x393c40f47838432 0x3ba62658a249dcf) (w 0x18ca775c4f70b05 0x3b0c43a4eed890e 0x8c2777c7db03ca 0x39ec33087530b4a)) (q (w 0x3a437b851112a2 0x7e41e48aa11886 0x327c7778aa081d3 0x1a2444f83af11b6) (w 0x2cbc1058c429cf7 0x3bbe47388db0fb6 0x236c73d8e831d35 0xebc47280e9103e))) (q (q (w 0x232446e889f11b6 0x3a440f8eef0e02 0x237446488e51c02 0x227c47483af11b6) (w 0xbb444340e991ce 0x66456189ed0f42 0x23640fc83af0aa6 0x236c47288e7113e)) (q (w 0x12d416889ec8e03 0x18340fc83af0aa6 0x2324380886d11b2 0x239c44f88db11ba) (w 0xbe473c470191ca 0x8544f687b710ce 0x33ec0f087ff1d0e 0x237446480ad1d06)))) (q (q (q (w 0x227c1d788db108a 0xe7a433c689027e 0xd8c4f6831905a2 0x1a3c433886d19f6) (w 0x4fc7438ac30f42 0x23947008701103e 0xdac1c183810fb6 0x236c34488e701d2)) (q (w 0x3a644f88e9075e 0x1c061c5838f108d 0x18c4319860718ed 0x12462488da68c0f) (w 0x17e45c646078c0e 0x1bec3cc89df0cee 0x39c3b948678dea 0x37a23b9c3a3073e))) (q (q (w 0x38c4d549ed8346 0xe84220805d0112 0x26844a28bd10cee 0x154c0cc8c73096a) (w 0x1b9c4f7879911b2 0x1edc37986f5126e 0x2324176830d0796 0xebc46d884511ba)) (q (w 0x2116309889f11d2 0xebc46d8e8710cd 0x3aac6ff867690cf 0x221c14d87370f42) (w 0x23642a98199096a 0xebc46d88dd1192 0xf241b58cc90b46 0x23a41d7884510ce)))))) (q (q (q (q (q (w 0x184c43680e9113e 0x9ac21a8d36896b 0x1aec6f4800714fa 0x237c183830b0e02) (w 0x28d2422c68901d2 0x3a546f448678542 0x98442386bb1aca 0x211443387011cda)) (q (w 0x207c34480e911be 0x236225ac86d096a 0x236c18287b71d2e 0x2116135897c8d77) (w 0x1bec4ef86bb05c6 0xdac38083c90542 0x3a444f88e9075e 0x12d4471868910da))) (q (q (w 0x219e08b89448d77 0x182c4708d0b11b2 0x29a2443c689113e 0x221a46ec0850536) (w 0xf2c3798887926e 0x25f644f88e9075e 0x1e5c30c8e870ced 0x236c35d897d110e)) (q (w 0x21b444f88e9075e 0x34a35dc4b511c6 0x844182888780fa 0x1edc3ff846d0136) (w 0x277c74b8c070af6 0x1bec37389ef0f32 0x1c041e486f30dea 0x227c1d7868906d6)))) (q (q (q (w 0x236c2a988e501d2 0x10d46fc497d91d2 0x227c639846d1602 0x23a446d868911b2) (w 0xbb44228e6c971b 0x207c46c897d171a 0x238c43686890d76 0x19c6cd44b5896a)) (q (w 0x1aee1358d0b06c2 0xc3c3db8e7511b1 0x12d407486890e02 0xf2c3798937103e) (w 0x227c47483af05da 0x183c7724845916a 0x1bec3cc89df108a 0x236c17683cb0dea))) (q (q (w 0x3a444f88e9075e 0x238c40f88b5096a 0x180c6d18e9c908b 0x1c0607486890e02) (w 0x2114380860f1991 0x22d425a80e911c6 0x3b8c45a84b50c1a 0x236c44f84b5059a)) (q (w 0x12d645a80e911d2 0x26c76489ed03b1 0x1edc1c88ee3027e 0x83440f87ff0fb6) (w 0x7940fc82050416 0x227c47480e9096a 0x3a646d88b50d12 0x6644d088dd0745))))) (q (q (q (q (w 0x25144cd83a083b3 0xf2c37989370dce 0x4e44eb44b58332 0x211614a8bbc8e03) (w 0x18ca46ec49715c1 0x19ba24bc5d3092e 0x14de1c885d70a6e 0x1f6c10e8b57139d)) (q (w 0x121c4e68eb70706 0x227c1d780e911be 0xd0c1b045d3916a 0x15746f2433d867a) (w 0x39dc21688d91666 0x174c4e687ff11ca 0x227c1d780e9090e 0x238474288e9116a))) (q (q (w 0x29f469645d391ce 0x76418c881f06d2 0x1a24135889f0a82 0x1bcc37389370dea) (w 0xbb41b586ba8a83 0x25f61d78c910792 0x2394700854111b1 0x174c4be88e711d2)) (q (w 0x22d444f88e9075e 0x1f6a2a0c86d0d12 0x3adc2c48383043a 0x2b0c3ff854d090e) (w 0x1b9c4f78799180e 0x23941d786f30dea 0x8845ed8d888ba7 0x12643ed86310c66)))) (q (q (q (w 0xf2417687b70706 0xebc2e98c911a56 0x3a7430688e311b2 0x22d444f88e901d2) (w 0x162a2a0c54111ce 0x1ffa2e9cbdb144a 0x2c446038c8719a6 0x1e6424389cd11b2)) (q (w 0x1bcc37a86e713de 0x239447488df1922 0x18c42f48e7693db 0xbb44748487139a) (w 0x22d4074854113da 0x320c57249ed913e 0x27b4432c5d110ca 0x15062a080e911be))) (q (q (w 0x377c6378a7d13ad 0x7643ff881f0426 0x27bc3cc88d9180e 0x1bcc37a89370dce) (w 0x182c470826b12fa 0x3a4472854111c6 0x22d444f88e9075e 0x150474441d98d12)) (q (w 0x371a0ecc1d910da 0x2c442c3454184c2 0x275e1108ede92fb 0x17243ed8c8916ad) (w 0x25444d9865f0706 0x19d43d0879d0dfa 0x23a41d788df1c02 0x153444f88e709ee)))))))))) (w 0x121c2c489cf17b6 0x22d40ec80e903ca 0x13db 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(20,569517707961641409315949715604),(33,65289410570967669760229511),(51,96768768655499),(70,163421989087055435124835434502),(116,15034138710),(118,8117414157133615882380),(137,544757696257681158551681302668),(176,58654213782778251633642296189116481565),(210,10604478619),(211,125359426797777),(219,8302007727251003113627),(221,121508115734677),(236,14362001440),(279,282280554095039643588122443794),(280,23757373539),(281,91819019944070),(282,94018043199622),(283,98416089710726),(284,124804368777350),(287,14905419600110310195234),(288,92918531571846),(289,95117554827398),(290,99515601338502),(297,136355079839911),(299,11437526291494759424041),(303,10847144907794660253719),(312,8523413684433464967302),(313,1035923583082487942),(314,1035927981128999046),(325,128104850071694),(332,70124486732194071539032209),(335,1342097980676988938),(338,95669055742090),(345,212523165492200682788326650029407069528578917757329434),(368,936857586359476391),(379,1080959577744613423),(381,123616834470152191827386402),(385,2271877479334687806636249575604240),(401,11289668611578937106450),(402,11289920813158069854226),(404,101716839293074),(405,12081062034),(408,36272091640008663909163026),(412,517249969341432039186687935647780430217282),(414,103916131229862),(420,30831261152755906758393862),(421,1121523863249158325),(429,1026919683100868776),(439,123617129618052973334986786),(450,2028399433919380983149711151349784),(451,614054529363309102598229131288),(458,1121523315305160857),(462,1425454),(479,1548444),(480,34760011924705551143452694),(482,12618009843415447429145),(491,37783396492999085485949016),(492,14794739153262386675778),(498,1121522216330772632),(503,1468229558448218118),(507,127008090284233),(519,14564114486),(522,128452205653182433972502536),(523,931027628072796158036596424736),(528,136903225057464),(535,181424519471114),(545,6715331001493094449206),(550,1121528813870309581),(553,1067478470241165512),(556,1067447680156934282),(558,34760011924706101771681818),(562,968388282651123847),(577,136905372827849),(578,125358554357905),(582,1085492869623087313),(584,1085492868750647441),(585,240186967199489069562191888409),(587,1085494517279621265),(595,62871706699349633019265160),(602,3732416480631746550397719739105311),(605,13959807115),(606,37782510927659966457446429),(625,1026940026482221198),(667,1121523314298642585),(672,828762948831142057),(674,240188176272891670371462545434),(687,123315045737123898500644930),(698,111832427540413526741770338),(699,2804242887868810387462),(711,1621353595046060072),(712,1884387),(713,1121520014622720153),(720,16711983320),(732,75264229494205337832972438),(743,309521584070576447957808676896),(745,72846193360510445484900512),(751,70428415436174596618125454),(752,1117020816129196200),(753,9150666051479267508390),(767,1639371844329504812),(770,124258572689581),(771,75264524628591469214933137),(772,131957301805228),(776,213862528630830),(784,103375185313602399407587400),(785,213860112490506),(790,16175112368),(805,284753715345052498618726211606),(808,1121520014622711961),(809,13724936101522781667380),(810,503638508511097501600358499547805483597858),(812,16443408564),(819,131957033476281),(828,14351864145614343323654),(829,1035945575596540038),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,14362787926),(837,819708462119526425),(838,1932097572630560800),(839,3547451),(840,37782916774058281973399612),(842,98967590600762),(843,3547409),(846,3350805),(848,3449113),(849,3514649),(850,3547417),(853,3416349),(854,3514653),(855,3547421),(856,309517654212945806846964482062),(859,3514655),(860,3547423),(861,1040432681274704047),(862,14647165183078376472610),(863,14794739135668052885538),(864,14499591248083033849922),(865,217710819328046),(866,4612122915974116933661),(870,3350827),(871,118761685909639),(872,3186995),(873,3252531),(876,941344690694856838),(877,1860017436120989718),(879,117570471193471488694116358),(881,3547447),(882,828762947488833683),(883,3383611),(884,3416379),(887,1711498158918041660),(888,80273610948675),(894,3547457),(895,3187043),(896,64684283546847403920375894),(897,215511796072494),(898,14647165200672710262850),(899,224307889094702),(900,14942313105852063088706),(901,15052993570294320398402),(902,3187015),(904,1040449725516931219),(905,3219811),(906,3689727158897085054986),(907,1414215499172503594),(908,896312544523829383),(909,2711851),(910,14497276105),(912,14905428604010761609222),(913,72846340947973834312122568),(915,284755528881373903497283764246),(916,3514711),(918,2842945),(919,2842911),(921,114362766680203),(922,3514715),(925,711649014735487006),(929,36573843403009611417452576),(930,37782916796576829731733536),(931,9187505488733838901446),(933,3285347),(934,1035908187906162790),(935,80273610948722),(936,1080944184179867760),(939,3383655),(940,10551929453568162258958),(941,2271889873848535090615370251567138),(942,13318999627365622546498),(944,124829265238709666251997271),(945,277331515718200797126260490274),(946,1819515829424324652),(948,702641815480746012),(949,1116972981198831736),(950,1121521666642092241),(951,11585118278274758623261),(952,12765709898993713274909),(953,52174511276858908223245567086349860904),(954,11806208973589243494429),(955,13688047119174080364604),(956,3416435),(957,3449203),(961,1085491220019667089),(962,16443449524),(965,13959807051),(966,1121523865128206516),(969,1085489020191482032),(970,20771520163812818279267756103218511904),(972,3416445),(973,2454431560583041301546289728946210),(977,3383667),(981,1035943925054292115),(982,1080982122029228206),(999,684627416971264024),(1017,27808651527870649867649038),(1033,4464634531228745654297),(1034,126455515430942),(1049,13758505102),(1050,11437373169657520209951),(1052,819735405792378934),(1054,80273610948666),(1056,80273610948672),(1057,1950089428668399638),(1058,1040455771153162409),(1059,963869287847886934),(1061,80273610948698),(1063,1008886590141939808),(1065,1292583126337929242),(1067,123617277192009961460531234),(1069,4612172457219889520669),(1071,792356585258758941641344991264),(1073,98967590600828),(1074,1121528813870416097),(1075,10552217703737335218207),(1080,12618090910408166268950),(1081,1026942225639629000),(1082,824246703410585742),(1083,13960298511),(1084,1117024664621359281),(1087,12765561280206010277917),(1091,62870636653085369849487502),(1134,1085497268072161425),(1175,126453434687504),(1176,125359158403281),(1177,13557637262),(1178,16108011694),(1179,3383583),(1180,2629919),(1181,1445673074652561430),(1182,9150621011629736509529),(1183,4462635249165255837419295248351370),(1184,1292568831210160160),(1185,9150666047626010296409),(1186,10551947470165694996502),(1187,13960323270),(1188,132506453704913),(1189,13758750865),(1190,1950155949793017888),(1191,1292568830941724704),(1192,3449209),(1193,3088705),(1194,1445722008624889912),(1195,36574286156377732283760672),(1196,1008859099196284955),(1197,131956832206944),(1198,1026940026482163865),(1199,131956831543431),(1200,284753715345052483775252078606),(1201,132505581207753),(1202,36574286124865180886564896),(1203,12986944725439260139551),(1204,126454441320478),(1205,126450682552347),(1206,2892063),(1207,131951999377438),(1208,3088695),(1209,2892091),(1210,8855148803293056737310),(1211,11745411211),(1212,127008022642771),(1213,117659422040150),(1214,9187505493132220924064),(1215,100617260548153),(1216,74962256293719262832951494),(1217,111063963148427),(1218,1040456872677785742),(1219,1026940026280788110),(1220,309521584070549424160954171448),(1221,136355549855864),(1222,15975290227836303171598),(1223,1080949679992873053),(1224,720663362090983566),(1225,86441553801713007995387935),(1226,8855139778499468304443),(1227,131956428562528),(1228,16108011578),(1229,101167351095319),(1230,16108011584),(1231,8412683683694915035271),(1232,10551947470165694996494),(1233,86441775180659589822799886),(1234,123155906691105),(1235,123708346867854),(1236,1013406134097330321),(1237,2804242887868810346502),(1238,968374535870169230),(1239,11437526296992653131814),(1240,5050916748228279694518374927663136),(1241,11806479192865622130736),(1242,1085495067303862445),(1243,109962371203209),(1244,1085492868750647495),(1245,10551974489564368805902),(1246,2629947),(1247,309514328670813196232205615135),(1248,132506990739681),(1249,12876277769596593307714),(1250,2028478672963555933725056765018140),(1251,1044962122311065775),(1252,19647258394216945615552526),(1253,1013424278857834649),(1254,126458200195277),(1255,132506252411040),(1256,968361891486441614),(1257,116009685147786),(1258,96218006151322),(1259,1026944424863801489),(1260,13651613000388079149138),(1261,65289669010057027776749704),(1262,55314591967526261657600136),(1263,3514721),(1264,2892097),(1265,1445708812874547232),(1266,1085491219751575712),(1267,1896046233139855382),(1268,1292586425543950368),(1269,3121473),(1270,1117025213101031472),(1271,3383643),(1272,1589821252104241226),(1273,2842939),(1274,2580767),(1275,37783211917454912755327005),(1276,29319845686888028321480733),(1277,80273610948732),(1278,716158662817660986),(1279,1085463729074946190),(1280,127008023118026),(1281,123709823754400),(1282,29319845722916825407553568),(1283,716152614698401882),(1284,8264857497636577525856),(1285,1008893737302753326),(1286,3383607),(1287,36574286084320138514333728),(1288,1950094376806252576),(1289,2629943),(1290,19647073926779507122053142),(1291,2810167),(1292,3449175),(1293,2810143),(1294,26599578080260235488083990),(1295,3383639),(1296,3088727),(1297,1292563883072307222),(1299,1040432131183337622),(1300,9150593984536427307062),(1301,2892119),(1302,1121530462063755417),(1303,1117015865104793657),(1304,80274080784430),(1305,87971601793163),(1306,96768768688287),(1307,14315123807345938333762),(1308,118211795427475),(1309,788217906391629963),(1310,720663361889706131),(1311,87420973473856),(1312,824241204979908742),(1313,788217356300238987),(1314,96217939001494),(1315,1400652473420890154),(1316,18136064257745605194104854),(1317,716155913233113112),(1318,3416411),(1319,2842967),(1320,1085463728604979342),(1321,1121524408642306150),(1322,12765664863547799822362),(1323,123709084893296),(1324,16616688732437931716369072554770653190),(1325,1085494517078286505),(1326,136905573990457),(1327,1013422627845570719),(1328,7674737343057508827270),(1329,68917073707744515891708064),(1330,14564352151),(1331,1044962120432017583),(1332,1040432130981970062),(1333,85766269542459),(1334,1035913683047817277),(1335,85769557909565),(1336,50033618214976),(1337,5839151168),(1338,85766269542458),(1339,118761685434503),(1340,19647110820264355939139598),(1341,972895731307430035),(1342,96218408804491),(1343,9150670557827942441133),(1344,16443138194),(1345,16711983288),(1346,117570471175457090184601610),(1347,8855446081007416115342),(1348,15033663581),(1349,131957301846188),(1350,1080987070167130256),(1351,127007552839815),(1352,11806208971939372072977),(1353,3039547),(1354,3039553),(1355,247603725590029681966163705866),(1356,968361341596418201),(1357,136351858475181),(1358,833263249520951440),(1359,1715907196183052320),(1360,37783211921949166198521888),(1361,2842935),(1362,3039543),(1363,13288718417),(1364,37783396497499936803749944),(1365,19647258443769736931311642),(1366,2028404384168011861222355525255174),(1367,13872496542762679066649),(1368,1116979576859156510),(1369,977373487780929670),(1370,114359343890567),(1371,13651153631026661179442),(1372,8486322025257252348046),(1373,1116976274834137143),(1374,1445688469694529562),(1375,8265082694661584421016),(1376,1589806406348177440),(1377,14020088512500852293692),(1378,3121467),(1379,87971601760391),(1380,13288718475),(1381,11806461178466844147744),(1382,96216797241383),(1383,18136064262251954405949466),(1384,711635265403674654),(1385,13651108582383788974135),(1386,309519768837001462063827255318),(1387,309521584070535900715809177632),(1388,96218677321870),(1389,111063963394187),(1390,11585073225236054728730),(1391,132504641331335),(1393,1085495067505270953),(1394,132506252443864),(1395,13960323214),(1396,1040455769877454919),(1397,1080959577744744497),(1398,1080943079768596527),(1399,1117015867454570701),(1400,1116927895785627673),(1401,8412728725739308417174),(1402,123709488177302),(1403,8412728725738905755798),(1404,127008023068814),(1405,702630265642000443),(1406,118211594215559),(1407,1026942225639637192),(1408,114362766712991),(1409,914318695957905547),(1410,1080963428250878096),(1411,74962293209726508034818248),(1412,1026944424662982860),(1413,118211594076295),(1414,1013430876397363357),(1415,132506990682288),(1416,1121521666642092236),(1417,136351858401432),(1418,111063963263111),(1419,1026942225236975816),(1420,75264487744119319828267208),(1421,13872496542762007986201),(1422,113643639274792352479641625),(1423,75264635363109006095352008),(1424,123708816728209),(1425,111063963394207),(1426,132506252296390),(1427,8486326530506415587462),(1428,8302007728900605739158),(1429,136904768684244),(1430,720663361889640587),(1431,1117015867252736089),(1432,123708548317340),(1434,12987016787981636993041),(1435,108862389870731),(1436,1292581477406097430),(1437,1292586425544015904),(1438,10551929440923711389721),(1439,15235342503),(1440,828762948898046099),(1441,27808651491856696322809878),(1442,309504657042854804172140847118),(1443,2332704912893443004169322554933270),(1444,1292566082363932698),(1445,1121520016703504534),(1446,11806479192865420607517),(1447,62871485144761566481203340),(1448,1121528813870252208),(1449,29319698144468883111936022),(1450,819690870403457078),(1451,1026944424662892697),(1452,132505110650929),(1453,7626978365443625745080110658355225),(1454,29319698112917294823981070),(1455,10551803340134145040406),(1456,5756068777307792465944),(1457,515043509127709532471063355532),(1458,127008023134358),(1459,12765709902292852490266),(1460,13959913611),(1461,29319845736440270149648410),(1462,1562812850090295378),(1463,36573843362462369216593952),(1464,114362498146449),(1465,716156463458951310),(1466,940907276197746886020248076348),(1467,5866758253904959512715),(1468,13288718411),(1469,27808651491857247890653210),(1470,16926990841650492131721238),(1471,1085494518957400233),(1472,19109721485375914416294164928141738016),(1473,12987052816778589241376),(1474,87421510402187),(1475,309517654212968340240143351840),(1476,309517654397557380915957006361),(1477,111063963263115),(1479,1589839395724034140),(1480,127007150432391),(1481,127008761110663),(1482,9150404751430072582169),(1483,118761685926023),(1484,13557612625),(1485,1035945575999684808),(1486,596758433233301074223644999712),(1487,111060809007239),(1488,132506252296327),(1489,127008090284242),(1490,126456051933238),(1491,127558852468871),(1492,1585386372356341792),(1493,616567892894588977933727752392),(1494,1121520017039089872),(1495,8486331036855090659496),(1496,14564352146),(1497,10551929453568162258970),(1498,130307229155533),(1499,824256049930616982),(1500,950360688727310483),(1501,9187505493131415617696),(1503,127008761045127),(1504,1121530463808970968),(1505,114362498211975),(1506,127008090284179),(1507,1715924790516842528),(1508,1044962120431968425),(1509,8486529218330855375048),(1510,1080992019110232231),(1511,127008022683795),(1512,12765561280205473407007),(1513,1013397337870123150),(1514,8892271993168581722280),(1515,1697892797673570336),(1516,36573843362462369485094944),(1517,123709354016928),(1518,132506990280809),(1519,74962256293719262833090758),(1520,1585381974309797920),(1521,1418702609883824188),(1522,1121528814205984976),(1523,66498779238543056822231180),(1524,36574286084320138514137113),(1525,309512515282083769889188995094),(1526,136904701657289),(1527,10470252679),(1528,40047212384116887434380128643958702106),(1529,100615380738099),(1530,1103507267192979656),(1531,114362498277535),(1532,4612208486017445355549),(1533,8892398111550401233038),(1534,299616249518986732073845473305),(1535,3039579),(1536,1292583676697788442),(1537,12618482751613226860566),(1538,284744042757759830836367278102),(1539,940939013525403965817992208413),(1540,309521584070549411513952895005),(1541,4021727996733640753158),(1542,309521584070549411513952870417),(1543,35063091961364546388115530),(1544,8412683683694915084441),(1545,792729752087707787),(1546,118761685434451),(1547,309521584070549424159477661725),(1548,5903674262249538740366),(1549,57491443520133415535762473393254907910),(1550,12617969311018800898073),(1551,136903694680181),(1552,277331515718236839119298248748),(1553,277331515718236839119298248765),(1554,13651113095330674655303),(1555,12618090910408166268998),(1556,309514329630174497402702397472),(1557,720663361621205127),(1558,36574286079816538886766617),(1559,10551929440373620023313),(1560,1013428124329910414),(1561,7708108006276379231926934898696224),(1562,118211594018951),(1563,29319845722916825407553565),(1564,972895731106177177),(1565,1666456664415027250),(1566,11806353092076122865689),(1567,1116976276444995642),(1568,118761685942470),(1569,309521584070535900715876286496),(1570,12618469225971206258775),(1571,132506990485703),(1572,103370832332375810365915223),(1573,74960116147105199498666038),(1574,94018647244934),(1575,37783211944482009621430304),(1576,29319845722916825407619104),(1577,824246703410593939),(1578,127008761258150),(1579,29319845722916825340444701),(1580,1040450275608019079),(1581,29319845686869884500394006),(1582,828762947153215635),(1583,8892357587952868163744),(1584,8892357587952868188320),(1585,1666456664482406482),(1586,1040450275608092807),(1587,972895730300870791),(1588,8560329705972183711912),(1589,100616455241874),(1590,1040432129304051847),(1591,127005875232903),(1592,1950160347839463456),(1593,309514329630138468605683433504),(1594,132506252296263),(1596,1121521666105204940),(1597,14020088505352482938909),(1598,1040450275608289415),(1599,96768768655375),(1600,1121521666105114777),(1601,1121523865866707160),(1602,9187564043226448634072),(1603,136905372664009),(1604,8892375604000980631757),(1605,94907170881870340119027738),(1606,1026938922607952007),(1607,11806479192865622130720),(1608,11806479192865622065184),(1609,1121521666038046921),(1610,819684821210177553),(1611,1121523865061089449),(1612,1121523315305275561),(1613,65288783422205408773849233),(1614,797232803033186448),(1615,4464548965583463874585),(1616,1121520016703463627),(1617,132504708784326),(1618,1558357077607989274),(1619,126456051449903),(1620,1121515068766748853),(1621,29319845736440270149992480),(1622,5050916748228279694518374927654944),(1623,1445708812606111776),(1624,10551803352778528759833),(1625,123615100291544634567647238),(1626,1932097572362125344),(1627,1121530462130856089),(1628,53199119357155448965939336),(1629,11806479223652350337056),(1630,87421711761553),(1631,114859759342597481028821024),(1632,117269494144196338226946082),(1633,37781330205425513064038426),(1634,127558852821207),(1635,1035947225669828810),(1637,122407096840658888262115334),(1638,972895731307503763),(1639,792729752825897095),(1640,1026944424931295389),(1641,8412728726288929980573),(1642,29319808829428677921341469),(1643,11806208973589042167833),(1644,122105197422654854925770786),(1645,819754099772031030),(1646,114852565094406981989965883),(1647,13651153631026661310546),(1648,29319808829438021958082586),(1649,27506309415048039130251290),(1650,1085463728873414798),(1651,8486322025257252274310),(1652,111612242813070),(1653,8486322025255373201542),(1654,123709823385745),(1655,8412728695499181465745),(1656,1049465169229701263),(1657,819735406262214710),(1658,544755278406032920444406988938),(1659,10551947455322220896270),(1660,118211459817607),(1662,972895730300936330),(1663,19647258443765338347929626),(1664,8264825944946160115767),(1665,968389931650171026),(1666,67707778714526292569571424),(1667,98416425255046),(1668,1026938924285812871),(1669,1040432681274695830),(1670,788210208669253766),(1671,164714113796514690470278985388312387207174),(1672,684600475714592801),(1673,11806208973588706598929),(1674,118211795402887),(1675,8265082650124920168495),(1676,968361891486474387),(1677,7932816107608877383704),(1678,127008761372838),(1679,8523413693779313803398),(1680,8486326528305781686406),(1681,111829918476942290041921591),(1682,11437499272096421175334),(1683,15369691238),(1684,127558852731046),(1685,96718677547955175890878481),(1686,824246153117778006),(1687,9530122315),(1688,828762947891486858),(1689,8264866511983328624656),(1690,1121528813870399654),(1691,72846267097936696846835846),(1692,1026944424931369117),(1693,8412728729038245593245),(1694,49481848905753),(1695,127007552954503),(1696,68917073730262514229903520),(1697,75264524664623017563390154),(1698,1049465171377447046),(1699,75264044999732556740493496),(1700,1035947225669755014),(1701,87421443252359),(1702,12617969311018801094687),(1703,1008923974476701785),(1704,16106651695),(1705,11031450212346624032774),(1706,1026919682631073906),(1707,824254949143756935),(1708,788217906391621767),(1709,8412526042313250930856),(1710,810742502202261534),(1711,98967590600768),(1712,824256600088977543),(1713,788217355763310656),(1714,815247750492995727),(1715,64987511270063823201181838),(1716,36574286124867380446691360),(1717,8523143442064859005063),(1718,101716571013289),(1719,968374537145409671),(1720,824250002012627091),(1721,96218878623886),(1722,10469777501),(1723,1013397337601654926),(1724,9150287705671201398812),(1725,1116976276981891161),(1726,75264524628598618456662192),(1727,1008892084679827514),(1728,788217355763310608),(1729,788217356300238983),(1730,968370137823658119),(1731,7932924197847889428614),(1733,37782510941183411468107802),(1734,8412683687543608770707),(1735,7932924197847889485967),(1736,569488992394374353920775962668),(1737,68727597867098),(1738,14832705692),(1739,1026944424327389329),(1740,96768768532615),(1742,8892141388779454971934),(1743,129757808771242),(1744,65289410570967669760229521),(1745,1121528814205984944),(1746,8892357587952868196564),(1748,828762948562706598),(1749,711637467111596062),(1750,1121523315976298665),(1751,131951998918686),(1752,75263159357832243644145800),(1753,123708615549073),(1754,9150548930945954291766),(1755,1117024664621293736),(1756,7305734908138730094727),(1757,716156463526002742),(1758,1117015863091470423),(1759,16711868617),(1760,1103483076057931942),(1761,1670904189016703036),(1762,1008889887065841751),(1763,101167352152230),(1764,941344690761965702),(1765,8892357587951592669337),(1766,70428415458692594754764934),(1767,896308694488260742),(1768,918845935957803149),(1769,8412728725739174199456),(1770,37783211921949165929889821),(1771,128106460790951),(1772,1121496924677357718),(1773,720663362090942603),(1774,851281496925184150),(1775,824246703410618515),(1776,515043205641529215043431448602),(1777,702614872478982169),(1779,824246703410593945),(1780,6789226074074862731402),(1781,6752296548333794738314),(1782,788216806007496734),(1783,114360954577031),(1784,9187523484988258820246),(1785,114852565094406981989916701),(1786,564555066033151200969620537478),(1787,1116991675178483832),(1788,828762948495466634),(1789,126458199654539),(1790,12618581870388051640342),(1793,53332555817024),(1794,6715326496793754263686),(1795,96768768712870),(1796,1049431082355728518),(1797,7674638264414590042248),(1798,968375087236792473),(1799,8412728729038313152669),(1800,124806650757288),(1801,74962256293718160435437736),(1802,68915413320611904489603206),(1803,16443400372),(1804,131949516464240),(1805,85770296508509),(1806,9150404784419448447030),(1807,616568195126043881590753001672),(1808,1116994424494424089),(1809,5829869268257387700254),(1810,8412710711340798935190),(1811,103367622207080622914215958),(1812,101167351849095),(1813,7932924197298468274200),(1814,968375087236792467),(1815,1040432681274720431),(1816,11437499272096421175318),(1817,6752224486891466080280),(1818,8412526040113959207050),(1819,828762948898177171),(1820,85765866643483),(1821,10552240204141474078734),(1822,75264524642109965081100456),(1823,3039519),(1824,1292596872448065586),(1825,963853886832238615),(1826,1008905284121591904),(1827,544755279439118145865691332752),(1828,711654509138894875),(1829,702611573541429275),(1830,963857191876902935),(1831,963870386016215063),(1832,1008885483583037465),(1833,1035926881885814886),(1834,132506721845393),(1835,11437373169657520111647),(1836,11806425149670160719904),(1837,1085497268139065489),(1838,11806208974138932191257),(1839,94911671369464737698267180),(1840,126458870366255),(1841,19647110815760756311769105),(1842,1080965627274182828),(1843,8412728729038312677529),(1844,8302030247994227081244),(1845,8486213926217247629345),(1847,1085463728873529489),(1848,381162111102365694651421762979758390525960),(1849,10551749296938616569873),(1850,86441553675605619815735313),(1854,11806461196059701379097),(1855,9187505493132287672477),(1856,64683988425928083304095761),(1861,828762947891437703),(1862,1040432681274515591),(1863,12766061180315008196639),(1864,720663362091032723),(1865,788217906391629969),(1866,96768768458891),(1867,106390084321065885076029457),(1868,96768768688267),(1871,70126220951324129169359015),(1872,100617126535303),(1873,720663362090967179),(1874,9187505493131415257245),(1875,1121530463808970936),(1876,1121530462734844057),(1878,1085495068646047889),(1879,123709554950289),(1880,8412728726285708402833),(1881,963817603619627039),(1882,4888617825280942901733359482241056),(1884,30831298194872739230449698),(1885,96217938968603),(1886,1026944424662933657),(1887,72845676626462307200278561),(1888,1085491219751231641),(1889,64683988425959420795035681),(1890,64684025391514513000480854),(1891,806240551238287507),(1893,309514329630138465305336471574),(1894,279803768724115271212572344337),(1895,1026944424864317652),(1896,12765583798204147130397),(1897,708154901664426648692720926751),(1898,27381252195),(1899,96218006151195),(1900,9187564041576979857568),(1901,87971601784967),(1902,66498926925102680015872140),(1904,11843327642267988451354),(1907,7896026205551489368087),(1908,8892357585753643548848),(1909,123709823778905),(1910,132506722246832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360860,get4 s2360860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4422a844b1a85 0x273c243858913da 0x7640f280e911be 0x14b410387da93db) (w 0x1e0c2c38c5f0f6e 0x3acc40f81e511be 0x3acc75f881e944b 0x1edc24c85d295c3)) (q (w 0x2894570886d05e6 0x27b417681e511be 0x174e45a80e903b2 0x1f6c0d181fd0ffd) (w 0x7840ef89d71a5a 0x237c7408ec30f6e 0x25ec759881f03ca 0x7642e988e30d12))) (q (q (w 0x34ea4bdc8b501d2 0x8043ed87ff1cd2 0x79407488df040e 0x35da4f6c1d9116a) (w 0x207c074813f013a 0x1a240ec88b51d66 0x1e6456188e4944b 0x1f6c1c189b30dea)) (q (w 0xebc4f687b7144a 0x27b62a688b5113e 0x3a92512c3910ca1 0x1edc3ff85691b2e) (w 0x28943ed820703fa 0x3acc40f81e511be 0x21b47618ec48f6f 0x239c4f682ed05ea)))) (q (q (q (w 0x3acc40f897b0f6e 0x79407488b50d12 0x23a42e988e303b2 0x5b60b680ce81d3) (w 0x7662a98b3b1ce9 0x174e4058643101d 0x1fda3dbc3750791 0x128455b47db86ea)) (q (w 0x24b42a988f690db 0x25ee1798aca91bf 0xbaa31ec4a10c79 0x110433b49ed8156) (w 0x28961b68cd90e12 0x201c565c60b1011 0x2cce49c81ce95c3 0x2cee1e783d309c1))) (q (q (w 0xb4c5c6c2e90739 0xb4e176808504aa 0xf325dec2e30739 0x33261b88c7785fa) (w 0x5f266cc60f0739 0x288c5d94cfb852e 0x4c436d4a238262 0x183c47846db8de6)) (q (w 0x34ee0528ad89a5b 0x24826a1c5530ce9 0x22c4e44d898c1e 0xb1c15f8da29b37) (w 0x366e1798d9a858f 0x1dc2214c4290095 0x17642e24da78942 0x37fe28187d69bcb))))) (q (q (q (q (w 0x19ac26584250a75 0x154c39344258cda 0x177418886329c03 0xc141734e698916) (w 0x39d630687e69cdb 0x2e5655d8b950fa5 0x2bc655d8af10fad 0x1f2a3a1c5530e85)) (q (w 0x39de26b8e4f024a 0xba273cca690739 0x3a061848e7b84c2 0x19b271ac00f1c69) (w 0x19f434f4e838726 0x1c3c1f74e85826a 0x3a1e1b58a9087df 0x1eba6aac9111aa9))) (q (q (w 0xd82744c7c506ea 0x154c3dc4e9b8466 0x36ac4184e9d8f8e 0x3aae2a681c69b57) (w 0x3ace40483bb124d 0x3ade404818711e5 0x1bcc1d182d10795 0x3afe35989370dd2)) (q (w 0x2a4e56e8a931a45 0x3b0e4188dab1959 0x1b9c4f78799180d 0x3b261338dc69d8b) (w 0x268416b82d91985 0xb661d781991d7e 0x3b7e2cc85950cbd 0x19ba5d4c5531751)))) (q (q (q (w 0x4c44444ee38ba2 0xa0434048d991b2 0x110461142818cf2 0x221a611c6710cea) (w 0xb544f34887861e 0x279e0e88a790d6a 0x50c04c826f1ad5 0x240d54d6b807e)) (q (w 0x122c4434ee5800e 0xb2e1d382ca910f 0x702777c1991101 0x43c0bb4ef180fe) (w 0x3a6e11b8e9a9de7 0x7e444c82d91111 0x326e1c68c9a9deb 0x67a77bc077019d))) (q (q (w 0x20a20cfc67f0d4e 0x8343d346a78c1e 0x4e439d4ef9840a 0xdd428086649df7) (w 0x3bfe32b8e829dfb 0x37da3edc7db1019 0x2dda780ccdb06ea 0x4440bd4b778346)) (q (w 0x4440e44f038a5e 0x3c1e3008be49e0b 0x3c2618e84a10c7d 0xb161de82c50381) (w 0xd5a785ca110efd 0x1a0a786c255022e 0x21a20cdc19b033a 0x22fa787c8bf0c1e)))))) (q (q (q (q (q (w 0x1ae40e94f118c1e 0x3c560f687fa9e27 0x311278bc5550ff5 0x25247834c4589ee) (w 0x1744337852f1902 0xaec71a452f8722 0x15544f48cf69e0f 0x22c44d0883093d3)) (q (w 0x7660fb81d899ef 0x3c663f3820b1181 0x3c6e0fc81f30fad 0x3c760fc820b0f95) (w 0x44007800b1095 0x14544574f1f91de 0x1fb428a892c9e43 0x3c8679087d49e47))) (q (q (w 0x23a2792c5631019 0x24b2793c7ed0a06 0x8243e54f259e4a 0x7cc3d24f2983ee) (w 0x1f92794cf290f52 0x7fc4044f2b8a06 0xcf46e34f2d8fce 0x14ee32b853a9e5f)) (q (w 0x214446787951239 0x23e23cac8f11242 0x66447c4cf799ee 0x6643d84f319162) (w 0x7440e6808b0f72 0x5340aa82389e67 0x260e21a89829e6b 0x349c5ef83f71301)))) (q (q (q (w 0x3b221fbc5a307f6 0xfec27949818492 0x3c0058e1497bf 0x1fe40c388a09c2b) (w 0xa0e14183849d93 0x9ca1c2c1391681 0x25144004b41806a 0x183c3ca4f3796be)) (q (w 0x1f9c28188e28f2b 0x28ce0d18a329e73 0x3cee3ea8503113d 0x3cf63e485030ffd) (w 0x3cfe74d826f1a61 0x30aa581c08f1605 0x54c0f04f41829e 0x28c4c24d8f9b1e))) (q (q (w 0x382614b8e089e87 0x1b62164c2c908b1 0x2b46f64459804a 0xbde16682f68db3) (w 0x346a0ebc1d71c45 0x4fc7194d1b8282 0x388e1a78e769bdb 0x3222719c2111d45)) (q (w 0xe2c6f84c8987c6 0x324e1ef8c929be3 0x30826eec3431bb9 0x165c3b14c218b2e) (w 0x33be10d8cee8ec7 0x366a6bec3dd1af9 0x7d47314d9b83ea 0x181e12786069cc7))))) (q (q (q (q (w 0x372a0ebc0f103ad 0x107c6494dcb87be 0x324e3168ee8883f 0x12f2303c30f0c0d) (w 0x7b44f444bd840a 0x53c0a4823483db 0x234c61388c893d3 0xbc6814e77879e)) (q (w 0x15543d34c35986a 0x63c6704ee98f72 0x3d16157839e99c3 0x2d7a7a3c5ef0b8d) (w 0x1b9479f4f498242 0x3d2e719884e9e7f 0x14f62c58bdb0a79 0x227a7a6c14f158d))) (q (q (w 0x63c4074c3f987e 0x22842ae87f89e9f 0x15a476e85869ea3 0x3d4e0f787a69dbb) (w 0x3d4a5b0cb610f95 0x317a7a9cb6103ce 0x23227aac5870a5a 0x63c4784b3b9676)) (q (w 0x14044514f57900e 0x17b433d489f913e 0x15742e94f5985ce 0x19cc6c986770ce6) (w 0x364e0528dfa8ba7 0x37262c58dc90301 0x23a6483850111d1 0x119a6bccd791005)))) (q (q (q (w 0x150216fcd9f05be 0x154c1eb45418492 0x23fc49e8f5b91e2 0xe827aec60b123a) (w 0x3d861da8f5f830a 0x123c6cb8b091651 0x2ca627b8c14891f 0x1ea26f9c55d1be5)) (q (w 0x3d4c5b087ef03f6 0x37dc2808e4496c3 0x14044804f53908e 0x22ba7b1c92511c6) (w 0x38e4410489f913e 0x7dc59a4f659c92 0x3a5c4b689a083ef 0x3d9e130806692db))) (q (q (w 0x206a74ac0911d29 0x1eca7b4cf1b1e3a 0x8346c04f6b8412 0x82c3e74d639ac6) (w 0x226c10587d49b03 0x3dbe1088c529edb 0x367c23382c31515 0xa8c21a80a505ce)) (q (w 0x35d45358c509ee3 0x78c520836b0342 0x31460a980ad1bf2 0x3dce3a8860b0e99) (w 0x3d763058f5d1241 0x23cc1d78553193d 0x26747ae89270fce 0x7827aec5711332))))))) (q (q (q (q (q (q (w 0x3dd60f2813f1ac6 0x2dca7bbc1471481 0x3d6c48e4b738136 0x350a7adc60b1242) (w 0x20aa5e3c553178e 0x8140fc88091bbe 0x1d444798bc703ca 0x249c70c83af1ee2)) (q (w 0x24d44cc899d1eb6 0xda407d8c6a9eb7 0x18141c480109ef3 0x28e407d83e71c1a) (w 0x3dc41f889091482 0x98427985910c16 0x51c27b84ef1ef2 0x3d6c28080e91eba))) (q (q (w 0x29144154a41926a 0x1d442a380f90332 0x350c3cb8f7113de 0x38641d788f30aa6) (w 0x290446089271156 0x3a40a384ef093a 0x24d47ad84f70a02 0x24c6fd4a419eba)) (q (w 0x1c060a387009eb7 0x12ea77dc13f1df5 0x3dac3eb4f5d8126 0x7946f38b2d1ed7) (w 0x41410d81769ef7 0x1cec77d81dc9efb 0x7fc3eb4f7f8f9e 0x68c0f087fb027e)))) (q (q (q (w 0x206a0ffc06503ca 0x10c422d4f159e2a 0x140427780e89f03 0x1c043e74f8389ee) (w 0x4fc3e4470181e2 0x3bec3e74f858346 0x12dc38a4f8781e2 0x1f3a25bc5490a8e)) (q (w 0x86c0df4f779eee 0x11a439e8be09f13 0x338c2a583e913de 0x105a5f0c67b085a) (w 0x1d243a086fd12a2 0x187c30d8b6e882f 0x388220bc4170afa 0x3ddc74d8241048a))) (q (q (w 0x2dbe78b88b68c37 0x3c5410281f90fdd 0x22fc0fc882899c7 0x3c561058f7e9c43) (w 0x2ace0bd8ab302ed 0x3c5e42081f90e75 0x36064208f751b01 0x322a7bac1491489)) (q (w 0x15c6874c8b8d1e 0x25142a486650036 0x1ae44f789511346 0x1cf43a083ab0752) (w 0x6642bc8c9f0e92 0x18dc2da4d0f8706 0x10b41f483a50a96 0xb9c23384690536))))) (q (q (q (q (w 0x15f417682d308da 0x27bc3ab89df079a 0x1e1c3c786fd0d1e 0x16d604286650f22) (w 0x1d2432386a51ce1 0xf423c857d12ca 0x1a4c34d8685010e 0x1b041ec870b0e3e)) (q (w 0x16d42e685cb0e0a 0x6644d189450036 0x343c2a785510706 0x257438e83e6807b) (w 0x2844d643d99472 0x16d6520898a88f3 0x21ba31bc20f1bcd 0x1bc39946938c1e))) (q (q (w 0x11602280d08e3f 0x1e52349c69311e1 0xe7407487338a02 0x54c16c88288eaf) (w 0x22a41ce8d211242 0x1d5c3c7c60f117e 0x31da3abc00d073a 0x89c0e147958702)) (q (w 0x119c5fd85f690df 0x25961518435014a 0x1d5e2da85910eae 0x3d9a520c60f1151) (w 0x26844164bfb8616 0x190c1d78bc698ef 0x24747b3c9211ce3 0xe7430788bf1152)))) (q (q (q (w 0x5343d58f829eef 0x3a47bb860f0e9a 0x1cce1ce87570e66 0x20f43a78e7113f5) (w 0x16ac32f47ab9082 0x1d0450f8951184e 0x190c2a985790e7a 0x140445488ad1162)) (q (w 0x1e8c55886389ce3 0x15e45b5873d0332 0x2e662168b989eef 0x293439e854b0afa) (w 0x2144d086b3126e 0x3ddc6d5819917c2 0x3dde25083e90b5e 0x33dc0cc808517c1))) (q (q (w 0x1cf42bc85531b56 0x309c3958a1f0d72 0x14043d58f751eee 0x12843ab87331ce2) (w 0x3d9c45f4f7f81d2 0x3a473885011efe 0x19dc21e85769ecf 0x251409789a117a2)) (q (w 0x20b435c89ef0f32 0x3dd43a4873d0e7e 0x24ac2a983af0af2 0x39c47b388c310b2) (w 0x3a428087ab01b2 0x15d22bbc7570e66 0x197c33185a506d6 0x1d043d189510aeb)))))) (q (q (q (q (q (w 0x190c2bc8f678e7a 0x22b44588f7f8aa6 0x15c7424f8b9152 0x2f4468789450036) (w 0x231c43088d719ee 0x3dd47b386431562 0x53406c84d7069e 0x1cf44f787490d72)) (q (w 0x15e43a089511dbe 0x22fc66e89209d0b 0x15e439f87991d0a 0x2b9a66ec14d1f16) (w 0x1fb451c83d91292 0x184c67b803d010a 0x218448c891701b2 0x3644332403d91ae))) (q (q (w 0x1fb41d083830756 0x10c42a583d90c6a 0x3a1646b8919085a 0x364434383810cc9) (w 0xbe41e546478c8e 0x11d438586470756 0x3a14233809f0f8e 0x11b446b8861122e)) (q (w 0x1bcc39e857d0aea 0x1ba4526877912a2 0xf435986b5126e 0x231c7ba8dab0332) (w 0x15542a885531242 0x5347c58cdd0a9e 0x252430086308aeb 0x327c3f48a3907b2)))) (q (q (q (w 0x30a41d7855305da 0x15d446189111256 0x186c2da814d1f16 0x15d62bb87330eae) (w 0x1a5418386030c5d 0x229c79089b90712 0x33761d78aa08c8f 0x357a742c5530c86)) (q (w 0x1f5c1c483d90c0a 0x26d41ec4605917a 0x2464791838910c6 0xdac28a86051d0a) (w 0x1e645ba46058b22 0xf246aa86f5060e 0x26e42a983af0712 0x230c488892b0fd2))) (q (q (w 0x13cc28a85b50c0a 0x191c1b5814d09ee 0x3de4716826104a6 0x3e0c27984a901f6) (w 0x186c0a6857509ee 0x16d439987570aee 0x15de42989a08aeb 0x18162c889651095)) (q (w 0x191e2da8d2d073a 0x1cce185826105c5 0x36a23abc60314fd 0xc9c1ad830b04c2) (w 0x5f410d804a936b 0x12ac1ee84c302f6 0x26d41af80fd04c2 0x4e46278a89020a))))) (q (q (q (q (w 0x310c1b583830fba 0x15c447c8643075e 0x23d445088ef116e 0x191c3ab80e90a02) (w 0x15d42da8d2d073a 0x181630285b48c8f 0x310c1b589b506c5 0xebc47a814d11de)) (q (w 0x26d645b88a111f2 0xf644dc8601160d 0x35ec279871d1472 0x5343ab89b509ee) (w 0x16d432386930c0a 0x1d322bac57511de 0x183c48e46058c1e 0x1f0c02287e88c8f))) (q (q (w 0x26d61d785ce808b 0x2ee253fc21b02f5 0x10740be4b7581f6 0xbcc3df441d8832) (w 0x1eae3d5884a9773 0x37ea627c4a11b15 0xe72696c57500ca 0x34b400686930f1e)) (q (w 0x1a4e2c885b512ca 0x31ec13d82b5045d 0x30a465d8b4d0ede 0x230c487892b1016) (w 0x128437e868f0f32 0x15e45b587490e7e 0x313c463478f9aea 0xaa41174c4f9186)))) (q (q (q (w 0xf241d083a30702 0x193c3a486fd0d1e 0x2f1c2bc85cf0b32 0x31ee61483af0aa6) (w 0x136c042898d0e55 0x20c42508f7717c2 0x313c63d89211256 0x60c738878f0342)) (q (w 0x283a3c7c0e901b2 0x228432183af12fe 0x263645b88f511f2 0x3c407b834f0f1e) (w 0x1e3e2ba86930f56 0x22fc4618f7f118d 0xd3c63d8f8a97c3 0x15441d58d90989f))) (q (q (w 0x343c73e86630cca 0x24dc3f689510de6 0x4401e83890d6a 0x20c41b58261035a) (w 0x31441b18369034a 0x22c4307839d0eae 0x246443088d71256 0x2f8462789171242)) (q (w 0x3dc06c81830b6a 0x1a4c3d580f10f1e 0x3dc078898d0aea 0xf634985750f56) (w 0x1c047c180f90c35 0xf4280851501d2 0x173a01ec5750d26 0x25343a44575876a)))))))) (q (q (q (q (q (q (q (w 0x107620e84028c37 0x1a4e106820b0f49 0x7947bd813f165a 0x1c0478a88408e03) (w 0x7940e58c5303ba 0x1e3e3078e208e03 0x1eae01e839d0e02 0x784102820b1f09)) (q (w 0x7fe0f2806503fe 0x3e1c4a6c09d03c1 0x2104106820b0026 0x26360ff81cb03ca) (w 0x814106809d0f4d 0x3c40d081e11e22 0xe7401e81e5131a 0x1e3c1ce47ab8f56))) (q (q (w 0x3d723c7c03d0f56 0x18141ce47ab8916 0x2cb61028768931b 0x1dc048848b01a5) (w 0x26941868ce303ca 0x35143174be18ae2 0x20cc23483d91eb2 0x22f41ecc09f0916)) (q (w 0x3c5c2b889a5061a 0x1e3c3808be11ed2 0xf62317c5b5007a 0x3da431781f9104e) (w 0x3c5c2b889a5061a 0x1c042da878f17c2 0x80c3d943d9807a 0x26c317cef90ff6)))) (q (q (q (w 0x360407881a103c2 0x3c5a0ffc1e503fe 0x27c06a47019826 0x13bc51c89b902ea) (w 0x5d61868e2d09ea 0x3544dcc0470805 0x79404f848b08d2 0x15c44d2830d1ed2)) (q (w 0x94c2cf8e5a97c3 0xc3427a817506d2 0x3dc07880f917c2 0x3da44d2830d0e02) (w 0x7942b883d903fe 0xf62da878f007a 0x5d641381f91179 0xf448f860f10f9))) (q (q (w 0x7fc23c8d9283ff 0x7fa129c03d0ed6 0x3292129c2531eea 0xf66473867b0942) (w 0x7fc2c889650ed5 0xf620ffc03d0b6a 0x1adc39a89a3010a 0x140c1c343d98332)) (q (w 0xf245b582b504f6 0x154c6488cbf0cee 0x20bc0cc81f9075e 0xf6437d879f125a) (w 0xd3c47384a1115e 0x24a44628253105e 0xe821c3c03d11ee 0x1bec37683c917e6))))) (q (q (q (q (w 0x151c594857887b3 0xf6439a89df08f3 0x66449683af0aa6 0x7e41c3814d115e) (w 0x7fc4628253105e 0x6a20ffc03d11ee 0x2af468942538426 0x34542578b0a870f)) (q (w 0x2461a47018012 0x21f60568d0c8f1f 0x11a2473c6091b3d 0x3634579496580d2) (w 0x13240bc49a395ea 0xda409f839a9617 0x90411982371d36 0x167c3154b29848a))) (q (q (w 0x28c25d4be18b3a 0x33f411c8d1c8977 0x26025e2c3fb178a 0x2a7c3394bf3908a) (w 0x30d654a8638953f 0x26ca627c18315b9 0x10c45844c518dfa 0x2c1c3008b0898f7)) (q (w 0x2b9428f8c7b1402 0x343e7118ee699fb 0x2804696c4351789 0x387c58f4d458d9e) (w 0x35d610087a4963f 0x1e9a615c1511855 0x1f226c0c1fd040e 0x9042f14d759aea)))) (q (q (q (w 0x8e469f8d8d8466 0x190c5504d919a7e 0x81c0094e1f8776 0xdac3208aa09c47) (w 0x319a738c66f0cd2 0xe5c5414c6787fa 0x1d4273ec2510496 0xd1408a4e858146)) (q (w 0xd2208ac17902fe 0x36046ba434987aa 0x2bc657888829aeb 0x13ca6c0cf4f11f1) (w 0x1e9a017c02f0056 0x151a3d3c1f503d6 0x25143978edf8332 0x1f7c72888228e5f))) (q (q (w 0x7e445b4e519e52 0x3c5639a83d89dcf 0x2002773cee71041 0x206a794c82103d6) (w 0x79e3fd87d703ce 0x2dea7a7c1f10f91 0x22da5bdc18f076a 0x84c4f24d119a22)) (q (w 0x47c49d4f5999a2 0x81c3dd4f679cba 0x23aa349c6930fbe 0x180c6ae4ee79dce) (w 0x3dde31986310bba 0x3dee188830f1e3d 0x2c1a3c9c4510f25 0x3c7a228c45108aa)))))) (q (q (q (q (q (w 0x177464b4f7f8bba 0x3e1e2028cd0992f 0x1efa194c0f30651 0x7ac7a74f8b8602) (w 0x3e363cb8d429e9f 0x3e3e24a82210b15 0x22e440181eb1045 0xc3424b4ce399c6)) (q (w 0x41409d8178892f 0x3e4e1be86809f23 0x3dae3498f6b1171 0x23027cace490741) (w 0x2e541e64995932a 0x1f2c0fe87ee9f2f 0x231a0f3c1e71e9e 0x31627ccc80f03d6))) (q (q (w 0x9b46674c599b32 0x37961318de4999f 0x1006200826d0b8d 0x125624a82190b15) (w 0x3e6e3f782010f51 0x3e7640482051201 0x3e7e48281f9105d 0x3e8644581f9102d)) (q (w 0x3e6a7d1c5dd0c55 0x162c24c87a78f4e 0x2b143b74f9b83ca 0x2b145614df39be6) (w 0x53411a4ac58742 0x2aaa7d2c3691ade 0x342c1b4836b0632 0x1ae40e64aab84d6)))) (q (q (q (w 0x3ea6173839c9f4f 0x343e7278d0f102d 0x2922727c2130ff5 0x15745bd4fab876a) (w 0x3eb60f787b296f7 0x9d27d7ca1b09c1 0x27cc43f4fb1805a 0xb8c67882e69f67)) (q (w 0x7344a28e4a99e3 0x36943c9856e9c97 0x1e3e015878e9f6b 0x385a7dbc02f1789) (w 0x385e5e08ee3068e 0x1c2a7dcc55311e9 0xe5a286c50d0a26 0x24e46474fbb868e))) (q (q (w 0x1aec1ce4fbd9342 0x39641e4836b05da 0x37043364e598796 0x2ccc6894fbf8716) (w 0x24c2344b33830a 0x3f0e1938e2c9f83 0x29da53dc14d14f5 0x176c5fa4a7782aa)) (q (w 0x1f0a5fac66f0cda 0x6140e74fc58602 0x3f2608c86849f8f 0x3a9a7e5c28d0a81) (w 0x5626e0c38b1b82 0xa027e6c007001a 0xe3414c40198032 0x2d42140c2670baa))))) (q (q (q (q (w 0x2a4214ccbe50586 0x180c6d14caf995e 0x58c06e81cc9f9f 0x2f341b340dd8232) (w 0xe44279866f0836 0x6843a74fd18a52 0x352c7eac1dd1fa7 0x18344914b7796ee)) (q (w 0x8345bb87c29faf 0x82c3f482051016 0x2dde0f281f9105a 0x4dc09e8e330e9d) (w 0x1fa440587c316ee 0x82c102820d105a 0x4dc3a74b7783f2 0x183443d4fd9827a))) (q (q (w 0x2dde5bb88c29fb7 0x5e27eec0c50391 0x23d20ddc5870376 0x12044e54fdf8332) (w 0x33440fa882d1397 0x240c48882011016 0x3f863e188c316ee 0x3f64030816d1d5d)) (q (w 0x27424481df03c2 0x3f845bb890303ca 0x5b60498ef680c3 0x20b40f58cef1015) (w 0x24447f088c300c2 0x304a030cb771206 0x244475e4c13801a 0x240c03081e50b0e)))) (q (q (q (w 0x240c0f2858916ee 0x1d3a030c06116ee 0x26a474980f11b32 0x20b45bb890303ca) (w 0x1fa410387c303e2 0x3bde46182ed00c2 0x12643c18c931eb1 0x3bdc43d82f51246)) (q (w 0x7c4416891105da 0x81c3e18b771206 0x1843f481fd1016 0x10645b84ef79186) (w 0x15a46688d97092a 0x20b45bb89031222 0x202c10387c303e2 0x230c03087e903fa))) (q (q (w 0x3d643c18fd69eb3 0x2ddc48181f1105a 0x1843f482070f86 0x2af44d94fe19186) (w 0xbac14d892b075e 0x1d3c44a803106e6 0x3c46f588ad0306 0xe7404d89a91d26)) (q (w 0x1f0c0f28ef71fc2 0x1fa40f8882d040e 0x2ddc48188c300c2 0x161c24a8cd0957b) (w 0x1dc0d181c0892b 0x365c2678abd1def 0x202c24a8f590b12 0x81c0fe882d0f86))))))) (q (q (q (q (q (q (w 0x230c03087e903e2 0x24440f28b771206 0x2af61c48d5480c3 0x230a5bbc6b903a1) (w 0x73449b873d12ce 0x3d662a9854292cf 0x8da7f0c871116d 0x1f5a7f1c9ed014a)) (q (w 0x5544204fe583de 0x3fa601e88c49fcf 0x389c3218a211635 0x22e42ae8e4e9443) (w 0x29342a14e4f8aa6 0x9ac2e34feb8e4a 0x5440a588409fdb 0x3fc67d781d29fdf))) (q (q (w 0x152a7f9c31d1445 0x9243c24ff58942 0x3c0058df48f0b 0x3c15089fe801f) (w 0x34403182c893ff 0x2f944e640d188ce 0xb26241894907ce 0x37d61768a3515d5)) (q (w 0x270e28389c30acd 0x3fde3eb81251105 0x3fe615b82af0745 0x2b3a578cb9515e1) (w 0x3c44204ffb863a 0x3ffe18e83589ffb 0x1a1a800cbff0a8d 0x176c319500385f2)))) (q (q (q (w 0x15de0cc85768bb7 0x392e79b8e4b1141 0x3cde004814f18d5 0x401608f81f11429) (w 0x38d27b3c1f11ecd 0x142460e50078542 0x10bc38d829e983b 0xaac02e843b085f)) (q (w 0xe941d08edf0a96 0x1dfc3be868f0e6a 0x39b2155c1990c7e 0x7c459e471b8542) (w 0x402624586309cdb 0x402e04b803f01a9 0x3d566e58cd11ea9 0x34e62c58d390b0d))) (q (q (w 0x106020814313b9 0x73a4eec5530af1 0xc34804494f929e 0x403e24280cea01b) (w 0x27721a5c3430695 0x3eec3374b8f971e 0x24dc0e746698cd2 0xb9c7d882e29f77)) (q (w 0x3e3e2998f8e9f63 0x27b2808c5550a91 0x9fc3ad501384da 0x1d6e10e8f5484ff) (w 0x18ac17685c912ad 0x1d2c36a49578c62 0x38c432e8d228e97 0x1cdc37181311a9a))))) (q (q (q (q (w 0x1284398877b1432 0x40564f6839c9eab 0x405e27c84ff0e15 0x4066379878716b5) (w 0x21c280dc5030af9 0x4076281857d1456 0x224a1c3c3ad070d 0x63c8084ba5974a)) (q (w 0x407e6498588a023 0x2ab2810c64317f1 0x9f400b82b1066e 0x5941e680dd02c6) (w 0xbf47c9401783a2 0x3761e583c905f2 0x9f62388475146d 0x11a4158c41910e5))) (q (q (w 0xac42c5433788ce 0x106623384690b12 0x2f401281710091 0x10ac2e28469050e) (w 0x175c1f9858b0cde 0x7e446040258a62 0x151a05ec9010093 0x169c31f4171982a)) (q (w 0x1b5c38783230c42 0x6640cb8ccb0cfa 0x1374094812f1a9a 0xa1e613840b0942) (w 0xc5a00bc0170791 0x102e03382eb0122 0x19ba215c93b0791 0x5543a845a78f1a)))) (q (q (q (w 0x182c47846d7829a 0x1e3679488b68e1f 0x122404f83371d5d 0x309c2508fea9277) (w 0x122449d8588982b 0x3ca65ab85849277 0x3e4e45783751135 0x24747f5c60b1245)) (q (w 0x3abc2188b56a047 0x248c0f58c08a04b 0x230440488f3124a 0x409e306882b124e) (w 0xa94814c5b70bed 0xbb4813830f1912 0x27344a38535073a 0x12245ed8cef204a))) (q (q (w 0x3abc5ab84550a46 0x24ec04e809313ae 0x23140f5880c854b 0x122415284669277) (w 0x1843ac42a5a04a 0x22aa813c895105a 0x22e2815c8f30332 0x27d47b04f1b9e36)) (q (w 0x40be50b8e30a05b 0x1ac2ef503189be 0x364a819c0ad16d2 0xe2c6fc9033135a) (w 0x119a819c249015a 0x40de05690358bea 0x375c81cc5f508d5 0x2b481b862905d2)))))) (q (q (q (q (q (w 0x177c6eb8bf6a06f 0x1744819903705d6 0xb222efc249015a 0x2e6462d42c98c02) (w 0x23925ccc1991686 0x45c0429033930a 0x40ee306839ca06f 0x3b8a81ec3a9047d)) (q (w 0xdd43f489291902 0x40fe488836b06e6 0x244408b81312065 0x129e22484a6a067) (w 0x22526d0c21b1b41 0xbac1ce504184d6 0x45c27b8bdea087 0xdcc08f8a78a08b))) (q (q (w 0x409e0569026a08f 0x5dc0bd842715fd 0xe341c48f1e884f 0x3f760658fdc95ff) (w 0x562649c9311925 0xd6a0acc5211d52 0x7c478d5049860e 0x3da43ef88231e37)) (q (w 0xf2c4f58d429ed3 0x412e306890093d7 0x3344590821f12f9 0x37462278dd092fb) (w 0x3f864618fe11169 0x16062348581150d 0x12ba826cf391201 0x3acc1e544af898e)))) (q (q (q (w 0x12bc336504f9182 0x56433650519762 0x414e6d5882282b3 0x2be20bac17511f9) (w 0xe441f25055886a 0x3f1c41843e59506 0x3e5282bc8b1101e 0x208c4758f4913ea)) (q (w 0x228c3ef88db1006 0x3d262448ea491b7 0x78282cc12509bd 0x416e05689d501e2) (w 0x364c82ec2a314d1 0x417e05681531bd6 0x1126235844908d1 0x2f0a816d02d16bd))) (q (q (w 0x350a5a0c2731682 0xe845e1cedf0c6a 0x1acc3748a4d0f32 0x41862a989a10332) (w 0x2f32831c09f08d1 0x37b456345bb8b76 0x1c3d989a50412 0x14042bc420983ca)) (q (w 0x419605481e2979b 0x772833c5dd0c65 0xe341af5069842a 0x2982835c14304ca) (w 0x9945a04fc19f82 0x3c4e789872aa0db 0x1fec40d81e90f65 0xf8464441e98f4e))))) (q (q (q (q (w 0x3bee0a18efa9913 0x3c6a012c4810049 0xf7c6be4f1b82b6 0xe161c4838487bf) (w 0x37b26bec1a11edd 0xc441404ded9f0a 0xc461088ef68503 0x411a152c2210549)) (q (w 0x18b46494ef783e2 0x2c1e5f08b069927 0x33f2641c5a11905 0xf6c2284cfd890e) (w 0x8b61168a9688a3 0x2cca54bc0fb09dd 0x165413f4b3383d6 0x16560038fc084ff))) (q (q (w 0x2c6224ac2110929 0x168458f4b198b42 0x12de2cc84b6963f 0x119a512c3c31449) (w 0xf27b7c489013a 0xf8c228403d8cb6 0x3ce0798a9687c7 0x73a228c1471fa1)) (q (w 0x250604582f31282 0xe726c1c13d1b05 0x14046b44f85946a 0x2b4656888169f83) (w 0x31fa169c2d31cad 0xde46b44c7f85da 0x24cc22984669fa3 0x411e0c7880288a7)))) (q (q (q (w 0x1f72837c4a10e5d 0x25a441550718242 0x1f0c61787e8a0e7 0x21b44175075905a) (w 0x106c2dd50779042 0xbc465f86be8837 0x16ee7b688a285e3 0x79a35fce2111fd)) (q (w 0x2222710c1e50386 0x22627b6c7dd023e 0x241c49687ed155e 0x70e16281c2955f) (w 0xb163ea8383115d 0x206a83cc5151ad1 0x208440c883118e6 0x3ec61508fb0a0f7))) (q (q (w 0x38ee71d8ec9039d 0x20aa5dbc285176d 0x3e7c46240bd817a 0x3e7e568882e9d93) (w 0x24927c9cf931101 0x41f644988c106ea 0x1ea283fc375191d 0x420640d882b0602)) (q (w 0x25747c8507ba0f6 0x421613a82e8a107 0x249a843ca6b14e9 0x4122844c7ed2032) (w 0x3f8c17550498616 0x422e1088f409fc7 0x26aa5c3c3af170d 0x423601080e300b6))))))))) (q (q (q (q (q (q (q (q (w 0x4e468382a31fc5 0x3f8e6858e2f04d6 0x3da4847c5031c01 0xfba848c7d71172) (w 0x141c38a86c10002 0x28642a5887109c2 0x1ad42ab8559149a 0x6644a2872f0d66)) (q (w 0x28fc6ed88408003 0x3aba6edcddf147f 0x2cc42448f6f1a82 0xc42fa82ea9663) (w 0x416c5918b371082 0x231a59bc0ad03c2 0x954461831d1f56 0x68c53e889b0ff6))) (q (q (w 0x220c59b80331082 0x77c0c1905b20be 0x2cde05681e1022e 0x285e1ac8a1709c1) (w 0x26940f282091bb5 0x22e43d982030ff6 0x82618c8a268407 0x16462c685910c7e)) (q (w 0xc5a6a0cbe10eb5 0x2b456c8d9f0586 0xa845db831695b3 0x2b40f080cb15b2) (w 0xa8c07c81a895b3 0x304c01a82349bb7 0x424e0568a3505d2 0x2b401a8ddb05d5)))) (q (q (q (w 0x12b26edc0f91ee6 0x12b607c8213151a 0xff484980cb1bb6 0x3e47b98033158e) (w 0x425630589209bb7 0x376c81a5097924e 0x2b47b9803505d6 0x54c56c4ddb81f2)) (q (w 0x12ec21a8d9319ce 0x424c6ed800700d6 0x12b256cc0f9015a 0x784108858109e6) (w 0x12b40a884b0895b 0x2c8c21a8f730352 0x2b407c8ad917ee 0xc7449544ad926a))) (q (q (w 0x16061d183a5075e 0x1c8a6edce1b1255 0x1eea391c4cb1262 0x18bc40188b90402) (w 0x386e843889a8c5f 0x3e8a81ac30b20cd 0xc144d24fa38c02 0x102e151840aa0cf)) (q (w 0x19dc65f82b50d01 0x424e1e583c904f6 0xe7c02c82a90459 0xc11650998742) (w 0xcd42cc8773045e 0x1f2c1c1882e8007 0xcd60a98e2a845f 0x258a159c40d0565))))) (q (q (q (q (w 0x258e1f8894912ca 0x36ca4b2c4451389 0x12246e949c5a04a 0xb7c1ce4b219642) (w 0x112c3c9860f1c57 0x2ed64148583176a 0x2ed65da85211399 0x129421f80531355)) (q (w 0x1dec31f81b50a92 0x16c412e86ad0e6a 0x1dbc56786ed0dd6 0x206418e8e49076a) (w 0x1fbc410866d06d6 0x321c1f38cd309a2 0x15340f28831105a 0x2ed45888583139e))) (q (q (w 0x20a44088827102e 0x1bae6ce8f7684bb 0x2e6c2338fc30db1 0x2b3c2188d46959f) (w 0x97441386eb0716 0x2d3212ec82919b2 0x1bae40d87ef03ce 0x2b3e2e887231909)) (q (w 0x79c72c87610de5 0x148429a8931103e 0xeec410854d09ee 0x20c466887ef1036) (w 0x209c567882b105a 0x1bcc76286f4976b 0x371c1b583910dd6 0xe741358fbf1032)))) (q (q (q (w 0x20ac41687ef0c1a 0x33444108acf176a 0x1baa5dac8271062 0x1bae40d87cb0706) (w 0x39c118874b0645 0x41dc81085470c72 0x39e41788210942 0x39c40f814717bd)) (q (w 0x27bc1a785a306fa 0x20bc56187970f46 0x20aa191c81b0776 0xbb430e87a71d5a) (w 0x19841e383c90b92 0x39c291881e878f 0x1bac1e3837d0646 0x1bf44f787a312a2))) (q (q (w 0x2b0c3d087970f3a 0xeec1a785a31562 0x20bc41887ef1036 0x33442a68bb5105a) (w 0x280425540e7904e 0xc8e2628b17034e 0x2b7230ec5211745 0x392443f874b93e6)) (q (w 0x14d47574bb5876a 0x32160f287a703ce 0x207c2508bb51031 0x37ca30ec7ef0c3a) (w 0x20bc40c881f863a 0x20842a683230c3a 0x20b440b8cd10fde 0x39e413883101ce)))))) (q (q (q (q (q (w 0x273a191c4a11025 0x305c6ea84f703ca 0x182c4158f9f1036 0x1fbc41888210a9a) (w 0x20bc073882919a2 0x187641688271562 0xa5c5fd8efb02f9 0x30241768eed0bc2)) (q (w 0xf9c5ab84d31f36 0x1bac1e383e306d6 0xe7441586fd12a2 0x183c30587a10f3a) (w 0x187440d83bb1586 0x20842a6882f1562 0x209c66887ef1062 0xf1e0738829105a))) (q (q (w 0x39c268848d04b9 0x3aa212ec827078e 0x21cc663461d8722 0x39c41385211262) (w 0x301c40c46eb878e 0x1bd437389ef0f32 0x19b41b583c90de6 0x97430e81e70dd6)) (q (w 0xeec1e3882d1042 0x20c466887ef1036 0x39c414896f104e 0x39e0739072976b) (w 0x2fee07386eb139d 0x1b9c3798a5d0ee9 0x79440c8e4915ba 0x97437583bb17f6)))) (q (q (q (w 0x2ed440b80e71036 0x20c4410882d078e 0x39e4138cd10fde 0x29b212ec60b1f15) (w 0x22f21e3c3ad1596 0x39c375c80503d6 0x1bae37588269597 0xd160bf834502f1)) (q (w 0x1fe25dac1eb0799 0x22845fdc1871c92 0x286c60e4c099c72 0x300660081cc9437) (w 0x1f7260bc5092031 0x7d43d74c1d9a7a 0x7d43dc4d3d9106 0x3bbc4444d47916e))) (q (q (w 0x20ac0f588089b3b 0x20bc28487ca9bab 0xc744e387f69c73 0x392631c8ab70b1a) (w 0x201c1ce83fb14cd 0xb62533c60b0c1a 0xe0c3fd4ead83f2 0x3bbe2f885c69d8b)) (q (w 0x12844388a4f10fd 0x241410687c4949f 0x3b1676287c89df7 0x176a164c3e10591) (w 0x1f5a2edc3e71292 0x3dde3e487df040a 0x208a7c5c1fd1005 0x21027cdc88b1446))))) (q (q (q (q (w 0xe8a7e1c13b028a 0x33445864be397c6 0x356409b8c4ca04b 0x31365b98e931cde) (w 0x426e0ee81a11081 0x20aa14bc2970851 0x10a646087c103ea 0x205a745c3911d15)) (q (w 0x1d6c7f24d3d9a7a 0x1d6a7f2c8bd0f66 0x7c40fa87a50f7a 0x3d5476f4fe59fca) (w 0x10d456d509d8942 0x42865e283fb213f 0xe7a851c6431a45 0x76a852c7490d1e))) (q (q (w 0x22da853c095027a 0x50c3eb8f69203a 0x42a645c81cb022e 0x12248548c6d1339) (w 0x264234846d0916 0xe72636c8c31082 0x267430790a994a2 0x42ae1ff8035117e)) (q (w 0x22d4420809918da 0x42ae04c90aa98db 0x31c4608db92075 0x3d3485584690916) (w 0x210404c8c6d1036 0x7947a68f68818f 0x36e60cc854a98db 0x53c83250ab8942)))) (q (q (q (w 0x60c0cc881b215b 0xd7c1c48f06a15f 0x1f5c18c814320d6 0x1ae43478c2f074a) (w 0x27b2835c29b117a 0x42c642082690bea 0xd9a859c2490655 0x50c8598f070712)) (q (w 0x1bb435b8c2f0fae 0x1ecc45e8319074a 0xa6c05582e91136 0x42ce420826913da) (w 0x22e47018a711dbd 0x2672538c3171742 0x29c4146830b1c5e 0x2ac174889b2166))) (q (q (w 0x210413489ed0542 0x11744614a71a162 0x1f5c45c85031c06 0xfa40d4820f0426) (w 0x53c7a68b23148a 0x29c2859c8b71082 0x42cc40d906b0e6e 0x27b444d87b3116e)) (q (w 0x2104055826905d2 0x42bc45b4a71a162 0x29c644d884114e2 0x9bc1ff8f4708d5) (w 0xb46354f0f9e1e 0x21045388f0f0056 0x3c3e27b8c2694e3 0x29c645a80c714e1))))))) (q (q (q (q (q (q (w 0x20a44708e6d0fc9 0x239473687e89e8f 0x3a841ce506b905a 0x42c628084daa15f) (w 0x1ee43e2886d0f8d 0x201c6a087e490db 0x3d344d250b3890e 0x351c41050b583ca)) (q (w 0x39fc3b685869a8f 0xb3449a50b79d4a 0x247c5c188fea173 0x259c48150bb91c2) (w 0x7c44174967905a 0x183c3f250bd8fd6 0x35cc1f2800aa17f 0x236a860c0ab04d2))) (q (q (w 0x430e5449087140a 0x9a41748fcb2181 0x3140df50c18156 0xba418b8def0196) (w 0xd9c19e82490156 0x9a41c58361067e 0x2944212886e818b 0xd0419e8d73018a)) (q (w 0x9a47728361067e 0x43041c58de90156 0x1f2a062c0070012 0x3cf42818f3b205a) (w 0x421c86188db1e4e 0xbb40748a71018a 0x246f48c6d05d2 0xd8418c8367022e)))) (q (q (q (w 0x1c13490c10716 0x3161348e8b0156 0xf9a19fc60d1155 0x5f4210866d09aa) (w 0x11241f28c810683 0x3141c881431682 0xd4132826f005a 0x1f9a1f2ce8b004e)) (q (w 0x1086415902b1cda 0x22a4212c5d1174d 0x1356306860f1156 0x1f9a437c36b1f79) (w 0x124e41589010926 0x1c0246dc12114f1 0x2e4e5c980071e6a 0x20ac826902b0925))) (q (q (w 0x20ac16c8a528927 0xe7430688ab11e6 0xa847df800e9d17 0x176413780ab13da) (w 0x10a279ecba70b3a 0x3cf41ce8e8b0c1a 0x16742d1876d0912 0x1c0048a71174e)) (q (w 0x10945c9826f1e6e 0x183424980e89d17 0x3141f28f69073a 0x9bc79b846d1d16) (w 0x40ea249c4251726 0x2ce2745cb93018a 0x1f9c21084a10242 0x413449188f31056))))) (q (q (q (q (w 0x2453883e51d16 0x3a41378f37000e 0x88a212c4251726 0x334c59cc4d10c3a) (w 0xf9c5888bdb0b06 0x124c2128947151e 0x2e9c2eb859d1e6e 0xd02137c26f07fe)) (q (w 0xd40138b410892 0x35841b2802d04ca 0x2a0c29a814304de 0xe447548a810722) (w 0x24e44a2402d8012 0x13dc3254341991e 0x23bc48881f10242 0x229c3f188270b42))) (q (q (w 0x14c42958bca86cb 0x325c7df89fe884b 0xe7449180ab04d2 0x9bc48e860f0c16) (w 0x2e844af846a8927 0x3fd4270842d07d2 0x3a421284930942 0x1ad450c86b3149a)) (q (w 0x10b45d0442584de 0x1fa43058ff50fce 0x293421281210fca 0x109613780e90d66) (w 0x3364249c0091aad 0x10947a381cd022e 0x1c0048a710332 0x17d45cf442584de)))) (q (q (q (w 0x2ac13489ed0926 0x20c47988b3c8a57 0x109447845318fda 0x3a41b2826f1052) (w 0xb4003800914e2 0x2904295839d0c1e 0x1096295839d04de 0x10940f290b703cd)) (q (w 0x1c53880e906ca 0x29da016c02d0012 0x94c85643658a42 0x24003802d1e9a) (w 0x22c3e3402d86ca 0xd960158ab484a7 0x9bc1c78b4118d5 0xd9401680c50012))) (q (q (w 0x10948368366884b 0xb4062826f06ca 0x20a416c88f0884b 0xff43a3495f9b12) (w 0x10965f0842514ee 0x31b42be836b0c35 0x22f447e8a830c5a 0x29dc27b8c790a52)) (q (w 0x109423e846d005a 0x3a428190be8c37 0x34ac49047479cc2 0x122c26a860f0f7e) (w 0x39842be87490dfa 0x3141ce8c6d0e8e 0x1c0048a7107ca 0x11b4137802d0c36)))))) (q (q (q (q (q (w 0x1bf469543e5884a 0xf2417682ca884b 0x32423442cb879a 0x5541fe8a87006e) (w 0x9a417480c514ee 0xb61f2802d0156 0x31613783e5126a 0x267c24284a708c9)) (q (w 0x5d401f809907fa 0x50c68a81e51e82 0x9be1c48ef28193 0x4440bc84cb1fb9) (w 0x1f415f80cf090a 0xfd429c43e59972 0x10464d80370222 0x9bc1f2800b04ca))) (q (q (w 0x3247a68ce302ea 0x79485a8099007e 0x1066368143018a 0x1fea064cd4f17d1) (w 0x123a0bac8c31b4e 0x3e3c2c585871596 0x79c29181e903ca 0x12240f4426599c6)) (q (w 0x79c291858b19c6 0x4002137cce303ca 0xf9618c8ab71812 0x338c1fac1e50b15) (w 0xf940d280fc88cb 0x1e3406b84a102de 0x14d422b84ab1276 0x7942328b570a5a)))) (q (q (q (w 0x4e4244826f01d2 0x1bac6718f99054a 0x1842a681e903ce 0x338c37581e713ae) (w 0x7ac3b440fd83d2 0x1c7c03840c7818e 0x24c5b4843300f2 0xfc15280d480e3)) (q (w 0x119a03cc4890132 0x24c15280d300c6 0x122407e8079018e 0x7a40f38ce303ca) (w 0x40ea031c26f0dd6 0x1e9c40281e5138a 0x31e3f78ce31e9e 0x182c1ce826b100d))) (q (q (w 0x82c6f640fd8c1a 0x696056839c82df 0x2c12137ca450739 0xa542f143e58492) (w 0xf413a42958b82 0x1d62144c0270512 0x1ae437183cd05a6 0x428440342d38dfa)) (q (w 0x1e8c55b44338c16 0x115e56a86f309b2 0x7940f0809d0c5d 0x123e0a1849288cb) (w 0x3922253d0870ff5 0x190c2e486151b86 0x182c403860d0fea 0x2f7c0a284328957))))) (q (q (q (q (w 0x183430587f5100e 0x35e428087ff0997 0xf5c401880d09ee 0xf5e40688031512) (w 0x67a265c5230995 0x16c0718021050e 0x309c19785471c92 0x18f4250854310e2)) (q (w 0x1e8c26587ff1002 0x19c43cb8a1f13de 0x172430686150fea 0x1fc4331865f1d8a) (w 0x151a010c6430ffa 0x150c4388c27211a 0x1ffc400863d0942 0x69c500405b8fe2))) (q (q (w 0x2e8c0cfcc7b0a32 0xfdc2c68639093a 0x1e6433885fb00b6 0x1e2450f89ef0f46) (w 0x201457080210f0e 0x203432183d70c26 0x20045fd8c008043 0x127424487ef16c2)) (q (w 0x2e8c6a281171a12 0x20142658bdf0866 0x182c403860d0fea 0x1e5c253867480b7) (w 0x190c3fc8edf13de 0x2d1a143c801101a 0x34ec6e487f906d6 0x1fdc26981830546)))) (q (q (q (w 0x161c0ef81170ed2 0x35dc09e813720be 0xa1c3f780ad042e 0x201424481a71002) (w 0x14243e4860d0fea 0xf5c27b805b0ffe 0x1fba197c021101a 0xcbc2c58217050e)) (q (w 0x16c3ff85090f92 0x8440683d709ee 0xa1c2508800850f 0x13dc1eb805b0ffe) (w 0x21e417140218042 0x299c29585f10866 0xfdc30687f501fa 0x16e30588070c26))) (q (q (w 0x1e1c71890450cc5 0x18ec3bf87a30dc6 0x16c3fb87f9063a 0x132c1fb8ec50b1a) (w 0x182c4038613101a 0x3b1458e87c880b7 0x1fec1ba883481fb 0x1e1c07e82170fde)) (q (w 0xa1e3bf87a30dc6 0xcbe3ff90a31001 0x161c2c48ebd01f9 0xcbc3d182870f0e) (w 0x3f63ff8805063a 0xe847ca81e51dad 0x1dfc37e868f1cb2 0x255464742878c7a)))))))) (q (q (q (q (q (q (q (w 0x38bc82f836b018e 0x12ac1438319144e 0x18343fa86430942 0x20043fd860b100e) (w 0x3f43fb87fb210e 0x153402d87ff0ff2 0x203432183d70042 0x162475e85868043)) (q (w 0x186430f874480b7 0x5440a5876a81fb 0x68c04781da850f 0xf5e04e8984865f) (w 0xfde0d181a10ed5 0x34d2219c9e1191d 0xb82253ce151c22 0xfec6628d1d0c52))) (q (q (w 0x12ae22483e685c3 0x19ba265c5210b15 0x2e1226ac5dd15c6 0x47c4a2452b8346) (w 0xcbe108832e8a5b 0x12aa29cc60d0ea1 0x23fa255c3fb1a4e 0xcec78345dd9e56)) (q (w 0x178e6f48369176e 0x3a4a2fdc2131bbd 0x85c6f3461b8432 0xb7616e85e28c53) (w 0x28640d9815d09c1 0x151c39b87310d5e 0x1d0a0aec4a108ba 0x22436f445d8a2a)))) (q (q (q (w 0x2c822f1c1d1039a 0x3f144614743843e 0x335c52c4745843e 0x1da681988948e8f) (w 0x1e9e05380a10e9d 0x5923f8cdc50af9 0x154c49547f5816e 0x21e65e288e48fff)) (q (w 0x13dc6e284bb1a7e 0x277c2968579105a 0x1bcc37d891d126e 0x15c443d83cd0c1e) (w 0x1fa41b988f50416 0x17e4804493b9186 0x24ec176892b1712 0xdcc30689230916))) (q (q (w 0x23d43ff88c310f6 0x3514472493b8fd2 0x25562b884f71b8a 0x40a49dc93b1159) (w 0x19340b2816701b6 0x1a6c5a6827f0826 0xbc41c1845d0cc6 0x2d444958929197e)) (q (w 0x243c42c82ed05de 0x168c30988f510f6 0x1e643a486a50dfa 0x15e43a089510e7e) (w 0x24aa13fc8c30416 0x3a9c2fc86410ce2 0xdac1c1892917ca 0x1bf43cc827f079a))))) (q (q (q (q (w 0x82c2bc87490e7e 0x191c47a87ff1186 0x21ec7eb887b0916 0x19b40798a8084ff) (w 0x191a079cee3175e 0x3cc1c58d550532 0x3f6c491848b09aa 0x371428a88e51252)) (q (w 0x15c443d827f09ee 0x3ce49d88950fd2 0x3a9c77187850625 0x24a45a8829904ff) (w 0x2474461836b0706 0x9fa178c87b0c1e 0x9fe5a88299153a 0x199425f875d0b1d))) (q (q (w 0x15e413f89290cc6 0x1bdc37d895113be 0x11d44aa82f11522 0x243c469846d08e2) (w 0x1f0c46187e90416 0x24747ed892301e6 0x32ba209c87b0c1e 0x117610583830a2a)) (q (w 0x24ac25fcfb90af5 0x3a9c2668ee28d37 0x1d2437e8a9106d6 0x24a413f89490d36) (w 0x183c48e841308ba 0x1fa4105887b1222 0x248c07987c31186 0x12f432944139fb6)))) (q (q (q (w 0x1c2434e87810206 0x130406d86630e16 0x15e40b281671252 0x11c423a895504fe) (w 0x8f448788d308da 0x1bdc35089510076 0x247454886fb13be 0xdfc10587c30c1e)) (q (w 0x3cc7ed89230826 0x1a6c461887b0fd2 0xdfc54886fb13be 0x82c07987c30826) (w 0xee3f488c310f6 0x36e43d827f0c8d 0x183c079cd451239 0x21ec27b850911ca))) (q (q (w 0xec48184870fd2 0x202c7c3858e8207 0x19dc42b83bb0ebe 0x244448788590a9a) (w 0x41620b3c8c310f6 0x2dfc2e1889507d2 0x59c67e88e50bca 0x287c488860f123a)) (q (w 0x17e437a87990de6 0x9dc2438b9d1256 0x19942e48eed050a 0x81c54886f712a2) (w 0x40c43d88c30fd2 0xc4c01d89031252 0x2e742e486031dda 0x36c49481030cca)))))) (q (q (q (q (q (w 0x21ec54886f712a2 0x230c3f487c3040e 0xbc401d8903090e 0xec48187e9090e) (w 0x273a06dc87b1fae 0x3dbc5b887830562 0x38ea081c4990432 0x29e409088e50e86)) (q (w 0x273c2c48337010a 0xf3437989370932 0x40c41688c300c2 0x3cc83541679222) (w 0x21ec47a81870c1e 0x15fc41689371186 0x202c48881030932 0x36c01d8903043e))) (q (q (w 0x41ac5d68cfc81e7 0x202c07988f5030e 0x40c4168167043e 0x24441e686f3126e) (w 0x126446187e900c2 0x40e01d890301b6 0x2b9458885d31251 0x1bcc37a80f30f32)) (q (w 0x87c4058b4d0776 0x24ac46180611222 0xbb431886010bf2 0xec48184990206) (w 0x407c4e740f381b6 0x36c24c80f302cf 0x40c176803b1206 0x22b2079c87b1fae)))) (q (q (q (w 0x21ec47a892b05b2 0x3dba081c8c300c2 0x1b947a0874f1606 0x2254081882d0432) (w 0x36c079836b06e6 0x230c3f4803b1206 0x18c422a856e8077 0x1d6c11089d717b6)) (q (w 0xbcc49187c30932 0x21ec48882ed05ea 0x324a06dc03b1186 0x8844eb8eaf054a) (w 0x16dc64e85f681e7 0x298c39186010522 0x2f6c5ab8c9310e6 0x3cc243858b1b96))) (q (q (w 0x22c59988ac830f 0x230c0c38217105a 0x202c307891d01b6 0x248c07987c30eb6) (w 0x244401d887b0c1a 0x1754160831281b7 0x3224218863108b6 0x36c5728b570c02)) (q (w 0x248c48e848701e6 0x21ec488860d0c1e 0x6f40c040db8076 0x1844ee88f4830f) (w 0x36c4818501047b 0xa160a28bde84ff 0xee407081970031 0x7440e780b9197e))))) (q (q (q (q (w 0x1a5c3cc8a910796 0x1d2439f86fd0d72 0x22c17985530af6 0x2e67ec8fd48033) (w 0xec6a582151c66 0x22b201dc103105a 0xbc646182b1875e 0xf2c37d89df097d)) (q (w 0x122c3e182f305e2 0x240c43d860d1246 0x11b446180db00c2 0x9fc43c42f59256) (w 0x2f0425d8d3f1252 0x248c32084f7123a 0x18344f589dd0c1e 0x40c416890311ea))) (q (q (w 0xf2c37d89df05ea 0x230c06d806105e2 0x1f0c17980db90f6 0xee461887b0076) (w 0xb445bd809d0f15 0x36c17987c3115a 0x21ec01d880b11ea 0xbd4081882d1186)) (q (w 0xa14850403b9256 0xec27b850111ca 0x40e0d18a3a81b7 0xec1078d590172) (w 0x9fe52882288173 0xd5a142c3cb1185 0x40cc5af42f586f2 0xe8c44a86ed0d6e)))) (q (q (q (w 0xb9c174829b04d6 0x6141da81e50076 0x33e402282748627 0x2c44a5848b0106) (w 0xb9c15082a305d2 0x323413a40458076 0xa2c77682248827 0x2ecc47280450826)) (q (w 0xba4488834f1962 0xc4c48e860b1246 0x1bb435b8b5f022e 0xec173829b0746) (w 0x22b449583b5030a 0x116416880b03ca 0x35541e4832712fd 0x9a413088c30e9e))) (q (q (w 0x2d7c08b8045112a 0xa8c15086b70de6 0xa6c1d186ed0dce 0x79401d82e705d2) (w 0x202c4168185076a 0x3a3a022c8ad1256 0x119c4f788f51bb6 0x8941e584870de6)) (q (w 0x182c491830d1186 0xbb41da803b123a 0x24ac405882d03ca 0x29a43b48b5e84c3) (w 0x330c379829b126e 0x6141da803b0796 0x11413088c305da 0x202c416892b03ca))))))) (q (q (q (q (q (w 0xbb41424045915a 0x17fc366876684c3 0x14403a8313853e 0x104e0da8677055a) (w 0x27c3e183011bb6 0x1bcc1d188c30796 0x24dc35586e90f32 0x1140428fc70d66)) (q (w 0xec166882d030a 0x22b440583b503ca 0x1e6420940459256 0xbb41e586f50d56) (w 0x1156166829b05ce 0x17e42bd8b0f1205 0x1e5c0da8677016a 0x1b9c17686ad13be))) (q (q (w 0x11541d183870dda 0x2d6491803b076a 0x122c23385ed2011 0xec0568ce5061a) (w 0x11560c788f4870f 0x376c1c387c3016a 0x24ac456880b03ca 0x248c01d8045015a)) (q (w 0x1bf414240b59186 0x376c0c785490e6e 0x794233842d11ea 0xbb401d80ad076a) (w 0x10ba1c3c92b1016 0x1524156805100ea 0x1ba452681b50746 0x1bd414240518d56)))) (q (q (q (w 0x14447a407583ca 0x11540f282cd00ea 0x32c3e18ddb0076 0x202c1da82ed070e) (w 0x115466142859256 0x86446187c30602 0x1ba403a42ad83ca 0x11540f283a301fa)) (q (w 0xa6c15689030ac6 0x2b405a828505ce 0x22b440583b50076 0x4162022c0451256) (w 0xc84c40758a12 0x28143a482f90d1e 0x8743e189030af2 0xdd432e87e90436))) (q (q (w 0xb3448783830702 0xc9205ac1e50076 0x26fc0c886df025a 0x3fe415786d10bc6) (w 0x308451b87c3105a 0x185c220821b041e 0x15e42bd87e9081a 0x243c4698859193e)) (q (w 0x277c37986e7126e 0x6460f28c8f0df6 0x22b210dc52d11e9 0x1b4c36442859fbe) (w 0x15414f80e3064a 0xe847fc81cf039a 0x20b410d82850746 0x240c10e82130fd2))))) (q (q (w 0x1bcc49b86e70322 0x193432780b5191e 0x794456803b059a 0x354a05ac0451256) (w 0xe847fc829f01c6 0xa8c3a741918746 0xbb433c82e701b2 0x1b9c37983cb2126)) (q (w 0x21404380890322 0xf6424986b7039e 0x243c4698859022e 0x19dc01d88ad059a) (w 0x21b9256 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11419263973348417458901830885416978586895839862806),(1,427414095124480329959403410438135742824488),(2,14794586003383372562438),(5,1026919682631073927),(7,8412526041763293757582),(8,1026919682631073939),(9,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(12,1393932703973667667987760962823637930990624785),(16,9150287690829002579996),(18,136904701649097),(20,569517707961641409315949715604),(22,136901480013959),(23,118761685377159),(29,1425522),(30,1035928528602734689),(32,123157584338977),(33,65289410570967669760229511),(34,10805805170),(36,1080925489729904671),(40,69287875487295499042946359508211023889),(45,1026944424863858841),(48,933921),(49,824245603696648223),(51,96768768655499),(56,114362967793803),(58,12618117929805699014681),(60,8412728695498912964743),(70,163421989087055435124835434502),(90,398653266972987374585166438460),(92,87421711753330),(94,1080987066475348001),(98,16711606407),(99,5829873750960857423900),(100,4543789635498434097596882393235481),(104,71636529450420747830935688),(109,8523084879324905218137),(110,7870367244415686452791706793541649),(115,1013431425616298014),(116,1753174),(118,8117414157133615882380),(121,1085492869622603921),(126,37783101264017565484982304),(129,788217906391654539),(137,544757696257681158551681302668),(138,534854175943384603354314457224),(172,616567892340979451651708567686),(174,19109518646423085496001461745950605337),(176,58654213782778251633642296189116481565),(179,1085491219214500000),(182,7674566196924947456136),(183,453134114898949621847144275996),(184,104580053358461655569883162),(186,104577839343816408031559711),(195,547234786147519752868272906376),(200,427412764922928884067844407826247804076038),(205,122407096840672632358789126),(207,1040456873349423319),(210,10671480878),(211,125359426797777),(219,8302007727251003113627),(221,557138306314228841378277933192),(225,8117378128336596975764),(235,85222285762590),(236,309514329630174494103362068497),(243,86871888822305),(244,86871888756769),(246,3579078221848289452046),(251,12987016787981636984849),(255,9150620989089882620001),(257,1008906931509133345),(260,1040432130981806131),(269,517259606122652539845699338342161166032913),(278,30225064158939170161885194),(279,9150296712868308394014),(280,23757373539),(281,91819019944070),(282,94018043199622),(283,98416089710726),(284,124804368777350),(286,1585335795962355800),(287,14905419600110310195234),(288,92918531571846),(289,95117554827398),(290,99515601338502),(297,648586519216644111),(299,11437526291494759424041),(302,1035907086716248113),(303,10847144907794660253719),(304,1441249195188518944),(306,968360791773462561),(311,87421510402094),(312,8523413684433464967302),(313,1035923583082487942),(314,1035927981128999046),(318,117269494288329120636485649),(319,596754805238559823592804253838),(320,8892371075658583056529),(321,2129900615736198756450881027457048),(322,7650664475),(323,9150553421901131235448),(324,1035919732711039073),(325,128104850071694),(330,9150666051479267647654),(331,128102769434758),(332,1121528813870252205),(335,1342097980676988938),(338,1026944421978120337),(341,284755831075894770665110487071),(344,68727127679037),(345,25942769225122153660669548427196984680334556897306),(354,1116976274834145337),(355,1121528813870096557),(356,1121528813668974797),(357,792352958149339777467081490464),(361,130869429999517199419834399),(364,37782289463144991374442527),(366,4624842529188383954416683218780298),(367,8707899145067970306223),(368,8892371099301170299057),(376,8389541949),(378,11437526291493953937430),(379,131951059410991),(381,123616834470152191827386402),(385,2271877479334687806636249575604240),(392,8117283551094550700171),(393,33853944681716548974764042),(401,36574286205931623916429337),(402,11289920813158069854226),(404,12416606359),(405,12081062034),(407,716158662482206859),(408,36272091640008663909163026),(410,968374535332282392),(411,1026942225639669902),(412,517249969341432039186687935647780430217282),(414,103916131229862),(415,16106602543),(416,309512515282083774287235506198),(418,7969808679346279465096),(420,3763581666092763922438),(421,136904768463029),(429,1026919683100868776),(434,13959880839),(439,123617129618052973334986786),(450,100617461899411),(458,1121523315305160857),(462,1425454),(479,1548444),(480,34760011924705551143452694),(482,12618009843415447429145),(483,8855473069061149532219),(491,8523422700977024843921),(492,1059731987518848873676346228762),(495,1121528813467541680),(497,1117025214175879373),(498,131953543487632),(503,1765467133854670854),(506,123709555343393),(507,9150301219222755262584),(512,1040455773166362759),(517,8855225379884650250379),(519,14564114486),(521,4237528169261099874800303179665015762296455185),(522,128452205653182433972502536),(523,36574175444400737622622240),(524,1026944424058552462),(525,131957033328807),(526,569517102945257196904988704902),(527,16711819465),(528,86447051251253678101422145),(530,130870831952068450076327953),(531,564567458592767445992035500180),(532,1080950781652107297),(533,19647258430245742634549270),(537,13023964301730452537376),(545,6715331001493094449206),(548,13758939278),(550,1121528813870309581),(552,9187559539076192723097),(553,1067478470241108110),(554,62676122443803),(555,3579439765654531617179110517549393493321203744),(556,114910240563337),(558,36573585072016539659739153),(562,1008893738175610913),(572,7140264899977870736787841149567002),(577,136905372827849),(578,125358554357905),(582,1085492869623087313),(583,100617059246215),(584,1085492868750647441),(585,100617059221639),(586,8412728726285641293969),(587,1085494517279613073),(595,75264524642111064458494120),(597,8523364152535352983654),(598,1080990368567386267),(599,16443400338),(602,3732416480631746550397719739105311),(603,856689871660317657048476237834),(605,13959946379),(613,1121520016703488160),(618,1121528812863619241),(625,1026940026482221198),(646,123314123386405014953541657),(661,87421711728779),(662,86441553675610017862246425),(663,9187564043226448322713),(664,10552249262474193985568),(667,1121523314298642585),(668,1080944184179867695),(669,616568194535689516738900566168),(670,74961702814824861019668632),(672,101167352111273),(674,240188176272891670371462545434),(687,123315045737123898500644930),(698,2535600816706162261670368614023197),(699,27506087995559712257204238),(704,11584848044704661848090),(712,111834013960417611940257874),(713,1121520014622720153),(714,936857585822449803),(720,16711983320),(723,136904768422068),(730,9150666050926625734753),(732,75264229494205337832972438),(733,123155503333409),(743,309521584070576447957808676896),(749,9187564041576107311280),(750,8486511163792654278743),(751,9187564044322805768351),(752,1117020816129196200),(753,7890565457472423925014783756255249),(765,1013410532143898771),(770,1035908187906162735),(771,1121528812594897041),(772,131957301805228),(776,213862528630830),(781,1013406134097363089),(782,1121530462734835865),(784,103375185313602399407587400),(785,213860112490506),(788,1013410532143874201),(790,16175112368),(791,123155772473377),(795,824246153520562329),(798,13651113095329869389874),(805,284753715345052498618726211606),(808,1121520014622711961),(810,503638508511097501600358499547805483597858),(812,16443408564),(819,131957033476281),(820,9187523502580377649304),(828,14351864145614343323654),(829,1035945575596540038),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,14362787926),(837,819708462119526425),(838,1932097572630560800),(839,3547451),(840,37782916774058281973399612),(841,1008889889078911009),(842,98967590600762),(849,3514649),(850,3547417),(851,126454440779806),(853,3416349),(854,3514653),(855,3547421),(856,309517654212945806846964482062),(859,3514655),(860,3547423),(861,1040432681274704047),(862,14647165183078376472610),(863,1035951070201561121),(864,14499591248083033849922),(865,217710819328046),(866,4612122915974116933661),(871,118761685909639),(875,8855405529915917942896),(876,96217066496030),(877,11843201539279130345503),(881,3547447),(883,3383611),(884,3416379),(885,125904685858849),(887,1711498158918041660),(888,80273610948675),(894,3547457),(895,3187043),(896,14429634695),(897,215511796072494),(898,14647165200672710262850),(899,224307889094702),(900,14942313105852063088706),(901,15052993570294320398402),(902,3187015),(903,15435964506),(904,1040449725516931219),(905,3219811),(906,3689727158897085054986),(907,1414215499172503594),(908,896312544523829383),(909,96218878451854),(910,14497276105),(911,13960044683),(912,14905428604010761609222),(913,8892375604000712237256),(915,284755528881373903497283764246),(916,3514711),(918,2842945),(919,27808651527885493341773846),(921,1085468127255675049),(922,3514715),(925,711649014735487006),(929,1026944424528289937),(930,8301759999028618993713),(931,29231147873723330936595397665455919958160799113222),(933,12802558334100885135386),(934,1035908187906162790),(935,80273610948722),(936,1080944184179867760),(939,1117025214175502509),(940,10551929453568162258958),(941,1085492869622636697),(944,124829265238709666251997271),(945,33853944681719847509622818),(946,1819515829424324652),(949,1116972981198831736),(950,1121521666642092241),(951,11585118278274758623261),(952,12765709898993713274909),(953,52174511276858908223245567086349860904),(954,11806208973589243494429),(955,13688047119174080364604),(956,3416435),(957,3449203),(966,86871888314401),(967,14429577351),(969,132505983885488),(970,11806461178465904492561),(972,3416445),(973,2454431560583041301546289728946210),(977,3383667),(979,788217355763310706),(981,16174424203),(982,1080982122029228206),(987,11806461178467179749408),(999,684627416971264024),(1005,9150404801458388541468),(1016,871577493111129794860144001056),(1017,27808651527870649867649038),(1018,5679292590952196048860084468629521),(1033,4464634531228745654297),(1034,126455515430942),(1039,37783396492986988307603485),(1049,13758505102),(1050,11437373169657520209951),(1052,819735405792378934),(1054,80273610948666),(1056,80273610948672),(1057,1950089428668399638),(1058,1040455771153162409),(1059,963869287847886934),(1061,80273610948698),(1063,1008886590141939808),(1065,1292583126337929242),(1067,123617277192009961460531234),(1069,4612172457219889520669),(1071,792356585258758941641344991264),(1073,98967590600828),(1074,1121528813870416097),(1075,10552217703737335218207),(1078,111834788547995332696752144),(1079,458075596825053846703043764238),(1080,12618090910408166268950),(1081,1026942225639629000),(1082,824246703410585742),(1083,13960298511),(1086,788217355763269766),(1087,12765561280206010277917),(1091,8892109854235006476430),(1103,1117015867252219962),(1132,963870381855465495),(1133,215421213946476432188386779150),(1134,1085497268072161425),(1135,136347495702621),(1139,8855473095458623422634),(1140,1008923972597653593),(1175,126453434687504),(1176,125359158403281),(1177,13557637262),(1178,16108011694),(1179,3383583),(1180,2629919),(1182,9150621011629736509529),(1183,4462635249165255837419295248351370),(1184,19647258389713345988214801),(1185,9150666047626010296409),(1186,10551947470165694996502),(1187,13960323270),(1188,132506453704913),(1189,13758750865),(1190,87971601760401),(1191,19647110820264355939172366),(1192,3449209),(1193,3088705),(1195,596758433233301089616807788576),(1196,1008859099196284955),(1197,131956832206944),(1198,1026940026482163865),(1199,69519064258371369843417120),(1200,284753715345052483775252078606),(1201,8892357582454773063819),(1202,2211030263823540322784191168659484),(1203,554644894375979150562807726102),(1204,126454441320478),(1205,126450682552347),(1206,2535581004225145997741678519263246),(1207,131951999377438),(1208,3088695),(1209,2892091),(1210,8855148803293056737310),(1211,11745411211),(1212,127008022642771),(1213,96718529974000387191210001),(1214,9187505493130878361745),(1216,127005942538409),(1217,13288743051),(1218,1040456872677785742),(1219,1026940026280788110),(1220,309521584070549424160954171448),(1221,136355549855864),(1222,1035923581605855366),(1223,1080949679992873053),(1224,720663362090983566),(1225,86441553801713007995387935),(1226,1080949679992578107),(1227,131956428562528),(1228,16108011578),(1229,101167351095319),(1230,16108011584),(1231,8412683683694915035271),(1232,10551947470165694996494),(1233,8412728725738905321619),(1234,123155906691105),(1235,123708346867854),(1236,1013406134097330321),(1237,2804242887868810346502),(1238,968374535870169230),(1239,11437526296992653131814),(1240,5050916748228279694518374927663136),(1241,11806479192865622130736),(1242,2535600816706162261670369016897568),(1243,109962371203209),(1244,69521130730605173451858054),(1245,10551974489564368805902),(1246,2629947),(1248,132506990739681),(1249,168796671290074395025922142542957067337753),(1250,8412728703745720000657),(1251,1044962122311065775),(1252,19647258394216945615552526),(1253,123708548309145),(1254,126458200195277),(1255,132506252411040),(1256,968361891486441614),(1257,116009685147786),(1258,96218006151322),(1259,1026944424863801489),(1260,13651613000388079149138),(1261,65289669010057027776749704),(1262,12987070831177367224352),(1263,3514721),(1265,1445708812874547232),(1266,1085491219751575712),(1267,160949132097927575430135726094),(1268,824252750724522122),(1269,309520072249192106574746091552),(1270,96218677297287),(1271,3383643),(1272,1589821252104241226),(1273,2842939),(1274,2580767),(1275,37783211917454912755327005),(1276,29319845686888028321480733),(1277,80273610948732),(1278,716158662817660986),(1279,8892357563210836279438),(1280,127008023118026),(1281,123709823754400),(1282,29319845722916825407553568),(1283,716152614698401882),(1284,8264857497636577525856),(1285,1008893737302753326),(1286,3383607),(1287,36574286084320138514333728),(1288,1950094376806252576),(1289,2629943),(1290,19647073926779507122053142),(1291,26297162157928486757777430),(1292,3449175),(1293,10588976081698453446681),(1294,26599578080260235488083990),(1295,3383639),(1296,309521584070549423609117614102),(1297,26296202859679909463449626),(1298,284361177655804617240852458975203837999482091549876258),(1299,1040432131183337622),(1300,9150593984536427307062),(1301,2892119),(1302,1121530462063755417),(1303,1117015865104793657),(1304,80274080784430),(1305,87971601817739),(1306,96768768688287),(1307,14315123807345938333762),(1308,118211795427475),(1309,788217906391629963),(1310,720663361889706131),(1311,5903674262249270198336),(1312,15435513903),(1313,788217356300238987),(1314,96217939001494),(1315,1400652473420890154),(1316,18136064257745605194104854),(1317,716155913233113112),(1318,3416411),(1319,284754017687192385712879280150),(1320,1085463728604979342),(1321,1121524408642306150),(1322,12765664863547799822362),(1323,123709084893296),(1325,1085494517078286505),(1326,136905573990457),(1327,1013422627845570719),(1328,7674737343057508827270),(1329,68917073707744515891708064),(1330,14564352151),(1332,1040432130981970062),(1333,85766269542459),(1334,1035913683047817277),(1335,85769557909565),(1336,963870935370252352),(1337,5839151168),(1338,85766269542458),(1339,118761685704839),(1340,19647110820264355939139598),(1341,972895731307700371),(1342,96218408804491),(1343,65288783368158364753363089),(1345,16711983288),(1346,117570471175457090184601610),(1347,8855446081007416115342),(1348,15033663581),(1349,131957301846188),(1350,1080987070167130256),(1351,127007552839815),(1352,11806208971939372072977),(1353,287236849089221411937397956634),(1354,3039553),(1355,972895729025728659),(1356,968361341596418201),(1357,136351858475181),(1358,833263249520951440),(1359,37783211994006760236449824),(1360,37783211921949166198521888),(1361,2842935),(1362,3039543),(1363,13288718417),(1364,37783396497499936803749944),(1365,4685689757393953241241532473016346),(1366,2028404384168011861222355525255174),(1367,113648177637742084650664052),(1368,1116979576859156510),(1369,455612715245090992391564951686),(1371,13651153631026661179442),(1372,8486322025257252348046),(1373,1116976274834137143),(1374,6826119560573618430066),(1375,8265082694661584421016),(1376,1589806406348177440),(1377,14020088512500852293692),(1378,309521584070553912365539541018),(1379,87971601760391),(1380,13288718475),(1382,96216797241383),(1383,9187564043226448634056),(1384,819742001720664094),(1385,13651108582383788974135),(1386,309519768837001462063827255318),(1387,309521584070535900715809177632),(1388,72544035629520591403606171),(1389,111063963394187),(1390,11585073225236054728730),(1391,132504641331335),(1394,132506252443864),(1395,13960323214),(1396,1040455769877454919),(1397,1080959577744744497),(1398,1080943079768596527),(1399,1117015867454570701),(1400,136351656902713),(1401,8412728725739308417174),(1402,123709488177302),(1403,8412728725738905755798),(1404,127008023068814),(1405,702630265642000443),(1406,118211594215559),(1407,833266547921461338),(1408,114362766712991),(1409,914318695957930123),(1411,9150670557827942711496),(1412,1026944424662982860),(1413,65289853522512868277403784),(1414,1013430876397363357),(1415,132506990682288),(1416,1121521666642092236),(1417,136351858401432),(1418,111063963263111),(1419,1026942225236975816),(1420,9187559539076260069576),(1421,13872496542762007986201),(1422,113643639274792352479641625),(1423,9187559539076595646664),(1425,111063963394207),(1426,132506252296390),(1427,8486326530506415587462),(1428,9150409306712719835270),(1429,136904768684244),(1430,47153494035810483368894497),(1431,1117015867252736089),(1432,8412728695499315708049),(1433,19647221500728248306376718),(1434,12987016787981636993041),(1435,96218006151232),(1436,5050877131127955027617485446938768),(1437,188030850195478),(1438,10551929440923711389721),(1439,15235342503),(1441,27808651491856696322809878),(1442,309504657042854804172140847118),(1444,1292566082363932698),(1445,1121520016703504534),(1446,11806479192865420607517),(1447,62871485144761566481203340),(1448,1121528813870252208),(1449,29319698144468883111936022),(1450,819690870403457078),(1451,1026944424662892697),(1452,132505110650929),(1453,7626978365443625745080110658355225),(1454,29319698112917294823981070),(1455,10551803340134145040406),(1457,515043509127709532471063355532),(1458,127008023134358),(1459,12765709902292852490266),(1461,29319845736440270149648410),(1462,1562812850090295378),(1463,85768417288256),(1464,114362498146449),(1465,788217356233130129),(1466,116010826260627),(1467,1950076232918024206),(1468,13288718411),(1470,16926990841650492131721238),(1472,19109721485375914416294164928141738016),(1473,12987052816778589241376),(1475,37782916774043986778521632),(1476,309517654397557380915957006361),(1477,111063963263115),(1478,96768164479022),(1479,309520072655047512639608127520),(1480,127007150432391),(1482,1116992773347090489),(1483,118761685926023),(1484,490253575402747013183928786966),(1485,1035945575999684808),(1486,596758433233301074223644999712),(1489,127008090284242),(1490,131956831862838),(1492,12987485177736650776608),(1493,616567892894588977933727752392),(1496,14564352146),(1497,10551929453568162258970),(1498,11806208971939439173661),(1500,8486150848332190588975),(1501,9187505493131415617696),(1502,96768433111086),(1503,127008761045127),(1504,1121530463808970968),(1505,517286689366230118061172669833153459150879),(1506,1040450275607920774),(1507,37783211944481459865616416),(1508,1044962120431968425),(1510,12987052816778924843040),(1511,127008022683795),(1512,12765561280205473407007),(1513,1013397337870123150),(1514,8892271993168581722280),(1515,1697892797673570336),(1516,36573843362462369485094944),(1517,123709354016928),(1518,132506990280809),(1519,127008090284182),(1521,37783211921946417352228890),(1522,1121528814205984976),(1523,66498779238543056822231180),(1525,309512515282083769889188995094),(1526,136904701657289),(1527,10470252679),(1528,40047212384116887434380128643958702106),(1529,127008761110697),(1530,75264524628593670587252920),(1531,114362498277535),(1532,4612208486017445355549),(1534,299616249518986732073845473305),(1535,3039579),(1536,27808651527870649867649046),(1537,12618482751613226860566),(1538,284744042757759830836367278102),(1539,940939013525403965817992208413),(1540,86871887831067),(1541,4021727996733640753158),(1542,309521584070549411513952870417),(1543,35063091961364546388115530),(1544,8412683683694915084441),(1545,96768768565387),(1546,34760011924706101771714630),(1547,1020135437826175645975857856537),(1548,5903674262249538740366),(1549,57491443520133415535762473393254907910),(1550,83568923975735),(1551,136903694680181),(1552,33853944717761840547381292),(1553,63140865388219903148654454255768895554),(1554,13651113095330674655303),(1555,12618090910408166268998),(1556,309514329630174497402702397472),(1557,968361891486376071),(1558,36574286079816538886766617),(1559,10551929440373620023313),(1560,1013428124329910414),(1561,7708108006276379231926934898696224),(1562,1445719259778662482),(1563,29319845722916825407553565),(1564,972895731106177177),(1565,1666456664415027250),(1566,11806353092076122865689),(1567,1117010365533331514),(1568,118761685942470),(1569,309521584070535900715876286496),(1570,12618550336945597931607),(1571,132506990485703),(1572,103370832332375810365915223),(1573,74960116147105199498666038),(1574,8892118861434395500689),(1575,11585253399457786454071),(1576,15975443353523980795952),(1577,824246703410593939),(1578,127008761258150),(1579,29319845722916825340444701),(1580,8523368657782637453447),(1581,29319845686869884500394006),(1582,828762947153215635),(1583,8892357587952868163744),(1584,8892357587952868188320),(1585,1666456664482406482),(1586,1040450275608092807),(1587,118761685508231),(1588,8560329705972183711912),(1589,100616455241874),(1591,127005875232903),(1592,1950160347839463456),(1593,309514329630138468605683433504),(1594,132506252296263),(1595,86444025787033667468787726),(1596,1121521666105204940),(1597,1026944424662982859),(1598,1040450275608289415),(1599,96218407903247),(1600,1121521666105114777),(1601,136904768725208),(1602,9187491945495403175969),(1603,136905372664009),(1605,130872714015405558066536474),(1606,1026938922607952007),(1607,11806479192865622130720),(1608,11806479192865622065184),(1609,132505983983792),(1610,819684821210177553),(1611,1121528812863414441),(1612,1121523315305275561),(1614,797232803033186448),(1616,1121520016703463627),(1617,132504708784326),(1618,1558357077607989274),(1619,126456051449903),(1620,1121515068766748853),(1621,29319845736440270149992480),(1622,5050916748228279694518374927654944),(1625,123615100291544634567647238),(1626,1932097572362125344),(1627,1121530462130856089),(1629,11806479223652350337056),(1630,87421711761553),(1631,114859759342597481028821024),(1632,117269494144196338226946082),(1633,37781330205425513064038426),(1634,127558852821207),(1635,1035947225669828810),(1636,11806208971389213605905),(1637,122407096840658888262115334),(1638,972895731307503763),(1639,1040428282691068039),(1640,1026944424931295389),(1641,8412728726288929980573),(1642,29319808829428677921341469),(1643,11806208973589042167833),(1644,1425511),(1645,819754099772031030),(1646,37783211921949166131413024),(1647,13651153631026661310546),(1648,29319808829438023770046493),(1649,123155906789409),(1650,1085463728873414798),(1651,8486322025257252274310),(1652,111612242813070),(1653,8486322025255373201542),(1654,123709823385745),(1655,1026944420635943057),(1656,8597218666330316988586),(1657,819735406262214710),(1658,544755278406032920444406988938),(1659,1288116363168317454),(1660,118211459817607),(1661,70427898814747242390536340),(1662,9150670553429560754391),(1663,19647258443765338347929626),(1664,8264825944946160115767),(1665,968389931650171026),(1666,67707778714526292569571424),(1667,98416425255046),(1668,1026938924285812871),(1669,1040432681274695830),(1670,788210208669253766),(1671,963870386419859479),(1672,83569394008097),(1673,11806208973588706598929),(1675,8265082650124920168495),(1676,968361891486474387),(1677,968361341193633816),(1678,127008761372838),(1679,8523413693779313803398),(1680,8486326528305781686406),(1681,111829918476942290041921591),(1682,11437499272096421175334),(1683,15369691238),(1684,127558852731046),(1685,96718677547955175890878481),(1686,1040450275608453254),(1687,9530122315),(1688,828762947891486858),(1689,8264866511983328624656),(1691,72846267097936696846835846),(1692,1026944424595423389),(1693,96218677321867),(1694,819742003264143393),(1695,127007552954503),(1696,1085491219214344345),(1697,14020088509750865256508),(1698,127008090284240),(1699,86871083008033),(1700,1035947225669755014),(1702,12617969311018801094687),(1703,1008923974476701785),(1704,16106651695),(1706,98967590600818),(1708,788217906391621767),(1709,8412526042313250930856),(1710,810742502202261534),(1711,98967590600768),(1713,6457076578413041164321),(1714,815247750492995727),(1715,64987511270063823201181838),(1716,36574286124867380446691360),(1717,1040432129505370247),(1718,101716571013289),(1719,968374537145409671),(1720,824250002012627091),(1721,96218878623886),(1722,702645114417717281),(1723,1013397337601654926),(1725,1116976276981891161),(1726,824246153520504977),(1727,1008892084679827514),(1728,85770228949019),(1729,788217356300263559),(1730,968370137823658119),(1731,7932924197847889428614),(1732,15436054575),(1733,37782510941183411468107802),(1734,74962256293718157952106630),(1735,7932924198398517723281),(1736,74962256293708263219937418),(1737,126458199924875),(1738,14832705692),(1739,1026944424327389329),(1740,96768768532615),(1741,2398346971400487747601),(1742,100059182260251),(1743,129757808771242),(1744,65289410557456870878118033),(1745,1121528814205984944),(1746,8892357587952868196564),(1748,828762948562706598),(1749,86867928915998),(1750,1121523315976298665),(1751,131951998918686),(1752,75263159357832243644145800),(1753,123708615549073),(1754,9150548930945954291766),(1755,1117024664621293736),(1756,12765556771658043711519),(1757,716156463526002742),(1758,1117015863091470423),(1759,16711868617),(1760,9187564043223428407462),(1762,1008889887065841751),(1763,101167352152230),(1765,1085491218744606873),(1766,70428415458692594754764934),(1767,896308694488260742),(1768,111611974221965),(1769,8412728725739174199456),(1770,8855148809891133005857),(1771,128106460790951),(1772,1121496924677357718),(1773,10469916765),(1774,103916131229846),(1775,824246703410618515),(1776,515043205641529215043431448602),(1777,702614872478982169),(1778,1121523314097250473),(1781,6752296548333794738314),(1783,114360954577031),(1784,1121523862846480534),(1785,37783396492986988307562525),(1786,8855202854738076377137),(1787,1116991675178483832),(1788,828762948495466634),(1789,126458199654539),(1790,12618581870388051640342),(1791,684600475647664192),(1792,309519770017737215563647942678),(1793,53332555817024),(1794,6715326496793754263686),(1795,96768768712870),(1796,128103306305670),(1797,7674638264414590042248),(1798,968375087236792473),(1799,8412728729038313152669),(1801,74962256293718160435437736),(1802,1026919682631073959),(1803,1121528813870317779),(1804,131949516464240),(1805,10469482554),(1806,9150404784419448447030),(1807,309521584070553915114117136413),(1808,66497856766229733121884193),(1809,44131105699797613446176793),(1810,8412710711340798935190),(1811,103367622207080622914215958),(1812,101167351849095),(1813,8707899145067970306094),(1814,968375087236792467),(1815,1040432681274720431),(1816,11437499272096421175318),(1817,87421711687819),(1818,1026919682631098536),(1819,828762948898177171),(1820,9150296712869919252510),(1822,75264524642109965081100456),(1823,3039519),(1824,1292596872448065586),(1825,963853886832238615),(1826,1008905284121591904),(1827,544755279439118145865691332752),(1829,1288115257482666006),(1830,963857191876902935),(1831,5940567732800946135104),(1832,1008893188151312417),(1833,1035926881885814886),(1834,132506721845393),(1835,11437373169657520111647),(1836,96722588789153246367678496),(1837,1085497268139065489),(1838,11806208974138932191257),(1839,94911671369464737698267180),(1840,126458870366255),(1841,2398328957001978265617),(1842,1080965627274182828),(1843,8412728729038312677529),(1844,136905372278929),(1845,8486213926217247629345),(1846,10551929459065653248025),(1847,1085463728873529489),(1848,616564265231213465769741877280),(1849,10551749296938616569873),(1850,131951596265496),(1851,1540348726412509251),(1852,1040432130646196270),(1853,824255500577480846),(1854,136904567079064),(1855,9187505493132287672477),(1856,824254950418817166),(1857,1121530462130839705),(1858,8855153307995283177584),(1859,11806749408842458857489),(1860,9150404794861318774800),(1862,1040432681274515591),(1863,12766061180315008196639),(1864,720663362091032723),(1865,788217906391629969),(1866,96768768483467),(1867,106390084321065885076029457),(1868,96768768688267),(1869,828762946549137542),(1870,79171347521552),(1871,70126220951324129169359015),(1872,100617126535303),(1873,720663362090967179),(1874,9187505493131415257245),(1875,1121530463808970936),(1876,1121530462734844057),(1877,6936682921528617173085),(1878,37782510941170765541007391),(1879,123709554950289),(1880,8412728726285708402833),(1881,1080949679992610877),(1882,4888617825280942901733359482241056),(1883,1080949679992332315),(1884,30831298194872739230449698),(1885,96217938968603),(1887,86742825904327641916506138),(1888,1085491219751231641),(1889,5050916748229497179612395948212254),(1891,806240551238287507),(1892,1117015863494377505),(1893,309514329630138465305336471574),(1894,279803768724115271212572344337),(1895,1026944424864317652),(1896,12765583798204147130397),(1897,708154901664426648692720926751),(1898,27381252195),(1900,9187564041576979857568),(1901,87971601784967),(1902,8301994203254759858316),(1903,12765561280206010277919),(1904,11843327642267988451354),(1905,1121528813870317752),(1906,10604470407),(1907,123155906248737),(1908,702640713217318928),(1909,123709823778905),(1910,132506722246832),(1911,127006881964198),(1912,66498483964537087903039633),(1914,55009703753582342098509855),(1915,2398324453952106733582),(1916,702640713217089569),(1917,9150593946049359388705),(1918,113643491624268673533354039),(1919,1121515068766724249),(1920,74960116241692341310070841),(1921,75263491412736369298186390),(1922,66498779238544706291048588),(1923,1026919682966642856),(1924,111829881506892948957519927),(1925,1670871199909281824),(1926,1396207703839670327),(1927,12618550290764498919494),(1928,15435563055),(1929,1544751716363321358),(1930,859185701154617269142688104474),(1931,5829828728713110102049),(1932,1080947480969617441),(1933,123147517157401),(1934,711652310518341665),(1935,98967590600794),(1936,1116976276981882938),(1937,1116976278793887833),(1938,1116978477548707933),(1939,963853891463290969),(1940,68917073743773313178796185),(1942,8855139800492855271457),(1943,103916198355110),(1944,8321753115),(1945,10552186154348875866134),(1946,1022435325195247754),(1948,8855401009271242760281),(1949,963853889651286074),(1951,8523224525001301680266),(1953,8523422700977024843915),(1954,11585046203638290464813),(1956,9187505493128194007185),(1957,67705712670180088998838368),(1958,100616052662407),(1960,85770296336442),(1961,74961665921321318558793817),(1962,859166961513258265664530341919),(1963,1035913683047768091),(1964,12765709902292852555850),(1965,126458199679115),(1966,13959831691),(1967,11584825526706189361181),(1968,11585118260681968443421),(1969,9150666047630171045977),(1970,86871888060443),(1971,2398346975798534291481),(1972,123155906756641),(1973,123155504037921),(1974,819738701105192983),(1975,123708615418001),(1976,131956831805579),(1977,1080990364205138054),(1978,824254949747802259),(1979,1008892088638775320),(1980,116010759012502),(1981,1085466478122246234),(1982,55616380669045303061651592),(1983,9187564044322738634842),(1984,1062970472298815628),(1985,945838393240854617),(1986,96768433053742),(1988,56825306493165181198278796),(1989,8264843959344669401113),(1990,15200680130468276559932),(1992,65289927079803932852248712),(1993,136351656132665),(1995,96723215973969593341706272),(1997,4543710409148386094868209466605594),(1998,8855446047466539458593),(1999,1116992773749678110),(2000,8264961087019841667105),(2001,1121528812326723753),(2002,64986515114354248252702858),(2003,1950076232918056982),(2004,96768432914478),(2005,309502843506551433487194472470),(2006,648553532928286745),(2007,1292580927314640918),(2008,8486322025807343886504),(2009,11621863147636018077725),(2010,72846193360507696974266524),(2011,1040450275607961738),(2012,68727127941213),(2013,1860004240370647054),(2014,309512515282083774287235506190),(2015,1121515066753458342),(2016,36574286124867380379582496),(2017,968358042658750528),(2019,10551803340134145040398),(2020,1012654900665982928595003195398),(2021,100617193644201),(2022,963857191877664907),(2023,1121528813869990061),(2024,299616551934913580619228512281),(2025,5866771765802547855474),(2028,716156463526002802),(2031,62676122460187),(2032,1540348726210986006),(2033,8523224525002308264070),(2034,8892344039765488967711),(2035,7932924193449842917440),(2036,9150620989088540139584),(2037,16107061351),(2038,1040455772025577647),(2039,968361341193633856),(2040,26297162157915291007500302),(2041,284752505349182113926925770778),(2042,12765664862997775466522),(2043,819738700904136727),(2044,1414190210337841178),(2045,34758831188952601950732314),(2046,698140964632444992),(2047,11437499272096353927190),(2049,1012665177679242374300435759121),(2050,2398324453952576544793),(2051,1026919682832425128),(2053,62870636662092568835793031),(2054,132506990272657),(2055,68916593858176780311036040),(2056,12765583798203610259485),(2057,127005338452103),(2058,93469629538350),(2059,123314123386405015691821122),(2060,1020135437826175646525613670425),(2061,12986944724889504055321),(2062,284755528844462396549617623062),(2064,37783396492986989851140125),(2065,16108011634),(2066,8412728721890346262685),(2067,86444911505497373790625806),(2068,8707912668511236317354),(2069,131948911779867),(2070,37781108803955435071840278),(2071,12654984380961251581974),(2072,284752808613717738307371589654),(2073,8523035335876753481751),(2074,1121528812326477993),(2075,8523422645446787653647),(2076,13288956046),(2077,1425521),(2078,1000285777286429109445917474850),(2079,72846303946340462097801271),(2080,1040427732398129206),(2081,93469629595694),(2083,8264843959346414444571),(2084,8892357563211104788655),(2085,131956428505135),(2086,8855446079355061403737),(2087,11806997156854105505824),(2088,136903359135890),(2089,123155906273310),(2090,127008022577291),(2091,10552249264673216790542),(2093,96218006151315),(2094,1040432130981740683),(2095,100617059295383),(2096,2535585955985303143781221217329166),(2097,114362498277521),(2098,87421510402183),(2099,8264938578374802260001),(2100,716157013416132753),(2101,86446092020561845338775578),(2103,284754017687187866718277197846),(2104,684596627222290455),(2105,131956831666206),(2106,86444025958199594058440730),(2107,916150588301731650907580809246),(2108,36574286124867378299011097),(2109,72541378996576720724951070),(2110,1117024661197946937),(2111,96718677800160054364004384),(2112,1080950781651591198),(2113,564565645203929936007949082760),(2114,69519950035413760782483590),(2115,10469515325),(2116,8356867785704587415743947642249248),(2117,824246153520488583),(2119,309519770017737215010201083926),(2120,4543650986214181704469379203727382),(2121,64475265903537215234865257122017591328),(2122,15436054641),(2123,16108011644),(2124,6368924221690545833409223779008552),(2125,48362899556348220757033024),(2126,299616249518986732075724759071),(2127,13288988811),(2128,1040450275608223878),(2129,916113412467674390415538610231),(2130,1589803657770450986),(2131,5903674260600472608903),(2132,1085458779393343534),(2133,104576326557677776622018591),(2135,100617126207534),(2136,12618117935304398225478),(2137,8892366595144202551320),(2140,16108011567),(2141,871584749544235018415329902624),(2142,9150296712871999447073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2360860 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf241e582fd0005 0x1ba437983a11ff2 0x86c0e686b3126e 0x19d4456803b059a) (w 0xe44a892b0cee 0x3f4a10dc8ad1fbe 0xb482f81e30346 0x225410d882d015a)) (q (w 0x24a402281e50076 0x24ac33a8677016a 0x2b40e7882c805b 0x162a05ac03b010a) (w 0x2d5c578421b866e 0x376c72c8ea50b0a 0x2474244894b0a9a 0x186430587c30cee))) (q (q (w 0xf2401d89110602 0x121c20c42ad9186 0xab648882ad1246 0x6c04381191559) (w 0x73c0e68cd705f2 0x87c41687e90f86 0x21640228213043a 0xab21c3c90f11a6)) (q (w 0xf2413d8387016a 0x1b9c35b86f30f2e 0x330c1d783a30dda 0x40cc0e642ad9186) (w 0x3ee407e4387816a 0xad43b144199246 0x15ec33b8439085f 0x9ec5b38553197e)))) (q (q (q (w 0x184c47a845b8792 0x277c37987970832 0xe8c37686e70e6a 0x240c4618cc3075e) (w 0x10664958859055a 0x3f8a25ec3831251 0x36c3f444bf8712 0xe441b140db8a2a)) (q (w 0x163e1c68abc8983 0x4c43f488951a16 0x16de01d81170242 0xab614d82ad1159) (w 0x21444a82a114d1 0x259c5ae81310b6e 0x170e48181cb0076 0x24aa2e9c33b144d))) (q (q (w 0x3f2428645d5875e 0x18464788ac8a1b 0x1f0a2f6c3750bcb 0x11b401d847720c6) (w 0x9a4135803c8bff 0x19366eb84688c8f 0x214813464f85d2 0x189c54546538076)) (q (w 0x2c0459f85f70586 0x29bc1e546279646 0x404439b86fd1186 0xbac313842d11ea) (w 0xbb4030803b015a 0x1cb45b34697835a 0x230c030892b1922 0xbac313842d11ea))))) (q (q (q (q (w 0xa6c176803b015a 0x24aa34dc0610832 0x18447a88c31852 0x23946e288ad05da) (w 0x29142b881370296 0x22b434d81830076 0xa8c34b880a8d3b 0x1e9c0f18fd90172)) (q (w 0x22b434d81830d3a 0x1fc447246978076 0x1d3c6f78d8508da 0x95437d8a7d13be) (w 0x230c1b98a15079a 0x1a5c3f4905f112a 0x1a743d381e3022e 0xbb4456869b0306))) (q (q (w 0x1a5e2b880610076 0x277c0b280b70af9 0xd5c6e286e10d46 0x52c50a837311ca) (w 0x366482f874f112a 0x1fa42b88061022e 0xa8c05682e904aa 0x2de01d8697146a)) (q (w 0xa6c03081830831 0x59601d8a35115a 0x32f43e180b71185 0x1a5c01d8165148a) (w 0x202c22a8418816f 0xa6c03088ad016e 0x2de34b803b146a 0x7820b2c64f0c65)))) (q (q (q (w 0x3f6405c80ad008a 0x2dc01d86971826 0x29141518fd88173 0x2dc34b803b146a) (w 0xb4c39540b78172 0x1847ef83868173 0x225405b882d115a 0xb9c14d841885a7)) (q (w 0x24aa1c3c0610076 0xe1c04f87c31d2e 0x20b4030803b0332 0x23d44568923016e) (w 0xe1e16989370e7a 0x15ec494846d16a1 0x1844ee855301b6 0x1cf41c3892b11ea))) (q (q (w 0x1062169c2d3126e 0x20b403083879fbe 0xb8c456829b016e 0xb4e01d82d304d6) (w 0x1f0c35987990005 0xa6c173809f016a 0x154c0cc8419075e 0xd3c46188f5115a)) (q (w 0x24ac05b882d00c2 0x116c4e440038076 0x29343cc86f30e7a 0x2d14359893706a2) (w 0x23d40cc89a11f7a 0x20b40308859010a 0x22b41d78895016e 0xa6c1c3445b9256)))))) (q (q (q (q (q (w 0x20b4030803b05ce 0x116c4614387816e 0x22b41c3809f0f86 0xec169891d0c16) (w 0x324445640038006 0x18417688c31256 0x24dc37982d38006 0x2dc4168061039e)) (q (w 0x6cc07f817a870f 0x18440582250ac6 0xec18680b70ae2 0x197419842258006) (w 0x19cc1a880e30972 0x22b40c883a10cee 0xb3446988590562 0x1b9c04380891186))) (q (q (w 0x24dc0e686f50f32 0xc343e182d30de6 0x1841c380030076 0x64649580b7105a) (w 0x19fc07185d50741 0x216420c829f0d92 0x1b9c01d82cd11a6 0x20b40308937039a)) (q (w 0x43c0be429f816e 0x339c4958027044a 0x1c1c19285a3069e 0x38c00286850daa) (w 0xa6c1d582eb0742 0x21644568419053e 0xcb430982cd11a6 0x214183830b1aaa)))) (q (q (q (w 0x1f0c1c380870112 0x1aac37384f7061a 0x24dc0e681170dea 0x230c0c883cd0de6) (w 0x18400182ed0076 0x13ba002c0b7105a 0x1434494843717ea 0x143f4906b0a2a)) (q (w 0x244448788d310b2 0x1f0c1c380870112 0x73408b84f7061a 0x6441e686f3126e) (w 0xc176803b1186 0x1605b882d00c2 0x145444a838b1251 0x9e05b882d023e))) (q (q (w 0x9f4342855f0af5 0x2a1409385110a16 0x163c1c988951252 0x1449580270fd2) (w 0x1bec49b89df039a 0x21640c883cd0de6 0xbb4030890f11a6 0xc1c1858d551186)) (q (w 0x1f0c1c380870112 0x20b4001803b061a 0x1bf41694005816e 0x14495823d0e92) (w 0x259c2e19036800b 0x15c4030891116ba 0x182c48e80b7105a 0x2872013c0051246))))) (q (q (q (q (w 0x1f0c47283050b6e 0x17fc23b83e907f6 0x20b4030803b004e 0x182c48e8003016e) (w 0x3e9a013c0051246 0x23943d083050b6e 0x15cc6a283390f86 0x185c237847308ee)) (q (w 0x18448788d308da 0x13dc00180b7105a 0xec01380db1256 0x14491860b123a) (w 0x1847dc8c5a8007 0xc49580b7105a 0x404c1c88fe28007 0x16dc09882a1112a))) (q (q (w 0x45c5ef88e51b8a 0x13dc06d89290006 0x248c305891d004e 0x20b42b8803b000a) (w 0xa144164003816e 0xb82001c003016e 0x1601d88e51fda 0xc48185ef1649)) (q (w 0x1647283fb000a 0x251a013c2911791 0x428458480b788f6 0xf940138f072026) (w 0x240c01d891107f6 0x1600288e50006 0x1424483fb20c5 0x239401d80031206)))) (q (q (q (w 0x239462c90a0800b 0x23940cf803b000a 0x1600189031222 0x24ac46183011921) (w 0x20b44d089370de6 0x119c58087c3010a 0x24440d3894b0862 0xf84456803b00c2)) (q (w 0x36e001890311ea 0x1bcc0cc8937185d 0x32443e187e9105a 0x1d1410f821d0426) (w 0xc4818061008a 0x1f0a071c92b115a 0x179437a80511d5e 0x202c336818f06d6))) (q (q (w 0x107c1f38cd109a2 0x38c2c3858b0a9a 0x18401d82cd075e 0x240c4888b11115a) (w 0x23d4461892b0006 0x36e49180db000a 0x60c0cc89d51059 0x2d417541918076)) (q (w 0x9ac72c86f3126e 0x7820cfc03b00c2 0x2d441682eb1e1a 0x1bcc49b8a0d1326) (w 0x67c44a85ed06ea 0x23d40718191055a 0x18449588c3075e 0x1401d80031206))))))) (q (q (q (q (q (q (w 0x248c06d8929115a 0x2f4c22a880a816b 0x10640c180031206 0x36e45680610536) (w 0xbaa071c6530009 0x20b412a80e301b6 0x24dc506899306ae 0x4941b983c90de6)) (q (w 0xefc47a875b0fd2 0x240c0308911112a 0x2d4002803b0006 0x36e46183a7115a) (w 0xef43ad82c71625 0x9ac797833d077e 0x2d401d891101b6 0x19da06dc0031206))) (q (q (w 0xf2437a87991bb6 0x2c3c2fc8601207e 0x184171826b112a 0x202c456892b076a) (w 0xc48180b51186 0x115415641918076 0x240c030892b0322 0x64640588ad0006)) (q (w 0x376c0c784130831 0x1aac3cc892b11ea 0x1f0c53783cb0dea 0x644176830d1186) (w 0x18401d82cd1016 0x64645680b50c26 0xabc02e843d0625 0x1bcc4f78b870a92)))) (q (q (q (w 0x20476e419f9922 0x67c2a68c5f07c2 0xb3420c90750206 0x240c488875b0c26) (w 0x24dc18683070006 0xec4618c910de6 0x38a112c06105da 0x77c0ee87a70292)) (q (w 0x8940c18199105a 0x230c64886f3126e 0x22b4002806105da 0x2d4495819101b6) (w 0x3342071c8f50076 0x2c3a112cc9313ca 0x133c24c8e470c06 0x317c2c4858707c2))) (q (q (w 0x240c05a8911044a 0x38c0c880db0006 0x24ac5f588f481b7 0x48446188ad00c2) (w 0x1406d8213105a 0x24440c8875b0fd2 0x160018903016a 0xab47b3904105c5)) (q (w 0x20b43ad87e900c2 0xbb449583af0426 0x244401d80b5000a 0x64406d88c3115a) (w 0x20b47ef80031206 0x22b40c880db0426 0xb7a002c0031206 0xec2f586310bea))))) (q (q (q (q (w 0x248c0018903090e 0x2d6002891d0c16 0x31da06dc64d05d5 0x24dc06d8085015a) (w 0x18ac13088f50de6 0xd3c030803b0c62 0x248c0018903090e 0x36e002891d0c16)) (q (w 0x1fa2071c62519e1 0x20b477b8ddb0eb6 0x2e1c4888085015a 0xd3c071863305da) (w 0xc48184870076 0x1448e860b1246 0xebc05a80db0bf2 0x18445688c31256))) (q (q (w 0x11a401a8ce681b7 0xec05a80db05d6 0xc4818487069e 0x1448e860b1246) (w 0x36e0029022816b 0x14840c8c0051399 0x240c4888b11044b 0x874022423d8006)) (q (w 0x230c03090190fd2 0x240c2c480db09ee 0xa1611e89290006 0x48441682130089) (w 0x254433285ab09be 0x1fa41c185e50dee 0x33f4472819116ae 0x8f44948285143e)))) (q (q (q (w 0x240c488858901b6 0x230c002891d0006 0x20b20c8c4f71256 0x214056838311b6) (w 0x2c2410d87e911ca 0x18448883e316ae 0x240c2bf88c3000a 0xec64982ed0006)) (q (w 0x2eea11ec9290322 0x15fc488823d044a 0x3fac00189030322 0x36a0c8c005123a) (w 0xc4818191090e 0x646178892a81b7 0x15a43f485db0979 0x230c2f289110eb6))) (q (q (w 0x64413087931256 0x240c06d8ae500c2 0x36c4e780450006 0x1f0a022c0031206) (w 0x17e4318830d005a 0x11437a87990cee 0x2b944e7854d0322 0xc481803b090e)) (q (w 0x36c49580b51186 0xe002891d1fd6 0x2102002c0651ff9 0x3aaa016ca69014a) (w 0x5d476f82bf0582 0x1acc1c58a4d0022 0x66451081d3118a 0x29cc00188c7116e)))))) (q (q (q (q (q (w 0x3c4a01dc36b117a 0x11645b8fe10332 0x206c45a803b0fad 0x5240a6813901d6) (w 0x35b40428005005a 0x226c1358a6905c6 0x1651381171c5e 0x42440008cd303d1)) (q (w 0x27c62a846109ee 0xc02288c7116e 0x21453985f11dde 0x168c45d88b3117a) (w 0x3e9445a81171136 0x1f5c4f4881b04d6 0x1415188410272 0x38844a24001944e))) (q (q (w 0x1cac5fe86b90a9a 0x206c45b8fe10332 0xc45a87d70a12 0x38d41c5833d118a) (w 0x3ac00082e9051a 0x21044f480f10272 0x1415082a31f4a 0x45c44d826b117a)) (q (w 0x29c2000ce2f144e 0x400380091ade 0x21142f88d6c8003 0x9ac1938dc70736) (w 0x29c2002c15b0002 0x72c0028c6b1f9a 0x1632d815b04d6 0x29f46838ec71651)))) (q (q (q (w 0x196c002881b18de 0x112002c00104d6 0x214056881b0242 0x371c1c78d5f1ae6) (w 0x444d826b064e 0xb600288c5116a 0x9346e0840b14e1 0x2314016832b0492)) (q (w 0x16000826b000a 0x2b440d81210075 0xa846b982e3010a 0xcac6af80f701de) (w 0x23147df8c991b8e 0x9ac00284f70a12 0x1645a80011136 0x22dc016c4a10555))) (q (q (w 0x29a42c680ad1036 0x41247838391052a 0x9ac45e83271b8e 0xc00083191136) (w 0xcaa01dc8691f96 0x22d4000803b097e 0x21a400287d7091e 0xcec1c690068077)) (q (w 0x1f5c01d86bb05c6 0x413588bd000a 0x199c54b400590d2 0xc1c6e3832b0652) (w 0x18942fb403b849a 0xc9c122840b00d2 0x271c200803b06b6 0x3f2c000826b117a))))) (q (q (q (q (w 0x190c720403b94d2 0x7bc46288c703a2 0x2443eb8dc10f66 0x45c68381470816) (w 0x35946358e291036 0x22f41ad83270676 0xc000831904d6 0x3ec5b24045810a)) (q (w 0x9346e3832b0652 0x29a401d858d008a 0xee7e5800104d6 0x3c1c1938fe718d5) (w 0x22f47e5803b0546 0x2d9201dc00104d6 0x1aec19480459ef2 0x9ac00080050076))) (q (q (w 0x534420400190d2 0xb1c1de400582aa 0x1834000899c8077 0xf8c67e40618c26) (w 0x24430587e68123 0x69c2188a010fca 0x14643f18b090a42 0x216c0c78bf08123)) (q (w 0x337205ac3af0aba 0x15340f287d715e2 0x1fb40488ae5139e 0x190c00140db8faa) (w 0x36e3f587ed01b6 0x3bb2075c3dd12c5 0xf2c38e85e105da 0xdac1ce86fd0a82)))) (q (q (q (w 0x2b0c550860f0f42 0x273c0f280030c86 0xebc3f587e50122 0x1f543f680db0fae) (w 0x36e0488ae50a9a 0x27bc3cc8c070fa9 0x2d3437986f50dce 0x1344336836b0fae)) (q (w 0x2444e781e515ca 0x3ee580822281df 0x30407d860f0fa1 0xf9c7da8ca108ce) (w 0x1f743e4800301de 0x273c2438c8719a2 0x1f8c3f280db15ca 0x3512060c7ed0122))) (q (q (w 0xc6471740db890e 0x24406d80c081df 0x3ee850839c8183 0x5d6305860d0fca) (w 0x3043f38091000e 0x30452587e68323 0x74e0c88d1b03c6 0x2b62112c0c11ce9)) (q (w 0x13bc07c87cf18ca 0x346c112839d09e6 0x3040e980910322 0x1f7418e82aa8323) (w 0x100424e87d30b1a 0x1f941ce8b9718fa 0x244305860d02ea 0x6443e580c10fce)))))))) (q (q (q (q (q (q (q (w 0x3952060c7d50006 0x68465e4175861a 0x122c3d58a8f0f9e 0x183430787e70fca) (w 0x40e417541918fa2 0x3c43e780310066 0x40c749809b03c2 0x19a46de41918322)) (q (w 0x68411a41d389ee 0x154451b42258346 0x6447bb423d8a9e 0x79434987df1e3a) (w 0x112403f8b4e8323 0xb3c1cf424d88fe 0x1f5a130c31d1a4a 0x49444942858322))) (q (q (w 0x4946fe42918fce 0x123475242958fbe 0x13dc4e7429f8ad2 0xac608f80c0855b) (w 0x59a167c49d1695 0x121c23342d3890e 0xb8674f85c085bf 0x2312158c2b11c85)) (q (w 0xaf46e842f1a17a 0x122415280d305ce 0x1bac0f4809f1b66 0x79c306839d03ca) (w 0x3cc46042bd99c6 0x79c0f486eb057a 0x39c4eb42bd99c6 0x83400943139b96)))) (q (q (q (w 0x7d445f43259082 0x26cc40c43298f7e 0x2302195c81b1062 0x7c43d243318842) (w 0x7d43e543398f52 0x202219cc339040e 0xebc1d040218042 0xdb484c433b8332)) (q (w 0x381a19ec27b063a 0x3a243d94351860e 0xe1e15483ca86b7 0x18ba1dac9951155) (w 0x7840ee809d0342 0x2b44c243bf83ca 0x104e1ba8e1e8803 0x1dba20ccd871071))) (q (q (w 0x22f420044219f66 0x22f47a144559fde 0x1fec3b788b688b7 0x4282239c89b118e) (w 0x22e445b89dd09ee 0x1c46384730426 0x60c7d587fa88e7 0x1ba42398a3b0206)) (q (w 0xd6437086dd13be 0x231c18e845b022e 0x115453e82551136 0x28467544558006) (w 0x68c521445b800e 0xbb4645874888e7 0x38c2246ca050af2 0x23da25ec6f3141a))))) (q (q (q (q (w 0x71a25fc8eb0a02 0x5842bd44cf8216 0x2314406855519c2 0x22bc489885d120a) (w 0x14565158c268a1b 0x3b607681ab0389 0x7164828ed11019 0x3d2a2aac20b0321)) (q (w 0x128450d457f9856 0x85c578458f967a 0x2b0c4b286728b57 0x26c17445b78c86) (w 0x36ea131c2630612 0x76e0ed80cf00ee 0x1212184cfa11105 0x7c444145c38222))) (q (q (w 0x7ac59888168bab 0x222c10087af03ca 0x223c3fb8883040a 0x2d5c0c385848bb7) (w 0x76e0ed8308830f 0x7940bb8dbb0611 0xc240dc81da8613 0x33c03f8077030e)) (q (w 0x61e2ed81e5111e 0x220c7d083111b75 0x223c0c081771262 0x33bc2e185db03ca) (w 0x61e2ed888f030e 0x23e04780951071 0x2560f2840f0301 0x176c04a810519e5)))) (q (q (q (w 0x12447324095830e 0x336a0c0c0cd019e 0x20e20c3c28d0686 0x5e408281b9214e) (w 0x1dc20781e51b76 0x33bc7d040778bb6 0x176c447888300ee 0x7241a183bc80ef)) (q (w 0x223c7a485691536 0xef20dcc5db03ca 0x38cc6dd41db857e 0x1dc2ed81b91f42) (w 0x35a0dcc09502d2 0x365c7c48a9b030e 0x20e47d080f11e92 0x176c0f2888f1b76))) (q (q (w 0x1dc44181b902d2 0x61e0158093012a 0x40c7c482bf0301 0x3e846dd813d0886) (w 0x61c06680cf1b2e 0x223c0b488830372 0x1dc04a85db03ca 0x1dc447900e819b)) (q (w 0x79406681790222 0x35a0b4c5db081e 0x3d246cb8399051a 0x223c0b4808f1f42) (w 0x4441a28077012a 0x7940668179020a 0x1de44185db081e 0x23e441809d1f41)))))) (q (q (q (q (q (w 0x23c668840f0b09 0x176c0f2888f017e 0x176a047c077008e 0x3ca204ac88f19de) (w 0x11c668807f0186 0x3e8422181de817f 0xfc2ed81e51106 0x1de04a808f00ee)) (q (w 0x220c106805b1115 0x1dc3d781e5111e 0x222c4e58cd0811f 0x223c4418d3d041a) (w 0x23c03b87af0bb6 0x23e64a87ae80ef 0x25603b85d50fa5 0x25440b8495011d))) (q (q (w 0x1dc3e985db111e 0x1a2c445408f881e 0x1de03b87d3011e 0x223c207821f1d61) (w 0x25603b885e811f 0x2144f78e8f1265 0x220404a8fbd0de6 0x22242c58213102e)) (q (w 0x153466888990902 0x220c2078077111e 0x2f7c687409595e2 0x36740e640c3822e) (w 0x1bcc49b80c38186 0xc043058f971122 0x220c1098893102e 0x1ebc03b858715ca)))) (q (q (q (w 0x25604a840f011e 0x103c109888f1a71 0xbb42fc8b86819b 0x2541ef84831102) (w 0x2264572854d19a2 0x1dc447821d1106 0x2e944e78ba5081e 0x9404a40d7881e)) (q (w 0x223c2c58cd3043a 0x5a624380d7081e 0x223c69c821d0185 0x103c066881700ee) (w 0x19ca061c93701ae 0x2d5444040cd8c32 0x1ebc44183010796 0x224c06186f3011e))) (q (q (w 0x34e2047c07702d2 0x25410e805b1cce 0x3bec4624095911e 0x35e0d181dc8187) (w 0x226c3fc82051145 0x6066ac839c82d3 0x91c6d183071c79 0x6e6183839c830f)) (q (w 0x23da0efd04711d5 0x2f5c3304309831e 0xc24406431186ea 0x40431186988613) (w 0xccc06f849f06e6 0x15243ba843f00a6 0x1bcc0da81b310fe 0x1bb437386ad0e6a))))) (q (q (q (q (w 0xc740c783ad0742 0xd5412f835280a7 0x4060a58d0481bf 0x22e212fc20b1f15) (w 0x97e142825f1bc6 0x23fc45f8205100d 0x1f14100880c8667 0xe66145800e86a7)) (q (w 0x2840538d63109d 0x10fe321881287bf 0x3c22221c3930d29 0x428a248cd25154a) (w 0x2cb442044958eee 0x213c10688408ad3 0x1a343be45c38026 0x22ac67088088bab))) (q (q (w 0x29c13682ea8bb7 0x17ae3a58ed08bcb 0x22ac4048893076a 0x2f041a384a68bdb) (w 0xd1e18583071dc6 0x1ca44ef85790529 0x17fe56a88f8852b 0x188e45b8d11183a)) (q (w 0x2412312c4a10789 0x68443e464d91be 0x2bec463464f8346 0x157452a4653a10e) (w 0x19a63cb8c328ccf 0x1cdc4f78e1d0dfa 0x19fe2ae866717f2 0x2422342c3af1231)))) (q (q (q (w 0x1834305839d138e 0x2432345c59d0b36 0x1674345868d9382 0x182c729468b8b3e) (w 0x1674305868c8d2f 0xc74001468d8b3e 0x229c34281991492 0x93c423813111de)) (q (w 0x357c662824b04a2 0x223c12782510496 0x16742e082550d16 0x2a0c78046998b36) (w 0x93c125825106d6 0x39f429a85a08d37 0x1a3434c89088b43 0x1a342e089088d33))) (q (q (w 0x30e234ec59d0b36 0x1a147fd46a18a46 0xc4ea88a70306 0x9446af869b03ca) (w 0x1a64413888f049e 0x2424634869d04aa 0x1a2c2cd859d0d1a 0x284c3db468d8496)) (q (w 0xc45386851a4a 0x9446af869b111e 0x9542d08915049e 0x1a34125868b0d3a) (w 0x1a165068d248b43 0x1ef41068c7311dd 0x18b423682ed061a 0x357c2cf859d0c56))))))) (q (q (q (q (q (q (w 0x92c43185a111fa 0x1a2e4538251049e 0x92c3158bd50c59 0x1a2c2cf859d049e) (w 0xdd428084168b3f 0x1a2e0aa84928c5b 0x2432346c1550e01 0x944125859f0d2e)) (q (w 0x40ec4864697849e 0x193c522459f8b3e 0x45c0988805104e 0x211c2508a170842) (w 0xc7447785531a4e 0xfa42cf89c7111e 0x17042df8255006a 0x168447e859d0b36))) (q (q (w 0x93c1258863114e 0xc34b85a304a2 0x93e78b884e8497 0x2052128c9a50126) (w 0x12c22cdc0f50db2 0x385c415459d81ea 0x1174417839d0c1a 0x280423687a9066a)) (q (w 0xe7440d873b00d2 0x166c015859d09ca 0x417219ac0f50db2 0x39c6d2459b8db2) (w 0x20a44b7824b01d6 0x29dc39d81a71a8a 0x92c07a859d09ca 0x18342cd839c81d7)))) (q (q (q (w 0x1314572882b20e6 0x139453b873b01d6 0x2b22075c0f50b3a 0x208c2748983066a) (w 0x3d453b873b01d6 0x15ea075c59d09ca 0x2f14302433593e2 0x3d423580931462)) (q (w 0x31022cdc4e514ee 0x421c4e4459f89ca 0x704544857b1172 0x74449b873d044e) (w 0x56449245a188da 0x230453c836b0706 0x118c2d080c1164a 0xe740a381170c1a))) (q (q (w 0x22e40f687fa82b3 0x3d40ac41ed916e 0x3ac2cd84e514ee 0x131426384c9010a) (w 0x17c0328adb0b3e 0x7940e081e882b3 0xbcc774857a8b43 0x11b40e081ed1a2e)) (q (w 0x1cf45928463044e 0x7440ac893705ee 0x19402f839d0b42 0x166c0a3811715b6) (w 0x1314264808501d6 0xbb453c405f8b3e 0x56674d82e306d6 0x8d442080af0672))))) (q (q (q (q (w 0x45c042805f13a6 0x51c2728a7701ea 0x17e23580eb0b36 0x1d320f6c19910a5) (w 0x302171c60f086a 0x166e4d283391f5a 0x29dc02f8d2d05c5 0x25122cfc0f509ca)) (q (w 0x10d468641ed83da 0x29dc02f859f073a 0x2ba2cfc0f509ca 0x274c11a884102b2) (w 0x166c2cf808500d2 0x29dc07580f5022e 0x1a602f814709ca 0x1b5a057c2e31461))) (q (q (w 0x3434245839d0c1a 0x3d42728a7708d2 0x29dc07a8bc5015e 0x2be034805f09ca) (w 0xbac24590551269 0x1a4049835d08d2 0x17c057806f015e 0x3a6c21a805e80d3)) (q (w 0x3d42728a7700d2 0x7b4451405f8b3a 0x2fcc709406991d6 0x2be57583ca80df) (w 0x17c075c4e90b39 0x566474892c80bf 0x23ca1aec6531c35 0x3a742bd459b8e1e)))) (q (q (q (w 0x10b419a459f8f76 0xcc1b2846b08da 0x16862a983358056 0x17060348c0918b5) (w 0x1f2c40c837315a9 0x170440d88171062 0x6ac1138cf51512 0x1c728849d022e)) (q (w 0x170607a842d02ae 0x208c4108dab0669 0x11ac23685c0866b 0x17c0ab802b0d9e) (w 0x131426483e101ea 0x139427480031882 0x25ec46f45c18b3a 0x2fd4517857b1c06))) (q (q (w 0x15ea327c24b06d6 0x2262329c8b91c06 0x20dc442888b0032 0xbcc53c864f111a) (w 0x24dc379873d0ca6 0x22c53081d108da 0x11b439e859f059a 0xb347998a61126e)) (q (w 0x20f42a98b988033 0xe7484f884f13f6 0x6662083e10032 0x2f0413889d911ed) (w 0x1acc307877911e2 0x11ac1ce808503a2 0x212c47c8435213e 0x66257849d0032)))))) (q (q (q (q (q (w 0x351423184351ee5 0x666208019151a 0x2f041388ab118c5 0x183c39e88290f46) (w 0xe742368a8d0af6 0x1cec21a909f08c6 0x127400c88231b56 0x5144d284af1882)) (q (w 0x3d402f81170b82 0x167427284e90006 0x154c397883c8033 0x1cec427884b13f6) (w 0x3d424e8117028a 0x1684458408b8b3a 0x45c034811703da 0x23ac31188a080d3))) (q (q (w 0x45c19a80691112 0x11ac2168003093a 0x17c04581570056 0x1a62ce84e901ea) (w 0x16740348145049d 0x260c0348f6901ea 0x662ce84e90032 0x1a647c81ed1161)) (q (w 0x20f2045c1f51081 0x10b46e981e50aee 0x12744a384631096 0x1cec042859d09d2) (w 0x92c07a80190056 0x11ec22f88e6866b 0x8d41218335090e 0x139407a802b1f6e)))) (q (q (q (w 0x3dca11ac0190b3a 0x121c27280f5178a 0x13a411a801908d2 0x291c71842438b3a) (w 0x71c1d38999063a 0x161c1118af1012a 0xbac14d82a10102 0x2c5c24384891756)) (q (w 0xc26384c90902 0x36da04ac24b034e 0xf9401383970cda 0x171468e85f305ca) (w 0x112423581ab012a 0x69c26384870912 0x2302013c24b08d2 0x20ac3e080959cc6))) (q (q (w 0x12241b583358c1a 0x2bc419a4397890e 0xe5c33684870912 0x90c0a28027073a) (w 0x8d423481a7098e 0x17c07a811713a6 0x642ce84e909ca 0x41f404a40278496)) (q (w 0x121c6d7860d0f82 0x45c2ca839d0912 0x6402f802709d2 0x13a42ca40958b3a) (w 0x161a11ac59d004e 0x69c262905102d6 0x16742728095046a 0x9c00381570032))))) (q (q (q (q (w 0x427c12580f500be 0x662ce84e9004e 0x6407a81530961 0x17e1b58360804f) (w 0x263204ad05f0739 0x5445e2815790fa 0x3d421a8a650b3a 0xac138416b8032)) (q (w 0x40a013c02708d6 0x28c11c4235841e 0x3d4013846b0056 0x640b580eb1646) (w 0xe7407a8604804f 0x640b580eb1646 0x3ac5c54027804e 0x9a015c01902d6))) (q (q (w 0x5ac00c802b162a 0x14744c3401981d6 0x562013c24b09ce 0xae33086650c86) (w 0x2572075c24b07cd 0x92c53140f58496 0x90e1258af282d7 0x69a138c24b15ed)) (q (w 0x92c4cf41a78496 0xd861258b08866b 0x2eaa1cbc24b130d 0x92c58843e78496) (w 0x12061258b568893 0x2a008c24b0021 0x92c63c400b8496 0x12c61258c60895f)))) (q (q (q (w 0x24c2264c24b18bd 0x92c64044e58496 0x13a61258cd289cf 0x30422cec24b0ed9) (w 0x92c684459f8496 0x17061258c8c8b43 0x138a2e2c24b1309 0x92c4a444e38496)) (q (w 0x188e12588728c0b 0x3892327c24b1ab5 0x92c73f46538496 0x1a661258ea48d2f) (w 0x38d234dc24b19dd 0x92c297469d8496 0x1b261258f428a5f 0x33f2366c24b1345))) (q (q (w 0x92c63d46d18496 0x1b561258e0e8da7 0x27fa36fc24b19a1 0x92c00746e58496) (w 0x1bae125875a801f 0x374a19bc24b066d 0x92c15247018496 0x1c1e1258f06854b)) (q (w 0x1212213c24b084d 0x92c4be44858496 0x1c761258e148e1f 0x1c8a229c24b08a5) (w 0x92c59847238496 0x1d1612588648e5b 0x27123a5c24b1e91 0x92c164474f8496))))))))) (q (q (q (q (q (q (q (q (w 0x1d0e12587428593 0x2b3a10dc24b0435 0x92c253475b8496 0x1d761258ece894f) (w 0xf5a3afc24b2049 0x92c16e43d78496 0x3ce12580f285bb 0x1e202dc24b00b5)) (q (w 0x92c76c40798496 0xc4e12583128ecf 0xa7a3b4c24b1775 0x92c200429f8496) (w 0x2fe12580be8803 0x420a3b6c24b1a71 0x92c1cc47778496 0x92e12583468733))) (q (q (w 0xf841ed86df0991 0xbd609282f4868f 0x206c19583af0199 0x190c40c879d0dee) (w 0x42041e540cd9056 0x4c459d432b9036 0xf5466f44c99192 0x645ef478187a6)) (q (w 0x1e1625787839746 0x323c44e444d889a 0xf4c1ea8ad28f17 0xf4c1e88db88f27) (w 0x1df439a88cb0f4b 0x1e9e44e80030f26 0x39da3dec5531955 0x84c258858709ee)))) (q (q (q (w 0x1ff42a68553119a 0x235c465876f0a86 0x1df434787290e6a 0xf4418e87930efe) (w 0x1e9c40e800307a6 0xf447ac47a7913a 0x3aec40e47c387a6 0xf4c1e887a50a96)) (q (w 0x1f4630788ce8f9f 0x42c23f1c5210f05 0x21aa3f4c3d3079e 0x1e9c3f8c8d10c1a) (w 0x201605585c08fff 0x1e9c468860b119d 0x204e264881c9017 0x22743be87930005))) (q (q (w 0x2be431388128f27 0x29421a8e9905d6 0x1ca43ff880b0546 0x54459d48138f26) (w 0xaac3e7881d022e 0xb341e983d51196 0x1f3c40986f08f9f 0x1ca43ff889d063a)) (q (w 0x232a3e7c7930e6a 0x204e52281830a96 0x132459d881d022e 0x1ca43ff83d307a2) (w 0x14b2264c7930e6a 0x233444e881d03e6 0x1b4c0a587d91196 0x1adc57c85c5004e))))) (q (q (q (q (w 0x202c26487830f26 0x2de05b836083e7 0x20743da81f7119a 0x23440f980ad013e) (w 0x1e4c4ef87ff0f4e 0x13243c184f707f6 0x1ff20f9c7cf1016 0x20740c1818f17a6)) (q (w 0xf4c1e887a50a96 0x7ce0f980028993 0x1e4e3f48a2b1799 0x1ed23d3cba91865) (w 0x1f3e40e857703ea 0x1bc457e80351a05 0x54c0d181a118d6 0x1ef23ffc1f3110a))) (q (q (w 0x1e0c46588d709ee 0x2b4435860f119e 0x7943dec3d307a2 0x54c3ff89ad03ba) (w 0x1bc23ffc1f3110a 0x1046ef87b51c66 0x233445981e5041a 0x1bc2405c1f3110a)) (q (w 0x22146ef8a331e9a 0x2d6c459481583e6 0xd8c743886a904f 0x22cc0d08149148a) (w 0x8443da81f3110a 0x12ec3784839902a 0x209c46a80c51072 0x2cd418c846d11a2)))) (q (q (q (w 0x1cf43c3863f0afa 0x1c9450f86fd0ef2 0x1f6428184db0e56 0x2054108820f0f6a) (w 0xf4c1ea83cf1016 0x1ffc46481f3110a 0x1712392c003119a 0x7cc44281530f7a)) (q (w 0x26c43c988d48f6b 0x183446888d70ac6 0x1e4e459820510d6 0x1ac51d8abf0e3d) (w 0x29a46f5813f00ce 0x1e4c0568a2704d6 0x1ff410287b51192 0x7cc44288b30e4a))) (q (q (w 0xe2413f4067919a 0x376446a427f86be 0x1c94466827f0c8e 0x2b40f0860b11a2) (w 0x2214307886b20be 0xc2c73d427f83e6 0x21ac056827f0dca 0x2214305860f11a2)) (q (w 0xeec46b427f83e6 0x1ff413f88cf00ce 0x1fc2033c8b30e4a 0x1f641c88d0b1dc6) (w 0x45c27b850311aa 0x232459d84db0fd2 0x7cc44283d3079e 0x417c409427f8f6a)))))) (q (q (q (q (q (w 0x9fc467860f10d6 0x18fc3be87290e6a 0x1ff410280670632 0xf4c1ea83d10e4a) (w 0xc0f988851166 0xeb47af4067919a 0x235452e878a84ff 0x13dc32086430dfa)) (q (w 0x1f0c6558c0f0e6e 0xf541e888d70aa6 0x20740fc800307a6 0x232c46688b300ce) (w 0x1e0c2728a0080cf 0x19941b58d0a86bf 0x13dc84f85c91e6a 0x34741fd87831a52))) (q (q (w 0x31fc0e844e584d6 0x1c7e37e86b9079a 0xfec3c18519072d 0x1dec3c088d6872f) (w 0x1c9600187a50e62 0x303c3fe854d1619 0x207446b86432042 0xf541e888cb0e4a)) (q (w 0x2354243800307a6 0x1c96033889d0e8a 0x2342369c6d31401 0x1f44435860d0e4a) (w 0x190c607472590d6 0x1b442a688d71196 0x23541e983d507a2 0x1ff23c5c0670006)))) (q (q (q (w 0x153437586750776 0x13dc2848ae50fb2 0x1e8c394879709b6 0x235c32187810efa) (w 0x182c468878b1192 0x19c45983d3079e 0xeee467800311aa 0x1ff437882131ae1)) (q (w 0x408440e80a1014e 0x22141e987a50992 0x1cd4392806703e6 0x232c00187810efa) (w 0x7cc442872504d6 0x23541dd889d11ae 0x1324056881c8143 0x29e39280670f4a))) (q (q (w 0x2cec31f81170411 0x29c3988a190ef6 0xf4c1ea8fed07f6 0x1c9400181f3110a) (w 0x36cc05687ce8413 0x19c45983d307a2 0x17bc53480850e4a 0x7cc44282090be2)) (q (w 0x82644e88cb0e4a 0x27c40e83390aed 0xf4c1e88085015a 0x37321ddc7251166) (w 0xe2c378862b1c5a 0x1b9421a85e90bea 0x121c81a83bb08ce 0x190418c88d10c3a))))) (q (q (q (q (w 0x1dec31c863f0c16 0xf5406280a70e62 0x284392806707a6 0x233c44e81f3110a) (w 0x19e46580030412 0x2861f9843101d5 0x35f48458e331081 0x17641c785a6814f)) (q (w 0x2d8c15f831483e7 0xafe32b80ea8413 0x27ea18ac1f9118d 0x17021ddc1510296) (w 0x122c67c43cf8152 0xf4e0a8906487a3 0xf561088d191b1d 0x13262b684c50ca5))) (q (q (w 0x7322b6c2471f61 0x7bc40d45c19692 0x176619c87d70f66 0x1702378c97520f5) (w 0x154c5c747258332 0x1e2e1068ecc8f03 0x2a423c9c1fd0ee9 0x41fc45547a5840e)) (q (w 0x249c4608893124a 0x22e46c588b68f6b 0x1a2408b85c48f7b 0x1bcc5068e5706ae) (w 0x21416d82d7079a 0x15f417b8ac085b7 0x251c480846d090a 0x13dc29180f50a3a)))) (q (q (q (w 0x1f9c3448bdf07f6 0x224c08b811f0262 0x41f444982db13ce 0x84460c42dba172) (w 0x17762ee88e086af 0x371a2bac5630ae9 0x7c446047c39c6e 0x3e44149817a8f9f)) (q (w 0xa4e0828523043a 0x20ac6ea8eb30d61 0x111c3b146b1924e 0x215435881b5197e) (w 0x1acc3cc86ab1d66 0x20244938b4d04f6 0x73c49b86f3209e 0x413c35882b51056))) (q (q (w 0x20ac0e789370de6 0xae43418764856b 0x39400d843d00ae 0x1dc42a481b50cee) (w 0x27bc3558799039a 0x157437986f5126e 0x375446040e580ce 0xf2413d87728573)) (q (w 0x9ee37e868f0796 0x2302223d07d0cc5 0x12441545499f3a 0x47c0f88ad48093) (w 0x12f43ba46ab86e6 0x24040c785ec897b 0x77410782171012 0x23cc47184a1026e))))))) (q (q (q (q (q (q (w 0x14cc36f45ed9156 0x1ac609b8a448a67 0x24d22f6c5ed0005 0x263a3b2c13717be) (w 0x1bec4ef85791532 0x240483e820d1522 0x1d9427b85230a52 0x1ac41ce90690f82)) (q (w 0x17b609b88c10bda 0x230427b83b5186d 0x16d2358c98f1012 0x243588bdf08a2) (w 0x108449344519202 0xc6400184a11156 0x29d2358c8f30982 0x23047b18c3718ae))) (q (q (w 0x1ac4480898f1012 0x2914575845111c6 0x314c10a81371182 0x240431b898f1012) (w 0xf62228c5ed0c52 0x8147c1857913be 0x230440488ab131e 0xa2f6c925076a)) (q (w 0x23cc1ec873514aa 0x6841da88c11156 0x2743e046298306 0x1a8447186290402) (w 0x24046bb88c11012 0x68407b84c10bda 0x4dc228818301f2 0x18a62ae89268bdb)))) (q (q (q (w 0x68440488f30bda 0x18a447945ed88a2 0x18a622881a11012 0xc18e84a10841) (w 0x24d2358c8ab11e6 0x249c35888e3179e 0x684404821720b6 0x18a42f6889308a2)) (q (w 0x23cc02980028d63 0x230444988091156 0x68435885490c52 0x37d2029c5ed08a2) (w 0x277449344518536 0x17b61088e928a93 0x1bf435287f50799 0x4074460872b06e6))) (q (q (w 0x3dd408b889310e2 0x14c3f388f3148a 0x154c49346298342 0x18a41ce860f1702) (w 0x238c79c88550f82 0x23cc02980031e32 0xdcc421462980ce 0xf14460831d0e56)) (q (w 0x35f444982911156 0x128402987e70c52 0x18a6479800311c6 0x1bf446083730f49) (w 0x13dc438872b0d63 0x224c47987e70eda 0x14c0d08c530522 0x1f04109905b073a))))) (q (q (q (q (w 0x238c31489010006 0x282314c1a1197a 0x12247b78b7117b6 0x86430d8765926a) (w 0x3c44d487648ee3 0x176a078c2190ee2 0x3c4480904d1e5a 0xc47184a100a6)) (q (w 0x249a078c62911e6 0x1bcc4f787658cce 0x63c4608a45015e 0x23cc0a488ab076a) (w 0x1f9c3e081fb11c6 0x18a4078880900a6 0xdcc25e40af8006 0x224c3e081fb1182))) (q (q (w 0x1f9c05782911156 0x3c440488e300a6 0xe8a057c0030c52 0x1bf434783cb08a2) (w 0xa4439b87648523 0x60c45588c1076a 0x3c43e081fb015e 0x23cc47186291012)) (q (w 0x2be00180530fce 0x11ec57380ad0f59 0x133a078c14b0d9a 0x277c2a442919bba) (w 0x13dc1b587a50df6 0x24d45b28bdf16ea 0x27405687c1073a 0x230402987e711e6)))) (q (q (q (w 0x52c07883bf1202 0x252c25740ad815e 0x24d42da84ef0452 0x78c2e280f90342) (w 0x3c448080ad03c2 0x2bc0a580530012 0x154c4f18c8e815b 0x8445228aea81e3)) (q (w 0x1e4c1e688090342 0xdcc0f280af0296 0x14c3f380ad1126 0x347c24e8c3a88a3) (w 0x2b72267c93516ca 0x29140c181a1076a 0x1bcc37387a3099e 0x52c00488c108a2))) (q (q (w 0x224c001831d015e 0x1ac43e04451815a 0x24d426783d70efe 0xc74228905b073a) (w 0x52c05688931156 0x1f9c0048003015e 0x2fc069405380a6 0x2b624482a501aa)) (q (w 0x249a02dc53300b5 0x16c3b640af875e 0x2fe23d8ae680b7 0x23cc4d080850d9a) (w 0xf6435b80531056 0x40ac460800d0dae 0xa9645580531056 0xfac4928505184d)))))) (q (q (q (q (q (w 0x19e407b8a370982 0x155c2ac80570386 0x41410e83850a9a 0x268452a8ff5025e) (w 0x1ca439a89450662 0x215406c83d90d6e 0xe74555891b1216 0x14c415902b05b2)) (q (w 0x22ac1d7800311e6 0x16a0e1c0671182 0x70c471405b843a 0x230445583af054a) (w 0x1bcc1c3822c8387 0x24dc02e837f06f6 0x1c9421581ed0fce 0x70c08b8139039a))) (q (q (w 0x242c15288e30942 0x40ac1d782d90006 0x230445580531056 0x13f44e141c391e6) (w 0x7b450c843b09ba 0xcc409086b50e5e 0x20ac479890b0942 0xa9603387e71156)) (q (w 0x10a20e1c1c3124d 0x70c0f887e70d36 0x70e46080531056 0x111a198c7791a45) (w 0x353450f87871c32 0x14d447189250942 0x20ac47984f70a46 0xc0e1889300a6)))) (q (q (q (w 0x1c021ecc21d0eda 0xa4c02583db0846 0x1b54501404b9f22 0x2492149c76d06c2) (w 0x224c493843f0d2e 0x12841ec87e70386 0x23cc001829311c6 0x60c0868cf487d7)) (q (w 0x1624617847b034e 0x13dc438872b0d72 0xa4c47183eb0b0e 0xc479800d0f82) (w 0x20ac1ec82b10fce 0xa4e0e1889300a6 0x214244833719d9 0x13dc479882b12c2))) (q (q (w 0xa4c029882b0f9e 0x3abc00183d90fce 0x1d0c47143378526 0x3012149c293066e) (w 0x5a19bc8ab2056 0x21c37e86b90d4a 0x19c43889610e56 0x23041b98336802f)) (q (w 0x1f9c158829303ca 0xc0e1889307b2 0x22aa0e1c0531056 0x20244798927180e) (w 0x1acc3cc8a4d0dd2 0x20ac0e18eb7039a 0x14c0e182b900a6 0x108416789248527))))) (q (q (q (q (w 0x22ac2ae831d103e 0x238c08b88f3124e 0xa4c0e188090262 0xad2149c0531056) (w 0x1b3423d843110ee 0x23046ea882b1d6e 0x23cc493855d00a6 0x224c00686d71012)) (q (w 0x2492006c1c30526 0x190470c87e70c3a 0x128460089f70242 0x249c2ae800d11c6) (w 0x20ac75b880911e6 0xa4c44988c11baa 0x6d2006c0530386 0x3400140b38166))) (q (q (w 0xad603386828387 0x1c2215cc0670e09 0x19c38542cf80ce 0xfae03386c087b3) (w 0x19f2223c0670cf1 0x19c665445180ce 0x13060338b8088f7 0x1e6a267c0671965)) (q (w 0x19c61044dd80ce 0x1526033855e8a67 0x28922afc0671509 0x19c611461d80ce) (w 0x66e033819a8c53 0x9f233cc067202d 0x19c046427d80ce 0xace03382b2811b)))) (q (q (q (w 0x178a33ec0670e8d 0x19c11e45e380ce 0x19e03385b6847b 0x30222dbc0a50ea1) (w 0x15c42aa46838396 0x18e0e580628aab 0xa5214fc29f0ecd 0x7bc00b429589ae)) (q (w 0x1e0c5d88b64802f 0x135e6c9893483df 0x7a2352c0611181 0x20c2358c9a51fca) (w 0x1b0646387c71282 0x256a36bcfcb062d 0x1d3c0f347058b6a 0x1c260f28ce303d2))) (q (q (w 0x1c2e0988faf1765 0x20c23a3c5631541 0x370218ac907062a 0x82c1e6474f84d6) (w 0xdac39586fd118e 0x1fb447c8ea7184e 0x13dc2738003099a 0x2d441768745120e)) (q (w 0x1d961f980eb07d2 0x2f0426a865710c5 0xa641f980eb0eca 0x16fc2f3846289ab) (w 0x249c5298be509aa 0x86c2c444d58b46 0x29423b2ca570437 0x1f723b3c26b013e)))))))) (q (q (q (q (q (q (w 0x29423b8c7ed0676 0xa340074097812e 0x2c721b3c2e906ce 0xb14457871f0f22) (w 0x20643ea88b1018a 0x14c238fc0e904d2 0x251447b87dd163a 0x20c23b9c0e9022e)) (q (w 0x1dcc3e5882f163a 0x24dc4a880c501d2 0x1c7c1e686f30dee 0x5540a182e905da) (w 0x2ac2498117029e 0xe0c3ee477384d2 0xa6c1d7872511ee 0xe0c496479b822e))) (q (q (w 0x314117879b0fda 0x50c175871f0ee6 0x124c08b814f02aa 0x1c53882690156) (w 0x55624981550012 0x53c0aa89a70bb1 0x2ac24981430066 0x35643a841558006)) (q (w 0x1f9c54c820f0346 0x364095811b01d2 0x1a042af84471056 0x242c45583b50752) (w 0x1641d040d990aa 0x1a6c3f34059873e 0x10a40fc81f11202 0x46e460882b1baa)))) (q (q (q (w 0xf2a1dac08505d5 0x47c19b469b9dc2 0x1714074471f86e6 0xcdc5118773822e) (w 0xcde81588ab063a 0x22aa3cdc0550459 0x12a43a847a5815e 0x252c27780eb009e)) (q (w 0x14a46df8805011a 0x6c0748117024e 0x1adc0e78bb3039a 0x21543d28add0dda) (w 0x1c7c3f3902b1156 0xd3c83e80b1059a 0x1bcc1e482f90f82 0x73c16b839d0dce))) (q (q (w 0x1a6c56e86ed0d6e 0x157a027d02b1156 0x1a04181808d810e 0xb5c1b8836d009e) (w 0x1bcc0e781cd0792 0x1a6c37686e70d6e 0x22ac42a890b15ba 0x13e45580af2056)) (q (w 0x2be1d98ff90ced 0x2cda058c4470d01 0x15c47b4820b03ca 0x56c7b4412782b6) (w 0x34fc4c8884085af 0x22fc04e848b0f56 0x56c0f2825f1182 0xe74307860d0416))))) (q (q (q (q (w 0x3dac2b8812705ae 0xe72093c57102b6 0x230430682d7966e 0x3b6c82d887c8abf) (w 0x1e961ce871f9466 0x3b6c0098137077d 0x18bc4d281e51466 0x1eb62b88127050a)) (q (w 0x21023e7c0a303c1 0x356484d47d1877e 0x1f3c76d87d08fb3 0x28fa3e7c9a503ca) (w 0x8343e7813d026e 0xa144d2862f0f5a 0x1eb6093857103ca 0x3a8a3e7c13716e5))) (q (q (w 0x2a8c69247d183ca 0x5dc0018ff506d6 0x95407488f3085a 0x167c23581830222) (w 0xfc8538485006e 0x1d4454783ff027a 0x183445580530fa2 0x1dc419871f073a)) (q (w 0xde0f2809d10ea 0xa8c58186271d29 0x3564007824514fa 0xe7482d871b04c6) (w 0x157c01b8f9d0c1a 0x15c4093828503ca 0x78201bc7ad013a 0x7943d58569026e)))) (q (q (q (w 0x34fc2b88127050a 0x1eb401b848b013a 0xffe09b8356827b 0x3c044fd89890005) (w 0x9042538df71ea6 0xffc42082451096 0xfec074813d110e 0x122c69f8b7107d2)) (q (w 0x27443a80370f56 0x49c14287ad03ca 0x7e440c40378ae2 0x27cc52a413d9136) (w 0x45c1ac45698746 0x1c7e10981e08b3f 0x18ea3e8cd0b0739 0x47c5be45a98b52))) (q (q (w 0x342a3f8c3790fd3 0x2b341d245d38ba6 0xc743f847f5935e 0x2b744de87b68fe3) (w 0x3c847e887d48ffb 0x1c6c1ce47ff915e 0xe2c1c78f1e9017 0x22dc0cc889a9027)) (q (w 0x51401f8344902b 0x15fe68c857e868b 0x44e28c86d50225 0x13ba010c021101d) (w 0x18ea08ac1151616 0x1e0a12bc2571d72 0x10a013c5c5004e 0x2ada021c527028a)))))) (q (q (w 0x2b1a28cc54717fe 0x1fea0a8c15103ca 0x7ee6ba87b303f6 0x33a2a3ccf90bb1) (w 0x79407a807f0132 0x2664d2803f19c6 0x3ac00583f913b5 0x33a005c07f00fa)) (w 0xbe0f2803f005e 0x794017858b1349 0x2f82a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,968374535333167168),(5,294039692322463426996397490894968399659143),(6,1080987615492989040),(7,810744151738220686),(8,98967590600851),(9,657604719695413264),(11,1282428976984032725543442498211747406125645841),(12,1728663),(16,1117024659453141020),(18,136904701649097),(19,127008022667406),(20,569517707961641409315949715604),(21,931005871208527255603281461304),(22,284755831075917288663247339551),(23,65289927295974515070263329),(27,127004264112161),(29,1121528813870096564),(30,1035928528602734689),(32,123157584338977),(33,7933005263191407755399),(34,1040449723704852630),(36,1080950779504500769),(37,37388918914287727404696021911299293318),(39,72539792432453599763890207),(40,69287875487295499042946359508211023889),(41,131952066846832),(44,1414163272303001611),(45,15100780697),(47,100617260679225),(48,12281847872),(49,100615783194655),(51,517249969361716922252418954640481151582236),(52,4575161866133491146774),(55,9150666051479267631279),(56,114362967793803),(58,12618117929805699014681),(59,12214255649),(60,1013397887357427847),(69,5387070839941260107793),(70,117570065252510226595323919),(71,123707273224246),(72,1013429227599626264),(74,100615985487918),(75,1085463728604979335),(76,554662729758601244076823076897),(80,127007821750471),(83,824246153520488512),(86,8301755495431609131150),(87,114859537981668596111482906),(88,247603725516224686323537100806),(89,5760432126539998129641394700165135),(90,4888575735318684794046332956573725),(91,123709622509766),(92,103668599058188042988945439),(94,1080987066475348001),(95,15101173902),(96,123709487775768),(97,1117015862554853409),(98,16711606407),(99,5829873750960857423900),(100,4543789635498434097596882393235481),(102,1039942174378630452439557799966),(104,71636529450420747830935688),(107,720663362091008139),(108,326700151378299546211801669983348491108358),(109,1085494518890561751),(110,7870367244415686452791706793541649),(111,767611684168065468537604784168),(113,72846525437937515333279914),(114,436943330585774325228765961568513371095055),(115,1013431425616298014),(116,1753174),(117,14228750536),(118,66497856775239131735359626),(119,1040432681274695731),(120,309514329630138468605683499040),(121,132506251894929),(122,119311441690777),(125,1040450275607887918),(126,37783101264017565484982304),(128,8265109706363072757856),(129,788217906391654539),(137,4564079491784342178976005706940556),(138,534855082637749314326195486856),(141,131951999451169),(147,6509830169),(158,86867928629281),(168,118208171401249),(170,123707340480647),(171,1035915335268647046),(172,1117015867252506713),(174,19109518646423085496001461745950605337),(176,58654213782778251633642296189116481565),(178,8892267492317867663502),(179,1085491219214500000),(180,123155771768865),(181,8301989710652933456032),(182,7674566196924947456136),(183,453134114898949621847144275996),(184,104580053358461655569883162),(186,132506721837201),(192,720663361822449710),(195,75264524664630714949877933),(200,1008889883777048600),(205,14942272559708702466054),(207,170159794518617228824233075964402372706330),(210,10671480878),(211,15101231313),(219,8302007727251003113627),(220,132503030833198),(221,557138306314228841378277933192),(225,131956496031856),(226,856729468851143229779579912251),(233,70125962498741015371522135),(235,85222285762590),(236,309514329630174494103362068497),(237,12685050033),(239,1008892084880891931),(243,86871888822305),(244,86871888756769),(246,27506087995559712257204246),(247,127008022642834),(249,1121523313090658473),(251,12987016787981636984849),(253,702645114417455129),(255,9150620989089882620001),(257,1008906931509133345),(260,39881059109978179613914924384286548108),(269,123709018079374),(274,770202957992124550),(278,30225064158939170161885194),(279,9150296712868308394014),(280,23757373539),(281,91819019944070),(282,788217356501590155),(283,98416089710726),(284,124804368777350),(286,14315123814493904920648),(287,14905419600110310195234),(288,92918531571846),(289,1013428127752880278),(290,99515601338502),(293,9187564043225642967215),(294,7563885732483159957646),(295,8264852994036614610977),(296,8264852994036950155297),(297,648586519216644111),(299,33800682143498843958449921802457903283449052364834),(302,1035907086716248113),(303,123155772538913),(304,6369444173129812637842476311650351),(305,1040427732532715665),(306,968360791773462561),(311,87421510402094),(312,1013428127350218902),(313,1035923583082487942),(314,1035927981128999046),(317,71946777714161043026866710741162213408),(318,14315123814493300858897),(319,11584848044704326213661),(320,8892371075658583056529),(321,2129900615736198756450881027457048),(322,123155503128600),(323,9150553421901131235448),(324,1035919732711039073),(325,128104850071694),(328,544748932320243194737175191692),(329,8855450546118566215735),(330,1062220259160979273055004450848),(331,128102769434758),(332,1121528813870252205),(335,1121528813467205789),(338,39880044870636106037460445441722417180),(341,284755831075894770665110487071),(342,132506251952217),(344,1013393482733314071),(345,3166841946426044148029137236295895989476368410),(346,1823976541990764550),(348,1787984033285242952),(350,86871888101409),(351,1121531011081502901),(354,1116976274834145337),(355,1121528813870096557),(356,136905372647629),(357,792352958149339777467081490464),(359,1824012830304206920),(361,132506252083360),(363,87971601055790),(364,37782289463144991374442527),(365,614090801749844775826272550943),(366,453139555803097756709925568650),(367,132506252296334),(368,8560329705972183736494),(369,1035939524524425263),(376,1116979579208007713),(378,11437526309087280939033),(379,131951059410991),(381,123616834470152191827386402),(385,2271877479334687806636249575604240),(388,1116978477548396571),(392,36574286156377732552253472),(393,72846082387277389140992030),(394,123155906527265),(401,36574286205931623916429337),(402,5387097863744826122273),(404,1035907085977788447),(405,96722920717973624549802014),(407,716158662482206859),(408,126034796857414182844719159),(409,1035951070067343393),(410,968386083359498375),(411,4868350276095660599324580885299231),(412,711652313672458273),(413,94905288935630121780789279),(414,52174531559270023069093006316749070382),(415,16106602543),(416,309512515282083774287235506198),(418,65289927174381174294454407),(419,1085491219013042333),(420,3763581666092763922438),(421,136904768463029),(424,132502896615590),(425,9150287701274698194977),(427,5866771763054372855950),(429,1116992772810154000),(430,1278013),(431,127008425828554),(432,123709622509772),(434,13959880839),(435,55314997863460324112515214),(439,123617129618052973334986786),(450,100617461899411),(451,11806208974138261200928),(458,1121523315305160857),(459,127008694263950),(460,1049437680969285774),(462,1425454),(474,96218677297167),(477,968361341193633916),(479,1008893737772933153),(480,34760011924705551143452694),(482,12618009843415447429145),(483,8855473069061149532219),(487,118208171524231),(488,132505580740743),(489,118208171556999),(490,968374535870193809),(491,1040449722094108817),(492,1837523629186318408),(495,8264929562377642434593),(497,1117025214175879373),(498,131953543487632),(499,75264635363109005894017224),(501,1769969634775760968),(503,1765467133854670854),(506,123709555343393),(507,9150301219222755262584),(511,5866771764703640297614),(512,1040449723167924374),(517,8855225379884650250379),(519,14564114486),(521,309521584070553915114050027549),(522,128452205653182433972502536),(523,36574175444400737622622240),(524,7932816104309470052406),(525,131957033328807),(526,569517102945257196904988704902),(527,16711819465),(528,37782326473739374294351901),(530,130870831952068450076327953),(531,66800678634040638034854036),(532,1080950781652107297),(533,19647258430245742634549270),(535,33853944681719847845167138),(537,13023964301730452537376),(543,37783396492984790827851801),(545,9187311809207695777850),(547,1751918947952836614),(548,136904298930380),(550,136905372786903),(552,1769933346462318598),(553,130306356625550),(554,69823398970913880206139424),(555,3579439765654531617179110517549393493321203744),(556,114910240563337),(557,1035927981598695563),(558,36573585072016539659739153),(562,1008893738175610913),(569,788217356501565579),(572,7140264899977870736787841149567002),(573,14942272545964605792262),(576,123709622419609),(577,136905372827849),(578,14228791441),(582,29079742750146929419105613692732178458),(583,100617059246215),(584,284755831075917288663650066470),(585,100617059221639),(586,2535600816705977789725482202652727),(587,1085494517279613073),(595,9187564043223227007144),(597,8523364152535352983654),(598,1080990368567386267),(599,136903762043084),(600,1085491220020125856),(602,3732416480631746550397719739105311),(603,856689871660317657048476237834),(605,13959946379),(606,284745856257174233466464870422),(607,1117015858930720855),(608,2332729673507802052770283804442656),(612,1008927826995937430),(613,1121520016703488160),(615,15089702383366206349318),(618,75264155603633600939819095),(619,131956832125067),(622,299613227610234533879222730786),(625,119311441748110),(626,13872991993153287741561),(627,136903761952921),(628,1013428677374443677),(646,614085965087371668569696370720),(650,13023919280029776404550),(652,309521584070553929409513275418),(661,87421711728779),(662,86441553675610017862246425),(663,1121528813870047385),(664,10552249262474193985568),(665,4132561611054912176172),(667,1121523314298642585),(668,1080944184179867695),(669,616568194535689516738900566168),(670,74961702814824861019668632),(672,101167352111273),(674,240188176272891670371462545434),(675,7933036787289220505633),(676,15053106169082507141192),(682,83569393803297),(687,131952134053952),(692,284754017687187867269845041178),(694,1035927981665935533),(698,309521584070576445756839034909),(699,27506087995559712257204238),(703,67707778719034290981707872),(704,11584848044704661848090),(711,299616249482075199291347124249),(712,111834013960417611940257874),(713,1121520014622720153),(714,936857585822449803),(717,16108011610),(718,136904298930385),(719,1396198901304148006),(720,118209245339783),(723,136904768422068),(724,111829918476949987696984103),(725,9150598470542459920441),(730,9150666050926625734753),(731,8855225365589321105520),(732,75264229494205337832972438),(733,123155503333409),(736,18136064199188913963876374),(737,8264798949741574537249),(738,127008022642830),(743,309521584070576447957808676896),(745,1040432131384664214),(746,1670888794243072032),(748,86871620321313),(749,594258371096455074197872984096),(750,8486511197880870289497),(751,9187564044322805768351),(752,1117020816129196200),(753,963203790936997240536834424849),(754,1040427732599824519),(757,2332717292293651395036583345496090),(758,788217356501598353),(765,1013410532143898771),(767,284753412264921265133502857238),(770,16174973137),(771,1121528812594897041),(772,131957301805228),(776,213862528630830),(781,1013406134097363089),(782,34712057819312087065533747433459632737751801389090),(784,103375185313602399407587400),(785,121510599155912),(786,103367400765086945107173401),(787,7453281839131380736159),(788,7707625169460437396075983185518664),(790,36574175444400187866800160),(791,123155772473377),(795,824246153520562329),(798,13651113095329869389874),(803,824254950284402785),(805,284753715345052498618726211606),(806,136354475212893),(807,810744701695393960),(808,1121520014622711961),(809,995413729243398294),(810,503638508511097501600358499547805483597858),(812,16443408564),(819,104576695600647841765367834),(820,8357145113593232685493246939848736),(828,15052993577442018517068),(829,1035945575596540038),(830,3568255355512842314900971159197495528282857478),(831,19732301641940548641278965173908237027207383588890),(832,14315123789751604543522),(833,10469236763),(834,15237528551280588808230),(835,15089887040847405711394),(836,14362787926),(837,118209782341767),(838,14429905031),(839,3547451),(840,37782916774058281973399612),(841,1008889889078911009),(842,98967590600762),(843,1121520017105748125),(844,1121520016233332893),(845,284745856294081232413839851546),(846,98967590625448),(848,1013428127752511641),(849,3514649),(850,16107626560),(851,126454440779806),(853,37783174906860529969782809),(854,3514653),(855,3547421),(856,1085454381278830623),(859,3514655),(860,3547423),(861,1040432681274704047),(862,14647165183078376472610),(863,1035951070201561121),(864,47757883095550423048912922),(865,217710819328046),(866,4612122915974116933661),(868,1040449722094108811),(870,1013428127349784723),(871,118761685909639),(872,1117025213840326871),(873,1040455223545094352),(874,1013431426757615773),(875,8855261411430918094992),(876,96217066496030),(877,11843201539279130345503),(879,123709890822301),(881,3547447),(882,1085466477988216974),(883,3383611),(884,3416379),(885,132506251927705),(887,1711498158918041660),(888,8855148803293056335902),(894,3547457),(895,3187043),(896,1013428127618662560),(897,215511796072494),(898,9150666050929377599622),(899,98967926169768),(900,96217871908897),(901,26297162157928485549760538),(902,3187015),(903,1121520015696437393),(904,1040449725516931219),(905,3219811),(906,3689727158897085054986),(907,1414215499172503594),(908,896312544523829383),(909,96218878451854),(910,98967590600871),(911,1013397337870090382),(912,14905428604010761609222),(913,1085495068377948360),(914,27505276271257128777539606),(915,284755528881373903497283764246),(916,3514711),(918,1013397887760171153),(919,27808651527885493341773846),(921,1085468127255675049),(922,3514715),(925,711649014735487006),(929,123709487816849),(930,136905372786913),(931,309520072249075010235386822685),(933,1121520013012082833),(934,1035908187906162790),(935,9187564043223428407471),(936,1080944184179867760),(939,1117025214175502509),(940,10551929453568162258958),(941,1121528813870358728),(942,123709823844564),(943,1013424278790725789),(944,124829265238709666251997271),(945,33853944681719847509622818),(946,1013397886619058288),(947,1085494516071653521),(948,1121520016233693344),(949,1116972981198831736),(950,123709554950301),(951,11585118278274758623261),(952,94906284942713212645924888),(953,127003123171351),(954,11806208973589243494429),(955,64987289796530653948436616),(956,3416435),(957,3449203),(960,37783211994024354503131168),(961,15503917271),(962,136904701567180),(965,34155733486830477442940945),(966,86871888314401),(967,14429577351),(969,11806208973589243469849),(970,11806461178465904492561),(972,3416445),(973,30225064158939170161885199),(977,3383667),(978,720663362091032622),(979,517287690242628605853346771535619414253600),(981,16174424203),(982,9664471073),(986,11807033231835310981152),(987,11806461178467179749408),(990,67704457980799512652021786),(993,101167352037523),(999,788217356233105553),(1000,1040432681274490926),(1004,433327376649439446085523292224),(1005,9150404801458388541468),(1009,136904701649111),(1012,16926990841650492131721241),(1016,299616248301339463385859964953),(1017,27808651527870649867649038),(1018,52178486814857015110190098567072727066),(1022,299616248522722925113529073690),(1023,614064202946775497104503005216),(1026,118209245266055),(1029,95117487751214),(1033,1121498024323154010),(1034,4295221275),(1039,37783396492986988307603485),(1050,11437373169657520209951),(1054,80273610948666),(1056,80273610948672),(1057,1950089428668399638),(1061,80273610948698),(1063,1008886590141939808),(1067,123617277192009961460531234),(1069,4612172457219889520669),(1073,98967590600828),(1075,10552217703737335218207),(1078,111834788547995332696752144),(1079,458075596825053846703043764238),(1082,824246703410585742),(1086,788217355763269766),(1091,8892109854235006476430),(1103,1117015867252219962),(1132,963870381855465495),(1134,1085497268072161425),(1135,136347495702621),(1175,126453434687504),(1178,16108011694),(1179,3383583),(1180,2629919),(1182,9150621011629736509529),(1183,4462635249165255837419295248351370),(1185,9150666047626010296409),(1186,10551947470165694996502),(1187,13960323270),(1189,13758750865),(1190,87971601760401),(1191,19647110820264355939172366),(1192,3449209),(1193,3088705),(1195,596758433233301089616807788576),(1196,1008859099196284955),(1197,131956832206944),(1199,69519064258371369843417120),(1200,284753715345052483775252078606),(1204,126454441320478),(1205,126450682552347),(1206,2535581004225145997741678519263246),(1208,3088695),(1209,2892091),(1211,11745411211),(1212,127008022642771),(1213,96718529974000387191210001),(1216,127005942538409),(1220,309521584070549424160954171448),(1221,136355549855864),(1222,1035923581605855366),(1225,86441553801713007995387935),(1227,131956428562528),(1228,16108011578),(1229,101167351095319),(1230,16108011584),(1232,10551947470165694996494),(1234,123155906691105),(1235,123708346867854),(1236,1013406134097330321),(1237,2804242887868810346502),(1238,968374535870169230),(1239,11437526296992653131814),(1241,11806479192865622130736),(1242,2535600816706162261670369016897568),(1243,109962371203209),(1244,69521130730605173451858054),(1245,10551974489564368805902),(1252,19647258394216945615552526),(1254,126458200195277),(1255,132506252411040),(1256,968361891486441614),(1258,96218006151322),(1262,12987070831177367224352),(1263,3514721),(1266,1085491219751575712),(1269,309520072249192106574746091552),(1270,96218677297287),(1271,3383643),(1274,2580767),(1275,37783211917454912755327005),(1276,29319845686888028321480733),(1277,80273610948732),(1278,716158662817660986),(1280,127008023118026),(1282,29319845722916825407553568),(1283,716152614698401882),(1284,8264857497636577525856),(1285,1008893737302753326),(1286,3383607),(1287,36574286084320138514333728),(1288,1950094376806252576),(1292,3449175),(1295,3383639),(1296,309521584070549423609117614102),(1297,26296202859679909463449626),(1299,1040432131183337622),(1300,9150593984536427307062),(1302,1121530462063755417),(1303,1117015865104793657),(1305,87971601817739),(1308,118211795427475),(1310,720663361889706131),(1312,15435513903),(1316,18136064257745605194104854),(1318,3416411),(1319,284754017687192385712879280150),(1320,1085463728604979342),(1322,12765664863547799822362),(1325,1085494517078286505),(1327,1013422627845570719),(1332,1040432130981970062),(1333,85766269542459),(1334,1035913683047817277),(1336,963870935370252352),(1337,5839151168),(1340,19647110820264355939139598),(1341,972895731307700371),(1342,96218408804491),(1343,65288783368158364753363089),(1347,8855446081007416115342),(1348,15033663581),(1351,127007552839815),(1353,287236849089221411937397956634),(1354,3039553),(1356,968361341596418201),(1358,833263249520951440),(1359,37783211994006760236449824),(1360,37783211921949166198521888),(1362,3039543),(1363,13288718417),(1364,37783396497499936803749944),(1365,4685689757393953241241532473016346),(1367,113648177637742084650664052),(1368,1116979576859156510),(1369,455612715245090992391564951686),(1371,13651153631026661179442),(1372,8486322025257252348046),(1373,1116976274834137143),(1377,14020088512500852293692),(1378,309521584070553912365539541018),(1379,87971601760391),(1384,819742001720664094),(1386,309519768837001462063827255318),(1387,309521584070535900715809177632),(1390,11585073225236054728730),(1391,132504641331335),(1394,132506252443864),(1396,1040455769877454919),(1398,1080943079768596527),(1399,1117015867454570701),(1400,136351656902713),(1402,123709488177302),(1404,127008023068814),(1407,833266547921461338),(1408,114362766712991),(1411,9150670557827942711496),(1417,136351858401432),(1420,9187559539076260069576),(1421,13872496542762007986201),(1423,9187559539076595646664),(1425,111063963394207),(1427,8486326530506415587462),(1428,9150409306712719835270),(1429,136904768684244),(1431,1117015867252736089),(1433,19647221500728248306376718),(1436,5050877131127955027617485446938768),(1441,27808651491856696322809878),(1445,1121520016703504534),(1449,29319698144468883111936022),(1452,132505110650929),(1454,29319698112917294823981070),(1455,10551803340134145040406),(1458,127008023134358),(1459,12765709902292852490266),(1461,29319845736440270149648410),(1462,1562812850090295378),(1463,85768417288256),(1464,114362498146449),(1466,116010826260627),(1467,1950076232918024206),(1468,13288718411),(1470,16926990841650492131721238),(1473,12987052816778589241376),(1475,37782916774043986778521632),(1476,309517654397557380915957006361),(1478,96768164479022),(1480,127007150432391),(1482,1116992773347090489),(1485,1035945575999684808),(1486,596758433233301074223644999712),(1490,131956831862838),(1497,10551929453568162258970),(1498,11806208971939439173661),(1500,8486150848332190588975),(1502,96768433111086),(1503,127008761045127),(1504,1121530463808970968),(1505,517286689366230118061172669833153459150879),(1507,37783211944481459865616416),(1510,12987052816778924843040),(1511,127008022683795),(1512,12765561280205473407007),(1516,36573843362462369485094944),(1517,123709354016928),(1518,132506990280809),(1521,37783211921946417352228890),(1522,1121528814205984976),(1523,66498779238543056822231180),(1526,136904701657289),(1527,10470252679),(1531,114362498277535),(1534,299616249518986732073845473305),(1536,27808651527870649867649046),(1537,12618482751613226860566),(1538,284744042757759830836367278102),(1539,940939013525403965817992208413),(1541,4021727996733640753158),(1542,309521584070549411513952870417),(1546,34760011924706101771714630),(1547,1020135437826175645975857856537),(1549,57491443520133415535762473393254907910),(1550,83568923975735),(1551,136903694680181),(1554,13651113095330674655303),(1555,12618090910408166268998),(1556,309514329630174497402702397472),(1557,968361891486376071),(1558,36574286079816538886766617),(1560,1013428124329910414),(1562,1445719259778662482),(1566,11806353092076122865689),(1567,1117010365533331514),(1569,309521584070535900715876286496),(1570,12618550336945597931607),(1571,132506990485703),(1572,103370832332375810365915223),(1573,74960116147105199498666038),(1574,8892118861434395500689),(1575,11585253399457786454071),(1576,15975443353523980795952),(1581,29319845686869884500394006),(1582,828762947153215635),(1587,118761685508231),(1591,127005875232903),(1592,1950160347839463456),(1593,309514329630138468605683433504),(1594,132506252296263),(1601,136904768725208),(1602,9187491945495403175969),(1603,136905372664009),(1607,11806479192865622130720),(1608,11806479192865622065184),(1611,1121528812863414441),(1614,797232803033186448),(1617,132504708784326),(1618,1558357077607989274),(1619,126456051449903),(1620,1121515068766748853),(1621,29319845736440270149992480),(1622,5050916748228279694518374927654944),(1626,1932097572362125344),(1627,1121530462130856089),(1629,11806479223652350337056),(1630,87421711761553),(1631,114859759342597481028821024),(1632,117269494144196338226946082),(1634,127558852821207),(1635,1035947225669828810),(1636,11806208971389213605905),(1638,972895731307503763),(1639,1040428282691068039),(1642,29319808829428677921341469),(1643,11806208973589042167833),(1644,1425511),(1645,819754099772031030),(1648,29319808829438023770046493),(1649,123155906789409),(1650,1085463728873414798),(1651,8486322025257252274310),(1652,111612242813070),(1654,123709823385745),(1656,8597218666330316988586),(1659,1288116363168317454),(1661,70427898814747242390536340),(1663,19647258443765338347929626),(1664,8264825944946160115767),(1669,1040432681274695830),(1670,788210208669253766),(1671,963870386419859479),(1673,11806208973588706598929),(1676,968361891486474387),(1677,968361341193633816),(1678,127008761372838),(1679,8523413693779313803398),(1680,8486326528305781686406),(1681,111829918476942290041921591),(1682,11437499272096421175334),(1684,127558852731046),(1685,96718677547955175890878481),(1687,9530122315),(1688,828762947891486858),(1689,8264866511983328624656),(1691,72846267097936696846835846),(1693,96218677321867),(1696,1085491219214344345),(1697,14020088509750865256508),(1699,86871083008033),(1700,1035947225669755014),(1702,12617969311018801094687),(1703,1008923974476701785),(1704,16106651695),(1708,788217906391621767),(1710,810742502202261534),(1715,64987511270063823201181838),(1716,36574286124867380446691360),(1717,1040432129505370247),(1721,96218878623886),(1722,702645114417717281),(1725,1116976276981891161),(1726,824246153520504977),(1727,1008892084679827514),(1728,85770228949019),(1729,788217356300263559),(1732,15436054575),(1734,74962256293718157952106630),(1736,74962256293708263219937418),(1737,126458199924875),(1738,14832705692),(1740,96768768532615),(1741,2398346971400487747601),(1742,100059182260251),(1743,129757808771242),(1744,65289410557456870878118033),(1745,1121528814205984944),(1748,828762948562706598),(1749,86867928915998),(1750,1121523315976298665),(1751,131951998918686),(1752,75263159357832243644145800),(1753,123708615549073),(1754,9150548930945954291766),(1758,1117015863091470423),(1759,16711868617),(1763,101167352152230),(1765,1085491218744606873),(1766,70428415458692594754764934),(1767,896308694488260742),(1770,8855148809891133005857),(1771,128106460790951),(1775,824246703410618515),(1776,515043205641529215043431448602),(1778,1121523314097250473),(1784,1121523862846480534),(1785,37783396492986988307562525),(1788,828762948495466634),(1789,126458199654539),(1791,684600475647664192),(1792,309519770017737215563647942678),(1794,6715326496793754263686),(1796,128103306305670),(1797,7674638264414590042248),(1798,968375087236792473),(1804,131949516464240),(1809,44131105699797613446176793),(1811,103367622207080622914215958),(1813,8707899145067970306094),(1814,968375087236792467),(1815,1040432681274720431),(1816,11437499272096421175318),(1817,87421711687819),(1820,9150296712869919252510),(1823,3039519),(1826,1008905284121591904),(1829,1288115257482666006),(1830,963857191876902935),(1831,5940567732800946135104),(1833,1035926881885814886),(1834,132506721845393),(1835,11437373169657520111647),(1837,1085497268139065489),(1838,11806208974138932191257),(1839,94911671369464737698267180),(1840,126458870366255),(1844,136905372278929),(1845,8486213926217247629345),(1846,10551929459065653248025),(1847,1085463728873529489),(1848,616564265231213465769741877280),(1849,10551749296938616569873),(1852,1040432130646196270),(1856,824254950418817166),(1857,1121530462130839705),(1858,8855153307995283177584),(1862,1040432681274515591),(1864,720663362091032723),(1865,788217906391629969),(1867,106390084321065885076029457),(1868,96768768688267),(1869,828762946549137542),(1870,79171347521552),(1872,100617126535303),(1875,1121530463808970936),(1876,1121530462734844057),(1878,37782510941170765541007391),(1879,123709554950289),(1882,4888617825280942901733359482241056),(1887,86742825904327641916506138),(1888,1085491219751231641),(1889,5050916748229497179612395948212254),(1892,1117015863494377505),(1893,309514329630138465305336471574),(1897,708154901664426648692720926751),(1898,27381252195),(1901,87971601784967),(1903,12765561280206010277919),(1905,1121528813870317752),(1906,10604470407),(1907,123155906248737),(1909,123709823778905),(1910,132506722246832),(1912,66498483964537087903039633),(1914,55009703753582342098509855),(1915,2398324453952106733582),(1916,702640713217089569),(1918,113643491624268673533354039),(1919,1121515068766724249),(1921,75263491412736369298186390),(1922,66498779238544706291048588),(1924,111829881506892948957519927),(1925,1670871199909281824),(1927,12618550290764498919494),(1928,15435563055),(1930,859185701154617269142688104474),(1933,123147517157401),(1935,98967590600794),(1937,1116976278793887833),(1938,1116978477548707933),(1939,963853891463290969),(1944,8321753115),(1946,1022435325195247754),(1949,963853889651286074),(1951,8523224525001301680266),(1954,11585046203638290464813),(1958,100616052662407),(1960,85770296336442),(1962,859166961513258265664530341919),(1963,1035913683047768091),(1965,126458199679115),(1966,13959831691),(1968,11585118260681968443421),(1969,9150666047630171045977),(1970,86871888060443),(1972,123155906756641),(1973,123155504037921),(1974,819738701105192983),(1975,123708615418001),(1976,131956831805579),(1977,1080990364205138054),(1980,116010759012502),(1981,1085466478122246234),(1982,55616380669045303061651592),(1983,9187564044322738634842),(1984,1062970472298815628),(1985,945838393240854617),(1986,96768433053742),(1990,15200680130468276559932),(1993,136351656132665),(1997,4543710409148386094868209466605594),(1999,1116992773749678110),(2001,1121528812326723753),(2004,96768432914478),(2013,1860004240370647054),(2014,309512515282083774287235506190),(2016,36574286124867380379582496),(2017,968358042658750528),(2019,10551803340134145040398),(2023,1121528813869990061),(2033,8523224525002308264070),(2036,9150620989088540139584),(2038,1040455772025577647),(2040,26297162157915291007500302),(2041,284752505349182113926925770778),(2042,12765664862997775466522),(2043,819738700904136727),(2044,1414190210337841178),(2045,34758831188952601950732314),(2047,11437499272096353927190),(2049,1012665177679242374300435759121),(2050,2398324453952576544793),(2053,62870636662092568835793031),(2054,132506990272657),(2058,93469629538350),(2061,12986944724889504055321),(2062,284755528844462396549617623062),(2064,37783396492986989851140125),(2068,8707912668511236317354),(2069,131948911779867),(2070,37781108803955435071840278),(2071,12654984380961251581974),(2072,284752808613717738307371589654),(2074,1121528812326477993),(2076,13288956046),(2077,1425521),(2078,1000285777286429109445917474850),(2081,93469629595694),(2085,131956428505135),(2086,8855446079355061403737),(2089,123155906273310),(2091,10552249264673216790542),(2093,96218006151315),(2096,2535585955985303143781221217329166),(2097,114362498277521),(2098,87421510402183),(2099,8264938578374802260001),(2100,716157013416132753),(2103,284754017687187866718277197846),(2104,684596627222290455),(2105,131956831666206),(2107,916150588301731650907580809246),(2108,36574286124867378299011097),(2110,1117024661197946937),(2111,96718677800160054364004384),(2112,1080950781651591198),(2114,69519950035413760782483590),(2115,10469515325),(2116,8356867785704587415743947642249248),(2117,824246153520488583),(2119,309519770017737215010201083926),(2121,64475265903537215234865257122017591328),(2122,15436054641),(2123,16108011644),(2124,6368924221690545833409223779008552),(2126,299616249518986732075724759071),(2127,13288988811),(2129,916113412467674390415538610231),(2130,1589803657770450986),(2132,1085458779393343534),(2133,104576326557677776622018591),(2135,100617126207534),(2137,8892366595144202551320),(2140,16108011567),(2141,871584749544235018415329902624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2360860 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc03ec58b1ed1 0x1f2017c15103ca 0x10a03ec15103ca 0x10e2c286df037a) (w 0x5fc0bc81110015 0x10c4d2803f068a 0x794017807d028a 0x162c671400b82a2)) (q (w 0x2e0a881e50016 0x262017c13d1145 0x2e0a8800b0a46 0x151a021c60f0d7d) (w 0x161a005c1510016 0x26940f485230dbe 0x108c0a881e50bb2 0x1d0c0f3407d8016))) (q (q (w 0x1f401f80999ed2 0x12242ec407d82a2 0x1c1a09ec00b02a2 0x5fe17482eb051a) (w 0x5140bc8111034d 0x2c03e81e50a46 0x5142918115027a 0x1f400481e5027a)) (q (w 0x5e40888484822b 0x338c03e800b03ca 0x4547b48145134a 0x1474242407d82a2) (w 0x4547b489a500fa 0x1192005c1510016 0x119a03ec25f0282 0x13dc3c14115890a)))) (q (q (q (w 0x7942bf807c827b 0x5040938284828b 0xd5c0ab4145828a 0x2740a2832f07ae) (w 0x1320a2c07d0016 0x13606780d3051e 0x7841df83251411 0x3dac0a080d703ca)) (q (w 0x2c0f2807d028a 0x33e0fd80c080fb 0x44a069c1e50e01 0x1ee29181a300f6) (w 0x24403d8e231081 0x15ac68c85850a46 0x24203dc00b03ca 0x162c048c52303f6))) (q (q (w 0x1ec06940d783ca 0x11640dd407b81ae 0x346c2918a991862 0x91412082070182) (w 0x346400588410026 0x1ec0f28a3303ca 0x3e423084f08183 0x30c40ee80650352)) (q (w 0x30404880cf0282 0x19603e81e500f6 0x1ee0f285231d5d 0x132048ce6f0739) (w 0x79428f8361089e 0x2747b7858b0016 0x1f4244807b03ca 0x148c2c5404d80ca))))) (q (q (q (q (w 0x1fe40f5881880cb 0x1f6149875080f7 0x22e39d808b0025 0x122060c2e50739) (w 0x265c3c186bf0c16 0x122c07a87830d7e 0x1347b489a508fe 0x176402d81e88093)) (q (w 0x126024804d0912 0x2bd41f8801909d5 0x176403289a48033 0x1241fa406583ca) (w 0xdac7068a2e819f 0x35e04f839c81a7 0x27c319828b0bc1 0x183c08d839d061a))) (q (q (w 0x1afc02480650c16 0x93a089c04d019e 0xf6c023816d0eee 0x7940678ce30226) (w 0x13402480650016 0x148c66c86be819f 0x3ac4a5804d019e 0x12403285270a3a)) (q (w 0xef2067c04d019e 0x27c1048249048e 0x1fc126807101da 0x262038c3db0ad6) (w 0x1240268065019e 0x181c1c9801080cb 0x4ec0828a3902f6 0x3d7412740998a52)))) (q (q (q (w 0x2c7c7348099019f 0x2694671800b1b7e 0x7942658f690a52 0x3ac07c8ef08133) (w 0x4ec0828a3909de 0x338c0058dbf019e 0x2647b48529134a 0x12403281e50996)) (q (w 0x112c1af4065809a 0x2660328a3901d6 0x702067c5271b41 0x3ac04c807f179e) (w 0x28e409d81e5019e 0x12a04cc10500ca 0x79404c89a50a46 0x99409d804d0016))) (q (q (w 0x192025c04d0276 0xc341ce40998f06 0x2c0258250819f 0x12ac02680990a46) (w 0x168c04c851d0a4e 0xd1c038400b80ca 0x79c2ec809906c2 0x134024800b1ed2)) (q (w 0x7d47cf400b83ca 0x347c4c6404986b6 0x38cc615823910fa 0x12e1ea82111a32) (w 0x13627984e309e9 0x40c2032d05b0739 0x11b42b9846907d2 0x137c203857c80e3)))))) (q (q (q (q (q (w 0x2662b085490cf2 0x28343ac801d06b1 0x2b72076c131126e 0x1ba40b181af0362) (w 0x38c437086dd0d46 0x23e436288ea8227 0x159a09dc801116e 0x1ce41bf8c8f0f26)) (q (w 0xf6415c8cd70d0e 0x1cbc49b843b0de6 0x51609081ed128a 0xeac37983870e49) (w 0x3da44a28145126e 0x48447d884d1172 0x51627e85071046 0x5464c98e3f2145))) (q (q (w 0xaaa0abcde50739 0x1d4a0b1c70b0b5e 0x10cc4ee416d859e 0x14c451088a082f3) (w 0x13046128c26834f 0x287c2a984a10c86 0x6be4ee873d0f46 0x6c637d846d1969)) (q (w 0x6ee4508e011161 0x6f625085530e5d 0x79e753853b1dc5 0x228a0f6c3070ad9) (w 0x40d41ce41fb8376 0x9064ac88ea8413 0x38c4123c3c30679 0x1bcc07684ce8493)))) (q (q (q (w 0xc7417d8c910d36 0x18b4479424d875e 0x1a3c1248c9084a3 0x3492124c6fd0dc6) (w 0x9962e4866512e2 0x3ffa0bac5d102e9 0xebc41f42858262 0x140432181af178e)) (q (w 0x3e7c20b882a8517 0x192a146c81b105e 0x11441f7428f8262 0xb9636f85848527) (w 0x40843fe808f0fed 0x190c54942eb875e 0x1a0c6bf8c0085f7 0xcbe2509020864b))) (q (q (w 0x342a0f6c1ed1331 0xc1c318433d82fe 0x9ac2e9833c860f 0xd161d687fc867b) (w 0x225c49683af15b9 0x45c5554347918a 0x7c437587dc86af 0xd7e45b81cb0f1a)) (q (w 0xd8634183571c95 0xe1e08b8f791f05 0xd0419d836b01dd 0x3be4a286b30dd2) (w 0x3ba1dec3af0ff9 0x3be0cc83af06ae 0x1fea1abcf510825 0xc340b343c38dd6))))) (q (q (q (q (w 0x35ec1c18c4287ab 0x27221edc8f70fba 0xbb408b82a3076a 0x1aec68587c3046e) (w 0x9ac57f848f1c5e 0x19c0d68360876b 0x145c28789370f32 0x323c50786f30dea)) (q (w 0xed43ee83db0706 0xd4447c8643075e 0x23dc45088ed04d6 0x72c1af8ee6876b) (w 0x121c36980da86bf 0xfbe09e80e881b7 0x10b42368a191891 0x26842bb8b5d0d6a))) (q (q (w 0x3e6a1fac4a10332 0x28a4280831d06ea 0x101e6f0846887f3 0x3743ca83ab2079) (w 0x21c37e8447056a 0x122c5c187af0e92 0xfd4042840708da 0x223441b8129025e)) (q (w 0xfe4147864b1116 0x104e25081990396 0x1d8a211c501051d 0xb141c080f5086e) (w 0x2f1c15b8d69076e 0x13dc45187810aa6 0x20ec309878301b6 0x154c26042b7915e)))) (q (q (q (w 0x20ec451889f0867 0x3934510443781d2 0x10dc02d87d5058a 0x3a425089f70ff2) (w 0x190c2d181cb056e 0xade44d88b1115e 0x10de16c80ef0739 0x2d7221dc8c5125a)) (q (w 0x94e236848b04a6 0xd4479a85d310c5 0x3fb452d909f01de 0x1c42077c3fb04d6) (w 0x1e3c2bb89fb093a 0x11a42ca842d010a 0xe7416c82531402 0xfec0cc81cb01de))) (q (q (w 0x241a077c78309ee 0x2d92077c0ef086e 0x1ecc24e87ab000a 0x22e446381d90f7a) (w 0x13dc0cc80ef0002 0xe72002c0db0f06 0x45c203833d04a6 0xfd4145864b010a)) (q (w 0x3be25081990a02 0x18441b0893901b9 0x1f1c1ae86c1073a 0x245c3f680f30dd6) (w 0x72c21b890710c2 0x3760cc86130b46 0x231c3eb90210785 0x163c07780dd1172))))))) (q (q (q (q (q (q (w 0x66400280e90942 0x1dca002c2b70876 0x25144c980dd810a 0xd1c37686b71342) (w 0x251a077c199112e 0x76628e80f50c0a 0x7643eb43618fda 0x103c3f88361077a)) (q (w 0x288a225c78307f6 0xbac44c831d06ea 0x104e25081990826 0x104c4418151118d) (w 0x3bc225815181d2 0x1600282b70332 0x1f5a15bc2331a39 0x1400144138242))) (q (q (w 0x1a0c1ae842a800b 0x113e37587ec8897 0x36c47581d907b5 0x197a0ecc78307f6) (w 0xbb42e48c9112a6 0x119632186310c56 0x1e742e489510cbd 0x17e42f386730b7e)) (q (w 0x2d6432f447f8c86 0x1e7437e89511922 0x11942fc86730f42 0x12fc232c643075e) (w 0xebc47b81d901d2 0x10943a4448f9142 0x11b42458b830f72 0xe7447b88eb091e)))) (q (q (q (w 0x22841d781d901d2 0x1ee475f8e72884b 0x1f7410e80f30d06 0x119427b85090b16) (w 0x7640748425090e 0xe7445083af11ee 0x22dc00188f9076a 0x95413241d9800a)) (q (w 0x1e0c68e8cc509ee 0x310c09e88d8843b 0x228447c83af15aa 0x23dc0ec888906ea) (w 0x160018005116e 0x4f601786eb0fa9 0x14cc4f7855914a9 0x17240158aa90f0e))) (q (q (w 0xa9c301830f1cb6 0x5ec1b583890022 0x184c27b850509f6 0x702015c1390c86) (w 0x2ec577842718ba 0x41409c817702f6 0x118c4f78ca48177 0x262433183e90f0e)) (q (w 0xac20380bb06d6 0x7943d5824f020a 0x3a4250848b151e 0x190c7b482810016) (w 0xc541d78ec9062a 0x237423f8ca28057 0x14f427b83af07e6 0x1bac4e782f10fda))))) (q (q (q (q (w 0x7c409e81990056 0x122c1af800b03ca 0x1403181cb0d62 0x197c05782828057) (w 0x1e5c18d868f0cc6 0x1d8428c87370f0e 0x22e42a9850114aa 0x2c07484a11e36)) (q (w 0x2ee32188bb107e 0x16243eb854d17f9 0x231446380bb0dd6 0x79401588151136) (w 0x122c1af800b01d2 0x18c1a781cb0d62 0xbea015c003000a 0x3b2418a8241075e))) (q (q (w 0x2c07481cb005e 0x153484e40bb83f2 0x3cc2c482f10faa 0x3a40f281f10176) (w 0x1ac4245835f0016 0x1401580770396 0x2141f48ff08177 0x3fd4216846708c6)) (q (w 0x205444d88c51eaa 0x122c1af84a10176 0x1dc09881cb0d62 0x1400580e90056) (w 0x1e0c44f40058006 0x3a347f1402b89ee 0xac20b836b058a 0x22ac451860d073a)))) (q (q (q (w 0xf946e340bb915e 0x17cc534413d8d76 0x5de6d9806f013e 0x5ee1b58fe30589) (w 0x18e427284a101d1 0x1bcc37b87a312a2 0xc04321817b079a 0x5dc2c687b11162)) (q (w 0x18341ce815500de 0x228445788ab0176 0x2145ae40bb800a 0x24dc433833c82f7) (w 0xf344a786f3010a 0x10dc49341c18332 0x14043c180e883b3 0xa0620b826589ee))) (q (q (w 0xa0e0e083010f76 0x9ac141836b0279 0x27c2f88a68827b 0xe74037813d0507) (w 0x1421d81d90c1a 0x12cc050413d8176 0x29e41c384168143 0x29442587c306d6)) (q (w 0x1b5a153c0850156 0xa9c53482e90542 0x9ac47987b90602 0x18341ce806f0506) (w 0x4f447b88f311d6 0x3f8c3f6413d800a 0xc040e0836b0706 0x5dc0aa843b0f8e)))))) (q (q (q (q (q (w 0x76421b860d073a 0x766002813d0176 0x1854717836b0cc1 0x254431d86730632) (w 0x1bd437b87a30f32 0xebc3218c910de6 0x16343dc88f90602 0x18341ce806f02ee)) (q (w 0x4f40ec88f711e6 0x1af205dc0050176 0x1f044a786c305fa 0xeac1d4809f010a) (w 0x41f43fe839d066e 0x242c81582db124a 0x168c44988ab10aa 0x228a09ec0bb000a))) (q (q (w 0xac4578f93082e 0x2684046894483b3 0x1a0432a877f0d72 0x3744a7408d863a) (w 0x2341b88a2316fa 0xc0434d83ab0752 0x23618e81990b46 0x2ec09e80ef03b1)) (q (w 0x15444f78c1a81bb 0x1cf404480870252 0x2e0c1fa864b0982 0x11dc3c180e91452) (w 0x28bc1ad8837081e 0x7640cc85a306ea 0xa9e1f784168507 0xb6e3d787bb0c5a)))) (q (q (q (w 0xfe409881f71115 0x251408b85c501d2 0x1bec042893713be 0xc041e6894f0de6) (w 0x6640e5828305b6 0x44453f41f783b2 0x338408b84850fee 0x28a4250864b080e)) (q (w 0x28bc207802701d2 0x6641b58375172a 0x103c08b8c048507 0x222a16dc7830b8a) (w 0x3a41fc828f082e 0x7dc04f828305b6 0xe740ec819901ba 0x2ec0e5813d0c1a))) (q (q (w 0x18b41ba82a681bb 0x23dc47988eb1112 0x37605d800501ba 0x22ba0fbc2b116f9) (w 0xfec05b40ef81de 0x141414940b78f06 0x65c0c984e10046 0x2ecc0988e571a9a)) (q (w 0x287c05b80e90942 0xf343798937141a 0x8e41d85a30602 0x128409880b909c1) (w 0x11a41cb83e901d2 0x8c3d88489013e 0x22047c9860d073a 0x2ec06e813d01de))))) (q (q (q (q (w 0x156c09489aa8047 0x27bc02889451fea 0x21c37986f5126e 0xeb45998d130112) (w 0xc0405b87f701d2 0xdd41ad8837011e 0x2e6306819901de 0x103c291831d03ed)) (q (w 0x156c4d541f78f06 0x4a44f780511fea 0x22404386f30dea 0xeb45998bb50856) (w 0x23c3d787f70602 0x3a47f98199106e 0x66430680b903ee 0x1c2c17588988173))) (q (q (w 0x269c07483e90942 0x18341ce809f072e 0x3bc01181990172 0x8e06e80bb027a) (w 0x2dc50688d91c61 0x23cc18083cd0de6 0x23642ff40b99112 0x2e43dc809f072e)) (q (w 0x22241ba860d073a 0x8c45088f711e6 0x8e00280bb01ba 0x27c7f1838902fd) (w 0x183405cc39d04d6 0x72c4d28f691ad6 0x300a05dc1f91202 0xe742168729013e)))) (q (q (q (w 0x38c4306854b0dc2 0x1dc51781311eaa 0x90448084a10176 0xbc7648ee7134a) (w 0x7e407480050396 0x1d4205dc0230016 0x1f9c0568d6b0126 0x3760f284290386)) (q (w 0x3be3d881772075 0x25dc51381390115 0x176415581550632 0x9ac03781770b1a) (w 0x374077860d073a 0x7d400281cb00c6 0x3a425080bb03e2 0x1f2031c0230016))) (q (q (w 0x1f9c05680790126 0x1f60f284291baa 0x22e056809f2075 0x21b2049c7b10faa) (w 0x3a40248e31154a 0x12603b831d0016 0x11a427b83f305c9 0x124244809f080e)) (q (w 0x24c0cc860d073a 0x1dc098807d018e 0x140e584a100c6 0x7ac0fa80e903ca) (w 0x2ec011800b03e2 0x351c04587dc8093 0x2ec02488f30f1a 0x72c01181e503e2)))))))) (q (q (q (q (q (q (q (w 0x13dc0bd4023800a 0x251a013c783004e 0xfec01380f508da 0x1f5c21180e90f06) (w 0x22e403088830fe2 0x9e44d8815116e 0x288c359865d0661 0x2dc074828f1326)) (q (w 0x9c0308883063a 0x9e44d8815116e 0x12601180050d49 0x8c441a836f0ea9) (w 0x1dfc1d982ab0dc6 0x231c32190a31526 0x12403b831d0c1a 0x9c00580e90942))) (q (q (w 0x205444d88c51182 0x8c41f88bb116e 0xe72002c0050b46 0x140014023867a) (w 0x9e0ec88aa800b 0xe72024c0ab0b6d 0xdd410e406180de 0x3a6a031c783081e)) (q (w 0xa12037c26b0f86 0x283407682b50e42 0xf2c34d86f3032a 0x33b42ec407d863a) (w 0x1e6a045c1e500b6 0x1b9c4d783a504b2 0x4440e34093941a 0x31e345803c8177)))) (q (q (q (w 0x37650686e70fe9 0x1e2a076c68b0b69 0x10bc33940ef8602 0x15a471680e881eb) (w 0xa6c03581ab01ee 0xbb475082e703fe 0xebc6478c9106d6 0x1e645e1833a80d7)) (q (w 0x1bcc37a86e713de 0x10e425b413d875e 0x15ec6a18057081a 0x277c3cb8bd113ba) (w 0xd1c37686e70e6a 0x4184042813d00d6 0x72c47b88df0332 0x22bc49683af000a))) (q (q (w 0x1448f860f073a 0x3a444f81ae80af 0x2f74330406b9076 0x17e42bd874112a2) (w 0x142c30986710c52 0x5ee2a98d690a22 0x173426e84710605 0x277c4a8857b0cc2)) (q (w 0xbb40bd879f0f3a 0x35a4285860f0c26 0x18a42bd417b8aa6 0x1bd437d879913be) (w 0x142c288817b079a 0x2a846b483b70772 0x154c03580c71f26 0x190c41d88a50c26))))) (q (q (q (q (w 0x2284454860f073a 0x15c00288b102f7 0x11f41d3893e82ff 0x203c67f810f0a9a) (w 0x3c5b584070fda 0x12842c78cd50536 0x25c1a882ed0616 0x2ac074815913da)) (q (w 0x191c0038ee51d42 0x23e40e5803d018e 0x9e43cd40979e62 0x1a3c4d089af0b02) (w 0xea418e86b90dc6 0x11e2055c7fd0756 0x43e05587370e92 0x253c1e680930de5))) (q (q (w 0xf44842409386ea 0x9dc17e87c7013e 0x199428882cf047e 0x1e442a8854f09ba) (w 0x24c17680ab021e 0x2df41d483ab022e 0x226418e83750ffa 0x183c1ce809702a2)) (q (w 0x2484798891710c2 0x5fc02b800511f2 0x50c249839c8127 0xa2c47883db0c1e) (w 0xebc01e868d01d2 0x32ec1c0822c812f 0x2a8444680550552 0x27ac1de8be3027a)))) (q (q (q (w 0x190c0cc855320c2 0x16b434240ab875e 0xdd483f83110de6 0xebc32188f11112) (w 0x2ae16c80aa821f 0x140498097021e 0x3b4a02bc17f00ae 0xa6c0cf86b905da)) (q (w 0x190c5618be30f42 0x3d2049c39d075e 0x12d419d86e70f2e 0xebc42680d30632) (w 0x1f7c1c0837d06d6 0x12d204bc9050706 0xe1438e40d3875e 0x213c6d487570a82))) (q (q (w 0x364c06982ed1d42 0xdac1c187df012e 0x222c04985590c86 0x23ac120839d077a) (w 0x241c00288ff0c1e 0x184c02b88a3120a 0x3fe42e58532812f 0x1e644a886730cc2)) (q (w 0x1bcc37a86f70dce 0x15642ab8097191e 0x184c47582410126 0x241c1d789050c86) (w 0x15c47f860f1146 0x2f1c2cd4057800a 0x140768934812f 0x3b4055859a81db)))))) (q (q (q (q (q (w 0xebc04b850101d2 0x425c002898b0c86 0x256c02b80051332 0x73a02bc00500ae) (w 0x46433e82b5010e 0x1a0418185e3023a 0x10c41384097847e 0x214074811705be)) (q (w 0x33dc29889450157 0x22c40e5893711f2 0x6427440ed8dd6 0x305c84480e909ee) (w 0x184c37587ed01da 0x12040be40ed890e 0x373c08b8245020e 0x2d7c4318431086a))) (q (q (w 0x24dc39982df08d2 0x2ccc379829b010a 0x61424383cb19fe 0x3d607987c702aa) (w 0x5f411681170b81 0x6cc0da80ff00e6 0x21c1164073830a 0x24dc37390570746)) (q (w 0x2b942a680730d52 0x18c414b86010902 0x3d417682f91dda 0xe043f680f30f8e) (w 0x72c1b5837d0706 0x203c0c28487122e 0x1ce1ce81551162 0x1a7c855815b0269)))) (q (q (q (w 0x339421688f90446 0x15416f876508a2 0x21400d83210536 0x27bc82b827f0746) (w 0x10ac37989370dce 0x1ff444c80730792 0x3b41ae880f030a 0x2184307839d0eae)) (q (w 0x140e588b11242 0x425c02b8613125a 0x266c7b0401b800a 0x1ce49b86e716be) (w 0x88c704809f01a1 0xbb41698eed0c62 0x203403986f31922 0x1ce0aa84870396))) (q (q (w 0x8b431a805d0a95 0x1e6484c83a30ce6 0x25a068c6e9149a 0xbe406886f50d66) (w 0x18c410f85f90f8a 0x66406982ed05a6 0xdec1bf807311ee 0x2174489861306d6)) (q (w 0x1aac44b8487075e 0x23da039c39d0fd6 0x27bc3738097980e 0x34637a87990de6) (w 0x3ef41a08e6d0155 0x1bcc49b88f70332 0x6c3f58073191e 0x247c3078057115e))))) (q (q (q (q (w 0x2cc7e34073800a 0x19dc3d086b90d5e 0x18042408ae50a9a 0x344c17686310bf2) (w 0x20343e2818501a2 0x121c03986eb01e6 0x15c00d88af075e 0x153436880e880e7)) (q (w 0x1e644a886711636 0x69a055c6f50dee 0x153436880e91c9a 0x1e2435c87990ce2) (w 0x3bb42e486610f22 0x17e405583cd05da 0x190c16287d512ae 0x51c12140ab890e))) (q (q (w 0x128431880e90c02 0x30344fb82ed093a 0x121c3218f931142 0x3cc3d886eb0ff2) (w 0x3462fc8a9e8167 0x1bac1ae80b312ae 0x15c0e584870156 0x2ae00d80730c86)) (q (w 0x2b940cc854d0125 0x121c23284f70fba 0x184c1c187e50c1e 0x3fe40cc80668127) (w 0x10441118533035a 0x25442c186610932 0x11142c386e70f32 0x1bdc2a684b90b2e)))) (q (q (q (w 0x2a7c27b86f30dea 0x24c56b8c8f1542 0x190c30985710396 0x3bac2324067875e) (w 0x19d42a684870127 0x190c64886f50f32 0x33ec2f040b3875e 0x15bc6ca811709a6)) (q (w 0x19cc3d086b91c96 0x18cc27b85f90c02 0x190c23286310126 0x121c176836b075e) (w 0x6c05580670166 0x2ce039800500ae 0x1bac0598eb515ad 0x190c05583af00ce))) (q (q (w 0x6c02b800500e6 0x1ce29180e880cf 0x10b4056885b0041 0x9741108db3013e) (w 0x166c3f280d30c32 0x3dc47b9800d0c16 0xdd41c18ba502aa 0x2ae49a898b06d6)) (q (w 0x1ce40cc81850ac9 0x104429982b91ff2 0x1b9c4a886610c2a 0x1bcc37b8597088a) (w 0x323c5508a9f0972 0x26641d780ab15ae 0x6c033898b0c86 0x6e00280570ae2))))))) (q (q (q (q (q (q (w 0x6c40a4057918e 0x4b402a8c0a80cf 0x73c1d28b670ce2 0x1a3c39a8797039a) (w 0x1dfc3be87a30d72 0xddc11640558aa6 0x2d9c330805d80ba 0x1ba45268951074a)) (q (w 0x339a055c6b30d6a 0x1a3c1fe83a50536 0x19c427b87a109da 0x18a2059c5530f02) (w 0x3b62bd8579081a 0x34941d2805d16cd 0x1cf4371868f13de 0x2b141d983b10e92))) (q (q (w 0x14ca02ec553063a 0x15e422080f5881a 0x214059805d0af6 0x2ac0e681cf022e) (w 0x15431d85b10b4a 0xecc24e84a5093e 0xc7456285190762 0xa2c07480c71106)) (q (w 0x226c45d883f0aa6 0x183c1ce860b0c86 0x15c03388b7117e 0x156002801b118a) (w 0x1b4436f86d50031 0x18e43fd84a101d2 0x29343bc8799180e 0x2314321889b0dd2)))) (q (q (q (w 0x3a432986d08033 0x152a02ec49d0942 0x10b4218805d16da 0x73c08b808505be) (w 0x190c00c86b3039a 0x22e440a88c500ae 0x6c002899d00aa 0x2bc21e85328033)) (q (w 0x1014287867117a2 0x2b9427487d70a9a 0x197c3fd84f70dd6 0x29343cc8951180e) (w 0x190c35986b50dd2 0x57c32f4067890e 0x1bac4a887d70cc2 0x40842a587fb0e62))) (q (q (w 0xb7c216843100ba 0x7340e78117010a 0x226c00c85a500ce 0x182c46280570c86) (w 0x15445c8815117e 0x6600d8005133a 0x22da02ac3c30fad 0x23fa00cc01b0032)) (q (w 0x20141ce401ba166 0x16642cb867280af 0x1bcc0728fba80bb 0x20ec1ae87f90792) (w 0x6400140679162 0x2ae34380988033 0x154c7658d2f1685 0x402c4dc90628167))))) (q (q (q (q (w 0xc34245809f01aa 0x2694307895b073a 0x140e586bf1ed2 0x640fc800b03ca) (w 0x2b4497891a81cb 0xca485988071cd6 0x7ac0fa81e50396 0x12241ea40ad83e2)) (q (w 0x3fe0f285d90fce 0x3ce0e580f30d61 0x3421480790ea1 0xe7407f80f309ae) (w 0x394056860b0c1e 0x2c0f280050396 0x1e6001801903e2 0x59c06a82891171))) (q (q (w 0xe7404f830d14a2 0x267430786b10916 0x79403c88c5117e 0x660e580050032) (w 0x1e61b882ff0799 0x2b638d8e81001d 0x321a06acc8701d5 0xe3c2a040e58a4a)) (q (w 0x19040688da281e7 0x2f0412583af06d6 0x34620788991dc6 0x1f5207fc239056d) (w 0x14a40428f6d1342 0x47c07487830b8a 0x12aa083c1170262 0x43e2d187830a36)))) (q (q (q (w 0x18ec47c864311ed 0x10240b682308233 0x1d247b68b76823b 0x4b65ae857d0332) (w 0x222c44481bd1131 0x51e3718284826b 0x12840a8c55d0841 0x23cc404892702b7)) (q (w 0x11ac38c8ce682db 0x122c04f816482ff 0xbd42d98074813f 0x1ca03ac60b0fce) (w 0x3c22039c2b10262 0x22aa0c2c1330692 0x22843d888b11d2e 0x416c22d887c832b))) (q (q (w 0x69e08b8b52833f 0x15d20d5cd590ed5 0x60c0b841b38a02 0xc74784811882e3) (w 0x6ae22d81aa8233 0x6d627b87831279 0xe72087cdbf021d 0x16b469241c39602)) (q (w 0x248449683790cca 0x25443a486e30fda 0xabc29941cb8e82 0x1fb431288f8839f) (w 0x6d60da8b2e83b3 0x190c69285a90cc1 0x2fbc4ea41eb863a 0x25c49641f1833e)))))) (q (q (q (q (q (w 0x279436f4097915e 0x1da20fbc4b10daa 0x36320fcc4870592 0xa8c1ce41ff8472) (w 0x87e150839c843b 0xe72110c2690739 0x9ac1ce422d84da 0x26e04d839c8473)) (q (w 0xe72052c0a50739 0xb341394245860a 0x9a655c839c8497 0xe72135c2cd1539) (w 0x29f41ce426d9646 0x9de4a5839c84e7 0x348213ccce70739 0x16841ce427f859a))) (q (q (w 0xa16686839c8507 0xe72144cd730739 0x36cc1ce42a18c9e 0xa9e36c839c8547) (w 0xe72154cdf90739 0x2fdc1ce42af9b32 0xade705839c8563 0xe7215ccd370739)) (q (w 0x37341ce42db9352 0xb9e69d839c85cb 0xe72174c2cd164d 0x33a41ce42eb9ee2) (w 0xbee6c9839c85e3 0xe7217fcdad0739 0x125c1ce4303999e 0xc2e1668c9c860b)))) (q (q (q (w 0xe72186c6e50739 0x3a4c1ce430f99e2 0x3e007839c8623 0xe7218ac9d50739) (w 0x3a641ce431b8bbe 0xca66c1839c8643 0xe72198cfe30739 0x102c1ce43378b22)) (q (w 0xb7616e839c867b 0xe721a0cc4d0739 0x186c1ce41038206 0x38e071839c8693) (w 0xe72166c2cd05c1 0x5941ce42e18c4e 0x8d611a839c82cb 0xe721a8c3990739))) (q (q (w 0x10041ce435b891a 0xdbe5df839c86bf 0xe72131c2630739 0x11541ce4377a13e) (w 0xdf622d839c86f3 0xe721bfc5e50739 0x11cc1ce438190fa 0xe261ef839c870f)) (q (w 0xe721c7c56d0739 0x1c241ce43978bda 0xe8e3b3839c8733 0xe721d2c74f0739) (w 0x1f641ce417582ea 0xd9e1b3839c874f 0xe72183c3070739 0x419c1ce40d981b2))))) (q (q (q (q (w 0xede52f839c876b 0xe720aac1550739 0x1f3c1ce41ed83da 0x27e04f839c8787) (w 0xe72024c0490739 0x3cc1ce40ad815a 0x6ae0d5839c81e7 0xe721e8d0630739)) (q (w 0x67c1ce406f80de 0xf565c8839c833f 0xe720bfc17f0739 0x31c1ce417782ee) (w 0x346068839c818f 0xe721efd00d0739 0x7041ce40dd81ba 0x7c60f8839c8383))) (q (q (w 0x348a1cec00b01d1 0x28c6fd43ef9562 0x1634784800287f3 0x140c3c186888803) (w 0x954524440589ee 0x5ac3009028880f 0x372c24087230c46 0x121c5ed8589139e)) (q (w 0x102600c907282d7 0xe720cdc19b047d 0x20848298aa1092a 0x102e5588831075e) (w 0xd3c7cf881b1032 0x10460018019105e 0x283450f80750d11 0x60c37983d30652)))) (q (q (q (w 0xdd41a787fd0792 0x2a9c4a1857c80eb 0x2e340f08035041e 0x1cf41e682ed055e) (w 0x96406c42af8de6 0x3744d78e31033a 0xf1c1d582af141a 0x14c7b9801500ea)) (q (w 0x256c18e83750c16 0x1ff200ad0b9034a 0x9bc1078183078e 0x1a2449e814113a2) (w 0x5448d862d082e 0x256c2cd837d034a 0x10441a789992172 0x3b6c2aa401586ea))) (q (q (w 0x79485c895b033e 0x36610787a480eb 0x45c0a0c18304dd 0x9661c48284833b) (w 0xb5c0cf8edb0d25 0x3be47488258855f 0x82c0c883410302 0x544ce425983ca)) (q (w 0x1d44ce40158006 0x262c1a78411002a 0x1f5c5789078802b 0x190c40f87fb041e) (w 0x22dc0018553069e 0x22fc208860f05ae 0xf4e44d88c71172 0x15f4332847109b9))))))))) (q (q (q (q (q (q (q (q (w 0x2abc79187c70c8a 0x1cf43c380d90096 0x3741ae83ab0752 0xeec13781830ffa) (w 0x21840d28375069e 0x1ff206ec8b1063a 0x203c53584bd033a 0x1c45e6419d86ea)) (q (w 0x1fb40e581252036 0x1a240ac819d01b2 0x6941ba834f01ba 0xf4c00189211162) (w 0x3761a7841106fa 0xf4c00a817b0005 0x350c478417b81ba 0x2544001864303d6))) (q (q (w 0x1bdc50687a30f32 0x41fc1d786f30dea 0xdd406e817b0397 0x72c52040dd87a6) (w 0xf4c1ba80dd1b12 0x9bc14d871681bb 0x406141810104f2 0x77c0f880511a65)) (q (w 0x228c06c88031512 0x16b45ec417b91d6 0x5ec3ef8d4f05ea 0xdf450581010d12) (w 0x1bd450686e70c1e 0x241c83f83af0de6 0xdd406e88a311fe 0x376208834f07a6)))) (q (q (q (w 0x22fc30781e505ad 0x962080c0dd0822 0x3b6c171417b86fa 0x122c04e846707fe) (w 0x7943d6860f0666 0x4040bd820b0322 0xd3c208801501ba 0x72e748862e8203)) (q (w 0x7940c08341109e 0x122c01a8b708417 0x26c1888b8d044a 0x1a4c12f8091019e) (w 0x7941a7837d0416 0x40447f860f1172 0xd600a841101ba 0x9bc0018183068d))) (q (q (w 0xebc1e486f30dce 0xdf414388c5125a 0x277c159857a81bb 0xd1c34d86ed0d5a) (w 0x3640c1880d1e4a 0x244c42e800304de 0xdf4143892d075e 0x5ec34480dd1576)) (q (w 0x10444578905002a 0x40601a88c5069e 0x3640c18f2506b5 0x2aec08081a504de) (w 0xebc344828701ba 0x5ec1be892d115e 0x5401a88c5120a 0x2ba06ec34f0822))))) (q (q (q (q (w 0x110406c85330612 0x19dc20684f91b7a 0x23dc32680f113ba 0x1bec373879913be) (w 0x24141e486f30dea 0x6aa057c92d075e 0x400c33c410180ca 0x15ec37a84711922)) (q (w 0x23dc184816100a2 0x3c9408082150f8a 0x24141a780d9101a 0x24b41d7891310ba) (w 0x3c94184835a8203 0xdb408081a501b2 0x3740578abb06e2 0x184c208834f02f6))) (q (q (w 0x22bc1d78905002a 0x183c01a88c5125a 0xa00ac035123e 0x1e8c4a8803583d6) (w 0x41fc37986f7141a 0x206c41488191062 0x2be1a780191f3e 0xb4c37580cf0671)) (q (w 0x206c4b4882b0732 0x6400a80af03ca 0x2be00c88290c1e 0x6041d381371081) (w 0x1bac7fb868881bb 0x410a080c21303ee 0x67c01880332072 0x6941a782130e3e)))) (q (q (q (w 0x15740284031a172 0x24843df88071eae 0x182c01a89268067 0x166c0f882190066) (w 0x1bdc50687a312a2 0x421c3db86f30dea 0x26644ce83750062 0x2c1a019c34f2172)) (q (w 0x1fec42d85f9188e 0xac410988b7085a 0x121c16b81a505be 0xa01ac89b118e) (w 0x84c8438f511586 0xf3437a87990436 0x121c0d2816505da 0x1461ba834f1162))) (q (q (w 0x59624381a50435 0x674001417b8426 0xef40f58f56833f 0x1e8c50683750006) (w 0x1edc37b89510de6 0x1440bd9087033e 0x540578033006a 0x15343778b9c806b)) (q (w 0x84c3b6858909ee 0xf8c2b74051890e 0x5ee243858917b6 0x22fc4548f570779) (w 0x1e6402880030c1e 0xdd41d7907f0dea 0x183c45488bf1242 0x2bc00a8033006a)))))) (q (q (q (q (q (w 0xd3c01881f08067 0x2bc01981e5002a 0x1460f28164806b 0x540578033006a) (w 0xd20cfd0b9006b 0x183c01a41ab9e22 0x6c10387be806b 0x5ec10d81ad013a)) (q (w 0x15c40d58035090e 0x67c01981e5015e 0xce4c5801b802a 0x10b447b80b51019) (w 0x121c0b281c30426 0x544968051118a 0x6c00c882f115e 0x6c48f860f0066))) (q (q (w 0x1afc305811a802b 0xce7ab869a8037 0x25ac2a980fd0d35 0x26741d7860b0b36) (w 0x2674839804f212a 0x31ca01ac99912b6 0x3f45c380af8c2e 0x182c49083af0aa6)) (q (w 0x1b9c627826e82cb 0x323c56a86f3022e 0x6a4194419f875e 0x67c1b987e701b2) (w 0x59449380531ee6 0xdf44ad899d0b36 0x42e41a78999006a 0xe5a00dc01b006b)))) (q (q (q (w 0x8340c087b113fa 0x228c44d85bb02d2 0xd3c03a416583ca 0x6e01a801b133a) (w 0x1ba4305833b1241 0xc740e686b3009e 0x2c6201ac59b0332 0x36fc5a583e7098e)) (q (w 0x45c09880730d12 0x6c1a79073006a 0xd64cc899d002a 0x2c640a583e10d99) (w 0x14846338dbf0702 0x182c12e8032809f 0x249c0a888088067 0x7c425082190066))) (q (q (w 0x1a24018859b06ba 0x267400a801b009e 0xc7401a834f06fa 0x1d2c3d840319332) (w 0x79440c807b03ea 0xd634b808a8067 0xd41cc404f83ca 0xc40f280150036)) (q (w 0x7c4224876c806b 0xc40f28035076e 0x6e00d8015069e 0x84c3b6859d0d31) (w 0xce019889a8063 0x6e00190b90035 0xcd201ac5e708cd 0x28e441e807387fa))))) (q (q (q (q (w 0xee404480b080eb 0x397466489bb197e 0x64c37e86b90f32 0x316c3a4873f032e) (w 0x1ee08f85530af6 0x10d4052821d02fd 0x122c03d87b08117 0x226c452883b08da)) (q (w 0x2c606b90a880f7 0x2c40408227037d 0x19b427783431c0a 0x20f408586570952) (w 0x82436782750d2a 0xdcc08f844b00f6 0x12bc07580750faa 0x22c444d88a3069e))) (q (q (w 0x18c203ac8a11032 0x180423e84311c56 0x7b4045807480f7 0x183c03d834f01ca) (w 0x1d600a801b1152 0x150c04283e916f1 0x287c4f781d109c2 0x2c63a4873d0d72)) (q (w 0xf44223827d0f61 0x10b41e0802907da 0x20ec07581111736 0xa623688a9114a) (w 0xe4c34a8603060d 0x15ec23680290412 0x2c464381970326 0x3cec27c83251802)))) (q (q (q (w 0x7ec2a984a109ee 0x1d434481311142 0x22c440c860f00f6 0x6c1a788a31152) (w 0x1cc4fd4029802a 0xdcc3f440759472 0x1d479887ed0217 0x15a03ac8c71062)) (q (w 0x19a202bc8411f86 0x1f7437385530de6 0x5a635587df0ee2 0x5fe29986e71e89) (w 0x213c1d7808520c1 0x15c142873b1096 0x3b202bca3900e6 0x1e6439e836b183e))) (q (q (w 0x47c359893716fa 0x20543eb85530a5a 0x5a445d88b9116e 0x11040bf4073863a) (w 0x5e45c486f30a26 0xebc1b98c3d01e2 0x208c6d588210f96 0x1d402b80731036)) (q (w 0x39425780eb0966 0x1ec014831d0c26 0xd3c04580150036 0x3cc4250816280e7) (w 0xc74418892111f2 0x22e40de88b680eb 0x264c4fa833a81db 0x206c09880ec81e3))))))) (q (q (q (q (q (q (w 0x19bc32b8f7e823f 0x58e3ee84e70cda 0x3520b4c1b9071d 0x1f7406ac4e702c6) (w 0x1aac56a836b01e2 0x1e9a0b1c31d0262 0x1b9c4ef86f30f2e 0x11c40e741ab8dda)) (q (w 0x1ea46398b8708ea 0x38c18783df05da 0x1c9a071c29b0c26 0x1a2427b84e71a1e) (w 0x3ac25980e2837b 0xe7c0de8c871ce2 0x208c82988210356 0x47c1d7816902c6))) (q (q (w 0x1ec039868900ea 0xc7400a801b069e 0x257c45f40738052 0xa403980758c1e) (w 0x10b423685448053 0x2fbc20182b90562 0x4dc1c040738306 0x364039826f0652)) (q (w 0x3cec09281fa80e7 0x228c1a786890faa 0xdcc092884281c7 0x6f60ec87ed0e56) (w 0xd744078d810bd5 0x23e425081bd01b2 0x6fe18e88c7120e 0x1f5c7fb85030e4d)))) (q (q (q (w 0x34020e7c7fb01b2 0x22e4401819f01b2 0xe0466680ea83b3 0x7ae14180e5095e) (w 0x1ca0dfc1bf1161 0x154c25084e7190e 0x6fc45188a101c6 0x1ce1a781eb0d12)) (q (w 0xdac1b980d51839 0x9ba06ac8b7033e 0xe7c0c1829b04d2 0x73c0d583af15ba) (w 0x5440d2834f0aa6 0x5440ec831d0942 0x1cc18e80d50942 0x5a40f58689037e))) (q (q (w 0x6c1a7837d00f6 0x3d2014c029002a 0x28145c384410c92 0xb4414e8c7313d6) (w 0xebc2a981ab073e 0x23fc49088f1063a 0xa430788a9117e 0xc00a801b0c26)) (q (w 0x79415789a48053 0x27e067809e80e7 0xfc6d8407380e6 0x221c1ff8e530e9a) (w 0x22fc1998191139a 0x49c2458e69013a 0xfe40f287ad0c1e 0x6c00a80730086))))) (q (q (q (q (w 0x3984014800b069e 0xd3c00d802900e6 0x22dc098906e8053 0x1adc725403f9036) (w 0x2b7407386ed0262 0x2282021cf651b2a 0x19e341889b00ce 0x2df434481171695)) (q (w 0xdac033831d0086 0x1a0c26884c50cda 0x39c27480eb06ba 0x2b94309834f190e) (w 0x1ec3b481e50892 0x5400d8029090e 0xd945f790648087 0x19c0f5840280cf))) (q (q (w 0x10c01882b11b2a 0x2b94243834f0116 0xa400a807b0892 0x2902021c0030036) (w 0x1d6021807380ea 0x3d60f2800b03f1 0x3fea093c5351d81 0x1f9434d837305aa)) (q (w 0x49c30788bf1eae 0x1d4018835d1482 0x6c01480f50086 0xd0200ac003002a) (w 0x49456a401b842a 0x1b6c1e4402986e6 0x1d6098902c8087 0x226a093c11703b9)))) (q (q (q (w 0x14041464027804e 0x208a0c8c82f1046 0x52c14241ab851a 0x6ac0d2828306be) (w 0x1e0c1fd84f706ee 0x3fdc038901c8297 0x2dbc06c8af10fae 0x22e445b85010982)) (q (w 0x6941a7883f118a 0x23ac12888f680e3 0xeb430f869a8357 0x3d8c40683090a1a) (w 0x1a240d584a104ca 0x18b440641d9869e 0x12840ec85db19c2 0x6ae1a786890356))) (q (q (w 0x241440181df0689 0x67c0df41ab8356 0x1c40d580d915e2 0x9c2d186890322) (w 0x52c1a78015000a 0x9e00a8005069e 0x1c611a820f01b9 0x37601380b70029)) (q (w 0x20c41f78a9520fd 0x20bc1a786891042 0x5400288191036 0x10fc458414b81ba) (w 0x36445087d50942 0x1fe41ab88b08323 0x37434481910357 0xd3c44d88af0296)))))) (q (q (q (q (q (w 0x22dc0898a4e8323 0x1f5c7fb87fb0a12 0x157c10b82130b56 0x44e1a78689118a) (w 0xf5411685f52029 0x389a0ecc0650702 0x40c0ec41dfa05e 0x67c0ce41eb8426)) (q (w 0x6760f5819f125a 0x3643ed81511259 0x2aec1ba88f70942 0x64418e8113033a) (w 0x1a2401380150296 0x20ba013c34f01ba 0x20bc56880dd8816 0x1dec0664113869e))) (q (q (w 0x2084417883107de 0xd3c4178ad1073a 0x9c00a80051032 0x9cc1708320819b) (w 0x764036c06d043a 0x79400a80cd062a 0x2b5c4184027804e 0xd3c4178ad104ca)) (q (w 0x54002881b1032 0x44e089881a819b 0x12e428b844502fd 0x2b5c54f8aa10de6) (w 0x20c4558907f075e 0x20bc30986eb0f96 0x8ec72f414b863a 0xad436386cb01be)))) (q (q (q (w 0x1b9c4d7801f01bf 0x1bcc0c58189141a 0xeb43ba84bd0ffa 0x20bc2d1814b0fde) (w 0x14f20a5c31d1022 0x79419c8499060a 0xc4c0f4417f8016 0x52c0f2817f0dd6)) (q (w 0x2b4440c881b0226 0x54002834f105e 0x6044fe4113804e 0x22820a5c20f1532) (w 0x52c3ff81898aa6 0x6247e0414b9146 0x22bc451814b0d12 0x1fe20a5c34f1f26))) (q (q (w 0x190c0a5835d0e8e 0x22bc44d8f931162 0x22da0a5c34f1146 0x1a243218fc10aa6) (w 0x62e1a78379118e 0xd3c0c5807115e1 0x6cc3444071918a 0x1c43fd8379118e)) (q (w 0x541a788c51172 0xeea038c1130296 0x67c1af83fb06ee 0x3a444fd418b86ea) (w 0x6f410782350302 0xdd418e850115ae 0x67622b8ad68323 0x1a240c8890720fe))))) (q (q (q (q (w 0xdd418e834f0316 0x7c07080de8317 0x349471880590456 0x1ff43798a0d0dce) (w 0x62c1ae801f8f6e 0xc7400a85a306ea 0x37e03881130296 0x1daa070c19f1259)) (q (w 0x8d40c083f7147a 0x3860708abb041e 0x27e42bd8973048d 0xac405083ea8303) (w 0x11c423a87030386 0x6c3e2818108da 0x24b4792819f1576 0x244c48280e1101a))) (q (q (w 0x168c0a5807101be 0x44c0138613002a 0x28601b88b880e3 0x24418883030449) (w 0x9641058f6b019e 0x2460f281030142 0x244317801b04bd 0x44c013801500e2)) (q (w 0x190c19188a08037 0x7dc45887d50d12 0x9c1a782130dd6 0x6ac457801b0226) (w 0x22da038c8af1136 0x40446387d71442 0x77a048caf1118a 0x37e22788f9024a)))) (q (q (q (w 0xef456a8183024d 0x1faa070c21301be 0x244070892d0052 0x1bac0fb8af10d12) (w 0x22da048c34f0426 0x3863fd88c7103e 0xd740708375003d 0x24418e80150b46)) (q (w 0x9c089801b00e2 0x27bc3cc8096803f 0xf2437986f50dce 0x2314048880d075a) (w 0x44c00d8071003e 0x1a843444097804e 0x23dc0a8849d0942 0x203449680971576))) (q (q (w 0xc74048801f118a 0x44c013834f00e2 0x8043e3401f8036 0x14400f4071901e) (w 0x6e01381130036 0x354400d401f867e 0x11b40518d90804f 0xfec4ef857d150e)) (q (w 0xf3437d82650f06 0x146480805305ee 0x202425e811707ad 0x146d780510096) (w 0x7c3068375002a 0x2ba2025c01b004e 0x136c2008efd04aa 0x287c3d18951135e)))))))) (q (q (q (q (q (w 0x14637986f7141a 0x1bfc11882d50921 0x1edc1e683a91982 0xc742d184a100a2) (w 0x3d8c479805186ea 0x242c480804b0d12 0x6c1a7860d10aa 0x12e013801f002a)) (q (w 0x12c048c60d1249 0x6743da404b8036 0x183405b8689124e 0x5400d834f06ea) (w 0x9c025801f063a 0x412a025c01b0122 0x9844d94097806e 0xebc37e86e30d1e))) (q (q (w 0x1dfc31e88f281c3 0x18344938e1901c2 0x6c1ba801f063a 0x244013804b073a) (w 0x1e8c12b401f8036 0xecc3a4873d0dc6 0x190c5e389dd0762 0x20fc2d188c7116e)) (q (w 0x22e4132831d1176 0x54462889b0036 0x12e1918054804f 0x231c32188b71be6) (w 0xc7401380b70d12 0x541a7889b118a 0x6246b44027803e 0x228c01588b10c86)))) (q (q (q (w 0x208a015c8af1f26 0x15600a8005019a 0x12ec31f83bb12f1 0x1174379846d0f46) (w 0x122c5b840cd92f6 0x241c1b080cd0f8e 0x18c27b858d15ae 0xc741a7878307f6)) (q (w 0x14447c406386ea 0x241c430891702b2 0x2ada028c34f0d12 0x2b5407084d90efe) (w 0x18c344805115ae 0xc7400a834f06ea 0x4292028c01b00aa 0x23dc61489dd05a2))) (q (q (w 0x1561d7878309ee 0x1dfc37380590309 0x2b5407086f30256 0x1661d7831d191e) (w 0x1a1c66085fd170d 0x1d4c3aa86ff059e 0x33630e857a80c7 0x1bf44ef87971922)) (q (w 0x4643bf877d0f46 0xdc41b680630462 0x130427c84ff00b2 0x15434488f70c9a) (w 0x21744898905125a 0xd3c015831d00a2 0x9c00f80150b46 0x1204760402b8036))))) (q (q (q (q (w 0x10fc4ab87d50c02 0x228425088b10c86 0x206405b84870d12 0xac00a8005069e) (w 0x1460138375003e 0x37c1ae8d810ff9 0x1534550405586ea 0x15432183af0126)) (q (w 0x14405b84870d12 0x7c00a834f06ea 0x2032028c02b004e 0xa40a887eb0dd6) (w 0x1a2447b892d0942 0x144457831d016e 0x541a780270056 0xdc4514027803e))) (q (q (w 0x96c1ac402b805e 0x28440d40518266 0x1dfc85188ea80ab 0x37401b890701c2) (w 0xac02a839d06ea 0x5400280270036 0x20bc01b89048057 0x9c00a80050056)) (q (w 0x198c3b087868057 0x22c427b854d0c86 0x121c4e785891142 0x7941a788af1f26) (w 0x7c0158027073a 0x3843bf907680ab 0xd3c568881b1062 0x207c0254063863a)))) (q (q (w 0x12e4638643116e 0x1d9406f809d00e1 0xdd41ce81e50c26 0x1e44156866280e3) (w 0xdd4038864301c2 0x7941ce80630096 0x1bac57889b28097 0x2743b083530de6)) (q (w 0x23dc17684f70a9a 0xb4c4e785890436 0x2314417892d090e 0xe7401580550096) (w 0xd3c00f802703ca 0x1600d8015000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127005874454574),(1,114),(2,16643940407),(5,1761313),(6,1080987615492989040),(7,810742502202130478),(8,98967590600851),(9,657604719695413264),(10,1884215),(11,1282428976984032725543442498211747406125645841),(12,2031647),(16,1117024659453141020),(17,1040432129304018990),(18,136904701649097),(20,309519769648685224554079191065),(22,284755831075917288663247339551),(23,123155905986593),(24,136904298455197),(25,1121520012877053985),(26,130307363307662),(27,127004264112161),(29,1121528813870096564),(30,1035928528602734689),(31,391223812426086845375366750240),(32,123157584338977),(33,215421214094086426220741001247),(34,1040449723704852630),(36,1080944184515231790),(38,118210788769934),(39,1121520012877864993),(40,11437373169107428827143),(41,131952066846832),(43,2497976140465815189498407924174159985749901344),(44,1393953121746450438991999283084998499063054368),(45,15100780697),(46,208915598712892),(47,100617260679225),(48,9150666051479267631150),(50,87971601735726),(51,114359880876167),(52,4575161866133491146774),(53,41210611658959730244828730998793912352),(54,87421577420846),(55,8523224524999825080366),(57,126454440779808),(58,309511306134885213076501815325),(59,12214255649),(60,11806425149669825126432),(61,132506587865134),(62,86062534449152447851824828839845156601116689093091346),(69,126456052146222),(70,172866049626291125017397218024846268452603669332090897),(71,123707273224246),(72,136355548954671),(73,40047557459937898337490874703765004320),(74,100615985487918),(75,8855477610050480365601),(76,67797768039999964398932169738355474454),(77,87420906364974),(79,132503366148142),(82,9597706286),(83,824246153520488512),(85,32156849618866613715078826805255798642626722529302),(86,824257697587249198),(87,2535581007852144961647782455017504),(88,874013476387028890214644047894),(89,351612753667989165536545333270),(90,4888575735318684794046332956573725),(91,15503990999),(92,8523220004907993055278),(93,66498779238543056822280332),(94,1080987066475348001),(95,15101173902),(96,792727004046802990),(97,1117015862554853409),(98,16711606407),(99,8486470648439713308718),(100,4543789635498434097596882393235481),(102,2329656631206334100304669592963466035873908568564517060640),(103,132503030603822),(104,5050916748230382479209447060520992),(105,3732416490908575270331898757644319),(106,2776770843317577226469874132196662134996058144),(107,9731956782),(108,87421711753262),(109,132506655138007),(113,67707741789493150643314720),(114,136905372655817),(115,1013431425616298014),(116,1753174),(117,14228750536),(118,4543569270987622855685137196376086),(119,4169401060404111015953),(120,2535526531840143661293822783258655),(121,136901479964718),(122,136905372737569),(125,1040450275607887918),(126,37783101264017565484982304),(127,1040449721221595270),(129,720663362090917934),(131,708176966626723975333136293911),(133,19647073935783407774810137),(135,136904701567118),(138,116561789722766),(141,131951999451169),(142,30831298194893082880213063),(143,4543650978053563361073523230957600),(150,3691774910956244885694107365924878),(154,4543710396152101366515728780615702),(157,1008892084478476336),(158,6510963002542203947807878729392159),(160,87421241114651),(162,37221588879057810925368225639313137689),(163,130870463116266168224366623),(168,4612095891077415190557),(170,123707340152878),(171,1121523314097201198),(173,37783175023969513712795677),(174,19109518646423085496001461745950605337),(176,58654213782778251633642296189116481565),(177,2776770843317577142286928113111508750499577887),(178,1008893731598090273),(179,1085491219214500000),(180,1085493966248714286),(181,8892371098748394406041),(182,72541305079004283500191794),(183,453134114898949621847144275996),(184,104580053358464408241274971),(186,1121528813869735982),(187,74962256293717610679377966),(188,309514329630174497402702463008),(189,9150670554529071890588),(191,5030634338628317647661732205019169),(195,75264524664630714949877933),(202,12987588770973440491552),(205,2028466283285891480484579008274438),(207,3225212646749452598869676781846560),(210,10671480878),(211,45640528755167152331866144),(215,2535600816706162257166770865717280),(216,1445770385861312544),(218,1117015863091576921),(219,8302007727251003113627),(220,132503030833198),(221,34760196378635488282804246),(222,376371252886351691023919800370),(223,67705712521544254972420142),(224,38385170284571648457260987636536049695),(225,114362766581806),(226,856729468851143229779579912251),(229,67705749572679284097679393),(231,247751983857576719200525690309155855007772),(233,70125962498741015371522135),(235,85222285762590),(237,12685050033),(243,5050916748231932676825507436077208),(244,86871888756769),(247,127008022642834),(249,1121523313090658473),(252,1121528813467648160),(255,9150666051473898553478),(257,1008906931509133345),(260,1121528812326428718),(269,123709018079374),(270,11476754478),(271,11611234350),(272,100616522227758),(279,9150296712868308394014),(280,23757373539),(281,91819019944070),(283,98416089710726),(284,127005875298350),(286,14315123814493904920648),(287,14905419600110310195234),(288,123151745015835),(289,1013428127752880278),(290,97318390079534),(291,6368961371981203983421693099384878),(292,71947000857815462659191851700164231190),(293,1035920284480225327),(294,37361029557394780168056576227783341733437218488351),(295,8264852994036614610977),(297,4888578210896753333872607342354458),(302,1035907086716248113),(303,123155772538913),(305,1040424433326628910),(306,127001713975385),(309,833263249386504239),(310,111063963263022),(311,87421510402094),(312,1013428127350218902),(313,91270136553518),(315,13758505006),(316,8486322022506594091054),(317,71946777714161043026866710741162213408),(318,14315123814493300858897),(319,8486326515111373619247),(320,69819930703770761120120864),(322,657603620183785518),(324,95118897037358),(325,309521584070576447407985745952),(327,284753715345052498620269723679),(328,544748932320243194737175191692),(329,30830265051093924579459078),(330,1062220259160979273055004450848),(331,128102769434758),(332,1121528813870252205),(335,1121528813467205789),(336,810744701494034478),(337,123708615303214),(338,39880044870636106037460445441722417180),(339,80273945772062),(340,828762947421552686),(341,284755831075894770665110487071),(344,114362498146350),(347,7674638247921580048430),(350,86871888101409),(351,1121531011081502901),(354,1116976274834145337),(355,1121528813870096557),(356,136905372647629),(357,792352958149339777467081490464),(358,8560329705972183736367),(361,132506252083360),(363,87971601055790),(364,37782289463144991374442527),(365,1013397337400287278),(366,453139555655469755976649883694),(367,132506252296334),(369,1035939524524425263),(370,70428415458689844096581678),(371,93469830897710),(372,8486326530504804843567),(373,131956831510574),(376,111612242542638),(381,126458199629870),(383,1121523315976249390),(387,1085497266528428078),(388,1116978477548396571),(389,797231153564221487),(390,1085466477518241838),(394,87971601793070),(397,9187564044322805637166),(405,96722920717973624549802014),(407,37783396492986990186684445),(408,8523224525000831713326),(411,111834013960403865695830062),(412,711652313672458273),(414,8855211866886610444334),(415,16106602543),(420,1013397337668722734),(421,136904768463029),(424,1049437680767713326),(429,23595764546721376950962168625197482010),(430,1278013),(435,55314997849946225621712942),(439,127008760717358),(443,13288693806),(444,69823398898804058761838624),(447,1040424983082360878),(448,716152614362857518),(450,100617461899411),(451,716158662482157614),(452,8264857497636576804897),(458,1121523315305160857),(460,86871887953953),(462,704545),(465,1085494516071407662),(466,9187564043223428407342),(474,8264938577274283081761),(475,1013422626838929454),(479,1008893737772933153),(481,716156463257624622),(482,12618009843415447429145),(483,8855473069061149532219),(487,118208171524231),(490,127007150104622),(491,1040449722094108817),(492,1837523629186318408),(493,5030413953260732071735248799891488),(498,131953543487632),(506,2332717292293872877562656255631374),(507,9150301219222755262584),(508,126458199793803),(512,13651612981694099316791),(514,1040431575991001113),(515,50474866843942231130456086),(516,136355549855902),(519,14564114486),(521,684594976411344919),(522,128452205653182433972502536),(524,7932816104309470052406),(525,131957033328807),(526,569517102945257196904988704902),(527,16711819465),(537,2535585957496681918855927258431520),(539,571983611118188938019704406047),(545,9187311809207695777850),(547,1751918947952836614),(548,136904298930380),(549,5755676915761632501782),(550,136905372786903),(553,130306356625550),(556,114910240563337),(558,36573585072016539659739153),(562,4888575735319791783350985038454816),(573,14942272545964605792262),(576,123709622419609),(577,136905372827849),(578,14228791441),(595,9187564043223227007144),(598,1080990368567386267),(599,136903762043084),(605,13959946379),(608,2332729673507802052770283804442656),(612,1008927826995937430),(618,75264155603633600939819095),(627,136903761952921),(628,1013428677374443677),(650,13023919280029776404550),(661,87421711728779),(663,1121528813870047385),(667,1121523314298642585),(668,1080944184179867695),(687,131952134053952),(698,309521584070576445756839034909),(713,1121520014622720153),(717,16108011610),(718,136904298930385),(719,1396198901304148006),(723,136904768422068),(725,9150598470542459920441),(732,75264229494205337832972438),(737,8264798949741574537249),(743,309521584070576447957808676896),(746,1670888794243072032),(750,8486511197880870289497),(765,1013410532143898771),(770,16174973137),(772,131957301805228),(784,103375185313602399407587400),(791,123155772473377),(795,824246153520562329),(808,1121520014622711961),(812,16443408564),(819,104576695600647841765367834),(829,1035945575596540038),(831,19732301641940548641278965173908237027207383588890),(833,10469236763),(836,14362787926),(838,14429905031),(839,3547451),(840,37782916774058281973399612),(842,98967590600762),(845,284745856294081232413839851546),(846,98967590625448),(850,16107626560),(851,126454440779806),(860,3547423),(868,1040449722094108811),(883,3383611),(885,132506251927705),(888,8855148803293056335902),(894,3547457),(895,3187043),(897,215511796072494),(898,9150666050929377599622),(899,98967926169768),(901,26297162157928485549760538),(902,3187015),(903,1121520015696437393),(905,3219811),(906,3689727158897085054986),(911,1013397337870090382),(913,1085495068377948360),(915,284755528881373903497283764246),(916,3514711),(918,1013397887760171153),(930,136905372786913),(934,1035908187906162790),(936,1080944184179867760),(940,10551929453568162258958),(941,1121528813870358728),(942,123709823844564),(943,1013424278790725789),(944,124829265238709666251997271),(948,1121520016233693344),(949,1116972981198831736),(951,11585118278274758623261),(954,11806208973589243494429),(961,15503917271),(962,136904701567180),(972,3416445),(977,3383667),(981,16174424203),(1000,1040432681274490926),(1009,136904701649111),(1017,27808651527870649867649038),(1029,95117487751214),(1033,1121498024323154010),(1034,4295221275),(1054,80273610948666),(1056,80273610948672),(1061,80273610948698),(1063,1008886590141939808),(1067,123617277192009961460531234),(1079,458075596825053846703043764238),(1082,824246703410585742),(1132,963870381855465495),(1135,136347495702621),(1179,3383583),(1187,13960323270),(1190,87971601760401),(1197,131956832206944),(1200,284753715345052483775252078606),(1206,2535581004225145997741678519263246),(1216,127005942538409),(1228,16108011578),(1230,16108011584),(1232,10551947470165694996494),(1234,123155906691105),(1237,2804242887868810346502),(1238,968374535870169230),(1242,2535600816706162261670369016897568),(1243,109962371203209),(1252,19647258394216945615552526),(1254,126458200195277),(1255,132506252411040),(1262,12987070831177367224352),(1271,3383643),(1275,37783211917454912755327005),(1276,29319845686888028321480733),(1277,80273610948732),(1280,127008023118026),(1283,716152614698401882),(1284,8264857497636577525856),(1285,1008893737302753326),(1286,3383607),(1288,1950094376806252576),(1292,3449175),(1295,3383639),(1302,1121530462063755417),(1305,87971601817739),(1308,118211795427475),(1312,15435513903),(1322,12765664863547799822362),(1334,1035913683047817277),(1336,963870935370252352),(1337,5839151168),(1340,19647110820264355939139598),(1341,972895731307700371),(1348,15033663581),(1360,37783211921949166198521888),(1368,1116979576859156510),(1369,455612715245090992391564951686),(1377,14020088512500852293692),(1379,87971601760391),(1387,309521584070535900715809177632),(1391,132504641331335),(1394,132506252443864),(1398,1080943079768596527),(1404,127008023068814),(1417,136351858401432),(1420,9187559539076260069576),(1428,9150409306712719835270),(1429,136904768684244),(1436,5050877131127955027617485446938768),(1458,127008023134358),(1461,29319845736440270149648410),(1466,116010826260627),(1473,12987052816778589241376),(1475,37782916774043986778521632),(1478,96768164479022),(1485,1035945575999684808),(1486,596758433233301074223644999712),(1490,131956831862838),(1500,8486150848332190588975),(1502,96768433111086),(1522,1121528814205984976),(1523,66498779238543056822231180),(1526,136904701657289),(1527,10470252679),(1536,27808651527870649867649046),(1539,940939013525403965817992208413),(1541,4021727996733640753158),(1546,34760011924706101771714630),(1547,1020135437826175645975857856537),(1550,83568923975735),(1555,12618090910408166268998),(1556,309514329630174497402702397472),(1558,36574286079816538886766617),(1562,1445719259778662482),(1567,1117010365533331514),(1569,309521584070535900715876286496),(1570,12618550336945597931607),(1573,74960116147105199498666038),(1576,15975443353523980795952),(1581,29319845686869884500394006),(1591,127005875232903),(1592,1950160347839463456),(1593,309514329630138468605683433504),(1594,132506252296263),(1601,136904768725208),(1602,9187491945495403175969),(1603,136905372664009),(1607,11806479192865622130720),(1608,11806479192865622065184),(1611,1121528812863414441),(1619,126456051449903),(1620,1121515068766748853),(1621,29319845736440270149992480),(1622,5050916748228279694518374927654944),(1627,1121530462130856089),(1630,87421711761553),(1635,1035947225669828810),(1643,11806208973589042167833),(1645,819754099772031030),(1649,123155906789409),(1659,1288116363168317454),(1678,127008761372838),(1684,127558852731046),(1685,96718677547955175890878481),(1688,828762947891486858),(1696,1085491219214344345),(1700,1035947225669755014),(1710,810742502202261534),(1715,64987511270063823201181838),(1716,36574286124867380446691360),(1722,702645114417717281),(1726,824246153520504977),(1728,85770228949019),(1732,15436054575),(1738,14832705692),(1741,2398346971400487747601),(1742,100059182260251),(1743,129757808771242),(1749,86867928915998),(1751,131951998918686),(1754,9150548930945954291766),(1759,16711868617),(1771,128106460790951),(1775,824246703410618515),(1784,1121523862846480534),(1791,684600475647664192),(1804,131949516464240),(1820,9150296712869919252510),(1826,1008905284121591904),(1830,963857191876902935),(1831,5940567732800946135104),(1834,132506721845393),(1840,126458870366255),(1844,136905372278929),(1848,616564265231213465769741877280),(1852,1040432130646196270),(1857,1121530462130839705),(1858,8855153307995283177584),(1870,79171347521552),(1875,1121530463808970936),(1876,1121530462734844057),(1878,37782510941170765541007391),(1888,1085491219751231641),(1889,5050916748229497179612395948212254),(1898,27381252195),(1903,12765561280206010277919),(1905,1121528813870317752),(1914,55009703753582342098509855),(1915,2398324453952106733582),(1919,1121515068766724249),(1921,75263491412736369298186390),(1922,66498779238544706291048588),(1924,111829881506892948957519927),(1925,1670871199909281824),(1927,12618550290764498919494),(1928,15435563055),(1930,859185701154617269142688104474),(1935,98967590600794),(1939,963853891463290969),(1944,8321753115),(1949,963853889651286074),(1951,8523224525001301680266),(1958,100616052662407),(1960,85770296336442),(1965,126458199679115),(1972,123155906756641),(1973,123155504037921),(1977,1080990364205138054),(1980,116010759012502),(1981,1085466478122246234),(1982,55616380669045303061651592),(1984,1062970472298815628),(1986,96768433053742),(1990,15200680130468276559932),(2001,1121528812326723753),(2004,96768432914478),(2014,309512515282083774287235506190),(2023,1121528813869990061),(2036,9150620989088540139584),(2042,12765664862997775466522),(2043,819738700904136727),(2050,2398324453952576544793),(2058,93469629538350),(2062,284755528844462396549617623062),(2064,37783396492986989851140125),(2081,93469629595694),(2085,131956428505135),(2086,8855446079355061403737),(2089,123155906273310),(2096,2535585955985303143781221217329166),(2098,87421510402183),(2100,716157013416132753),(2104,684596627222290455),(2105,131956831666206),(2112,1080950781651591198),(2117,824246153520488583),(2119,309519770017737215010201083926),(2121,64475265903537215234865257122017591328),(2123,16108011644),(2133,104576326557677776622018591),(2135,100617126207534),(2140,16108011567),(2141,871584749544235018415329902624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2360860 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1cf43cb80cd0795 0xa740cd401b8de6 0x1b9c028839f0742 0x14001401f941a) (w 0x55c6228394800b 0x542948782804f 0x90408587df000a 0xae451831d1172)) (q (w 0x12e44d8401116d 0xe02028c5d7057d 0x215c1e5405580ca 0x13e4237861f07b2) (w 0x1e4260857b09fe 0xdc01740638aa6 0x27bc37e873d00c6 0x154c25085430e6e))) (q (q (w 0x22ac45188b11142 0x168c41d88a51136 0x47c4634071802a 0x20c401688f880f3) (w 0x128c07e807c805b 0x1dfc126863f0132 0xdb41b8872b0e92 0x212446c80430492)) (q (w 0x1a2447988ed1042 0x1f61d7831d069e 0x100441580fd1e15 0x168c03e80f10aa6) (w 0x163418e834f0d12 0x3c44754099875e 0x1e401680991046 0x163418e834f0d12)))) (q (q (q (w 0x2861f4846a8133 0x287c3ac84e1010a 0x15ec3a4873d0d72 0x30040cb871508de) (w 0x59401740cd8262 0x19bc028866c805f 0x139c01386950726 0x1a2425083c50faa)) (q (w 0xd3c45188a10f0a 0x17da013c015000a 0x10d41bb833d0b7a 0x18a028c21d05ce) (w 0x287c37e873d005e 0x22c445080270e56 0x229444d88ab1146 0x1e1434485a31076))) (q (q (w 0x9e1a78015000a 0x23e409884a100d1 0x139c77f40639062 0x3763ee8f1f00d3) (w 0x414c34880fd015d 0x128407888231056 0x18c1d7802901ba 0x2be18e800500f2)) (q (w 0x106c0e98c150275 0xf0c2348a8907d2 0xbb418b80cb0422 0xe048218f8500ca) (w 0x1a400840df834a 0x37c057824f1ed2 0xbfc1b78bed01d6 0x1a2421685ef0bea))))) (q (q (q (q (w 0x1441a780050f0a 0x2be01380150c12 0x37647c802901b9 0x241a06fc4e71d05) (w 0x3c43e540e1837a 0x37406f80e10052 0x17dc075869d0cae 0x26403c82ff17da)) (q (w 0xd3c3c286890c12 0xa5437640dd863a 0xa6c20d839f03a6 0xd745448fa9171a) (w 0xf0c13182110196 0xe041f9849b00ca 0x37413681a50386 0xd3c00287850d12))) (q (q (w 0x9c18e860900a2 0x9e00a80af07aa 0x139c1ca8069001d 0x26947b480d7022a) (w 0xf5401381e500aa 0x1400a8051015e 0x22423d400f8c12 0x20640838c5b03a2)) (q (w 0xd741dc80d9047e 0x1bf435c87d50796 0x1d241b6837306e2 0x65423b80ef0602) (w 0x22c445087b10aa6 0x229444d88ab1146 0x1400a834f1076 0x1563788822804f)))) (q (q (q (w 0x14a4042846d0259 0x43c500802b09ee 0x1400a834f0f06 0x1f41268ed48057) (w 0x23b447c88eb1092 0x1a61a7868911e6 0x245c493808d0f8d 0xcb403480f110c2)) (q (w 0x1e417f83170542 0x15401586890132 0x196c00a85a3069e 0x9c18e8431000a) (w 0x50203ec00f04ee 0xc0460e869b026e 0x22dc3dc819f075e 0x22e472781ce8113))) (q (q (w 0x2cac3948f0e8133 0x2e341cf8dd70dda 0xbfc2fb83170536 0x16f482140af87d2) (w 0x2641d780af0be2 0x14c04484a102a2 0x1440df838100ca 0x9b408784530d12)) (q (w 0x9c18e807d034a 0x9dc1f08005069e 0x54007843107aa 0x3dac06c862e80a3) (w 0x9dc028807d934a 0xb64415400f801e 0x1834460892711e6 0x6a044c33f00a3)))))) (q (q (q (q (q (w 0x13fc1b68371003e 0xc7426084f900b2 0x3a1200dc553075e 0x6c344810f0152) (w 0x2304029892711e6 0xcfc30688551216 0x168c1a7904b0112 0x2f200fc005002a)) (q (w 0x5400f80970c1a 0x110a007c00f003f 0x38c2738ee3072a 0x14007844d0592) (w 0x414c6564059802a 0x8c401681631046 0x168c03c87030e26 0x113434482c90c26))) (q (q (w 0xd3c00a800f000a 0xb5a04bc059063a 0x17412340998132 0x2640cf83af1922) (w 0x1e8c37e868f0f2e 0x1c4c1188f090efe 0x35425081510e06 0x16418e8097037e)) (q (w 0x1a2416486130b46 0x540078005089a 0x540ba807d069e 0x32b202ec005001e) (w 0xe4c253407d8aa6 0x25e2738ee3072a 0x423a04cc0e1118d 0x22e445b87d71fee)))) (q (q (q (w 0x1f843e6801a8153 0x2a401487dd0fbe 0x1a2418e80970132 0xd3c22682c900b2) (w 0x54002800f0b46 0xd45f2401b80ba 0x3954245809d059a 0xb2404b8f691ed6)) (q (w 0x17400d800b0ba2 0x1400a834f001e 0x6e0158054801f 0x1e141bc82770862) (w 0xae44d8005002a 0x1e42508151039d 0xc742a9802b0d12 0x226c45c88c7116e))) (q (q (w 0x10b4066402b869e 0x130403884ff09f2 0x1e1440c86890942 0x154c12282771f0a) (w 0x228c45888a1004e 0xd3c41d88a51156 0x87c00280150b46 0x117c00d4027801e)) (q (w 0x1e144a381a501ae 0x1400a83fb021e 0x13fc11e401b804e 0xa3c09886ff1802) (w 0x20c425082310332 0xc7448b88f9005a 0x10c1b68068805b 0xd3c344831d01e2))))) (q (q (q (q (w 0x35c4054035875e 0x168c01680350de2 0xac1a78689001e 0xb600a801b004e) (w 0xb448380351045 0x9c01580150b46 0x167c137402d8036 0x1a6c3798183141a)) (q (w 0xebc17682551922 0x6940df8f852086 0xc7400d8689005a 0xd3c10f802b004e) (w 0xb2a00dc01f001e 0x3b8c3a4836b0dfa 0x38c2a984e70af6 0x226c45188b11142))) (q (q (w 0x11b422682c90c06 0x3f3c15d82c10532 0x3c00a80050036 0x12c2a985d4804f) (w 0xae45c88c7116e 0x139c3bf8c711dc5 0xc7447c80e10802 0x1f7405d8a88805b)) (q (w 0x23aa01accad00fa 0x60c3d180351e12 0xa4648869b0de6 0x9c015802d075e) (w 0xb04344875b0b1a 0x107c302818705da 0xb1c22682c908da 0x6c14c86031f9e)))) (q (q (q (w 0x3c00a8005069e 0x1cdc12a81468037 0x206c06b8edf0182 0x154c25089a5076a) (w 0x22e446388b705ae 0x6c1ce81e51136 0x3ea2013c00f043e 0x87c4d283b501ae)) (q (w 0x101c060402b806e 0x208c06b81310482 0x87c1ce89a5076a 0x40c142402d805e) (w 0xb4505837f00ca 0xebc25081511006 0xc74015890711d6 0x5410f8027005e))) (q (q (w 0x6c1ce81e5001e 0x3dac782862e804f 0x181424582c10eb6 0xa647e782c7083e) (w 0x540028027003e 0x3e00d81e5001e 0x16c32089f70ff1 0xdac1b987d51d52)) (q (w 0xa4a00dc89b000a 0x287c0e684e10326 0x7404386f3126e 0x40142838ef7079a) (w 0x1ec43ea8301002e 0x6c225870f00b6 0x20ec01285a30262 0x1284458889b114a))))))) (q (q (q (q (q (q (w 0x3c3f186891142 0x5e1a78015000a 0x302a00dc6510fa9 0x19dc0958133031a) (w 0x1e641aa8a550a86 0x1bcc37a8a0d13de 0x6a00ec4a10792 0x6e44d836b06e6)) (q (w 0xe420a85070fa9 0x1c543d8821707d2 0xd2418a846b1356 0x10b421e86150c2e) (w 0x150c33b8183031a 0xc7c4f7879914aa 0x1bcc37a86f90c92 0x6c1e48aa1003a))) (q (q (w 0x6941ae8f510ff2 0x128400b88190062 0x226c45588b11142 0x1f8c344883b114a) (w 0xd3c00a8005001e 0x156408e870a802f 0xa3c40a82ab0aae 0x22dc40d803f0942)) (q (w 0x1a242d188bb118e 0x54002800f0fc6 0x1f1a00dc31d069e 0x234216801d8546) (w 0x249c47c883100c6 0x1a2432d8861122e 0x54002800f0fc6 0x7e00b801b069e)))) (q (q (q (w 0x1d43ee805b1001 0x5443f7402781e2 0x20843e584a100b6 0x6c00f8029004e) (w 0x1400787e30d12 0x5c18e834f002a 0x29cc0a887fa8037 0x7200fc8c7116e)) (q (w 0x1a6c176830105e2 0x1f2200ec9271b02 0xdac32887dd02b6 0x7c00e8029033e) (w 0x6c0d2803106ba 0x1f8c3448017063a 0xd3c00a8005001e 0x5a00dc33f002f))) (q (q (w 0x5b200ec01b00a2 0xc7400e80310c1a 0x1f8c34480170036 0xd3c00a8005001e) (w 0x6e02782bc802f 0x183400ec04f0731 0x375c641401f8236 0x6a42c3837704e6)) (q (w 0x19418a80310892 0x8043e04027876e 0xc4306872d1012 0x79400f855f004e) (w 0xd3c002800f002e 0x3c00280150e8a 0x6455840058006 0x20c41d7832a801f))))) (q (q (q (q (w 0xe240e58f6a802b 0x6200bc09b03ca 0x7e01788190066 0x27e2013c1a5021d) (w 0x158c07e8b870c2e 0x84c14f4029875e 0x126406781668057 0x5fc37581e8805b)) (q (w 0x22e45f78fe8805f 0xd65f787048067 0xd9a01bc0051749 0x884857828907ca) (w 0x78410881a10702 0xd401cc26f034a 0xbac01b809504de 0x405201ac01920e6))) (q (q (w 0x2411090af05ba 0xe1c01c403f800e 0x1f440a183308073 0xa04021c36b045e) (w 0x20ac417881b1046 0xd400c8005102e 0x226414588888097 0x225c20787830d12)) (q (w 0x14600288811116 0x144011c0950045 0xc01a804b034a 0x87c193869c806b) (w 0xdac08b8fa906c6 0x324464780b305da 0x154c830813d010a 0x425c2cd8f73075e)))) (q (q (q (w 0x3148398999133a 0xdc01a82eb01e6 0x2b4114404b92b6 0xbac15483910716) (w 0xdc04a81e10072 0xc01a804b034a 0x213c4b680128073 0x214024884b13f6)) (q (w 0x3242009c0a501ae 0xebc2a980fd027a 0x222c40b88891132 0x1444188811126) (w 0x1c1c1c5806e8093 0x3cc73c8b8d043a 0x114726404b8472 0x1ec41808a79022e))) (q (q (w 0x16e2022c8ab1032 0x347407f8d29029a 0x16611c80c501f6 0xbb453c81c120e1) (w 0x4c008821f177a 0x15404280010472 0xe2c022805901d2 0x294037836b0722)) (q (w 0x314025808501ae 0x12411c80f30002 0x1f4a008c0350072 0x13043fb840501b2) (w 0x222444c85530052 0x224c44588370b46 0x3a400288831102 0xe401a8011004e)))))) (q (q (q (q (q (w 0x4c062804a8027 0xd401c8011034a 0xe1405640118006 0x26947b4824f01ae) (w 0x2540f040138082 0x4c00bc017004f 0x2c0f2801385f6 0xa6002801100ee)) (q (w 0x1044d280b91ed1 0xa400bc1e5002e 0x46002801100ee 0x14846df8a7b1631) (w 0x1bcc4f790aa8053 0x26741e690730b36 0xbb4172866f06d6 0x10c417885f50892))) (q (q (w 0xa4074867b085a 0xbac0aa82851332 0xa601b84090022 0x425c12e886f01a5) (w 0x3406b899d0b36 0xa404289991ee6 0x4401b815505d6 0x90a014c00320e6)) (q (w 0x284439b4035817e 0x10b40068ff504ba 0x3a417d867b0702 0x166c1e384ad006a) (w 0x1c7c0aa8999133a 0x60c00882db034a 0xa401b809504de 0x7420440298006)))) (q (q (q (w 0x9e0d28026806b 0xa40f28077006a 0x21d2014c011000a 0x17c7de4035842e) (w 0x12840c7867e806f 0xc20788891132 0x220c01480b701d2 0x4404787f71102)) (q (w 0x128461a4039800a 0x5dc2c68821002a 0xc030800f1032 0x2dc07480010032) (w 0x5601480390022 0x1260e889a120e1 0xf343e383010549 0xcda02ac775191e))) (q (q (w 0x4342e381c703ae 0x8e4274875d08c2 0x16747c04059854e 0xb0416180590892) (w 0x87c3f78bbd03b6 0x20846ae84a1180e 0x1e6467b804901ce 0x24dc37389ef0f46)) (q (w 0x11402a86f30dea 0x1bc1b583910716 0x3cc04280d7014a 0x5401280030096) (w 0x3a40aa80010ae2 0xe411c8011016e 0x69401140158052 0xe401480150047))))) (q (q (q (q (w 0xdac628877e802b 0x42042c683310c72 0x18400784a10672 0xc410883102ee) (w 0x9c00f801d0032 0xe740f2801102aa 0x1400a80770002 0x57c64740118052)) (q (w 0x15c09e835b0fa6 0x367407580b30aa6 0x22641d780e51112 0x220400888170032) (w 0x56002888b1106 0x111c4f787972125 0x4bc0438edf027a 0x418425085530252))) (q (q (w 0x540748889026a 0x27c3d7888d106e 0x205c03d8899075e 0x222c44188810022) (w 0x222200ac08b000a 0xebc00a808520c2 0x220c44088171132 0x5600180051116)) (q (w 0x2d4516842d1735 0x36542b783930cae 0x220c0b48cdb1112 0x160c10488991102) (w 0x121c2c582230fee 0x6404f807b0892 0x540478011102e 0x5c41374015800a)))) (q (q (q (w 0x1a243cb8c4b13de 0x225c1458ac30b9e 0x220c44083af081e 0xd4200ec553000a) (w 0x154c00e8e710636 0xebc20781a50022 0x7600288831102 0xb7c03385f504f1)) (q (w 0x744458487011e 0xc44c888902d2 0x440028015034a 0x220c0688010802b) (w 0x7600a80051102 0x121c7608db508c9 0x226420780510f06 0x6444b88170006))) (q (q (w 0x220c0088015003a 0x208200ac0051102 0x3a42808831035e 0x20444178015018e) (w 0x1bac6ca401d8032 0x15340738aa1045e 0x20c400783af0126 0x206400e8823090e)) (q (w 0x4400c882f1036 0x12bc65480ea803b 0x3cec655401f81ca 0x128441e842d070a) (w 0x7c07482fb0cf6 0x1ec062830d0716 0x44450855301e6 0x3aa012c0151162)))))))) (q (q (q (q (q (q (q (w 0xa607284af14f6 0x39341c884e702f9 0x15ec08680b1022e 0x2064236860508b2) (w 0xe1434a403981d2 0x17a465583071e76 0x22c44508553085a 0x331c6438b9a808b)) (q (w 0x1fcc3418039008a 0x20f401480e90942 0x154c0128085014a 0x228c40c88a11162) (w 0x74079807b018a 0x3aa012c0150022 0x120c335866f099a 0x19ec2fa85e905ca))) (q (q (w 0x314186838b003e 0xdc425401f80f6 0x210411b823313f6 0x2140628029054e) (w 0xde00a8011014a 0x196414b810902f9 0x32dc1c281390b4e 0x2aa01cc39109ce)) (q (w 0x335c2bc82fd05f2 0x2864379873d1392 0x1ad449b81210a06 0xebc01c80490fba) (w 0x22dc42587b911f2 0x1fb2022c84911da 0x140c2a989fb0072 0x66425083f50fe6)))) (q (q (q (w 0x66a022c0c5008a 0xbf417c812306f6 0x30a4393817916d6 0x128401c87cb0a06) (w 0x208482987a9054e 0x206c40888251062 0x31401b80e9008a 0x29406b808500f6)) (q (w 0x5400e80f3003e 0x2582022c0250022 0x3a43ef84a1028a 0x213c47580370072) (w 0x31401280451046 0x29406b808500f6 0x5400e80f3003e 0x2ce407540258022))) (q (q (w 0x1da46438ae509d2 0x35c01284870892 0x7403d80f3003e 0xada00ec0150022) (w 0x8a404180cf0916 0x6841b489b71626 0xaa41c080f71472 0xfc4075826f004e)) (q (w 0x1a340d28095009a 0x9604a826f00da 0x228c450806b1161 0x5844064037915e) (w 0x15ec489885d11ee 0x200a022c03d06b6 0x241448388eb065e 0x203423680b48093))))) (q (q (q (q (w 0xf4022892d11ee 0xd7454480330092 0xe0433d81a1085a 0x1b40c181a50022) (w 0xdc074809504de 0x25401f8015003a 0x13ba019c015003a 0x3e41f08d670a7e)) (q (w 0x106401282a907e2 0x14019868d009a 0x9bc03681a50022 0x9600a801d012a) (w 0x352420183dd036d 0xb7c158843104e2 0x9bc012848702aa 0x69400a8011012a))) (q (q (w 0x3cc00f4025803a 0x4400e81a5004a 0x414a00ec003002a 0x2a8427b854d15ca) (w 0x10c41883af15ae 0x44178819001e 0x5400e80110032 0x7e00e80150046)) (q (w 0x8e25381b91f9d 0x4400f83a501e6 0x560018015003a 0x208a00ec4870435) (w 0xce200fc041007a 0xb44e789cd0902 0x20bc40d801f090e 0x4400581e5004e)))) (q (q (q (w 0x64002801500ee 0x5c013802e803f 0x7c00083a303ca 0x1400a80770022) (w 0x79407a80128003 0x1dc00080110016 0x8a009c005002a 0x40798013074a)) (q (w 0x1400a80770022 0x9fa008d0b90003 0x54c4d682e901ee 0x5635380008027) (w 0x1465340178032 0x3c44000401f8002 0x2a841c187e48047 0x24c27b854d1d82))) (q (q (w 0x24841d7864308ca 0xf447f84870006 0x430788a9123e 0x8c00b801f0022) (w 0x9e0a783ce804b 0x2fba016ca410001 0xbe56f84870ebe 0xf2c3f2820f14d9)) (q (w 0x1d24179845d0dfa 0x11b424590bb0f7e 0x1c0138a71158e 0x183c47f891f0012) (w 0x53c832802f0002 0x4400b8025003e 0x422c5dc8c288067 0xcc03388f11242)))))) (q (q (q (q (q (w 0x183c48f88ff0a02 0x29c40748001005a 0xbc0048007004e 0x9400f814f20ca) (w 0x2032003c011002e 0x814061876b1afa 0x262b88fe9007a 0x3d344278149077d)) (q (w 0x377c171402583ca 0x121c4e78cc702f6 0xfe47a68009004a 0x7940088001002e) (w 0x1400380770016 0x20c46d589b4800f 0x206c4118265105a 0x64003882f1032))) (q (q (w 0x38e46a087ee8013 0x128441884652042 0x121c06d80e91042 0x206c416860d1056) (w 0x4003882f1032 0x2004c0090032 0x1d847c640178c1a 0x20c46d5800f075e)) (q (w 0x208c24582651042 0x206c40c882f134a 0x1c4168009073a 0x3e00c80171056) (w 0xebc3b087971585 0x20c427b88210a9a 0x3c24389cf0b12 0x20bc41680171056)))) (q (q (q (w 0x79400c881b1032 0x224a004c009073a 0x2007c005002e 0x14545c14019867e) (w 0x11b447980e907d2 0x12ec0518af908d6 0x18340298751086a 0x24003800104ca)) (q (w 0x1c0008c6f2096 0x4048800f0012 0x6bc44c40278006 0x103c3c180e91112) (w 0x225c0038265106e 0x9ec3a4402d800a 0x30a44ee82ef05a2 0xb44448899075e))) (q (q (w 0x223444088830002 0x1444b800704ca 0x7ba016c0051116 0x54c5b2836b16ea) (w 0x6bc2a980e91ad2 0x20fc4638643116e 0xbe00382650012 0x2c4c1cd80810521)) (q (w 0x251c0b984c90452 0x3e4302826703ba 0xf5c0f78f7916ea 0x54c5b284c30d92) (w 0x2400383fb0f06 0x4444c08ab28067 0x1fb41b5813f041e 0xbcc22e86fd079a))))) (q (q (q (q (w 0x18145c18e9d0e92 0x31bc000846d0916 0x188201ec009000e 0x9f4379870d143e) (w 0xe0c22e83cd08ea 0x18dc74e87ed05e6 0x12ec59481a11afa 0x12842a78a89007a)) (q (w 0x218448b88f90982 0x2463785a30002 0x1c132803301d2 0xf6013802d005e) (w 0x20041078a331e7d 0x2b5c14583db06d6 0x3a401e83af0aea 0x9940048033006e))) (q (q (w 0x9c016802f000e 0x21d46ef8a08805f 0x3243ef403d841e 0x241c1d78643007a) (w 0x31bc01788b90092 0x24019803701d2 0xbe0168027000e 0x3c5201ec3f70c6d)) (q (w 0x4fc01e81c50612 0x12841d784c1036a 0x2174482892d11be 0xdc01788f7118a) (w 0x168c637803301d2 0x1c01680270012 0x36d456b40278006 0x273c76085ab1132)))) (q (q (q (w 0x4207860d1126 0x2dc44088830012 0x22540028007004e 0x28c01a402d800a) (w 0x3600687510fce 0x386400683af1859 0xcfc352860d124e 0x9c00080b701d2)) (q (w 0xb4004800718de 0x13dc7608c3e805f 0xe3438340338012 0xe1479f82d302d6) (w 0xd624384bb042e 0x22c401982c51885 0x1fea019c0271136 0x22dc4638a732042))) (q (q (w 0x1f7419787c8806f 0x31d4613403d8fda 0x119450f85e911f2 0xe0c2848c17173a) (w 0xd740198037007a 0x3a459480350bf6 0xbc24380db0976 0xb4013800918de)) (q (w 0x199a016c003000e 0x17ec40683091e2a 0x23dc25d876b0292 0x2494001848718de) (w 0x24b4074860d075e 0x22bc0138001016e 0xb444b8007118a 0x97a013c009000a))))))) (q (q (q (q (q (q (w 0x80c04e80a710ea 0x28cc0ff402d83ca 0x2532017cf4d1bbe 0x794317825f027e) (w 0x377c5198b288067 0xde0f28f4d0066 0x1a940fe860d0019 0xc0108f4d0002)) (q (w 0x2401b81e5005e 0x1c002802700ee 0xd4589826a8043 0x12ec04e8b291e7e) (w 0x84243801d05a6 0xdc0f28f4d0002 0x24013800500ee 0x3bd40004007800e))) (q (q (w 0x2600288811106 0x1c0008745194d 0x3c00280091116 0x1a94004c005102e) (w 0x249c75688f2803b 0x7400080171202 0x5e0008daf0032 0x3aa00ec0890001)) (q (w 0x11c20e8485128e 0x4e47be81051e06 0x7940628f5b049e 0xe444d28ce30016) (w 0x13c642400b9ed2 0x7400b801b8036 0x1cc0004017800e 0x393479d81ba803b)))) (q (q (q (w 0x3b2010c0e91146 0x1352013c8c70826 0x241c7988f2704a6 0x113407486130002) (w 0xfcc234402f800e 0x204c4e481e7010a 0x395414c82ed1ef6 0x4846cd87b90916)) (q (w 0xbc21b83af0fba 0x14bc1648021004e 0x7422680e90ba2 0x1c00480170002) (w 0x3b0c00a80218006 0x8440c881b1046 0x7200ac017000e 0x5c00a80070e8a))) (q (q (w 0x1fc1a581c8802b 0x1c8c04b84a7069a 0xa6429b8ee31d4e 0x122c734800b0ba2) (w 0x3da467189a50722 0x79400380170012 0x1c00a801b002a 0x413410a88748013)) (q (w 0x154c63984c115da 0x183442a88f3124e 0x28c57c846d01d2 0x6429c84350976) (w 0x412c06285a30d4a 0x1c004800f0002 0x1834029400b8022 0xc00480010016))))) (q (q (q (q (w 0x226403e88888017 0x220c0038001194e 0x1444580051102 0x113478840158016) (w 0x5e003800b0002 0x22fc260852f1bfd 0x154c00b80e90c1e 0x441f88c7116e)) (q (w 0x1c00580150006 0x18c41858d9e802f 0x10c4300847d1f46 0x4c13f809d0052) (w 0x314000844d02a6 0xe2009c0070012 0xba42ee80f720d2 0xb240a485530982))) (q (q (w 0x183c428874d11e2 0x31400083f91b12 0x24001801301d2 0x6e003800b002a) (w 0x22c44508f3b0865 0x169a00ec0e91076 0x1bf46f883cd06d6 0x1f1c3a4811705e6)) (q (w 0x11b4245857d203a 0x23e43f68f2709aa 0x69a010c5d10c26 0x11ac23681e307d2) (w 0x212c21a84bb0346 0x6c414c4027940e 0x1ee40f98f1f1a56 0x9c0a48d7d1be2)))) (q (q (q (w 0x1f454487dd0a06 0xb2400e8021195a 0x6c2d185d10a5e 0x3a40628001002e) (w 0x5400480030026 0x200a00bc0070016 0x138460381170a56 0x1b9c50f89ef0f32)) (q (w 0xfa469586f30dea 0x10d43d5846b0f76 0x6e2508a09109e 0x301c40181a117cd) (w 0x1d6c37389ef0f32 0x181416086f30dea 0xa647e78c8f083e 0x7cc2d38e4506d6))) (q (q (w 0x6c0a48df10076 0x241c4758e610ba2 0x3a400b88a31172 0x2c00080030026) (w 0x1c00a80c50012 0x201c3b788f08017 0x183c18c86e71242 0x29041e482e90de6)) (q (w 0x34c4234836b03aa 0x325c643824b0806 0xd7416481f90892 0x121c00084bb0026) (w 0x2401180c50056 0x2c0088007003e 0x10d4050815c8023 0x1d440c7855d0146)))))) (q (q (q (w 0x3449388f31012 0x41ae860d00a6 0x3a40078019018a 0x2400580110fc6) (w 0x1c0058031000e 0x2a000c0030012 0x400380110e8a 0x25340b78cbc8003)) (q (w 0x377c51985c3004a 0x3d34019802d035a 0xe442c9400383ca 0x794018872d1aea) (w 0x1403b80030d4a 0x3d400380090002 0x2400080770006 0x5000e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h95 h96 h97 h103 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2360860 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3951 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,Z791,Z1792,(R u117 Z2782 117)⟩,⟨⟨(R Z296 u66 66),(R Z4034 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z984 18),(R u103 Z2042 103),Z3323⟩,⟨⟨(R Z483 u2 2),Z4137,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1202,Z2229,Z3632⟩,⟨Z617,Z1412,Z2479,Z3848⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3971 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,Z821,(R u98 Z1837 98),(R Z2885 u64 64)⟩,⟨⟨Z340,(R (R Z4055 u93 93) u109 109),Z340,Z340⟩,(R u117 Z1053 117),Z2076,Z3434⟩,⟨⟨Z519,(R Z4157 u126 126),Z519,Z519⟩,Z1254,Z2255,Z3697⟩,⟨Z645,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3879⟩⟩,⟨⟨⟨Z175,(R Z3988 u96 96),Z175,Z175⟩,(R u82 Z901 82),(R u34 Z1917 34),Z2965⟩,⟨⟨Z387,(R Z4075 u96 96),Z387,Z387⟩,(R u82 Z1114 82),(R u34 Z2135 34),Z3493⟩,⟨Z545,(R u82 Z1323 82),Z2283,Z3760⟩,⟨Z719,(R (R (R Z1550 u93 93) u96 96) u126 126),(R (R Z2642 u119 119) u123 123),Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4015 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,Z948,(R u103 Z1991 103),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4118,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1161,(R (R Z2196 u47 47) u59 59),Z3578⟩,⟨Z581,(R (R Z1389 u95 95) u123 123),Z2343,Z3810⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),Z2697,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,(R u34 Z1801 34),(R Z2805 u126 126)⟩,⟨⟨Z305,(R Z4040 u109 109),Z305,Z305⟩,(R u82 Z999 82),(R u103 Z2046 103),Z3333⟩,⟨⟨Z489,Z4142,Z489,Z489⟩,Z1214,Z2233,Z3639⟩,⟨Z624,Z1423,(R (R Z2485 u111 111) u128 128),Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3975,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z829 u96 96),(R u98 Z1841 98),Z2904⟩,⟨⟨(R u103 Z344 103),(R Z4059 u93 93),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u18 Z1077 18),Z2094,Z3451⟩,⟨⟨Z525,(R Z4165 u121 121),Z525,Z525⟩,(R Z1282 u93 93),Z2259,Z3722⟩,⟨(R (R Z669 u93 93) u109 109),Z1501,Z2598,Z3897⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3997 u109 109),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z907 82),(R u98 Z1932 98),Z2971⟩,⟨⟨Z398,Z4081,Z398,Z398⟩,(R u82 Z1121 82),(R u98 Z2152 98),Z3521⟩,⟨Z550,(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3764⟩,⟨Z723,(R (R Z1629 u31 31) u64 64),Z2647,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4019 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z960,(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4123 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1180 u95 95) u119 119),Z2211,Z3591⟩,⟨Z594,(R (R Z1393 u95 95) u123 123),Z2368,Z3818⟩,⟨Z779,Z1746,(R u125 (R u117 Z2734 117) 125),(R Z3937 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,(R u34 Z1813 34),(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩,⟨⟨Z329,Z4044,Z329,Z329⟩,(R u82 Z1009 82),Z2053,Z3341⟩,⟨⟨Z498,(R Z4148 u121 121),Z498,Z498⟩,Z1227,Z2240,Z3651⟩,⟨Z630,Z1430,(R (R Z2538 u97 97) u121 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z840 1) 18),(R u117 (R u103 Z1881 103) 117),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z353,(R (R Z4064 u93 93) u126 126),Z353,Z353⟩,(R u18 Z1087 18),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3460⟩,⟨Z531,(R u18 Z1297 18),Z2266,Z3737⟩,⟨Z690,Z1507,(R u55 Z2607 55),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4005,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z914 82),(R u98 Z1942 98),Z2989⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,(R u55 Z1133 55),(R u98 Z2160 98),Z3553⟩,⟨Z556,Z1344,Z2331,Z3771⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2678,Z3922⟩⟩,⟨⟨⟨Z244,Z4025,Z244,Z244⟩,Z964,Z2026,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4127 u109 109),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1187,(R Z2220 u123 123),Z3613⟩,⟨Z608,Z1399,Z2435,Z3825⟩,⟨Z783,(R u103 Z1777 103),(R u125 (R u117 Z2744 117) 125),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3965 u93 93),(R u1 Z90 1),(R u1 Z90 1)⟩,Z812,(R u98 Z1827 98),(R u55 Z2863 55)⟩,⟨⟨(R u103 Z333 103),(R Z4049 u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1021,Z2057,Z3412⟩,⟨⟨Z513,(R Z4152 u126 126),Z513,Z513⟩,Z1235,Z2250,Z3665⟩,⟨Z634,(R Z1442 u96 96),(R u34 (R u18 Z2561 18) 34),Z3874⟩⟩,⟨⟨⟨Z148,Z3984,Z148,Z148⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z378,(R Z4070 u96 96),Z378,Z378⟩,(R u18 Z1095 18),(R u34 Z2128 34),Z3467⟩,⟨Z541,(R u18 Z1306 18),Z2270,Z3745⟩,⟨Z702,Z1515,Z2624,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4011 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,Z926,(R u98 Z1950 98),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z406,(R Z4114 u109 109),Z406,Z406⟩,(R u55 Z1145 55),Z2174,Z3561⟩,⟨Z560,(R (R Z1367 u31 31) u59 59),Z2337,Z3793⟩,⟨(R Z771 u95 95),(R u34 (R Z1729 u2 2) 34),Z2682,Z3926⟩⟩,⟨⟨⟨Z277,Z4030,Z277,Z277⟩,(R u18 Z971 18),(R Z2034 u39 39),Z3317⟩,⟨⟨(R u65 Z450 65),(R (R Z4132 u109 109) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,Z2224,Z3617⟩,⟨Z613,Z1404,(R (R Z2458 u47 47) u64 64),Z3835⟩,⟨Z787,Z1781,Z2753,(R Z3945 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3952,(R u1 Z12 1),(R u1 Z12 1)⟩,Z792,(R Z1796 u97 97),(R u117 Z2783 117)⟩,⟨⟨(R Z298 u66 66),(R Z4035 u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z985 18),(R u103 Z2043 103),Z3325⟩,⟨⟨(R Z484 u2 2),(R Z4138 u121 121),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1205,Z2230,Z3633⟩,⟨Z618,Z1413,(R (R Z2482 u111 111) u128 128),Z3849⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3972,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z824 u96 96),(R u98 Z1838 98),Z2897⟩,⟨⟨(R u103 Z341 103),(R Z4056 u93 93),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u117 Z1065 117),Z2080,Z3437⟩,⟨⟨Z521,(R Z4162 u121 121),Z521,Z521⟩,Z1256,Z2256,Z3716⟩,⟨Z646,(R (R Z1471 u31 31) u61 61),Z2594,Z3881⟩⟩,⟨⟨⟨Z176,Z3991,Z176,Z176⟩,(R u82 Z902 82),(R u34 Z1918 34),Z2966⟩,⟨⟨Z392,(R (R Z4076 u96 96) u121 121),Z392,Z392⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3495⟩,⟨Z546,(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3761⟩,⟨Z720,Z1617,(R Z2643 u119 119),(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4016 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,Z950,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4120,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1177 u95 95) u119 119),Z2198,Z3579⟩,⟨Z588,(R (R Z1390 u95 95) u123 123),Z2345,Z3813⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),Z2699,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,(R u34 Z1802 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z308,Z4041,Z308,Z308⟩,(R u82 Z1000 82),(R u103 Z2047 103),Z3335⟩,⟨⟨Z491,Z4145,Z491,Z491⟩,Z1215,Z2235,Z3641⟩,⟨Z626,Z1424,(R (R Z2486 u111 111) u128 128),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3977,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z833 1) 18),Z1850,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u103 Z345 103),(R Z4061 u93 93),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u18 Z1081 18),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3452⟩,⟨⟨Z528,(R (R Z4166 u121 121) u126 126),Z528,Z528⟩,(R (R Z1286 u93 93) u121 121),Z2261,Z3724⟩,⟨(R (R Z670 u93 93) u109 109),Z1502,(R u55 Z2600 55),Z3899⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3998 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z909 82),(R u98 Z1936 98),Z2972⟩,⟨⟨Z399,(R Z4083 u109 109),Z399,Z399⟩,Z1126,(R u98 Z2154 98),Z3524⟩,⟨Z551,(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3765⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),Z2655,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,Z961,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4124 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3593⟩,⟨Z597,Z1394,Z2370,Z3820⟩,⟨Z780,Z1754,(R u125 (R u117 Z2735 117) 125),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3962,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z807,(R u34 Z1815 34),Z2859⟩,⟨⟨(R u103 Z330 103),Z4046,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1010 82),Z2054,Z3352⟩,⟨⟨(R Z509 u66 66),Z4149,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1229 u96 96),Z2241,Z3656⟩,⟨Z631,Z1436,(R u34 (R u18 Z2551 18) 34),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3981,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z859 65) 82),(R u103 Z1882 103),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z356,(R Z4065 u96 96),Z356,Z356⟩,(R u18 Z1088 18),Z2117,Z3462⟩,⟨Z532,(R u18 Z1302 18),Z2267,Z3738⟩,⟨Z694,Z1509,(R u55 Z2613 55),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4006,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z2990⟩,⟨⟨Z403,(R Z4097 u121 121),Z403,Z403⟩,Z1135,(R u98 Z2161 98),Z3557⟩,⟨Z557,(R (R Z1363 u31 31) u59 59),Z2332,Z3773⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2679,Z3923⟩⟩,⟨⟨⟨Z249,Z4026,Z249,Z249⟩,Z966,Z2028,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4129 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,(R (R Z2221 u111 111) u123 123),Z3614⟩,⟨Z610,Z1400,Z2446,Z3829⟩,⟨Z784,(R u103 Z1778 103),(R u117 Z2745 117),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3966 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,Z814,(R u98 Z1828 98),(R u55 Z2865 55)⟩,⟨⟨Z334,(R (R Z4050 u93 93) u96 96),Z334,Z334⟩,Z1023,Z2063,Z3417⟩,⟨⟨Z515,Z4154,Z515,Z515⟩,Z1242,Z2252,Z3670⟩,⟨Z637,(R Z1446 u96 96),(R u98 (R u82 Z2577 82) 98),Z3875⟩⟩,⟨⟨⟨Z158,(R Z3985 u93 93),Z158,Z158⟩,(R u18 Z890 18),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z380,(R Z4071 u96 96),Z380,Z380⟩,(R u82 Z1103 82),(R u34 Z2131 34),Z3488⟩,⟨Z542,(R u82 Z1316 82),Z2271,Z3756⟩,⟨Z704,Z1516,Z2630,Z3909⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4012 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,Z934,Z1955,Z3071⟩,⟨⟨(R u1 Z408 1),Z4115,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 Z1148 55),(R (R Z2191 u47 47) u59 59),Z3572⟩,⟨Z565,Z1370,Z2338,Z3794⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),Z2690,Z3929⟩⟩,⟨⟨⟨Z282,(R Z4031 u121 121),Z282,Z282⟩,(R u18 Z981 18),(R u103 Z2039 103),Z3318⟩,⟨⟨(R u65 Z452 65),Z4133,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1197,Z2226,Z3618⟩,⟨Z614,Z1406,(R (R Z2459 u47 47) u64 64),Z3837⟩,⟨Z788,(R u103 Z1789 103),Z2767,(R Z3946 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3954,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z793,Z1799,(R u117 Z2789 117)⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,(R u82 Z997 82),(R u103 Z2044 103),Z3327⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,Z1211,Z2231,Z3635⟩,⟨Z621,Z1415,(R Z2483 u111 111),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z827 u96 96),(R u98 Z1839 98),Z2898⟩,⟨⟨(R u103 Z342 103),(R Z4057 u93 93),(R u103 Z342 103),(R u103 Z342 103)⟩,(R Z1070 u93 93),Z2083,Z3439⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,Z1259,Z2257,Z3718⟩,⟨(R (R Z667 u93 93) u109 109),(R (R Z1473 u31 31) u61 61),(R u55 Z2595 55),Z3895⟩⟩,⟨⟨⟨Z184,Z3995,Z184,Z184⟩,(R u82 Z903 82),(R u34 Z1922 34),Z2968⟩,⟨⟨Z395,(R Z4077 u96 96),Z395,Z395⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3496⟩,⟨Z547,(R u82 Z1328 82),(R Z2298 u47 47),Z3762⟩,⟨Z721,Z1620,(R (R Z2645 u119 119) u123 123),Z3916⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4017,(R u65 Z231 65),(R u65 Z231 65)⟩,Z951,(R (R u103 Z2006 103) u111 111),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),(R Z4121 u121 121),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1178 u119 119),Z2200,Z3582⟩,⟨Z590,(R Z1391 u123 123),Z2351,Z3816⟩,⟨Z777,(R u98 Z1742 98),(R u125 (R u117 Z2731 117) 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,Z797,(R u34 Z1810 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R Z323 u39 39),Z4042,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1007 82),Z2051,Z3337⟩,⟨⟨Z492,Z4146,Z492,Z492⟩,Z1218,Z2236,Z3642⟩,⟨Z627,Z1428,Z2488,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u121 121),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z836 1) 18),Z1852,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u103 Z346 103),(R (R Z4062 u93 93) u121 121),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u18 Z1082 18),(R (R Z2112 u97 97) u109 109),Z3456⟩,⟨⟨Z529,(R Z4167 u126 126),Z529,Z529⟩,Z1288,Z2262,Z3733⟩,⟨Z671,Z1503,(R u55 Z2601 55),Z3900⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3999,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z910 82),(R u98 Z1937 98),Z2977⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,Z1129,(R u98 Z2157 98),Z3525⟩,⟨Z554,(R u82 Z1334 82),Z2329,Z3767⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2656,Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4023,(R u65 Z238 65),(R u65 Z238 65)⟩,Z962,Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4125 u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,(R Z2218 u111 111),Z3595⟩,⟨Z600,Z1395,(R (R Z2376 u109 109) u126 126),Z3821⟩,⟨Z781,Z1766,(R u117 Z2736 117),(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3963,Z88,Z88⟩,Z808,Z1824,(R u55 Z2860 55)⟩,⟨⟨Z331,(R Z4047 u121 121),Z331,Z331⟩,(R u82 Z1011 82),Z2055,Z3385⟩,⟨⟨(R Z510 u66 66),Z4150,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1230 u96 96),Z2242,Z3661⟩,⟨Z632,Z1440,(R u34 (R u18 Z2557 18) 34),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z862 65) 82),(R u117 (R u103 Z1894 103) 117),Z2922⟩,⟨⟨Z369,(R Z4068 u96 96),Z369,Z369⟩,(R u18 Z1089 18),(R u34 Z2119 34),Z3463⟩,⟨Z536,(R u18 Z1303 18),Z2268,Z3739⟩,⟨Z695,Z1510,(R Z2618 u59 59),Z3904⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4009,(R u1 Z206 1),(R u1 Z206 1)⟩,Z917,(R u98 Z1948 98),Z2991⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,(R u55 Z1136 55),(R u98 Z2163 98),Z3559⟩,⟨Z558,(R (R Z1364 u31 31) u59 59),Z2333,Z3774⟩,⟨Z755,(R u34 (R u1 Z1669 1) 34),Z2680,(R Z3924 u93 93)⟩⟩,⟨⟨⟨Z262,Z4027,Z262,Z262⟩,Z967,Z2029,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z4130 u109 109) u121 121),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1191,(R (R Z2222 u111 111) u123 123),Z3615⟩,⟨Z611,Z1401,Z2453,Z3830⟩,⟨Z785,(R u103 Z1779 103),(R u125 (R u117 Z2746 117) 125),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3967,(R u1 Z100 1),(R u1 Z100 1)⟩,Z816,(R u98 Z1829 98),(R u55 Z2866 55)⟩,⟨⟨(R u103 Z335 103),(R Z4051 u93 93),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1025,Z2064,Z3420⟩,⟨⟨Z517,(R Z4155 u121 121),Z517,Z517⟩,Z1248,Z2253,Z3690⟩,⟨Z638,Z1453,(R u98 (R u82 Z2583 82) 98),Z3876⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3986 u93 93),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z891 18),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z384,(R Z4072 u96 96),Z384,Z384⟩,(R u82 Z1108 82),(R u34 Z2132 34),Z3489⟩,⟨Z543,(R u82 Z1319 82),Z2273,Z3758⟩,⟨Z715,(R (R (R Z1548 u93 93) u96 96) u126 126),Z2636,Z3911⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4013,(R u1 Z213 1),(R u1 Z213 1)⟩,Z937,(R u103 Z1985 103),Z3087⟩,⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1156,(R (R Z2193 u47 47) u59 59),Z3574⟩,⟨Z569,Z1375,Z2339,Z3799⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),Z2691,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z287,Z4032,Z287,Z287⟩,(R u18 Z982 18),(R u103 Z2040 103),Z3319⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,Z1199,Z2227,Z3619⟩,⟨Z615,Z1407,(R (R Z2460 u47 47) u64 64),Z3840⟩,⟨Z789,(R u103 Z1790 103),Z2773,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,Z794,(R u34 Z1800 34),Z2795⟩,⟨⟨Z302,Z4039,Z302,Z302⟩,(R u82 Z998 82),(R u103 Z2045 103),Z3328⟩,⟨⟨Z488,(R Z4140 u126 126),Z488,Z488⟩,Z1212,Z2232,Z3637⟩,⟨Z622,Z1418,(R (R Z2484 u111 111) u128 128),Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z828 u96 96),(R u98 Z1840 98),Z2901⟩,⟨⟨Z343,(R Z4058 u93 93),Z343,Z343⟩,Z1076,Z2086,Z3445⟩,⟨⟨Z524,(R Z4164 u126 126),Z524,Z524⟩,Z1264,Z2258,Z3719⟩,⟨(R (R Z668 u93 93) u109 109),Z1500,Z2597,Z3896⟩⟩,⟨⟨⟨Z185,Z3996,Z185,Z185⟩,(R u82 Z906 82),(R u34 Z1924 34),Z2969⟩,⟨⟨Z397,(R (R Z4078 u96 96) u126 126),Z397,Z397⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3505⟩,⟨Z548,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3763⟩,⟨Z722,(R (R Z1628 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4018 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,Z952,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3117⟩,⟨⟨(R u1 Z423 1),Z4122,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1179 u95 95) u119 119),Z2205,Z3589⟩,⟨Z591,(R (R Z1392 u95 95) u123 123),Z2355,Z3817⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2732 117),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3960 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z804,(R u34 Z1811 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z328,Z4043,Z328,Z328⟩,(R u82 Z1008 82),Z2052,Z3339⟩,⟨⟨Z497,(R Z4147 u121 121),Z497,Z497⟩,Z1224,Z2239,Z3644⟩,⟨Z628,Z1429,(R Z2511 u53 53),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3979,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1875 u39 39) u53 53),(R Z2908 u119 119)⟩,⟨⟨Z347,(R Z4063 u93 93),Z347,Z347⟩,(R u18 Z1083 18),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3458⟩,⟨Z530,(R u18 Z1290 18),Z2265,Z3735⟩,⟨Z678,Z1504,(R u55 Z2606 55),Z3901⟩⟩,⟨⟨⟨Z194,Z4000,Z194,Z194⟩,(R u82 Z912 82),(R u98 Z1938 98),Z2978⟩,⟨⟨Z401,Z4091,Z401,Z401⟩,Z1130,(R u98 Z2158 98),Z3546⟩,⟨Z555,Z1341,Z2330,Z3769⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2670,Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4024 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z963,Z2025,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4126 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1184,(R (R Z2219 u111 111) u123 123),Z3596⟩,⟨Z606,Z1398,(R (R Z2380 u109 109) u126 126),Z3823⟩,⟨Z782,(R Z1769 u39 39),(R u125 (R u117 Z2743 117) 125),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3964,(R u1 Z89 1),(R u1 Z89 1)⟩,Z810,(R u98 Z1826 98),(R u55 Z2862 55)⟩,⟨⟨Z332,Z4048,Z332,Z332⟩,(R u82 Z1012 82),Z2056,Z3399⟩,⟨⟨Z512,(R Z4151 u126 126),Z512,Z512⟩,(R Z1234 u96 96),Z2243,Z3663⟩,⟨Z633,(R Z1441 u96 96),(R u34 (R u18 Z2560 18) 34),Z3873⟩⟩,⟨⟨⟨Z139,Z3983,Z139,Z139⟩,(R u82 (R u65 Z864 65) 82),Z1905,Z2932⟩,⟨⟨Z372,(R (R Z4069 u96 96) u109 109),Z372,Z372⟩,(R u18 Z1094 18),(R u34 Z2125 34),Z3465⟩,⟨Z539,(R u18 Z1305 18),Z2269,Z3741⟩,⟨Z701,Z1513,Z2623,Z3907⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4010,(R u1 Z207 1),(R u1 Z207 1)⟩,Z922,(R u98 Z1949 98),Z3007⟩,⟨⟨Z405,(R Z4101 u126 126),Z405,Z405⟩,(R u55 Z1139 55),Z2170,Z3560⟩,⟨Z559,(R (R Z1366 u31 31) u59 59),Z2335,Z3784⟩,⟨Z761,(R u34 Z1719 34),Z2681,(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z275,Z4028,Z275,Z275⟩,Z970,Z2031,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4131 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1192,Z2223,Z3616⟩,⟨Z612,Z1403,(R (R Z2456 u47 47) u64 64),Z3833⟩,⟨Z786,Z1780,(R (R u117 Z2749 117) u119 119),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3970,(R u1 Z102 1),(R u1 Z102 1)⟩,Z818,(R u98 Z1836 98),(R u55 Z2869 55)⟩,⟨⟨(R u103 Z336 103),(R Z4054 u93 93),(R u103 Z336 103),(R u103 Z336 103)⟩,(R Z1046 u53 53),Z2070,Z3424⟩,⟨⟨Z518,Z4156,Z518,Z518⟩,Z1251,Z2254,Z3691⟩,⟨Z639,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3878⟩⟩,⟨⟨⟨Z172,(R Z3987 u96 96),Z172,Z172⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1912 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z386,(R Z4073 u96 96),Z386,Z386⟩,(R u82 Z1113 82),(R u34 Z2134 34),Z3491⟩,⟨Z544,(R u82 Z1322 82),Z2275,Z3759⟩,⟨Z718,(R (R (R Z1549 u93 93) u96 96) u126 126),(R (R Z2641 u119 119) u123 123),Z3912⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4014,(R u65 Z221 65),(R u65 Z221 65)⟩,Z940,(R u103 Z1988 103),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4117,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1158,(R (R Z2195 u47 47) u59 59),Z3575⟩,⟨Z575,(R Z1388 u95 95),Z2341,Z3800⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1737 98),Z2696,Z3931⟩⟩,⟨⟨⟨Z288,(R Z4033 u126 126),Z288,Z288⟩,(R u18 Z983 18),(R u103 Z2041 103),Z3321⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,Z1200,Z2228,Z3620⟩,⟨Z616,Z1411,Z2474,Z3841⟩,⟨Z790,(R u103 Z1791 103),(R Z2776 u53 53),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
