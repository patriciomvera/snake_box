import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2241822 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136354072559706) (lf 155655) (lf 155655)) (lf 16308986035) (lf 122060556427474) (lf 3178789)) (node (lf 47830836387863) (lf 35738222026781) (lf 860261) (lf 3178857)) (node (lf 120409073868947) (lf 14564335817) (lf 16040943791) (lf 11678187544)) (node (lf 8265006124671624773776) (lf 7852466261) (lf 8389615707) (lf 16912859260))) (node (node (node (lf 84122371432583) (lf 136355146301546) (lf 84122371432583) (lf 84122371432583)) (lf 31339772796951) (lf 123709890977949) (lf 3522871)) (node (lf 100615985488007) (lf 16980123837) (lf 1908841) (lf 3424627)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 132506789224625) (lf 102265050841116)) (node (lf 3288670217) (lf 52232641470535) (lf 139104597410012) (lf 13087752250))) (node (node (lf 112159850864778) (lf 66524279136281) (lf 6376087583) (lf 3195205)) (node (lf 101715631349911) (lf 96718788228421268019740704) (lf 109412288176133265261609002) (lf 3441021)) (node (lf 1318945) (lf 14027399313) (lf 1099011914909499570) (lf 105563719991326)) (node (lf 4094009387) (lf 48934106505241) (lf 1949918) (lf 131954281152576))) (node (node (lf 5570453523) (lf 1531963) (lf 123709890896033) (lf 3359067)) (node (lf 32437673615371) (lf 1859779) (lf 132507057873101) (lf 102264245534736)) (node (lf 123705863954585) (lf 118211795902611) (lf 2039929) (lf 14630469667)) (node (lf 62125695639569) (lf 136903761928345) (lf 3449251) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 15705309290) (lf 1597575) (lf 1597575)) (lf 133603213598867) (lf 120960977617050) (lf 3309861)) (node (lf 47830836371463) (lf 35738221912093) (lf 57731273482311) (lf 3391851)) (node (lf 8043618172539944263818) (lf 15638012041) (lf 1974385) (lf 13087473688)) (node (lf 811043) (lf 14832804051) (lf 8255332411) (lf 13087719478))) (node (node (node (lf 1812062219) (lf 138554572243056) (lf 1812062219) (lf 1812062219)) (lf 11437260579116744491030) (lf 139103322218709) (lf 3440955)) (node (lf 7895918115861830975622) (lf 4362592311) (lf 66528037642281) (lf 3252619)) (node (lf 8117414157133615890572) (lf 1949904) (lf 1085498367650955440) (lf 119857237147676)) (node (lf 58827831877675) (lf 12617996333166656897046) (lf 1139544861982818492) (lf 12483076154))) (node (node (lf 44533509398541) (lf 66524279021593) (lf 1843423) (lf 3162439)) (node (lf 7969822190145161576596) (lf 106115557105825) (lf 131407411962027) (lf 3383707)) (node (lf 18144022437905) (lf 132506252353741) (lf 68727597867093) (lf 119857371365406)) (node (lf 7315365933) (lf 136903762043093) (lf 8658034801) (lf 14362001475))) (node (node (lf 12013723795) (lf 94905178124558541550665770) (lf 1013431976714698912) (lf 3539291)) (node (lf 50031738707979) (lf 1679561) (lf 138554371817676) (lf 117657408552976)) (node (lf 88521223381137) (lf 133605361377491) (lf 13872528070710125199448) (lf 12483674170)) (node (lf 132503030849681) (lf 9150593986187708924056) (lf 3383707) (lf 126458199326806)))) (node (node (node (node (lf 106662426919046) (lf 16913268860) (lf 106662426919046) (lf 106662426919046)) (lf 2007219) (lf 68725718605853) (lf 3162419)) (node (lf 87421443301511) (lf 11658900734477227884572) (lf 13208364209916567371846) (lf 3375473)) (node (lf 33537051025429) (lf 1679437) (lf 111225898279995991998988336) (lf 128653061865496)) (node (lf 127005875364007) (lf 16443449557) (lf 2072701) (lf 12214640694))) (node (node (lf 11476770955) (lf 100617327796375) (lf 139103322218653) (lf 3350935)) (node (lf 7896026205551422750854) (lf 4228309023) (lf 136904835915977) (lf 3449251)) (node (lf 86441664369572614550765582) (lf 1712209) (lf 64329148424243) (lf 131951865233436)) (node (lf 102816082649227) (lf 119311441748119) (lf 1007727) (lf 133053390143546))) (node (node (lf 936845489248239752) (lf 16711622839) (lf 14967070879) (lf 3244363)) (node (lf 17044376608779) (lf 106115490054304) (lf 129758144512170) (lf 3506559)) (node (lf 35736342732825) (lf 132506252353681) (lf 16712114419) (lf 128653464518686)) (node (lf 131403384971431) (lf 136903762043081) (lf 3187075) (lf 1835075))) (node (node (lf 14161436819) (lf 103916399648939) (lf 63229100089443) (lf 3162467)) (node (lf 102814874558611) (lf 56630687899719) (lf 7584211047) (lf 126453501706256)) (node (lf 123705863938193) (lf 8043744303020015894674) (lf 136905641238745) (lf 14362722390)) (node (lf 63225878470707) (lf 67626072694811) (lf 3375389) (lf 136353804124246)))) (node (node (node (node (lf 4764852231) (lf 133056342933606) (lf 4764852231) (lf 4764852231)) (lf 2007229) (lf 12839492372788570325020) (lf 3359031)) (node (lf 118209782161559) (lf 12685107357) (lf 130857454854370) (lf 3482023)) (node (lf 85837127663781805736280076) (lf 14832771277) (lf 132507192074449) (lf 138548666662936)) (node (lf 126455515504774) (lf 52232775721043) (lf 114852675792889672121417788) (lf 133053121708086))) (node (node (lf 24740957921293) (lf 100617260679318) (lf 8265136760400524181660) (lf 3473729)) (node (lf 48932092911641) (lf 96716463925156082222497824) (lf 136355549880520) (lf 3219847)) (node (lf 999887088878043286) (lf 16174948557) (lf 13651140116928103333938) (lf 10603487262)) (node (lf 128654538793098) (lf 122060220809366) (lf 909375) (lf 117660629778496))) (node (node (lf 3422724115) (lf 12953526425) (lf 123710025212113) (lf 3424599)) (node (lf 50029725442059) (lf 614467) (lf 68726792478765) (lf 86871082516496)) (node (lf 106113677910173) (lf 63227757764691) (lf 139104933028053) (lf 138549069316126)) (node (lf 130853629149350) (lf 136903762026649) (lf 3293443) (lf 15705071722))) (node (node (lf 1237015) (lf 103366643761306) (lf 128658297348290) (lf 3408231)) (node (lf 120407194820755) (lf 5973286983) (lf 1974511) (lf 136349106503696)) (node (lf 123708011454617) (lf 5973385299) (lf 1121530463204868280) (lf 15704899690)) (node (lf 12550856883) (lf 104576584825607806998102042) (lf 3440927) (lf 126458467762266))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816619585683) (lf 999920078253867162) (lf 3195173)) (node (lf 47830433718279) (lf 68723839311931) (lf 893029) (lf 3260777)) (node (lf 120409073868939) (lf 15638077641) (lf 1958119) (lf 100065759117336)) (node (lf 8265006124671624741008) (lf 7852499029) (lf 8389615675) (lf 102266795671606))) (node (node (node (lf 110511187435657) (lf 138554169589866) (lf 110511187435657) (lf 110511187435657)) (lf 11437260579666835947558) (lf 139103053766869) (lf 3211577)) (node (lf 118208171532423) (lf 139101174472861) (lf 66528037642343) (lf 3506547)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 1085498367919587536) (lf 105563585773596)) (node (lf 7046832169) (lf 52232641470487) (lf 139104597409980) (lf 117660227125306))) (node (node (lf 112160656171146) (lf 35737953443865) (lf 6376054815) (lf 3227973)) (node (lf 119307817394327) (lf 96718788228420168508112928) (lf 109412288176133265261412394) (lf 3473789)) (node (lf 18144022470681) (lf 16175079633) (lf 133605831098546) (lf 10603749406)) (node (lf 7315234859) (lf 66526426882073) (lf 8658067577) (lf 133053792796736))) (node (node (lf 10134659219) (lf 33539064487979) (lf 123709622460577) (lf 3391835)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 139104127639757) (lf 105562780467216)) (node (lf 106113677910161) (lf 133605361361107) (lf 66528306077785) (lf 1835043)) (node (lf 62126769446929) (lf 9150593986187843240136) (lf 3482023) (lf 119861129461846)))) (node (node (node (node (lf 1204363) (lf 16107962480) (lf 1204363) (lf 1204363)) (lf 1515699) (lf 122060489244826) (lf 3326245)) (node (lf 47832447049751) (lf 68723839311917) (lf 61029942616135) (lf 3441003)) (node (lf 8043618171440365453450) (lf 58829979623499) (lf 62129722695729) (lf 117657945423896)) (node (lf 1315106069726691362) (lf 16443416787) (lf 8255266907) (lf 117659958689846))) (node (node (node (lf 5033385995) (lf 136355683172466) (lf 5033385995) (lf 5033385995)) (lf 101717107957927) (lf 123709890928797) (lf 3506491)) (node (lf 7896026205551489900690) (lf 4362592287) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 1302559) (lf 15973728464) (lf 1085497268139327664) (lf 15033663516)) (node (lf 58827831861259) (lf 12617996333166656798742) (lf 1056891) (lf 126456320278586))) (node (node (lf 114910844559501) (lf 11511056563710617518104) (lf 15101321375) (lf 3211591)) (node (lf 7969822190145161560200) (lf 106115288670369) (lf 130857723322594) (lf 3408255)) (node (lf 35736342749209) (lf 123709085556881) (lf 13724936101522781798484) (lf 15033679902)) (node (lf 97318524510375) (lf 123709622509769) (lf 8658034753) (lf 14362894422))) (node (node (lf 14161207443) (lf 94905178124558541550665754) (lf 1013431976446263456) (lf 3244381)) (node (lf 87421711769739) (lf 1745097) (lf 138554573168844) (lf 119856431841296)) (node (lf 106113677893785) (lf 120410953375891) (lf 13872528070710125199416) (lf 12886327360)) (node (lf 132504104607889) (lf 1794139) (lf 3375385) (lf 128657222615126)))) (node (node (node (node (lf 1105927) (lf 15704342629) (lf 1105927) (lf 1105927)) (lf 1548473) (lf 68725718556701) (lf 3277107)) (node (lf 100615985504407) (lf 12953559227) (lf 13208364209916567371814) (lf 3408241)) (node (lf 51129237069845) (lf 6241755211) (lf 111225898279995991730552880) (lf 131951596797976)) (node (lf 127005338427527) (lf 14564368533) (lf 114852675792889672658419804) (lf 126456051843126))) (node (node (lf 11476885643) (lf 101167352135846) (lf 139103053717661) (lf 3375425)) (node (lf 1253401) (lf 1581121) (lf 136905372803273) (lf 3473785)) (node (lf 122606352326811) (lf 62127843418129) (lf 13651140117479000129618) (lf 133051376877596)) (node (lf 129205167055019) (lf 122060287959250) (lf 1007711) (lf 136351925076026))) (node (node (lf 936845490254913676) (lf 106115288719513) (lf 1827031) (lf 3342667)) (node (lf 32437673631771) (lf 106115489988768) (lf 130857656139946) (lf 3539327)) (node (lf 35736342732817) (lf 8855446076609772716176) (lf 139104664576213) (lf 131951999451166)) (node (lf 1071953480082866342) (lf 136903762043033) (lf 3195139) (lf 1835203))) (node (node (lf 7748434236364146507923) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3260771)) (node (lf 102814874558603) (lf 56630687883271) (lf 7449960551) (lf 128652524994576)) (node (lf 123708011454621) (lf 8929188018558074372242) (lf 136905574121688) (lf 14631157850)) (node (lf 63225610002451) (lf 104576584825608357357961290) (lf 3522845) (lf 138552827412566)))) (node (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 1098981675520901268) (lf 123709890978005) (lf 3408183)) (node (lf 100615985488019) (lf 16980091067) (lf 1071984270166999206) (lf 3539313)) (node (lf 103914654638235) (lf 15906513101) (lf 132507057856721) (lf 86871887822876)) (node (lf 126456052375686) (lf 48934106587159) (lf 139104664527069) (lf 136351656640566))) (node (node (lf 42333143965709) (lf 1515577) (lf 9298154428528259072156) (lf 3522881)) (node (lf 84628054252200188107210772) (lf 96718788228421268288241712) (lf 1925227) (lf 3375485)) (node (lf 122056529404058) (lf 14027432081) (lf 134156727894226) (lf 11678236702)) (node (lf 128655344099466) (lf 1777753) (lf 778303) (lf 119859653066816))) (node (node (lf 3422740499) (lf 16711688377) (lf 123710025212065) (lf 3473751)) (node (lf 50031738724379) (lf 680003) (lf 68727060930637) (lf 9663963152)) (node (lf 123705863954589) (lf 63228026216531) (lf 16980582645) (lf 1425443)) (node (lf 1450033) (lf 136904298930377) (lf 3326211) (lf 16107724912))) (node (node (lf 17044108140563) (lf 102816283967642) (lf 133056343859394) (lf 3424615)) (node (lf 102815008776331) (lf 7047028807) (lf 16175194287) (lf 138548129792016)) (node (lf 123708011454609) (lf 6241820755) (lf 136904768684216) (lf 16107552880)) (node (lf 12282388627) (lf 122610379350227) (lf 3473695) (lf 128657491050586))))) (node (node (node (node (node (lf 1138823) (lf 1835109) (lf 1138823) (lf 1138823)) (lf 133603213631667) (lf 999920078253867162) (lf 3227941)) (node (lf 47832447000599) (lf 68723570860077) (lf 958565) (lf 3309929)) (node (lf 8043492070650799079562) (lf 14027399305) (lf 16040911023) (lf 102264782405656)) (node (lf 352291) (lf 7852433429) (lf 8255332459) (lf 105565330604086))) (node (node (node (lf 109960827576454) (lf 133057014022256) (lf 109960827576454) (lf 109960827576454)) (lf 11437260579666835947542) (lf 139103053766861) (lf 3359035)) (node (lf 118209782210711) (lf 16980091037) (lf 62129454243881) (lf 3539315)) (node (lf 8117414157133615939732) (lf 15973728464) (lf 1085498367919587504) (lf 13087506460)) (node (lf 7046897705) (lf 47834326425623) (lf 139104597278908) (lf 119859250413626))) (node (node (lf 17043571204107) (lf 66524816023593) (lf 15101321435) (lf 3293509)) (node (lf 119309428007061) (lf 106115557171377) (lf 131407546245347) (lf 3539325)) (node (lf 18144022470673) (lf 15101206673) (lf 2007157) (lf 13087522846)) (node (lf 4094042157) (lf 66526426865689) (lf 8658067569) (lf 136352327729216))) (node (node (lf 10403094675) (lf 33539064487963) (lf 1013431976714764496) (lf 3440987)) (node (lf 50031738740763) (lf 1646787) (lf 139104396091597) (lf 9664225296)) (node (lf 123705863954577) (lf 120410819158163) (lf 66528306077753) (lf 15704342563)) (node (lf 106114751783057) (lf 8265118743802991411352) (lf 3514795) (lf 15034138710)))) (node (node (node (node (lf 1597579) (lf 16242180210) (lf 1597579) (lf 1597579)) (lf 1548467) (lf 1810525) (lf 3162411)) (node (lf 87421443301523) (lf 68723839311901) (lf 57731273252903) (lf 3457387)) (node (lf 8043618172539877081226) (lf 58829979607051) (lf 111225898279995991999184976) (lf 119856968712216)) (node (lf 1368103) (lf 14295916693) (lf 8255266875) (lf 119858981978166))) (node (node (node (lf 5033517067) (lf 138554706460786) (lf 5033517067) (lf 5033517067)) (lf 101717107957911) (lf 139103322218701) (lf 3522875)) (node (lf 7896026202252887867526) (lf 4228341815) (lf 136905372803303) (lf 3408249)) (node (lf 86441664369572614550798358) (lf 15973728464) (lf 1990771) (lf 126454307012636)) (node (lf 10994520700901422022666) (lf 12617996332616565440534) (lf 1056863) (lf 128655343566906))) (node (node (lf 114910844559497) (lf 12953526455) (lf 14967070935) (lf 3293511)) (node (lf 1269787) (lf 869298094524989600) (lf 1071986469458690218) (lf 3441023)) (node (lf 35736342749201) (lf 132506252353737) (lf 139104933028083) (lf 10604027934)) (node (lf 131403519221931) (lf 136904298930391) (lf 8657969217) (lf 14630469699))) (node (node (lf 12013756563) (lf 94905178124558541550600218) (lf 1013430876934635680) (lf 3318163)) (node (lf 102815008792731) (lf 1745101) (lf 1957999) (lf 15033565200)) (node (lf 123705863938201) (lf 133605361344659) (lf 13872528070710125068344) (lf 1425475)) (node (lf 131954281685136) (lf 52233044189259) (lf 3490073) (lf 131955757547606)))) (node (node (node (node (lf 1006706695) (lf 128658296356966) (lf 1006706695) (lf 1006706695)) (lf 2007225) (lf 68725718491165) (lf 3309875)) (node (lf 118208171548823) (lf 106115557187741) (lf 13208364209366475784230) (lf 3441009)) (node (lf 85835946946058649289785356) (lf 6241787981) (lf 111225898279994892218925104) (lf 133051108442136)) (node (lf 127005875298439) (lf 16443482325) (lf 114852675792889672658419772) (lf 128655075131446))) (node (node (lf 93468824273035) (lf 101167352135830) (lf 139103053652125) (lf 3408193)) (node (lf 31337759301653) (lf 35738222010401) (lf 131957033582792) (lf 3539321)) (node (lf 122606352326807) (lf 62127843385361) (lf 13651140117479000129586) (lf 136349911810076)) (node (lf 129204361715851) (lf 999917878962176150) (lf 1007679) (lf 138550948364346))) (node (node (lf 936845490254913672) (lf 136902151184567) (lf 14967038111) (lf 3359063)) (node (lf 50029859676187) (lf 106115221553312) (lf 1941613) (lf 83572547584016)) (node (lf 35736342700049) (lf 1728595) (lf 16980549875) (lf 133051511095326)) (node (lf 130853696299178) (lf 136904298930389) (lf 3260675) (lf 15436636262))) (node (node (lf 10537312403) (lf 103366643826858) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 120409073885339) (lf 12027664485213765386246) (lf 16175194347) (lf 131951059927056)) (node (lf 106113677861009) (lf 8929206032956583854226) (lf 136905574121656) (lf 1835182)) (node (lf 11289668611578869858322) (lf 104576584825608357357961242) (lf 3359007) (lf 15034171482)))) (node (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 1499191) (lf 123709890977997) (lf 3424567)) (node (lf 118208171532435) (lf 139100906021021) (lf 130857454854310) (lf 3359091)) (node (lf 121506840682651) (lf 14027432077) (lf 132507057856689) (lf 11678220316)) (node (lf 3288670247) (lf 52232775721031) (lf 139104664395965) (lf 138550679928886))) (node (node (lf 86321394720907) (lf 35737953558553) (lf 1826911) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 96718788228421268288241696) (lf 61030076604459) (lf 3391869)) (node (lf 122056529404054) (lf 15101206729) (lf 134156727894194) (lf 100066161770526)) (node (lf 1053944579064422538) (lf 48934106603545) (lf 14093889000143992897598) (lf 15033958464))) (node (node (lf 3422773267) (lf 16711622809) (lf 123710025179297) (lf 3490135)) (node (lf 32437673615379) (lf 811075) (lf 68727060930605) (lf 11678122000)) (node (lf 88521357598865) (lf 120410953392339) (lf 16712114389) (lf 12214255651)) (node (lf 62126769446957) (lf 123709622395033) (lf 3350935) (lf 16241942642))) (node (node (lf 47830433718291) (lf 1548349) (lf 133056612294850) (lf 3457383)) (node (lf 120407194820747) (lf 5973352521) (lf 16040943847) (lf 85772107743256)) (node (lf 7084274890716363292816) (lf 5704933397) (lf 8389615731) (lf 16241770610)) (node (lf 16308953267) (lf 121510733439131) (lf 3490079) (lf 131956025983066))))) (node (node (node (node (node (lf 1204359) (lf 15436873830) (lf 1204359) (lf 1204359)) (lf 133602945163411) (lf 122060556427418) (lf 3260709)) (node (lf 47830836371475) (lf 68723570860061) (lf 1892455) (lf 3359083)) (node (lf 8043618172539944263826) (lf 15638143177) (lf 1958063) (lf 105563317338136)) (node (lf 417827) (lf 14564368595) (lf 8255332443) (lf 12214362166))) (node (node (node (lf 109961364447366) (lf 136355548954736) (lf 109961364447366) (lf 109961364447366)) (lf 11437260579666835849238) (lf 139103053766813) (lf 3391803)) (node (lf 118209782145159) (lf 4362592315) (lf 66528037642313) (lf 3342709)) (node (lf 8117414155484147122316) (lf 1818832) (lf 1085498367919390896) (lf 117658213859356)) (node (lf 1400875) (lf 12617996333166656897094) (lf 139104060407996) (lf 15033909306))) (node (node (lf 1187857) (lf 66524816023577) (lf 15101321431) (lf 3342661)) (node (lf 6789122479188201341064) (lf 106115557171361) (lf 130307900334251) (lf 3359103)) (node (lf 35736342749213) (lf 16174948497) (lf 68727597867123) (lf 117658348077086)) (node (lf 7315267629) (lf 123709622509781) (lf 8658067521) (lf 138551351017536))) (node (node (lf 10403111059) (lf 67624059232307) (lf 1013431976714764448) (lf 3490139)) (node (lf 50031738707987) (lf 1679555) (lf 131957302051020) (lf 13087408144)) (node (lf 123708011454623) (lf 133604958691475) (lf 66528305946681) (lf 12215238710)) (node (lf 132504104607919) (lf 9150562459341049888920) (lf 3547567) (lf 14362124374)))) (node (node (node (node (lf 1597587) (lf 16644833400) (lf 1597587) (lf 1597587)) (lf 1466517) (lf 68725718605901) (lf 3326251)) (node (lf 100615582834835) (lf 68723570745373) (lf 61029808365639) (lf 3285391)) (node (lf 1286173) (lf 12175328511995280900106) (lf 111225898279995991999184944) (lf 15033630744)) (node (lf 100617059360903) (lf 14832836821) (lf 8255135803) (lf 15033876534))) (node (node (node (lf 10403029131) (lf 138555109113976) (lf 10403029131) (lf 10403029131)) (lf 101717107859607) (lf 123709890863261) (lf 3277117)) (node (lf 7896026205551489900678) (lf 4228341791) (lf 132506789404873) (lf 3424633)) (node (lf 86441664369572614550798350) (lf 1949918) (lf 67627817787443) (lf 128653330300956)) (node (lf 10994736873683535806474) (lf 122610110882003) (lf 1056831) (lf 131953878499386))) (node (node (lf 114910844690577) (lf 12416639129) (lf 1827035) (lf 3162443)) (node (lf 17044376608787) (lf 106115490054320) (lf 130857723322538) (lf 3473791)) (node (lf 18143888220177) (lf 123709085524113) (lf 136905641320661) (lf 126454441230366)) (node (lf 131403519221927) (lf 123709622509721) (lf 3162371) (lf 14631329882))) (node (node (lf 14161240211) (lf 94905178124557991190806554) (lf 1859683) (lf 3514795)) (node (lf 120407194837147) (lf 116561924391106) (lf 7584211051) (lf 9664503824)) (node (lf 106113677893777) (lf 8929206034056162730178) (lf 13872528070709319761976) (lf 1597614)) (node (lf 1466419) (lf 51133398212635) (lf 3522841) (lf 133055269191766)))) (node (node (node (node (lf 2617368583) (lf 131956831289446) (lf 2617368583) (lf 2617368583)) (lf 1548437) (lf 12839352759550854397980) (lf 3326259)) (node (lf 100615582834823) (lf 139101174472891) (lf 128108608643239) (lf 3457393)) (node (lf 85837127663781805736280084) (lf 7315628109) (lf 132507192107217) (lf 136349643374616)) (node (lf 100067236438150) (lf 1761367) (lf 114852675792889672658288700) (lf 131953610063926))) (node (node (lf 15944059559947) (lf 101167352037526) (lf 9298167940976811344076) (lf 3440961)) (node (lf 31338296188951) (lf 35738221944865) (lf 136355080093896) (lf 3187075)) (node (lf 122606218076311) (lf 15101206733) (lf 13651140117478999998514) (lf 138548935098396)) (node (lf 129205167022219) (lf 122060287959190) (lf 909407) (lf 13087801408))) (node (node (lf 1812111379) (lf 136901614297241) (lf 1826975) (lf 3408215)) (node (lf 32437539397643) (lf 581699) (lf 68727060930667) (lf 85771570872336)) (node (lf 88521357631633) (lf 50033618231379) (lf 16443662549) (lf 136350046027806)) (node (lf 130853696299174) (lf 123709622493337) (lf 3285391) (lf 15704342595))) (node (node (lf 10537345173) (lf 103366643826842) (lf 133606435250403) (lf 3359079)) (node (lf 102815008776339) (lf 12027736542807803314182) (lf 16175194343) (lf 133050571571216)) (node (lf 123705863905425) (lf 8929206034056095482002) (lf 136905573990584) (lf 15436464230)) (node (lf 11289920815357025861650) (lf 104576584825608357357895706) (lf 3408159) (lf 14630559834)))) (node (node (node (node (lf 91269532549255) (lf 133056611369066) (lf 91269532549255) (lf 91269532549255)) (lf 31339772796967) (lf 139103322218715) (lf 3506487)) (node (lf 118209782145171) (lf 12953559197) (lf 130857387704486) (lf 3391859)) (node (lf 103914654638221) (lf 15906611405) (lf 132507057660081) (lf 100066027552796)) (node (lf 3825606697) (lf 52232775720983) (lf 139104127525053) (lf 105565599039546))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 6376087639) (lf 3178821)) (node (lf 88520954929301) (lf 96718788228421268288176160) (lf 109412288176133265261609034) (lf 3416479)) (node (lf 122056462254230) (lf 16174948553) (lf 134156727763122) (lf 102265185058846)) (node (lf 3288703019) (lf 66526426882121) (lf 1958111) (lf 128655746220096))) (node (node (lf 5570256915) (lf 136902151184537) (lf 123709890961617) (lf 3539287)) (node (lf 50029859659795) (lf 1728707) (lf 139104396091627) (lf 100065222246416)) (node (lf 106113677910169) (lf 133605092925651) (lf 16980549845) (lf 12482723875)) (node (lf 62126769446953) (lf 136904298930329) (lf 3416479) (lf 16644595832))) (node (node (lf 30238650343447) (lf 35738222026797) (lf 827491) (lf 3506535)) (node (lf 120409073901723) (lf 7047159881) (lf 1958123) (lf 86871619387416)) (node (lf 8264866511433774596240) (lf 6241853525) (lf 8389615723) (lf 16644423800)) (node (lf 12550824083) (lf 122610245066907) (lf 3522847) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1daa418c3690765 0x20d636e883383c6 0xcaa41bc30105dd 0x20d428948398662) (w 0x1ddc278877a9077 0x19de3648676907b 0x18cc2fac6c90be9 0x203a420c12d107f)) (q (w 0x18ca421c8070946 0x179c31d48458d92 0x211e06682768c77 0x18dc424c6b10d5d) (w 0x1abc35886949097 0x213e0f182c0909b 0x1262428c0e50f4d 0xaa43b3485388ee))) (q (q (w 0x215e251856890ab 0x21662f486c70b79 0x1b1a42dc6c90d55 0x19dc355485d8d92) (w 0x13c425188570922 0x1896364862490bf 0x125624a85e30cf9 0x1aaa33ec3030659)) (q (w 0x21862de885d90ba 0x132a42dc85b0c31 0xda4200486385c2 0x1b1c364869090cb) (w 0xcec1a082ee90cf 0xd062f385fe8677 0x8da434c1b303b1 0x16f2435c097031e)))) (q (q (q (w 0x179c36946d18da2 0x8d22ffc5ff0b7a 0x24409e486d80f2 0x1e14158874090df) (w 0x162c2c687a490e3 0xa9c154878290e7 0x13bc279881690eb 0x20ee251883a902f)) (q (w 0x1da243bc14d0dd9 0x8240084879854e 0x21f61a2832c90f7 0x184243fc1650279) (w 0x29409f46118d6e 0x220e11f82229103 0xeda442c2830575 0x213428748878602))) (q (q (w 0x170c26b84a30ade 0x9f4423488989e6 0x189631286329117 0x223622581670279) (w 0x101a447c4df0a45 0x1aa43214891888a 0x105e20b82e30cd6 0x11aa449c54d0a7d)) (q (w 0x1f2c008489587ba 0x22662f486ba912f 0x11aa44dc2a7057d 0x178430e489d869a) (w 0x1af435f86348c3b 0x1d22450c2bf113f 0xab439f48a3887e 0x3c40798010914b))))) (q (q (q (q (w 0x22a63648660914f 0x22ae3d285810f69 0x17dc313c6bf0c4d 0x22be2e38810915b) (w 0x1aea458c7cf0021 0x1f8400848b39152 0x22de3db8010916b 0x4245cc7d30021)) (q (w 0xcf417748bb8f42 0x11ac2168429117b 0x107445e48bf88ce 0x1b3636685bc9183) (w 0x10b4461c33708d1 0x22fc1ee83d705de 0x10a417748c58892 0x109420348c7885a))) (q (q (w 0x232e20f88909193 0x41e084800b020d 0xbba084c5070ed5 0x110c3f948cd866e) (w 0x10fc3c648cf8eb2 0xb7c20048d18f16 0x1866364861891a7 0x15b246ac85b044d)) (q (w 0x186431948d79096 0x187a46dc22711b3 0x17f411388dd8bca 0x1966358865891bf) (w 0x238e1d588e18bf2 0x1aac472c6c90ca9 0x23a630e85f891cf 0x23ae15382af0e81)))) (q (q (q (w 0x31a476c7890021 0xbba063c2530126 0x1afc35e4425884a 0x17962f285fc91df) (w 0x203a2fec8450ca9 0x19563c787bd047e 0x4ea478c2930f05 0x23143ce48f381f6)) (q (w 0x15f42cb48f58f12 0x7dc2eb861291ef 0x18fc17145d78c0e 0x62c2ee860a91f3) (w 0x182e17186470bbb 0x1cf247dc1b103b1 0x23409c48fd8552 0x24062a6857691ff))) (q (q (w 0x15da481c4470b81 0xcc13a49058aa2 0x6c445c490784ee 0xdac1da49098eea) (w 0x3ec07b88b0876b 0xb7c1dc490b81fe 0x243e0d984ce921b 0xb3a488c5070b81)) (q (w 0x189c30d491383ce 0x245e2a6853c922b 0x231a48cc4490b81 0x1afc331491b869a) (w 0x1d4a32bc657123b 0x1d5a48dc7591236 0x20a248fc7410b96 0x15342b949218686)))))) (q (q (q (q (q (w 0x17242e687c49247 0x249e2e1880e924b 0x203a494c5c9101d 0x15da495c7bd0b96) (w 0xcdc195492d8432 0x1cec2218770925f 0x24ce10682329263 0x21cc3d6858f0ff5)) (q (w 0x24d610b80ca90e7 0x1da249bc1070069 0x24ca49cc73b055e 0x85c06349338322) (w 0x31e129817905a2 0x1f8a129c8a30e8d 0x94e12984430882 0x228e0c885050939))) (q (q (w 0x24ee3a284430f95 0xcb249ec19103b1 0xa0439b493f8a0e 0x211436349418506) (w 0xa34422c5bd057e 0xa343c049438afa 0xaac3b549458e3a 0xb8424f49478e76)) (q (w 0x1d5c22088009293 0x1d5c22187f09297 0x23ee2df88fa929b 0x424a7c76f0021) (w 0x11c43a84951921a 0x11c440449538eaa 0x1cac06a87f492ab 0x25660d881d492af)))) (q (q (q (w 0x149c2928303096d 0x13cc278881c92b7 0x2576494880a903b 0xa4c4afc1f904e9) (w 0x23c101823492c3 0xc04183852892c7 0x259e2f1869692cb 0x25a63bd84ef0ef1)) (q (w 0x1cac40884110fe9 0x25b618d84ea92d7 0x25be17582ed06a5 0x1aac343c6c90d0d) (w 0x25ce426856e92e3 0x1a72350c6b10d41 0x227c15e49758d92 0x25e64ba869092ef))) (q (q (w 0x15ba44cc8990d39 0x1784360497b8d56 0x13a22f0c6af0b2e 0x25f629485250672) (w 0x25fe105821304ed 0x164c4c0c8ef0d59 0x3fc09d49838ad6 0xaf4312826a930b)) (q (w 0x262635b85ce930f 0x262e0c580030c02 0x1a7a4c6c5470ead 0xe7c112498f8d7e) (w 0x177c355861b0ada 0x16b434e869f0bd2 0x216c2b645df8b76 0x14dc1d18399044a))))) (q (q (q (q (w 0x16ec2d985ad0bbe 0x1a7c35f86788747 0x19e64c687588bbf 0x173e2e885cf0005) (w 0x14a22e8c8ef0d25 0x151c29b469383ce 0x9a448a82288d3f 0x216c2b7491583e2)) (q (w 0x8fc38b485b844e 0x1894136498d847a 0x264607f84048c4b 0x18b24c9c33f05dd) (w 0x9042b645e78bce 0x26561aa84008c5b 0x15ba4cbc5470745 0x178c31c49998946))) (q (q (w 0x266e0d381d88bc7 0xa044c3499d831a 0x261e2dd85b30b5a 0x1a5a4cfc1b303a9) (w 0x1a5e16085e38bc6 0x16924d0c1f10f4d 0x26962a289a384fa 0x261a4d3c4df0b41)) (q (w 0x108c212498783e2 0xaf446c82248847 0x26a60f38752884b 0x1a324d5c1010809) (w 0x8642d0468d8d32 0x7c413546998b4e 0x1a2635f8688935b 0xdca4d7c3630801)))) (q (q (q (w 0x1adc32749b18716 0x26ce0b381388c9f 0x1192460c41b1181 0x76c0eb49b58686) (w 0x126e250849a936f 0x213e2dd85ad109d 0x1dea4dcc2970b49 0x16b44cc49bb906a)) (q (w 0x26fe26b8598937b 0x10f44e0c4ff065d 0x10f4084832e9387 0x1f1612087c4938b) (w 0x14424e3c3cb076d 0x1ac433d49c989ae 0x272e281832e8cf7 0x23324e6c5030649))) (q (q (w 0x273e3db88cd867a 0x1c8a4e8c41d05dd 0x23542b549d3850e 0x27561c782ee91ab) (w 0xbba4ebc4b70a45 0xf2c17749d98722 0xf6c17749db878e 0x17a434e853293bb)) (q (w 0x277e4ed83b68d3b 0x15ea4f0c38905dd 0x27424f1c573042a 0xf0c2b649d18836) (w 0x219621e886493cb 0x7624f3c4b50ae5 0x10f419749e9836a 0x107445e832693d7))))))) (q (q (q (q (q (q (w 0x1dba45ec43d0802 0x27b621e832f0a0e 0x22f44f7c41b0801 0xc9a45ec43d13da) (w 0xd0c19249f1868a 0x225a4fac4f913e7 0x8e24fbc8b1087e 0x1c2400849f98332)) (q (w 0x274283894e8e13 0xcf419b89e093f7 0x27861d8832708ce 0xf1c4fec8cd064d) (w 0x3421e89e10766 0xb5410982d293c3 0x17a435d859893ff 0xc4c4863e8bd3))) (q (q (w 0x140423c463f85c6 0xa5421d49898a0a 0x27844fd4a01852e 0xbba4f0c88d02ce) (w 0x11bc29e434d869a 0x280e102823893f7 0x27864f080a31119 0x2816235831908cd)) (q (w 0xe44503c4e70b41 0x141c3b84a0985de 0x141c3b949e193c2 0x119a4f0c9e1087e) (w 0x169a505c4690602 0xe442d04a0d84fa 0x28461c38400941f 0x2332509c3fd1179)))) (q (q (q (w 0x11a423388bd070e 0x10f409d8a1311a6 0x26ea45ec9e102ce 0x10fc3fc49e189f2) (w 0x10fc3b94a138fd2 0x10fc3864a158ee2 0x10442cc4a178e16 0x28662d985ad09ae)) (q (w 0x286e3f6843f0ff9 0x81413b82130469 0x287e1ca853a943b 0xc92510c363080a) (w 0x28964668a2389fe 0xb02513c41f0b49 0x1e0246cc22511b2 0x175c0c54a298b4a))) (q (q (w 0x23841d4452f8a5e 0x4b22ebc5b3025a 0x150a515c4430102 0x7ec11a4a2d840a) (w 0x28c635f85f6945f 0x28ce0bd834b08d1 0x21762de885d0ad9 0x24743654a358a8e)) (q (w 0x28e623b853a946f 0xaf251dc2130aed 0xaf251ec5c7051a 0x198246bc5cb11ae) (w 0x135c25f45e98bd2 0x27d2330c57f09de 0xabc0964a3f8892 0x28c43314a4181ca))))) (q (q (q (q (w 0xf741eb82ee8cc7 0x76c25085289463 0x290e12382c10ade 0xd324eec3d513b9) (w 0x86413a434d8692 0x34c0964a458422 0x51437e4a47855e 0x114c1dc4a498daa)) (q (w 0x5760ae813c9497 0x4ea526c2050a79 0x237432e4a4f81da 0x892528c22511bb) (w 0x82c2bb4a5391d2 0x238e471812c94ab 0xb4252bc03d0069 0x1b2c2de4a598546))) (q (q (w 0x2976224877494b7 0x1b2a52fc1fd0a7d 0x1af62de86bd0d7e 0x191c17146bf8b26) (w 0x1b2e35d85948c8f 0x2312530c2b10ecd 0x146c2b94a6382f2 0xf5451f89e694cb)) (q (w 0x1976337865c94cf 0x9bc534c5e70da5 0x5844a34a6b8b7a 0x215c426850c94db) (w 0x1ddc3bd883d0946 0x188631e8620909b 0x29be2de82250da6 0x1daa538c4ed065d)))) (q (q (q (w 0x5e41684a7390aa 0x1abc358866494eb 0x1ac61dd83b28d5f 0xca253bc4c50655) (w 0xf3423243298b7e 0x21e40b3876a94f3 0x218442b4a7b9272 0x29f6227840090c3)) (q (w 0x170253fc38b13cd 0x22c0964a8189ea 0x1da407f873a9507 0xbbc4ee8a7e950b) (w 0x1dac0b3873a94ff 0x219c2de4a878562 0x251c14b893890cf 0x2a2e32c83a89513))) (q (q (w 0x8d2546c25b0aed 0x7f429e4a8f80d6 0x28ec2d24a918aa2 0x190e32182e29527) (w 0x2a5628685d10b25 0x15ca54bc4b90931 0x13f42e04a99895a 0x2a764a282bc9537)) (q (w 0xee254fc54d0b41 0xac45424aa1814a 0x10742004a85855a 0x297e2a88a5e9547) (w 0x1c02322c64505c5 0x8442a14aa5848e 0x59c5024aa78a76 0x2aa610685a2940b)))))) (q (q (q (q (q (w 0x102a333c66f0ccd 0x29a42de4aab8206 0x2ab6045822494d3 0x1ddc3bd883d10c1) (w 0x5e4348883a90c3 0xf0c36387010d92 0x1dec3bb88610b7a 0x100450a46c7907a)) (q (w 0x21860bc8a6c8d93 0x9aa536c2ad0ed1 0x29442a4a6994d2 0x298439d4aaf928e) (w 0x2ac621485a094c3 0x1e043ba8ab38aa6 0x16843c04ab58b86 0x2ae613e82ce956f))) (q (q (w 0x28de2de8a3707e9 0x168255dc29504ed 0x11244da4abd918e 0x11dc27e84ca936b) (w 0x2b060bd8946957f 0x2b0e11a801d0465 0x15da562c4570b81 0x13fc48c4ac784aa)) (q (w 0xcc41a2883a9593 0x11ee170847a9597 0xdd21b8c2df06e1 0xb7c1b7437585be) (w 0xdce16f837286df 0x23221bbc2df06ed 0x115c49f48c9889e 0x2b3622989cc927f)))) (q (q (q (w 0x26c24ddc2b31375 0x115c48849b185be 0x28162258a04959f 0x29e2557c2b3155d) (w 0x6140d74a79888e 0x215e2e48856835f 0x152a255c4810955 0xb64187454b890a)) (q (w 0x7de0c381f685b3 0x6b20fac18703e9 0xb5c17b41ad830a 0xbd616b82f485ef) (w 0x11ca187c18908e9 0x141c4ac41898312 0x11d622389c688e7 0x27c24acc4411481))) (q (q (w 0x115c09e49c78892 0x27ce22489f293e3 0x217a442c2a71109 0xaa4441485f8b92) (w 0x22fe22488be9107 0x2a0a48dc7451235 0xb144994a418562 0x1216242852e858b)) (q (w 0xc92297c4f11075 0x171c4a1483b8892 0x17662ec80029267 0xa2edc5db0005) (w 0x175400145d38ba6 0x1756300818a8007 0x62a300c6030315 0x181c0c546038c0a))))) (q (q (q (q (w 0x62e304818a8c0b 0x16f2171c64105c5 0x1b3c2de46078da6 0x17b633785ec8b7b) (w 0x17ca2f7c63d0bdd 0x1adc33845f38c7a 0x18f635b86488c13 0x174a306c6b70c19)) (q (w 0x1ae430045d38d72 0xb8e35c82e28c03 0x190a301c6a90c05 0x1a3c33946418d52) (w 0x192634786828c87 0x1812001c68f0005 0x19b432646058d1e 0x176633685d88c9b))) (q (q (w 0x183a322c66d0c89 0x18c430b460f8c62 0x176e31885da8c2f 0x622187c2dd061d) (w 0x11fc187418985ba 0x62623f818885bb 0x42187c2e108f1 0x14044f4447f85c2)) (q (w 0x19b63a280108c63 0x42337c7d50021 0x1f6c00846718fba 0x1a0e39280108ce7) (w 0x42347c7df0021 0x1b9c00846a98fb2 0x1ae62e388848d6f 0x1212367c4431481)))) (q (q (q (w 0x17242974485830e 0x1b4e22383b88a5f 0x1b9e3b38855150d 0x1b1c1e188610e01) (w 0x1dec26b8345109a 0x1b1e2e183310ef2 0x1c96373820514f5 0x1dc450a84f90d8d)) (q (w 0xecc3bc87730b16 0x119423387810efe 0xe442a9854f072a 0x1dbc23c853b0a8a) (w 0x2af43c0454f9592 0x128c28684d509ae 0x2b243bc84f30ede 0x13e43bd8a7f0efe))) (q (q (w 0x162c27985bd12ce 0xbbc1c58ac90ef2 0x1dea3efc7770ede 0x145e55a85c90a2e) (w 0x1dfc53f85190ae5 0xcc439287df0a2e 0x285423284670a7a 0xe241af83870716)) (q (w 0xbbc56484790a9e 0x145e2e087730ede 0x146620881730e39 0xbbc28b836313dd) (w 0xcdc19345178ede 0x1c9614082bc8a9f 0x145a3efc463064d 0x91c51e45178a9e)))))))) (q (q (q (q (q (q (q (w 0x215627c85c08a9f 0x182a442c4f90655 0x260442b494385fa 0x290601981b89303) (w 0x2a0e003806b13f1 0x1852543c5e30a21 0x3fc20346158bb2 0x15b447383a8956b)) (q (w 0x2b460668406957b 0x26e43c04ad39456 0x2b5e06a86ce95ab 0x150a50fc389143d) (w 0x145a56cc53d0716 0xecc3b845178892 0x2b060b28ac095b7 0x20ca56ec4e90a45))) (q (q (w 0x1aec28885930a32 0x272c28b45198d22 0x20ce2738ab08a2f 0xcc41a288350a21) (w 0x2b7e14585dc9563 0x11fa075c0eb0275 0xeca570c0a10136 0x112428b4ae386be)) (q (w 0x2b9603883708a2f 0x11a22edc5db0ce9 0x10bc1a58ae782e2 0x2a1e54382be95d3) (w 0xb42575c5d10b29 0xd5429f4aed84b2 0x12840c6849c95df 0x1c7406a8a2a95e3)))) (q (q (q (w 0x5040bc81730e02 0x27ee0f789fa95e7 0x2bd6103809b0469 0x2a2e2fc83c31515) (w 0x211255cc23b1571 0x17fa422c9691376 0x17fe0408a2b0bae 0x135c29988990b25)) (q (w 0x1de257bc54708e2 0x161c1ad8af71382 0x4b257cc77b0eee 0x2b6a57dc6d10bca) (w 0xe241c7840d15f2 0x106c3b984290f02 0x145c3be876f05de 0x11663bf834308b2))) (q (q (w 0xf0c1fa86af10ad 0x35456d858706b6 0x59c0bc873b0e02 0x1c741c4838f081a) (w 0x151c20d87730856 0x10a43c085170efa 0x1dec3bb876f05de 0x2184552856a8d5f)) (q (w 0x1aec36088591092 0x1abc3b589450b2e 0x10ac1c7840d08d6 0x151c20d87730b0e) (w 0x10a43c085170efa 0x128c41e876f05de 0x1abe22487770ef6 0x1ad43b5863b1539))))) (q (q (q (q (w 0x11ac2b5814102ce 0x29438087670482 0x1104369873b012a 0x1abc21e85bb142a) (w 0x1dcc1c4842b071e 0x145c3be85470836 0x1dbc17784290f02 0x2563bb877b0946)) (q (w 0xfd2357c63b0579 0x3542c9883d9166 0x1dc439d84d506b6 0x16fc223844b13ae) (w 0x1df43bf85470b0e 0x195c1d449458a2e 0xf0c040865787ea 0x215254ec58706b6))) (q (q (w 0x1e04215871d128a 0x103420d87730852 0x1dbc177877f012a 0x227c51e494588b2) (w 0x1dac26a82470b26 0x5840b389d70e02 0x11ac39d814109f2 0x251421e85bb0882)) (q (w 0xe3c2068459012a 0x1dcc2c3842b0e3a 0x1df43bf85470836 0xbbc21487810a2e) (w 0x11244e540958ede 0x2af204ac09508b3 0xe3c4f3489f810a 0x2543b782ef072a)))) (q (q (q (w 0x29c442c409588b2 0x28fc04a49458c66 0x1b1431d82c2812b 0xea42fe82c093af) (w 0x1cec1e182470102 0x20d43b589470e02 0x5c40b9816d02b6 0x112423345fd8282)) (q (w 0x11bc26a84ca947b 0xa34450859694e3 0x2a962c385470822 0x1c0255ec4eb0995) (w 0x1b140bb863b0a9e 0xa345528597106a 0x151c3b585870822 0x25451e454f8282))) (q (q (w 0x76c11d82ce954b 0x1e04289856f1512 0x239420889670d56 0x3541d48a9d0cb6) (w 0xf0c0b3873b0102 0x17f438e88610e02 0x91c4b9465b86b6 0x128c32d876b0a5e)) (q (w 0xf0c1a285030eee 0x1c043bd85170efa 0x2bda32dc33110c2 0x1692430c5870822) (w 0x1c7443087811512 0x2abc052876b02e6 0xecc1db83550716 0x196c3b885030eee)))))) (q (q (q (q (q (w 0x145c3be84650b82 0x1dec04a876f05de 0x1cea32dc4490dce 0x1e02373c16715e6) (w 0x153c42284d5141a 0xd14373876b1562 0x2541ad85fd0e3a 0x216434881410ef6)) (q (w 0x161c4b486d10bca 0xeda430c5170efa 0x1cec06a812d00f2 0x5040b981670e3a) (w 0x1ddc2818a9692e7 0x1dc41a289730a5e 0x254232833110c2 0x1a443b7847d0ef6))) (q (q (w 0x196c36885e510b2 0x25a43bf8779154a 0x145c3be85871592 0x204545465b8892) (w 0x59c39d835b15e6 0x2132430c1790e02 0x28243c0854709ae 0xcc427f85030ef2)) (q (w 0x145c3be84690b82 0x1dbc1dd877b012a 0x25ce03c813c909b 0x21b2426c4491099) (w 0x21343bf486d83de 0x90444f484d8cb6 0x2a742088ad4913f 0x28260b3873b01aa)))) (q (q (q (w 0x104414685e10ad9 0x1dda2f0c5870a8e 0x18dc27e88491332 0x168413e82c309ce) (w 0x20d42f087810b4a 0x1dac4a3824702ca 0x50453d85c11412 0x1dec1ad85fd0e3a)) (q (w 0x9f44a282bc9413 0x1dac3c082470b4a 0x161c50488610a9e 0xd6c2fe871d0282) (w 0x1c04426845d0ef6 0xf1c1eb83910ee2 0x1dbc177865b0776 0x145c3be877f012a))) (q (q (w 0x153e04083a888bb 0x1aac15e89a50ad9 0x196e32f88e50c76 0x11722edc5db0311) (w 0x1114233445d947e 0x21861ae8400909b 0x1b1a4a2c4450801 0x1704363c4ff0a06)) (q (w 0x28262da84450a8e 0x1e045138ab51511 0x1dc44a2838b1412 0x213453d846510c2) (w 0x1dbc17785170efa 0x1982426c445012a 0x151c238885712e2 0xbbc508884c928b))))) (q (q (q (q (w 0x11143bf80950ede 0x26d2426c45d0ee6 0x1dbc177884d1422 0x11743b98445012a) (w 0x14cc5388594909b 0x18cc31a897511de 0xa343638845057e 0x18d60a0857d0a8e)) (q (w 0x22404380450bb5 0x158c096812f0a66 0x14bc28a80cd0b62 0x25d44b384071562) (w 0x18cc31c84bb0bea 0x9f426a82bf09ce 0x18d43c08a270b42 0x1c7453e83550716))) (q (q (w 0x1dac41a86dd0e76 0x5e40bb816102da 0x1d6c3b683c30e02 0x1df404a876f05de) (w 0x5043bd84450a2e 0x218417740458662 0x4be04a84450ede 0x1e042d089c109cd)) (q (w 0x14563b588350c6a 0x1c741a2844502f2 0x1dec53e83550bfa 0x197c1a08ad28a5f) (w 0x14522b1c0810752 0x1c042b1873b02ce 0xe2c2fe871d0a5e 0x1141a28a7d06aa)))) (q (q (q (w 0x11940a0812f0ee2 0x2543b782ef08ce 0x1dec22285170efa 0x11743b9877f109a) (w 0x28aa022c095136a 0x18cc521412f8292 0x14562fc85f51092 0x1dcc2228a110089)) (q (w 0x2543b782ef08ba 0x20d41238696808b 0x594380876b1596 0x11940a0816102ce) (w 0x16dc2dd843d08ce 0x26d43bd84410e76 0x11744e5877688bb 0x100422ec773087a))) (q (q (w 0x135455b452f887a 0x259c2b68ab10a8e 0x213c31b86391092 0x1b743bd82470786) (w 0x5944da87010ed6 0x1dc4498816102ce 0x504297838b06ba 0x16dc21e846708ca)) (q (w 0x4f222ec77d08ba 0xe1c364452f8142 0x11421e845d078e 0x2543b782ef0a2e) (w 0x136c30540458efe 0x76c289445d89ba 0x15bc11d856505aa 0x1aac2b486910d56))))))) (q (q (q (q (q (q (w 0x158e13e82d089b7 0x14322edc35d0765 0xf5455245fd90ce 0x18d63b782ef008a) (w 0x1dc428c835b0d39 0x279c1d984710a8a 0x140c26b877714fe 0x11942e0877b0662)) (q (w 0x145c3be8449136a 0x1dbc17783d5012a 0x1b7402285b90b6a 0x1de43b986351582) (w 0x26d427346979592 0x1a5c3c085590b42 0xbbc1ea80951592 0x100234bc0450ede))) (q (q (w 0x26d434ec50314fe 0x25434b84450b82 0x1dbc177804507aa 0x1b1e10985a48d2f) (w 0x1462364c5591525 0x140c533854510b2 0x1b74198877d0b0e 0x25a42248465068a)) (q (w 0x1dcc564877909ae 0x1dec28b86350d2e 0x1141ea8095136a 0x11242e0876f05de) (w 0x18d62ac8a068a33 0x2b2428c86978f02 0x1141ea8095136a 0x1a7228cc76f05de)))) (q (q (q (w 0xbbc1ea89b5088a 0x1464222869d8b82 0x1466022876f012a 0xeca36ec5450aed) (w 0x178c289475b8716 0x228450c48458582 0x1a5c426c5bb051a 0x1c740a08ac90ef2)) (q (w 0x59c41a876b02b6 0x119c3b984410e76 0x1dec21e8465068a 0x1a7234bc3d5136a) (w 0x146434b876f087a 0x1dbc1778095008a 0x35420883f4808b 0x14660388a82812b))) (q (q (w 0x12aa34bc2190b4d 0x10d4177469d834a 0x161c36844358866 0x20d61c78a0e8ef3) (w 0xdd2430c4d70b25 0x219e1db83b300d6 0x9da450c4af0931 0x7ac16949718422)) (q (w 0x149c18185249413 0x214e27e8852941b 0x15b2507c477154d 0xb4234ec5690d3a) (w 0x13842654a198542 0x223e27a888e89c3 0xc5e18b8313097d 0x101a25fc54710c1))))) (q (q (q (q (w 0x23941d44a678206 0x29fe14b827894e3 0x9e2541c0f504ed 0x223a544c27b041a) (w 0xb02447c301060e 0x3cc13c4a8b8c66 0x101c0378372952f 0xbb420e8aa3153b)) (q (w 0xd342344aa5888a 0x9140ef82ba955f 0x16642cb854908ba 0x24d649a82d09563) (w 0x2b72433c2eb10cd 0x2ade17484f7095e 0x8ca560c58910b1 0x269415e4acb840a))) (q (q (w 0xc7c2754ad390ba 0xeda56dc4cb15ab 0x13942d04add8146 0x8e4105823695e7) (w 0x2be6256849895ef 0x2bf611d83bb0aed 0xf261e883c905dd 0xbba57fc4b10931)) (q (w 0xb52580c3e107b2 0xc6441b4b0384be 0x12cc4f14837871e 0x2a7654e8400960b) (w 0xaf2583c55b0ae5 0xa0c44d4b098506 0x2c3614d85a49617 0xc0c4f14b0f8ab6)))) (q (q (q (w 0x175430681ac9623 0x1b343508532835b 0x2c4e12885768c1b 0x156c54c455d8aba) (w 0xbac17680449533 0x2c4e2a88b12962b 0x150a4bbc9770b2d 0x1fc0964b1786da)) (q (w 0x2c6e10282769633 0x2c762a882010a7d 0x2b9629d8ae50a79 0x2af456d82ed1539) (w 0x29f41c38a9c95b7 0x2c862818498963f 0x279a591c38714f9 0xb62592c2eb0ab2))) (q (q (w 0x15da327c8f90c9e 0x18d41774b2784ba 0x84410c82768c6b 0xbbc27186989653) (w 0x2c8e1c78b229657 0x23da596c4ff09c1 0xb8c32548f78a8e 0x2cbe175843885c7)) (q (w 0x7760ee81df0bb9 0x8920efc21f0ad5 0x22c09845318a62 0x12840ed850e9663) (w 0x264a599c575059e 0x264e19283398672 0xbba59ac5510ae5 0x20d626f888f106a)))))) (q (q (q (q (q (w 0xb4a447c08b12b1 0x151429f4b3782b2 0x2cee21985a49673 0xbba59ec61303e9) (w 0x93c11a4b3f965a 0x2d0e227832e9683 0x10125a2c44f1381 0x7c42124b4786ca)) (q (w 0x2d2e22784069693 0x272a5a6c1950939 0x114c1974b4f88a6 0x2d4e32e86a296a3) (w 0xbba5aac4e50d31 0x140c57f455f8abe 0x2d5e227899495ff 0xea25acc31b05dd))) (q (q (w 0x11bc24f4b5b86b6 0xe9a5afc18d16bb 0x8542d243a786b6 0x21ee43d827696c3) (w 0x11243b78b1513f9 0x231c59549fd8eea 0x233422483269657 0x15da5b2cb1516c7)) (q (w 0x156c2d14b678ab6 0x11a41ed88c696d3 0x15542d24b6b88d6 0x2dbe2aa85a296db) (w 0x1dea5b8c5e704d9 0x27d43bd4b73910a 0x27f43c085c513eb 0x19642a74b758eea)))) (q (q (q (w 0x1b9c0b385f90e76 0x148c2b885a08a9f 0x17343bd84f909ca 0x11a41ad854f0ed6) (w 0xcdc3b887010efa 0xf341ef8517118e 0x27f43b783db13ba 0xeec5ba87750ee6)) (q (w 0x1dfc2e489f48a9f 0x153e3ba89fd0a9e 0x1dfc19784ff0c69 0xd0c230877b0b92) (w 0x22fc1938337067a 0x1dbc3ba8b750a9e 0x17145b9454f93fa 0x107c28b8a9c8dcf))) (q (q (w 0x1dd41ed83cd07aa 0x153c4fe86e70f02 0x2dd619b89dc96e7 0x2dce3b78b730eea) (w 0x1dfc2e489f50ee9 0x1e024fac9fd16e6 0x1dd4232841f0dce 0x171436487808dcf)) (q (w 0x23341a1841b0ef6 0x1b263b787750dce 0x1e043bd841f1369 0x1dfc2e185c90eea) (w 0x27f42a789f50d92 0xa4c167454f94ba 0x1b9e2a885748d93 0x124a4fac2190ae9))))) (q (q (q (q (w 0x27f629e818d08de 0xfd25b9c92d05a1 0x12a422e4b7781b6 0x2dee12d877e96f3) (w 0x2df600e806b0021 0x6cc0eb819308f1 0x2dfe2c5879488f3 0x1e6a5c0c1b5099d)) (q (w 0x6cc13d4b83848e 0x2e1e0d381d4970b 0x129c5bc4b8984da 0x272627789c896f3) (w 0x1e0a5c5c1b704f5 0x15fc4df4b8d8b06 0x178e2f189c8937f 0xa0c2c186251615))) (q (q (w 0x10bc21582ee8c4b 0xe441c3853a971f 0xd60da80349723 0x1d9a5c9c1b304f1) (w 0x13b448c4b95959e 0x243c28f81d4972f 0x2e5c3c74b998366 0x2e6e106853e972f)) (q (w 0x2e7624b852103ad 0x7625cfc38706e1 0x8342d24ba18336 0x2e960dd81d89747) (w 0x2e9e203806f0801 0x11a25d4c20104e9 0xa7c5764bab868a 0x2ebe1048276975b)))) (q (q (q (w 0xb425d8cae91461 0xc1c1774bb3853e 0x8042a8853c976b 0x9e40368274976f) (w 0x2eee282832e9773 0x272a5dec18d03b1 0x141c3ba4bbf887a 0x10125e0c43d065e)) (q (w 0x10f41964bc38846 0x2f1e27c89ea978b 0x14325e4c4b513c5 0x177c299497992f2) (w 0x180e30186508bbf 0x216a328c43d0801 0x126424f84a1031a 0x264e27c89929797))) (q (q (w 0x4fa5e6c6611021 0x8f42124bcf81f2 0xa04212c5bb0b5a 0x236611e88d897a3) (w 0x4246dc8db0581 0x13642ca4bd380d2 0x2f561b48aa689b3 0x23625ebc1b11511)) (q (w 0x2c2a46cc5bb0b5a 0x7522f1c1e30bc6 0x64411b4b0b89f6 0x236e11e88da97b3) (w 0xeda0cbc197093d 0x213a5edca4b070e 0x7c42124bdd82aa 0x2f86126823697bf))))))))) (q (q (q (q (q (q (q (q (w 0x4ea5f1c09d0271 0x66457b4be581fa 0x168c18f843897cf 0x11c42994be98b4a) (w 0x2fb618d869897d7 0x143a5f7c1f10a6d 0x15dc250854515d6 0xb8c17a4aeb8af6)) (q (w 0x263c29b42e385ae 0x14de15e89c485eb 0x2fc642485470ad5 0x225a5f9c427080d) (w 0x2b25fac0a10136 0x4fa056c0050016 0x7c44cb4bf797ea 0x8cc0508bd2932f))) (q (q (w 0xe241b94bf9846e 0x2ff629f880c97f7 0x8d411980a10331 0x16b404288da97ff) (w 0x2332600c1550b76 0x27da601c46b0856 0x27de12980a10136 0x11a2602c42b08cd)) (q (w 0x2f0421e846716ea 0x2f460f88bd0980f 0x24425f5c5b317d5 0x285650a8c09887a) (w 0xf0c160884b1379 0x212e2dd85ad048e 0x26f601b80391315 0x302e2d984710a69)))) (q (q (q (w 0x168c2d2842d09cd 0x148e2598522981b 0x2ed61058bb50ae9 0x15d2554c4e31551) (w 0xb7c5da4c0f8416 0x153429e853b1552 0x153429e8a551722 0x30460c9849e9553)) (q (w 0xea2609c3070969 0xa343954c158116 0x2af627f8abc982f 0x303e29e8c13181d) (w 0x2a6c1d7844f15c9 0x2a6e6078b910a76 0x2a6c27a84e11769 0x14f429d82df1722))) (q (q (w 0x2a6e2e6882889c3 0x138629e84e114a9 0x15e618083030af1 0x23fa452c8a50e79) (w 0x141c0ea48ff81f2 0xac4157878294ab 0x23f2607c8a5176b 0x26fa438c8710556)) (q (w 0xa340a9841113ae 0x63c04b823891fb 0x306610a853c93af 0x21c2487c501121d) (w 0x74a60dc259049e 0x3dc09f4c1d89f6 0x306c5678a72983f 0x3ec45b4c2184b2))))) (q (q (q (q (w 0x6443b54c2381ee 0xab4611879e984b 0x309453987850326 0x309622b89ca9847) (w 0xdc2613c21304e9 0x13ec2734c298712 0x16942d181b9063e 0x309e1058c269857)) (q (w 0x22e2616c50703b1 0x30be3d380fb01ee 0x30c622581610279 0x1dd2619cacf1835) (w 0x30840498c331862 0x308c4fc4c219836 0x14f24fcc0a510f2 0x24444fc4c239312))) (q (q (w 0xfa24fcc22b08aa 0xc9c44383b7070e 0x9546108455014a 0xee405289f9111a) (w 0x1daa1dcc455014a 0x82c11c43e990f2 0xee605283b910f3 0x22021a6c34d0a51)) (q (w 0x21e21dcc4550772 0x2f8443cc3e9031e 0x1dd2440c3b9014a 0x21e4440818f111a) (w 0xfa21dcc3b9014a 0xab43c24879959e 0x149243ac8750f3e 0xab45ca452589be)))) (q (q (q (w 0x29b24fcc3b91103 0x27e41dc8783159e 0x177433a82dc8773 0x11a418e812885bb) (w 0x3dc5f1431d885e 0x63c11c40f788aa 0x27e61e683b68ceb 0x29b622a80a50279)) (q (w 0x307a5cac36105dd 0x309c1dc4be188aa 0x2a8622a8aa097c7 0x2b3c53980a517c1) (w 0x115409f4be18772 0x2b3c5398c1f814a 0x30d626485c09867 0xdd410a81b90a7a))) (q (q (w 0x3fc13983b7070e 0x2a845f08c3301f6 0x115453980a517c6 0x1dd2550cacf0772) (w 0x2a865508acf02ce 0x2f8637d85470ded 0x23cc4a780a30279 0x2a8407b8acf08aa)) (q (w 0x13dc18740a38772 0x16d432b40f789ea 0x15043be44f78b76 0x1dc461a835506b6) (w 0x104451445418ee6 0xf0c2a084f7081a 0x1dc4380871d0efe 0x2b403c81b90ee6)))))) (q (q (q (q (q (w 0x9d407f80ed019a 0x82c10a825b12fe 0x2b60518c2114e6 0x25fa2a0c54d0b45) (w 0x280409e80ad026e 0x2a1428b82e91416 0x1d9c2d78b1514e6 0x2dea056ca610896)) (q (w 0x1df41ad84f70786 0x30843808085015a 0x1dcc06680a30ee2 0x1dd45398767150a) (w 0xa5c5b040a394c2 0x28c20684110f02 0x2a1407687730e3a 0x28e3b38a6114e6))) (q (q (w 0x115c051813b14c1 0xa4c53940a394c2 0x4de0a786de815b 0x29cc05180ad05a1) (w 0x2b614982d08147 0x28a27bc1cd184d 0xc7c2734657959e 0x16942d181b30f03)) (q (w 0x854500cc2711e7 0x23c647882d09453 0x2b2539c7031836 0x2a1643886ff1836) (w 0x21c454282b114e5 0x19b2539c65704c2 0x21a2542c8ed0562 0x6cc26948698a02)))) (q (q (q (w 0x2bbe2a28aee9543 0x2dee17482eb0875 0x2f8e3a582b10f1d 0x306e3cb82b10ea5) (w 0x2ebe5d7806f0a7d 0x1e062d187810b49 0xd543584c33842a 0x21c413088f08d63)) (q (w 0x2732478c2b10cae 0x126a61ac3310892 0x2124260856f08de 0x144434886950d0e) (w 0x16bc4448793186a 0x126e26b85b90b6a 0x126c1e189030f15 0x6cc0e587950f1e))) (q (q (w 0x8ec5398c27034e 0x13dc0ed825b0f36 0x28c43881e71836 0x28043ce449b8cae) (w 0xac405181e70936 0x21c414988f1042a 0x21c414982d30cae 0x28a4168449b8cae)) (q (w 0xff461445118526 0x17042248be29113 0x21c414982d109ee 0x75a051c6570146) (w 0xa4c16944f78326 0x28e32b88710146 0x195e1a5834f05dd 0x16fc478c01d03ad))))) (q (q (q (q (w 0x231c21184389403 0xc661ca84350632 0x10e62ba8c130aed 0x7140cf83151285) (w 0x143c2ca85930a1a 0x124c3a743158b8a 0x28a60e582329287 0x864522803304ed)) (q (w 0x128c2874a738422 0x30d614b82ce9837 0x1a5e26f8697134d 0xc662d183190b4d) (w 0x168a5bbc58f16ed 0x14a261bc55b0536 0x231c2d24c3989f2 0x156c3a282130e96))) (q (q (w 0x156c58385770966 0x27744638af2960f 0xa844894af38e8a 0x1d2a61dc93911d6) (w 0x2c1c259857115e6 0x156c109857495e7 0x13944ee874a987b 0x156c61e85a30e8a)) (q (w 0x5fa579caf3160e 0x11244424b07868e 0x22162c885091236 0x14a423481e902f9) (w 0x13b439d83430892 0x54415e863310b2 0x1c6c3a0891f048e 0xa94150858d1876)))) (q (q (q (w 0x16943a8827d0426 0x1cfc3a588850d2e 0x20ea0bec6ff0eae 0x1d2c27685911236) (w 0x13e452144ed8a12 0x246c218871b02a2 0x216431986ab0e96 0x1d1c1e185090b22)) (q (w 0x107c3a546978b4a 0x13b434b858b0e92 0x16943ab8741123e 0xa6c2d184df0ea2) (w 0xcc5d7810489db 0x80434bc27504ee 0x6e46158692910b 0x137c13a82770066))) (q (q (w 0x23745ad46938b46 0x1cf41208085044a 0x1d5434981ef03f2 0x246c2188749110a) (w 0x1644276874b144e 0x1bfc3a383c30a12 0x5f414d85a50eae 0x244c53044ed95e6)) (q (w 0x2c1a442c1f90416 0x246c28f82d3023a 0x164444282770d26 0xa6c2d185a50a12) (w 0x1a4e2768af302fa 0x4140e580670471 0x289c2148431069a 0x9d413b81b10e96))))))) (q (q (q (q (q (q (w 0x251c43884fb03f2 0xa6c2d284ed0d26 0x5f6579874502fa 0x9dc0198c2b16a1) (w 0xa6c2d184df04ea 0x6440eb417d82fa 0x13b62ef8490869b 0x177e2e284d70bf9)) (q (w 0xa0c38d80f50e7d 0xf245cf45fd851a 0x1d162c185bc8d27 0x66a44fc3c3113d) (w 0x2376003806b046a 0x21f2461c8c31461 0xca4193487d8892 0x246e4938810864f))) (q (q (w 0x16f2457c8af0f79 0x12562c28471092a 0x1c1248fcc210191 0x1c0a493c7b30786) (w 0x11aa521c79b0786 0x2a32579c44b067a 0x119c57982ef072a 0x1e3c3c4844b140a)) (q (w 0x1d9a1cacc0f0776 0x59c3c74af39222 0x303c1538785072a 0x12e21cac2ad04c2) (w 0xff409d4c3b8606 0x303c22a8b7b0766 0x30fe1c483b2987b 0xa7c1508c3d05de)))) (q (q (q (w 0x28140b3846705a2 0x1e2c3c783b908aa 0x1e2460783951486 0xa9c13083bb0f0a) (w 0x9542bd4395855a 0x115612a8b728773 0x1bfc3a383c30eae 0xeec488844b088e)) (q (w 0x1c3a2bdc395055e 0x1d2a5b9c80f0786 0x11545b987e514da 0xe5415783bb0af6) (w 0x15ee56788ea88ab 0x1484585445588aa 0x1f92536c303096a 0x5cc3a54b7396e6))) (q (q (w 0x4cc2e04c3d820e 0x9841578455187a 0x84411941338af6 0x4ce2838132987b) (w 0x1fd2620c2110469 0x254444b4c4382ce 0x311e567874a988b 0x4cc62384451221)) (q (w 0x141c4814133855e 0x311e20f84069207 0x135c29988990b29 0x311c3ac8679050e) (w 0x13ec3a889530ea6 0x1d542da85af0a02 0x22661aa85c1055e 0xda444c8bbb0e9d))))) (q (q (q (q (w 0x1c6c1d982af088e 0x1d1c3a5844702e6 0x11541dd87570786 0xabc37f81330af6) (w 0x17040e782ce8267 0x95410882330432 0x4cc3a58445158e 0x15ec1ca82af0776)) (q (w 0x4cc22889108267 0x73e18785428267 0xb6244cc50716a1 0x144c26b81e10c06) (w 0x16e42da85af152a 0x193c26b8aea83c3 0xeec0f082fd0092 0x165c36189670b72))) (q (q (w 0x244a024c5b50b5e 0xdf402487530432 0xfdc01d80370072 0x22a408c811716ee) (w 0x165c36286bb0be6 0x16d42d78411050e 0x1d343a187390b76 0x1514157871b01b6)) (q (w 0x156c3ac40378942 0xeec56383b9006e 0x1b640b987490282 0xe54099874b02f6) (w 0x2b3c15784550af6 0xe628085c0806f 0x1d5c1e189030e8d 0x1d2c37f80370077)))) (q (q (q (w 0xea01bc2af159e 0x1d2c37f803704aa 0xabc1ca857b159e 0x1dc40528886806f) (w 0xc0c1dc877f0786 0x112c502846b05de 0x1dbc1dd8167162a 0xfa449c87010eea)) (q (w 0x16bc1308395006e 0x247c1078234806f 0x30840af83bb0126 0xab415387bd0f1e) (w 0xc14012403b806e 0xb5449a81e50093 0x21d40498c308233 0x4cc08c846a8267))) (q (q (w 0x5842258c2110de 0xbbc182846a8233 0x1d9c58a8a05018e 0x58408c83e90ede) (w 0x9841dd803b0896 0xee01b82ad0b5e 0x11ac23684450875 0x9417482eb060a)) (q (w 0x85c48f80cb012e 0xb540f2829f0542 0x31e610817905a2 0x1d2a08cc453076d) (w 0x229401b83bb018e 0x24e415382af0e82 0x75201bc2610076 0xc8c020403b836a)))))) (q (q (q (q (q (w 0x2d6c5a98538818f 0x50c58c413386b6 0x95612f8a7483c3 0x194a156c24d059d) (w 0x21dc3a542fd8c1e 0xdf62108890860b 0x23b21cac9db08d5 0xf92046c08d0122)) (q (w 0x11f21f4c2e905da 0xb844c443f785c2 0x11561cb8a148877 0x2df223ec8bd1781) (w 0x126c5da457b85be 0x113622688308937 0x1ef22f9c0a517e9 0x5ac5d64305860a))) (q (q (w 0x183e283887c8c07 0xeca046c0930119 0x17144e4464f88a6 0x1b0e2298bda8ca7) (w 0x26fa418c5c311ed 0x110c60a486f8b8a 0x21de21f8b5a90eb 0x23fa0aec09102b9)) (q (w 0x13d4292487d88a2 0x221e281849e8a4b 0x25233ac0a70ce9 0x114c43340958882) (w 0x22462218b3090cf 0x1a4a452cc1f17ed 0x140401d469385be 0x175e2da85d68077)))) (q (q (q (w 0x12fa2f0c5c30bc1 0x113c51144bf8b0a 0x22f627a8b989153 0x2e82312c2a70c49) (w 0x3dc5ce48f78a0e 0x178e2e685e281ef 0x65a47fc15117a1 0x170c51a49038a06)) (q (w 0x21362e2884c923f 0x11724bbc5c712ed 0x10ec23c445d8906 0x12062408b7888f3) (w 0x236a241c4ff15b5 0x173447e48db8552 0x177e27785de91fb 0x17fa24ac4f30929))) (q (q (w 0x172426d45ff8886 0x196e2e5865a89b7 0x2ba28ac5cb0a29 0x2a8a055c0ab000e) (w 0x11244f740af888a 0x2562c080949313 0x22421d3c43f074d 0x8245d748918562)) (q (w 0x12fe2e484be8413 0xcba312c5c70c49 0x83444243af875e 0x247e2be891e910b) (w 0x120a23cc00908f1 0x78c47e4483889e 0x177e2bf85de91fb 0x25da49ec5051279))))) (q (q (q (q (w 0x220460749bf851a 0x11c4249488184c2 0x27be2838b429393 0x28d622380a90469) (w 0x170254ac2e909d1 0x26c5174aa389f6 0x2bae0c681d695b7 0x21e6475826110f1)) (q (w 0x934167820d0469 0x2cc612682d49633 0x256a5a9c4f91589 0x12da5adc4fb0322) (w 0x27f41194a95952a 0x8cc0c884b493fb 0x86410685750af2 0x8dc0c884388af3))) (q (q (w 0x26ce22589b296f3 0x92e30086230495 0x20ba266c5010999 0x1702300c81b0946) (w 0x141c48c462388a2 0x246622787489037 0xabc567881b0e95 0x188e281862296fb)) (q (w 0x21e45988a7b0ee9 0x21e65be82611102 0x29ee1308c251271 0xb4252cc15914b1) (w 0x2df61508b31849a 0x2ffa0acc1591765 0x29ec0b382d1041a 0xa9c3b58881049a)))) (q (q (q (w 0xa9e3ba82611272 0x29ee5fc818f0021 0x20e25cccacf054d 0x1d2c15384490a0e) (w 0x220241cc2af1732 0xc9c2848c3b1146 0x11842d24b9d854e 0x2eb615082d11743)) (q (w 0x19e43aa81fd13f9 0x21242b48545175a 0x144c34886950cee 0x16bc5ce874f0946) (w 0x20e40ed80370b72 0x23ac4408879049a 0x1d2c1578757064e 0xabc3a54037855e))) (q (q (w 0xee4231874a9073 0x8cc0c881cb14da 0xdc193857905a2 0x21e4153824d0a12) (w 0xee64758881055e 0x84456384631071 0xdc2bc82d10772 0x2204153824d0a12)) (q (w 0x2f3a01bc32711d6 0x2e6401b43b98136 0x1fd443b87e4806f 0x127a2bcc80d0a13) (w 0x151c3f9483987ee 0x26a447548818fde 0x21e415380371732 0x28fc5f14037855e)))))))) (q (q (q (q (q (q (q (w 0xabe22d85c0854f 0xb1c27d82150b4a 0xa9e12682a688b7 0xa9c43cc2931225) (w 0xab2153c0370e7e 0x75a475c1e70526 0x23ac3d349a9845e 0x9da475ca3f006e)) (q (w 0x19c6078879058e 0x21e2475c8eb00d2 0x93424d49fd9842 0x26a224dc1e705aa) (w 0x165a4d4c1e709f6 0x1702459c0951166 0x75c1188179146a 0x26a40f384fb11e2))) (q (q (w 0x28d6153849b11d6 0x1e9a184c309004d 0x244c1498037146a 0x11cc47649a99352) (w 0x23c447589a9181e 0x126c15884fb03ce 0x27f460748eb854e 0xba422d84e89353)) (q (w 0x13ec0f3895b096e 0x14a45d0897c88b7 0x244c27d81e708b6 0x25f459d833888b7) (w 0x146c19344b78a52 0x14a425b8b0693fb 0x6cc4ad845b13fa 0x8540eb81d50326)))) (q (q (q (w 0x24149891304b6 0xa9c24d84fb03ce 0x5fa22dc9a9181e 0x10a25bc3470686) (w 0x20ec0bf40438646 0x149c184804300a2 0x26a424d84b70a52 0x116c0d884fb03ce)) (q (w 0x9da153c2a7181e 0xa4c44282a701e2 0x116c60781b1150a 0xa9e27d81e703aa) (w 0xa9c47581e71631 0xc260338276854f 0x258422dca4104ed 0x2d3c054449b8526))) (q (q (w 0x740cc89390612 0x9345308233046a 0x24e4442829314c2 0x29cc10d4199854e) (w 0x744a78199017e 0x221411a82330612 0x93449c829305a2 0x8d205fc2a714c2)) (q (w 0x81460c40998132 0x13f423d84d08333 0xb8e1e282e2854f 0x2092268c28f0315) (w 0xb3a41dc8290a8e 0x7040d648858396 0x18be302862e835b 0x1e2a475c5470f35))))) (q (q (q (q (w 0x19f425a49619486 0x26a640d8a608cfb 0x7524fec4a30ad5 0x2f8a51ac1b30a02) (w 0x113c20549a99352 0x290e07a84069483 0x298601b81f90e7d 0x29b64b1886b0cd9)) (q (w 0x174643785d10ca5 0x21be27d81e903a9 0x133a542c9670ca5 0x81413a42a7854e) (w 0x2c660b782d2960f 0x814565801d0469 0x2e660fc82349677 0x8ca5cec18f0cd9))) (q (q (w 0xc525d0c1f904a2 0x15a42b5853306f2 0x212435086910d76 0x128c260868b0d0e) (w 0x1d3439c874312a6 0x135c2dc85b50b5e 0x25fa1bcc7550ea2 0x280c478866d00ce)) (q (w 0x1cfc4a381b110e2 0x75c4a34739806e 0x128c0be87528e87 0x16bc2b6856f0cf2) (w 0x8ec01b873f0b76 0x1d3610a87571842 0x6340c886771285 0x12842b787430d56)))) (q (q (q (w 0x251c43885b90b5e 0x30624a1c7570476 0x81439c8191061e 0x1cfc4a381b310e2) (w 0x2d6c3a94739806e 0x124c26084a309aa 0x1d3435586770d0e 0x254c3ab83c31286)) (q (w 0x644115874f04a2 0x16e42da8743031a 0x6cc3a881a710e2 0x1bfc4a380370e7e) (w 0x2d443a3852d1842 0x93428389468457 0x21dc2fe87488e87 0x1aac31d88e50586))) (q (q (w 0x1d1c1e1856d0d6a 0x19b436c867502aa 0x1d4c03c806703d2 0x76c0e583790472) (w 0x6643aa822b0cf2 0x8ec2d7874f061e 0x16443a08c210dfe 0x6cc0d881a70eae)) (q (w 0xde64a380370e7e 0x14fc355835514e1 0xf0c25083f70ade 0x19d43a388a3093e) (w 0x8e403c80670cda 0x6c40d983790322 0x16ec2d7827504ee 0x1bfc11d80370e7e)))))) (q (q (q (q (q (w 0xde63ab89471842 0xde22fec3c310ed 0x84c0fc8251042a 0x93401b873f0e86) (w 0x1ce4115875486f3 0x9d411c81cb03a2 0xdc39f824d128e 0x5f428e85a28457)) (q (w 0x5f601b873f0b76 0x84c10a8c0d0e95 0x30ac0eb817d0eb2 0x6c40d9822f042a) (w 0x84c53082750456 0x9344a383790eb2 0x26a461080370e7e 0x15641c7857682fb))) (q (q (w 0xf341ef80a88457 0xde60fc8232845f 0x5f433aca450ae9 0x251a39cc0370e7e) (w 0x63c0ca8439017e 0x5f401b873f06f2 0x2fe39c85711352 0x5f401b8b990e7d)) (q (w 0x8bc3a545719352 0x30b205fc0bf0ae2 0x15da117c9a9031e 0x8bc3368a7302fa) (w 0x1cec05f80370e7e 0x8d4033827a817f 0x1cfc05f8203045f 0x2fe4d4817d006e)))) (q (q (q (w 0x16d4208883d1061 0xa6c3ac45718b76 0x1d0e03382348e73 0x26a4101817d045d) (w 0x15c2117c0370e7e 0x2e744a3457186b6 0xdc39f829501e6 0x13542f4474d9352)) (q (w 0xc3c1aa890f07ea 0xb0a2f4c53d0a7e 0x18ec37f824702a2 0x20c43a386c50132) (w 0x1d042f487550ae2 0x7540ed8293148a 0x16d42d784110a0e 0x9f405f87570b76))) (q (q (w 0x1d243a6871b019a 0x8d400e866d0206 0xdc39f827b045e 0x26a4119873b0322) (w 0xdc39f873902fa 0x2640fc89a88133 0x221a04cc0370e7e 0x2644af40bf832a)) (q (w 0x2664d480370e7e 0x8d400e80670cd9 0x1cfc01982730466 0x2644d4817d006e) (w 0x7441498946845f 0x8bc01b873f04ee 0x5f44d482330132 0x26a401b873f03f2))))) (q (q (q (q (w 0x9ee0c7837883a3 0x9ec336820304ed 0x251c0d889a902fa 0x8bc04c80370e7e) (w 0x5f40c782328407 0x80c13889471352 0x9ee01b873f0132 0x1702161ca9512f9)) (q (w 0x21dc48c41d183a2 0xeec249867f0cba 0x16e42ba85770942 0x11143a4457182fa) (w 0x1d2c12383c30bc2 0x1c6c0e885710eae 0xa6c10c82990eb2 0x8d437f818d00f2))) (q (q (w 0x26a40be8a6d0466 0x9c43aa81b10e82 0x251c0d989530406 0x74604c80370e7e) (w 0x8ca2b8c09f0469 0x7443a785b98322 0x9ec33685710e8e 0x26a40be820304e2)) (q (w 0x1cfc04c89470362 0x15ec0e741d1806e 0x81456582350322 0x251c0d881b303a2) (w 0x26a40be80370e7e 0x8bc13b40998132 0x1cfc14980370e7e 0x26a40fc8099006e)))) (q (q (q (w 0x21da04cc0370e7e 0x1af4418417d91ca 0x165a0e7c5c30afa 0x199c35d83f515de) (w 0x7462c086d110b2 0x117424083bf0ad1 0x5e416a42038b86 0xf0c042885a845f)) (q (w 0x7c411242718482 0x15c614d827684f7 0x1da22cbc4ff1789 0x1ca22f0c54f006e) (w 0x14742ba45e981a6 0xa842ad82cf0b46 0x1af62a685748cff 0x17a2362c58d04d9))) (q (q (w 0x96c33f45e981ca 0x1ce614b82748cff 0x75a3a6c2970b45 0x7c43d647578336) (w 0x22c03f870a8ed3 0x49401780408e17 0x6ec0ea483d8252 0x39438d485b800a)) (q (w 0x354390487181b6 0x1c0c040878a910f 0x524376470b8e16 0x228e1a38c388f17) (w 0x1d1601b85c50e89 0x78248cc08b044d 0xdc534494381a6 0x124c2a289fa92bf))))))) (q (q (q (q (q (q (w 0x187433d856b1106 0x52c15e48839092 0xc8c27549fb847a 0x22bc2ad892a8647) (w 0x29cc184801094c3 0x8cc11a801d0432 0x252534c211042a 0xfc21b4a6d8cc6)) (q (w 0x15e201fc1250242 0xd6c5f744378cba 0x29ce155809894e3 0x169230bc6170d4d) (w 0x172c4134a95884e 0x7941694aef8b9a 0xb8416f8aa696b7 0x10442e388b2954f))) (q (q (w 0x1702459c28d0b02 0x81429f447d88fa 0x10ec26481b89733 0x22560b088948993) (w 0x2e7622581670275 0x6545d6c097046d 0x2ed60c6849e975f 0x9da521c4211485)) (q (w 0x6d42694bc583fe 0x143c2b28594979f 0xdb61b689aa8acb 0x1f92346c68d0981) (w 0x3842e749ab9036 0x2f6e256857497a3 0x1d125f1c1410249 0x160c27784d70d1a)))) (q (q (q (w 0x2dc65b8860697df 0x2ec4224834508d5 0x195a5fac4491763 0x10ae23584670856) (w 0xdc2204c0cd0811 0x7525fbc54315b2 0x11243f24bf983b6 0x30360f382d297ff)) (q (w 0x2a325c4c0371711 0x230c2334a8d8aa2 0x2c660f28b189187 0x303e106820b1225) (w 0x14fa60aca3108cd 0xa945b64c1f87f6 0x309646684649843 0x3092615c1771189))) (q (q (w 0x13cc3f44c398776 0x12bc19f8528988f 0x14a62228404895f 0x26b601b85891359) (w 0x119c23483d70cad 0x312e2a685a49893 0x27f253ac25914e9 0xc6429349fd8b92)) (q (w 0x96c1684c4d941a 0x259418f82ee989f 0x3745e84c518a4e 0x11ac21789dc81bb) (w 0x26ac3b84bd188d2 0x26ae23b8aa88ee3 0x149a629c5530b49 0x315e26f8c5589ea))))) (q (q (q (q (w 0x31660b2835108d1 0x2eaa3a3c70b0e8d 0xe3c6284bab82f6 0x316e108843898a3) (w 0x317610a82130b45 0x1af262fc4710a71 0x152a609c9011826 0x31862b5856f0702)) (q (w 0x318e10682130465 0x1002210c42115cd 0x27742334ae78716 0x319e1a788c698cb) (w 0x18e2624c1771891 0x151c39b4639950a 0x207440a47338e66 0x16043fd4817902e))) (q (q (w 0x15f43ff481d8afe 0x185630a81f6950b 0x2a5a063c0c7024d 0xb6c1d64a978362) (w 0x75c2a742d785ae 0x1852634c1db031a 0x1b3a02ec18700ba 0xa4230ac08b14a6)) (q (w 0x160454242918c5e 0x294e0378b9e8c5f 0x20b2542c4ef0ff9 0x18be31788030b0e) (w 0x202a635c57f1011 0xc1c1f24c6d8b8a 0x15dc2ba838f18df 0x26345c18702871f)))) (q (q (q (w 0x26343e287069707 0x1c2c04286fe8f8b 0x156c593498d872e 0x161c2c5881e964f) (w 0x16fc0db84ce98e3 0x31ce2c58808836f 0x20a222dc45b04e9 0x25c263ac731051a)) (q (w 0x7e45a049718532 0x3942c78afa98ef 0x1216030848498f3 0x200a63dc1ef12bd) (w 0x22c3c64c7d8b06 0xb8424c4c7f8fc6 0x25c64b885769903 0x81459d847f17ed))) (q (q (w 0x1fec2c287fe9907 0x1c0824c7198e2 0x1c0864c85800a 0x163c63e4c87800a) (w 0x322614086d698fb 0x3ce07980f11171 0x1d22645c1f112bd 0x2412646c44f08ae)) (q (w 0x162c411490584ba 0x9da40ec81d1006 0xd6c29c4c8f8402 0x3a42ec4c9183e2) (w 0x17664b5859881d3 0xfe2073c0e701d1 0x3a62c580e3061a 0xc363d9858d1041)))))) (q (q (q (q (q (w 0x324e3a8858d0e7d 0x200264ac2a10f01 0x14f264bc8210b16 0x1eb264cc20d0432) (w 0x15fc3da4c9b8b06 0x16343ca4c9d8b1a 0xa4c5764c9f8f06 0x1d442bf87589943)) (q (w 0x2bb61508aec9947 0x22aa645c5891915 0x51439548ab98fa 0x2b0c047801098fb) (w 0x15543c04ca5846a 0x9dc4838104994f 0x161c2c787b09953 0x1e942c487fe9957))) (q (q (w 0x161c38a4cab9956 0x163c3c14cad8e1a 0x9445b34caf8f1a 0x326e64e8c9a9963) (w 0x2562659c2a11895 0x32de43b8cb591c2 0x208e64e8c9b1045 0x2c865908c3b1599)) (q (w 0x25ea24dc1f90935 0x326e251897b90b2 0x1ca2047c08f145d 0x2aaa517ca4712b2) (w 0xf92533ca6717f6 0x8744c64aab8962 0x9ae01b826a931b 0x9ba136c03704d9)))) (q (q (q (w 0xdc134426f806e 0x11f621e847c84d3 0x2252362c0370d89 0x112c62c48958896) (w 0x2eae2248baa97f7 0x2f92074c44101d1 0xdc5604be588a2 0xc2603483089583)) (q (w 0x250a0f0c2b103c1 0xaa44fd49438562 0xd36282834c93f7 0x6b260dc5c91835) (w 0x161c5384185830a 0x29c60b48bf4835b 0x18525d8c1691761 0x161c64846158562))) (q (q (w 0x29ae01b8a6a97eb 0x2ac25b8c03716e1 0x112c43f4ab18b9a 0x2466158891890ff) (w 0x306a13dc03704f5 0xac45564c1b89e2 0x20ce2a98832955b 0x2372588c3011621)) (q (w 0x10fc09948dd80e2 0x16945aa855e8267 0x157e26b8808887f 0x3166388858d0e09) (w 0x14ea648c081148d 0x2844f84c9d85be 0x1e8e49387a29973 0x73a65dc1490dad))))) (q (q (q (q (w 0x203c406881112d6 0x292652486fe997b 0x32ee52481431975 0x12a425383330c15) (w 0xb5e16b87c88c17 0x1f263f583c30e21 0x9d265fc41f08d1 0x127a514c1f91452)) (q (w 0x330e0c88cc18a0a 0x2a2001c0031679 0xc542b5406980d2 0x2a862808aa0862b) (w 0x206259ec2930bc1 0x1faa40cc81f09e6 0xb0c4ad4c47988e 0x64428288388587))) (q (q (w 0x1bb463e874a9073 0x11ac02480ca98fb 0x2cc659e8b308093 0x2cc459ec1e713fd) (w 0x326e2788c9a9663 0x1fea662c4fb0585 0x3312663c7f909e6 0x50c3954cc983ce)) (q (w 0x24444e0849a9997 0xa1c069826a8937 0x1c6c0a786d8999b 0x1782524ccbb1492) (w 0xa84156449b8936 0x1ebc27887aa9977 0x202c27888068f57 0x126e488849a999f)))) (q (q (q (w 0x33463d385891019 0x1f22669c41f14f9 0x1e8e3d1830d0b1a 0x1f263d3858d1011) (w 0x335643885e90e91 0xcaa1dac09f0769 0x14040da84cf12da 0x6c414d8b06899f)) (q (w 0x33662c587ba99af 0x254266dc20517ed 0x2f3a2f9c0f90be6 0x5a409049518a02) (w 0x1ebc2c787fc82d3 0x81e1038b16979f 0x1aa258bc35b18bd 0x49262fc66f09e6))) (q (q (w 0x6ac13641258306 0x21643198ad28357 0x1c60388a8e95a7 0x20f2547c2111745) (w 0x3f42f9483d8306 0x1bc2a145f3872e 0x31042bb406d80da 0x28400489dd04a2)) (q (w 0x2a445e08aa51782 0x24c45df8b45061e 0x14ba548c43d1222 0x14be5e0843d02ca) (w 0x2a444fcc0a713f1 0x2d8a548cbc1087a 0x1f7c5e08009164a 0x278450d884d0fe6)))))))))) (q (q (q (q (q (q (w 0x2efc40d85c109f2 0x27140a0852f0fc6 0x1fac4f8815b0e4e 0x144fb888d1382) (w 0x11541298bc1087a 0x56c09e47df9522 0x2f0421e810b190e 0x1f7a085c007000a)) (q (w 0x1f7e5e0843d13f2 0x27e63a884430fd5 0x2a4621e89111261 0x1ddc38089e11095) (w 0x27ac27c877b0efe 0x504618852f0fbe 0x22343b889c513e2 0x30243118bc10142))) (q (q (w 0xe7427640a19262 0xe662d985b70732 0x28621e89110141 0x1165e085ad0089) (w 0x11d40228337064d 0x28605080a71782 0xe760c785071749 0x245e0843d13bd)) (q (w 0x10f448880a089db 0x2f0421e8a248143 0xb8c2b746238012 0x18dc33b88490922) (w 0x213c19983350c66 0x16b425181e3108a 0xb8e12385b70b76 0x11c41718a3f1435)))) (q (q (q (w 0xc3c5098cdb0fde 0x1f7c3f88013000e 0x50429786e90fce 0x27146188a1713e2) (w 0x27043f58bc1111a 0x27dc21e88a50216 0x28422a8253000a 0x1d3a085c43d1396)) (q (w 0x1d62171c7f90882 0x145a199c8030882 0x29c5e084ed05d2 0x141c1d743358216) (w 0x10f452583b7066a 0x292c1ba810b014e 0x29c05086c3000e 0x218435440a18216))) (q (q (w 0x16cc2d68673116a 0x3f45108b628217 0x2845e0843d0022 0x2a4404d89ed061e) (w 0x29f41b18b628137 0x4fa19ac93b1782 0x2844a7437581fa 0x2a44567843d06ea)) (q (w 0x270c18782070136 0x2bc4ed844c8137 0xda45e08bd505c2 0x1104458409b8136) (w 0x11043a942078cda 0x110439d43698ffa 0x113640d83af8ee6 0x2f0404d8a15014a))))) (q (q (q (q (w 0x1c3422086fe8923 0x128c123884489db 0x14be2db85bb0b5a 0x2f0421e88c708c9) (w 0xcac28383ae8e03 0x1cee04d832b887a 0x1cec466835f0da5 0x2854248843d121a)) (q (w 0xeda39dcbc10136 0xede5e0843d08c6 0x4f41db893f0a2d 0x2f042488475087a) (w 0x26e39d809b142a 0xaf44278c890dc1 0x1fa4221874e827b 0x1fb42218752876f))) (q (q (w 0xe844ba8bea8923 0xe6442b885f0d56 0x128c3aa89530cf2 0xc521d0c94d0886) (w 0x1a1c42486910d76 0x251433083c50d16 0x128c2d985b70b5a 0x299a18ac47109ae)) (q (w 0xe844fc43c58016 0x145e40d8be68743 0x102c203841b06e5 0x421b9cbc1087a) (w 0x10f45e0841f11a6 0x284008440b8142 0x107c5d3840a8cc3 0x2f02205cbc1087a)))) (q (q (q (w 0x2e54369444d889a 0x113223ac475001e 0xec4612440b8816 0x10f4469840106ba) (w 0x1ac42b443b19782 0x1b044ba884917d6 0x128c2d6843d0d76 0x10341d88c448803)) (q (w 0x10f42a384010216 0x1aa433988b5072e 0xcf4193410b8142 0x42c34783cd1792) (w 0x2845e086710cde 0x42e2058a910136 0x2e9c20e881b0089 0x10f408583b50796))) (q (q (w 0x1d42022ca911782 0x1462085c7fb0882 0x114226440b9036 0x234c20f84ea808b) (w 0x13fc265801105ce 0x2af2173cbc1087a 0xb9c1b580af19a6 0x26c23d80a11782)) (q (w 0x11d2057c0451522 0x81c27f809f125e 0x2f0421e8045015e 0x145a022ca910142) (w 0x107c050809f8762 0x27c5e040af9782 0x2f0204fca910142 0x116022800d16c6)))))) (q (q (w 0x112173c401097d 0x1165e0809f0836 0x113204fc54705cd 0xf2c4334045808a) (w 0x1ffc220875485cf 0x2c94466870086d7 0xb7c1d943b19782 0x3400782068803)) (q (w 0x135c4bc8bea840f 0x2c7a226c5b70b5a 0x12fe5e0841f087a 0x23342d6881b1629) (w 0x234c04d84bf08ca 0x12fe5e0843d083e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425616602532670644250820614),(26,1058442130035409035),(27,516155),(28,15772401839),(29,129204428857483),(31,41875225666782005104206695762565955729),(33,130302598029450),(34,1080990366688329823),(36,4564091871487851935899350251733126),(46,34456821090471478885957638),(52,7896012694752607789190),(54,133605830647955),(56,116010826260627),(70,716156463526002742),(71,101167351931027),(74,12765709898993713274909),(76,10603716638),(77,133606099312735),(79,4361027586369179789662458217226332),(80,12282028127),(81,102816552321087),(85,963870386419859607),(86,106115422945440),(87,9335088449622281478239),(95,127008761110663),(99,586850076478031976435410927754),(110,117570471193471488694116358),(115,122407096840672632358789126),(116,12765628834200420605963),(117,999887088878067851),(121,1008909131405549702),(123,8892380109250009637039),(131,981886983952629915),(132,16040591424),(133,1053962170176192607),(140,14497276054),(146,37222846487516248237786056321920041104),(151,86441406115155032525709329),(153,302092129818918422061672448022),(155,6715263390865646919705),(158,435592337374115696117934906388251815641120),(172,106115221414045),(174,999886538719502471),(180,56825306493165181198278796),(190,15237528568874922598422),(194,3689623566207903137802),(196,194620672491619),(197,1819509227992186914),(203,8781690634856698331270),(204,1094498966815842487),(213,94905178327220524782141451),(214,111829918476942290041921591),(215,1342130966025822218),(219,1062978719642509451),(231,309521584070634995852744572988),(232,330784038566516348390735829134100243382298),(238,15089945614032249954338),(239,930969599633468175430514532391),(240,86441664338046867269173273),(250,1378133375436873746),(251,1378164162030886930),(257,511805451490984386646572047264784639655970),(259,981891931754774623),(260,1099011912359174291),(277,1139547609755197624),(279,1013416031379914905),(293,247607352773361932021327478808),(297,119861130018911),(298,1121520015226929305),(308,11585104750433446281258),(309,11585104750433446281242),(310,11585104750433446215706),(311,11585104749883086422042),(312,316949223900415307494430392345),(317,11437499272096421175318),(328,307039355139028683867243692060),(339,133056746578090),(342,106115490046128),(343,130856985010337),(353,76171477306280565729444016),(354,8523265060698026549423),(363,1540348726613663766),(364,1486246156249423882),(366,34458149445222359743397922),(369,1035947771666677855),(371,1089994819513278665),(378,15385134060407697850418),(379,1468229558448218118),(382,2711851),(386,1008911880251637793),(388,103366643605651),(390,1117021362931589240),(391,15705358563),(394,11419330894642318347098441393805727450726991675417),(395,109412288176132714901774413),(396,9335115465721481019580),(398,68010268631032906560807060),(401,138554573168781),(403,208),(404,1827024),(405,119860727365727),(409,1135026963469008991),(410,8966108532151749427295),(412,132505379938498),(413,116562259886225),(416,3547423),(422,127005875372207),(436,1080983767940464735),(437,1089990967195222111),(438,8966117539901095764115),(439,1089990970954121427),(440,981902380739747986),(441,8929210537651897253983),(442,999919524471029899),(443,1089990970954113170),(444,102816686727334),(446,123709756252314),(455,75264635291046463315312792),(458,68010268676079900903882912),(460,287236849568908836341021352023),(462,8633913996643820191879),(464,41875712504040264681224664593178812503),(465,299616552599009877521965965362),(467,12618090910408166268998),(471,119858445664351),(472,626472924366146531820641468511),(474,8191340775807120760979),(475,1035945572643422303),(476,999919526081716371),(482,8929224051203585302667),(484,1121515618656944322),(500,1008925627905581208),(507,16242262243),(512,122060287959235),(516,120960977616923),(517,1035951623514808467),(523,247616118703174372530829410332),(528,8302034752697057648785),(529,1139532216458084546),(530,235228254722648004269512531990),(533,68010268680575800996765841),(538,1139532215182966941),(539,129666223386726832070656022),(540,1121530463741853880),(541,16040878255),(543,9335137989766931824828),(550,20771540478413699246004402465329004624),(554,14630510679),(556,1892577),(557,1053945679448522926),(558,309519165997517732023195992098),(569,102816149790859),(570,1013428127349784723),(572,8375664079363223412871),(573,16242229475),(574,12953313375),(575,124804368777350),(576,309521583996843522005056110626),(577,76171255940846431783051478),(578,37178785865093753489162280),(584,1080981568917209183),(586,316947410622438425180156444710),(589,122058744193118),(597,13282160193960348811304),(599,1085498367583789232),(603,8892271984371414827160),(607,9335088449622214369375),(612,131406874632330),(614,1062978719843737770),(615,9298240006267698798731),(616,122106119917489474559557661),(620,940873120095352198417707663405),(621,8356830649921149777070621303963728),(624,1121530463943221474),(630,981871590386688024),(635,1071983716719779975),(644,103371422700298190545682454),(648,9335133471323024908448),(650,47690942998820664299965639487394152473),(657,9187564047075276095689),(658,1139543212648366256),(660,1013430877135978650),(663,2454451367624075714014158210203673),(664,767558189680284468151704805398),(667,792339658304779237058958262304),(672,1139547611231781052),(677,1675407238955417684),(679,11677712446),(686,136903694917815),(687,1053965466496540781),(689,106115221422141),(690,4237642504635109554163058745624980222785298480),(696,139100771729562),(700,103372086810108647520796694),(701,116009685147786),(715,15772287071),(732,1040432681274720431),(734,15643415502335595233342),(743,14351864145614343323654),(744,37783101309053563100954672),(745,14499438098204019736582),(746,1747451633954258978),(747,304559849242337851056201089046),(748,63143441521666653996857710992818012220),(749,999919528296767701),(750,1842027226129039394),(751,37783101309060161110409278),(752,12483674206),(753,309519165923712737481087778833),(754,3514655),(755,3547451),(756,981870484633411611),(758,3514649),(759,3547417),(761,67103463630890739849977990),(762,3383583),(766,103367622207080622914215958),(767,21269879215518799726556362588452765721),(768,9298276032309361516649),(769,12953297049),(770,1805998429110075426),(771,15938563407514948059198),(772,3187043),(773,20106865608529699711266043524177739793),(774,2596450521700091462463364203692094),(775,15100928145),(776,3186995),(778,26296202859679909463449626),(779,3055923),(780,3383607),(782,3449143),(784,3547447),(785,129206844448863),(786,37781330205425513064038426),(787,3416379),(790,113643749955257344559865881),(791,138554707230843),(792,129204361674891),(794,626472924366164548418442690754),(796,11843372707404541722672),(797,3547457),(798,3187015),(799,2028448957264014187361744988487686),(800,14647165200672710262850),(801,3285347),(802,14942313105852063088706),(803,15052993570294320398402),(804,3285353),(806,3318087),(807,14497276114),(808,120960977616991),(809,13577366650333239574576),(810,1117015865776586809),(811,1013426478418247825),(812,3449175),(813,6957492958207785945055953966006304),(814,3514711),(816,873798942822842463),(817,2842911),(819,3514715),(822,711649014735487006),(823,1035908187906162790),(824,1089951383434608754),(825,1080944184179867760),(826,1121523863114940586),(827,3383655),(829,3449191),(830,1080994768090874078),(831,139104932995265),(833,702641815480746012),(836,3416427),(838,128452869835063674763231274),(839,1116972981198831736),(841,9187460452737296728210),(843,604188189458434358556730048668),(844,16980476124),(846,7627077366491404415415201427030088),(847,111830250549877308759097394),(848,3449203),(852,1053922586415644778),(855,130870942632534542473691168),(859,657604719695413264),(860,11806479192865622130736),(862,1139547611231748280),(863,2596457951153752797660602337820734),(865,14430150806),(866,11585037196439035658266),(867,139104597278905),(868,106115422945456),(869,124524082349806706056069180),(870,15495841549745918820414),(871,10551929453568162258970),(872,15790989454925271646270),(878,136903694680181),(883,136905507012792),(900,684627416971264024),(901,963870386016215063),(914,792320313167227029267520159773),(921,9298248970029465772060),(924,1139516821147631786),(929,828762948696760467),(930,15643401986588910796859),(931,7896026205551489368087),(934,1139544861982597307),(939,8781686107067412504710),(941,1103503968993730773),(948,8633913959255793655859),(952,1753174),(956,129359785583222627934887998),(960,1139544862251368636),(965,1008885483583037465),(977,74962034856206089942163545),(981,1080990366889271354),(994,1116998270905163831),(996,128657894359163),(1035,131957100691567),(1036,1089999768120082543),(1037,1843375),(1038,138554170359931),(1041,138554170097787),(1048,14020088512500852293692),(1049,76473524289237686672859340),(1050,9335137998014409965762),(1051,121510599205058),(1052,1089999768187756719),(1053,9298249016208954138736),(1054,37222846517228019213263947220141637776),(1055,2629919),(1056,97019765291200619829477398),(1057,1117019166458388585),(1058,21269940117222110271084279698156814368),(1059,103366643826715),(1060,3449209),(1062,2535581007247608264864172291129373),(1063,96718234961208694821617681),(1064,1008908577219534875),(1065,133606435258599),(1066,1974494),(1068,15237587132713985097790),(1069,8781704123664945242247),(1070,2596450523211285630467598665105464),(1073,130857723322563),(1074,1094495670428688479),(1076,129205167055014),(1077,828762948495417479),(1078,101167351095319),(1079,132502896590993),(1080,711654509138894875),(1081,128657491705979),(1082,12617969311018801094687),(1083,12618090910408166268950),(1084,1085473625619234991),(1085,73449401725068866288173190),(1086,986376289995923603),(1087,123705729663121),(1088,9298249001915302977622),(1089,573075883791680383298180594422460832997414),(1090,7121289990348647784615),(1091,6862891406993494630427),(1092,995413179554291858),(1093,102816283074587),(1094,123708011438230),(1095,86441553801713007995387935),(1096,10551929453568162258958),(1097,1139547611231568050),(1098,1013424278857834649),(1099,963850593868234838),(1100,1761455),(1101,96718788228420168709439520),(1102,8892344075504450085024),(1103,316949224343168704206558650393),(1104,1085498367583994057),(1105,132506721845393),(1107,873801142584434822),(1108,15772377296),(1109,138553096355963),(1110,2580767),(1111,138553499058305),(1113,37783211917454912755327005),(1114,1134987379708313724),(1115,864771402066083904),(1116,123155101335686),(1117,837749804301860922),(1118,1085496716839837871),(1119,1139534415279964320),(1120,1013431426891784386),(1121,8302034753245873963161),(1122,1139534413803290777),(1123,1139534415615557826),(1124,139102919434394),(1125,139103322202266),(1126,123709286916290),(1127,1135024764445753439),(1128,981902378725531702),(1129,122060556427459),(1130,2596448045819606847137318319734806),(1131,299616551602750575809202159648),(1132,235228254538158044434768535574),(1133,316932297130984129881297854486),(1134,1035943925121343635),(1135,10588710352276196474902),(1136,2810143),(1137,1906764406486890646808698917437462),(1138,3383639),(1139,3088727),(1140,2547999),(1141,9150404784419448447030),(1142,819735405792378934),(1143,3416445),(1144,1071953480082710663),(1145,76473561182700542774075563),(1146,8301854576272678551606),(1147,1035927981598785670),(1148,14315123807345938333762),(1149,1004405532986228875),(1150,309519165923762277076787503121),(1151,284754923422195782868470538262),(1152,1139547611231617208),(1153,1040455770951762054),(1154,136905506881689),(1155,103366643826827),(1156,1008909132345000070),(1157,842260551895662682),(1159,129758144192687),(1160,1818799),(1161,1085473625686343855),(1162,2474738716595103508243006213111830),(1163,1139547611231699122),(1164,11437373169657520111647),(1165,138555109933185),(1166,3416411),(1167,309521584070634995852476137528),(1168,1135030815182258288),(1169,1139547611231748312),(1170,136352327802993),(1171,9150422813659485626426),(1172,136354475286641),(1173,136354475802753),(1174,136903694721208),(1177,2535585959914422760512856770478109),(1178,7969862735736417230984),(1179,65893320123491518516396171),(1180,102266259619903),(1181,117660831694943),(1182,127005875364010),(1184,1134992872366907451),(1185,86441664356074460052430873),(1187,105564794503231),(1188,130857387450534),(1189,1117012564959494239),(1190,1117010365936238687),(1191,95667310641286),(1192,129207784300683),(1194,1053965465825370211),(1195,1008926173767655451),(1196,10551947470165694996502),(1197,9150670558927857172656),(1198,136355549806721),(1199,316949526353262664134387187738),(1200,9150548930945954291766),(1201,842274297670213779),(1202,1085498366644265136),(1203,3481969),(1204,131957100232815),(1205,1135030266030686301),(1206,138554573168849),(1207,1080987070167130256),(1208,9187451429043555246234),(1209,122056529403927),(1210,3383667),(1211,2535603292888287698282355087573024),(1213,2596450523211064242517116386263096),(1214,9298244511517399384240),(1215,12550873242),(1216,14056963983500848717912),(1217,2596457951153937292122937868648504),(1218,999919526350160031),(1219,2332712332674627857776404397793306),(1220,123709756711122),(1221,247607956756593337525648572422),(1222,711652309847171095),(1223,3416435),(1224,8191345281055680061599),(1225,132506051051714),(1226,122060556427347),(1227,309521584070567438007828676663),(1228,113643749955255696299327544),(1229,130853629116459),(1230,130853628108839),(1231,1071985916481241263),(1232,1008908578830344243),(1233,139104597278781),(1234,139102985822269),(1235,1139544862318485724),(1236,12215107647),(1237,1139547611231772903),(1238,11585073225236054728730),(1239,1094496770007458005),(1240,1103514963975757970),(1241,1013416029702013078),(1242,132506252443864),(1243,130853629116465),(1244,1139544860908855483),(1245,1080959577744744497),(1246,2028404380540865417948601748922374),(1247,2535603292888287698282354818940957),(1248,1925342),(1249,1925215),(1250,12885680192),(1251,1843345),(1252,108203104102101054196080678),(1254,15503966416),(1255,1013426478418231360),(1256,1013431426891710658),(1257,7084252354570109820987),(1258,995414828352340162),(1259,824256600088977543),(1260,1103501219409232066),(1261,1013429227600052418),(1262,1121520016837673154),(1265,16712007896),(1266,113643749955257344492765209),(1267,9187577558973267247304),(1268,1071985915675852939),(1270,1597535),(1271,1794223),(1273,16175186145),(1274,136904768463032),(1276,1053959971152937055),(1277,96718788228420168440864793),(1278,13872496542763753201720),(1279,12953452704),(1280,1004399485672153223),(1281,1094477526070509718),(1282,1013428677173059743),(1283,9335151511563212128460),(1284,1085473625686147217),(1285,1013431976714641568),(1286,1085498367919333552),(1287,133606435250386),(1288,999920078253924565),(1289,1035947775424774239),(1290,14631485535),(1291,981902376712265752),(1292,139101174431904),(1293,1080983771698561119),(1294,1094477526070411414),(1295,133605831188693),(1297,15772401872),(1299,1139544861244612796),(1300,6936818046012461818031),(1301,86441406115155582617075737),(1302,1094498968359362743),(1303,708167594684214036332414230550),(1304,1013429226861772953),(1305,8302034753246612430993),(1306,129205167063215),(1307,2596450519885927888721682251628570),(1308,1099011915513651410),(1309,136905573990589),(1310,123709823844512),(1311,1974497),(1312,14698561690),(1313,1013431976647418013),(1314,16443203754),(1315,86441664356061815668711446),(1316,711654513233231905),(1318,1099011914909311159),(1319,999901932352168093),(1320,12654745688531666354198),(1321,981904030141407387),(1322,11812593834),(1323,765698258651717771),(1324,1139516820946149533),(1325,15348267597156242407486),(1326,1826990),(1327,136905506832567),(1328,134705208361089),(1329,1139534413803561113),(1330,9187577559523492823249),(1332,134703195054263),(1333,316949526353262663584027328538),(1334,10588994098295986184221),(1335,2596450519885927753594450164989974),(1336,1013416579323601041),(1337,10603733055),(1338,123708011675801),(1339,1067482319538602192),(1340,1121520017039089872),(1341,58639691477383589835980938),(1343,1139516821147566234),(1344,16175161566),(1345,986391685037965469),(1346,1080983764786307162),(1347,21269940117223319196903894327599956000),(1348,12550750362),(1349,124524082079557739037982752),(1350,136905506881729),(1351,16980345011),(1353,1139547611298758872),(1354,1139544860841705629),(1355,846779546028187787),(1356,1139547611097522392),(1357,1135039056150757441),(1358,8929224051753676882132),(1359,1139547611231781084),(1360,129207784399023),(1361,16175055023),(1362,1089994819580379341),(1363,1990851),(1364,1139547611231772898),(1365,616564568016516616730908983448),(1366,11437373169657520209951),(1367,72846082666534654858248352),(1368,284378989985809742634159955213967892797199856072884258),(1369,1139544312227045589),(1370,999920078253678751),(1371,9298244509318174605513),(1372,106114683740217),(1373,869297544366366874),(1375,133606502392039),(1376,15237587128865694400571),(1377,101167352135815),(1378,1949855),(1379,1121530462130938039),(1380,1925345),(1381,1094477526137757862),(1382,15503909072),(1383,1433759),(1384,122060556427291),(1385,2821343737367136939397154036882859406460911648),(1386,138554573168861),(1387,86441553801710807428620317),(1388,133605831123122),(1389,101167351980179),(1390,999917878961758343),(1391,123617277192009961460531234),(1392,1022417731398590602),(1393,1094496769738989781),(1394,9003105606939157643476),(1395,1103503969262198997),(1396,1013431975707648145),(1397,130853696299047),(1398,139101174235289),(1399,136355549028417),(1400,130857386713127),(1401,14899658806),(1402,1094475876803010707),(1403,12282282134),(1404,1121528814340202722),(1405,2596450519885927753581254414647318),(1406,136905572950073),(1407,136904701657289),(1408,1121515617918664857),(1409,1121502421899804825),(1410,136905372664009),(1411,1094478076094898346),(1412,792320315380849830561017430048),(1413,132502963740842),(1414,139104597278907),(1415,139104932823227),(1416,16711819465),(1417,136905506881719),(1419,916112505551912728359462428722),(1420,869298093920854161),(1421,1094478076094898330),(1422,136905506832571),(1424,1117024664487215319),(1425,14698619093),(1427,139104932790425),(1428,16443203738),(1429,9335110970918752026818),(1430,132506923581645),(1431,8265136760399987286172),(1432,1085473625350602846),(1433,61149538730270516198377172069474222188),(1434,136905507012824),(1435,869298093987979421),(1436,133604757094517),(1437,1094477526137757831),(1438,132504104591520),(1439,8892389113699478601922),(1440,100617260572822),(1441,1949915),(1442,1925339),(1443,8191345281055881117843),(1444,21269980570614019579738161400655380502),(1445,14765744282),(1446,1071984270166646919),(1447,1892567),(1448,1949911),(1449,1974431),(1450,139104395952333),(1451,14765744211),(1452,1067469673946742978),(1453,869298093920878737),(1454,130857387212899),(1455,130857386663975),(1456,139102986404025),(1457,15101231298),(1458,123708078669952),(1459,139104932790456),(1460,139104932954300),(1461,76473745582605978566148256),(1462,139104530170044),(1463,139104530301116),(1464,316949526353262664134387122202),(1465,1117015867252736089),(1466,1121520016837714114),(1467,104575551798932480008347677),(1468,75264635363083714307678358),(1469,1135028616763613340),(1470,139101174423712),(1471,1053942376617959478),(1472,1071986469458272395),(1473,1116992773347090489),(1474,1058448728716075162),(1475,130853696299051),(1476,777498282251527994027333345306),(1477,1058448728715903115),(1478,837769594638655542),(1479,1013431425616593053),(1480,133605831155925),(1481,1058449279075868826),(1483,12214722614),(1484,1099011913835569335),(1485,134156727763133),(1486,123708011438234),(1487,981904030141407378),(1488,136901748514982),(1490,8781704123664878059658),(1492,133603280773290),(1493,123709823656081),(1494,828762947891437703),(1495,1040432681274515591),(1496,8302034738949739716753),(1497,106115221422237),(1498,130857387704359),(1499,136905506963643),(1500,103366643761299),(1501,15503966383),(1502,130853629149223),(1503,1892447),(1504,1835103),(1505,76472749431397802879500442),(1506,103366643630227),(1507,1974367),(1509,39549218670807278602484160939921170454),(1510,109417084843005536044335178),(1511,1080983769819603056),(1512,75263934305757314929655965),(1513,873796744135131270),(1514,133605831172311),(1515,102816082509963),(1516,1040432681274695830),(1517,1121530463808970936),(1518,96718234961208694821560337),(1519,2332712332674664764775350698975254),(1520,9298248963432396005392),(1521,8117414155484147122209),(1522,120407261962379),(1523,1035928531287326854),(1524,76473561110659443088392348),(1526,139102986576077),(1527,37783101309056862575353898),(1528,127244165443939071876202552),(1529,1139532766213546138),(1530,111829881506892948957519927),(1531,8966135553199758000274),(1532,130853629149233),(1533,1085491220019667089),(1534,1099001468475031666),(1535,14967029846),(1536,235234903999123324367959957521),(1537,68010268703105896043249821),(1538,8302034751048125776029),(1539,1121517266514739295),(1541,111829918476951087208980530),(1542,1085473625686270112),(1543,132504104624303),(1544,1071983720075223175),(1545,9335174031211019157688),(1546,68010268698595699346112665),(1547,1008892086827098173),(1548,133605830893746),(1549,13577348635934797389872),(1550,1085464278964977830),(1551,9003105605290091569330),(1552,139104530170013),(1553,9003105614084372316335),(1555,12550873258),(1556,995415378779332754),(1557,1139534413803233425),(1558,11745444006),(1559,1008893738108371002),(1560,123705729687702),(1561,1139542662825083065),(1562,1139516821147680944),(1563,139104932954299),(1564,8302034753247082201177),(1565,136355549880529),(1566,134702523932838),(1567,999920627808395477),(1569,981890832444678234),(1570,8191029988944757440598),(1571,1053968771004096598),(1572,8302034753245873905809),(1573,1139547611231649980),(1574,76473450493255290010960048),(1575,136902151209120),(1576,72846562277375322143342768),(1577,1139544311153205436),(1578,1085497268340654256),(1579,1139543212648169648),(1580,1053944577587634200),(1581,1121528264047132851),(1582,16980476089),(1583,8634112134683976319087),(1584,931043344366755122988932988984),(1585,12685074598),(1586,75263934305763912670789792),(1587,9335065932723253690513),(1588,1071908392521834535),(1589,128657893859451),(1590,131956428775549),(1591,8597191663976556691608),(1592,133056612221051),(1593,128657893843035),(1594,9298239962829606625341),(1595,102816619372694),(1596,2596420804489170945546541353656342),(1597,443221224191894808172691939354),(1598,1008893188419747873),(1599,8043744286519219970071),(1600,130857454854339),(1601,601704753445912548736354107530),(1602,981871590655615111),(1603,981886983952621703),(1605,316947410733078338533331492890),(1606,14966013982),(1607,133603280773274),(1608,708130115437997659825648148505),(1609,1053944577990287390),(1610,1139544862251368641),(1611,1117021365079072888),(1612,16309305533),(1613,2596450523211174918477959016202296),(1614,134156727894211),(1615,1053944579600900150),(1616,106115422748825),(1617,1135035759562022942),(1618,7158165463548002771082),(1619,1139544312495554748),(1620,65893393987040002270527634),(1621,133055538217083),(1622,1089990966792642584),(1623,981886985562972214),(1624,139104932790455),(1625,1139547611231649985),(1626,12654876294568583880726),(1627,284753715345052498618726211606),(1628,100616052662407),(1629,139101174423728),(1630,41875712504037242514240571760792027196),(1631,9335065933273680707744),(1632,127008761045158),(1633,127008761110703),(1634,76171477306278366437310639),(1635,1053968771272532058),(1636,76171477306278366437449903),(1637,1008892080652804121),(1638,94905289075238411090255901),(1639,131956832206959),(1640,133055940870267),(1641,139103322202322),(1642,981871590654828571),(1643,9335146978823103701131),(1644,981890280138301504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2241822,get4 s2241822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2241822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a28bc0f9168d 0x2bc25f451981fa 0x3e42058404815f 0x14644698bc10cc2) (w 0xee207cc045087a 0x2602205c045087a 0x164c25184710732 0x19bc338854709ae)) (q (w 0x19cc44b868f0d52 0xe662d985ad116a 0xe641b9c0fd06e5 0x120c02280a10816) (w 0x103404d847b015e 0x17cc09f40af81f2 0x28421e80af014a 0x206c4a740af808a))) (q (q (w 0x26c05083731782 0x11421e83b9008a 0xdd41da8c448137 0x26c1cb80a5079a) (w 0x1140508bc1087a 0x2f9a04dca15015e 0x10f404d80a51222 0x4f2022c0450142)) (q (w 0x11204dc5bb0b5a 0x2fb44ed4045978e 0x276c1af864e8143 0x2b3c3b740a5919a) (w 0x1165df8044815f 0x3e62dd85ad1691 0x14da09ec1791389 0x15142d2827d052e)))) (q (q (q (w 0x1a5431d88490ad6 0x4fe2dd85ad0d36 0x1d521afc0cd0805 0xd7446643738886) (w 0xc9c21e88d30ca2 0x151c1b9435d9782 0x11321b9c8cf1102 0xe8425187ef132a)) (q (w 0xd0c2488331087a 0xdcc4678bc1064e 0xdce1ae89f9129a 0xd741b98bbf076d) (w 0x26c44f34373968a 0xcf45df865106ca 0xc9c5ba88cd0686 0xdcc1ae843d11a6))) (q (q (w 0x2b9c503435d9782 0xc9c1a188cd066e 0x2f0421e88d306ba 0x1e321aec43d1382) (w 0xd96022873d0882 0x302a1b9c35d0655 0x25d4424849303be 0x143434886950cee)) (q (w 0x135c17184a308e2 0xcc41a183691642 0x16b408583f706e6 0xd941298bc10b6e) (w 0xd741b5894b0a8e 0x1e94220873e83bf 0xccc2cb81de86eb 0x188c103439986ba))))) (q (q (q (q (w 0x94c5e083c713b6 0xed65a782528743 0x4f427643b786ba 0xd945e08241047e) (w 0x23341b083b2827b 0xd865e0843d0802 0xd8400888f10d85 0x10f42678401119a)) (q (w 0xebc5e0834309fe 0x1acc4b3851303b6 0x10f4233813d0ad6 0xe8412985b70b5a) (w 0xcdc1db82e30946 0xccc2a381df0662 0xd0c1b4894b06d6 0x77e1ae8bc10732))) (q (q (w 0xed41b0c75b13cd 0x2c444da8401119a 0x10f40ef83cd14f2 0x77e1ae82531782) (w 0x281a103c009040d 0x23341ccc43d0eb6 0x81c0ef833713b6 0x2f041b9834304a6)) (q (w 0xf2c595437386ba 0x2f0421e8465078e 0x15144d182688743 0x21241ba856b03e2) (w 0x1a6c34a813f0bce 0x134c26a81a70a1a 0x16cc2db85ad0996 0xcc427f836506d6)))) (q (q (q (w 0x28445f813d0282 0xedc17184a308f6 0xe841a183691296 0x94c0ef820706e6) (w 0xec209ec35d1782 0xcf4050813d076a 0x81c1b983a10686 0x2f041ae825303be)) (q (w 0x4fe4d788cc827b 0x23320efc98d0e8d 0xcd2134c3371066 0xcac19ac13d10ca) (w 0x29619b80a486bb 0x94c1038bc106ba 0x230209ec13d066a 0x2f0422f843d0802))) (q (q (w 0xc9a19ac327027a 0x2f0449d813d1182 0x27c1714335866a 0xfdc5e383691642) (w 0xdac4a5840d0216 0x94c17388c70666 0xcd45e0813d040e 0x4f418f84ca8217)) (q (w 0x276c61f42e389fe 0x2b3423d82e305de 0x42c09e8207087a 0xcd45e0825305ce) (w 0xb8e61f88cc8217 0x2f0421e810b08be 0xcd41038253027a 0x16cc2d689828217)))))) (q (q (q (q (q (w 0xcae19a832a85cf 0xcac22f8ae31199 0x4f45e0843d0216 0x42e19a820704a6) (w 0xcac46683890c9d 0x94c103810b079a 0x42e5e0813d066a 0x16ec41d8c7511ad)) (q (w 0x59c4e2815b0282 0x1eca09ecbc10216 0x81e4158735130e 0x94e0a881550dad) (w 0x20ec40f88fd0ffd 0xcae399854717c2 0x1cb426b84a305cd 0x25dc1468c750e5e))) (q (q (w 0xb9e2d985bb0656 0x1cc441487fd0822 0xcae39886f502a6 0x2f8437d89bf0dad) (w 0x11d2199c5b30b76 0x2760858bc1013a 0x14ba199c3330df1 0x21446c433583c6)) (q (w 0x42c21e8adc86bb 0x27140a0835c86cb 0xd765e0810b02ce 0xcd619383310669) (w 0xcc40f1863917b9 0x5842334369864e 0x27b421e82e286d7 0xb8e1938bc108be)))) (q (q (q (w 0x271219ac3351029 0xcac413437388fa 0xc9c5e083450686 0xda417388208657) (w 0xccc0f188450c02 0x16b45c182530656 0xcc402285b70b76 0xc9c5e083450686)) (q (w 0x29419342538166 0x2082052c9ed1782 0x21143008369066a 0x16dc2dd85ad03c6) (w 0x2cc5c183270662 0x59c23342e7808a 0xcd64ed84668667 0x1bac37d84110dad))) (q (q (w 0x56c195825305ce 0x2f041a2810b0282 0x1140598b83064e 0x19cc075832a84a7) (w 0x2f041a1810b087a 0x55417340eb864e 0x27c1f6831485cf 0x1bec37b8be10de2)) (q (w 0x1b9437986eb0dde 0xd1417386f90db6 0xd0c05283f71642 0x3aa04fc3271782) (w 0x27c4ed809d06ca 0xcdc0228b8304a6 0x2941fb8b2113da 0x2cc1938bc10686))))) (q (q (q (q (w 0x2f0419b89da813b 0x10f4199409f864e 0x23f2059c10b1782 0x1c0c36a87130f8a) (w 0x1bf438c870d0e22 0x42c022815b02c2 0xc9c5e083450686 0x271404e8467138a)) (q (w 0x2f044f6809f0166 0x9a204ec2e3087a 0x27e5e083270686 0x2741a183370731) (w 0x2f04193846305c6 0x2f044f68327119a 0xc9c19b843d066a 0x2761718bc113da))) (q (q (w 0x211422c84a31425 0x16dc2dd85ad0282 0x114468823f0662 0x11541a286e903c6) (w 0xc9c5e083431436 0x1c9c5188c0481d7 0x10f41b488fd142e 0x11543e587e31782)) (q (w 0x281c1c888be84a7 0x3ac12987f30852 0x1144688337047e 0x1ba41a18a1b0fd6) (w 0x1f2c5e088cd068a 0x1fc41b9832708aa 0x27622a810b013a 0x2941fb8acf1205)))) (q (q (q (w 0xf341b2810b008a 0x1bf2052c09d1782 0x213c15f823d051a 0x16b4329869b0c76) (w 0x78c19383310b76 0x94e0d888f681d7 0xd0c19e80a506c1 0xf3421e89ed119a)) (q (w 0x296193809d1782 0x42c0ad8b8f180d 0xb8e5e08327067a 0xc560f181531099) (w 0xc544e2847d0215 0x2743e582e30e4e 0xd0c50d83450dd2 0x1f8c3f583271782))) (q (q (w 0x18d2171c455014a 0x1f2c17187f3118e 0xd0c19e809d014a 0xc9c5e08455066e) (w 0x207c2f187b0813b 0xda438a40a58dee 0x1b82171c6f7103e 0x1654329828303c6)) (q (w 0x1ab435988ef12ce 0x16cc2d685470ada 0xc5626b83270662 0xc5437c83690e2d) (w 0x176a18ac0451706 0x10f44f682ef13b6 0xc9c5e0833d066e 0xa0c07c432b813a))))))) (q (q (q (q (q (q (w 0x3e636a86e1047a 0x2302199c7db05dd 0xc9c0858bc1015e 0xd8c59c40af813a) (w 0x109409e88d703de 0x271404283c3051a 0x59c39887130f8a 0x16ec0a0815b02c2)) (q (w 0xcac3f6809d0216 0xccc0228797104e 0x248419b833d0686 0xcca09ec3271782) (w 0x2bc19b833d135e 0x2f041a1843d013a 0x8fc1b94335864e 0x2f041a187970216))) (q (q (w 0x1eba1b0c045064e 0x20941b08997130a 0x10f4490813d066a 0xcac3f6809d0216) (w 0xd0c0228797104e 0x1eba09ecbc1064e 0xe8c5e181f101fe 0xd8441285450716)) (q (w 0xccc09e809f140e 0x1fb441387db0f2e 0x2740858045087a 0xd0c19b80af0656) (w 0x4f61938bc1067a 0xb8c18a89970f59 0x4f41938bc1068a 0xcd611f832b0ee2)))) (q (q (q (w 0x1b5437e815301d5 0xd960488c3086c3 0x10f4469813f064d 0x4fe057809d1782) (w 0xda64e287c506d1 0x2e0c493899705c5 0xc9c5e08345066a 0x1141958771027a)) (q (w 0x2cc50883e6866b 0x2bc195809d087a 0xdd61938bc1067a 0xb8c4b083150f29) (w 0xdd44e28b83066a 0x2f041a2832b008a 0xb8e09f813d064e 0x42c17181611829))) (q (q (w 0x234c5e08327066e 0xb8e057843d013a 0x4f438b837506d1 0x1be441080450f36) (w 0xc9c5e0834505c6 0x233428b868f06ca 0x14645e0832705c6 0x10f404e88d30216)) (q (w 0x2bc442242e3815e 0xb9c0aa8c010a06 0x16dc2dd85ad03c6 0xd1437d813d0662) (w 0x20bc12083271782 0xb8c3ce832b0ee2 0xdd44e242e7808a 0xd94171871905ce))))) (q (q (q (q (w 0xb8c4668517116a 0x42c28c8bc1064e 0x2bc21e809d11a6 0x274085843d156a) (w 0xe7c13d42e3815e 0x15b438187150e0a 0xb9e02285ad13ca 0x212417382070f35)) (q (w 0x1dc431986370c32 0x33407f8b830136 0x27140a0815b02c2 0xe2c05984671786) (w 0x233404f85450722 0x4f417188d3140e 0xcdc1a18345067a 0x1145e0843d015e))) (q (q (w 0xcac04e83270216 0x20940428bde8137 0x1e5c38987af18ea 0x42c0ad8141008a) (w 0xd84388409f9782 0x3ac3b4835c8167 0x2cc04280f903c6 0x56c0a0832b0ee2)) (q (w 0x1e0a059cbc10216 0x2cc3ca86df0bc6 0xc9c1988045014a 0x21447f40a58282) (w 0x1c643da882d0e6e 0x56c04f80a50f3a 0x11419587710216 0x27e4608c06808b)))) (q (q (q (w 0x2f041a283430089 0x27a022c13f064e 0xd0c04d809d0fb6 0x174204fc3271782) (w 0x1f643d089bb0506 0x106c4668acf0fc2 0x274198810b081a 0xc9c5e083450686)) (q (w 0x301a04fc045013e 0x10f4022809f11a6 0x42c1b9809b013a 0xc9c230813a808b) (w 0x27408580ff1782 0x11407f8407087a 0x11604e810b087a 0xcdc1a1833d0c69))) (q (q (w 0x10f4469809b064e 0x11404e8bc1083e 0xf7c0578466808b 0x10f404d804502c2) (w 0x2622022c10b1782 0x270c022409b86c6 0x2763e28784808b 0x27e2e485c31051)) (q (w 0x2962e185c5104d 0x2be0a681470dad 0x2ce02280e507e9 0x1d2a075c9590cc6) (w 0x2c2207cc70f0f16 0xa7c627410b806e 0x1d240a38728827b 0x1c1c0a18740827f)))))) (q (q (q (q (q (w 0x52c37e42078e46 0xdc63d81d085c7 0x1fc42041d1808a 0x742173c04513f6) (w 0x1f020e8c28701b6 0x20ba18ac5c50b8e 0x51c171409f813e 0xcae2af880a85c7)) (q (w 0xcd61a7817708d5 0xd0e4928aef0f81 0x1ef439581470e95 0xd860f481d686bb) (w 0xd9602288df0259 0xda626f84f51419 0x3aa1b9c2e9165d 0x21c413543758b1e))) (q (q (w 0xf2c46343998b1e 0xe865c182c0873f 0xb8c37f81510e35 0x29404f4207840e) (w 0x29654b887a813f 0x280a171c0f10021 0x3042053c195014e 0xb8c05241958a0a)) (q (w 0xcac40840a5952e 0xc5454d87c685c7 0xe8e0d88010862b 0x220a1d7c31f121d) (w 0x31b440843b1847e 0xd3c0b2846a8767 0x1c6c0a986d8869f 0xede5fc82c0876b)))) (q (q (q (w 0xee6388858b0e19 0x28da1e5cb7f0f19 0x96448943e7808a 0x2c6c0198b0687db) (w 0x2be05783b48803 0x4c2096c0450259 0x1141fa4131808a 0xfce02283f2876b)) (q (w 0xeb21d5c0450755 0x1141d443ad808a 0xfd602283f88753 0x247a1fcc0451265) (w 0x1145234403808a 0x102e0228a6e880f 0x217220dc04510b1 0x1143034425808a))) (q (q (w 0x110602286cc887b 0x1b42221c04514b5 0x1142de444d808a 0x118e022889e88ab) (w 0x2bea235c04514d5 0x1143bc4475808a 0x120e0228ac088fb 0x2dda248c0450a9d)) (q (w 0x1142ef4493808a 0x12560228494897f 0x782267c0450c19 0x11435f41e1808a) (w 0x143602285e089db 0x257a0e7c045039d 0x1144a14513808a 0x146602287448a2f))))) (q (q (q (q (w 0x31a2297c04517dd 0x1145b84537808a 0x157e0228c8a8a9f 0x32f22c9c0451935) (w 0x1145174597808a 0x16ce0228c908b5b 0x25ea2dbc0451661 0x11416b45bb808a)) (q (w 0x126e022849a85af 0x31e22dec04511c5 0x11456945d1808a 0x176e1708c9c808b) (w 0x1cf22efc65d0755 0xea20efc70b03be 0x2cd22f0c5af14a2 0x23841d645e38966))) (q (q (w 0x231c4ee85e28be7 0x178e2a685db085a 0x18062fb891d0769 0x181e0968959110d) (w 0x15da306c81b0921 0x2f6a311c251187a 0x2a231ac251187a 0x18fa31cc0050016)) (q (w 0x4b202fc37b00be 0x15e03d80bb00ae 0x14aa03dcc0308cd 0x244024437b8b3e) (w 0x3ec5c540498192 0x18fe19e889481f7 0x193e233834f171d 0x7da328c3011151)))) (q (q (q (w 0xea230bc54b0c2e 0x21dc3dd466191ca 0x8e60fc82388cdf 0x2444338c4490f79) (w 0x239c4f24673928e 0x19ca2fec5fd0a8e 0xf9a339c76b159e 0x8a21f3c58706b6)) (q (w 0x19de2df861d176a 0x19e64958b69115d 0x84c34c88370aed 0x22bc49586878432) (w 0x19e619486790f6e 0x32940e58093126d 0x8341098c63046a 0xd541ad8bfc8127))) (q (q (w 0x9ac11083a88d17 0x18ec2f386590572 0x1a2c24986690cca 0x1bb40a980930f1e) (w 0x1f941c7877503d2 0x202c3e985af0b56 0x103413e81db0b9a 0x1cac3fa80db041a)) (q (w 0x114c10985770776 0x84c11582ef0642 0xa6c21184350f4e 0x149c3e985a30b42) (w 0x202c2df8523115e 0x156c49586790b9a 0x168a049c8af1256 0x22bc4958a610d0e)))))))) (q (q (q (q (q (q (q (w 0x2c9a049c0930fa6 0x15e2110c7d31602 0x3264152860711c2 0xeec18785a5161e) (w 0x16bc2bb8bdb071e 0x1c3c3f280810fea 0x3343008a2a8457 0x103407587a70ae2)) (q (w 0x84c10585a50d16 0x2040a58a610456 0x113c3f2874b0fea 0x884387845308ae) (w 0x173440584e509be 0x24ac2d785ab0f7a 0xfd2049c093115e 0x156c54940eb86b6))) (q (q (w 0x156c62e85768443 0xae633183f48457 0xc52049c4490125 0x1ef218ac8af147e) (w 0xcba190c80b0b9a 0x28fc1a144938126 0x173419945239256 0x16a2199c321139e)) (q (w 0x156421484e71476 0xc8419e83370666 0x13e42494315862a 0xcb42918315067b) (w 0x141c24843158126 0xc562d78315065b 0xc5618a84ff0925 0xc82214caa30921)))) (q (q (q (w 0xbac4c9834307b6 0x124e18a809305ca 0xcca273c1ef04dd 0xc92199c321066e) (w 0xc841ea8333065a 0x24c2d7833d0686 0x9b2049c493062a 0x2720e1c1c90386)) (q (w 0x10b45aa409d9706 0xc560f885e08393 0x5960b2865708d1 0xc86218817108cd) (w 0x2a2a192c8690921 0x108c2d2432d8836 0x9b6456826c8667 0x1f3c2a2835b099d))) (q (q (w 0x114c2278a650f96 0x1f742388585065e 0x146c3ec8c5f1246 0x1f54539822b09be) (w 0x24006800f0f6e 0x19ca006c4f90126 0x299462e400f94e6 0x8ae19c85590aee)) (q (w 0x8aa19bc6070f49 0x16b419b400d801a 0xc9c54c800c8457 0xcde2798808801b) (w 0xc6626f88630631 0x236a006cb530019 0x15da19ec07f0296 0x52c1734343984e))))) (q (q (q (q (w 0xf0c04083a885cf 0x74620881d087ab 0xc4c16c82fd035d 0x2cc1fa81c1005a) (w 0x179c333826f04d6 0x39429c86a50d46 0x6be0a58a2a8167 0x18ec1a082bd1116)) (q (w 0x19741d641c18296 0x8143a18c8284d7 0xbd617a844285b3 0xb3a17ec2191735) (w 0x7821fac2931452 0xa5458c449381aa 0x148e357843c8a37 0x9e202ac02100a9))) (q (q (w 0x2444248453981da 0x161641f812c8ab3 0x1b9a2d0c21313e9 0x106c36545a984b6) (w 0x16b62bf84d70b8a 0x2b6403783ff06e1 0x80464c82770a86 0x178658089008b9b)) (q (w 0x232a303c1611189 0xf7419a466381fe 0x19ce62488c7066b 0xeda33cc0cd12fd) (w 0x30b21dbc1b30a02 0x156c3c046878326 0xa6c52285a28d1f 0x1a6e0f38b0a8d2b)))) (q (q (q (w 0x79c351c25b0d91 0x1a5626f86948d4b 0x26e429f82091111 0x222429f46af8ae2) (w 0x1ac61048201191e 0x1bc1b846b38b4a 0xc3a1fec38907fa 0x25f235fc2750366)) (q (w 0x159c0d646c189f6 0x1884045887504f6 0x199435086590cd2 0x28c3c1456786b6) (w 0x161c3dd40a3806e 0x26643c946658f86 0x1132334c79b0b92 0x7144c545df8bbe))) (q (q (w 0xb0402b81a1002a 0x13b200ac131017a 0x175202bc57d0a8e 0x51c39240bd851e) (w 0xaf20d0c12b14e6 0x161415e4015802a 0x15ec1878a2c89db 0x6c40d98acb0322)) (q (w 0xfe60a383f88b0b 0x113209fc13f0f75 0x31fc3a446c389de 0x306a365c3a70756) (w 0x7c4235432b8656 0x124e53684928d9b 0x2621fac24d07e9 0x1fc2e846d18562)))))) (q (q (q (q (q (w 0x76c4cf46d3806e 0x1df401c8c708daf 0xa7429c46db8892 0x1b862da84908a73) (w 0x31c40d986950c5d 0x1b6c40646959956 0x574485813a8db7 0xa5c53a87f48dcb)) (q (w 0x267c34a862f03da 0x161c6558c710a02 0x2912023c0470db6 0x8c06546958366) (w 0x8e0bb88c71462 0x8c36d85870fe9 0x2a3c1d78c27041e 0x161c3e780470dd6))) (q (q (w 0x6cc13a862f0db6 0x18bc14d8cab18e2 0xa6c65540239956 0x140436b40478c5e) (w 0xb021d7ccab18e2 0x14e4319872902a2 0xcf411187490c32 0x6340fc878d047a)) (q (w 0x11c13a81ef10d2 0x161c31785b50b56 0x32ac63881b30db6 0x11e1d78023195a) (w 0x79462182af02fd 0x144453f8a8f023a 0x14044cf873903ce 0x8c02386650366)))) (q (q (q (w 0x161c638862f1956 0x8e2da84910db6 0x1ef2023c83718a1 0x9d6387874b0296) (w 0x201a157c44f0045 0x5c4632433d92aa 0x1ee21d7cb8f15d2 0x11444c845398cde)) (q (w 0x199660b87bc8c5f 0x253a266c1b30999 0x2b0c11a89070612 0x9341fa829303f2) (w 0x19be2df8b5087eb 0x287c29d83fb15c9 0x306c241869087f7 0x86c2cd80c68a77))) (q (q (w 0x8d40bf806700c6 0x440fd8adb011e 0x31e040895880c7 0x20420fdc1fd1681) (w 0x307c2d2459b8b4a 0x2044668855503fa 0x1e9c2c787f50b06 0x160c40882a107ea)) (q (w 0x15ea36bc3f50f4e 0x326417e830f1702 0x132e2df84ca8db7 0x149c0618135096d) (w 0x10e456385b703ce 0x132c19b45278b7e 0x201c01b847b0b2e 0x8d422785270db6))))) (q (q (q (q (w 0x83463182190b72 0x16fc13e82a1053e 0x132e1fa824d0f4e 0x13c4293c0370ba1) (w 0x174622787f48b2f 0x2dbc1d945978b2e 0x1e409a874b0b2e 0x7f42dc8235100e)) (q (w 0x1d2a36dc1411016 0x165e03c81350b2e 0x156c1088929046a 0x165a373c1410b46) (w 0xcac40745978282 0x8d40e58c5b09a6 0x14644b38597046e 0x13c437388110766))) (q (q (w 0x202c2df880708f6 0x174211bc1db0db6 0x266c137432b92b2 0x189c22787f501ca) (w 0x4d43a5832b0bee 0x16e45ec81ef00f2 0xb440a082370322 0x9342658913055a)) (q (w 0x1b5c1fa87a70b7e 0x9f414f85d8846f 0x32ec16788110766 0x7f441c44cb849a) (w 0x9340c885b90c62 0x203c65883b28bb3 0x17644038c1b0b2e 0x21ac04780c31172)))) (q (q (q (w 0x259c126823709aa 0x1d2c03c832b0bf6 0xfd43d38141026a 0xc7c09340c39016) (w 0x1d403384eb0646 0x18e40bf80a900c6 0x69c2734063826a 0x19e0c78c2d1586)) (q (w 0x76c16480c300c5 0x23bc11b84d50996 0x1fd4072806708a6 0x1e419585f70c4e) (w 0x9340a081350e96 0xfd43d386d70fa6 0x1cac345809480c7 0x32ec14f82191022))) (q (q (w 0x18c0f38c0f1226 0x9343fa84530fca 0x1e419585f7123a 0x1e9c0a081350e96) (w 0x2e22031c44f07ea 0x34c20385f70c4e 0x5bc167872b04fa 0x4d43a5806303ca)) (q (w 0xfd43d385bf0282 0x18e03c824d0dae 0x13c460d89670a31 0xb1421c8807101e) (w 0x204440581db0432 0x2df42db82d505a2 0x8dc26a83f50f4e 0x76c29d4067849a))))))) (q (q (q (q (q (q (w 0x2034278880f1252 0x201c4058b79055a 0x303c108820d03fa 0x19c031823517b2) (w 0x1e9c11b84d5049a 0x113c455406387ea 0x1d661d832680cf 0x1fd42d988ad0731)) (q (w 0x1c3c3f2872b0e96 0x163c3fa40958f4e 0x18c1fa850c8187 0x2fdc10a8070824f) (w 0x4d61028a4d145a 0x2f420b7c1910921 0x79416a420d868a 0x2141d5423782f6))) (q (q (w 0xab633f868e849b 0x1dd43b785af16c9 0x170204cc099159e 0x18e283881b00c6) (w 0x49e24d8449024d 0x26a2162c4490f1d 0xfd418fc0990256 0xc8e04c812b001e)) (q (w 0xc7c19180631271 0x2640958063801e 0xc7e2a687808133 0x1242191c0990ab1) (w 0x21b4289432b8132 0x63c248439988ea 0xcaa192c32507eb 0x132460c449b8a0e)))) (q (q (q (w 0x1e040dc8a448993 0x32265c29703d6 0x16d42ac400d8cfe 0x114455a42af855e) (w 0x17e442489e489cf 0xe440508a9c8a1b 0xc9a1c8c467197e 0x1acc40e45138676)) (q (w 0xc3c23f83ff014e 0x29345cc82090b82 0x100458d82150992 0x8d2053c2af160e) (w 0x2c1c22d80a70b0a 0x5bc18740a7855e 0x29c10c8c63149a 0x13b2053c2af0b6a))) (q (q (w 0x16ac3a487bb027e 0x1984319416f8b6a 0x1e7c2c687be87ff 0x154c1b1853e8993) (w 0x1466227887289db 0x1244053881b0f91 0x13b415740a78b6a 0x2334439882309db)) (q (w 0x21cc20f844511a6 0x1634397453b9046 0x14ec3e445858e42 0xa8c5b08a588a77) (w 0x146465f87c88b1b 0x14ee41188730a76 0x3d45f945978282 0xa5c4c2835c8b67))))) (q (q (q (q (w 0x2d6c22d45b78282 0x16dc4c28c7d06ba 0x17660a08cbf0b66 0xb4a2fdc29d1505) (w 0x31f41ae8b5b0996 0x50413b810301fe 0x17662ec85968997 0x17ec1ae82970995)) (q (w 0x1b8a2fdc451088a 0x2bc3918741028a 0x198c1038c49015f 0xa5c2db841f11a6) (w 0x2d622dbc5fb0b66 0x289c2d388d30aa6 0x16dc265841f1416 0x17640a082af0b66))) (q (q (w 0x1fd2265c5970bf6 0x10c45b645a798e6 0x165c15785b3853a 0x1bcc22586728b6f) (w 0x5440a987510e22 0x1efc2db872f028e 0x16de26585a70fb2 0x54c1dc86730dd5)) (q (w 0x4fc394844b02a2 0x162c2d987bb0f9e 0x165c15785a70b6e 0x79c288413f8996) (w 0xb4c13b80330372 0x50409f82970e72 0x2d6c524413f8b2e 0x3d407f825908b6)))) (q (q (q (w 0xee60a082d104ee 0x165a07fc0ff1739 0x4fc40e83b90526 0x111437243b98b2e) (w 0x20443ac87190df6 0x5040a3815102a6 0x111452144cb87d6 0x1f1c26587371022)) (q (w 0xee409f881d0b2e 0x3d41be88088997 0x15fc09f881d0b2e 0x2f94354437d8996) (w 0x1bcc222887d02ba 0x54c4048ca30e22 0xdf4397814702a2 0x504265857f0f7e))) (q (q (w 0x4fe1dc813f103a 0x20ca0aec66f07f5 0x160c666437d85da 0x23e127808e8773) (w 0xd3a085c5c70215 0x141427b434f8896 0x132e12d809287f7 0x4ca0d7c2ab035d)) (q (w 0x113c1e241338b0e 0xaa615482e6878b 0xd92173c0370e49 0x170c2fe42b18562) (w 0x596225816486cb 0xfe21cac4470729 0x13ec56243f98556 0x160e2c58b1689ef)))))) (q (q (q (q (q (w 0x193a02fc2db00bd 0xe5c365415782ae 0x7462c081d085b7 0xec20e0c2ab0381) (w 0x172c02243b18b96 0xacc04982be808b 0x161e265809e8567 0x164a2cbc57d0d3d)) (q (w 0x170c02b45938b92 0x16b627785ac80af 0x2820abc44b02ad 0x1b3c3b840a188be) (w 0x16ce4f7849088bf 0x15b22dbc81d0b6a 0x12162d583a9090a 0x2464556801700b9))) (q (q (w 0x16ac31640178052 0x171e63588108b87 0x185a2e4ccd90f7d 0x2ec112838500b2) (w 0x16d404282410b86 0x197c31085ef0786 0x124202cc8e50d56 0x1f221c2c5b5159e)) (q (w 0xea22e1c873144e 0x32cc15745cb8cb6 0x79c64a45d98b6e 0xa5c169845b0aaa) (w 0x116e2db82af0a76 0x14ee2aa82970d5d 0x17ee2db82af072e 0x21cc2db841f0f91)))) (q (q (q (w 0x102436745fd8bf6 0x1514286440990e6 0xabc2d5853f0812 0x9041c28c93027e) (w 0x116c3e4817918b2 0x327c2fe85d9061a 0x162204c0a70bf6 0xd542eb83a901a6)) (q (w 0x31643d185850812 0xc343e4817902e6 0x324c04585fd0bb2 0x29c22d85fb193e) (w 0x164409f82af0a5a 0x10261c283970b6e 0x111420f8c390b95 0xb7c1aa83630f92))) (q (q (w 0x16dc09f82af0b6a 0xe14649808b10e6 0x13240538c9f047e 0x334c3e443638812) (w 0xd8e2db836310e6 0x8ec62c88c90bc1 0x170c13e82bd13f6 0xea4066865f0c76)) (q (w 0x21cc2da85ab0bae 0x116e157854d0116 0x248c25882130665 0xd5422d83bb1202) (w 0x1534553853f061e 0x13241b1830d122e 0xabc64f88731926 0xe142db813f014e))))) (q (q (q (q (w 0x2eec248430d8812 0x16d42d98c968667 0x16941fe827686c7 0x16dc186854d072e) (w 0x16dc1b1829b055e 0x113c1994363861a 0x325c2da8543061e 0xabc2db83631126)) (q (w 0xd8e00b88908667 0x9a64da826908c9 0x33438388c91461 0x164443a85d700b2) (w 0x26541dd808b0f6e 0xabc296841f04d2 0xc3413085b7027e 0x1edc05387850666))) (q (q (w 0x175a22dc409089e 0x22c09f8b5715a2 0x102422d87bc88cb 0x132624682f688b7) (w 0x18626480610759 0x1a9c3088c6103ee 0x62c2ee85d50c9a 0xaf41608289033a)) (q (w 0x4c42486590c66 0x22e439585f90bea 0x3d436786150562 0x22c5a580cd0206) (w 0x20143b1878f0caa 0x29c2da85ab04d2 0x16dc2c8813f0a5a 0x116c2b082610812)))) (q (q (q (w 0x234c19983bf0776 0xabc186844f06da 0x64014805c81eb 0x9a627685b68207) (w 0x3d622780f508c9 0x234c07a8b630f1d 0x3d613480a7089e 0x3d420f80a70f1d)) (q (w 0x18841b142698b6e 0x175c32f87d10682 0x151429f835510ea 0xabc29685ab0ada) (w 0x107c1868261027e 0x8fc04585b701ea 0xd8e199845b04d2 0x2ab416b81030755))) (q (q (w 0x188447288910d9e 0xd8c35a86ab0682 0xe5c09f82af0a5a 0x8fc045830d04c2) (w 0x40e199845b04d2 0x188444880170d9d 0x403040178682 0x1a9c3088c6103ee)) (q (w 0x62c2ee85d50c9a 0xaf4160819d0512 0x18743198919155a 0x8fc04585f90bea) (w 0xc3c2ce853c8003 0x2d0c066850304ee 0x197c35a80010d9e 0x1f443b1872b002e))))))))) (q (q (q (q (q (q (q (q (w 0x16ac08183bf100a 0x4fc157852d0b6a 0x107c18682610b22 0x8fc2db80f5084e) (w 0x186199845b04d2 0xfac0308c8d0ab1 0x162c3a440618b6a 0x67424240f58ea2)) (q (w 0xb041df82890207 0x1ad43198001057a 0x185415885f50cbe 0x16ac06a8ad7002e) (w 0x7de045823f0b6a 0xb040e2819d0521 0x1b3c2fa8633057a 0xa74423808b0562))) (q (q (w 0x16ac0fb872f033b 0x4fc157852d0b6a 0xc3413085b70b22 0x172405383cb047e) (w 0x18407a83330812 0x1f5c4098765070a 0x15c42db41f78b16 0x6743944269861a)) (q (w 0x164409f85b50b56 0x8fc18682610b6e 0x3d419984090b92 0x1d8405383cb070a) (w 0x67603081f70fee 0xb02134c0cd04d1 0x431983bf0206 0xac436782890bea)))) (q (q (q (w 0x1ad4134816f0c2a 0x67408780170cbe 0x7dc3b087cd0fee 0x172411f80f50116) (w 0x98419980610796 0x16ac1c28409061a 0xabc29680a70b6a 0x62db8591027e)) (q (w 0x43b888990dc1 0x5e14284d88003 0x186053820510e5 0x102a053cccb0e1d) (w 0x1c3c407824100fe 0xbc09440f58e96 0x1e3a017c10d020e 0x1fc23a40f581ea))) (q (q (w 0xaa2081c78f0e1e 0x131c58541078506 0x41c3de412998aa 0x84c34b41078126) (w 0x1ed209fc201042a 0x5be4a08721051a 0x67607c860318f9 0x16e40c889e917a5)) (q (w 0x21ac00841f797b2 0x1e62134c24f011e 0x1f72142c7830b12 0x22a2144c7a10b12) (w 0x20d43e442918606 0xb9415785e31246 0x1e7214ec4b305d2 0x19442b942d7971a))))) (q (q (q (q (w 0xa7445588230aa2 0x208a14ec2af0966 0x2a0443943039502 0xc0c2a685db0846) (w 0x108a14ec2af053a 0x1242181c54d0bb6 0xc0c43985b50072 0x26ac25a4303855e)) (q (w 0x131433e430d8b42 0xc0c258829d1552 0xcce49182af10e6 0x15342ed837313ba) (w 0xba618182e9055e 0x194415782911245 0xa7434782e90606 0xcca148c2af0a82))) (q (q (w 0xabc2a08291084e 0xf4453b8ae4853b 0x109c439829d0602 0xabc2a685410522) (w 0x3172148c30305d6 0x2402148c2910b3e 0xc0c14886bd060e 0x27044114291855e)) (q (w 0x19e03382918522 0x15340ae84770a31 0xa76157829100ce 0xa741878ac90f4d) (w 0xa44033854d02ba 0x153451d4067855e 0x11240618066853b 0x19e148844f0522)))) (q (q (q (w 0x208c148cb451155 0xc0e2a884e085d3 0x418384df0619 0x2a7c1108a8f0b42) (w 0xabc17480671896 0xea4470822a80cf 0x1e4c60d879a8443 0x163c40042e98f2e)) (q (w 0x1752033c0670f66 0xaf40cf8599038e 0x2744234419f857e 0x21a20e3c445066a) (w 0x282c4ec42bf803a 0xe52186c4310642 0xe2199cae9068a 0x118a19ac4910892))) (q (q (w 0x2584334436386b6 0xdb611d812704b2 0xe163d784ef0f59 0x1c82184c3091951) (w 0x17a43d280d510e2 0xe5647083d481ab 0x26b21d5c6010259 0x17dc313827b1572)) (q (w 0x6b21dfc5f90c3a 0x263c31389ad134a 0x1c3411e87ba8797 0x1e140a686de87a3) (w 0x109e12b8bae8813 0xea222dc2150d8d 0x119647286190a62 0x121615782010001)))))) (q (q (q (q (q (w 0x1b214ec29d1895 0x10cc629406d88ee 0x1e3c30a874a8867 0x16fc0ea87748963) (w 0x13261498c8e898b 0x2eb226cc2931751 0x102439e44e184ae 0x13b62818b4c8813)) (q (w 0x140e19781270ce1 0x1436119838f151d 0x49c0a08cb904e9 0x49c08485028a33) (w 0x140e04c83248213 0x4fc63182ed1079 0x115c1b88389071a 0x8145cc89d71036))) (q (q (w 0x63c09383231676 0x16ca298cb3b042a 0xcf45e645418132 0xc122a1c80b1012) (w 0x153609381411972 0x10de01184370899 0x8e2030c0610045 0x2e821fac09907ea)) (q (w 0x2b0a1fac3f5003a 0x5f431941f983f2 0x2fdc40c8cc7188e 0x8ec116832d0582) (w 0x49c049807903f2 0xc3c0ed8061000e 0x63c0eb823916e6 0x2400282690b7e)))) (q (q (q (w 0x2fc29883f682fb 0x2641fa832b02fa 0x15342a080070212 0x26419283230892) (w 0xcb411d8378817f 0x75c0ed81090a32 0x1840938093102e 0x141c1b0807509da)) (q (w 0x2fc195818f10d2 0x2fc30780990a82 0x8400f417d8656 0xcac0c7817d012e) (w 0x861fa801f817e 0x48204ac16f0129 0x7b4193804f0096 0x318c28381d7024e))) (q (q (w 0x63c1288233041e 0xd841c781248097 0x84463181270096 0x2d146438233041e) (w 0x29ec0c78507174a 0x14003800904a2 0x146408480950042 0x7bc003800914f6)) (q (w 0x2e941288b450466 0x140c785070042 0x94411982110a1a 0x1e0c784e1031e) (w 0x2562025c65d0751 0x32da04ac10b107e 0x26430640bf8776 0x141c5a880068243))))) (q (q (q (q (w 0x10a2003c32b0242 0x18604c8061089e 0x137c62e81fd1585 0x2a0422980211156) (w 0x1860308b450046 0x1244090c0050739 0xabc0008205024b 0x2d441f1417d8132)) (q (w 0x1e9a0c7c4ff1646 0x2b240c780c38186 0x63e0be80070602 0x7e60be8b450185) (w 0x9f4543809b179d 0x154c55985a509aa 0xe44dd814108c2 0x11241a288bf119a))) (q (q (w 0x2640c7810903f2 0x242d881270126 0xabc198817d00c2 0xe60be8a230013) (w 0x22a401c84490185 0xc8a004c17d0012 0x2400f803988a6 0x140c1484009800e)) (q (w 0x2872004c17d0012 0xb6200fc06f00d6 0x1860058453042a 0x2e640308b850921) (w 0x113c10280010132 0x13aa00fc01f0646 0xdc41768329117a 0x6dc52e8cd705fa)))) (q (q (q (w 0x4d400f847f120e 0x814229844f0002 0x2615780090646 0x150404c860d0185) (w 0x13fc5c040098012 0x1860028252803f 0x7540dd80050ead 0x5f627d81e70137)) (q (w 0x63e1ae89c7015d 0x6de45b81470d05 0x1720fcc57f0d85 0x244438e402b8056) (w 0xc5202ec72b0892 0x112c09d422d86b6 0x7f45fb413b82b6 0x134c26c847a8473))) (q (q (w 0xfb2129c1b30a02 0x2d3c0ef42918526 0x89a16cc0cd025a 0x64c38488ed00fe) (w 0x17e430e81d7031a 0x19b216cc0f105b2 0x8ec16c430187f6 0x13ec16180f10602)) (q (w 0x303c04c8abb152e 0xa5448981270522 0x504148817f0b22 0x2032148c6a5159e) (w 0x78410485f917e2 0x1c3c40789571212 0x246c3a5872b0f1e 0x63415842958b22))))))) (q (q (q (q (q (q (w 0x255c14a807f183a 0xfec3a5878f0e1e 0x49c12d82c3042a 0x58c28d81410942) (w 0x8ec148817509f6 0xfac36089ff058e 0x203a0b1c8790b22 0x9c63c7870f04e2)) (q (w 0x1a1a148c1710665 0x28cc4ee42958366 0x13d427442d988ce 0x79c0b143018a56) (w 0xb7625482dc82c7 0xc560d98c270ce9 0x230a126c3c30499 0xc62192c44902f2))) (q (q (w 0xa6413b431986d2 0x2444224880c8653 0x12b44be43338efa 0xc6618c8c5686d3) (w 0x2c21cec51f12d9 0x2c0eb8191169e 0x22745c743eb87f6 0xf0c02243f5808e)) (q (w 0x7f42dc43c3848e 0x44408988308853 0x9040a181e10176 0xd042f788ef00ba) (w 0x9042b686b50d5a 0x2f4418405d8776 0xd5429485cf081a 0x33406880cf0032)))) (q (q (q (w 0x924096813107aa 0x50c35d83410cba 0x10f422685df0806 0x1e345cb871f0836) (w 0x1743ae87870f22 0x18c2be81270776 0x18e14381ce80bb 0x228a05dc5470b59)) (q (w 0x9c02840bd83d2 0x25fc139853a804f 0xa5c16781d516a2 0x23ca067c50700a3) (w 0x33c0f384d90aaa 0xb8455040cf852e 0x2b241b9835281a3 0x1a1c00883c5064e))) (q (q (w 0x2a8423d80d10366 0x2e4c0d9811d1772 0x1d344dc878109c6 0x14440f280cf052e) (w 0x1b3c3a540d183ce 0x205c226878f0bca 0x115c224849f12ba 0x72c06680991222)) (q (w 0x9dc00083f7039a 0x84434a8a450ab6 0x79c288814101a2 0x49c3b880cf052e) (w 0x321425b8026819f 0x4741b9804302fe 0x115c227897f08b6 0xa5c167825905a6))))) (q (q (q (q (w 0x30cc0d88c5d10aa 0x33c1678c270366 0x30cc27d89f3052e 0x33c1678c270366) (w 0x10e1958027852e 0x15e2067c40d0755 0xdea068c70f010a 0x17aa088ca0903d6)) (q (w 0x17143a941138c32 0xa4c049411d8eb2 0x6c6093878e82ff 0x9b428b41cd8126) (w 0xa7c3d3872b01a6 0x73404985ab0526 0xefc09641e184fa 0x24c5a8804283d7))) (q (q (w 0x9ce18f83328493 0x1f52169c2a10d1d 0x319c16c42e19902 0x5ee224817b16d6) (w 0x12a16cc5551929 0x138c4ea404b86aa 0x15d42d185a5060e 0x24c12d82a10ab6)) (q (w 0xd4e0af874a863f 0x16ac1ad80cf0795 0x17dc072808b0b5e 0x26ac60940cf911e) (w 0x13ec3e98c4c86e7 0x16bc248895d03ce 0x8b4199437b8126 0x2dcc29f80850f4e)))) (q (q (q (w 0x49c3c787710086 0x1fd45a8870f0126 0x1f4c17784230712 0x303c272823b09f6) (w 0x24c1f68913042a 0xdec4ae85af0922 0x24c27d81e7095e 0x16944ae85af0922)) (q (w 0x12440498913042a 0x26a116c95d0b5e 0x24c2d78491024e 0x79c18c822d0492) (w 0x16bc24884fb0126 0x16bc248881b12ba 0x8b604982ad0137 0x926049825b0135))) (q (q (w 0xab611685af0669 0x33c3a5815f071d 0xccc16881410ee2 0x1e3c11685a506e6) (w 0x26c33f87f5024e 0xf245b340cf8126 0x10c06787a6866b 0x138c15687d3066a)) (q (w 0x24c04d855b0b46 0x2d9a067c249045a 0x1f4c116809b063e 0x26c124855b144e) (w 0x16ac48a409b819e 0xa8404d40cf8b5e 0x27cc48d409b8126 0x124404d809f09f6)))))) (q (q (q (q (q (w 0x8bc1a9409f8b5e 0x24c04f825f1606 0x112c10b8048845b 0x4740bc83df04aa) (w 0x8b40f381e50766 0x24c2d7849104be 0x1242024c09f0136 0x47604985af0d36)) (q (w 0x26c0bcc81b0765 0x16bc248811d042f 0x16bc10b8490823b 0x27c12d82d4842f) (w 0x16bc248809303ce 0x132c49682ce845b 0x124410b81e7013e 0x33a117c0930b5e))) (q (q (w 0x4740d380cf95d6 0x124427d809303ce 0x28fc0e6808b0b5e 0x132c17e82ce8493) (w 0x259451f83e5070e 0x95604f822f0126 0xecc0b3858705a9 0x24c095804904aa)) (q (w 0x9b4203425f8136 0x9f40bf87a701a6 0x5ac04582cf0e56 0x5040e6874b0996) (w 0x85c1168a3f04aa 0x69c04f85ab04be 0x8b60498771023a 0x12440bcc1e702f1)))) (q (q (q (w 0x95604d80930b5e 0x124412a85070459 0x2a8c1d9422d8b5e 0x124411683cd08a6) (w 0x8bc04f809b0b5e 0x78427b874a845b 0x69c11783d30e1e 0x124426582cf023a)) (q (w 0x27c51f80930b5e 0x1c3c04280ce83c3 0x7843b882490092 0xb3c13e817f0f4e) (w 0x13ec51f84cb039a 0x27c04985af0922 0x8b4199811d034e 0x124404d8179042e))) (q (q (w 0x203a024c5af0126 0x2ba049c9110892 0x1124624409b8c1e 0x91422e8564813f) (w 0x191c0ee80490576 0x33e22b8274815f 0x2e1a08ec19d0609 0x52c36a41798b7e)) (q (w 0x53437f417f8db2 0xc0a0bfc17f02aa 0x96c056419d88ee 0x10c2718334815b) (w 0x73612d82d3186e 0xcca0eec1fd0665 0x154419941e18402 0x8062ab833283fb))))) (q (q (q (q (w 0xcca10bc5550665 0x14fc199422d8a7a 0x91623b8332845f 0xb02124c52d07ed) (w 0x12415d42558092 0xab6024856e84bf 0x15aa15dc0490ad1 0xd9c19942c18092)) (q (w 0xc0e296836e85a7 0x143a18fc52d06ed 0x1242ca43358092 0x816102833286a7) (w 0x226a15ec0490579 0x14b423d43678092 0xdce024840a86df 0xcca1bbca5f0665))) (q (q (w 0x214c199437b86fa 0xe26024841a86fb 0x1a721c7c0490849 0x12421e43b38092) (w 0xf160248440877f 0x11321e4c0490885 0x12422a43cb8092 0xfde57a833287a7)) (q (w 0x11aa205c04908c5 0x12423a441b8092 0x109602485fe8847 0xcca21ec04908f9) (w 0x14b454e4441957e 0x113657283328887 0x2a9222acb130665 0x2e44199445d8a5a)))) (q (q (q (w 0x118e5ea833288c3 0x2f2a233cbb70665 0x12424a446b8092 0x11de02484ce88eb) (w 0xcca104c2090665 0x664199447b9846 0x11f658383328333 0x279224acaa70665)) (q (w 0x2e6419944af8092 0x132e58e8332896f 0xa9a267c04913f5 0x240419942a78a5a) (w 0x13865fb833289bf 0x153a271cc830665 0x326419944e58092 0x13ae024855e89d3))) (q (q (w 0xcca276cca70665 0x1242dd44f79472 0x140e02485268a03 0xcca154c0490551) (w 0x1241d040a5814a 0x100620083328743 0xcca286cc8f0665 0x1240e843b18762)) (q (w 0x1241f341d18666 0xcb6024832c87cf 0xcca287c5db0665 0x1240d04517951a) (w 0x14662e683328343 0x1b4a28dc0490d99 0x124173451f8092 0x56024801485cf)))))))) (q (q (q (q (q (q (q (w 0xcca0e0c0490381 0x12446a45278b52 0x14c635883328a53 0xcca29dcb1b0665) (w 0x1241db42fd85fa 0x120e0248482876f 0x177a29ec0491665 0x574199453f8092)) (q (w 0xe66024839882bb 0xe422a6ca1d0665 0x14b401143918a5a 0xabe29682ae8047) (w 0x5a17ac04905e9 0x308419940178092 0x4fe09f83328a9f 0x148a142c52d0509))) (q (q (w 0x12407a45238092 0xd8e024836281eb 0xa22081c0490205 0x1240cf42898a5a) (w 0x10ce2198332833f 0xcca264c4c90665 0x8e419944d989b2 0x1b603683328473)) (q (w 0xcca138c04904e1 0x4d4199429d853a 0x7e602481f8826b 0x10de024852d086d) (w 0x172214c4290665 0x14419940498092 0x17629680d080a3 0xcca068c2d90665)))) (q (q (q (w 0x7ec19942d9920a 0x14b6507833283f7 0x19a0cec19d0665 0xdaa033ccaf047e) (w 0x13d418c43338896 0xd74115874a8633 0xdae00783cb0bca 0xa5e14b8c0d0a21)) (q (w 0xf4e1e984710d19 0x2722238ca850ff5 0x26423b44f58946 0x28ac1ad83948a23) (w 0x154606d83e6872b 0x54436f8a330f09 0x104c2404553829e 0x23ac03183530576))) (q (q (w 0xeec3c3875d050e 0x1e6c14280990e3e 0x2e5c24186bb0d56 0x111c57940638f06) (w 0x111e2298bba850b 0x110a142c2850f1d 0x4dc38144439422 0x154420688f51756)) (q (w 0x1dc42c880430f06 0x30ac36f41378282 0x5440a987030903 0x4de3c481370f0a) (w 0xc6c0f189cd05d1 0x72434c879709aa 0x28c461588c70dbe 0x11243c483df07ba))))) (q (q (q (q (w 0x1e3c01183890d22 0x11a0e4cb970132 0x78c3cb849109f6 0x1e6c1d083c303b6) (w 0x2e5c1c486330f12 0x10b458740478e06 0x4dc3c4804713ba 0x8c0e4871f0f1e)) (q (w 0x1dc43c68b970132 0x26f408a4047850a 0x36c1738243016a 0x1e4402387830502) (w 0x17c431987870eba 0xe9c00d81370712 0x1c0c03e871f0f1e 0xf2c32e88770392))) (q (q (w 0x1e345cb80990046 0x6e14287710776 0x77c00d887f0dbd 0x197443b80790392) (w 0x8c3b883bb0796 0x264142878f0f1a 0x22340ef401b972e 0x6c3c28a6300f2)) (q (w 0x8c1e5865d10ee 0x2e5c1dd87890f1a 0x1e3c14287710132 0x6c20f84428037) (w 0x6e142878f0892 0x1e244ee841d0885 0x197443b878d088a 0x6c3ce857d0796)))) (q (q (q (w 0x1dc41dd8b970132 0x67a023c78f050a 0x173c0a08785051a 0x33406c81391366) (w 0x112c3c6841107ce 0x77c03e808308ba 0x1e3c4ee83df0e06 0x1d743c8804700f2)) (q (w 0x18cc38f87890f0e 0x1e742be83890d76 0x2e5c14287710036 0xd443cb40478132) (w 0x26f410184690dbe 0x4541a9840d0826 0xb44066827d022e 0x2dc05a81671366))) (q (q (w 0x1c0c04e807d0106 0x1e6c3c3875d0f22 0x1f622580790476 0x104c55782030f2d) (w 0xa344188353081a 0xf5c0b0888d0f0a 0x1e1c3ae844b00fa 0x1aec2f8871f0f12)) (q (w 0xe2435582bb034a 0xa143b888eb0afa 0x1e74023879b0806 0xeec5cb80990036) (w 0xd24295407d80f2 0x76c28584d50f2e 0x15f414683f906a6 0x11743c640b58942)))))) (q (q (q (q (q (w 0x92a05bc8310822 0x28c405a80b7051e 0x1f439e81df0102 0x1c7c3c4875d0f22) (w 0x1aac15d81a50d76 0x1dc4475857d0712 0x11c3cd8403050a 0x2e5c04c801b0f3a)) (q (w 0x3fc3c2407d8776 0x2d6143828d0f06 0x70c17980d700bd 0x1a1403185dd0956) (w 0x18bc32386450f06 0x20c41a9840d082a 0x1e1c3ae8791016a 0xefc2f386bb0e3e))) (q (q (w 0x21dc3c68403034a 0x1e6c15d853f05f6 0x11c47583890d56 0x1f41d4835906aa) (w 0x15f41e5865d0f1e 0x2e5c04c801b0f3a 0x17e14287710776 0x23ac38180490139)) (q (w 0x21dc023879b0806 0xf2c32e878f00fa 0x26400d879d0afa 0xa143b883bb172e) (w 0x2da024c05f0e7a 0x28c4188864509a2 0xea417d83590092 0x6943c7807d0a7e)))) (q (q (q (w 0x1e6c47584030576 0x1aac35d865d008e 0x1e742be83890796 0x26414287710036) (w 0x1e1c3ae87910e3e 0x11e5cb83bb0f12 0x11c1ee8b8f0649 0x6ac0c440498f12)) (q (w 0x17e30485cf01ba 0x1a042ea84dd0765 0x17e141835300be 0x6241d9828b0175) (w 0x184c32186490c0a 0x11dc244805f03ea 0x1e441d282fb0b2e 0x1a8435d87870eba))) (q (q (w 0x6941df85e7078a 0x15f41c486ab0576 0xeec5cb84030a8e 0xb6a02fc0870112) (w 0x73a031c77108ba 0xd64323841715be 0xbec02f88770752 0xc44024878500c6)) (q (w 0x1e441e78a310ee2 0x43c3c487870eba 0xf2c32e873d008e 0xe2435582bb034a) (w 0x26a420185470afa 0x2eca024c3bb172e 0x8ec024809d02e6 0x2e5c1dd85610806))))) (q (q (q (q (w 0x4ba024c9a9008e 0x11141d786df06be 0x21dc1d4878d06aa 0x1c0c1e585e50cba) (w 0xf7c3b8870b085e 0x1e6c1e689dd07b6 0x1e242be89a90092 0x1cf40238b970776)) (q (w 0x1e245ba83268093 0xe441518a2680bf 0x108c0d781410f0a 0xd543c68405019a) (w 0x179432e83d510ee 0x1dc438589a90796 0x10c439e8b970776 0xabc3cd87030892))) (q (q (w 0x11c024879d00be 0x27402240638f12 0x11a40b98785001e 0x10c45cb83bb0142) (w 0x52402f82af0f36 0x1e2403182910dbe 0x11c024879d0892 0x230a007c7030e7a)) (q (w 0x10c4224800f02da 0x11c3c480490f3a 0xf745c788c2801f 0x11c0ad87890896) (w 0x3bc09d4049801e 0x19744b983a880bf 0xf1c3b8843d06b6 0x1e340518b970776)))) (q (q (q (w 0x112c023815b00be 0x19641e24063801e 0x18c466407d90ee 0x56c225878908d2) (w 0x272031c047001e 0x100c0e7823b0ac6 0x10c45e8879d0f36 0x124031840d106e)) (q (w 0x112c5cb83bb0f12 0x11c007815b0146 0x1e24463878e801f 0x12658c8766808f) (w 0xb441be86ab06d9 0x32bc15080d10712 0xc1c08880430f2e 0x195c5cb801b073e))) (q (q (w 0x1b7c39e817b069e 0x5440a781430f0a 0x1e3c20f84310e3e 0x1e24381804705d6) (w 0x2bb200dc1410146 0x1e3a023c01b0282 0x18e3c481530902 0x6c03180470f09)) (q (w 0x1c7c218878e8037 0x164c3c9401b8036 0x1e24615878e808f 0x2865d5878e80c7) (w 0x6c38f81510f0a 0x11a05ac0630e06 0xdec3cb8caf09ee 0x17c3cd809d070e))))))) (q (q (w 0x293c18683bb001e 0xc84106816517f6 0x16343c7844915d2 0x6c0a080a30f12) (w 0x1692023c0b500c6 0x112457482a3061a 0x1cf40a5878f0f0a 0x18c38180b5008e)) (w 0x11e00d81410f12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15704932475),(1,163425616602532670644250820614),(3,16711606407),(4,1499259),(6,139104932995288),(7,1013429225384730678),(10,1961808328493489187815890802097091847740985864904690024458),(11,114852565098911132379734061),(13,1139532213973860385),(15,129758144094347),(16,117660295028871),(17,14630740083),(19,1139528366422450351),(21,34457153167897452578299910),(23,4462669911486872350414054666436754),(26,1058442130035409035),(27,516155),(28,215),(29,129204428857483),(31,41875225666782005104206695762565955729),(33,139102583791803),(34,42041297798904711498432345006169063456),(35,1139510771014090785),(36,7121289989247927984182),(37,1932160244524965910),(40,76473339610101925279031410),(42,7674638256168789745799),(43,37783396492997436956704830),(44,56993165642638944734379681189286117401),(46,6937138747480824195424323642253367),(47,123709756268701),(48,1035930730847658123),(51,8043618185731868467257),(52,7896012694752607789190),(54,1058472916428152946),(56,116010826260627),(58,16644964585),(61,8302034751046850707613),(62,302092130261640279830701785110),(70,716156463526002742),(71,12282175635),(73,16644431992),(74,309512515282083774287235506198),(76,63),(77,8301899620515625271329),(78,1116998272919207993),(79,1013430875457790097),(80,990898033108590646),(81,100066296062006),(82,58639839069350577887559794),(83,1008892088638775327),(85,963870386419859607),(86,136902151200928),(87,156341414694711391951317054951014067583323612843953180989540761634),(89,2474738729894689620683561684582431),(93,37783396492999086156791868),(94,132506721837201),(95,537300737024868226915453100054),(97,123159933567099),(99,86441553801713006451875865),(103,1008928924963635233),(104,1139542662825123954),(106,8043618172539943247899),(115,122407096840672632358789126),(116,12765628834200420605963),(117,104576584920183399508426778),(121,1008909131405549702),(122,5030592233855168763709213746118706),(123,8892380109250009637039),(124,1008893188151312417),(125,1058448728715944075),(129,4543710407335956699724187357667354),(131,554655170651143626399246663705),(132,1499200),(133,11806479192865622130720),(137,2547993),(140,14497276054),(142,123155906691105),(144,1053944579668435079),(146,1053944579668107326),(147,1581239),(148,8892389114248965783727),(150,10551816850933027127318),(152,10551816850933027094542),(153,34760233285634986286137366),(154,8338910223695779127410),(158,136902150979741),(159,8043622690983112835186),(171,8302007717352109744273),(172,106115221414045),(174,1099002568859426930),(177,596757829361011390874142089307),(180,56825306493165181198278796),(183,1135009371148263485),(188,122607359090731),(190,72846414743941933497237679),(191,711652313672458273),(194,3689623566207903137802),(197,1819509227992186914),(199,105563720744993),(202,127008761045127),(203,8781690634856698331270),(204,1017916332539568242),(206,136904970133618),(208,11806208973589243486237),(214,111829918476942290041921591),(215,10551929459065653248025),(216,15033966646),(219,58034195383254618657267743),(224,1072112597870639041122626953241),(227,68010157964082561720459409),(230,9335174029558664405179),(232,4612199489264155058205),(238,12282388594),(239,963870386419859479),(240,12550824050),(245,32071195387146287690603966295995269142),(251,589330491615012931864871952518),(252,1927609367575486526),(253,100615582826610),(254,16712114290),(256,16443416690),(258,102816619585650),(259,864778000343957537),(260,1098981675721973874),(262,75263934305749616066535569),(267,16980549746),(272,36225235799589128582500562273663442966),(277,708167595791297905581151739926),(278,134155586650226),(279,134154512908402),(283,1013416031379906705),(284,8338910223695510388850),(290,129208120270962),(292,15705333875),(294,12618117929805699014681),(297,1058472369222803631),(298,11806208975238511067168),(303,11806208975238779568176),(308,873798944769122442),(309,1932092074401251350),(310,10588980570453130428442),(311,11585104749883086422042),(312,614085966046746482737829888038),(313,9335174029561348718706),(314,1008911880251703329),(317,11437499272096421175318),(324,107214866964595),(328,8302034750497094869137),(330,1058472918575865991),(331,1139516821147607200),(334,1139547609688113266),(339,129758144053363),(340,2398346975798534291481),(342,1693419987324829752),(343,1007731),(344,16926990787607296603275286),(345,11806208975238779502624),(348,10588980587497104424986),(350,11806208975238779568160),(351,1058448728514551943),(352,1693419988130267192),(353,76171477306280565729444016),(354,14966767670),(361,117112149532786),(363,1135009372893569078),(364,136903694426226),(366,2454453846526837867791191814537250),(368,130857454559334),(369,1135039063198007405),(371,11806208973589243494429),(378,36876517660845726235082802),(379,1468229558448218118),(382,14094409842),(384,76171219042853034261053616),(385,981902380739747955),(386,1008911880251637793),(388,65893393987040002270527639),(391,15705358563),(394,1121525515402305711),(395,109412288176132714901774413),(396,1139543212648005808),(398,68010268631032906560807060),(399,981902380672106611),(401,222),(402,1013430875458117785),(403,208),(404,102816283861146),(405,174),(406,36876296074710470327926816),(409,1013430876934234265),(410,13577312605488510992432),(411,128657893744743),(412,132505379938498),(413,116562259886225),(414,1053968771675218019),(416,3547423),(417,1121530462130888874),(422,127005875372207),(430,1008911880251736097),(432,1085498363825406097),(433,36574286205931623916429337),(434,309521584070549423609117614102),(435,11806208974139200765984),(436,76171514199768713148555440),(437,4543799551110404842716171865014294),(439,15436898419),(440,981902380739747986),(441,36876296061196372843839510),(442,27808651527885493341773846),(443,136903292018802),(444,102816686727334),(450,1080992565912526906),(452,227057339318334),(455,36876702132790063360622648),(458,2454456315757160167703254554329113),(460,30575955886101150665813847666491383834),(462,138554371612849),(465,7158178969948368552070),(468,1540279456911474710),(469,2474681780118820243193819350384662),(470,1540278906820018198),(472,8539194059085304921652456417845286),(474,12765696388745191374874),(475,792352656434416184639904743456),(476,11585118260681968443421),(479,237502699782206),(482,230905630015550),(484,228706606759998),(485,235303676526654),(488,8043645190834743615543),(489,302092130261716851470801289258),(490,12618117929806504124441),(499,34760676011998004210286618),(500,1008925627905581208),(501,71939609455562241996939403),(502,1085473625686270105),(505,12765696388745191374922),(506,4888650041949021116275939750445213),(507,828762947421626482),(509,127005405601927),(510,121510397894811),(511,1445703864736694294),(512,846779546564911218),(513,37783396492997435614281784),(515,10551803340134145040406),(516,7084369466307731963937),(517,4464634531228745654297),(523,247616118703174372530829410332),(525,4501500982383090155546),(528,8302034752697057648785),(529,36876296061183177093496854),(530,2231282960145760095449623967252505),(531,1121523313090437255),(532,1040432681274695794),(533,68010268680575800996765841),(537,1139527816330846322),(538,1139532215182966941),(539,554663031952743798428710453270),(540,1121530463741853880),(541,16040878255),(543,9335137989766931824828),(544,129758144553074),(547,15503909039),(550,9003029041347177382002),(554,136903694671986),(556,1892577),(557,16980345017),(559,10552501410720838311962),(560,124259378307186),(561,124259512541298),(562,8376924879037196996799359030321174),(563,136904365793394),(565,4827785482276020723229691111464982),(568,1080992568060010586),(569,102816149790859),(570,4243233078742872473638),(572,8375664079363223412871),(573,9003087574945777442930),(574,846779546565165170),(575,124804368777350),(578,15705006203),(584,1425470),(585,37782289539703984942719001),(586,1597554),(589,239),(599,13872496542762007986201),(600,554652149554205800031737610266),(603,1098993770350174322),(607,4612194984016132833342),(610,123160269029546),(612,106115422699634),(613,136903292051570),(614,1062978719843836079),(615,11806208974138932191257),(620,106115422830706),(621,8356830649921149777070621303963728),(623,1139547609419415666),(624,8338910223695174844530),(625,539806541559686229030786383986),(626,4501500982933449949210),(627,120960977428639),(628,15168151666),(629,4243246565901516333082),(630,1139542662825082994),(634,886401642377635723551718563878),(640,36876702105765167061516344),(641,4058693556219932827670),(644,103371422700298190545682454),(646,103366643630194),(647,16376160370),(648,4501528034771206946898),(649,14228668561),(650,47690942998820664299965639487394152473),(651,136903694753906),(652,1017936125695058034),(653,36876480744811541320515610),(655,33248817612566334175174681),(657,36876296074710470596427808),(658,1139543212648366256),(659,136904768495730),(660,299616552193032872070155124758),(662,129208120131698),(663,4612194984015730008106),(664,9003006521148272238706),(667,130846044856359),(668,846816881224440323224990384150),(669,846779546565034098),(670,7464543302034975121872212380729452),(672,219),(673,896344759624742164817232420938),(677,1675407238955417684),(678,842273745968218226),(679,139102986150002),(681,4564091872697552617789833485721625),(684,1818686),(686,136903694917815),(689,106115221422141),(691,859166961513258265664530341919),(701,116009685147786),(705,111829881547431942942285874),(717,1099001469146202236),(720,16712007869),(723,128657894621307),(726,4612208498113751007292),(729,1794110),(732,1040432681274720431),(734,217903743633626957657296551958),(739,138554170409083),(743,14351864145614343323654),(744,15034212442),(745,14499438098204019736582),(750,1842027226129039394),(754,3514655),(755,3547451),(758,3514649),(759,3547417),(761,1292580927314640918),(762,3383583),(769,12953297049),(771,1139534413803282585),(773,20106865608529699711266043524177739793),(775,15100928145),(778,26296202859679909463449626),(780,3383607),(782,3449143),(784,3547447),(785,136903694672038),(786,37781330205425513064038426),(787,3416379),(794,1121528813870047398),(796,963857191877664907),(797,3547457),(798,3187015),(799,123708548309145),(800,14647165200672710262850),(802,14942313105852063088706),(803,15052993570294320398402),(809,13577366650333239574576),(810,1117015865776586809),(812,3449175),(814,3514711),(818,1008911880117264445),(819,3514715),(822,711649014735487006),(824,14966849600),(827,1042415336883305594422074687510),(828,12550873115),(829,3449191),(831,139104932995265),(835,127005338452103),(836,3416427),(837,9003020012149434671187),(841,9187460452737296728210),(842,134705946517679),(848,3449203),(849,136902151200944),(859,657604719695413264),(860,11806479192865622130736),(863,8486524694388450672815),(866,11585037196439035658266),(868,106115422945456),(871,10551929453568162258970),(872,10603716663),(878,136903694680181),(901,963870386016215063),(952,1753174),(960,1139544862251368636),(981,1080990366889271354),(996,128657894359163),(1037,1843375),(1051,121510599205058),(1055,2629919),(1057,1117019166458388585),(1060,3449209),(1064,1008908577219534875),(1066,1974494),(1069,8781704123664945242247),(1076,129205167055014),(1077,828762948495417479),(1079,132502896590993),(1082,12617969311018801094687),(1083,12618090910408166268950),(1090,7121289990348647784615),(1095,86441553801713007995387935),(1096,10551929453568162258958),(1104,1085498367583994057),(1107,873801142584434822),(1109,138553096355963),(1113,37783211917454912755327005),(1116,123155101335686),(1117,837749804301860922),(1121,8302034753245873963161),(1134,1035943925121343635),(1140,2547999),(1142,819735405792378934),(1144,1071953480082710663),(1148,14315123807345938333762),(1149,1004405532986228875),(1160,1818799),(1161,1085473625686343855),(1164,11437373169657520111647),(1178,7969862735736417230984),(1182,127005875364010),(1188,130857387450534),(1192,129207784300683),(1195,1008926173767655451),(1196,10551947470165694996502),(1197,9150670558927857172656),(1200,9150548930945954291766),(1201,842274297670213779),(1204,131957100232815),(1205,1135030266030686301),(1206,138554573168849),(1207,1080987070167130256),(1208,9187451429043555246234),(1214,9298244511517399384240),(1215,12550873242),(1223,3416435),(1230,130853628108839),(1232,1008908578830344243),(1235,1139544862318485724),(1238,11585073225236054728730),(1242,132506252443864),(1243,130853629116465),(1251,1843345),(1257,7084252354570109820987),(1265,16712007896),(1278,13872496542763753201720),(1279,12953452704),(1280,1004399485672153223),(1282,1013428677173059743),(1292,139101174431904),(1301,86441406115155582617075737),(1304,1013429226861772953),(1306,129205167063215),(1310,123709823844512),(1312,14698561690),(1319,999901932352168093),(1321,981904030141407387),(1322,11812593834),(1323,765698258651717771),(1324,1139516820946149533),(1332,134703195054263),(1336,1013416579323601041),(1348,12550750362),(1354,1139544860841705629),(1360,129207784399023),(1365,616564568016516616730908983448),(1366,11437373169657520209951),(1367,72846082666534654858248352),(1368,284378989985809742634159955213967892797199856072884258),(1371,9298244509318174605513),(1380,1925345),(1383,1433759),(1386,138554573168861),(1387,86441553801710807428620317),(1392,1022417731398590602),(1396,1013431975707648145),(1398,139101174235289),(1403,12282282134),(1404,1121528814340202722),(1406,136905572950073),(1407,136904701657289),(1410,136905372664009),(1413,132502963740842),(1414,139104597278907),(1428,16443203738),(1430,132506923581645),(1435,869298093987979421),(1438,132504104591520),(1439,8892389113699478601922),(1442,1925339),(1447,1892567),(1448,1949911),(1454,130857387212899),(1455,130857386663975),(1456,139102986404025),(1459,139104932790456),(1465,1117015867252736089),(1469,1135028616763613340),(1474,1058448728716075162),(1475,130853696299051),(1479,1013431425616593053),(1483,12214722614),(1486,123708011438234),(1487,981904030141407378),(1490,8781704123664878059658),(1495,1040432681274515591),(1496,8302034738949739716753),(1497,106115221422237),(1501,15503966383),(1502,130853629149223),(1506,103366643630227),(1513,873796744135131270),(1515,102816082509963),(1516,1040432681274695830),(1517,1121530463808970936),(1521,8117414155484147122209),(1524,76473561110659443088392348),(1530,111829881506892948957519927),(1533,1085491220019667089),(1535,14967029846),(1549,13577348635934797389872),(1555,12550873258),(1556,995415378779332754),(1558,11745444006),(1559,1008893738108371002),(1560,123705729687702),(1561,1139542662825083065),(1562,1139516821147680944),(1574,76473450493255290010960048),(1585,12685074598),(1591,8597191663976556691608),(1595,102816619372694),(1598,1008893188419747873),(1599,8043744286519219970071),(1603,981886983952621703),(1616,106115422748825),(1620,65893393987040002270527634),(1623,981886985562972214),(1626,12654876294568583880726),(1627,284753715345052498618726211606),(1632,127008761045158),(1633,127008761110703),(1634,76171477306278366437310639),(1636,76171477306278366437449903),(1639,131956832206959),(1642,981871590654828571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2241822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112451880c50639 0x1c0c3c78a3d05a2 0x1cf420481490546 0x1b7c00d81410f12) (w 0xa8c5b04063808e 0x2d60318a590036 0x5543c786070e05 0x1e2403180b50f0a)) (q (w 0x1e12031c0470dbe 0x54c381878f064a 0x1b7c031871f029e 0x6e3c4801b008e) (w 0x128c2488bbb0f25 0x1e740a080a3097e 0x139c3c640478036 0x18e3ce82d70b02))) (q (q (w 0x1e4c22080470f29 0x18c1c484db0946 0xc6c3cb83df0f36 0x2e5c00787030662) (w 0x154c2348aaf0776 0x28c3c4844b140a 0x11e176801b0282 0x1e340e88ca10f05)) (q (w 0x11b40e38b97001e 0x51438186df0696 0x1e24023873d0286 0x1c7c00d879d0282) (w 0x18e0f289fe808f 0x7943b340b58eea 0x11e023878e816f 0x1c0c3c78a310665)))) (q (q (q (w 0x1e2405086df029e 0x1b7a023c0470e3e 0x514381878f013e 0x1e24023873d0286) (w 0x271c3c740478e3e 0x9412c8934813f 0x2440a08789106e 0x30c404680fd16f6)) (q (w 0x27c36f814f0e06 0x11c00d878f173a 0x1d9a023c3270e3e 0x1cf40a286df046e) (w 0x9643c7871f008e 0x11c39e81430e06 0x271c36f40478e3e 0x11c3c2878f02a6))) (q (q (w 0x2ec43c740478e3e 0x2eca046c0470f12 0x24612c80470282 0x5043c488c30f1d) (w 0x1e3c31f8b8e813f 0x23402387890812 0x2361628091013e 0x1e0a048c1ef045d)) (q (w 0x1e740a086b9149e 0x52c39e80470036 0x57204fc08d0e06 0xa7c59b40a1848a) (w 0x1cf40ab86de818b 0x27fc3c2814b02aa 0x5043c4878f001e 0x35e0468703008e))))) (q (q (q (q (w 0x1b7c3c7800f02ad 0x1e240a581550e7a 0x3660468703008e 0x11c3c4844b00f5) (w 0x1b7a03dc00f0282 0x1ec39e8149016e 0x1e1406b808d0e06 0x170203dc78f01b2)) (q (w 0x112c03d878908f6 0x56410a820b0f1e 0x27a03dc767008e 0x2e5c04e83890c66) (w 0x1e140aa86df041a 0x28c3c481db00f6 0x23438180470282 0x1e342c0878f0896))) (q (q (w 0xfd203dc01b0f3a 0x112c1a88bfb0602 0x2bc2078ab0816f 0xadc05b8797094e) (w 0x1a4435d8549013e 0xe241c784a10c66 0x2e5c3cd809d0a02 0xa441068ae912c2)) (q (w 0x1e443c281550dbe 0x28c3c487870eba 0x23438180470282 0x1e342c0878f0896) (w 0x31403d801b0f3a 0x11c02f804700f6 0xa7c024401b8f1e 0x52c0a487850dbe)))) (q (q (q (w 0x234381801b0e7a 0x5c4215401b808e 0x1e408c81de808f 0x17e1228aa08093) (w 0x14d203dc347064d 0xd843ba409d843e 0x2462a28090813f 0x1e3a051c2490931)) (q (w 0x69c1e9400f801e 0x14c01e8010815f 0x88a01ec1e900aa 0x146c15a81a7177a) (w 0x189c1e2861d135a 0xc0a029c1f10792 0x151c2054055870e 0x1e9c042827a816f))) (q (q (w 0x12e417040c58f1e 0x92206bc5bf05ca 0xc5412440d98366 0x6b206dc5bf0932) (w 0x188406240dd8dba 0x3f632e805c81df 0x127a07fc23d0f79 0xaf2087c8690492)) (q (w 0x3640ca4111847e 0x18ec12f40d98d0e 0x274c3e34115877e 0x135c1e9411782de) (w 0x4be11d83988233 0x1d2a09bc4450841 0x4ee19181398892 0x50e4ac80e50571)))))) (q (q (q (q (q (w 0x4920a2c337100d 0x2640548021168a 0x42092c03900d6 0x1ac16f8125012e) (w 0x2dcc0918220824b 0x10456487710306 0x2dcc1ff40418132 0x8cc11d860f04aa)) (q (w 0x4840ed804103ba 0x321c3b8832b03ae 0x26405480070042 0x4ec093835500f2) (w 0xbb461481090af6 0x1ac18f8371071a 0x8601c81250936 0x25c23f8bd309c1))) (q (q (w 0xb7c092831f0042 0x2e7a010c03900d6 0x11240238345026e 0xb7c13a820702fe) (w 0x29c435b404180d6 0x10404b81b71172 0xb7c0848021029a 0xe409d812700d6)) (q (w 0x10612780ca8043 0xc3c11c4047809a 0x16fc023803b07d6 0x11e22486390eea) (w 0x1402380250081 0xdc41c682eb173e 0xe431c806b063e 0x46c01a40258042)))) (q (q (q (w 0x8e410d830f023e 0x49c0c0842903ba 0x8c418784e0806b 0x13c0eb803b069a) (w 0xc9c01280c1006a 0xc7c1b8838b071a 0x18e43ba85bf00d6 0x156401084490072)) (q (w 0x8604c85b30132 0x11b2012c26b0795 0x1e7a01ac34502ee 0x25ba020c11702de) (w 0x11e193832f0892 0x1ac2a083710936 0x1e9c0728624809b 0xc143fa87bd1022))) (q (q (w 0x30b40ed81e7034e 0xafc27c801d11e2 0x2e7c4da80990922 0xdc41c5804d134e) (w 0x1ac05885411852 0xc3c28c404f8042 0x2e94290849d0153 0x215419387751402)) (q (w 0x30627c801d000a 0x26d4060804f0e95 0x2e7c01080b1009a 0x1ac2a0831f1852) (w 0x7427c809e809b 0x140548ba4809f 0xdac13e8be28153 0x39427881150846))))) (q (q (q (q (w 0x201c40586550f7a 0x30c3d3874b0fea 0x127405482bf021a 0x76c0f282d90972) (w 0x126c19787751402 0xe340268035009e 0x30a41b8831f05d6 0x1400e8541173e)) (q (w 0x1e404c80b10156 0x2b3c01c802100d6 0x66a002c0990922 0x76093867f06d2) (w 0x1a42010cb510ee1 0x1e3c56786d10712 0x13aa01ac5c7024e 0xa4c29387a701a6))) (q (q (w 0x9f439583350942 0xb541688bb303b6 0x1e3c171803504b6 0x13bc567874b024e) (w 0x286201ac8091016 0x268201ac03504b6 0x49c3c780d1052e 0x13666088068073)) (q (w 0x13e124854713fa 0x202c0ed8c1b0099 0x130423789ff101e 0x13c23d81d9034e) (w 0x63401c881105c6 0x18743488689044e 0xe241e480f51092 0x1c3c000807f078a)))) (q (q (q (w 0x1f4c12c82150416 0x2b3c3a5878f0da2 0x49c404880b09de 0xe611d8035101e) (w 0xcd2026cbb30e55 0x76c2978c1b05ba 0x5c2d682cd04c6 0x1a4411685450432)) (q (w 0x5e27783890d76 0x1bb2027c43b03a9 0x79419a86530c16 0x16b42a4804f03b6) (w 0x13040d382630352 0x1f443b1801708de 0xf243448691100a 0x1b441c48811101e))) (q (q (w 0x171c3d382e30f1e 0x49c01a80391432 0x2024567880b09de 0x1361dc804c802f) (w 0x179c408874b002e 0x1e9c3c786d1077e 0x49c01c8a190b8e 0x2024567880b09de)) (q (w 0x5c0f7804c802f 0x179c408874b0f4e 0xe450c85c7077e 0x1b44404880b09de) (w 0x5e093878f159e 0x69c0e58b5d0981 0x306c40384d90a0a 0x203c40584ef03b6))))))) (q (q (q (q (q (q (w 0xb8c00b82d5009b 0xf2434483890d22 0xd401c8a190b8e 0x49c3c78acf0da2) (w 0x5e404880b09de 0x204400b85630175 0xd440780391432 0x1e3c36888091016)) (q (w 0x5e59e8acf024e 0x25f414984ad02f9 0x49c33f825b1226 0x332401ac1e709f6) (w 0x179436780208073 0x1e9c39583cb01a6 0x1e3c61a82a30f92 0x201c2798039024e))) (q (q (w 0x1d2c3c786d11012 0x13ec00b8141159e 0x86489812703ce 0x18ac5a785e508bd) (w 0x34c58581a70d8a 0xa4c3d3829f0e56 0x2b3c3a5878f1012 0x49c0f380170282)) (q (w 0x86010891304fa 0x3943958a950fe9 0x75c0c682b101a6 0xfb410a870f00fe) (w 0x504567874b0f4e 0xb1c11d81e709f6 0x49c3c780170042 0x9e22380268073)))) (q (q (q (w 0xfec1d1404f8072 0x1fd40ea897f0202 0x13c40887d302c6 0x1ae27d802103ce) (w 0x3942a384630fe9 0x1fc3b882b10a52 0x63424b870f04e2 0x25f40eb84a107da)) (q (w 0x2b3c3a5878f0da2 0xd440781270282 0x204400b82c70476 0x13ec01081e7009e) (w 0x3312027c06b0f4e 0x13c01a81e70072 0xabc26a80ae8073 0xb0c0288c4d03aa))) (q (q (w 0x13c40384f30072 0x79c01a8021058e 0x1b4440487d309f6 0x5c093878f159e) (w 0x3d401581028043 0xe8c261801304b2 0x151c10481d5034e 0x212434489fd0a8a)) (q (w 0x171c17183c50792 0x96c4078c331022 0x1e3c36887d10fa6 0x13bc0a08acf0e96) (w 0x98440480211016 0xb2c11d8127100e 0x1b24015c017058e 0x16b42a2853c806b))))) (q (q (q (q (w 0x150c08c802d030a 0xcd440784a508ce 0x201440882e31836 0x1a44403830f04c2) (w 0x12141e486890712 0xb6404880b09de 0xcf427a809d13f9 0x1e04068880f0a8a)) (q (w 0x19ec350802d039a 0xb2424283c51092 0x1f4c015803503b6 0x5c3c78acf0da2) (w 0x2024010880b09de 0x108a015c127100e 0x105c0b583ef0092 0x19140c5828f0e56))) (q (q (w 0x20143e887630626 0x1e3c36881410e96 0xb640584ef024e 0x12a40168b870985) (w 0xb041dd82ff06fe 0x151c02b80bb0806 0xf2434483c51092 0x13bc093878f0da2)) (q (w 0xb6167823b1016 0xa4c01686a3101d 0x204400b8acf1012 0xb601082e30b8e) (w 0x1dc436780cd0991 0x1d2c01685c108a6 0x7e42f280170282 0x1b4440880211016)))) (q (q (q (w 0x2024093878f159e 0x1284293804c805b 0x202c27781db066a 0x76c19a84a10146) (w 0xf243488689005a 0x49c3c786d10712 0x202440584ef159e 0x8417185c70056)) (q (w 0x1742013c02b004e 0x114c3b8808b0a06 0x5043a581270f1e 0x1e9c404880b09de) (w 0x9c0108017065e 0xca200bc507159e 0x292010caad03de 0x95413e81db07f6))) (q (q (w 0x8430c8633057a 0x20fc20340218556 0x9e0a3808b0342 0x133c0d782651559) (w 0x9f418c402b847a 0x8fc12a811103b6 0xd6230844c805b 0xe63b6881b0fa1)) (q (w 0x952024c2491985 0x2bda026c63b136e 0x10c3de404f8322 0x13f40cb40519022) (w 0xcc018816880af 0xce14c8bc48063 0xdcc03e854515f9 0xa64286406b85ea)))))) (q (q (q (q (q (w 0x1d2c03f842280fb 0x20fc15e407f8e1e 0x6cc544409d825a 0x1e9c28187f48147) (w 0xde01b81ea8153 0xbf45cf88dd03ad 0x16fc12d82cf0a2e 0x2c6136812c815f)) (q (w 0x2e7c05dc2d305dd 0x168417e85770966 0x33a060c1fd0426 0x39405840cb8892) (w 0xd622980348163 0x81427180fb061d 0x3461fb8453026a 0xe8a069c15105cd))) (q (q (w 0xf1207ac2790066 0x1bc61441018132 0x77411a822f08b6 0xeec22a4103842e) (w 0x2640978522821b 0x1b3c06680a2822f 0x894474812c8233 0x330c248411b8132)) (q (w 0x26412a411f8132 0x48e04c82b28243 0x4c2092c0990259 0x264112412d8132) (w 0x4c604c8222825f 0x28aa09bc0990451 0x2641b9413b8132 0x52604c838e828f)))) (q (q (q (w 0xf220a6c099077d 0x2641e5414f8132 0x54e01c864082a3 0x191a0aac03911f1) (w 0xe42e741578072 0x56e01c85d282b3 0x10920b0c0990845 0x26428a41638132)) (q (w 0x59e04c846a82cb 0x14da0b4c09908e9 0xe4073416b8132 0x5b604c850081cf) (w 0x1120b7c0990b79 0x26411540458132 0x5ce04c83e682e3 0x19da0bbc0990659))) (q (q (w 0xe400a417b8132 0x2641db40158132 0x5fe04c852282fb 0xeaa0c1c09908c9) (w 0xe400141858132 0xe604c84368007 0x92088c0990221 0x26402940258132)) (q (w 0x62604c839480a7 0xb208ac0990229 0x264026402d8132 0x1ae04c806a809b) (w 0x27203fc09900fd 0x264058409d8132 0x52404881468133 0x2c622985188123))))) (q (q (q (q (w 0x1d2a06ac12b01a9 0x13bc27a40a7814e 0x4a6094830e828f 0x1f920cbc4ff03ed) (w 0x16fc04f405d80ba 0x3f61cb80fc813f 0x1b3a04dc09b06b9 0xdba0cdc08b0be6)) (q (w 0x67e0da8951127a 0x20420d0c1910c69 0x1ed40cc830f08b2 0x6960d98c268333) (w 0x6660cc87b50656 0x6a60da8a5703d9 0x1f3a0d5c4950021 0x9bc06680e51482))) (q (q (w 0x22c09b861b0c4e 0x6345dd84570cda 0xb7c23f81a71982 0x6ac0f880110512) (w 0x6ae10e88bb11da 0x1dc202bc0570379 0x87402b81ab169e 0x47c3c4405788fe)) (q (w 0x15e008847f00ae 0xcac48884491171 0x8ec0c68130823f 0x9f40d382cf03a6) (w 0x187c31589ad04de 0x10d421f413183e2 0xa6407a41ab854a 0x8ba0d6c19301eb)))) (q (q (q (w 0x32820d7c2150416 0x9f4088415f82be 0x37e06f81608223 0x15da0dbc1f1026d) (w 0x132a0dec25114d2 0x70e229897f07fa 0x6120e3c97f12e1 0x7f41aa85770cf2)) (q (w 0x31c3a541c98996 0x17943fa870f08ae 0x114c3f2802302a2 0x31c0de87a6818f) (w 0x114c3e98b730776 0x71c4ab41bd889e 0x115c3a5807f019a 0xeec01180c70f4e))) (q (q (w 0x114c0de878f16e6 0x2b4062407f889e 0x188422b8275024e 0x5045b98023029a) (w 0x1fc3b8870f0172 0x2d407c40b988a6 0x2e42288275016b 0x137a03fc07f0282)) (q (w 0x115c3a540b98386 0x2dcc03f810c818b 0x147c06240c788a6 0x1c3c3d380c70f1e) (w 0x2e414e40f98fea 0x1d2c11e81c08173 0x145c0f084570f7a 0x1e3c22987e50776)))))))) (q (q (q (q (q (q (q (w 0x20442c0814d021b 0x1fd407c80c70172 0x1fc3878b730776 0x33a063c44f08a6) (w 0x145c06740f9824e 0x2dcc03f80c70776 0x145c13a407f88a6 0x202c5828b3e818f)) (q (w 0x201c0a2836f09e2 0x157431187750322 0x1f4c03f8b730776 0x34c20c41bd88a6) (w 0x177433582430216 0xc4c319815702a6 0x50c4ac83750bea 0x6fc09140d38102))) (q (q (w 0x17d413f86330132 0x1ef413a895901a6 0x1d2c04088050ec6 0x8ec4c780dc8133) (w 0x1f944ac84b10bee 0x7c43a580e508a6 0x50405a40d38f1e 0xeec04c812701a6)) (q (w 0xef41e085b116e6 0x1d2c04087f506b6 0x1f94387807f08ae 0x6943ba40b588a6) (w 0x2d9c006855b0f02 0x1474266400d8536 0xdbc195880b146a 0xbdc24384f1028a)))) (q (q (q (w 0x103c0aa863d13c6 0x3cc0c2819b0026 0x124c39581c7019a 0x2dcc1dd800d1022) (w 0xef41e088050b62 0x1d2c04087f506b6 0x1f94387807f08ae 0x1e3c05a87a708a6)) (q (w 0x2b413a400d837a 0x2d43d3800d0282 0x362298b7308ae 0x2642bb820b0d15) (w 0x114c3f2851703fa 0x1fc2d883bb0f4e 0xf043fa8b7308ae 0x113c00687e5077a))) (q (q (w 0xbda04cc70f08a6 0x18f4404801309e6 0x25fc0aa81b301e6 0x103c1d6832b184e) (w 0xd542bb865f12d6 0x11540fe810d0392 0x201403f85b10996 0x2041de83c10fea)) (q (w 0x1f9438784570e96 0x2dcc04c80b91022 0x113c00683bb08a6 0x113c22b800d018e) (w 0x361dd845316e6 0x4e4bf8b290aed 0xd0a03fc48f0165 0x4a04cc1b30d2a))))) (q (q (q (q (w 0x112400640ad819a 0x2d622987e4801b 0x18ec1a085ef0029 0x91c1d480e30cbe) (w 0x1ef41ad80810312 0x20143fa84570e96 0x2d4093880f0ec6 0x14205ac44f001a)) (q (w 0x18cc2f58341002a 0x38c0c1865f0f4e 0x90402e80b701ca 0xd6c0c4836303be) (w 0x115c3a5880f0f1e 0x343b188050fea 0x113c22980b50ee2 0x197c02880ee80bb))) (q (q (w 0x113c3fa850906ca 0x204093801b0482 0x1d2c40782750296 0x114c02e877108ae) (w 0x40c2a64051801a 0x4d410280fb15c2 0x140d7405d88a6 0x12da05ac429009e)) (q (w 0xf54257854506aa 0x8140e0865f0d6a 0x91442140b7848e 0x114292815d1016) (w 0x15140ed82831022 0x5240bb817f0942 0x203c06187a702da 0x5fc0768664808b)))) (q (q (q (w 0x66457085810a9a 0x1d2c068805d01f6 0x81409a80b7048a 0x144006804504c2) (w 0x203c12384530fca 0x1163fa81270f7a 0xea41da808301cd 0xa0c2a583570706)) (q (w 0x30bc23c81b880bb 0x100429d847d0e96 0x1743d38135016e 0x9f42ee818b0d4e) (w 0x199c0d181db038a 0x5240bb817f0cba 0x1142d3815102da 0x1d8c028800d0fea))) (q (q (w 0x91c22987e5100a 0x113c09387bd101e 0x17642482ac808b 0x25640b785f90916) (w 0x115c3a5808101ca 0x20e22987e5100e 0x1e9c04180b50ee9 0x203c1238051001a)) (q (w 0x1fd402281270f7a 0x11405b80c4808b 0x203c22987e500a2 0x3e422781270f7a) (w 0x16fc1228166808b 0x2d4129832a816b 0x5440258090816f 0x17e4246805c8097)))))) (q (q (q (q (q (w 0x115c3a586cf0562 0xea41f880b5100e 0x163c2c08059049a 0x21412087f50b4e) (w 0x1e9c05a808280b3 0x21402c804b0fea 0x1e3c12084530ee2 0xce4219881080bb)) (q (w 0x594083872b04fa 0x256407280270552 0x115c40587bd0e96 0x20243ba84ef002e) (w 0x1f4c2df87a700ba 0x21402c804b0fea 0x114c3b8878f0482 0x5f441f811880bb))) (q (q (w 0x1dc43a5832b0107 0x1ef2048c78f08a6 0x1e3c22b8091016e 0x1272048c00d101e) (w 0x6340b380b781ee 0x255c56b82b102ca 0x9043fa85bf0e56 0x2e622b874b010a)) (q (w 0x6540c980b702c9 0x8406680f30d9e 0x202c3de874b0172 0x514277801708ae) (w 0x17404888090eea 0x90404280590096 0x16fc3e9880f0f1e 0x1143b88051001a)))) (q (q (q (w 0x33a010c44f08a6 0x30c2c088110086 0x202a02cc7f508a6 0x176278832b167a) (w 0x9d402e80b5100d 0x21402c804b0282 0x8400d880f0482 0x14422980450ee2)) (q (w 0x1162278457001a 0x1dd422b801704e9 0x1c3c2248021008a 0x5ac48c40218892) (w 0x12e2298bfe808b 0x114c224844f0071 0x1460258081001a 0x9441f480710d25))) (q (q (w 0x84229845506ee 0x31bc2ba40598892 0x334009897f070e 0x2a4265835502c6) (w 0x7f4040800d08a6 0x144224805d8042 0x16e2028c44f0096 0x114c195804f00d2)) (q (w 0x8412880070256 0x1fd465a87a6800f 0x1dc4040800d0a12 0x1a602c844908a6) (w 0x8f409d80e30029 0x1ea431d83410bde 0x197c3c1879f0ebe 0x1c60408877196e))))) (q (q (q (q (w 0x17b42f286330029 0x46c30f861901c2 0x1e9411e81f104f6 0x1d843fb87bb0f1a) (w 0x4ba038c08100e2 0x8bc0f78b97047a 0x187432c83a906aa 0x21601081fd001a)) (q (w 0x1dc404089590f4d 0x44c00a409188a6 0x1e343d283d10056 0x4ec01487610fee) (w 0x17e40488081025a 0x2043de80850c6e 0x114c3b8806900e2 0x56224800d00a2))) (q (q (w 0xcac1b78aa10289 0x112400a8051000e 0x14e407f817c800f 0x17e42fa86590c66) (w 0x3404c800f0232 0x1c2c3b880150042 0x1ca015c453000e 0x1541f2839303fe)) (q (w 0x114c0098bd7023e 0x21dc23840558042 0x17e406d8659095a 0x2bfc02a80cd0276) (w 0x84006802b0492 0x2ac385877100a2 0x114c00a80d9000e 0x512003c32b0256)))) (q (q (q (w 0xcac00380510056 0x2aac2ba40078892 0x334009897f070e 0xea432f83410276) (w 0x340fe84cb06aa 0x114c38587710042 0xae003801500b2 0xc3c5c28a530131)) (q (w 0x114c0f084cb08ce 0xac0108007002a 0x1e22784490656 0x32c00384570271) (w 0x562298038800f 0x114c0ef800d089e 0x1743a5402b824e 0x1c01584530ee2))) (q (q (w 0xae2248457089e 0x3e00780130f05 0x7bc0998b5f026d 0x16fc007829304ee) (w 0x21dc32f86210042 0x49c3b881df001a 0x4ec06687a708a6 0x21dc32f8341196e)) (q (w 0x49c3b881df001a 0x1fd43a58453000e 0x12b400b8968801f 0x1c0108527033a) (w 0x113c22b800f0056 0x2e5c07e8130801f 0xa7c14987a719aa 0x342df891303ce))))))) (q (q (q (q (q (q (w 0x8412d85b10ee2 0x202a006c12708a6 0x201c195800d09e2 0x3c015800708ae) (w 0x244c195400d889e 0x143c18384b50182 0x7f4293825b07d2 0x1c01084530a2e)) (q (w 0x1124227800d001e 0x8409e80a6801b 0x115c0068141000e 0xc9a003c70f0892) (w 0x1124003400d8672 0x3e4b18010800f 0x16fc026823b11f6 0x2ebc0074021800e))) (q (q (w 0x256411d87a711f6 0x6444a48109009a 0x3e2df80070eea 0x1dd40078079009d) (w 0x56c0c3817a801f 0xbdc051864b0492 0x3343d382f90032 0x223c01280df0052)) (q (w 0x1e3c04588910d9e 0x5342438775001e 0xd6c0a885e50202 0x8c02587f50e96) (w 0x1140bb400f88ae 0x18842df86550f7a 0x113c0074019829a 0x6600c878e801f)))) (q (q (q (w 0x1d2a014c04f0ee9 0x5403c80290032 0x3c22b804b089e 0xc40b8400f855e) (w 0x30b45ed81ed041e 0x84463185e5089e 0xde40a8807917a6 0x2f642dc834d1292)) (q (w 0x16fc12b8191084e 0xa600780070eea 0x4c015c8510fe9 0x3c1dd8161019a) (w 0x22c3c7400f889e 0xa43b8800f0063 0xc400a400f88a6 0xa43b8800f089e))) (q (q (w 0x3e22b874b08a6 0x3e007844f0045 0x92400ac19f04d1 0x1c2df8191093e) (w 0x1e9c0c6810e8053 0x1954045891904f6 0x1f4c2df8029011a 0x1c3ba814d0c42)) (q (w 0xe6229800f0ee2 0x7bc3d3802b0835 0x24f42dc8379034e 0x1c3ba82570322) (w 0x4c06c80f2808b 0x1ac1dd81f10f4e 0x114046808b10ea 0x54432e835d0072))))) (q (q (q (q (w 0x1fd41ad80070eea 0x3c3b88457089e 0xabc22b874b08a6 0x4e319802c801f) (w 0x1dd40c889490029 0x1dd402485bf000e 0x223c0bd85f8802b 0x1e3c3fa808b03e2)) (q (w 0x2282016c4530ee2 0x11bc05940398b7e 0x1fd401681f106b6 0x114c3b880458f1e) (w 0x1dd425d80830f4e 0x12622987e50f1e 0x10fc4ab840d0309 0x1f4c3fa829b0356))) (q (q (w 0x1cac07980f4809b 0x13440885471166 0x1fd41ad87d30eea 0x114c3f2878f0116) (w 0x13401687a6809b 0x654277880b0072 0x195402482491012 0x1dd440787bd002a)) (q (w 0x56227800f0b62 0x188c23880bf0709 0x65c03c87710342 0x109c5ec83791292) (w 0x114c2df82570322 0x262016c44f000e 0x17e432c88750776 0x1e9c3c7835b0232)))) (q (q (q (w 0xb43b8844f0fea 0x114c3ba800f002a 0x17e4237817a8093 0x22c1ad888f0166) (w 0x114024404d83e2 0x1dc422785b10976 0x1dd40078015005a 0x2be4405402d88a6)) (q (w 0x3c2df880909de 0x5600a802d0492 0x1d2a016c0f10065 0x28a00ac457002a) (w 0xd743ba829501e6 0x9ba019c457002a 0x5ec0d380458c52 0x7c4059846f09a6))) (q (q (w 0x2341ad80e50116 0x1e9c22780290fea 0x1dd42df84bb0066 0x1dc400785b1000e) (w 0xce00a87d308a6 0x202c04f88a70359 0x12f402240498eea 0x159c0f880eb02f6)) (q (w 0x22c02487a701ca 0xa40ca87f5011a 0x202412484ef089e 0x1c3ba880f0066) (w 0x114c3b8800f0b62 0x543e9830506ba 0x12b405e402988ae 0xcc40484ef1016)))))) (q (q (q (q (q (w 0xc1400787750052 0x115c3a58457002a 0x561348006801f 0x9a2014c08b036d) (w 0x3c1b789510fa6 0x140a019c0070eea 0x22c0cd81f100fe 0x201c3d3878f06b6)) (q (w 0x12ec3fa874b0056 0x12c227802308ae 0x1dd45508033001e 0x166a022c00f06de) (w 0x1514206827d0506 0x263c2998173022e 0x1d2c0a7835b0056 0x1e9c0a2833d0fea))) (q (q (w 0x1dc422784570f7a 0x1141578453001e 0x1dd404b80208093 0x1c63b87d3000e) (w 0xc02d80de8043 0x1d2c1ad858301d2 0xbcc22784570fea 0x263c010818d02d2)) (q (w 0x5440a7814d0cce 0x1d8c4048807028a 0x12413087e50f7a 0xabc229800f043a) (w 0x2fd42e84021808a 0x51419e814f131e 0xabc00787a70f1e 0x114c0108771008a)))) (q (q (q (w 0x179405681248093 0x3a4001404b82a2 0x2243ae87950b06 0xe6c63f808b010e) (w 0x1dc43ba80930096 0x544333826108a6 0x113c157814f131e 0x6443a85610776)) (q (w 0x115c3fa874b06b6 0x1974403878f089e 0x1dc402282af02a2 0x3c024802108a6) (w 0xe022800f028a 0xd1c01e800b0375 0x203a005c00710de 0x8cc0c68439028e))) (q (q (w 0xcc404800f100e 0x86003824f1016 0x7a400584730029 0x14440f785450042) (w 0x113c3fa835b0b06 0x5043ba835d060a 0x201c3e980030ee2 0x263c019833d1012)) (q (w 0x3c080867b029e 0x51422b82af08a6 0x14a00ac00f0066 0xabc2df87a70056) (w 0x1d2c3de80150036 0x860018775089e 0x554185831707e5 0x14440f981590702))))) (q (q (q (q (w 0x202419e858301d2 0xbc417980211542 0x1fd4284835b004a 0x1dd43a5808b089e) (w 0x5400d877106de 0x201c40287630006 0x1a240a886670cba 0x114c007814f131e)) (q (w 0x1ec4054015855e 0x115c182801509e2 0x11240078003100e 0x1e9a007c1b10007) (w 0x1dc4007808b006e 0x5606a84530006 0x180c0f38a35089e 0x1e9a010c003000e))) (q (q (w 0x1dc4011800f009a 0x25b4153400f88a6 0x114c02181b3064e 0x3c3fa40258006) (w 0x113c01084bb004a 0x504031811c801f 0x4ac001800f0043 0x5c001400f8892)) (q (w 0x3e1958449001e 0xc0f386030029 0xb0a00ac0070eea 0xa8442d81d7003a) (w 0x1dd40f385bf07da 0x5d44ff401d800e 0x96003877503ce 0x9463e844f0029)))) (q (q (q (w 0x1c09580030c06 0x1dc40188160802b 0x114c0018127004b 0x1e4a015c0d50046) (w 0xa2018c79709e2 0x189c30e826f133a 0x1b3c0f885f70bf2 0x35401587ab0062)) (q (w 0xc09387710b7e 0x8c00a8775001e 0x1c001860308a6 0x843ba4015889e) (w 0xdbc55080168043 0x4ac01080150eea 0x1d2c2248003001e 0x8ca001c44908ae))) (q (q (w 0x1c0c8824f03ba 0x354012400f8006 0x9740fe8bda802b 0x1caa011c003000e) (w 0x1dc43c78655004e 0x9cc020402588a6 0x18cc0ed836704fa 0x1b3c24b85f503ae)) (q (w 0x8c5cb80350aea 0x97416c81fd033a 0x3c00a87a7004a 0x1dc400387750b7e) (w 0xc06a867108a6 0x18cc0ed8122804f 0x6d42fa804114aa 0xc3c23f8125042e))))))))) (q (q (q (q (q (q (w 0x21ac03c8005045e 0x23c0fd81dd0472 0xc0038453049e 0x12d2014c77501aa) (w 0xf841ec8575001a 0x3612e82d903fa 0x125400387a7004a 0xc33880270052)) (q (w 0x1e9c133809c804b 0x19c65786150116 0x19c406a80250012 0x1dd2004c4530ee2) (w 0xe741934025801e 0x6d452a822f042e 0x11fc002830f003e 0x7ec0ee823910d6))) (q (q (w 0x1dd4001824f011e 0x9e0128453000e 0x65401c80bb0021 0x9142968951165a) (w 0xcfc19340118006 0x28427640298356 0xc2a782a5042e 0x25440880290057)) (q (w 0x1ef43c786550116 0xc24a84530ee2 0x1fd400480270f4e 0x2044009880a8013) (w 0x223c04a84f10bea 0x203c00c81450116 0x1ef43c78655100e 0x114c3b887a70b1e)))) (q (q (q (w 0x263fa8009004e 0x125c0eb851303d9 0x9741ec80350aea 0x8c2df82d903fa) (w 0x4e00387750006 0x660018009092a 0xc24a800d000d 0x2b52004c0090032)) (q (w 0xbf4117802f042e 0x6d4437803b0352 0x9a4002830f003e 0x7ec0ee823900ee) (w 0xc0038453011e 0x63c0a08775004a 0x2a006c3050fa6 0xb4c01f400b8022))) (q (q (w 0x134c4a8805700da 0x914296819509d2 0x1dc3ba80030b7e 0x5e200cc02b000e) (w 0x13bc08a84e503b6 0x1ef432a880b0506 0xac40880191012 0x63c0a087750016)) (q (w 0x39418280c30fa6 0x2400687a70fea 0xa9421985128017 0x5ac1d840198006) (w 0x210c27881150202 0x1ef432a880b0506 0x6c40780030b7e 0x64408401b900e))))) (q (q (q (q (w 0x34005807b0036 0xc1406187d3031e 0x4a005c0090f4e 0x4a2006c00b0fa6) (w 0x15d419d84b503d2 0x9741f083d9006a 0xc00382d903fa 0xc143e9800b001a)) (q (w 0x263a587750012 0x13a42698885093d 0x96400185bf048a 0x243ba8017000e) (w 0x256c26384e88017 0x79c1f6801d098a 0x1c3ba80030b7e 0x5d40238be8801b))) (q (q (w 0x16fc57682a1042e 0x4e00386030006 0x4c4558ccf0029 0x114c0038603001a) (w 0x24010800b024e 0x180c003400d8e96 0x2c0f380ae8027 0x3400487750006)) (q (w 0xf8425a401588a6 0x2c00a82d90a4e 0x1c0048003001a 0x14c4586400988ae) (w 0xc229829b042e 0x32403d81808017 0x80419c8ab707c6 0x32a418480650412)))) (q (q (q (w 0x4fc0f084530a1a 0x2400584950022 0x2e00387750006 0x2940c980750939) (w 0x121c2df829901ae 0xc03e400d8006 0xb45cf82d88023 0xc00384530996)) (q (w 0x41463b8060802b 0x2e14117806f000a 0x2c40f0830f0d2a 0x243ba8003000e) (w 0x78414c86be800b 0x203a00cc0030162 0x202c011800b0222 0x4404815109de))) (q (q (w 0x1ef405881e1048a 0x2b5c2fa86330bca 0x24007878f0e56 0xc04d874b0fea) (w 0x622987e50eea 0xc14092883f0241 0x341fd81db03d2 0x5405280cd0caa)) (q (w 0x1f4c3de82990022 0xc007878f0116 0x114c3f287750012 0x14000c0010e96) (w 0x1dd400c80088017 0x622b80010016 0x400b800300bd 0x4c00287750012)))))) (q (w 0x24000815f0002 0x2444224844f000e 0x656 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h23 h48 h59 h71 h90 h95 h99 h101 h103 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2241822 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4131,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u90 Z1268 90),(R (R Z2323 u101 101) u125 125),Z3488⟩,⟨Z519,Z1503,(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨Z663,(R u98 Z1836 98),(R u127 Z2847 127),(R Z3922 u23 23)⟩,⟨Z827,(R u34 Z2131 34),(R u63 Z3127 63),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z172,Z4160,Z172,Z172⟩,Z1344,Z2359,Z3579⟩,⟨Z555,(R u90 Z1539 90),Z2647,Z3837⟩,⟨Z718,(R u98 Z1949 98),Z2904,Z3945⟩,⟨(R u18 Z982 18),Z2181,(R (R Z3224 u125 125) u128 128),Z4052⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1404,(R u63 Z2398 63),Z3633⟩,⟨Z597,Z1631,Z2722,Z3876⟩,⟨Z777,(R u103 Z2044 103),(R Z2963 u125 125),Z3966⟩,⟨(R u18 Z1081 18),Z2232,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4075⟩⟩,⟨⟨(R u1 Z426 1),Z1447,Z2476,Z3733⟩,⟨Z632,(R u98 (R u65 Z1695 65) 98),Z2782,Z3902⟩,⟨Z810,Z2094,Z3071,Z3997⟩,⟨Z1201,Z2269,Z3333,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4136 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1280,(R (R Z2327 u101 101) u125 125),Z3495⟩,⟨Z530,Z1514,Z2597,Z3803⟩,⟨Z668,(R u98 Z1841 98),Z2859,Z3927⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),(R u63 Z3137 63),Z4037⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4164,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1367 u59 59),Z2367,Z3593⟩,⟨Z560,(R u63 Z1560 63),Z2665,Z3854⟩,⟨Z723,(R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103),(R Z2910 u128 128),Z3951⟩,⟨Z1032,(R Z2193 u59 59),(R Z3229 u128 128),Z4057⟩⟩,⟨⟨Z369,Z1414,(R u127 (R u103 Z2416 103) 127),Z3642⟩,⟨Z614,Z1646,Z2739,Z3881⟩,⟨Z782,Z2051,Z2977,Z3971⟩,⟨(R u18 Z1094 18),Z2252,(R u63 Z3269 63),Z4081⟩⟩,⟨⟨(R u65 Z446 65),Z1469,(R Z2485 u128 128),Z3741⟩,⟨Z638,(R u98 Z1735 98),(R (R Z2804 u86 86) u114 114),Z3907⟩,⟨Z814,Z2102,(R Z3092 u59 59),(R Z4018 u23 23)⟩,⟨Z1218,Z2275,Z3341,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4140 u48 48),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u90 (R u82 Z1323 82) 90),Z2339,Z3553⟩,⟨Z543,(R Z1525 u26 26),(R Z2615 u59 59),Z3826⟩,⟨Z677,Z1905,Z2883,Z3935⟩,⟨Z961,(R u98 Z2157 98),Z3177,Z4042⟩⟩,⟨⟨(R u65 Z226 65),Z1381,Z2371,Z3613⟩,⟨Z564,(R u63 Z1572 63),Z2681,Z3861⟩,⟨Z749,Z2011,Z2922,Z3957⟩,⟨Z1063,Z2200,(R u63 Z3238 63),Z4062⟩⟩,⟨⟨(R Z402 u71 71),(R u90 Z1424 90),(R u127 Z2424 127),Z3665⟩,⟨Z620,(R (R Z1655 u95 95) u128 128),(R (R Z2751 u101 101) u125 125),Z3885⟩,⟨Z789,Z2057,(R u90 Z2995 90),Z3976⟩,⟨Z1168,Z2257,Z3318,(R Z4085 u48 48)⟩⟩,⟨⟨(R u65 Z452 65),Z1478,Z2499,Z3765⟩,⟨Z650,Z1754,(R u63 Z2811 63),Z3912⟩,⟨Z818,Z2112,Z3111,(R Z4023 u23 23)⟩,⟨Z1248,Z2295,Z3451,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u90 (R u82 Z1332 82) 90),(R Z2355 u48 48),Z3572⟩,⟨Z548,(R u90 Z1532 90),(R (R Z2641 u99 99) u123 123),Z3830⟩,⟨Z695,(R u98 Z1942 98),Z2891,Z3939⟩,⟨(R (R Z966 u81 81) u84 84),Z2171,Z3201,Z4047⟩⟩,⟨⟨Z261,(R (R Z1393 u95 95) u123 123),Z2377,Z3617⟩,⟨Z584,Z1627,(R (R Z2699 u84 84) u114 114),Z3868⟩,⟨(R Z773 u95 95),(R u103 Z2040 103),(R Z2938 u59 59),Z3961⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2222 u99 99) u123 123),(R u63 Z3245 63),Z4068⟩⟩,⟨⟨(R u1 Z414 1),(R u90 Z1432 90),Z2463,Z3719⟩,⟨Z627,(R u34 (R u1 Z1666 1) 34),Z2762,Z3897⟩,⟨Z806,Z2067,Z3003,Z3980⟩,⟨(R (R Z1181 u71 71) u95 95),Z2265,Z3325,Z4094⟩⟩,⟨⟨Z512,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u114 114),Z3786⟩,⟨Z657,(R u34 Z1801 34),(R u127 (R u103 Z2840 103) 127),Z3916⟩,⟨Z822,(R u34 Z2119 34),(R Z3121 u123 123),(R Z4029 u23 23)⟩,⟨(R u90 Z1262 90),Z2302,Z3463,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1273,(R Z2324 u101 101),Z3489⟩,⟨Z521,Z1504,(R u34 (R u18 Z2560 18) 34),Z3797⟩,⟨Z664,(R u98 Z1837 98),(R u127 (R u103 Z2849 103) 127),Z3923⟩,⟨Z828,(R u34 Z2134 34),(R u63 Z3128 63),Z4034⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,(R Z1363 u59 59),Z2361,Z3582⟩,⟨Z556,Z1542,Z2652,Z3840⟩,⟨Z719,(R u98 Z1950 98),(R Z2906 u128 128),Z3946⟩,⟨(R u18 Z983 18),Z2183,(R (R Z3225 u125 125) u128 128),Z4054⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1411,(R u63 Z2401 63),Z3635⟩,⟨Z598,Z1632,Z2724,Z3877⟩,⟨Z778,(R u103 Z2045 103),(R (R Z2964 u123 123) u125 125),Z3967⟩,⟨(R u18 Z1083 18),Z2233,(R u63 Z3265 63),Z4076⟩⟩,⟨⟨(R u65 Z434 65),Z1452,Z2479,Z3735⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),Z2787,Z3903⟩,⟨Z811,Z2096,Z3085,(R Z3999 u48 48)⟩,⟨Z1202,Z2270,Z3335,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4137 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u90 (R u82 Z1316 82) 90),(R (R Z2328 u101 101) u125 125),Z3496⟩,⟨Z531,Z1515,Z2600,Z3805⟩,⟨Z669,Z1860,Z2872,Z3929⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z2151 98),(R u63 Z3138 63),Z4039⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4165,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1369,Z2368,Z3595⟩,⟨Z561,(R u63 Z1563 63),Z2670,Z3858⟩,⟨Z724,(R u103 (R (R Z2008 u71 71) u101 101) 103),(R Z2911 u128 128),(R Z3952 u48 48)⟩,⟨Z1043,(R Z2195 u59 59),(R u63 Z3232 63),Z4059⟩⟩,⟨⟨Z395,(R Z1415 u26 26),(R u127 Z2418 127),Z3644⟩,⟨Z617,Z1649,(R (R Z2747 u101 101) u125 125),Z3882⟩,⟨Z783,Z2052,(R Z2990 u26 26),(R Z3972 u48 48)⟩,⟨Z1156,Z2254,(R u63 Z3271 63),Z4082⟩⟩,⟨⟨(R u65 Z447 65),Z1470,(R Z2486 u128 128),Z3745⟩,⟨Z646,(R u98 Z1736 98),(R (R Z2805 u86 86) u114 114),Z3908⟩,⟨Z815,Z2103,(R Z3093 u59 59),(R Z4019 u23 23)⟩,⟨Z1228,Z2276,Z3432,Z4119⟩⟩⟩,⟨⟨⟨⟨Z88,Z4143,Z88,Z88⟩,(R u90 (R u82 Z1325 82) 90),Z2348,Z3559⟩,⟨Z544,(R u90 Z1527 90),(R Z2616 u59 59),Z3827⟩,⟨Z678,(R u34 Z1910 34),Z2884,Z3936⟩,⟨Z962,(R u98 Z2158 98),Z3198,Z4044⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),Z2374,Z3614⟩,⟨Z565,Z1606,Z2690,Z3862⟩,⟨Z754,Z2027,(R Z2933 u59 59),Z3958⟩,⟨Z1064,(R (R Z2217 u99 99) u123 123),(R u63 Z3239 63),Z4063⟩⟩,⟨⟨(R Z403 u71 71),Z1426,(R u127 (R u103 Z2425 103) 127),Z3670⟩,⟨Z621,(R (R Z1656 u95 95) u128 128),(R (R Z2752 u101 101) u125 125),Z3886⟩,⟨Z791,Z2063,Z2997,Z3977⟩,⟨(R Z1177 u95 95),Z2259,Z3319,(R Z4086 u48 48)⟩⟩,⟨⟨Z455,Z1490,Z2511,Z3771⟩,⟨Z652,Z1766,(R u63 Z2817 63),Z3913⟩,⟨Z819,Z2114,(R (R Z3118 u123 123) u128 128),(R Z4024 u23 23)⟩,⟨Z1251,Z2297,Z3458,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4157,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u90 Z1337 90),Z2356,Z3574⟩,⟨Z550,(R u90 Z1533 90),(R Z2643 u99 99),Z3832⟩,⟨Z700,(R u98 Z1943 98),Z2897,Z3940⟩,⟨(R (R Z967 u81 81) u84 84),Z2174,Z3220,Z4048⟩⟩,⟨⟨Z262,Z1394,Z2380,Z3619⟩,⟨Z588,Z1628,Z2700,Z3873⟩,⟨(R (R Z774 u71 71) u95 95),(R u103 Z2041 103),(R (R Z2959 u123 123) u125 125),(R Z3963 u23 23)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2223,(R u63 Z3246 63),Z4069⟩⟩,⟨⟨(R u1 Z420 1),(R u90 Z1433 90),Z2465,Z3721⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2767,Z3898⟩,⟨Z807,Z2076,(R u90 Z3004 90),(R Z3981 u23 23)⟩,⟨Z1182,Z2266,Z3327,Z4096⟩⟩,⟨⟨Z513,(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u114 114),Z3787⟩,⟨Z658,(R u34 Z1802 34),(R u127 Z2841 127),Z3917⟩,⟨Z823,(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128),(R Z4030 u23 23)⟩,⟨(R u90 Z1264 90),Z2303,Z3464,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4133 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1274,(R Z2325 u125 125),Z3491⟩,⟨Z522,Z1509,(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z666,(R u98 Z1838 98),(R u127 Z2850 127),Z3924⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2137 34),(R u63 Z3135 63),Z4035⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4162,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R Z1364 u59 59),Z2363,Z3589⟩,⟨Z557,(R u90 Z1545 90),Z2654,Z3841⟩,⟨Z720,(R u103 (R (R Z2005 u99 99) u101 101) 103),(R Z2907 u128 128),Z3948⟩,⟨(R u18 Z985 18),Z2185,(R (R Z3226 u125 125) u128 128),Z4055⟩⟩,⟨⟨Z302,Z1412,(R u127 Z2411 127),Z3639⟩,⟨Z607,Z1643,Z2727,Z3879⟩,⟨Z779,(R u103 Z2046 103),Z2965,Z3968⟩,⟨(R u18 Z1087 18),Z2239,(R u63 Z3266 63),Z4077⟩⟩,⟨⟨(R u65 Z437 65),Z1453,(R Z2482 u128 128),Z3737⟩,⟨Z634,(R u98 Z1730 98),Z2793,Z3904⟩,⟨Z812,Z2097,Z3086,Z4007⟩,⟨Z1216,Z2271,Z3337,(R Z4115 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4138 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u90 (R u82 Z1319 82) 90),Z2329,Z3517⟩,⟨Z539,Z1516,Z2604,Z3806⟩,⟨Z670,Z1872,Z2880,Z3930⟩,⟨Z917,(R u98 Z2152 98),(R u63 Z3139 63),Z4040⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4166,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1370,Z2369,Z3596⟩,⟨Z562,(R u63 Z1566 63),Z2678,Z3859⟩,⟨Z747,(R u103 (R (R Z2009 u71 71) u99 99) 103),Z2912,Z3955⟩,⟨(R Z1044 u23 23),(R Z2196 u59 59),(R u63 Z3235 63),Z4060⟩⟩,⟨⟨Z398,(R u90 Z1421 90),(R u127 Z2420 127),Z3649⟩,⟨Z618,(R Z1653 u95 95),(R Z2749 u101 101),Z3883⟩,⟨Z785,Z2054,Z2992,Z3973⟩,⟨Z1159,Z2255,(R u63 Z3273 63),Z4083⟩⟩,⟨⟨(R u65 Z449 65),Z1471,(R Z2487 u128 128),Z3756⟩,⟨Z647,(R u98 Z1739 98),Z2806,(R Z3909 u48 48)⟩,⟨Z816,Z2109,(R Z3094 u59 59),(R Z4020 u23 23)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2278,Z3437,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4153,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u90 (R u82 Z1329 82) 90),Z2349,Z3560⟩,⟨Z545,Z1529,(R Z2620 u59 59),Z3828⟩,⟨Z692,(R u34 Z1916 34),Z2885,Z3937⟩,⟨Z963,(R u98 Z2160 98),Z3199,Z4045⟩⟩,⟨⟨(R (R Z244 u71 71) u101 101),(R (R Z1390 u95 95) u123 123),Z2375,Z3615⟩,⟨Z568,Z1618,(R (R Z2696 u84 84) u114 114),Z3864⟩,⟨Z757,Z2030,(R Z2934 u59 59),Z3959⟩,⟨Z1065,(R Z2219 u123 123),(R u63 Z3240 63),Z4064⟩⟩,⟨⟨(R Z404 u71 71),Z1427,(R u127 Z2427 127),Z3716⟩,⟨Z622,(R (R Z1657 u95 95) u128 128),Z2753,Z3895⟩,⟨Z794,Z2064,(R u90 Z2998 90),Z3978⟩,⟨(R (R Z1179 u71 71) u95 95),Z2261,Z3323,Z4092⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z1495 u95 95) u125 125),Z2512,Z3774⟩,⟨Z654,(R Z1768 u39 39),(R u127 Z2834 127),Z3914⟩,⟨Z820,Z2115,(R (R Z3119 u123 123) u128 128),(R (R Z4025 u23 23) u48 48)⟩,⟨(R Z1256 u26 26),Z2299,Z3460,(R Z4124 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1341,Z2357,Z3575⟩,⟨Z551,Z1536,(R (R Z2645 u99 99) u123 123),Z3833⟩,⟨Z701,(R u98 Z1944 98),Z2898,(R Z3943 u23 23)⟩,⟨(R u18 Z971 18),Z2175,Z3222,Z4049⟩⟩,⟨⟨Z275,Z1400,Z2382,Z3620⟩,⟨Z590,Z1629,Z2716,Z3874⟩,⟨(R (R Z775 u71 71) u95 95),(R u103 Z2042 103),(R (R Z2960 u123 123) u125 125),Z3964⟩,⟨(R Z1075 u81 81),Z2227,(R u63 (R Z3247 u59 59) 63),(R Z4070 u48 48)⟩⟩,⟨⟨(R u1 Z423 1),(R u90 Z1436 90),Z2468,Z3722⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),Z2768,(R Z3900 u23 23)⟩,⟨Z808,Z2091,(R u90 Z3007 90),Z3983⟩,⟨Z1197,Z2267,Z3328,Z4098⟩⟩,⟨⟨Z516,Z1500,(R (R Z2539 u81 81) u114 114),Z3789⟩,⟨Z659,(R u34 Z1810 34),(R u127 Z2843 127),Z3918⟩,⟨Z824,(R u34 Z2126 34),(R u63 Z3125 63),(R Z4031 u23 23)⟩,⟨(R u90 Z1265 90),Z2309,Z3465,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4135 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1277,(R (R Z2326 u101 101) u125 125),Z3493⟩,⟨Z525,Z1510,Z2594,Z3801⟩,⟨Z667,(R u98 Z1839 98),(R u127 (R u103 Z2852 103) 127),Z3925⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2145 98),(R u63 Z3136 63),Z4036⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4163,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R Z1366 u59 59),Z2365,Z3591⟩,⟨Z558,(R u63 Z1557 63),Z2664,Z3849⟩,⟨Z722,(R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103),(R Z2909 u128 128),Z3950⟩,⟨Z1023,(R Z2191 u59 59),(R (R Z3227 u125 125) u128 128),(R Z4056 u48 48)⟩⟩,⟨⟨Z353,Z1413,(R u127 Z2414 127),Z3641⟩,⟨Z612,Z1644,Z2733,Z3880⟩,⟨Z780,(R u103 Z2047 103),Z2966,Z3970⟩,⟨(R u18 Z1089 18),Z2250,(R u63 Z3268 63),Z4078⟩⟩,⟨⟨(R u65 Z443 65),Z1454,(R Z2484 u128 128),Z3739⟩,⟨Z637,(R u98 Z1731 98),(R (R Z2802 u86 86) u114 114),Z3905⟩,⟨Z813,Z2100,Z3087,(R Z4017 u23 23)⟩,⟨Z1217,Z2273,Z3339,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4139 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 (R u82 Z1322 82) 90),Z2337,Z3525⟩,⟨Z541,Z1520,Z2606,Z3823⟩,⟨Z671,(R Z1875 u39 39),Z2881,(R Z3931 u48 48)⟩,⟨Z960,(R u98 Z2154 98),(R u63 Z3140 63),(R Z4041 u48 48)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4167,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1375,Z2370,Z3602⟩,⟨Z563,(R u63 Z1569 63),Z2679,Z3860⟩,⟨Z748,(R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103),Z2919,Z3956⟩,⟨(R Z1046 u23 23),Z2197,(R u63 Z3236 63),Z4061⟩⟩,⟨⟨Z399,(R u90 Z1423 90),(R u127 (R u103 Z2422 103) 127),Z3661⟩,⟨Z619,(R (R Z1654 u95 95) u128 128),(R (R Z2750 u101 101) u125 125),Z3884⟩,⟨Z788,Z2055,Z2994,Z3975⟩,⟨Z1162,Z2256,Z3317,Z4084⟩⟩,⟨⟨(R u65 Z450 65),Z1473,Z2488,Z3763⟩,⟨Z648,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z2808 63),Z3910⟩,⟨Z817,Z2111,(R Z3096 u59 59),(R Z4021 u23 23)⟩,⟨Z1235,Z2285,Z3439,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4154,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u90 (R u82 Z1331 82) 90),(R Z2351 u48 48),Z3561⟩,⟨Z546,Z1530,Z2624,Z3829⟩,⟨Z694,(R u34 Z1922 34),Z2888,Z3938⟩,⟨(R (R Z964 u81 81) u84 84),Z2170,Z3200,Z4046⟩⟩,⟨⟨Z249,(R (R Z1392 u95 95) u123 123),Z2376,Z3616⟩,⟨Z571,Z1620,(R (R Z2697 u84 84) u114 114),Z3866⟩,⟨Z763,(R u103 Z2039 103),(R Z2935 u59 59),Z3960⟩,⟨Z1069,(R (R Z2221 u99 99) u123 123),(R u63 Z3244 63),Z4066⟩⟩,⟨⟨(R u1 Z411 1),Z1430,(R u127 (R u103 Z2428 103) 127),Z3718⟩,⟨Z626,(R u34 (R u1 Z1663 1) 34),Z2755,Z3896⟩,⟨Z805,Z2065,(R u90 Z3001 90),Z3979⟩,⟨(R (R Z1180 u71 71) u95 95),Z2262,Z3324,Z4093⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z1496 u95 95) u125 125),Z2525,Z3784⟩,⟨Z656,(R Z1769 u39 39),(R u127 Z2837 127),Z3915⟩,⟨Z821,Z2116,(R (R Z3120 u123 123) u128 128),(R Z4028 u23 23)⟩,⟨(R Z1260 u26 26),Z2300,Z3462,Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u71 71) u99 99),Z4159,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,Z1343,Z2358,Z3578⟩,⟨Z554,(R u90 Z1538 90),(R (R Z2646 u99 99) u123 123),Z3835⟩,⟨Z711,(R u98 Z1948 98),Z2901,Z3944⟩,⟨(R u18 Z981 18),Z2177,Z3223,Z4050⟩⟩,⟨⟨Z288,Z1401,(R u63 Z2394 63),Z3632⟩,⟨Z592,Z1630,Z2721,Z3875⟩,⟨(R (R Z776 u71 71) u95 95),(R u103 Z2043 103),(R (R Z2961 u123 123) u125 125),Z3965⟩,⟨(R u18 Z1077 18),Z2231,(R u127 Z3260 127),Z4074⟩⟩,⟨⟨(R u1 Z424 1),Z1439,Z2472,Z3724⟩,⟨Z631,(R u98 (R u65 Z1694 65) 98),Z2781,Z3901⟩,⟨Z809,Z2093,(R u90 Z3010 90),Z3985⟩,⟨Z1200,Z2268,Z3331,Z4100⟩⟩,⟨⟨Z518,Z1502,(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨Z660,(R u34 Z1813 34),(R u127 (R u103 Z2846 103) 127),Z3919⟩,⟨Z825,(R u34 Z2128 34),(R u63 Z3126 63),(R Z4032 u23 23)⟩,⟨(R u90 Z1267 90),Z2315,Z3467,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
