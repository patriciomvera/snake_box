import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1414163272303001642) (lf 139104127393965) (lf 119859250413626)) (node (lf 118208171548823) (lf 56630151012359) (lf 14020102025498824900700) (lf 118208171548823)) (node (lf 1368103) (lf 981902380739747986) (lf 3277117) (lf 1368103)) (node (lf 32439284424723) (lf 6376087631) (lf 3252619) (lf 32439284424723))) (node (node (lf 5033385995) (lf 33539064438813) (lf 1666395641519816754) (lf 138551351017536)) (node (lf 50029859676187) (lf 58829979639883) (lf 8658067569) (lf 50029859676187)) (node (lf 15637749927) (lf 12617996333166656897046) (lf 3457359) (lf 15637749927)) (node (lf 12416622771) (lf 1612345848116068390) (lf 3506559) (lf 12416622771))) (node (node (lf 927837190347636870) (lf 7084401006900703232156) (lf 68727329415221) (lf 1966192)) (node (lf 120409073868939) (lf 7315497035) (lf 3383707) (lf 120409073868939)) (node (lf 1053944578930204810) (lf 136903762043033) (lf 3162467) (lf 1053944578930204810)) (node (lf 1396146674501730326) (lf 136904835915977) (lf 119857237147676) (lf 1396146674501730326))) (node (node (lf 99516339658901) (lf 1441222253865304120) (lf 1135043461982617780) (lf 99516339658901)) (node (lf 10805829775) (lf 925773) (lf 3457327) (lf 10805829775)) (node (lf 166029410254886) (lf 120960977551514) (lf 3244397) (lf 166029410254886)) (node (lf 66524279021593) (lf 129758144512170) (lf 136350046027806) (lf 66524279021593)))) (node (node (node (lf 9799024774) (lf 12685107379) (lf 1974385) (lf 131953878499386)) (node (lf 118208171532423) (lf 127008023060679) (lf 139104664527069) (lf 118208171532423)) (node (lf 56628540203047) (lf 6241820755) (lf 3440961) (lf 56628540203047)) (node (lf 11289920815357093109778) (lf 6375989279) (lf 3539321) (lf 11289920815357093109778))) (node (node (lf 13624270987) (lf 68723839311917) (lf 134706483716275) (lf 131955220676686)) (node (lf 50031738740763) (lf 129207314784459) (lf 8657969217) (lf 50031738740763)) (node (lf 1400875) (lf 119311441649815) (lf 3424599) (lf 1400875)) (node (lf 12685090997) (lf 127558852821158) (lf 102264782405656) (lf 12685090997))) (node (node (lf 3422773267) (lf 1581239) (lf 139104933028083) (lf 128658296356966)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 3440927) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 1794139) (lf 3424615) (lf 11879686315)) (node (lf 12416639143) (lf 132506789159081) (lf 136349911810076) (lf 12416639143))) (node (node (lf 1237015) (lf 12953559217) (lf 13872528070710125068344) (lf 1237015)) (node (lf 720663361889681550) (lf 63228026183699) (lf 3408183) (lf 720663361889681550)) (node (lf 97318524477583) (lf 139103053766869) (lf 3482023) (lf 97318524477583)) (node (lf 136901614297257) (lf 1941613) (lf 102266795671606) (lf 136901614297257)))) (node (node (node (lf 11208351879) (lf 846779546229620890) (lf 132506990739632) (lf 113262583201856)) (node (lf 101715094462613) (lf 127008023044231) (lf 139104597410012) (lf 101715094462613)) (node (lf 127005338427527) (lf 14832804051) (lf 3547567) (lf 127005338427527)) (node (lf 1089973376620331187) (lf 194621209395299) (lf 3391869) (lf 1089973376620331187))) (node (node (lf 112711552966797) (lf 139100906021045) (lf 134156727763122) (lf 1785946)) (node (lf 87421711769747) (lf 120410416439435) (lf 3293443) (lf 87421711769747)) (node (lf 32438747488267) (lf 118761685827734) (lf 3359067) (lf 32438747488267)) (node (lf 16443154581) (lf 1908841) (lf 1245208) (lf 16443154581))) (node (node (lf 14161191059) (lf 1532079) (lf 139104664576181) (lf 131957099724906)) (node (lf 157232243359766) (lf 1695823) (lf 3178789) (lf 157232243359766)) (node (lf 11879686285) (lf 12765570287955624935450) (lf 3342697) (lf 11879686285)) (node (lf 35737953558581) (lf 1117024664621220008) (lf 105563719991326) (lf 35737953558581))) (node (node (lf 30238650327059) (lf 869298094524989600) (lf 136905574121688) (lf 30238650327059)) (node (lf 105563922088092) (lf 118211795902611) (lf 3522871) (lf 105563922088092)) (node (lf 132503030849705) (lf 139103053766813) (lf 3473779) (lf 132503030849705)) (node (lf 136902151184537) (lf 139104396091627) (lf 1490998) (lf 136902151184537)))) (node (node (node (lf 13356032135) (lf 35738222026781) (lf 1990771) (lf 128655746220096)) (node (lf 972878685320454294) (lf 14564270279) (lf 1139544861982818492) (lf 972878685320454294)) (node (lf 3825541159) (lf 16443482325) (lf 3293509) (lf 3825541159)) (node (lf 1482805) (lf 16242262243) (lf 3383707) (lf 1482805))) (node (node (lf 113810124955783) (lf 139101174472877) (lf 68727597867123) (lf 136354072559706)) (node (lf 120407194820755) (lf 1053955576194228362) (lf 3449251) (lf 120407194820755)) (node (lf 129205167055019) (lf 136903762043093) (lf 3490139) (lf 129205167055019)) (node (lf 31339772796951) (lf 1621361844068098088) (lf 138548666662936) (lf 31339772796951))) (node (node (lf 12013756563) (lf 1433759) (lf 139104664330421) (lf 138554572243056)) (node (lf 157236471259158) (lf 13893189774) (lf 3326245) (lf 157236471259158)) (node (lf 1433647) (lf 120410684874907) (lf 3457387) (lf 1433647)) (node (lf 66524816023607) (lf 1630362445917274154) (lf 1294366) (lf 66524816023607))) (node (node (lf 47832446984199) (lf 1745101) (lf 136904768684216) (lf 47832446984199)) (node (lf 1417385) (lf 120410953375891) (lf 3440955) (lf 1417385)) (node (lf 864788446912544936) (lf 995415378645057692) (lf 3228021) (lf 864788446912544936)) (node (lf 33539064487979) (lf 139104127639725) (lf 136351656640566) (lf 33539064487979))))) (node (node (node (node (lf 1138823) (lf 1414163272303001626) (lf 1080994218401956012) (lf 1523770)) (node (lf 118207768879239) (lf 1468220762757849094) (lf 14020102025498824900668) (lf 118207768879239)) (node (lf 30239724216359) (lf 1089988771796639890) (lf 3350935) (lf 30239724216359)) (node (lf 63225878470707) (lf 6376087583) (lf 3375481) (lf 63225878470707))) (node (node (lf 10403029131) (lf 68723570860077) (lf 1666395641519685682) (lf 117661569302606)) (node (lf 50031738724379) (lf 120410416455883) (lf 8658067521) (lf 50031738724379)) (node (lf 12416589993) (lf 12617996333166656798742) (lf 3162451) (lf 12416589993)) (node (lf 12685058227) (lf 1612345298024710182) (lf 3539327) (lf 12685058227))) (node (node (lf 927837191354310794) (lf 9298023808194401697964) (lf 13724918087124272185396) (lf 1982578)) (node (lf 8043492070650799079562) (lf 761933) (lf 3244315) (lf 8043492070650799079562)) (node (lf 1417261) (lf 136903762026649) (lf 3342691) (lf 1417261)) (node (lf 1396146124410372118) (lf 136904835915945) (lf 1277980) (lf 1396146124410372118))) (node (node (lf 810733705035423890) (lf 175930450911292) (lf 2039929) (lf 810733705035423890)) (node (lf 10671579287) (lf 1728595) (lf 3522863) (lf 10671579287)) (node (lf 11879702699) (lf 120410617757850) (lf 3342701) (lf 11879702699)) (node (lf 94300641436780481642561560) (lf 129758144315562) (lf 138549069316126) (lf 94300641436780481642561560)))) (node (node (node (lf 2617434119) (lf 103916399648939) (lf 1657395039200706664) (lf 133053390143546)) (node (lf 118209782210711) (lf 127008023109831) (lf 139104664527037) (lf 118209782210711)) (node (lf 56628003266567) (lf 7852433491) (lf 3473729) (lf 56628003266567)) (node (lf 133602945179827) (lf 1859683) (lf 3187075) (lf 133602945179827))) (node (node (lf 11476885643) (lf 68723839311901) (lf 134706483585203) (lf 138552290541646)) (node (lf 50031738707987) (lf 120410282221707) (lf 3162371) (lf 50031738707987)) (node (lf 32438747504683) (lf 118211661586583) (lf 3473751) (lf 32438747504683)) (node (lf 12416622741) (lf 1044962122311188646) (lf 105563317338136) (lf 12416622741))) (node (node (lf 5570453523) (lf 1581231) (lf 136905641320661) (lf 131956831289446)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 3473695) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 51133398278171) (lf 3457383) (lf 12684992683)) (node (lf 12416639127) (lf 136904835670185) (lf 138548935098396) (lf 12416639127))) (node (node (lf 30238650343447) (lf 12953559201) (lf 13872528070709319761976) (lf 30238650343447)) (node (lf 88521357631641) (lf 12470404365078758055954) (lf 3424567) (lf 88521357631641)) (node (lf 11879702671) (lf 121510733455517) (lf 3359091) (lf 11879702671)) (node (lf 136902151184565) (lf 68727060930667) (lf 105565330604086) (lf 136902151184565)))) (node (node (node (lf 13355835527) (lf 1548349) (lf 16175169712) (lf 119859653066816)) (node (lf 828750302635278484) (lf 963883583378350214) (lf 139104597409980) (lf 828750302635278484)) (node (lf 819750800968704134) (lf 16443416787) (lf 3178821) (lf 819750800968704134)) (node (lf 1089971177462849682) (lf 133606435250403) (lf 3416479) (lf 1089971177462849682))) (node (node (lf 112161729912970) (lf 139100906021037) (lf 1099011914909499570) (lf 126458467762266)) (node (lf 120407194837147) (lf 129206509461643) (lf 3326211) (lf 120407194837147)) (node (lf 58827831894059) (lf 118211594469526) (lf 3391835) (lf 58827831894059)) (node (lf 9002857885867424759956) (lf 66528037642343) (lf 126454038577176) (lf 9002857885867424759956))) (node (node (lf 10403111059) (lf 1532063) (lf 139104933028053) (lf 136355146301546)) (node (lf 1288081172555055126) (lf 1504253957890457670) (lf 3195173) (lf 1288081172555055126)) (node (lf 15906250925) (lf 12765570287405265141786) (lf 3359083) (lf 15906250925)) (node (lf 31339772813337) (lf 1925227) (lf 113260301500446) (lf 31339772813337))) (node (node (lf 47832446984211) (lf 21743960140) (lf 136905574121656) (lf 47832446984211)) (node (lf 105563922088088) (lf 133605361361107) (lf 3211577) (lf 105563922088088)) (node (lf 132504104607919) (lf 139103053717661) (lf 3506547) (lf 132504104607919)) (node (lf 136901614182553) (lf 132507057873101) (lf 126456051843126) (lf 136901614182553)))) (node (node (node (lf 891803995751956615) (lf 68723839311931) (lf 64329148555315) (lf 131954281152576)) (node (lf 972878685320454292) (lf 15638012103) (lf 1056863) (lf 972878685320454292)) (node (lf 7046897705) (lf 9003002018649834406036) (lf 3342661) (lf 7046897705)) (node (lf 7852171315) (lf 1892455) (lf 3408255) (lf 7852171315))) (node (node (lf 113811198697607) (lf 139101174472861) (lf 66528306159701) (lf 138553095848026)) (node (lf 120407194820747) (lf 1053962173263995018) (lf 3482023) (lf 120407194820747)) (node (lf 129204361715851) (lf 119311441764505) (lf 3539291) (lf 129204361715851)) (node (lf 31339772698647) (lf 136905372803303) (lf 86871887822876) (lf 31339772698647))) (node (node (lf 14161240211) (lf 864793395251757214) (lf 1135043461982863540) (lf 136355683172466)) (node (lf 1288081172555055126) (lf 13893157006) (lf 3359023) (lf 1288081172555055126)) (node (lf 166029410254886) (lf 120960977617098) (lf 3506539) (lf 166029410254886)) (node (lf 31339772715033) (lf 1630361895557480490) (lf 126454441230366) (lf 31339772715033))) (node (node (lf 87421443301523) (lf 14228750536) (lf 1121530463204868280) (lf 87421443301523)) (node (lf 1482921) (lf 133605092909203) (lf 3473723) (lf 1482921)) (node (lf 1466419) (lf 1135028616763703452) (lf 3277173) (lf 1466419)) (node (lf 33539064487963) (lf 139104396091597) (lf 138550679928886) (lf 33539064487963))))) (node (node (node (node (lf 1204359) (lf 1414163272302936090) (lf 1135037413930401964) (lf 126456320278586)) (node (lf 118208171532435) (lf 118211393167559) (lf 14020102025498824769596) (lf 118208171532435)) (node (lf 56628003282983) (lf 1089990970819895442) (lf 3375425) (lf 56628003282983)) (node (lf 63225610002451) (lf 6376054863) (lf 3424633) (lf 63225610002451))) (node (node (lf 10403045515) (lf 68723570860061) (lf 1666395090623021106) (lf 119860592590926)) (node (lf 32437673615379) (lf 129206509478091) (lf 8658034801) (lf 32437673615379)) (node (lf 15637815465) (lf 12617996332616565440534) (lf 3293523) (lf 15637815465)) (node (lf 12148170901) (lf 128108608643271) (lf 86871619387416) (lf 12148170901))) (node (node (lf 1812127763) (lf 9298010295745849426076) (lf 13724936101522781667380) (lf 2031736)) (node (lf 1286173) (lf 7315628109) (lf 3359007) (lf 1286173)) (node (lf 4094009387) (lf 136903761928345) (lf 3359079) (lf 4094009387)) (node (lf 12416639155) (lf 136905372803273) (lf 126454307012636) (lf 12416639155))) (node (node (lf 954862087250813074) (lf 175930450911288) (lf 13872528070710125199448) (lf 954862087250813074)) (node (lf 10671579279) (lf 63228026200147) (lf 3162419) (lf 10671579279)) (node (lf 97318524510351) (lf 1810525) (lf 3285391) (lf 97318524510351)) (node (lf 136901614297269) (lf 1062978719843958954) (lf 119858445107246) (lf 136901614297269)))) (node (node (node (lf 4765048839) (lf 12550824107) (lf 132507057856689) (lf 136351925076026)) (node (lf 118209782145159) (lf 118211393151111) (lf 139104664395965) (lf 118209782145159)) (node (lf 56628540137479) (lf 7852499029) (lf 3506497) (lf 56628540137479)) (node (lf 133603213615283) (lf 63229100089443) (lf 3219847) (lf 133603213615283))) (node (node (lf 13624369291) (lf 95509714816837451367415836) (lf 134156727894226) (lf 1753174)) (node (lf 50031738707979) (lf 129206375243915) (lf 3187075) (lf 50031738707979)) (node (lf 58827026571307) (lf 118761685926086) (lf 3490135) (lf 58827026571307)) (node (lf 16443187381) (lf 127558852591782) (lf 117657945423896) (lf 16443187381))) (node (node (lf 10134659219) (lf 1581215) (lf 136905641320629) (lf 136354877866086)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 3490079) (lf 8117414157133615890572)) (node (lf 15906218155) (lf 12765570287955625001034) (lf 3506535) (lf 15906218155)) (node (lf 828762948696850582) (lf 1080992019110232232) (lf 100066161770526) (lf 828762948696850582))) (node (node (lf 47830836387863) (lf 12953526449) (lf 136905641238745) (lf 47830836387863)) (node (lf 106113677910169) (lf 120410953392339) (lf 3473719) (lf 106113677910169)) (node (lf 11745452199) (lf 139103053766861) (lf 3391859) (lf 11745452199)) (node (lf 136901614280857) (lf 68726792478765) (lf 117659958689846) (lf 136901614280857)))) (node (node (node (lf 11208417415) (lf 35738222026805) (lf 16175136944) (lf 1572928)) (node (lf 7969822190145161576596) (lf 1035941177416278150) (lf 139104597278908) (lf 7969822190145161576596)) (node (lf 1035927981531660455) (lf 14832836821) (lf 3195205) (lf 1035927981531660455)) (node (lf 1089973376486105234) (lf 15705358563) (lf 3539325) (lf 1089973376486105234))) (node (node (lf 113810124955787) (lf 139101174472885) (lf 133605831098546) (lf 128657491050586)) (node (lf 120407060603027) (lf 129207314768011) (lf 3350935) (lf 120407060603027)) (node (lf 58827831861259) (lf 1777753) (lf 3440987) (lf 58827831861259)) (node (lf 1499191) (lf 66527500754985) (lf 131951596797976) (lf 1499191))) (node (node (lf 12013723795) (lf 1499311) (lf 139104933028021) (lf 138554169589866)) (node (lf 1288081172555055126) (lf 113813078204559) (lf 3260709) (lf 1288081172555055126)) (node (lf 15906349229) (lf 121510733439179) (lf 3391851) (lf 15906349229)) (node (lf 35737953558569) (lf 1630362445917470794) (lf 117658348077086) (lf 35737953558569))) (node (node (lf 30238650327047) (lf 1679561) (lf 136905573990584) (lf 30238650327047)) (node (lf 105563922071704) (lf 120410819158163) (lf 3359035) (lf 105563922071704)) (node (lf 132504104607917) (lf 139103053652125) (lf 3539315) (lf 132504104607917)) (node (lf 7084382990303170461848) (lf 132507057873069) (lf 128655075131446) (lf 7084382990303170461848)))) (node (node (node (lf 1138699) (lf 33539064504349) (lf 63228563054643) (lf 133053792796736)) (node (lf 1269787) (lf 15638143177) (lf 25636634718) (lf 1269787)) (node (lf 11879653543) (lf 1761367) (lf 3211591) (lf 11879653543)) (node (lf 4094107701) (lf 1612345848116297798) (lf 3441023) (lf 4094107701))) (node (node (lf 113811198828687) (lf 139100905971869) (lf 66528306159669) (lf 1884262)) (node (lf 120409073901723) (lf 1679437) (lf 3514795) (lf 120409073901723)) (node (lf 837765199746654346) (lf 136903762043081) (lf 3318163) (lf 837765199746654346)) (node (lf 1396146674501828646) (lf 132506789404873) (lf 102265050841116) (lf 1396146674501828646))) (node (node (lf 14161436819) (lf 1581121) (lf 1117027414004367540) (lf 14161436819)) (node (lf 10805829787) (lf 113813011087502) (lf 3408175) (lf 10805829787)) (node (lf 20267261994) (lf 990912328639266970) (lf 3539307) (lf 20267261994)) (node (lf 66524279136281) (lf 130307900334283) (lf 128653464518686) (lf 66524279136281))) (node (node (lf 118207768879251) (lf 1630279) (lf 2072701) (lf 118207768879251)) (node (lf 1482925) (lf 133605361344659) (lf 3506491) (lf 1482925)) (node (lf 32439284441139) (lf 1135028616763637916) (lf 3309941) (lf 32439284441139)) (node (lf 33539064422427) (lf 139104396091565) (lf 105565599039546) (lf 33539064422427))))) (node (node (node (node (lf 1204363) (lf 1414162721943142426) (lf 1135039063399170220) (lf 128655343566906)) (node (lf 118209782145171) (lf 127007486189767) (lf 14020102025498287898684) (lf 118209782145171)) (node (lf 30239724199943) (lf 1744981) (lf 3408193) (lf 30239724199943)) (node (lf 63225878437907) (lf 6376054815) (lf 3449251) (lf 63225878437907))) (node (node (lf 11476787339) (lf 68723839311925) (lf 134706483716307) (lf 1687630)) (node (lf 32437673615371) (lf 113813212455051) (lf 8658034753) (lf 32437673615371)) (node (lf 15637881001) (lf 119311441748167) (lf 3408215) (lf 15637881001)) (node (lf 16443154611) (lf 127558852821190) (lf 100065759117336) (lf 16443154611))) (node (node (lf 3422740499) (lf 1581243) (lf 13724936103172250435636) (lf 2064508)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 3408159) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 977398781112287384) (lf 3408231) (lf 7315365933)) (node (lf 101717107957911) (lf 136905372803241) (lf 128653330300956) (lf 101717107957911))) (node (node (lf 954862087519248530) (lf 12953559225) (lf 13872528070710125199416) (lf 954862087519248530)) (node (lf 10671546511) (lf 63228026216531) (lf 3359031) (lf 10671546511)) (node (lf 11879702695) (lf 68725718605853) (lf 3375473) (lf 11879702695)) (node (lf 136902151184567) (lf 129207784521898) (lf 1425454) (lf 136902151184567)))) (node (node (node (lf 10134610055) (lf 12550824091) (lf 16175169768) (lf 138550948364346)) (node (lf 6715326495144419672198) (lf 127007486173319) (lf 139104127525053) (lf 6715326495144419672198)) (node (lf 127005338443943) (lf 14564368595) (lf 3522881) (lf 127005338443943)) (node (lf 837769598330101906) (lf 194620672491619) (lf 3375485) (lf 837769598330101906))) (node (node (lf 13624500363) (lf 139101174472891) (lf 134156727894194) (lf 136353804124246)) (node (lf 85232590957988797898440714) (lf 129207314800843) (lf 3227907) (lf 85232590957988797898440714)) (node (lf 58827831877675) (lf 118761685926038) (lf 3539287) (lf 58827831877675)) (node (lf 16443220149) (lf 127008761233574) (lf 119856968712216) (lf 16443220149))) (node (node (lf 10403094675) (lf 1532087) (lf 139104664576213) (lf 138553901154406)) (node (lf 1302559) (lf 1062970472097464460) (lf 3522847) (lf 1302559)) (node (lf 12685025453) (lf 12765570287955625000986) (lf 3539303) (lf 12685025453)) (node (lf 1515577) (lf 1117020816129196200) (lf 102265185058846) (lf 1515577))) (node (node (lf 47832447000599) (lf 12953460897) (lf 136905641238713) (lf 47832447000599)) (node (lf 106113677893785) (lf 133605092925651) (lf 3506487) (lf 106113677893785)) (node (lf 132503030849709) (lf 121510733389981) (lf 3424627) (lf 132503030849709)) (node (lf 136902151184553) (lf 13429788193594314162220) (lf 119858981978166) (lf 136902151184553)))) (node (node (node (lf 13355901063) (lf 35738222026797) (lf 132506990739632) (lf 126456722931776)) (node (lf 972878684850667668) (lf 1035945575462789254) (lf 139104060407996) (lf 972878684850667668)) (node (lf 1384489) (lf 16443449557) (lf 3227973) (lf 1384489)) (node (lf 1089973376620322962) (lf 16242229475) (lf 3359103) (lf 1089973376620322962))) (node (node (lf 113811198697611) (lf 106115557073053) (lf 2007157) (lf 131956025983066)) (node (lf 120407060603019) (lf 981897982156300426) (lf 3416479) (lf 120407060603019)) (node (lf 129205167038635) (lf 66526426882073) (lf 3473755) (lf 129205167038635)) (node (lf 31339772796967) (lf 1621361843598311464) (lf 136349643374616) (lf 31339772796967))) (node (node (lf 14161207443) (lf 1499295) (lf 136905641074869) (lf 136355548954736)) (node (lf 157236471259162) (lf 13893189830) (lf 3309861) (lf 157236471259162)) (node (lf 15906218125) (lf 121510733439131) (lf 3441003) (lf 15906218125)) (node (lf 35737953558553) (lf 1630362445917470762) (lf 119857371365406) (lf 35737953558553))) (node (node (lf 47832447049751) (lf 1745097) (lf 1121530463204868280) (lf 47832447049751)) (node (lf 160532187676712) (lf 133605361377491) (lf 3391803) (lf 160532187676712)) (node (lf 132504104607913) (lf 1135028616763703500) (lf 3178869) (lf 132504104607913)) (node (lf 1531963) (lf 139104127639757) (lf 131953610063926) (lf 1531963)))) (node (node (node (lf 2885902347) (lf 68723570860085) (lf 1666395641519816786) (lf 136352327729216)) (node (lf 32437673631771) (lf 1663051) (lf 8658067577) (lf 32437673631771)) (node (lf 12416524455) (lf 12617996333166656897094) (lf 3440975) (lf 12416524455)) (node (lf 7852204085) (lf 1612345848116297766) (lf 3473791) (lf 7852204085))) (node (node (lf 783713206178758790) (lf 139100905906333) (lf 68727329415253) (lf 1917034)) (node (lf 120409073868947) (lf 6241755211) (lf 3547567) (lf 120409073868947)) (node (lf 1053937981860438154) (lf 119311441666201) (lf 3514795) (lf 1053937981860438154)) (node (lf 1396146674501828630) (lf 132506789404841) (lf 105563585773596) (lf 1396146674501828630))) (node (node (lf 86321931657363) (lf 1441222253865304120) (lf 1135041812513849524) (lf 86321931657363)) (node (lf 10805829783) (lf 925775) (lf 3440943) (lf 10805829783)) (node (lf 20267261990) (lf 120960977617050) (lf 3178861) (lf 20267261990)) (node (lf 66524816023577) (lf 129758144512202) (lf 131951999451166) (lf 66524816023577))) (node (node (lf 87421443301511) (lf 56630687948871) (lf 68727329366077) (lf 87421443301511)) (node (lf 12081004712) (lf 1089990970954121427) (lf 3522875) (lf 12081004712)) (node (lf 63225878454323) (lf 6376087639) (lf 3342709) (lf 63225878454323)) (node (lf 32439015923739) (lf 132507057627309) (lf 113262180548666) (lf 32439015923739))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151232ec2f70659 0x166426245458b32 0x161c26f44c58a0a 0xb62330c5490cbf) (w 0xecc3224663804e 0x166428246658c7a 0x19a605480d48ccf 0x1432287c4bf0a1d)) (q (w 0x14362668265097a 0x142628485870b09 0xe9a2c2c00f05b5 0xcfc13d466b8726) (w 0x19be2cc84da8cdb 0x1272338c3b308c9 0x160a339c4c10b2e 0x16642cb46758b32))) (q (q (w 0xe742a285828cef 0x13d233cc3b30ce2 0x12ec2a544f58b32 0x19de33b85828cf7) (w 0x136a33ec671093a 0x19d4273467f8cce 0x1a06157835a8ceb 0xb5a341c27d05ad)) (q (w 0x4841e846858516 0x1a1e01282d887a3 0x56a344c4bf099d 0x4416d468b8212) (w 0x130426d815c8d1b 0x1a462d0849c8d1f 0x133c24e84bf0b45 0x13842b484ca899f)))) (q (q (q (w 0x1a56084815e8d27 0x18c234bc0830661 0x35a34cc62d06fe 0xe0c2ec469b8152) (w 0x4cc0ae469d8c62 0x13962c584e48d3f 0x97a350c1d90379 0x6840c746a38436)) (q (w 0x52c0a684928d4b 0x1aa627a85048d4f 0x103a355c4df02bd 0x8ec06446ad87e2) (w 0x1ac622484308d5f 0x362359c3f107bd 0x11c2262c263098a 0x13042c746b5878a))) (q (q (w 0x14862b485208d6f 0x141a25cc4b909d5 0x1ae613185910b26 0x13f2298c5990a61) (w 0x164c27b46bb897a 0x14e235fc4c70d7b 0x128c32346bb8d76 0x9cc25a851a8d83)) (q (w 0x167424e46c389b2 0xdb415183608b3b 0x19b619d866c8d8b 0x57c363c4bb09c1) (w 0x189a285c50b0d93 0x18b2365c009006a 0x19bc2c746cd870a 0x130426d815e8d9f))))) (q (q (q (q (w 0x174c1c386228983 0xe241c285d489b7 0x166427344db89b6 0x188e33a81c089cf) (w 0x13ba368c4e70a09 0x161c29446d3897a 0x1b5619184c90a53 0x167a36bc4b90991)) (q (w 0x57c24e84e10ad2 0x138e25f84e289c3 0x9ea36cc52f02be 0x164c2c846db86da) (w 0x12f625e84cc8dbb 0x191236fc34108e9 0x1b862f8861503b2 0x3dc279858d09a5))) (q (q (w 0x34e36a80d289a7 0x1362279c51304e5 0x11d225ac0f7096a 0xe1c2ec44d98892) (w 0x4e609c83e28a27 0x80c36ac6bd09d1 0x112421746e38386 0x1b9e1c983e08dcb)) (q (w 0x149c374c5930a65 0x1bae36b80d08a4f 0x11c2376c28b05b5 0x12a430f46ef8892) (w 0x148426546f1894a 0x127e24f86448de7 0x104a37ac4a50c89 0x129c32246f787f6)))) (q (q (q (w 0x1f404b46f98c2a 0x13ae32f84ea8df7 0xb6c16b8029007d 0x147e2c3851e8cbf) (w 0x18ca37ec2b106b5 0x8642e546ff85ce 0x199c2cb47018436 0x17122cbc49d04c6)) (q (w 0x362333c6050432 0x144c316450d8a1a 0x1c161c685dc8e07 0x190c383c38d0c7d) (w 0x170c05086308e13 0x57c34980d88e17 0xdd411f80ca8e1b 0xcec178832e8e1f))) (q (q (w 0x474090841485e3 0x133429f85a08e23 0x1c4e26780d88b43 0x105237ac6f50c81) (w 0xd9c3184715853a 0xf8a1b3c5c30c8e 0x154a38bc14b02aa 0xa3c16d45538b32)) (q (w 0x89409982048e33 0x126c28582648e37 0x15ba38fc1090e3b 0x16642b547218b0e) (w 0x1c8e1f484108b33 0x5e2392c28d05b5 0x47c08a47278246 0x17bc0848632822b)))))) (q (q (q (q (q (w 0xf542a9858e8e53 0x15b42c984e88e57 0x121435b856a8e5b 0x1ade2c1846a8ad7) (w 0x1cbe13086a90405 0x1cc60b084eb0379 0x1cc2275c4eb02c1 0x18c2398c1830266)) (q (w 0x12aa399c6270702 0x3dc00084d10b16 0x1cde21c85e08e6b 0x160a39cc5930ad9) (w 0x1cb40df473b8b32 0x4cc0b0472d8842 0x1cfe1f4840e8e7b 0x151a3a0c1dd0b61))) (q (q (w 0x3423a1c56d0b26 0x13740b040d1897a 0x1d1e28282628e8b 0x98a39bc7370bc5) (w 0x126c10d815d0cfe 0x12b425580008cff 0x12b615882d88957 0x81427b84b70e89)) (q (w 0x1d2621c84228e8b 0x11aa3a5c0b90011 0x2233ac1c10cea 0x1fe03d807f095a) (w 0x13dc3a6c59309b9 0x1d4610d82628e9f 0xd7a354c6a90409 0x60c1034753817a)))) (q (q (q (w 0x12fe25f84fe8eab 0x184227fc1090745 0x13d42c747578436 0x13b23adc2030eb3) (w 0x1d6c24244bb8976 0x77407685b08eb7 0x3b632281b50dc2 0x189a3aec2df0c81)) (q (w 0x1d7e3668699055e 0x1ada3b0c1d904c9 0xecc23546b78766 0x1d961f883e08ec7) (w 0x1d9e31383890bb1 0x1cba3b4c69d055e 0x1252397c49b0432 0x6f23b5c4370426))) (q (q (w 0xfc424846d58daa 0x1cbe0c1872e8edb 0x10923b7c1d90ba1 0xda436d47718306) (w 0x189a3b9c35b0db7 0xa1416b46cd8d9a 0x98436881be8eeb 0x1ac37581be8da3)) (q (w 0x162c26846eb83ba 0x1cc2291c0f70a46 0x1d342b647318212 0x1dde21b84948adb) (w 0x15623bcc0bf06bd 0x1df627d877b8ad2 0x180c099875507b6 0x6bc24847558c86))))) (q (q (q (q (w 0x12ec2a5477f892e 0x152e0c182028977 0x8123c0c13307b1 0x1e0e1ec877d8efa) (w 0x125a3c2c5930aa9 0x161c2ab478787d2 0x107c1ea856f8ade 0x1e2e25f82008f13)) (q (w 0x15523c6c3bd081d 0x1d360ae85558e9a 0xe4365478f87b6 0x6f23c8c73305a2) (w 0xc6424b47938212 0x12dc26e815c8f2b 0x1e5e1578362896f 0x12523ccc3b108d5))) (q (q (w 0x126c3b1479b88a6 0x1e7614283308ec7 0x15223cfc2f706c5 0x8942df45878b0e) (w 0x5400c83328f43 0x1e9618a827a8f47 0xf3a3d3c299065d 0xf3e2078413024a)) (q (w 0xd7a3d4c28d0665 0x9ea3d5c27b062a 0x12dc27b47ad8532 0x13de163835e896f) (w 0x117a3d7c31104f5 0x1ec62388479035a 0x1aaa3d9c0e105b1 0x1ed61cf86ab8b0e)))) (q (q (q (w 0x1ede30b838d0c31 0x60c112856b0845 0x12ec0e0456b8936 0x1eee21b84708f73) (w 0xf323dec1a103e9 0x1efe2388475024e 0x1cae24d872b090d 0xfac0ae86cf090d)) (q (w 0x572367c49b0266 0xec423947c18d8e 0x1b0e36180f68f87 0x70a3e2c3170921) (w 0x17c4275c10909d6 0xa6414947c78bce 0xdec13c837c8f93 0xdf617b832e86f7))) (q (q (w 0x10b234bc66d0d2d 0xabc16b47cb8632 0x11c409384748f9b 0x1e9e3d38332824f) (w 0x131a27bc4f706c5 0x1afc06b47cf8b26 0x11a23e8c21b0406 0x166a33bc49d0cee)) (q (w 0x12741a687d38dd2 0xd6c01682b88fab 0x1b5c06c47d786be 0xb2c20247d9837e) (w 0xf6c0ff84248fb7 0x1f7e0bb84108fbb 0x14ca3f0c3bb0829 0x2a41a886690f9e))))))) (q (q (q (q (q (q (w 0x1f3e0ef82648a67 0x1f8e15080a106a1 0x105420781530fb5 0x15642b485368fcb) (w 0xa841ed834d0ab3 0x1f9e04f80d48ad3 0x1fa613d82ed056d 0x197a3f5c28b0665)) (q (w 0x1a1a32fc2db0022 0x168406b402d805a 0x14fc2b945a1893a 0xf7a343c539083e) (w 0x1fbe15287ed87ee 0x6fa369c6d30a59 0x14fc34846d78dae 0x14fc26680da8fe3))) (q (q (w 0x133628d827281b7 0x1272267c4cf0cd1 0x164c2cd451b8b36 0x1206240849d0b22) (w 0x14e2241c58f0905 0x14fc29645918fe2 0x166e25f85a28b27 0x121a3f8c49d040e)) (q (w 0x1fce11282030eb2 0x168c278c51109e1 0xcba288c49d037e 0xb5a3fac32d002e) (w 0x70a3fbc2d90026 0xa5419647f989e2 0x1fdc14b47fb8fea 0x1dc06a47fd85ae)))) (q (q (q (w 0x20061d9839c8fff 0xf0c1d4811f08f1 0x200e0e2842e823f 0xa4a28bc51704e5) (w 0x20161d383a90032 0xf461d383d1075d 0xeba403c3bb08e1 0x1242346c28f0d1a)) (q (w 0x198c1f148098892 0x203605482069017 0xd42407c2a50ff9 0x146413948118152) (w 0x204e154835a8a33 0x104a2cfc59f0939 0xd0c23a48158292 0x20661d8840e902f))) (q (q (w 0xd8a29cc53f0a71 0x166c24e481b8182 0x205640a83e28b37 0x103c2a683b10739) (w 0x6fa296c52d0a7e 0x166c101453f80ee 0xf7c01782b68b37 0xacc405481d87c2)) (q (w 0x207e15787fc9017 0xd3a28fc51f0a91 0x10422a4c49d0fa6 0xa2c19647d38762) (w 0x208e1dd840e9043 0x11d2412c1d704c9 0x1e4434e41e783ce 0x209e25486408f23))))) (q (q (q (q (w 0xbc2338c4a50ce1 0xc438742f180fa 0x20a61c186688e1f 0x1d9a33cc4a50cf1) (w 0x12c400040ed81da 0x12ce25980008963 0x3da000c4af0001 0x135407b44af89a2)) (q (w 0x3de26b80f689a3 0x1272139c51504e5 0x162c2a0449d8b46 0x9ce2c6827289ab) (w 0x226bc5810af1 0x160428b40018b02 0x13462b284d08a2b 0x12c228bc53d0a49))) (q (q (w 0x14f428c44b18a7a 0x12ce28184b28a33 0x1ffa281c4a30d45 0xe0c2994525870e) (w 0x2414883008a67 0x71c352453d80ba 0x150610c8260838f 0x1596180805d085d)) (q (w 0x1f622bcc2cb0825 0xfec1e7458180d6 0x163633985048b17 0x6fa2d1c09f0405) (w 0xc443e546a389e2 0x10bc18984348f97 0xb4c37980d68fff 0x20b601482ba9057)))) (q (q (q (w 0x1012417c2db05ae 0x1016207841502a6 0x121a418c2290969 0x197c1d646b98d72) (w 0x20ce2c682648cbf 0x150a41ac38b0869 0x36c34845438966 0x994284846a81b7)) (q (w 0x20de20783b10a13 0x5ec41cc2e30861 0x5ec17188349077 0x1b0e09786c2906b) (w 0x1f923acc7590409 0xfa435c47e58776 0xf5235cc3bb081e 0x143c130483d8f0a))) (q (q (w 0xd3429c854c907f 0x2106150827f073a 0xb6a2c6c58d04c1 0x210e0148003052e) (w 0x211e3fe88458576 0x101a424c3f50825 0xf7c1f3884b829a 0xf543bd852a909b)) (q (w 0xa8413f838d063e 0x27c06b452b85ce 0x21462298490909f 0x214e171829f06b5) (w 0xcba426c2af1099 0x10dc23a485585c6 0x21660d7849690af 0x14d242dc1af08b9)))))) (q (q (q (q (q (w 0x1a1c1a645358e42 0x32402780648d0f 0x4c1994065819a 0x124442d849690bb) (w 0x217e150834c90b7 0xcba3eac2a10fa9 0xdd413d48618102 0x12d42b1486386e6)) (q (w 0x1f1618a87c490cb 0xcc419680570609 0xa241de83a690cf 0x21ae14483a690d3) (w 0xcc2436c29b081d 0xe4c1ef486f8102 0x11ac0cf844490e3 0x113c177842c888b))) (q (q (w 0x1116222846490e7 0xbaa232c451085d 0x12e210841f0096 0x21d61f982a907bd) (w 0xafe16282bf07a9 0xcb2162c4b50aa1 0x60c3ad48778512 0x21e60a5813c8eb7)) (q (w 0x21ee1d7829b0751 0x207243ec07701b1 0x21c61c98871058e 0xcb243fc2910661) (w 0xa74356486d90da 0x21b61f8886d1103 0x220e40e84270925 0x22161b0805b0605)))) (q (q (q (w 0x102a443c21b0b2d 0x9fc18f488987d2 0x9dc1448866863f 0x9d41de84049117) (w 0x223e0348854911b 0x216a448c2e30845 0xae41b0485b87f6 0x1f5c181800700b6)) (q (w 0x26c02680669127 0xdac13d404d8132 0xb2c425409986de 0x208a04dc3df07ce) (w 0x64089484b87e2 0x22561fd84908033 0x661d48019074d 0xea408f84790392))) (q (q (w 0x225e1e2827a8393 0x226619e833904f5 0x21aa44dc3c1074d 0xa64402486b8782) (w 0xd0c13d489d874e 0xc643d84343868a 0x9dc1e287b0913f 0x2216442835a9143)) (q (w 0x228e1fc8717092d 0x722452c1f108f1 0x79423948a78776 0xaa43f648a988aa) (w 0x115411884948fdb 0x22b609184149157 0x11e2457c23f092d 0x48c23c48b183d2))))) (q (q (q (q (w 0x22ce1f883c70822 0x125a45ac14902f1 0xb9c18f44018802 0x22de0aa8494863f) (w 0x1640e2820f031d 0x83e23984310342 0xd6a45cc06b01a9 0x202245dc2cb0592)) (q (w 0x22ec44c48bd86da 0x63421848bf85ee 0x22fc45e48c1889a 0xff424948bd9132) (w 0x9ec1fd8808917f 0x231617986db1187 0xf922b2c5650859 0xe4c0e448c78716))) (q (q (w 0x232615282d68393 0x1ff2341c29f0d05 0x1a02465c2d70532 0xa8c34248cd861e) (w 0x23460a6813c919f 0xcc222bc45708e9 0x1efa2c2c28d0b0a 0x111a469c27708a6)) (q (w 0x66e20f84250336 0xb5a46ac3f90925 0xc4c34048d78562 0x214413d43138632) (w 0x2641b048518db6 0x9dc142886691b3 0x237633183e691b7 0xc5446648df8566)))) (q (q (q (w 0x9ce139851c919b 0x44a28ec27706f1 0x15f422148e18022 0xb1c3d244438a32) (w 0x239615982d891c7 0x239e177844b0859 0x722474c2fb065d 0x9d440741c98776)) (q (w 0x22043e2827a901f 0x53c24948eb87e2 0x23be1fe88ed8826 0xa2c342882d05b5) (w 0x23c60d1818e905b 0x1eba3efc3bf0fbd 0x14642be47af858e 0xe741d884048a33))) (q (q (w 0xb6c16c827d0546 0x23d6187830491e7 0xa2c19880571041 0x23e608e83ac91ef) (w 0x23ee02d80530fd5 0xf461d3829d07a1 0x216a2b9c5930ae5 0xa1c44d485b84f2)) (q (w 0x23f608e81129137 0x21ba47fc2e70641 0x19cc35b486f8cda 0x240635d82048d6f) (w 0x240e17b82850659 0x9d414c8881105d 0x241e22a8474920b 0x124a299c06b0a65)))))))) (q (q (q (q (q (q (q (w 0x114424a490988aa 0x243622884929217 0x243e13d82cb081d 0x1f5a488c4bb0739) (w 0x11e2489c27b061e 0x11b4207491583de 0x124a48bc3fb0922 0xc5c22f491982a6)) (q (w 0xe7a48dc47308bf 0x28c1a7491d8716 0x248610c8262923f 0x1d42491c03705b1) (w 0x1e6a354c21b0d52 0x5a447e479b86e6 0xc3c21648fd8022 0x232413d4925862e))) (q (q (w 0x249e1c989249193 0xe9c1cc820f06bd 0xc3c180420f8776 0x24a643a809a8603) (w 0x16e1b0805b06b5 0x1422222c5190889 0x13c06645098766 0x54c24b404f8192)) (q (w 0xa7413d4519829e 0x634226842e9257 0x24b60a78412831b 0x35a497c02d0011) (w 0xf8a498c0a10706 0x1da413d81290596 0xe5418b82050d02 0x141421a843109ea)))) (q (q (q (w 0x126c39782610c86 0xcbc47d8059013a 0xbe40298333050a 0x170c10c87030ece) (w 0x1a7405f8603016a 0x24ce1a085b08e5f 0x1cbc49ac1d70dc2 0xbe4029832f0c2a)) (q (w 0x1cbe2f887030d3a 0x190409e81730825 0x118433c83e301fa 0x10c41c58395086e) (w 0x1d6a0b9c645086a 0x8940b986430872 0x16c1b286db0c8e 0xd0415188bb0c8a))) (q (q (w 0x1c24d866d0676 0x23ec31e8059013a 0x1d9c199828504fa 0xbe4029832f066a) (w 0x180c05a85c30e06 0x13f20b9c69d017e 0x1d62068c20301a2 0x10dc1f184850252)) (q (w 0x10d42188679872a 0x89406881830c86 0x16c1b286db0c8e 0x27424d82a31176) (w 0xccc14288fb00b2 0x1c0c3b382f900a6 0x180c05a85c30bb2 0x179a068c69d017e))))) (q (q (q (q (w 0x1c243aa87598496 0x16c31f8431053e 0x9ec18a88cd062e 0x5cc2d8806b01a2) (w 0x2fc04e85d90e5e 0x23ec31e832f00b2 0xbe40298333050a 0x17c438187670d3a)) (q (w 0x5ce01f82d881a3 0x1c6a397c0530011 0xd7a38dc133096e 0x23400447558db6) (w 0xb5a043c703010e 0x227c238408d8546 0x227e016835c8eb7 0x2249bc1830841))) (q (q (w 0x107a49cc0370076 0x10dc23b493b8e86 0xa3446f800888ef 0xe5c3e687670e06) (w 0x1c0c49ec2f905ee 0x1dca49fc69d0ece 0x1da449e87cd050a 0x24f634e87670e06)) (q (w 0x19d24a0c2d70ecd 0xe9c1d783b10202 0xeb42c187988ceb 0x240df87a309ce) (w 0xe64218817b00aa 0x16c432281dd0cea 0x126c19d83170672 0x17c419a80690f9a)))) (q (q (q (w 0xa2c41088d7010e 0x1d9c38187eb0d3a 0x11a408086228ceb 0xa7432283ad03ba) (w 0xa8c21b827b1132 0x1a424d879f0862 0x23ec04385f1066a 0x2403e85b100aa)) (q (w 0x235c33a82db001e 0x1fac34e828b1042 0x9ea311c7670e06 0xe641d3829d119e) (w 0x20843e686750c46 0x1a743b387030516 0x19d612886028c47 0x6fc08481830bce))) (q (q (w 0x162427887998382 0x18f424d83b108d6 0x1902235c645066a 0xf543b183e9081e) (w 0x13b4273877b0b06 0x190c384846b0f32 0x1f3431f86230c7a 0x77414f8069066a)) (q (w 0x21c2f888990c8a 0x19b42d8833311ae 0x1a743b389410546 0x22235c703065a) (w 0x10d416d8055001e 0xccc1ca88d708d6 0x1a743b387030f9a 0x89433c446b8c46)))))) (q (q (q (q (q (w 0x16430184350862 0xb42e18009017e 0x27432383650132 0x13dc45d877306b6) (w 0xa34311849b0546 0x1c0c3b3846b050a 0xfa43f945898d3a 0xac06083e30c06)) (q (w 0x170c029817b0012 0xdac1978431013a 0xc4c3cf864706ca 0x1da449e8681119a) (w 0x1a7414686230936 0x11ac142858904f6 0x22060c7030ece 0x1f2c19780550dfa))) (q (q (w 0x3041ca89250ffe 0x188c34e858904f6 0x1d9c2358285051a 0x23cc32040c18e06) (w 0x1cac27d83eb0cf6 0x27c0c182250406 0x190c34e87670c06 0x191c31e87090c7e)) (q (w 0xe8a189c5f10bb2 0x75c25dc1c10976 0x91c2f386150212 0x18f4384831304a2) (w 0xd8c14f82d50be2 0x170c0348053010e 0x1b6c18a836b065e 0x304142827d06ca)))) (q (q (q (w 0x2417885b10c46 0x1a743b3846b051a 0x1df41ed40878e06 0x179c30a81330432) (w 0x2d42e182550492 0xa7c301809d01a2 0x21c1ad877906be 0x304384863f0d3a)) (q (w 0xa3400486230c7a 0x21e3b3870308d6 0x170a178c16f0825 0xd941b58485044a) (w 0x191c24d889f0627 0xa1404382b10ee6 0x1b7434e87030ece 0x1c241d8839d0a8e))) (q (q (w 0x18f4235827d0182 0xce423c88570c46 0xdac2e144fb8e06 0x162604e809f06ba) (w 0x12fc1eb847f0409 0x11fe2a387850a9e 0x11fc09989230bcd 0xac431e83b1073a)) (q (w 0x227a23fc7670d3a 0x1dcc19c80c10eb6 0x1d9c23582850562 0x19e6043869d0e06) (w 0x2dc0d5809100c5 0x1b74189835d0636 0x11bc23f839d0a8e 0x13ec2c486790762))))) (q (q (q (q (w 0x1c2431f827d0936 0x1c311863d0182 0x21c15887730c8e 0x1a743b3846b050a) (w 0x1c0c19c832f0bb2 0x5fc1da852280c7 0x80c1ce804b025e 0x12fc2a28599040a)) (q (w 0x170c2ca858f044a 0x144c24d836b0626 0x10e4183869d0692 0x16240318645113e) (w 0x1dcc323881b0c06 0x18fc38480870562 0x9f4311863d0d3a 0x1c0c3b3846b050a))) (q (q (w 0x12e2ec80c10c86 0xd8c197802b0e5d 0x12c3b488cd07ce 0x1c0c235828d0d3a) (w 0x188c06083970ece 0xa8c49486808097 0x1c6c12a85e680c7 0x1dcc031863f0c8e)) (q (w 0x27431180c1072e 0x180c06880990b86 0xd6c0168009017e 0x9ec1518363051a) (w 0x1d9c23582850096 0x107a025c7030d3a 0x56a031c6710e76 0x2fe1eb80878aaa)))) (q (q (q (w 0x1a743b3835905ad 0x3060258703064e 0x34634e876906c1 0x1d9c1e8808d1131) (w 0x12c38183270d3a 0x24e416d408d8812 0xc9c34e82f90ece 0x1852142c04b0e06)) (q (w 0x12d412381e10a12 0x18c21d843d099a 0x4b42d886450c06 0x1e3c33688990266) (w 0xb8416b829f0546 0x190c17187670936 0xa142f38327066a 0x23431e87090c7e))) (q (q (w 0x1a7402582f70732 0x18e06080d10e06 0x1852046c73f07a9 0x1c543e7849504d2) (w 0x107c21b84390c8e 0x15742ab850f0e42 0x191432182e30936 0x1c2433685b11132)) (q (w 0xa8c13d88690c7a 0x18c32082ed0ece 0x1a7402582f70732 0x1c2404687690e06) (w 0x9ec434829d0c7a 0x1da4151863f0732 0x18c32082f7053e 0x1c0c3b3869d05da))))))) (q (q (q (q (q (q (w 0x1d9c19382d70096 0xd82031c7030096 0x161416c8009004a 0x1a7402582f90ece) (w 0x1c7a046c0630e06 0x161400440c183ae 0x1d9c031808d0562 0x1c0c34e804b05f2)) (q (w 0x42435583a280c7 0x2413e80370bce 0xbe43fb82d705b2 0xd543b386850c7a) (w 0x1c0c34e804b00c6 0x3462718160811b 0xd543b387750db5 0x1c0c34e804b00c6))) (q (q (w 0x1854099867e83c3 0x18fc12782490c06 0x24fc384808d0be2 0x1d9c342863d05ee) (w 0x1a74025806306aa 0x179c0f086470e06 0x1c2404685f104aa 0x1a1431e82f7127e)) (q (w 0x12c03183550ece 0x191a025c7030d3a 0x26436d85c3044a 0x75c36840638e66) (w 0x69c0c7408d8936 0x12a0f0c435085a 0xb7c313428584b2 0xbdc21a42e18c82)))) (q (q (q (w 0x5ec0c186430627 0x10b40d384348637 0x51439a435d85ee 0xd740c78434828b) (w 0x2ec3a5435d85ee 0xdae399804b0177 0x44a1e8c4f70f55 0x4861d383af0242)) (q (w 0x10ee31f81330e89 0x12a21ec1330c7d 0x17c04a446b849a 0x1b840eb85b10682) (w 0x170c38e85f1039e 0x57c33785051242 0x94c30182570936 0x18540258699010a))) (q (q (w 0x11fe14285e708d6 0xbec14e88c90731 0x4843f583ad061e 0x42431e828b11ee) (w 0x179c399847f0202 0x1412b85f1050a 0x11fe34c804b010a 0x2227dc9350be1)) (q (w 0x142616d802d051a 0xa343d4830f0661 0x12c28480e88a27 0x1a64399847f0f22) (w 0xa2c060863c8a13 0x16c414285e70e66 0x185434c85090102 0x12c12b85f108d6))))) (q (q (q (q (w 0x1ccc23f879105b6 0x11fe12b804a88d7 0x9ea284c43d0c05 0xd8c14382cb05ea) (w 0xabc3e683e306c2 0xbd609481330c7e 0x31c323887b0db5 0x1094109821b0716)) (q (w 0x14432181830402 0xbf623582e305fa 0xebc291c38b07b5 0xa7c15782d50c7e) (w 0x24842e182fd06c6 0x1af43c287390a0a 0xbd40ae84dd0cde 0xe436582530c06))) (q (q (w 0xb44235804b0936 0x17c4084863d0202 0xb5614285e708fe 0x10c432181830119) (w 0x1d5404c83190e02 0x15402b85b106be 0x180c004827b00f6 0xa3c14382a30562)) (q (w 0xb6c16c825300d2 0x11ac02582d501d2 0x11fc2f881090c7a 0x1c6202bc2850bce) (w 0x18f402b80bb0072 0x179c235804b0212 0x15e23f85f1050a 0x179c3fb82af0875)))) (q (q (q (w 0x86404e8057050a 0x2f430180b30b86 0x1ee025846b0176 0x125c15881570065) (w 0x1b141b883610192 0x84c10c86470b86 0x11ac24d825f0a06 0x1fc074408d80f6)) (q (w 0xd8203fc46b0096 0x2541a182a306de 0x1b2c49085c300be 0x16c403f803901ce) (w 0x2340e786e103ae 0x974235804b0936 0x1ec23f85f105a2 0x15c14285e70a16))) (q (q (w 0xe602582530c06 0x190c171838b0ee1 0x1b343cf836307ce 0xeb414e87e880af) (w 0x104009887f0666 0x18fc02b80290552 0x16640ae81290266 0x404282863d0cde)) (q (w 0x75c38e82650e3e 0x95c2f886cd0936 0x12c07382530c06 0x18f203dc2850bce) (w 0x1094084838b075e 0xa142f385990982 0x2363bb864680ff 0x140c234821300c6)))))) (q (q (q (q (q (w 0x1fc282858304be 0xd0432186450306 0xb8c17b833509f6 0x1a5c199833104ea) (w 0x97424d80110026 0x180c12b85f10d9a 0x16c402580e704a6 0x1fe235803900f6)) (q (w 0x140c14d87b10dc1 0xdbc19f864710de 0x24842e1809906e2 0x95c366825d0936) (w 0x25602582530c06 0x57405dc0570879 0x254282866f0b32 0x1e7c1b083630622))) (q (q (w 0x1fc0208029004e 0x179c235807b0b62 0x95c2f886cd050a 0x12c12986030072) (w 0x15c09487c6804f 0x18f41c6863f056a 0x1ce4212838b0242 0x190c0c181bf09d2)) (q (w 0xa1417182f70656 0x2403482530c06 0x16c40eb8089010a 0x95c2f886cd0102) (w 0xa2409040418096 0x8041c680630c7a 0x13a43bd86bd07b6 0xe640c181bf09da)))) (q (q (q (w 0x95c2f886cd0c86 0xa142f3863f0266 0x15e02582530c06 0x12c407b821704bd) (w 0x40c083818102fa 0x143c27881c1037e 0xd741c583db0aba 0xad431f813300ae)) (q (w 0x1041b1835f053e 0x16c400481d7003a 0x1a40448081010a 0x11ac24d802701d2) (w 0x17c436682850bce 0x94c301803904ae 0x20fc2a7401d8096 0x9e084849b0746))) (q (q (w 0xe2c18d86d50405 0x13ec31e8109004e 0xccc197827d0522 0x1b3412e82850bce) (w 0xa441d740278be2 0x10608081090c7a 0x73c37084fb08e9 0xe2c21b8041037a)) (q (w 0x12e439084250846 0x190c0c1820309f2 0x86401382e305ee 0x2cc1b580e30b86) (w 0x17c4301801d013a 0x11ac025825704a6 0x1b3412e82850bce 0x1d3c100401d8072))))) (q (q (q (q (w 0xf9c46883de804f 0x15e2aa83d88073 0x93430a407b82ba 0x76025801d00ff) (w 0xf42044c29d0759 0xeba04ac32f0f4e 0xa2c09040e38516 0x42c082873481cf)) (q (w 0x124c165837881d3 0xe3420f4105892a 0xa3e0c184228217 0x17c2139c2730505) (w 0xb56025828384ae 0x7217ac7390845 0xbe404a42fd81be 0xcae0c181bc8637))) (q (q (w 0x12c12680c10c29 0x170c28589208183 0x16c4075849b0c06 0xb5400e81090182) (w 0x12c126861504a6 0x179a060c2850bce 0x1bb431e42d5850a 0x1e7413d40c18182)) (q (w 0xa7414d833086bb 0x19bc39e863e86d7 0xe5c282810910ea 0x191435c87510c7a) (w 0x191c2e1856b0872 0x1b6c031809904f6 0xa142f387330936 0x93430a82570be2)))) (q (q (q (w 0x94c30183650c86 0x4a405d436f8096 0x1ccc337859902b6 0x7406e82850bce) (w 0x2ee02582570be2 0x73c07684fb08f1 0x185412b85f1003a 0x18f2076c04b049a)) (q (w 0x404084838b0752 0x166405d83d1884a 0xdac07682650a0a 0x1904301818306de) (w 0xd8c32182e305da 0x1ccc24d879f06c2 0x37412982850bce 0x30412b85f1003a))) (q (q (w 0xd8e025824d0c2a 0x139c2cc83d10379 0x126c07682650a0a 0x93430a82850bce) (w 0x17c412986030306 0x232076c04b04ae 0x80421187510426 0x19bc35e87390a0a)) (q (w 0x104099815b09ba 0xaa400483990c7e 0x3b41b5827b0556 0x185414285e70936) (w 0xd5417682e3049a 0x190c12986030306 0x7406e809505ee 0x12c12b85f10e66))))))))) (q (q (q (q (q (q (q (q (w 0x23606083630083 0x13542128109071d 0x13cc2cc80bb0d9e 0xaf42b5843f0a0a) (w 0x9ec32382630b86 0xd9436d80630132 0x3b40c1836106d6 0x190c04686030082)) (q (w 0x25417182f705da 0x94c06e85f10c2a 0x12c24d8257049a 0xa142f38733003a) (w 0x2e418d40418182 0x304399804b0082 0x582020c04b05fa 0x4c1d74027804e))) (q (q (w 0x38402040118022 0xd82009c01d0096 0xb62020c0b306e2 0x18e00986cd0ebe) (w 0x12c24d88250505 0x154c3c383d8811b 0x18fc099808d0a0a 0x1042d8829f055e)) (q (w 0x170c32380eb06e2 0x7402582190436 0x4c16a86990d9a 0x4e025807f0426) (w 0x18fc28281330d1d 0x1854031807f84c6 0x12c24d824d01c2 0x4e00982d5003a)))) (q (q (q (w 0x12c00982530c05 0x76084863c8027 0x12e10084f50e8d 0x802031c3bb0751) (w 0xaea046c17d043e 0x93c2f740b9858e 0x3061c686348177 0x103a06ec38d0841)) (q (w 0xfe407f40e1878a 0x1a940d0820d07c2 0x1592075c475024e 0xf9c24a83551132) (w 0x10b4217820d0412 0x24ac23940ed8892 0x3ac076817d8d4a 0x1124217842d00ba))) (q (q (w 0xf94105818e81d7 0x124424982c70346 0x8cc24940ed87ee 0x1a940d080ff07f2) (w 0x3aa104c475024e 0x1740768209124a 0x3ae224842f085a 0x3e40918415080d)) (q (w 0x9ec14e847303ea 0x63412383e10686 0x174075817d041a 0x3b6492842f085a) (w 0x5f61f082c907cd 0x177c30d87d10cb1 0x1aa431542098c12 0x17fa105c4a905be))))) (q (q (q (q (w 0x12843f8421f85be 0x82410f820b0c42 0x14f426d8361013a 0x44412c83af0522) (w 0x5ec004813d0fee 0x8340c780fd0252 0xc9c149420980ba 0xc09d88df0242)) (q (w 0x4f412582088277 0xb241f983cd0276 0x3f407d82750596 0x1740be820d031e) (w 0x104c1d783cc8277 0x4f4193816302da 0xf7c15482ad0aca 0x3ec07e84730276))) (q (q (w 0x5f4106818f0d4a 0x17407580ed04ea 0x3b6492842f085a 0x143200ec01d0be1) (w 0x1dc262413b80d6 0x185431684a10456 0x17642f886470b86 0x1dc19041638c82)) (q (w 0x8263c985e682db 0x482105c3f507c1 0x83615b80030526 0x834159868d0011) (w 0x9ec47382f304a2 0xf9c0be820b0f7e 0x68407f86a5026e 0x174076812708ea)))) (q (q (q (w 0x58a106c42f085a 0x10c00d80910196 0x240fa811509b6 0xad41298251048e) (w 0x1594426835906aa 0x684216805d0d4a 0x12a432c401b885e 0x4c30a850d0946)) (q (w 0x91c1b580690bb2 0xa6c00d81cf04a6 0x55c10682770782 0x5f41f383e102aa) (w 0x1a9409b820b01d6 0x49c23a81a101fe 0x10b402e80ed08e2 0x1e2c24e401b885e))) (q (q (w 0x2463ca845c8087 0xbc2065c8b70921 0x24422d40ed87fa 0x7ac0f780fe8123) (w 0x4de2378416822b 0x100a0b1c4490925 0x10dc41c420d8596 0x18dc16f8624843f)) (q (w 0x124c10684948507 0xcbc3fa808e841b 0x5360a680fe850b 0x1042149c16f01fd) (w 0x21643b642ad8246 0xeec20842b387e2 0x1154118849285ab 0xbc61e388ac85bf)))))) (q (q (q (q (q (w 0x1052179c489081d 0x22b423c417182e2 0xc6e1f8849285fb 0xe72190c2a106a1) (w 0x24ec1ce43278a3e 0x219c002829486b3 0x200c00d4295860a 0x4cc1eb43638726)) (q (w 0xa7414c866a86df 0xf461e183a8879b 0x62e217818b0035 0x9ea1f2c4e5095d) (w 0x127c32344038782 0x10ee3608614880f 0xcde32283370b61 0x69c215805d0329))) (q (q (w 0xe743a184248857 0xcde19b862c88b7 0x1176196829b0ff5 0x11a61718539123d) (w 0x5dc235c17501fd 0x126e0f580fe88ff 0xb9c47f85730849 0x13061e38414893f)) (q (w 0x1316196829b08f1 0x168226dc3f7092d 0x4c42744e58026 0x334011803289cf) (w 0x116413d4023818e 0x31e12485f08067 0x204227cc4a30ea1 0xe1c0b6450b8706)))) (q (q (q (w 0x14361bf88fe82db 0x35a28fc3810fc5 0xe0c34d453d8712 0xc7e1c0831e8707) (w 0x13ea1c3c38710f9 0xcf426244fb84ba 0x1296252867c898b 0x21022a2c3810ad1)) (q (w 0x129c41b4569870a 0x15ce19e88da8ad7 0x221a2c4c3810fa9 0xe1429545958946) (w 0x1ffc230842e870b 0x3e007885c88c3 0xe82295c38d073d 0xbc09e459984fe))) (q (q (w 0xeda2d0c3e107be 0x6bc23942c5858a 0x18c4286862c835f 0xa841ed43b78c86) (w 0x103c16684048bff 0x188e1fe8412859b 0x23a061c0530185 0xfc4209405380a6)) (q (w 0x15662ac83da8c6f 0x19661fe8091117d 0x1432280c4d10a01 0x59416c466b80da) (w 0x246048849282cb 0xcbc19982990f49 0x114c18a84748667 0xd3c10f84848cdf))))) (q (q (q (q (w 0x1a4433985390b1e 0x19c60f78472843f 0x126a33cc183037d 0x3fa338c4730ce2) (w 0x11d233ec1e503d2 0xc2c139467f83ea 0x1a360bb84c084e7 0x1a3e22986f704f5)) (q (w 0x12541fd866f04f5 0x10541e2868f0926 0x124c20684728cdf 0x1a5e363869e8d1f) (w 0xe0c34cc09f0b81 0x15541b7469d81ae 0x15c34f46a982b6 0x15540af40578266))) (q (q (w 0x18141c6810907aa 0x155602b860b0bd2 0x1082305c68f0cdd 0x60c1c6836f0ade) (w 0x1a3e1dd80188adf 0x15b6210856d02b5 0x182c355c45501fd 0x182e33781750d1a)) (q (w 0x3fa013c133004d 0x182c337c2350472 0x108439084c88d1b 0x4cc04f85c68d73) (w 0x131c35e82010406 0x122c20b46c18d3a 0x5dc30583c708e6 0x1124239460b8d1a)))) (q (q (q (w 0x1b2e09987828d1b 0x1b3631382a10c61 0x124a34cc0a90d31 0xff407f46cf88de) (w 0x182c0f581ef0da3 0x45608a860a8dab 0x16b237ec1750825 0x124a2d6c07700d6)) (q (w 0x8e40ba860b026e 0x16ea08ac6d5022a 0x16f209bc0a30152 0x1b42f6460b8142) (w 0xe0a2d3c5ad0b4e 0x18f22d6c15d0d26 0x17c4301863f0e62 0x34424e45ed8c86))) (q (q (w 0x42432646d58212 0x4cc2d645f98bf2 0x25617b80948e07 0x1c2614d829d0cb9) (w 0x167a38cc3891055 0x27c45c471b8942 0x1c7e0eb82608e3b 0x24520c0c1810385)) (q (w 0x794047472b8786 0x23e003800303da 0x1cbe21d84550df1 0xa3a399c7c10995) (w 0x424324428f85ce 0x1cd60af869f0bea 0x1cee32a85030c31 0x195e25484a70cad))))))) (q (q (q (q (q (q (w 0xd4239ec1d91065 0x1a241c1473f9202 0x20c23a2c53b0e87 0x4241cf4747844e) (w 0x1d3e08e80188e97 0x11ca053c0a70955 0x128c02547518776 0x43c1e8404b8436)) (q (w 0xf461d88722821f 0x1c8e1f982a507c5 0xb622cac0130b29 0x1d0c24e475b82d6) (w 0x11340f584748e87 0x2d605a87968ebf 0x10523b1c0750955 0x129c39e43c98792))) (q (q (w 0x1d9e1e4827a8e7b 0x111a3b4c0130e79 0x69c24a47718616 0x10dc44847758346) (w 0x1e0e22484948efb 0x14f23c3c48908e1 0x237401c453d8d12 0xee41cf478b855e)) (q (w 0x1c54165827a8773 0x294053478f8826 0x4c08484e0814f 0x29e05384ae89c3) (w 0x58411181070206 0x138c3f88201011a 0x1d8a081c49d097e 0x5d4424422380e2)))) (q (q (q (w 0x10e09980428ec7 0x9ea3c8c0130b19 0x1dc4212479387f6 0x15fc1c787718842) (w 0xe3e25784b509aa 0x19c226ac39301d5 0x1b6c24a46718786 0x4ae095815a8f2b)) (q (w 0x12520adc05d031d 0x4cc3454797889e 0x17562d385d48f33 0xea23c7c3150f1d) (w 0x54c1f1479d8732 0xffc44b479f8292 0x8021ffc413082a 0x6a424947a38266))) (q (q (w 0x21d442841ad835a 0xd9410984988f57 0x1e0c14e88628f83 0x1ab23e3c4d90d1a) (w 0x21941f747cf824a 0x1f5616083ee8fa3 0xee23f1c3fd1045 0x1e023f4c4b50aa2)) (q (w 0x130c05747818542 0x1a4c0b040018002 0x75413240af81b2 0x1dc36b85248987) (w 0x8b6280822c8d27 0x13fa280c6890a49 0x53c16a452584fe 0xe1c2fd42d582aa))))) (q (q (q (q (w 0x1b5e25086408bf7 0x11cc18a829d068d 0x1bc2d2434788ea 0x11d22d2c31d0b4e) (w 0x108a3f9c45503da 0xf1c20747778eee 0x9ec1e580fe9007 0x157e255855e8797)) (q (w 0x5e2408c17b0b35 0x7f40ae481b824a 0x17340ec858c83fb 0xeec23c458d8bc2) (w 0x20960d380fe9043 0x165a1dfc3bf0829 0x1ccc06b482b8952 0x20de0c1859a9063))) (q (q (w 0x125a2ccc1090b31 0x53c311483986e2 0x210605684b0907f 0x2102424c3fb1045) (w 0x8cc07f48418156 0x78e26981e2909b 0x2032269c44d08e5 0x1564285480d8266)) (q (w 0x52407f45598266 0x14aa42bc125109f 0x8e432c48598212 0x189c08a875c90bb) (w 0x181c34d85dc8ebb 0x183c1c185e28d37 0x18d634d863490cb 0x1f7a34dc38d06dd)))) (q (q (q (w 0x9fc325486f87e2 0x217607e885c90fb 0x18ea43fc3f10b41 0x2a431d486590ca) (w 0x4cc32a48878c1e 0x7c06b48918c1e 0x127425e84e302c2 0x5d420b48978d22)) (q (w 0x2464106489f87fa 0x22de11c88d4915b 0x1f2245cc177077d 0x170200bc0170652) (w 0x2212194c7e71052 0x26e13c82a90136 0x21722d2c1b50b49 0x3f432c45c1822a))) (q (q (w 0xe261c487128cb3 0x1d82190c3810641 0xdfc24f4381894e 0x26e43a809a86ff) (w 0x1b6c24a885b0065 0x171405186328067 0x5960b283e2893f 0x14c4101883b123d)) (q (w 0x8942d144a789ea 0x1f2643b827a8b47 0x20ee30089310b79 0xc8242ec17b1019) (w 0x20ec2e748778146 0x22ee34f86489077 0x12b2464c37106bd 0xbc33148cd806e)))))) (q (q (q (q (q (w 0x198e2c5827a805f 0xb5c13a82c9079d 0x52c43f42c9905e 0x3cc011482f8eca) (w 0x17f434d861c8047 0x90234dc6190c2e 0x1f2c1bb48cf8352 0x2356187827a91a3)) (q (w 0x14ea074c17f01d1 0x14f6190817f8a7a 0x1428983050f51 0x1ea601a88e48a27) (w 0x157246bc8f70011 0x16942ea46a38d46 0x1a14163882c8b4b 0x20b604288e88bab))) (q (q (w 0x130206fc0df065d 0x1a3c1dd83a9023a 0x1fec1c981e08d1f 0x23761f8881c91b7) (w 0x1c4a2c6c0130b19 0x2a41a747138026 0x1cf4322434f8026 0x5fc285473d8be2)) (q (w 0x14cc2ec417f8152 0x17c431f85b10d9a 0x28c112873e8a67 0x1762112c2a10026) (w 0x204410f417f82fe 0x4cc112421f8026 0x20461e388b4844b 0x22d613a827706ed)))) (q (q (q (w 0x1fe21d821b00fd 0x1e8c1ed88350699 0x14c427a82a10266 0x179a27ac0130aa6) (w 0x201a03fc25900fe 0x1fc30a4531889a 0x103c0a4881a80ff 0xddc16583e30826)) (q (w 0x154e45a83110f5e 0x95c2a9882d11b5 0x1fc45a81f704b2 0xd3a03fc647049a) (w 0x4c36a45538e8a 0xe4c16588d09037 0x4c3a1482d90e2 0x20d603f85d88e87))) (q (q (w 0x189c31f87450641 0xf3a3a2c3650152 0x14f431f48d18596 0x1fec171855291b7) (w 0x1d163a288348aa7 0x20d6163879f0af1 0x20b445a83650aa5 0x18c43a2807f0bb2)) (q (w 0x154e1e388b080ff 0x87c190821b0c31 0x1d5c009851b0dd2 0x7642814745843e) (w 0x22c617d818e8eaf 0x87a03fc07f05c1 0xd3c2ec421f8152 0x239602a81c691bf))))) (q (q (q (q (w 0x239e23883a50859 0xe2c25f885d085d 0xa8419085590a76 0x7ac45845598152) (w 0x79c23a842d085e 0x174c2c8834e83cf 0x2176473832c8ba7 0x194c2fa81d90e75)) (q (w 0x95c2f3869f0c32 0x138c05485d904b2 0x10ec24e87450a1e 0x18c441683650026) (w 0x1cec3f282e08e77 0x95c27d473b905a 0x185431e86410d6e 0x191421d8013066a))) (q (q (w 0x87c2ec43cf879e 0x10ec10fc6150436 0x18c41658365079e 0x1fc18a8377116a) (w 0x1aec3d143cf8e76 0x10bc171817b069a 0x163c2428437085a 0x18fc10d82a109ea)) (q (w 0x10ec27ac0130c2a 0xe5431382590bce 0x163e31883650e76 0x13d42f382550a65) (w 0x177642f85dc89eb 0x18c41b284f50c4d 0x1cec21d83950b1e 0xf3e03f83cf0682)))) (q (q (q (w 0x179c09486d50be1 0x4c12c83e304ae 0x1cec1e7843b0c7a 0xc541bb82cb058e) (w 0x87c31843cf80fe 0x87e1e7843b06ca 0xa841b2824d02fd 0x87c31886270c7e)) (q (w 0x179c09485ac82ff 0x9342ec824b07c6 0xb2c0bf82c70c62 0x87c03f831506ee) (w 0x195c30d407f8c8e 0x4c339417f8de2 0xf3e2c4863e843f 0x1cfa27ac8770b85))) (q (q (w 0x1b3409980a30432 0x163e009863f0b86 0x4c28d86e909e9 0x1b3428585d88caf) (w 0x15421a46b78c7e 0x1ada0f0c32f03c2 0x1ade009851b0dd2 0x1776009834f0bb9)) (q (w 0x143c13282570dc1 0x4c30a86f9093a 0x1a442a834e8d77 0x2a428d80db0dd2) (w 0xd9437c86bb0bb2 0x21cc1bc46bb8026 0x1b5643883930596 0x147235dc6bb0c61)))))))) (q (q (q (q (q (q (q (w 0xc441bc451d84ea 0x247a370c7fb11a2 0x1bc600985c30b22 0xeec32084a904c1) (w 0x80c0bd86e5072a 0x129c29d8505097e 0x170c05182190642 0x18fc31886270c2a)) (q (w 0x13640e780130892 0x1aec1b2844908e2 0xbec0e3420380fe 0xdac1ca845d085e) (w 0x7dc10188630782 0x1aec224847109b2 0x11241b141c780fe 0x6a438b82408407))) (q (q (w 0x7dc28e81050f5e 0x98618884d90892 0x218c17dc3c505c1 0x71c101845d04c2) (w 0x1aec224847109b2 0x15642ec41c780fe 0xd9431f86310c4e 0x71c126824b0bce)) (q (w 0x98635f82068407 0x1bd431f86570c4d 0xdae3e4839486c7 0x113c13d847f0af1) (w 0x71c03f820308a2 0xd8c318453b8a3a 0x7821b1c53b06ca 0x10f42f3436b86d6)))) (q (q (q (w 0x1ba41a786308a77 0x42429d816109ba 0x179c2ec863d0be2 0x18922acc24b10d2) (w 0x17722e9c0130ba6 0x18c400986f50b22 0x9342ac86f50ba6 0xd941b582e3084e)) (q (w 0xdd422781f7038e 0x80c03f836310c6 0x1b82101c1c70492 0xd8e1f888710a3a) (w 0x21ec19880150241 0x1bc200ac3930512 0x1fec17182830dea 0xd941b1851d0daa))) (q (q (w 0x9ea090c07f0406 0xd8e1f8888310da 0x17842ef88010bb5 0x167425e85870cd2) (w 0x93414180130d22 0x784034827d0716 0x1bd40fb832f065a 0x8ec13d801506c6)) (q (w 0x92c090837506e6 0x56101807f038e 0x1bd4348853911bd 0xb8c12686310026) (w 0xdcc11d8363002a 0x80c1b2812106ea 0x71c124807f038e 0x9ec188832c802b))))) (q (q (q (q (w 0xe5416583c1074a 0x3fc33788b702c6 0x11c409381e703d6 0x71c00a844909b2) (w 0x1ada00ac07f03ee 0x7642b541218df2 0x48431c86130bde 0x96412a866310e2)) (q (w 0xb2c28e833506ca 0x1852090c31506f2 0x5409085e70b1e 0x2342090c36500fe) (w 0x18c20e3c51d0daa 0xc541bc81c70242 0x148a090c07f002a 0x10dc2f3842d0266))) (q (q (w 0x19dc3c2825905c6 0x189c28d86b70b12 0x77c009863f0d9a 0x191430a866d0b62) (w 0xdd400a833506ca 0x18c403f81210df2 0x1fc090837511d6 0x13d43134121802a)) (q (w 0xd9428d86e90c7e 0x14442f841df8026 0x10c4034808b02f6 0x19dc17184370666) (w 0x189c1b286b70b12 0x17620f0c0130c7e 0x48417041e78e06 0x80e37e80fe8243)))) (q (q (q (w 0x11443c087d1022e 0x87429b81050ef6 0x1cfc19082130442 0x1b3415e82cb0146) (w 0x18fc1bc85c30a76 0xd9412585e70c4e 0x48400a831508fa 0x45e009840900fe)) (q (w 0x9240f081dd0be1 0x93429941e18c8a 0xdd433683650492 0x1fc0908015022e) (w 0x45c37a81de822f 0xcfc0f085b083bf 0x1bd40ef886306ea 0x48400a8335022e))) (q (q (w 0xdd40e3411780fe 0x160c22241c791d6 0xaf425286730616 0xde4378863d0cca) (w 0x11f420c83650daa 0x1bd43228315066a 0x5408b81c70c82 0x124a0efc01300fe)) (q (w 0x19cc21b85671112 0xf3431e8665094a 0x19040ef823b10c6 0x45c32281c70dea) (w 0x1fc0908015066a 0x14ca08bc6310026 0x4cc2f3825504b2 0x170c36680a30e7e)))))) (q (q (q (q (q (w 0xd9400983410c7e 0x112418a81050426 0x18c400a811700fe 0x45c19e807f10c6) (w 0x11a427e4121802a 0x4a40d182050862 0xf1c1f1871701fe 0x28c10984490d5a)) (q (w 0x209c13141c78026 0x28c2538505038e 0x84c22485c30c2a 0x18c43ae81c78026) (w 0xde408282cb058e 0x1fc224831506ca 0x218c0908015022e 0x1fc00a8117067a))) (q (q (w 0x1fe0098596802b 0x45e31d84a30c25 0x48630b881b0bd5 0x18520efc0150ce9) (w 0x93c0f0c0130e7a 0x87600a86030fca 0x822110c0150c05 0x10d425c84fb02f6)) (q (w 0xf3c171859d0ff6 0xe5430a863d0be2 0xd9421d86270026 0x93c0ef821d116a) (w 0x51c1f242098442 0x12042428189076a 0x118421b819908ce 0x7040bd8047085e)))) (q (q (q (w 0x1b742c184b90d42 0x19cc2ce81d90212 0x179412785ef0a36 0x10641b2863904a2) (w 0x18cc30986010c76 0xa4a023c013022e 0xb2c2078579078e 0x1c403a8000828f)) (q (w 0x175c44b838901ae 0x42434884bd04a6 0x2ec0098601018a 0x6341bb81470bca) (w 0x18043198117008e 0xe543e582090c4a 0x61bd8015043a 0x4023c2470441))) (q (q (w 0xa4408883ae8003 0x2ee09f821080e3 0x13ec2ec813b0b61 0x44600986150be2) (w 0x1fea000c00105c1 0x4e208bc311062a 0xdda09cc2cb058e 0x20b445a811711a2)) (q (w 0x4c419413b8002 0x17c432281d9028f 0x231c1cf4189880e 0x4841d981090252) (w 0x186c30b861f0bd6 0x101c2ce85870312 0xb2c16380130bce 0x20b445a811706ee))))) (q (q (q (q (w 0x91c0ef813b0002 0x486110824f0442 0x15e4207881107c5 0xddc09c82c70596) (w 0x192c08485f68273 0x1fec21387be8277 0x6241a081108313 0x4e421d825307be)) (q (w 0x88416382cb0242 0x22d4416811706ee 0x1b5c32340018002 0x602380008223) (w 0xc6446081270cfd 0x93c11040478622 0x4c2a440018002 0x88412381e08243))) (q (q (w 0x11e18a80468273 0x3fc1e382ad0d19 0x123c118823305c2 0x11241108047020a) (w 0x412023c0010272 0x88408b8189909a 0x147400081390892 0x21741888188822f)) (q (w 0x136409381ed022e 0x112411080470682 0x88412380010272 0x226417d8470808f) (w 0x11c431844906ea 0x88412780010272 0x11e00980d48003 0x35a06ac01301b1)))) (q (q (q (w 0x4c1a840d78026 0x45e009834c81b3 0xc9209cc0130645 0x4c1a941898026) (w 0x70600982d2831b 0x1f620efc0130e19 0x4c3f342098026 0x8860098510843b)) (q (w 0x1272118c0130ced 0x4c2ce42838026 0xa4e009851a8523 0x167a156c0130d21) (w 0x4c34342d38026 0xc2e00987f085f7 0x247a06dc01301b5 0x4c34e43238026))) (q (q (w 0xcfe009859a864b 0x1c6a1a6c0130e39 0x4c36043518026 0x10e009804286a7) (w 0x1602081c0130205 0x4c41543638026 0xdde009883686d7 0x20c21bcc0130c69)) (q (w 0x4c057437b8026 0xca60098328815f 0x133a069c01301a5 0x1b406940138026) (w 0xebe1e3891480db 0xeba1d9c1eb08ad 0x3ec1e381ef1236 0x1fe42a743b5822a))))))) (q (q (q (q (q (q (w 0x169c2d285cc879f 0x7160e286a487cb 0x109e08486d90271 0x230a222c17507fd) (w 0x70222bc4490d6a 0x2052193c27f064e 0x1a2406a446187ea 0x10c2234c52f08cf)) (q (w 0x112c18884750f7a 0xaec00382848903 0xa5e16d82d9052e 0x11e02388290c15) (w 0x512242c73301a9 0x11400f800b0232 0x35406b815f02ba 0x2e0ce868909c6))) (q (q (w 0x201a022c2f90fd5 0x54c3f0414588a6 0x46c16241539046 0x9940058262858b) (w 0x1b74149400b8a1e 0x1296099830a893b 0x90624b892d0481 0xd82253c2990f99)) (q (w 0x14d40c640bd817a 0x10e431044b9884a 0x48617381208873 0x74e0e981db0fa1) (w 0x15a20edc1830d25 0x157c1f744cf871a 0xb1c3d980f089eb 0x19a288c43b06ea)))) (q (q (q (w 0x2184040809700a2 0x144197406781ea 0x2c407f80850e1e 0x206151804080a3) (w 0x144040830501bd 0x1bea028c43b00ce 0xb3c153800900be 0x14407880f30062)) (q (w 0x1cbc07f85850a22 0x324027892e8063 0x79c31f404f86ea 0xc14142824f0c06) (w 0x2401686c50c62 0x1462028c5850876 0x1c01f82d9058e 0x5bc2f3858500a2))) (q (q (w 0x74c2b740518876 0x94c2f586030e62 0x186430e85ab04ae 0xaf4204847d0c2e) (w 0xe5c21d87650286 0x17c40eb85ec80bf 0x17c2d8825704a6 0x1d94027804d00a2)) (q (w 0x179c018883f02a2 0x9ec07f816f0292 0xe5c21b872f0b0a 0x11d41e283c7081a) (w 0x10ec26c84791042 0x11c439780fe8063 0x3841e2804f87fa 0x6b407f40518876))))) (q (q (q (q (w 0x48c028827b07f6 0x23b437c80310876 0x9ec1fd840f08de 0xc421d812300a2) (w 0xf143c940318df2 0x1be401884150826 0x12a430a40318876 0xc6018805f8c82)) (q (w 0x124c033c83f01fd 0x11d409383f1035a 0x17c37c843b08a6 0x2160d480668103) (w 0x1be42298475024e 0x2c621d803100be 0x18fc32187310be1 0xc4424a40c98c7a))) (q (q (w 0x37e21d86f908a6 0x17c41c689110cf1 0x3c631e863f0c86 0x23c3f9803f052d) (w 0x94412986db01fe 0x3c43018495117e 0x11c41d881270876 0x72c0348475039e)) (q (w 0xcbc19687f504fa 0xe5443980b101be 0x114c0a284750102 0x9dc13c805f0df2) (w 0x1d6a018c43b0062 0x10ec44a825b058e 0x5e2040c1f700be 0x2042498255107e)))) (q (q (q (w 0x104c207846d078e 0xc402f843b1132 0x96447781788103 0x103c040846d078e) (w 0x10ec44c83fb0826 0x124a040c03100be 0x2c621d82df109a 0xf1c05880810c05)) (q (w 0x22641fd840f08da 0x1be4018843b00be 0x504128813e8063 0x1ff2040c149005e) (w 0xbc1fd83c50576 0xbe3f08413082a 0x11d406fc1a901fd 0x204017805e81e3))) (q (q (w 0xbe37c80310876 0x124c040c12701e1 0x208c40740f18d4e 0x3c207ac0e104f6) (w 0xc437c80f508a6 0xbc21d805f07e2 0x190c0ed85f0805f 0xfec1e2884681e3)) (q (w 0x18dc20987e1082a 0x216042843a8283 0x72e0a0840d0d9d 0x103a0e9c72f08e1) (w 0xc404281cb009e 0x13e37c82f10876 0x3840e5c3c50f0d 0x79e206847883b7)))))) (q (q (q (q (q (w 0x19e24b877f00cd 0xaec16382978876 0xe5c1e388430eca 0x384411840f0ffa) (w 0x50402784d903ce 0xbc37c80310876 0x60c304402f80be 0x11d406580de809f)) (q (w 0xda4065c495024e 0x1b6a0f3c43b08a6 0xbf402841db83b6 0x2214151827b078a) (w 0x79c21d81db08ae 0xf9406a405180be 0x7b423d41e78bb2 0x14401743058e5e))) (q (q (w 0x79a017c0310df2 0x1574129824f0d12 0xe3402b83d50c06 0x226c0b5863d0bce) (w 0xc43c183990c86 0xa7420783e90e2a 0xa7c02f82db0876 0xd1414c87cd0c7e)) (q (w 0x11ca028c02f0df2 0x179a02bc2550e4e 0x79c01e82530aaa 0xe341ea855d0d12) (w 0xe64321889b0c7a 0x1f3431f829f07d2 0xd14018829905b6 0x1be4028848900ae)))) (q (q (q (w 0x1c5421d840f07fa 0xf6017829d00be 0x1a3421882f10f79 0xd542448057007a) (w 0x103c1fe871500a2 0xd1421d805f053a 0x21201ec02f0df2 0x11cc028c6f905e2)) (q (w 0x103c37c803d0916 0xbc21d805f053a 0xa6402f82d7120a 0x176201ec02f0876) (w 0x27416d80e501ae 0xbc21d830f0eaa 0x15e01e82a304f6 0xf541c689250c85))) (q (q (w 0x18f402b84c70f0a 0xa7c107863f072a 0xc3c18b86db055e 0xa8c13d87c507d2) (w 0x1be421d802f007a 0x39612c85e680af 0x18fc3a986030d96 0x176403685b082d7)) (q (w 0x1be41a1862d02d6 0x84c04e805704fa 0xc3c24a83e90eaa 0x1b6c13d83170f8a) (w 0xf401783350062 0xabc151829f0876 0x2314181405780be 0x1b6c3b9805b061e))))) (q (q (w 0x10ec01e802f0062 0x15e37c805f00ae 0x1c9c3c181690f39 0xc5c18a875100a2) (w 0x208c0a983fb04f6 0xb640a083bb1096 0xf437c80570ffa 0x17c21d8031005e)) (w 0xb7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094496220117393614),(5,1950129011758063647),(7,118211594018951),(8,127008760782983),(9,576510784042164246),(10,8966113035201688485947),(11,119310837670039),(12,8560329705972183711912),(13,9187577560622870315190),(14,126456051392551),(17,4462635250374772020400477166567572),(19,3947873480190435123238),(22,13892804747),(23,118761148907649),(24,118211393093761),(25,626472622208528145703354466485),(28,8670987639222433071242),(30,113812943929473),(32,1139531115805270173),(33,4722848401019082522671),(34,8523382168583599734931),(35,10552375365460568563734),(37,562985691509047338),(38,65289816507438526505386137),(39,8855274888140710928435),(40,1085473075997646977),(41,6715326496793754263686),(43,120410416349313),(45,113813011038337),(47,16107700353),(49,1121528813870399654),(50,544757697290793403921059741836),(51,1139543212715376808),(56,1040455773166362759),(61,486447588594540586),(63,8590467132),(64,1121530462130905260),(66,8892195438572724355201),(67,199564514902054),(68,1040450824424702118),(70,11585118260682304167978),(71,9187311814154826997899),(72,9335169527061367193780),(74,1094495120403939478),(76,121510733349021),(77,76171255918323485374070989),(83,17833574498879822037737478),(87,211692274780987414),(88,75264635345073714113085569),(90,8670956118424497135763),(92,1053963823470960778),(93,579412764798963876194101182602),(94,990912328102273183),(95,3984978658960616013862),(96,8634058074443668545626),(97,8043492070650799120522),(99,1581110),(100,73148646198839534953103407),(101,1139547611298758872),(104,238047421874214),(105,3247018808625449877526),(106,19193389078),(107,19193389082),(108,1558296054712582170),(109,70370824765462),(110,13651113095330943262770),(111,103916265373864),(112,136905372827849),(113,1040455773166624934),(114,1302574),(115,69823804979453883109982342),(116,2332732137901572505995236178280458),(117,9335174031210683580598),(118,139104395583661),(120,73146727093373502279114778),(122,75264524664632913168072911),(123,222104838832168),(129,316950431165883833704062992415),(130,9335151499467107565724),(133,13651113095330943262802),(135,1121523315976298665),(136,16913399937),(138,139104932995265),(139,1558296054712647754),(143,1121523315976634537),(144,4722884447410435317786),(147,136905573990569),(149,1360119526213394470),(155,711654509138894875),(156,1540279456911376406),(157,8855473083357954695207),(160,76473745654661373983580336),(162,9335174030110903435477),(163,8590467128),(166,130304208887976),(169,136905372786861),(173,950361788171845811),(177,1139547611231781052),(178,8707921662516351344815),(182,12617969311018801094687),(184,132506721837225),(185,7637861869308599156870),(190,129207784546474),(191,136355549544577),(192,11437247068317056942099),(196,1540278906820018198),(197,9187577560622870315189),(198,1558295504352788506),(205,921139219441970303187357958226),(214,139104060121269),(215,1121523863249158325),(224,183623744045126),(226,102266997989522),(227,2821383229231664684640035618692469156997718075),(228,75264598474127207284015278),(229,76473745654671819813880009),(233,9187523502581048844417),(237,9335174030110232371416),(239,25841073643542),(240,16644571318),(241,36270136028414079079350296),(254,1360120626530344987),(257,1085497265521852584),(260,252231819058208790),(261,1085496717980573866),(262,9335151511563211866284),(270,1288061931101593622),(271,3383424),(272,576491542320398358),(273,1751930493697449994),(274,309517351981630540618521763869),(278,37478951172067865624117276),(280,576527280542253112),(288,626470506366888300781262766236),(304,1292565532004139034),(313,35364253437550236529123334),(321,3539072),(322,65289927304997658451706002),(327,111829918476942290041921591),(328,3440768),(329,3408000),(330,4908912642396202648349303235002568),(331,8892393613999228649601),(342,3506304),(345,1139543212648267957),(351,1630361895557636173),(354,4427691511730084937772),(356,74962293200719308108980422),(358,1135039612953886861),(361,3473536),(362,1121528813870096557),(367,1139547610761617589),(368,1966286),(376,136905372410025),(377,1139545412074275037),(378,1878064824006098994),(381,35063091961364546388115530),(382,1121528813937426601),(384,981904030141407378),(386,75264192533143952133660801),(389,576493191252230170),(393,1094498968963571890),(397,1139544862318485692),(399,103367400792108542938767439),(400,12765628834750780792858),(401,12765561280206010277917),(402,1288149350664855583),(403,3837386691975114776650),(404,10552519480646496935958),(405,11437499272096421175334),(409,995413729243398294),(411,136353804386393),(415,576493741612089370),(417,136903761952921),(419,9187577548526832779416),(422,10551803352778528759833),(423,12765561280206010277919),(424,28455182449),(425,579421830598381365356782805023),(428,35063091988392191936053318),(430,7969961830324536705174),(433,252231819058208793),(435,138553096110173),(437,7583834172),(439,13355929156955920621615),(443,4722884429816101527578),(444,10552591572333919191146),(445,25841342079002),(446,1094495120471548054),(447,34760233285634986286137366),(448,175929981149239),(449,157236270161951),(450,284758853980834210783664201807),(451,157236001693727),(452,70374046031894),(455,61479310120983581885907971940762877992),(471,1121528812863496361),(473,1121515068766822581),(474,1121529364297031849),(475,12618662937388286410774),(476,891425031574052344718489354278),(479,132506654736553),(484,132504641470633),(485,9187528003982458257580),(486,1094503917571219657),(487,1616822506151526422),(488,132502963200105),(498,963870386419859479),(511,1121528812594921645),(512,1139531665762648237),(513,1121524415823773900),(514,1135039612953886924),(515,16913465473),(531,31133086873885328309346326),(533,134704335896755),(540,9298023770806375309376),(541,16913006721),(542,128646820257835),(545,4427745561524495286324),(546,1121528812595060909),(555,76473745663681218024767700),(557,34760454700612563551961138),(558,8597218685024632193230),(559,1135041812513890484),(560,132506923385005),(562,1139544311555596466),(563,29058392086),(564,23018594326),(565,1085473625149415592),(571,1121523865061097589),(575,132504104632497),(576,5050921696969480116896856934776984),(577,15200693646216236204092),(578,25841342078998),(589,1121502422503882920),(590,3121280),(591,8486484144393913065499),(594,4722848400468722704410),(595,1058466323519627465),(597,213856219643910),(598,120410415939723),(599,213308745809960),(600,222652312666118),(601,224851335921670),(602,224853617901608),(603,21139677226),(604,34760233285631686878838810),(605,31133455732197912253612054),(606,3514655),(607,3547451),(608,136905372336297),(609,1441222253865263145),(610,1121514518809747640),(614,27381104716),(615,2332742055024220923773504356761679),(616,220455571390504),(617,1121529913448792245),(618,9335174031210683621558),(619,3252597),(620,1139547611231617208),(621,1139539913106628796),(624,70375656841263),(625,3547439),(626,8590188570),(627,157234122448925),(629,3800277004654618165270),(632,3547447),(633,26038927436),(634,307042983687456023622700843014),(635,120410617782426),(636,175930249584699),(637,977399328853729337),(639,13208332681418425950255),(640,1950106471098474522),(641,1441220604597854264),(644,128655343083563),(645,12765561280205473407007),(646,12618090910408166268950),(647,3547457),(649,8929206034605582499975),(650,26642907212),(651,3318099),(652,139102986313901),(655,104576031414278396255133725),(656,3481935),(658,108202661326189092844003375),(659,2842967),(660,3449175),(661,13208386729564038815782),(662,12655551931824233791558),(664,9187573055923462799541),(668,3514715),(669,128654537875499),(670,3948017612972643049498),(671,11437373169657520209951),(672,11806492703664504242205),(673,195164521971718),(674,32342381650910976496230442),(677,11585073225236054728730),(681,1121528812863414441),(690,9003105606939157643476),(694,35063091961341453690814502),(695,287236849716500806075570118703),(697,9187568539678377894089),(700,132505983885488),(706,118761685901447),(707,3449191),(708,4722848418613416312911),(709,9335169526511208865992),(710,74960116142588953339854878),(713,3514711),(714,8389140539),(716,108202698242195238399959087),(720,8707921672960638042284),(721,11585118260681968443421),(726,409860004838195231),(736,1139543762806513837),(746,8634116679520659103951),(764,9150620988537844391975),(765,10552672617331841228831),(767,13355924648408021327914),(785,139104395591853),(795,139104396075184),(812,9335169527061702738093),(814,1094495120471548102),(815,8560329695527896989854),(816,2941231),(819,8486340029205837258813),(821,103367400738063698075312153),(822,119311441690777),(823,139101174472872),(824,9187577554022981533865),(828,11437499272096421175318),(829,3481959),(830,136901614297260),(832,1058466873409683663),(833,13892149319),(834,127008023109834),(836,3547423),(837,1360143716006092842),(838,1139547611231748280),(839,9187564043226314096814),(842,166033168457775),(843,233653402034223),(844,981870484633411611),(845,7342831510231565632045059540516911),(847,166033436925999),(849,1634837454752464918),(850,837771247731761298),(851,139104596893867),(852,32644945174211963790901286),(853,1139547611365474472),(854,139104396075240),(855,76472675527300427052957836),(856,1139547611231568050),(857,1139543212648317130),(860,1292596872448065586),(862,3416379),(865,32341865070001724391252008),(866,1139531116141191322),(867,3481903),(868,28521652262),(871,9335174027362258354361),(872,1139543212782157992),(873,2810167),(877,139103053766856),(878,3416445),(879,1121530462063755417),(881,18136064257745605194104854),(882,1139547611231699122),(883,1094504467595583658),(884,3416411),(885,4464359791307088150553),(886,127008023109774),(887,1139547611231748312),(889,2744607),(890,16644964481),(891,139104395829424),(892,16644571265),(894,132506990420141),(895,8486484121853924925523),(896,1134992872366907451),(898,8633787858466026315806),(899,128650578813027),(900,1094502817254269129),(901,119857236664347),(904,16174620839),(905,8590188566),(907,129206173802669),(908,355825057190371354),(911,11806492703664571342873),(912,3449203),(913,1085496716705767594),(914,118211392684167),(916,8486484158686758821927),(917,1121523315305357481),(918,35063091961344752762634262),(919,134703060787329),(920,34760565381055563587575855),(922,11142887389289425362991),(923,9298275992726473170974),(924,3416435),(928,83571004350519),(929,70374851567647),(931,1842040971433844776),(932,13651153631026661179442),(933,13208337187768711438383),(934,24360902698),(935,70126220951324129169359015),(936,1121530463808970936),(937,990912328639144095),(938,1139531116342476954),(939,11806479223652350386231),(940,1581102),(943,1121529912375124149),(944,1441222257623441463),(945,132506923311277),(946,1139543212648317098),(947,1085484072120484009),(948,8120705079),(949,139102985822269),(950,1139544862318485724),(951,7084261359569871495198),(952,921139219441970303187357696050),(953,1139531116342493384),(954,139102986346675),(955,111834973357749775526150194),(956,990912328639144083),(957,3481963),(958,1666466566462398514),(959,139104060407989),(961,1139547611231649980),(962,3416427),(963,9335174027911947329752),(964,35063092006408789468790858),(965,8670987648569691291822),(966,132506990731465),(967,132505983983792),(968,70373106745400),(969,1139543212782420168),(970,1139544860841803964),(971,1139544311153205436),(972,11142315362309506523183),(973,1139547609218121885),(975,129206173704365),(976,7084252354570109820987),(978,121510599164104),(979,118211594494102),(980,129206509101195),(981,626472924403067052012930293960),(982,119311240364231),(984,9298280542513307254996),(986,468430992672415782),(987,8634112159971199967296),(988,1616823056242884630),(989,136904768684149),(992,1139544861981777981),(993,136905573728361),(995,9335174031207529119901),(997,133605831188693),(998,129207314800838),(999,1139543212647915689),(1000,37480832969660159670714408),(1001,132506990280809),(1002,13429788193594314154028),(1003,8634067138824709456076),(1005,1135037413930541228),(1006,7505387856700126030729720984199195),(1007,1085497268072095913),(1008,136905372786864),(1009,1139547611097522349),(1010,9298280541963685781725),(1012,7261399777570449922909246547361830),(1013,1040449725517127830),(1014,1139539913509396685),(1015,1139539913509298381),(1017,1139547609419391129),(1019,13893189767),(1021,8486475169637500305608),(1023,133605831123122),(1025,136905372827817),(1026,8560329705974331457736),(1027,1121530463808970968),(1028,1139547611231781084),(1029,129758144356491),(1030,94904624852840169098043423),(1031,1058472370632253645),(1033,1058466873409683661),(1035,1121530461929537689),(1036,16175169641),(1037,576517380843626538),(1038,8707921672962785788108),(1039,8671005662968670707912),(1040,1121528813870317752),(1041,136905372827879),(1042,134702188298408),(1047,76473450479738993235148974),(1050,1085496717645291693),(1052,1139540462795194525),(1053,10552519497145816154170),(1054,1878060425422848074),(1055,139104395698349),(1056,1824007880823758854),(1057,8486466158039729242251),(1058,579425459663930110101102878920),(1060,1139547611097522381),(1061,1139547611097555175),(1063,98967926169768),(1064,9335174027361318961352),(1065,120960976576587),(1067,128105185681579),(1068,108203104088588605979025455),(1069,9335169527061703000269),(1072,972895731106177177),(1073,139103053611165),(1074,10552672637127211860092),(1075,8929206035155875692742),(1076,1085494518957662409),(1077,1121523315976626377),(1078,9335137998014275797193),(1079,9335137998015349399721),(1082,1085496717980950733),(1084,851282595832750218),(1085,127008761258150),(1086,8855473044873370263623),(1087,76473450479738993033724076),(1088,1139543212648243401),(1090,8929215044004330766538),(1091,9298140900131283918875),(1093,8929264583050610270409),(1094,1135039612953878729),(1095,118761684885527),(1096,9298212957725321977899),(1097,599233709292125307270466224332),(1098,1139544862318362829),(1100,136903762043084),(1102,8560329705974532849870),(1103,1139543212446720173),(1104,9298280542513911234761),(1105,1139539913106604205),(1106,1121523865061171353),(1107,9187564043226314375342),(1108,1139547610493149365),(1109,1139547609687875765),(1110,9335151511563211866289),(1111,1139540462862180509),(1113,9335174030111171870889),(1114,138553297944777),(1115,1139544861915488429),(1116,132506654875817),(1117,11142887389284056653871),(1118,9335174031209609765079),(1119,1139544862318100653),(1122,76473745663681217957617864),(1124,1139531116342124698),(1125,1035947225669820618),(1126,120410416210059),(1127,7084401006901038776476),(1129,9335174029561080512725),(1130,119311173255368),(1131,8523368657784717525126),(1132,986399382491603098),(1133,8633490607694869159962),(1134,76473450479738995181469900),(1136,819750800968704143),(1137,121510599155912),(1138,102266997989527),(1141,1139543212648243404),(1144,851282596369686674),(1146,1089990971155439762),(1148,1044962120431968425),(1150,100067437764751),(1153,8966104026902922125513),(1155,1139547609419415733),(1156,1139547610761625781),(1157,1139544311153000629),(1158,1139544312226742453),(1159,1085495068377907400),(1161,70730278001255868154872008),(1163,9335174030110165246157),(1166,1612413468148555814),(1170,133605831155925),(1171,1094503917571219669),(1177,136903762042904),(1179,13651113095330338922551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b60bf858b1089 0x10ec15288eb00bd 0xaea0b4c05b005e 0xc421d8843122e) (w 0xbc02d88e300ae 0x1b402f8169007a 0xf4018843b02d2 0x1252018c05b00ae)) (q (w 0x9ec18b875100a2 0x17c41188e307f6 0xf4017843b0df2 0x189c017c03100b6) (w 0xc7c1f4852c8063 0xf61c6827f070a 0xc840c683090a29 0x3fc0cc877103fe))) (q (q (w 0x179c2b0816f09ae 0x17fc097813307de 0x151c29c87850e72 0x10ec23e839d0a9a) (w 0x17c20486f908c6 0x1461c680310542 0x15e17481870971 0x16e09a812f09e9)) (q (w 0x1b610287c10641 0x15742ad84bf0a72 0x11f402b805b0bfe 0xc3420f41698542) (w 0xb942ab85450e42 0x12ac02d84f30bfe 0xa040b480ad0156 0x102421d847d00a2)))) (q (q (q (w 0x1461c6803100be 0xd2c0cd830d0f11 0x5a61ea85570e42 0x1b6056813500d9) (w 0x45a02bc0ab00ad 0x1334172818d02d2 0x1b402b84b30afe 0x14e41cf839d001a)) (q (w 0x155c2ad84bf0b0e 0xf1c02883d50aba 0x104c20783b108da 0x18b444c82bd07f6) (w 0x10ec23e838d007a 0x1be4231805f066a 0x2252006c0310542 0x24942b28899002a))) (q (q (w 0x18c400686430892 0x17c37c802f0876 0x71414e8472801b 0x1b9421688c500ba) (w 0x27c2e140158892 0x179c12c85d901e2 0x18b424a80c906e2 0x3fc44c80851152)) (q (w 0xff41fd81cf0246 0x54207841508e6 0xe5431e863f001a 0x10ec37c805f03ee) (w 0x1b6c48b8912807b 0x224c244803c80a3 0x9dc14e80e1067a 0x3400a805104ea))))) (q (q (q (q (w 0xbc21d863f072a 0x7dc31e805f0df2 0x18c40e38396801b 0xb1c36d849307be) (w 0x245c236836506ea 0x220447583f10d5a 0x17c37c843b001a 0x200c23680b0801b)) (q (w 0x5602f86f9081e 0x17641f284690271 0xf6316824f04a6 0x14622484891125) (w 0x2264316827f0079 0x180c00a83fb0686 0xcd421d863d001a 0x36018805f0df2))) (q (q (w 0x84430181330d51 0x1409f830106ae 0x59c2f381130006 0x9ec14c83ad0202) (w 0x12540d083150862 0x48c33e808501fe 0xe2c1cc84490d1a 0xfec31f8899113a)) (q (w 0x208c0a986ad07d2 0x10ec00683bb0fc2 0x3602f86f9005e 0x17407f81e90d49) (w 0x10ec372842d0342 0x60c2b640158df2 0x10f4102403d8212 0x17c21d8213105e)))) (q (q (q (w 0x12ea036c60302b2 0x18f40eb838d0212 0x2ae2d885f10c7e 0x13141d181cf0f71) (w 0x185c3fd8109071a 0xbc30c8399114e 0xcb413e85e70832 0x2c6006832f00d2)) (q (w 0x201c064c45d08e1 0x4d641187fa81e3 0x21b444580ab0161 0x9642f381350157) (w 0xcb413e84190876 0x218401785f100d2 0x2c6006832f0116 0x9f420c80ab0875))) (q (q (w 0x17c41978069065a 0x2c43c985e7001a 0xcbc229808b04b2 0x1be431680f110c2) (w 0x34017843b05ce 0x22e1a482e300be 0x20d41f18007056d 0x1db43538253038a)) (q (w 0xe540d080ff07e2 0x10b41e383bb0862 0x190c26c86ef0892 0x2ae006802f0876) (w 0x17c1a4808b0df2 0x1dfc120408b85c6 0xfc43eb41358876 0x2cc09a813f87f6)))))) (q (q (q (q (q (w 0x10ec017835f0ea6 0x4d61c6803c8167 0x18c405980e10db5 0xb8c04586f90876) (w 0x1b6c1e2878700be 0x22c37c86310166 0x17c006843b05c6 0x1be400681ca8117)) (q (w 0x2cc36d80e10876 0x2ce21d86f900be 0x18f421b838d0f11 0x9dc181886908e2) (w 0xe64321863f07d2 0xa7c37c800d0dde 0xfc41fd82b9000e 0x11c20b4c02f0876))) (q (q (w 0xfec0b4827b08a6 0x5ae21d86f9001a 0x2f424a88cf08f5 0x3413d86db08a6) (w 0x10621d80410df2 0x5fe37c800d08e1 0x18f42f8856f0bcd 0x21a42a9860304b2)) (q (w 0x122402880ff017a 0x9dc0bf843708aa 0x190c1cc816b0082 0x1be4006802f0dde) (w 0x18fc1fd83fd07d2 0x116a020c43b07e2 0x18b4301827f0306 0x190c455838d0be2)))) (q (q (q (w 0x3fc31e825705da 0xeec13d86db118a 0x1041d883c5078e 0xff41fd83f10c7e) (w 0x10ec37c808b00be 0x8407440418166 0x8041cf83db0092 0x12fc33d877b00da)) (q (w 0x107c09985750ae2 0xe340a186030bce 0x3fc109823304b2 0x125c32184370c7e) (w 0x18f444a88750efe 0x214436d88c5072e 0xec41e283c70776 0x105a024c43b0df2))) (q (q (w 0xdb4036c497029e 0x12420740bd8876 0x17c04580b30082 0x126207805e8083) (w 0x114c059c29505fd 0x10ec40480e98922 0xf14020800d005e 0x1be402f80490776)) (q (w 0x1364042816282d7 0xeec0b583110166 0x10ec02483c5078e 0x1be402f800d005e) (w 0x5426c40498082 0x5637c800d0876 0xe740c682811081 0x111c2c385390afa))))) (q (q (q (q (w 0xf543c485570ab6 0x180c00a8643071a 0x114c18881991156 0x3fc31e8395060e) (w 0xf141e383bb04f6 0x17c21d847d0762 0x18fc15086f908c6 0xe343dd8788810b)) (q (w 0x3437786430542 0xbfa059c43b0df2 0x5141d3827b0512 0x1bbc1cc80b30c7a) (w 0xfec1f8863f010a 0x10ec02483e907fa 0x1be4045805f001a 0x229a024c0410c62))) (q (q (w 0x208c1f8839904b2 0x2ac20c800d0876 0x17c02086f90092 0xb1c4018296810b) (w 0xbc21d83df11ba 0x1f4c1ac416b8df2 0x10dc07f827f029e 0x125c248877f0c5a)) (q (w 0xe34045843b0162 0x10641cb816b0c7e 0x12405580850c7a 0x200c02f80410df2) (w 0x11c20c3c05f0df2 0x18b421b84cf0762 0x61c1b280b105f6 0x5ac31f82a1071a)))) (q (q (q (w 0x18f4318808b001a 0x2ac20c8085072e 0x17c02086f90092 0x9fc078862c8163) (w 0x10dc2ab8587073a 0x2cc3c483d50762 0xfc431f82a1071a 0x21431e80b107d2)) (q (w 0x10431880490156 0x34017843b0df2 0x2012020c08b00be 0xff407040498776) (w 0x340ed805e810b 0x18da045c43b0df2 0x22a444980ff0a32 0x9d413b83c508ae))) (q (q (w 0x154c045843b005e 0x2ae02f800d0df2 0x114c1fe80bd04f5 0x10ec454847101fe) (w 0x17c00686f90aa6 0x1ab41fd80508163 0x201c0a283bb1046 0x62442981c080a3)) (q (w 0x132426585290a42 0x1c62059c38700ee 0xd6c3aa829f013a 0x3c61f887aa817b) (w 0xd84344809d01ad 0xc9c1ce829f0a9e 0xe5c078863f071a 0xec405e88c50c86))))))) (q (q (q (q (q (q (w 0x2cc2f880ab0162 0xc74028863d04fe 0x1be402f800d005e 0x1042ec843b0116) (w 0x9ec1fd829680a3 0x2c41dd845d05da 0x342a9808b005e 0x2ae21d86f900be)) (q (w 0x22a407f83fd00d9 0x342a980ab078a 0x22c21d86f900be 0x702036c0510c5a) (w 0xcc41b0827d053e 0x35406b8069013a 0x15d42b886890a42 0xe34359863e8157))) (q (q (w 0x180c12888a70c7a 0x107c211838b0306 0x1be402f800d0876 0x34065843a8163) (w 0x18f445987068167 0x94411988a701fe 0x1be402f800d0876 0x223c21140bd8716)) (q (w 0x1de414240cb8412 0x3fc20f81f305c6 0x60c3018233017a 0x1b42f881cf0196) (w 0x3402085d90156 0x11243218455086e 0x22c028862d0166 0x18fa05ec6f90876)))) (q (q (q (w 0xe5c07882e30216 0x20841e2845d0c7a 0x2ac02f802f08f2 0x10dc00680410bb2) (w 0x18b405984490c86 0x1be421d808b00a2 0xb8c0b480b08197 0x125c1fd813f04f6)) (q (w 0x190c065846f017a 0x2cc21b84530892 0x18b403685f10156 0x17c006802f00a2) (w 0x176421d808b0df2 0xff445740518082 0x154c1c385f080db 0x17c02085d9001a))) (q (q (w 0xa8431f408b8df2 0x14840e086ad0c62 0x10ec13f808b0996 0x1be402f83c700a2) (w 0x47c45983988117 0x18f2055c3c70dde 0x1be4055862d0116 0x22e21d800d00be)) (q (w 0xa8406a86f30381 0x18c42f8863f00d6 0x7cc43385b104fa 0x22cc093847908a6) (w 0x17642a980510116 0x17c1e386ef0082 0x22e21d86f9001a 0xfa4263838d1079))))) (q (q (q (q (w 0x126415083830c86 0x8f431f86030f06 0x3fc39782b31156 0x2ce00681d28163) (w 0x10ec059806d01fd 0x2ce04586f900be 0x2c402f806d0875 0x10ec05983bb0c7a)) (q (w 0x176404586f900be 0x2c602886310082 0xf541ed82bf00b5 0xe343c2828100ae) (w 0x190c263853d0e32 0xa8400a83250152 0x22ac31f83950c06 0x11f407e872f0566))) (q (q (w 0x1042ec84090876 0x18f405880510c62 0x5637c805f0776 0xc9c31680e90ff5) (w 0x5ac31f82a1071a 0xff44048643072e 0xeec31e801501fe 0xbc21d83b1078a)) (q (w 0x22c37c805f001a 0x18b200ac0510c62 0x9f40c682e710ce 0x1bbc32186310e32) (w 0x10ec37c800d002a 0x1c2c06b84c70dd2 0x1042ec80510162 0xa84451863e805f)))) (q (q (q (w 0x11c4229802f053e 0x18c437c800d0876 0xd8a017c01500a2 0x17c430181cf0306) (w 0x22a4455847b0b62 0xbc07f872f060a 0x10ec00a86ef0c86 0x176404586f9001a)) (q (w 0x1c5c04040158082 0xfc406c8493053e 0x14f4263863f0dd2 0xf14431870b01ae) (w 0x17c006843b02fe 0x18c402085d90df2 0x3600a836500a2 0x9ec385883511b5))) (q (q (w 0x1042ec805f10c6 0x114c1b280510c62 0x3422a80ff002a 0xbe045843b0df2) (w 0x17c01783c505e5 0x5437c843b001a 0x54c07f400d8062 0x5640384550156)) (q (w 0x11c41fe82f10d55 0x1b42017c40f08f2 0x3fa018c02f078e 0x2182020c02f078e) (w 0x11d424c81f50622 0xa9c12b827b08a6 0x14601a82d91086 0xde202bc46f117d)))))) (q (q (q (q (q (w 0x12f4363883b0d3e 0x1b1415682d30422 0xb3c431802d00b7 0x11d4229827b054e) (w 0x544006819300ae 0xe5c3b2816f0bce 0x144209814902c6 0xf1c0188041107e)) (q (w 0x16a02fc02f078a 0x218c016824f032a 0x114c13d82a7059e 0x11d2016c163001a) (w 0x54402f802d00ae 0xe5c3b2816f0bce 0x144209814902c6 0xc4020883f0012))) (q (q (w 0xb601783c5078e 0x95c028c2c702e5 0x124c24b845304f6 0x17a202bc007078a) (w 0x1b1c39a860509c2 0x15c2f3800d05a6 0x1d940b7802f005a 0x52441f8163072e)) (q (w 0x15e01884130082 0x114c129805104f5 0x1c02b8493092e 0x5bc01783c5005a) (w 0xc4020883f0826 0x14640ed80b8805b 0xe5c3b280030fee 0x104c0a4883f02c6)))) (q (q (q (w 0xe0188041005a 0x94c04780c30175 0xc4412881410666 0xfec1f8840d020a) (w 0x22ac16f81db10c6 0x68407e802f078a 0xc22a84750352 0x3438985d8805b)) (q (w 0x1414132869a8063 0x179c149821f0f0a 0xccc034803104b2 0x12540ed83110282) (w 0x11d40d481cf001a 0x9ec20683e908aa 0xb41f883c507f6 0x11d40d6802f0006))) (q (q (w 0x412016c00308aa 0xb43c1848110c6 0x11d40d481e50f2a 0xf1c00184550fe6) (w 0xe00a802f078a 0x5619480470c01 0x1d9441a814b092d 0xc313402d87fa)) (q (w 0x108439082908007 0xc62c98188805f 0xa4a005c00b0505 0x9442f3404185ea) (w 0x1460068264808f 0x6a40d7405784ba 0x17e0f584d280b7 0x120a040c77b05a5))))) (q (q (q (q (w 0x22e1f584a1043e 0x832047c34309b1 0xee2055c0fd08aa 0x23f416d40b1836e) (w 0x91c00640b38756 0x2ee04f837a8173 0x139205ec49d090d 0x3403f40c3813e)) (q (w 0x2f2065c25d0432 0x3414940bd8436 0x20604083da81b3 0x3a630681d90bf9) (w 0x3c60aa848f0fb5 0x17c2085c69705a5 0x60c185413f8ed2 0x51647580028283))) (q (q (w 0x18da07ac3f301e9 0x5263b2887f0292 0x54624b814b07c1 0x2a0abc157092d) (w 0x35a005c25d001a 0x7440ea8217014e 0x51c03f868900ea 0x97400682830e26)) (q (w 0x4e0358012814f 0x11e20b4c7cf0c6d 0x5ae23984530f5a 0x171a017c38d005d) (w 0x3415640dd81ba 0x189c11285c282e7 0x180c318863f0c8e 0x14ec301417f86ce)))) (q (q (q (w 0x6360ef85d8830f 0x18720c9c4491159 0x3430c8617005e 0x5c61e38170805f) (w 0x104a0cac36d10b5 0x112421641998a32 0xe08a80028337 0x51204dc7ed0135)) (q (w 0x341314145822a 0x128c05e41a984ba 0x12541658162817b 0x6be3b785cc835b) (w 0x242a043c08707b1 0x239421841b7846a 0x104c42b840e8383 0x17ba0e2c17d07e6))) (q (q (w 0x8820e3c5af00d6 0x16c432281dd00d6 0x17820e5c5f10bb2 0x3a42f441af835e) (w 0x1e0c0aa880881d3 0x74e27c864682ab 0x1c042de822b0c1d 0xf7c0a683e683b7)) (q (w 0x70c3698188829b 0x79643e862883bb 0x22141f183f71131 0xd6c1b0830f0056) (w 0x21e41f1402b856a 0xac15483f7092e 0x238c3cf402b86da 0x7a618a890e83cf)))))))) (q (q (q (q (q (q (q (w 0x62a0fac341065d 0x2354218418b889a 0x7fe07f84510eea 0x218c13d83fb092d) (w 0x82602a8196840b 0x18642fa87610ca5 0x28409b85bc841b 0x49a050c6990c02)) (q (w 0x1dac14741378892 0x83e39c86bd0a96 0x1a1416d802911ad 0x149c19140298b0a) (w 0x12ba108c2e70a1a 0x4ae0e881d50256 0x602112c1311035 0x4641cf407380e6))) (q (q (w 0xfe40a841198236 0x3d613c80f48237 0x1e0c26c813701bd 0xbbc19d832e81bf) (w 0x5461b98796826f 0x18120c0c8b908d5 0x23aa115c607071a 0x1ac0ef4195832a)) (q (w 0x37e0aa80de847b 0x23e224808f068d 0x90649383cd04f5 0x17f4006810b0c31) (w 0x16dc33585e084a3 0x966317865b0c72 0x191a0d6c4490359 0xea212ec6030b2a)))) (q (q (q (w 0x238439242638e9e 0x238a071c0e301ce 0xb5c01485d5079a 0x2182073c0010516) (w 0x70423a42658682 0x706177844b065e 0x118420981650279 0x59639182a507e6)) (q (w 0x110a140c3c705f9 0x2341eb804b0836 0xa0c25f83510ef6 0xb0c10d808b061a) (w 0xb0c36183eb017a 0xa0c287850303aa 0x2f410d808b061a 0x7ec0df408b87d6))) (q (q (w 0xa0c278806b01b6 0xa3401d82dc811b 0x49447c403b855e 0x6fe16a8242817b) (w 0xa20fdc29f0fb9 0x6b432140298516 0xa1607586428487 0x40a144c3710d5d)) (q (w 0x740c641038266 0x7ac0d9401d8bce 0x16c403783b6831b 0x179c0c3848480df) (w 0x341238508830f 0x1a2c33088588367 0xa56063800c851b 0x176214bc7c30519))))) (q (q (q (q (w 0x3403b82a3849a 0x24c2d842a5852a 0x93413785d900d6 0x1a400682490be2) (w 0x5d407f81a1034a 0xa8a049c00d02ee 0x91c0068159030e 0x18b2049c00d0126)) (q (w 0x24c0884187870e 0x6440c986f4854f 0xa9c12388ad034e 0x24e00682490126) (w 0x7c41eb83e50d45 0x10b4047838b039e 0x15402e83e90666 0x11243c181ad02c6))) (q (q (w 0x17c40558191031e 0x91c0bd82490dea 0x64e31f800d049a 0x10b407f88b90729) (w 0x9240c7805d117e 0xf24412418f801a 0x113c13d841307fa 0x6cc0c98093031e)) (q (w 0x18b20c7c00d048e 0xf5c073855d0a02 0x1f2c050838b072a 0x39e13d86db10c6) (w 0xa9e32e82c90001 0xd5413f82d70c4d 0x18b42b2807703ba 0x10b408482e3054e)))) (q (q (q (w 0xef414d83950c7a 0xfa40738277082a 0x69c3ba84930f1e 0x24c0bd86f7031e) (w 0x9242f8863f048e 0x6cc0c981150bb2 0x2162073c00d049a 0x18f41d88109079e)) (q (w 0x9242f8887b082a 0x14a412c418f801a 0x16c419b84c90dd6 0x218c04b80150142) (w 0x18b403b818f0db6 0x15e43c781130666 0x6943ba800500ba 0x65c10480fb0342))) (q (q (w 0x39c32183990322 0x64c08a85f10bb2 0x924123824d0c7e 0x5ec0d98159001a) (w 0xd8c14a40058126 0x5ec0e781f10b62 0x3412685d9080e 0x10a41cc4015800a)) (q (w 0xcba049c68f0ea2 0x18b41a086df0856 0x1a403580770b62 0x54049863d09d6) (w 0x5ec0d981590492 0xa542038111048e 0x3412680050bb2 0xd4c04a8186800b)))))) (q (q (q (q (q (w 0x6cc10084fd097a 0x180c0bd80050426 0x17c42ec805500b2 0x8bc11d88f10322) (w 0x140d1800d0492 0x42416a863c802b 0x84c0fb8027048a 0x3fa02ac295080e)) (q (w 0x42411b863d1172 0x2e4301802700aa 0x5ec0068015052a 0x18fc00281a30426) (w 0xe5433880fe802b 0x174224819b004f 0x8bc11c88f10322 0x3412486f50222))) (q (q (w 0x93400a40558346 0x16006800500aa 0xeec347805f0731 0x60420a40158492) (w 0x166126800c80ab 0x157429583d107ad 0x190c1c680d10a9e 0xa54084863f0366)) (q (w 0x17e22280fe80bb 0x10bc3ff84c1089a 0xe542038005001a 0x17602e80938736) (w 0x190a04bc23d0b61 0x63421b844d026a 0x2ec2e1809700c2 0x5d407f80b90c06)))) (q (q (q (w 0x34084805d02ee 0x101c31f80050366 0x17602c85d9052a 0x341dd801500a9) (w 0x156134800c802b 0x105432183b10a55 0x137c2c380550126 0x18f4084805d02c2)) (q (w 0x56431f8407002a 0x190a00ac1b3052a 0x116424a4055886a 0xfec07f827b046a) (w 0x2ca02ec00d07fa 0xa1c0db84150732 0xff402e80ff077a 0x3412488b900ce))) (q (q (w 0xf5c1c6864280c3 0x19c07f83e9036e 0x19e006817702ea 0xfa41d08683010d) (w 0x19c20a84130762 0x137426f87850b0e 0x18431e810902c2 0x542f8863f0366)) (q (w 0x186313800d0492 0x343ef877f01fd 0x19bc006405d80ba 0x17c40c184ea80cf) (w 0xd3a049c00d0492 0x18b427e82e70a72 0x25e31880e3101a 0xef414380b30829))))) (q (q (q (q (w 0x56404b82490db6 0x9242f8818306ca 0xb041394097801a 0xf5c1ed8421084a) (w 0x153c2ae85750746 0x24c068807700ea 0x25c31e8109071a 0x3412485f10306)) (q (w 0x91c30140758c4e 0x10641cc80750127 0x1764030863f0366 0x1d6006801500b2) (w 0x10bc23284890405 0xa1c32f4097801a 0xfec188827b077a 0x80a050c4930862))) (q (q (w 0xe54050848908a2 0x16403a8643012e 0x189c002815900ce 0x1d6030800d002a) (w 0x1f7c07884890141 0x104a04bc00d049a 0x25c1ca842f0912 0x104a04bc00d02ee)) (q (w 0x32050c00d02ee 0xe3405f40b39172 0x2cc31e80b98212 0x9242f8863f07d2) (w 0x1d404b8643001a 0x1400a862700c2 0x1d405081590366 0x143ff876680c3)))) (q (q (q (w 0x2841fd800d02ee 0x1d61cd8395002a 0x3403a88b90c79 0x2e41df863c80eb) (w 0x2841f480750c86 0x17c431f81b302ee 0x62203ac00d0492 0x114421982e3054a)) (q (w 0x16641d8889f01fe 0x18c4189862d04fe 0x137c15085290b0e 0x2e40b080870c86) (w 0x6cc1ca863d0212 0x17c431f8061000a 0x5400680750492 0xf5c1c58018810f))) (q (q (w 0xef40ae84dd0f0a 0x92431f81b302b2 0x25e043800d00ea 0x17203dc2a100f5) (w 0x1ec31886db0b82 0x18fc03081b30832 0x25c03a800d002a 0x5d437b405d810e)) (q (w 0x1ffc232827b01fe 0x1d341eb407b801a 0x174321807b0716 0x18fc00281b3012e) (w 0x24a02ec01500ea 0x218c19085c30146 0xcc318849706ca 0x1e340068115121a))))))) (q (q (q (q (q (q (w 0x19c0ba80ff0c7e 0x20641464033801a 0x17c431f80330c7a 0x57426e86e90492) (w 0x3fc48686430366 0x18402e83e902ea 0x54006807500ce 0x5602e83e90826)) (q (w 0xb8c1c5841d00a9 0x1560d984b68067 0xa5a02ec2350155 0x1cc401e81cf086e) (w 0x100407f403d871a 0x21ec1e1886304f6 0x7405781010752 0x6cc0ac82490f36))) (q (q (w 0x3412685d900ba 0x27c130401d802a 0x1ac00e85c3069a 0xe6412685d90366) (w 0x91c30186430306 0x984273401d801a 0x16c407785c3013e 0x9342ec81b3003a)) (q (w 0x91c30186430306 0xdc42e1401d801a 0x146404f863100c3 0x1af407f8207101a) (w 0x57413184dd0786 0x564124803d0c7a 0x9342ec805d0366 0x180c32181830732)))) (q (q (q (w 0xf600a800d048e 0x18c41b881570511 0x81c40685c3013a 0x13a425e86bd069a) (w 0x16c4035867909de 0x73c0f781f101fe 0x60c00e803d04e2 0x180c02e81b30c86)) (q (w 0x3412685d9048e 0x5b4316401d802a 0x11c42948335067a 0x9ec1eb83c10aae) (w 0xe541f482e30622 0x1ac43c181ad0716 0x7437281630892 0x93400281b30bb2))) (q (q (w 0x7614a863f001a 0x9e3728449004d 0x180c0c180550401 0x140d980270c86) (w 0x8bc11a82390426 0x1614a800d003a 0x44400280150de9 0x1c841c74005802a)) (q (w 0x7614c83ac802b 0x83a013c2470b41 0x100c1cb403d86ca 0x213c1f183e1058e) (w 0x12242468271024a 0x34088845509b2 0x15623a8319000a 0xf7c07f875f072d))))) (q (q (q (q (w 0x9ec1f982c7106a 0x1541d78821078a 0x11d4002800d0632 0x1d7c1cb802680ab) (w 0x14101805d81fa 0x208400683af02b2 0x3fc1d9827a80eb 0x1d41fa83f300f7)) (q (w 0x1400683af078a 0x3fc092827080eb 0x1400683f90916 0x8ec02640878222) (w 0x11542298087092e 0x11d402a80750222 0x13600681f1114a 0xd041e1880f05c1))) (q (q (w 0x18c202ac0050686 0x190c015818306fe 0x9c1c580550d1a 0x180c19a81f101fe) (w 0x17c412685d900ee 0xfdc12483410c5a 0x56400682470686 0x9c2015c111000a)) (q (w 0x15611c849703ce 0x15401582351211 0x14088834307ee 0x1341a2800d03e2) (w 0x15613f84268057 0x189c02a88230c79 0xd0c03b83f301ea 0x18b401585d9052a)))) (q (q (q (w 0x93402683350682 0x18f2015c00d000a 0x1f84069862704fe 0xa941a1809f01ea) (w 0x9342ec86030b86 0x3bc1378005048e 0xd0431683350056 0x844318404d801a)) (q (w 0x6b41b286db0c86 0x170c1a1807709b6 0x17c408886030bb2 0xd141a0862d009a) (w 0x91c1268249066a 0xac077826b000a 0xfe41e5404d801a 0x4a41c583e102fa))) (q (q (w 0x1af439c82070842 0x139c32184c70306 0x241c26c8453013e 0x44430185d90b86) (w 0x91c12682490be2 0x229401580ef000a 0x7c40268475086e 0x82c03d4075801a)) (q (w 0x5841c5812902fa 0x132c2c386c7073e 0x18f427381090992 0x176414a86030b86) (w 0x1d41d78821078a 0x3bc02688a50762 0x91c12681f10056 0x9ea015c005001a)))))) (q (q (q (q (q (w 0x4543af83b31142 0x19ec48e820a809b 0x70c27584ed0252 0x3fa03ac109000a) (w 0xebc002804d0ec6 0x17402f404d801a 0x341d781590736 0x1402683f304f2)) (q (w 0x7241dd87b080bb 0x13413c805d0c7a 0x140ac800d022a 0x73c1c5872c809b) (w 0x11c423c8019086e 0x176006872b0492 0x17e00682670d9d 0xf7c194838b0d71))) (q (q (w 0x136c43186db058e 0x241c21b80ff0472 0x9d41fb805f08ea 0x180c0c1805d0e56) (w 0x1426a8643048e 0x9342ec806b0222 0x1342f8802b0b62 0x17e0ac800d0492)) (q (w 0x114c1d988b701fd 0x17402f83c104f6 0x135439586430306 0x180c088800502b2) (w 0x9342ec806b048e 0x34124804d0be2 0x126a02ec02b0b62 0x3445b8475024e)))) (q (q (q (w 0xf2a02fc111000a 0x18c41b8809b0236 0xb8c196862d05ce 0x170c07586430846) (w 0xe841a6838b04fa 0x19ec25e8739073e 0x70c27684ef09d2 0x1ac1238603000a)) (q (w 0xac2d8824d0bb2 0x17431e810911a6 0x10dc00682490be2 0x134088805f08aa) (w 0x142c318407b8762 0xa7c08d836506e2 0xd340a680ff0b86 0x11e425e853903de))) (q (q (w 0x60c0e1807b09de 0x11542248643072e 0x17431e810900be 0x44430185d900d6) (w 0x14124804d0be2 0x16c4006824d048e 0x4a4275404d8056 0x1ac1cd839707c2)) (q (w 0x16c412485f10bb2 0x3407f800507f2 0x119c2ba405d8222 0x18f400c838b0842) (w 0x1124321818300ba 0x3fc45b843708da 0x444026800502b2 0x176403582470c06))))) (q (q (q (q (w 0x3412485f1049a 0x1e9200cc02b0b62 0x124c24a829d07ee 0x7ac11a845508e6) (w 0x202c000405d801a 0xf7c1f18397027a 0x226447186db07ee 0x11cc1a3829d0786)) (q (w 0x74431405f81f2 0xd340e185c30202 0x10842ba868909e2 0x9c0c1838b072e) (w 0x11b422484890c86 0x1ac301805f086e 0x9242f8824d0bb2 0x7bc07c802b0b62))) (q (q (w 0x134088805d0032 0x340028159048e 0x15d4344821c803b 0xe2c11d84210b86) (w 0x140ac8027092e 0x9342ec806b0222 0x17c412386030306 0x18c202fc00d0492)) (q (w 0xe2c1ee837f110a 0x1ee3168643000a 0x9fc17186810c4d 0x143409c816d0c62) (w 0x4240e184ef0b26 0x18b403d83a70c7a 0x17c1fb889902d6 0x11b422486430306)))) (q (q (q (w 0x180c19a8437062e 0x17c412685d900d6 0x3e401585b10492 0x44402e801903de) (w 0x340028247009a 0x1ac4321405f803a 0xc3c371817b0306 0x170c13d8109013e)) (q (w 0x84c11d83f70c7a 0x1254248829d0786 0x7bc00e805f08e6 0x1764035805d0032) (w 0x9242f881110c06 0x140068247049a 0x66026802b0b62 0x1664313881f00dd))) (q (q (w 0x13b4277867b0b26 0xec414e81090386 0x7ac3a884730c7a 0x190c1da818301fe) (w 0x17640358603066a 0xac2d88295049a 0xfcc44c862d07ea 0x141238019009a)) (q (w 0x154313401d801a 0x6c31e83dd1196 0x2264316801d0482 0x13419a824907e6) (w 0x9342ec806b000a 0x16c40068019052a 0xec43da401d8056 0xe4c31e81090716))))))))) (q (q (q (q (q (q (q (q (w 0xa5400282490036 0x9b4208401b801a 0x1d202ac00d08e6 0xe5c32180270306) (w 0xec41dd801b0c7a 0x140ac801d00aa 0x176403582470c06 0x3400c8295049a)) (q (w 0x18f200dc02b0b62 0x77c0808109075a 0x103c1f9827b0532 0x1ac00d831708da) (w 0x13400c85d9052a 0x34126802b0b62 0x16b43014019800a 0xf8c12385d90252))) (q (q (w 0x654471863100b2 0x3fc48684971102 0x19c1f8863702ea 0x3400286f510de) (w 0x18b200dc019080e 0x121403480770662 0x6c12485f10bb2 0x4a435686b3074a)) (q (w 0xc6413d82c707c6 0x21bc03384970636 0x101c37a83f1001a 0x3412680050032) (w 0x1420383f10f1a 0x9a00dc0190dea 0x340ac863702ea 0x6420386f507e2)))) (q (q (q (w 0x5a4337401d800a 0x6437a8005080e 0x243423f4027801a 0x741cb80270c6e) (w 0x1bd420383f10036 0x1600680050032 0x1d6200cc899120d 0x1fc002c00d000a)) (q (w 0x6e0028712801b 0x760a9853101fd 0x179a013c00509c9 0x1412f402b82e2) (w 0x1563738642809b 0x190a02cc3930315 0x1134321405d85ee 0x19e218864280bf))) (q (q (w 0xe62037c3930c85 0x10a432140758832 0x1fe224864280f7 0x102a043c005090d) (w 0x112c3214093800a 0x26e20c8396812f 0x190a050c0050441 0x1410f40ab9012)) (q (w 0x2ce0028230815f 0xa4205cc0050505 0x1414940bb800a 0x34600282ac817f) (w 0x1622069c00505a5 0x1406d40e3800a 0x39e45e864281b7 0x15ca075c9030c85))))) (q (q (q (q (w 0x1b9432140ef8832 0x3d620c865881e3 0x24207dc1630c85 0x1a3432140918832) (w 0x44e002833e8223 0x190a08ac0050e3d 0x106422f4095812a 0x49638486428237)) (q (w 0x190a021c0050085 0x1f1c32141278f06 0x4e626a8642826b 0x138209ec0050b19) (w 0x141c4414d800a 0x57600284c282af 0x51a0b1c00506ed 0x10642894147800a))) (q (q (w 0x6000864282d3 0x4820b5c0051035 0x66c3214121800a 0x5de377864282db) (w 0x5020bec0050a81 0x140094141800a 0x20600280808027 0xba061c0050185)) (q (w 0x106447a402f8832 0x10600280408303 0x1e420aac1550c85 0x142524189800a) (w 0x63600281ca8317 0x190a0c7c0050e85 0x14106419183fe 0x65600282248327)))) (q (q (q (w 0x190a0a8c1510c85 0x904321408f811e 0x22e002808a832f 0x190a06fc0df0c85) (w 0xdf4321419b8382 0x4de09b8642834b 0x40a046c0050119 0x140854103800a)) (q (w 0x7600e8642800b 0x185202cc0590c85 0x51c30a410b84ba 0x21e36e8086834f) (w 0xba049c2c50125 0x62a0d6c5eb0306 0x84c006418b8306 0x19e0bd80668367))) (q (q (w 0x7820dbc09d004d 0x70603f841302ea 0x1852092c125081d 0x1e342fc41c98ed2) (w 0x94c2f0807703be 0x172430f80cb0c1a 0x5d40b785e70392 0x104c1b883fd036a)) (q (w 0x49436d83fd0c5a 0xff40cc83fd0db6 0x21441e28416824b 0x55407d836d029e) (w 0x179a092c3fd024a 0x5d60b78155829a 0x6620e5c0850db5 0x3d20ccc1cb07fa)))))) (q (q (q (q (q (w 0x4940cc81cb907e 0x3f41198090824b 0x6661fe86fc8123 0x1b6036808510c5) (w 0x216036823f01e9 0x5740e887990459 0x143c27181a900ae 0x187c329864d0172)) (q (w 0x11f407685e70392 0x15e03680c50286 0x54402b878d0409 0x15e1fe823f010a) (w 0x1da42c3874b0c2d 0x15420783b10176 0x19ec06940c58716 0x17e420783b1073e))) (q (q (w 0x1541c580c50c9a 0x5bc42785e70eca 0x3f40da80570c6e 0xff4042806d01f2) (w 0x1dc202ac3fd0dfa 0x12d42bd85510162 0x15e0e881d509a2 0xb446e82d10289)) (q (w 0x11b407081e8805b 0xff40ba841280db 0x84c0c485fc810b 0xff407a809101d2) (w 0x176c132862c8123 0x38c28f82e30dfe 0x1b400140b18c66 0x51c0eb85b30162)))) (q (q (q (w 0x8cc24b849306ca 0x181432485c50c2e 0x1ba4048802d010a 0x1541fe81b5017e) (w 0xe04d81250332 0x171430b821902c5 0x30402b406d893e 0x76405181290eca)) (q (w 0x8640be854b0402 0x26c0a1847d0812 0x2e425f850f0306 0x1b405d87210b0e) (w 0x49402a81990006 0x124c21b81ac810b 0x58c09482130eca 0x21430980a30282))) (q (q (w 0x4940cc83fd036a 0x171a042c0030136 0xb406e4091871a 0xff424980f5086e) (w 0x7640488056805b 0x84c0a581890eca 0x1b404285bf005a 0x60c05d85870e42)) (q (w 0x11f4204809b0006 0x4940cc80550286 0xc3f181ca8007 0x188c0a784930382) (w 0x22001c1b507fa 0xa64044402d8106 0x19e21b806680ab 0x1b60f486ad1169))))) (q (q (q (q (w 0xe3a041c0ad0281 0x1e843104085842e 0xc4068408983b6 0x2240ed85fc8063) (w 0x24603b801a8113 0x6ec0a340a38c5a 0x30625e80d08163 0x3aa062c8990051)) (q (w 0x1741578773094e 0x3860d980fa81bb 0x9ea029c05309ed 0x1f419740e385da) (w 0x2cc03380a081d3 0xa40c087ea80cf 0x9601284ac8167 0x17442fe80c30b7d))) (q (q (w 0x173c06585ba8187 0x30e2f380c30016 0x173c065c5950bc5 0x35c0fe81a881d7) (w 0x2e425e850f09c6 0x2c07540ed82e6 0xdc430a85e7049e 0x92416c80370186)) (q (w 0xac41b08257049e 0x53431e4025804a 0x194a01bc5f10bce 0x17d430c86070eae) (w 0x233401b40c38caa 0xde1588685004a 0xdc31680910be1 0x12b401a85d9004a)))) (q (q (q (w 0xfcc4058164804b 0xde36480d2806b 0x34e08981b901b5 0x17f2027c04f0bed) (w 0xb2054c6130152 0xbe405a402d80fa 0x2d619c819a80fb 0x2aa075c2ab11b1)) (q (w 0x92c0aa40ab87ee 0x7c010808081eb 0x860b785e6803f 0x14940e1817b0065) (w 0x7c06b40338212 0x180c05385f0803f 0x178207cc61501af 0x63c31840fd8ed2))) (q (q (w 0x178c10d813c8227 0x4a62a18390824b 0x179a07ec0fd0ba1 0x3b6301825501da) (w 0x2dc1af80eb01c5 0x38e0978200816f 0x179a075c5950ca9 0x34c0be41038206)) (q (w 0x2bc282809f0432 0x185407680d681a7 0x3b617181fa81af 0x17ca09ec1130c05) (w 0x95409f41418ed2 0x4fe322800b0bce 0x4be09783ed07ad 0x7e41eb87d50101))))))) (q (q (q (q (q (q (w 0x12d42b1857f0ee2 0x2ec3908215042e 0x2741b080a88103 0x4fe09f86148287) (w 0xdc446480ed0285 0x274054809f0b7e 0x1e1405d87210bfa 0x19b41ae409f81b2)) (q (w 0x6c401140a9826e 0x1d4403683430236 0x73c109808908f2 0x208c1f98147001a) (w 0xeec06786ad02a6 0x59c0bc4023827e 0x1b60a987e10e22 0x4fc011807500c6))) (q (q (w 0x47c1fa80fe8047 0x1bc0e28197103a 0x7a40c8405980b2 0x2124036812300aa) (w 0x4440bb81530fc2 0xa0400e40558776 0xd9c0448086803b 0x6ac02880cd0a0e)) (q (w 0x17c02d8473039e 0x5c40bf85e680a3 0x1440df80ff00ca 0xb343f2815301e6) (w 0x101413c882307d2 0x1461dd805500b2 0x16e02f81ed08e5 0x12403d81cd04b5)))) (q (q (q (w 0x2f408e8751002e 0x16c07f81f302e2 0x7432380510682 0x33c0a9888d0fc2) (w 0x4fc02a80590776 0x37a00bc2e10046 0x32200ec0ab1132 0x8e02e807f01ce)) (q (w 0x18fa024c04b0c9d 0x19b4409824b0206 0x170c19787a70132 0x60c3a485a305c6) (w 0x8ec17187768097 0x2742e180611192 0x12c323802709ce 0x60c03480770c5a))) (q (q (w 0x1c8425f80d50c06 0x2ec05c818d097a 0x1914301818301a2 0x12e09e80cf0492) (w 0x12c09e81b70129 0x55c03480770c5a 0x1df4197404b8c4e 0x60c0f883410dbe)) (q (w 0x1ac31686030b62 0x2ec390806900ee 0x692028c01b0096 0x1dc035862d1266) (w 0x144025813d00d2 0xfa025c0c70036 0x2cc0b480070496 0x1dc31686ed019e))))) (q (q (q (q (w 0x1d2003c04b00d2 0x11400480110f9a 0xa2c3768007004a 0x12c03480770c5a) (w 0xe0c2d440078036 0x18b40148341038e 0x31a008c07700d6 0x25c40b4007800e)) (q (w 0x18b41c380c6807f 0x24406340458182 0xb43a0806680a3 0xcd401280c70c8a) (w 0x1743f580690052 0x44c022804b000e 0x3c029402d8c06 0x1741a086ed0fd6))) (q (q (w 0x1443168029018a 0x1c02580cf0492 0x12f40084007805a 0x31c00380d10036) (w 0x1e025802d0492 0x17c400380f50c79 0x53430240078492 0x4617c80e8801f)) (q (w 0x4a403c80330061 0x9fc292819500e6 0x2e427883d30212 0xa8a016c0bb0b0e) (w 0x56c0b64007800e 0x79427f403181e2 0xdc08488ba8067 0xf601e8120806f)))) (q (q (q (w 0x176c3828737126d 0x56412d40458b9e 0xe60ac80388097 0x522028c1590f15) (w 0x564347405382b2 0x16e08785e680b3 0x179a02ec0710bcd 0x4fc07e403b8076)) (q (w 0x1c30a4061800e 0x392032c76900c7 0x184032864d029a 0x11d43be845c80c3) (w 0x61c2ec406788f2 0x176400380f880db 0x8c000406f836a 0x3940374001803a))) (q (q (w 0x2264469827a803b 0x15dc223402381de 0xc340cf80790956 0x70c03980ad022e) (w 0xf4173828f037a 0x185c30981830212 0x2fc23e80070bfa 0x34429c80b909e2)) (q (w 0xe3a01ec0bb0e42 0x3c0c182170d2a 0xdac0ae8147033a 0x2e427180af0a0a) (w 0x1904038c0bb0e42 0x1ea401c829f007a 0x1443f780230c5a 0x11f423183d30136)))))) (q (q (q (q (q (w 0x4d4082402380c2 0xdac0a38213039e 0x37405a864100fe 0x73c04781268073) (w 0xf61b581470426 0x185401c880f0c82 0x74003806f0046 0x118c038402380c2)) (q (w 0x19a01cc06308fa 0x1e425540678682 0x16d4033862d00e6 0x4ac0ca81cf03ae) (w 0x4ec027832b0386 0x18c01c864b0c12 0x2e427884e3036a 0x184201cc0bb0e42))) (q (q (w 0x1c2fe8617005a 0x84c1fb80fa809f 0x192a01ec36b007a 0x18b4027803d0066) (w 0xe4142838b0002 0x161c1e981b50046 0x8e030801d0176 0xe8402083b108ed)) (q (w 0xcc4197827d05c6 0x2e427881c300d2 0x2192019c0bb0b0e 0x2e434480398b2a) (w 0xce1a08032807b 0x106231859500e1 0x8c027c0070215 0x1c34a86168047)))) (q (q (q (w 0x22033c0b909c6 0x61c012807d0076 0x1a242f180d30b96 0x53432740258172) (w 0x193c016862a8077 0xb443f78144805b 0x21d40a2802480df 0x1bc01e859505a2)) (q (w 0xf603080230136 0x180c01e80510071 0x1bc03180b90d12 0xe603080230136) (w 0x1e425581310105 0x16e4019862d00e6 0x70c09581cf03ae 0x193c31d81090656))) (q (q (w 0x60c05c84f109c6 0x180c07280510b2a 0x26c031806f0072 0x16e2019c0610046) (w 0x18b400980690152 0x221c2fd863b01b6 0x1a2431085e3004a 0xb4401a81450172)) (q (w 0x1c03080230096 0x16540314025836a 0x180c01980250073 0xd40a2803a804b) (w 0x18401180e505a2 0x9630180250072 0x16e40eb808d0229 0xce05785050bc6))))) (q (q (q (q (w 0xd630180a70bb1 0x8c04d8053009d 0x74c3014039803a 0x9405785050002) (w 0x603180610072 0x141430184f90059 0xe4012801d015e 0x6000862d00c6)) (q (w 0x18c00083f101c1 0x601c80610046 0x7540e882170029 0x191200ac36b0176) (w 0x540a3402380ca 0x180c30a86410306 0x118c1cd83d3000e 0x212c011800108fa))) (q (q (w 0x5602780010046 0xdac0ae81d10109 0x4e40274025828e 0x540da80010046) (w 0x1edc04f80268003 0x5600080070c32 0x1862007c00f0039 0x1942013c6170f32)) (q (w 0x74007802700e2 0x1c00080b909c6 0x9c3b4865308c6 0x2e4271801d001e) (w 0x1ca2016c0070002 0x41c1f488411072 0x5740b0809301ee 0x192c0a08667028e)))) (q (q (q (w 0x84c10a82170f32 0xb4099818b0086 0x1c0078183004e 0x2bc2b38505036a) (w 0x7400080b909c6 0x19c00e402788fa 0x194402080c2805b 0x2bc28281b5000e)) (q (w 0x9c016801d0002 0x1e640244039801e 0xe401dc1830266 0x740168027001e) (w 0x6ba013c0b909c6 0x6d400380d701ca 0x13ec0144039828e 0x4405b80088053))) (q (q (w 0x1b6c27d85b10b86 0x6d4003801701a6 0x17401485d903ae 0x1d40a381b510d6) (w 0x18c30180390002 0x2e4344806d004e 0x22c323400981ca 0x3ac0e881d90c82)) (q (w 0x18c0a380090002 0x1c12840098c06 0x64a008c0010012 0x2bc28281b5000a) (w 0x14140128650800b 0x2ec3908183015e 0xe6c00284630d3e 0x18c23e80b909c6)))))))) (q (q (q (q (q (w 0x40048027000e 0x1a7c07540058c06 0x138c30180050022 0x1600480010172) (w 0x84c10c81350b85 0x19040a3836b039e 0x8c002860300c6 0x23a002c06304ba)) (q (w 0x68c3ba82430032 0x2607880310342 0x1762008c12d0d15 0x15a00ac01501ca) (w 0xd400a401781c6 0xe340408016802b 0x1e142c380b9097e 0x2ec3908183017e))) (q (q (w 0x39400a401783aa 0x40da83950012 0x73c3a840098046 0x3fc08084550656) (w 0xc03a805b0752 0x1c00480550776 0x180c05c84f10002 0x5aa001c023000a)) (q (w 0x2630c86170266 0x2e42718001006d 0x69a00ac0030c06 0x16403a8111039e) (w 0x1c00180150776 0x8c0028001036a 0x187c21c802e8007 0x4fc0728044802b)))) (q (q (q (w 0xc05d8721000e 0xe0430640198002 0x52012c0070bfa 0x6401281830076) (w 0x14140da80070186 0xc05c84e3015e 0x1a2400f40158002 0x61405040198172)) (q (w 0xee408684b10446 0x1d1c07b84af0aa2 0x141402682270452 0x7e05d8587015e) (w 0x108421b86df030d 0x2ec39080b90d12 0x940dc80d4804b 0x7c0e781d70b52))) (q (q (w 0x10242e7815d0032 0x2e434480af0a0a 0x181c002801508c6 0x411580070bfa) (w 0x394001860f0c0a 0x18b40fa85aa8033 0x19e429f806900d6 0x294175401f8306)) (q (w 0x1ac009851701b6 0x4640f1838701ee 0x4bc21282e3003e 0x18842e8843f0882) (w 0x186401786170f6e 0x161c05c84f10d12 0x60c23180bf0f0a 0x193a009c0bb0e42))))) (q (q (q (q (w 0x3ac0a38595002e 0x39423184090026 0x1400180150032 0x1fa2009c0070002) (w 0x440a381d103aa 0x17f411586050212 0x1420480070c0e 0x2ec2c380b909c6)) (q (w 0x53432440118002 0x4c00880090076 0x2e4271801508c6 0x260008003000e) (w 0x28a008c02107fd 0x4407f805f0dbe 0x492008c03f0056 0xc0da8007027e))) (q (q (w 0x2400880048027 0xc0198147039e 0x2600780630026 0x18c0048595001d) (w 0x3c00180630196 0x1a2c327400981ca 0xc05c84e31122 0x3c2ca80090002)) (q (w 0x1f441b74009805a 0x16540068655042e 0x223404b827b057a 0x73c0e881d50ea2) (w 0x2fc3c28603028e 0x1d41c580630812 0xc002801d00b2 0x401181b50012)))) (q (q (w 0x35a000c2570be2 0x600085d9000e 0x93c0004003848e 0x1e0238000800b) (w 0x17aa000c2530001 0x1c2e680030016 0x138c058815e8013 0x1852005c0b90036)) (w 0x1764003800b0006 0x80050012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h7 h8 h16 h24 h48 h55 h59 h61 h95 h97 h112 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1469 u31 31) u61 61),Z2799,Z4055⟩,⟨Z545,Z1765,(R Z3198 u61 61),Z545⟩,⟨Z917,(R Z2112 u97 97),Z3602,Z917⟩,⟨Z1247,(R u63 Z2396 63),Z3854,Z1247⟩⟩,⟨⟨(R u1 Z212 1),Z1508,(R (R Z2934 u59 59) u61 61),Z4078⟩,⟨Z622,Z1866,(R u63 Z3266 63),Z622⟩,⟨(R u82 Z1000 82),(R Z2193 u59 59),Z3684,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),Z3885,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z349 u72 72),Z1547,Z2972,(R (R Z4137 u48 48) u112 112)⟩,⟨Z664,(R u34 Z1911 34),Z3341,Z664⟩,⟨(R Z1074 u81 81),Z2259,Z3765,(R Z1074 u81 81)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2681,Z3951,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z497,(R (R Z1629 u16 16) u31 31),(R Z3017 u114 114),Z497⟩,⟨(R u95 Z758 95),(R u40 (R u8 Z2027 8) 40),Z3540,(R u95 Z758 95)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3813,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1414,(R (R Z2748 u119 119) u125 125),Z3979,Z1414⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u95 Z1474 95),Z2859,Z4061⟩,⟨Z556,Z1780,Z3220,Z556⟩,⟨Z935,(R u34 Z2122 34),Z3616,Z935⟩,⟨(R Z1260 u17 17),(R u63 Z2402 63),Z3864,(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),Z1515,Z2947,Z4110⟩,⟨Z634,Z1886,(R u63 Z3273 63),Z634⟩,⟨Z1023,Z2205,Z3719,Z1023⟩,⟨(R u82 Z1325 82),(R (R Z2642 u119 119) u123 123),Z3924,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u127 (R u95 Z1586 95) 127),Z2992,Z4153⟩,⟨Z721,(R u98 Z1937 98),Z3463,Z721⟩,⟨(R u82 Z1103 82),Z2276,Z3787,(R u82 Z1103 82)⟩,⟨(R u95 Z1372 95),Z2692,Z3959,(R u95 Z1372 95)⟩⟩,⟨⟨Z512,(R u95 Z1634 95),(R Z3094 u59 59),Z512⟩,⟨(R Z772 u111 111),Z2083,Z3574,(R Z772 u111 111)⟩,⟨Z1161,Z2361,Z3830,Z1161⟩,⟨Z1429,Z2753,Z4034,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1498 u125 125),(R (R Z2907 u119 119) u128 128),Z4067⟩,⟨Z594,Z1792,(R (R Z3224 u125 125) u128 128),Z594⟩,⟨Z962,(R u98 Z2148 98),Z3620,Z962⟩,⟨(R Z1283 u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3874,(R Z1283 u81 81)⟩⟩,⟨⟨Z293,Z1533,(R (R Z2961 u123 123) u125 125),(R (R Z4124 u48 48) u112 112)⟩,⟨Z645,Z1893,Z3325,Z645⟩,⟨Z1037,(R (R Z2221 u111 111) u123 123),Z3733,Z1037⟩,⟨(R u82 Z1334 82),Z2647,(R (R Z3931 u48 48) u112 112),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z441 65),(R u127 (R u95 Z1594 95) 127),Z2998,Z4158⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1958,Z3488,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨(R u82 Z1114 82),(R Z2300 u61 61),Z3800,(R u82 Z1114 82)⟩,⟨Z1395,(R Z2699 u114 114),Z3966,Z1395⟩⟩,⟨⟨Z524,(R Z1658 u128 128),(R (R Z3118 u123 123) u128 128),Z524⟩,⟨(R (R Z827 u72 72) u112 112),Z2094,Z3579,(R (R Z827 u72 72) u112 112)⟩,⟨Z1215,Z2365,Z3839,Z1215⟩,⟨Z1439,Z2781,(R (R Z4041 u48 48) u112 112),Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1503,Z2912,Z4074⟩,⟨(R Z616 u68 68),(R u98 Z1827 98),(R Z3229 u128 128),(R Z616 u68 68)⟩,⟨(R u18 Z972 18),(R u98 Z2160 98),Z3639,(R u18 Z972 18)⟩,⟨Z1288,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3881,Z1288⟩⟩,⟨⟨Z344,Z1541,Z2966,Z4131⟩,⟨Z657,(R Z1901 u97 97),Z3333,Z657⟩,⟨Z1064,Z2252,Z3739,Z1064⟩,⟨Z1344,(R (R Z2673 u36 36) u50 50),Z3939,Z1344⟩⟩,⟨⟨(R u65 Z449 65),(R u127 (R u95 Z1599 95) 127),Z3010,Z4164⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3496,(R (R (R Z749 u7 7) u16 16) u31 31)⟩,⟨Z1129,Z2320,Z3806,Z1129⟩,⟨Z1401,(R (R Z2724 u55 55) u61 61),(R (R Z3972 u48 48) u112 112),Z1401⟩⟩,⟨⟨Z532,(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),Z532⟩,⟨(R u82 Z906 82),Z2103,Z3593,(R u82 Z906 82)⟩,⟨(R Z1229 u72 72),(R Z2377 u112 112),Z3845,(R Z1229 u72 72)⟩,⟨Z1452,Z2788,Z4048,Z1452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1470 u31 31) u61 61),(R Z2802 u114 114),(R (R Z4056 u48 48) u112 112)⟩,⟨Z547,(R (R Z1768 u33 33) u36 36),(R Z3199 u61 61),Z547⟩,⟨Z922,(R Z2114 u97 97),Z3613,Z922⟩,⟨Z1248,(R u63 Z2398 63),Z3858,Z1248⟩⟩,⟨⟨(R u65 Z225 65),Z1509,(R (R Z2935 u59 59) u61 61),Z4103⟩,⟨Z628,Z1880,(R u63 Z3268 63),Z628⟩,⟨(R u82 Z1007 82),(R Z2195 u59 59),Z3697,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),(R (R Z2620 u55 55) u59 59),Z3886,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z350 u72 72),Z1548,(R Z2989 u50 50),(R (R Z4138 u48 48) u112 112)⟩,⟨Z666,(R u40 (R u34 Z1916 34) 40),Z3445,Z666⟩,⟨Z1076,Z2265,Z3774,Z1076⟩,⟨(R (R Z1367 u31 31) u59 59),Z2682,(R (R Z3952 u48 48) u112 112),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z506 u66 66),(R (R (R Z1630 u16 16) u24 24) u31 31),Z3071,(R Z506 u66 66)⟩,⟨(R u95 Z762 95),Z2064,Z3543,(R u95 Z762 95)⟩,⟨(R u95 Z1157 95),(R (R Z2328 u111 111) u125 125),Z3817,(R u95 Z1157 95)⟩,⟨Z1420,(R (R Z2750 u119 119) u125 125),Z3980,Z1420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1478,(R (R Z2881 u24 24) u55 55),Z4062⟩,⟨Z557,Z1789,Z3221,Z557⟩,⟨Z936,(R u34 Z2125 34),Z3617,Z936⟩,⟨Z1265,Z2488,Z3866,Z1265⟩⟩,⟨⟨(R u65 Z237 65),Z1516,Z2948,Z4113⟩,⟨Z637,Z1887,Z3317,Z637⟩,⟨Z1025,Z2211,Z3721,Z1025⟩,⟨(R u82 Z1328 82),(R Z2643 u119 119),Z3925,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u127 (R u95 Z1588 95) 127),Z2994,Z4154⟩,⟨Z722,(R u98 Z1948 98),Z3464,Z722⟩,⟨(R u82 Z1107 82),Z2283,Z3789,(R u82 Z1107 82)⟩,⟨(R u95 Z1373 95),Z2693,Z3960,(R u95 Z1373 95)⟩⟩,⟨⟨Z518,(R u95 Z1635 95),(R Z3096 u59 59),Z518⟩,⟨Z804,(R Z2086 u33 33),Z3575,Z804⟩,⟨(R u95 Z1163 95),Z2362,Z3833,(R u95 Z1163 95)⟩,⟨Z1433,Z2755,Z4035,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1500,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4069⟩,⟨(R Z612 u68 68),(R Z1794 u97 97),(R (R Z3225 u125 125) u128 128),(R Z612 u68 68)⟩,⟨(R Z964 u81 81),(R u98 Z2151 98),Z3632,(R Z964 u81 81)⟩,⟨(R Z1285 u81 81),Z2525,Z3875,(R Z1285 u81 81)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1535,(R Z2963 u125 125),Z4127⟩,⟨Z648,Z1894,Z3327,Z648⟩,⟨Z1038,(R (R Z2222 u111 111) u123 123),Z3735,Z1038⟩,⟨Z1337,Z2652,Z3934,Z1337⟩⟩,⟨⟨(R u65 Z443 65),(R u127 (R u95 Z1595 95) 127),Z3003,Z4160⟩,⟨(R (R Z746 u7 7) u16 16),(R (R Z1984 u7 7) u55 55),Z3489,(R (R Z746 u7 7) u16 16)⟩,⟨(R u82 Z1115 82),(R Z2302 u61 61),Z3801,(R u82 Z1115 82)⟩,⟨Z1397,Z2700,Z3969,Z1397⟩⟩,⟨⟨Z528,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R (R Z3119 u123 123) u128 128),Z528⟩,⟨(R (R Z828 u72 72) u112 112),Z2096,Z3582,(R (R Z828 u72 72) u112 112)⟩,⟨Z1217,Z2374,Z3840,Z1217⟩,⟨Z1440,Z2782,Z4044,Z1440⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z1504,Z2921,Z4075⟩,⟨(R Z617 u68 68),(R u98 Z1828 98),(R u63 Z3235 63),(R Z617 u68 68)⟩,⟨(R u18 Z985 18),Z2166,Z3641,(R u18 Z985 18)⟩,⟨(R u18 Z1297 18),Z2594,Z3882,(R u18 Z1297 18)⟩⟩,⟨⟨Z345,Z1542,Z2968,Z4132⟩,⟨Z659,(R Z1903 u97 97),Z3335,Z659⟩,⟨Z1065,Z2253,Z3741,Z1065⟩,⟨Z1349,Z2678,Z3940,Z1349⟩⟩,⟨⟨(R u65 Z450 65),(R u95 Z1600 95),(R Z3013 u114 114),Z4165⟩,⟨(R (R Z750 u7 7) u31 31),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3536,(R (R Z750 u7 7) u31 31)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3808,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1402,(R (R Z2726 u55 55) u61 61),Z3975,Z1402⟩⟩,⟨⟨Z539,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3123 u128 128),Z539⟩,⟨(R u82 Z907 82),Z2106,Z3594,(R u82 Z907 82)⟩,⟨Z1235,(R Z2378 u112 112),Z3847,Z1235⟩,⟨Z1453,Z2793,Z4049,Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1471 u31 31) u61 61),(R Z2804 u114 114),Z4059⟩,⟨Z551,Z1777,(R Z3200 u61 61),Z551⟩,⟨Z924,(R Z2115 u97 97),Z3614,Z924⟩,⟨Z1251,(R u63 Z2399 63),Z3860,Z1251⟩⟩,⟨⟨(R u65 Z231 65),Z1510,(R (R Z2938 u59 59) u61 61),Z4104⟩,⟨Z630,Z1881,(R u63 Z3269 63),Z630⟩,⟨(R u82 Z1009 82),(R Z2196 u59 59),Z3704,(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),Z2623,Z3919,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1551,(R Z2990 u50 50),(R (R Z4139 u48 48) u112 112)⟩,⟨Z671,(R u34 Z1922 34),Z3460,Z671⟩,⟨(R u18 Z1081 18),Z2269,Z3784,(R u18 Z1081 18)⟩,⟨(R u95 Z1368 95),Z2690,Z3955,(R u95 Z1368 95)⟩⟩,⟨⟨(R Z509 u66 66),(R (R (R Z1631 u16 16) u24 24) u31 31),(R Z3092 u59 59),(R Z509 u66 66)⟩,⟨(R u95 Z764 95),Z2070,Z3553,(R u95 Z764 95)⟩,⟨Z1158,Z2329,Z3823,Z1158⟩,⟨Z1424,(R Z2751 u125 125),Z4024,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u95 Z1484 95),Z2898,Z4063⟩,⟨Z558,Z1790,Z3222,Z558⟩,⟨Z937,(R u34 Z2134 34),Z3618,Z937⟩,⟨Z1268,Z2499,Z3868,Z1268⟩⟩,⟨⟨(R u65 Z238 65),Z1525,(R (R Z2959 u123 123) u125 125),(R (R Z4115 u48 48) u112 112)⟩,⟨Z638,Z1888,Z3318,Z638⟩,⟨Z1027,(R (R Z2217 u111 111) u123 123),Z3722,Z1027⟩,⟨(R u82 Z1329 82),(R (R Z2645 u119 119) u123 123),Z3929,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u127 (R u95 Z1589 95) 127),Z2995,Z4156⟩,⟨Z723,(R u98 Z1950 98),Z3465,Z723⟩,⟨(R u82 Z1109 82),(R Z2297 u61 61),Z3791,(R u82 Z1109 82)⟩,⟨(R Z1391 u123 123),(R Z2696 u114 114),Z3964,(R Z1391 u123 123)⟩⟩,⟨⟨Z519,(R u95 Z1637 95),Z3111,Z519⟩,⟨Z809,Z2091,Z3577,Z809⟩,⟨(R u95 Z1166 95),Z2363,Z3835,(R u95 Z1166 95)⟩,⟨Z1436,Z2762,Z4039,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1501,(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R Z4070 u48 48) u112 112)⟩,⟨Z614,(R Z1795 u97 97),(R (R Z3226 u125 125) u128 128),Z614⟩,⟨(R Z965 u81 81),(R u98 Z2154 98),Z3633,(R Z965 u81 81)⟩,⟨(R Z1286 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3879,(R Z1286 u81 81)⟩⟩,⟨⟨Z341,Z1539,(R (R Z2964 u123 123) u125 125),Z4128⟩,⟨Z651,Z1898,Z3328,Z651⟩,⟨Z1043,Z2223,Z3737,Z1043⟩,⟨Z1341,Z2656,Z3936,Z1341⟩⟩,⟨⟨(R u65 Z446 65),(R u127 (R u95 Z1597 95) 127),Z3004,Z4161⟩,⟨(R (R Z747 u16 16) u31 31),Z1997,Z3493,(R (R Z747 u16 16) u31 31)⟩,⟨(R u82 Z1120 82),Z2307,Z3803,(R u82 Z1120 82)⟩,⟨Z1399,(R (R Z2721 u55 55) u61 61),Z3970,Z1399⟩⟩,⟨⟨Z529,(R u98 Z1735 98),(R (R Z3120 u123 123) u128 128),Z529⟩,⟨(R (R Z829 u72 72) u112 112),Z2097,Z3589,(R (R Z829 u72 72) u112 112)⟩,⟨Z1223,Z2375,Z3841,Z1223⟩,⟨Z1441,Z2783,Z4045,Z1441⟩⟩⟩,⟨⟨⟨Z194,Z1506,Z2932,Z4076⟩,⟨Z618,(R u98 Z1839 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z618⟩,⟨(R u82 Z997 82),Z2170,Z3644,(R u82 Z997 82)⟩,⟨(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),Z3883,(R u18 Z1299 18)⟩⟩,⟨⟨Z346,Z1545,Z2969,(R (R Z4135 u48 48) u112 112)⟩,⟨Z660,Z1905,Z3337,Z660⟩,⟨(R Z1070 u81 81),Z2257,Z3756,(R Z1070 u81 81)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2679,Z3945,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z452 65),Z1606,(R Z3015 u114 114),(R u65 Z452 65)⟩,⟨(R u95 Z753 95),(R (R Z2010 u111 111) u119 119),Z3538,(R u95 Z753 95)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2324 u111 111),Z3809,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1404,Z2732,Z3976,Z1404⟩⟩,⟨⟨Z542,Z1746,Z3177,Z542⟩,⟨(R u82 Z910 82),Z2109,Z3595,(R u82 Z910 82)⟩,⟨Z1236,(R Z2379 u112 112),Z3848,Z1236⟩,⟨Z1455,Z2794,Z4050,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1473 u31 31) u61 61),(R Z2805 u114 114),Z4060⟩,⟨Z554,Z1778,(R Z3201 u61 61),Z554⟩,⟨Z934,Z2117,Z3615,Z934⟩,⟨Z1254,(R u63 Z2401 63),Z3861,Z1254⟩⟩,⟨⟨(R u65 Z232 65),Z1513,Z2946,(R (R Z4105 u48 48) u112 112)⟩,⟨Z632,Z1882,(R u63 Z3271 63),Z632⟩,⟨(R u82 Z1011 82),Z2198,Z3718,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R (R Z2641 u119 119) u123 123),Z3923,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u127 (R u95 Z1583 95) 127),(R Z2991 u50 50),(R (R Z4140 u48 48) u112 112)⟩,⟨Z720,(R u98 Z1936 98),Z3462,Z720⟩,⟨(R u18 Z1094 18),(R Z2271 u112 112),Z3786,(R u18 Z1094 18)⟩,⟨Z1370,Z2691,Z3956,Z1370⟩⟩,⟨⟨(R Z510 u66 66),(R u95 Z1633 95),(R Z3093 u59 59),(R Z510 u66 66)⟩,⟨(R u95 Z767 95),Z2076,Z3572,(R u95 Z767 95)⟩,⟨(R u95 Z1160 95),Z2339,Z3826,(R u95 Z1160 95)⟩,⟨Z1427,(R (R Z2752 u119 119) u125 125),(R (R Z4025 u48 48) u112 112),Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1485 95),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4064⟩,⟨Z559,Z1791,Z3223,Z559⟩,⟨Z950,(R u98 Z2145 98),Z3619,Z950⟩,⟨(R Z1282 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3873,(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),Z1530,(R (R Z2960 u123 123) u125 125),Z4122⟩,⟨Z643,Z1892,Z3321,Z643⟩,⟨Z1032,(R (R Z2219 u111 111) u123 123),Z3724,Z1032⟩,⟨(R u82 Z1332 82),(R (R Z2646 u119 119) u123 123),Z3930,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u127 (R u95 Z1592 95) 127),Z2997,Z4157⟩,⟨Z724,(R Z1955 u104 104),Z3467,Z724⟩,⟨(R u82 Z1113 82),(R Z2299 u61 61),Z3792,(R u82 Z1113 82)⟩,⟨Z1394,(R Z2697 u114 114),Z3965,Z1394⟩⟩,⟨⟨Z522,(R u95 Z1640 95),Z3112,Z522⟩,⟨Z815,Z2093,Z3578,Z815⟩,⟨Z1212,Z2364,Z3837,Z1212⟩,⟨Z1438,(R Z2779 u50 50),Z4040,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1502,(R (R Z2911 u104 104) u128 128),Z4073⟩,⟨(R Z615 u68 68),(R Z1796 u97 97),(R (R Z3227 u125 125) u128 128),(R Z615 u68 68)⟩,⟨Z970,(R u98 Z2157 98),Z3635,Z970⟩,⟨(R Z1287 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3880,(R Z1287 u81 81)⟩⟩,⟨⟨Z342,Z1540,Z2965,Z4129⟩,⟨Z653,(R Z1900 u97 97),Z3331,Z653⟩,⟨Z1058,Z2233,Z3738,Z1058⟩,⟨Z1343,(R (R Z2671 u36 36) u50 50),Z3938,Z1343⟩⟩,⟨⟨(R u65 Z447 65),(R u127 (R u95 Z1598 95) 127),Z3007,Z4163⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3495,(R (R (R Z748 u7 7) u16 16) u31 31)⟩,⟨(R u82 Z1121 82),Z2309,Z3805,(R u82 Z1121 82)⟩,⟨Z1400,(R (R Z2722 u55 55) u61 61),Z3971,Z1400⟩⟩,⟨⟨Z531,(R u98 Z1736 98),(R Z3121 u123 123),Z531⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2102,Z3591,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1226,(R Z2376 u112 112),Z3842,Z1226⟩,⟨Z1447,Z2787,Z4046,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1507,(R (R Z2933 u59 59) u61 61),Z4077⟩,⟨Z621,Z1852,(R u63 Z3265 63),Z621⟩,⟨(R u82 Z998 82),(R Z2191 u59 59),Z3683,(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),Z3884,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z347 u72 72),Z1546,Z2971,(R (R Z4136 u48 48) u112 112)⟩,⟨Z663,(R u34 Z1910 34),Z3339,Z663⟩,⟨(R Z1072 u81 81),Z2258,Z3763,(R Z1072 u81 81)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2680,Z3946,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z486,(R (R Z1628 u24 24) u31 31),(R Z3016 u114 114),Z486⟩,⟨(R u95 Z756 95),(R u40 (R u8 Z2021 8) 40),Z3539,(R u95 Z756 95)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3810,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1413,(R (R Z2747 u119 119) u125 125),Z3977,Z1413⟩⟩,⟨⟨Z543,Z1763,Z3195,Z543⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2111 u97 97),Z3596,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1242,(R u63 Z2394 63),Z3849,Z1242⟩,⟨Z1464,Z2795,Z4053,Z1464⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
