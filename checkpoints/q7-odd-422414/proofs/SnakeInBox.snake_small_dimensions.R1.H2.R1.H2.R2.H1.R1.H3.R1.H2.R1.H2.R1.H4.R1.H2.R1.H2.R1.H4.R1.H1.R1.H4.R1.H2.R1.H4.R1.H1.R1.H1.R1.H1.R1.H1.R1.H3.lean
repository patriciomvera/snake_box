import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2082819 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136354475212896) (lf 155659) (lf 155659)) (lf 15906349229) (lf 132506252353743) (lf 13724918087124272185396)) (node (lf 6493974569610265067656) (lf 4094074931) (lf 136903762043093) (lf 3260709)) (node (lf 119309428072601) (lf 102816351084699) (lf 1794255) (lf 3408249)) (node (lf 1008911880453062800) (lf 127008023044231) (lf 129207851638955) (lf 1966192))) (node (node (lf 11208417415) (lf 1450033) (lf 12470512451469814947858) (lf 1135043461982617780)) (node (lf 12013756563) (lf 1499191) (lf 1794139) (lf 3277117)) (node (lf 102814874558603) (lf 106115557187741) (lf 123709890896033) (lf 100065222246416)) (node (lf 127005875364007) (lf 15638012041) (lf 139104396091565) (lf 128655075131446))) (node (node (lf 10403045515) (lf 106114751766673) (lf 14295916693) (lf 68727329235005)) (node (lf 954848893111279762) (lf 66524279136281) (lf 53332555817037) (lf 3342667)) (node (lf 121508719763613) (lf 9298010295745849426076) (lf 128108608413863) (lf 113259898847256)) (node (lf 11879653513) (lf 5436448781) (lf 843823) (lf 123158187999296))) (node (node (lf 96216999387271) (lf 11289920815357093109778) (lf 14564384919) (lf 3326211)) (node (lf 963853893275631750) (lf 136902151184553) (lf 139103053766813) (lf 3490145)) (node (lf 53328528744465) (lf 178126521466952) (lf 136905372803241) (lf 126454307012636)) (node (lf 129204361715851) (lf 14027448519) (lf 132506722107568) (lf 126458199326806)))) (node (node (node (node (lf 1204363) (lf 133056342933606) (lf 1204363) (lf 1204363)) (lf 3288719403) (lf 123709085556881) (lf 136905641320661)) (node (lf 7674638256168252850312) (lf 7852171285) (lf 136903762043033) (lf 3277107)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 53332555800609) (lf 3539321)) (node (lf 1482921) (lf 5973352521) (lf 129758144315562) (lf 100067235512366))) (node (node (lf 1122313) (lf 35737416572945) (lf 120410819158163) (lf 1693419988130136120)) (node (lf 1220629) (lf 101717107957927) (lf 1558295504352788506) (lf 3440961)) (node (lf 120409073868939) (lf 103916399599773) (lf 194620672491619) (lf 123154966773776)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 1135039063399415980) (lf 105565599039546))) (node (node (lf 13624369291) (lf 132504104607913) (lf 16443482325) (lf 1711436585126035516)) (node (lf 47830433718291) (lf 101717107974297) (lf 68725718605901) (lf 3424599)) (node (lf 8117288054694580748428) (lf 35737953509409) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 15637749897) (lf 13758980237) (lf 7584194609) (lf 136352327729216))) (node (node (lf 113811198697607) (lf 102816485367955) (lf 118211661586583) (lf 3547567)) (node (lf 1253401) (lf 9150449853405433594024) (lf 123709890863261) (lf 3260771)) (node (lf 106113677893785) (lf 14228750536) (lf 1117020816129196200) (lf 136349911810076)) (node (lf 1053944578930204810) (lf 13893197967) (lf 1666395641519816786) (lf 138552827412566)))) (node (node (node (node (lf 4764917767) (lf 133056611369066) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 132505178546321) (lf 134706483601589)) (node (lf 3422773267) (lf 16443154611) (lf 136904298930377) (lf 3424567)) (node (lf 50029725442067) (lf 68723839311931) (lf 1585320401054597152) (lf 3416479)) (node (lf 10847144907794660253702) (lf 14564270279) (lf 68727060930667) (lf 128654538260526))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 133605361344659) (lf 136905641107641)) (node (lf 10182981059645553156114) (lf 101167352135830) (lf 121510733439131) (lf 3178821)) (node (lf 981886983751221386) (lf 139101174472885) (lf 16242262243) (lf 133050571571216)) (node (lf 3825606697) (lf 129206509461643) (lf 925803) (lf 123157785346106))) (node (node (lf 86321394720907) (lf 8855234388183685070992) (lf 1761367) (lf 139104597410012)) (node (lf 47832446984199) (lf 136902151184567) (lf 68725987057693) (lf 3391835)) (node (lf 8117414157133615890572) (lf 1441187618644951072) (lf 1908841) (lf 136349643374616)) (node (lf 102816082665643) (lf 15906611405) (lf 132507057856721) (lf 123159127523406))) (node (node (lf 44533509398537) (lf 133603213631667) (lf 53332287348821) (lf 3277077)) (node (lf 88520954929301) (lf 33539064487963) (lf 9298167940976811344076) (lf 3391859)) (node (lf 123708011454621) (lf 47834057990151) (lf 7315742763) (lf 1523770)) (node (lf 7315365933) (lf 62128917192783) (lf 134706483716275) (lf 131956025983066)))) (node (node (node (node (lf 13355786375) (lf 136355548954736) (lf 13355786375) (lf 13355786375)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 139104664330421)) (node (lf 14161191059) (lf 12685058197) (lf 9150593986187843240136) (lf 3391803)) (node (lf 50031738707979) (lf 68723839311901) (lf 15101272273) (lf 3383707)) (node (lf 100616656707719) (lf 15638077641) (lf 139104127639757) (lf 113261912113206))) (node (node (lf 9597722763) (lf 132503030849705) (lf 7852433491) (lf 136905573990584)) (node (lf 117110136283283) (lf 35737953558581) (lf 120410684874907) (lf 3342661)) (node (lf 88521223397525) (lf 139100905971869) (lf 6913024071) (lf 1245208)) (node (lf 12416524455) (lf 1053962173263995018) (lf 876647) (lf 136351925076026))) (node (node (lf 918828891648401546) (lf 1466419) (lf 1540279456911376406) (lf 3162371)) (node (lf 118207768879239) (lf 106115288703129) (lf 139103053766869) (lf 3318163)) (node (lf 35736342732817) (lf 106115489988768) (lf 132506789404841) (lf 113260167282716)) (node (lf 129205167038635) (lf 5302214727) (lf 132506990739664) (lf 133054732320846))) (node (node (lf 97316510998665) (lf 1089973376620331187) (lf 53332287348761) (lf 3244315)) (node (lf 101715631349909) (lf 1414162721943142426) (lf 1843419) (lf 3309941)) (node (lf 123708011454609) (lf 127008023060679) (lf 7181262891) (lf 1785946)) (node (lf 15906218155) (lf 132505178595533) (lf 134156727763122) (lf 126458870415456))))) (node (node (node (node (node (lf 141838208024582) (lf 138553498501216) (lf 141838208024582) (lf 141838208024582)) (lf 15906218125) (lf 123709085573265) (lf 13724936101522781667380)) (node (lf 7674566190327676371080) (lf 7852171315) (lf 119311441764505) (lf 3326245)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 1761487) (lf 3424633)) (node (lf 1008911880453030032) (lf 963883583378350214) (lf 129758144512202) (lf 1982578))) (node (node (lf 13355901063) (lf 35737416622097) (lf 133605092925651) (lf 2039929)) (node (lf 14161240211) (lf 1396146674501828646) (lf 1558296054712647754) (lf 3350935)) (node (lf 120407060603019) (lf 139101174472891) (lf 123709622460577) (lf 105562780467216)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 132507057627309) (lf 131953610063926))) (node (node (lf 11476787339) (lf 132504104607917) (lf 14832836821) (lf 1711436585663037532)) (node (lf 954862087250813074) (lf 66524816023605) (lf 68725987057755) (lf 3162451)) (node (lf 121506572181645) (lf 9298023808193998979228) (lf 127008828350631) (lf 117657945423896)) (node (lf 15637815465) (lf 14027432139) (lf 647215) (lf 126456722931776))) (node (node (lf 113809185431687) (lf 102816619602099) (lf 119311441649815) (lf 3350935)) (node (lf 963870386017198226) (lf 136902151184537) (lf 139103322218709) (lf 3514795)) (node (lf 53330676293657) (lf 1679561) (lf 132506789159081) (lf 128653330300956)) (node (lf 129205167022219) (lf 114912858267791) (lf 1085497268139327664) (lf 128657222615126)))) (node (node (node (node (lf 9799024774) (lf 136354877866086) (lf 9799024774) (lf 9799024774)) (lf 3288719399) (lf 132505178579089) (lf 136905641320629)) (node (lf 7674638256168252833928) (lf 12416622771) (lf 136904298930389) (lf 3326259)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 1585320401323098192) (lf 3187075)) (node (lf 1482925) (lf 7047094345) (lf 1062978719843958954) (lf 113261375242286))) (node (node (lf 9740205152083120300038) (lf 62126769446953) (lf 133604958691475) (lf 1693419987324829752)) (node (lf 15944596496403) (lf 101717107957911) (lf 14832853203) (lf 3506497)) (node (lf 981870491076804746) (lf 139100906021037) (lf 133606435250403) (lf 126453501706256)) (node (lf 1035927981128999046) (lf 129206509478091) (lf 1080994218401956012) (lf 113262180548666))) (node (node (lf 13624500363) (lf 132503030800529) (lf 14832803989) (lf 139104664527069)) (node (lf 47830433718279) (lf 136901614297269) (lf 68725718605853) (lf 3490135)) (node (lf 8117414157133615939732) (lf 1441187618913452080) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 7584161873) (lf 138551351017536))) (node (node (lf 927820697673220230) (lf 133603213615283) (lf 14430036119) (lf 3383707)) (node (lf 31338296188951) (lf 9150418326558640242840) (lf 139103322218653) (lf 3309923)) (node (lf 123705863938201) (lf 1630279) (lf 1117024664621220008) (lf 138548935098396)) (node (lf 1417261) (lf 13893165199) (lf 1666395641519816754) (lf 123159932829786)))) (node (node (node (node (lf 9597689991) (lf 136355146301546) (lf 9597689991) (lf 9597689991)) (lf 97318524477583) (lf 132506252353681) (lf 139104933028053)) (node (lf 10134659219) (lf 12685090997) (lf 123709622395033) (lf 3506487)) (node (lf 50029725442059) (lf 68723570860061) (lf 15101305049) (lf 3441021)) (node (lf 100617059377319) (lf 15638012103) (lf 139104396091627) (lf 131953073193006))) (node (node (lf 900812294115631238) (lf 132503030849709) (lf 981902380739747986) (lf 136904835801273)) (node (lf 86321931657363) (lf 101167352037526) (lf 121510733373595) (lf 3227973)) (node (lf 1286173) (lf 106115557073053) (lf 1892455) (lf 136349106503696)) (node (lf 3288670217) (lf 129207314768011) (lf 925799) (lf 126456320278586))) (node (node (lf 95117487743115) (lf 8855301943827497320592) (lf 48934106587159) (lf 139104597409980)) (node (lf 100615582834835) (lf 101717107875993) (lf 123709890978005) (lf 3440987)) (node (lf 1318945) (lf 106115557171377) (lf 66528037642313) (lf 138548666662936)) (node (lf 96218878664843) (lf 15906480269) (lf 132507057856689) (lf 126457662455886))) (node (node (lf 114908697059469) (lf 133602945163411) (lf 66526426882133) (lf 3375385)) (node (lf 88520954929289) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3424627)) (node (lf 106113677861009) (lf 12027736546106405347334) (lf 59930565173323) (lf 1572928)) (node (lf 11879686315) (lf 53331750412305) (lf 134706483585203) (lf 133055537627226)))) (node (node (node (node (lf 10134610055) (lf 138554572243056) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 1728595) (lf 1135043461982863540)) (node (lf 10403111059) (lf 16443220149) (lf 8265118743802991411352) (lf 3440955)) (node (lf 10404224881745549475850) (lf 95509714816837451367415836) (lf 15101272225) (lf 85771570872336)) (node (lf 127005875314855) (lf 14027399305) (lf 139104127639725) (lf 119858981978166))) (node (node (lf 10403029131) (lf 106114751783057) (lf 14564368595) (lf 136904768684216)) (node (lf 99516339658901) (lf 35737953558569) (lf 990912328639266970) (lf 3293511)) (node (lf 103914654638235) (lf 139100905906333) (lf 6912794663) (lf 100065759117336)) (node (lf 11342766217) (lf 1679437) (lf 876623) (lf 138550948364346))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 1540278906820018198) (lf 3187075)) (node (lf 118209782161559) (lf 136902151184565) (lf 121510733455517) (lf 3375457)) (node (lf 53328528777233) (lf 106115221553312) (lf 136904835915977) (lf 117658213859356)) (node (lf 129204227498123) (lf 114912858300615) (lf 132506990739632) (lf 136353267253326))) (node (node (lf 114910844559501) (lf 1089971177462849682) (lf 66526426882121) (lf 3391773)) (node (lf 119307817394325) (lf 103916399648939) (lf 1843415) (lf 3342709)) (node (lf 864779649611399312) (lf 127007083520135) (lf 130307900334283) (lf 1835104)) (node (lf 12685025453) (lf 114912858316945) (lf 133605831098546) (lf 128657893703776))))) (node (node (node (node (node (lf 1138823) (lf 128658296356966) (lf 1138823) (lf 1138823)) (lf 8707709976289488486540) (lf 132505178595473) (lf 13724936103172250435636)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 136903762043081) (lf 3162407)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 123159933796558) (lf 3449251)) (node (lf 160532187676712) (lf 1035941177416278150) (lf 129758144512170) (lf 2031736))) (node (node (lf 13356032135) (lf 62126769446959) (lf 118211795902611) (lf 1693419988130267224)) (node (lf 14161436819) (lf 1396146674501828630) (lf 1558296054712647706) (lf 3375425)) (node (lf 120409073885339) (lf 103916399665309) (lf 1013430876934635680) (lf 113259361976336)) (node (lf 127005875298439) (lf 1663051) (lf 139104127393965) (lf 136351656640566))) (node (node (lf 13624270987) (lf 132503030833297) (lf 16443449557) (lf 1711436585663037500)) (node (lf 954862087519248530) (lf 66524816023577) (lf 53332555816989) (lf 3359063)) (node (lf 121508719730837) (lf 1581121) (lf 127558852821190) (lf 119856968712216)) (node (lf 12416524425) (lf 14832738507) (lf 7584194665) (lf 128655746220096))) (node (node (lf 113811198713999) (lf 100617462112403) (lf 14430134471) (lf 3449251)) (node (lf 963870386017198214) (lf 136901614182553) (lf 123709890928797) (lf 3539297)) (node (lf 53330676293649) (lf 1745097) (lf 136904835670185) (lf 131951865233436)) (node (lf 837765199746654346) (lf 14027448463) (lf 1990771) (lf 131955757547606)))) (node (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 3154468903) (lf 132506252353737) (lf 139104664576213)) (node (lf 5570207763) (lf 12685058227) (lf 123709622493337) (lf 3359031)) (node (lf 7969822190145161560200) (lf 1548349) (lf 1585320401323098144) (lf 3375485)) (node (lf 12081004712) (lf 5436416009) (lf 129207784521898) (lf 123156980039726))) (node (node (lf 84122371432583) (lf 62126769446929) (lf 133605361377491) (lf 136905641238745)) (node (lf 46731190542357) (lf 100617327796375) (lf 14832853195) (lf 3522881)) (node (lf 981886983818403986) (lf 139100906021021) (lf 15705358563) (lf 128652524994576)) (node (lf 1384489) (lf 129207314784459) (lf 1135037413930401964) (lf 117660227125306))) (node (node (lf 7453250302387237781643) (lf 132504104607889) (lf 16443416725) (lf 139104664527037)) (node (lf 47832447000599) (lf 106115288719529) (lf 68725987057749) (lf 3539287)) (node (lf 8117414157133615939724) (lf 1441187618913452064) (lf 127558852591782) (lf 131951596797976)) (node (lf 1400875) (lf 15906513101) (lf 7584161841) (lf 117661569302606))) (node (node (lf 927837190347636870) (lf 133602810945683) (lf 972895731106496662) (lf 3260681)) (node (lf 84628054252200188107210772) (lf 9150449853405299277976) (lf 139103053717661) (lf 3285391)) (node (lf 106113677893777) (lf 47834058006599) (lf 1925227) (lf 1425454)) (node (lf 4094042157) (lf 936862535504150670) (lf 1666395641519685682) (lf 126458467762266)))) (node (node (node (node (lf 10134560903) (lf 138554169589866) (lf 10134560903) (lf 10134560903)) (lf 96218744414351) (lf 8265082710607389065360) (lf 139104933028021)) (node (lf 10403094675) (lf 12416622741) (lf 136904298930329) (lf 3522871)) (node (lf 50031738724379) (lf 68723839311925) (lf 15101305041) (lf 3506557)) (node (lf 96218610196615) (lf 13490512009) (lf 132507057873101) (lf 102266795671606))) (node (node (lf 900812294652502150) (lf 106114751783081) (lf 1089988771796639890) (lf 136905574121688)) (node (lf 99516071190675) (lf 100617260679318) (lf 14698569931) (lf 3260741)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 7047274567) (lf 138548129792016)) (node (lf 7046766601) (lf 981897982156300426) (lf 925775) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 8855301943827497287824) (lf 1540279456911474758) (lf 139104597278908)) (node (lf 118207768879251) (lf 136901614297257) (lf 123709890977997) (lf 3490139)) (node (lf 35736342732825) (lf 106115490054320) (lf 136905372803303) (lf 1277980)) (node (lf 129204361732267) (lf 1695823) (lf 132507057660081) (lf 128656685744206))) (node (node (lf 114908697059465) (lf 133603213598867) (lf 53332287348809) (lf 3424537)) (node (lf 101715631349911) (lf 1414163272303001626) (lf 9298167940976811344028) (lf 3506547)) (node (lf 123705863905425) (lf 127007486189767) (lf 59930564976683) (lf 1687630)) (node (lf 12684992683) (lf 62127843434513) (lf 134156727894226) (lf 136354072559706)))) (node (node (node (node (lf 11208351879) (lf 138555109113976) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 63228026216531) (lf 1117027414004367540)) (node (lf 12013723795) (lf 16443154581) (lf 9150593986187843240088) (lf 3506491)) (node (lf 102814874558611) (lf 106115557187765) (lf 15101206689) (lf 1179664)) (node (lf 127004935774343) (lf 15638143177) (lf 130307900154029) (lf 123157516910646))) (node (node (lf 11476770955) (lf 132504104607919) (lf 14832804051) (lf 1121530463204868280)) (node (lf 117108525703317) (lf 35737953558553) (lf 1810525) (lf 3342663)) (node (lf 121506840682651) (lf 7084401006900703232156) (lf 128108608643271) (lf 102264782405656)) (node (lf 15637749927) (lf 5436448843) (lf 876591) (lf 113262583201856))) (node (node (lf 96216999387275) (lf 11289668611578937106450) (lf 14564384979) (lf 3227907)) (node (lf 118209782145171) (lf 136901614280857) (lf 139103053766861) (lf 3408225)) (node (lf 53330676293661) (lf 869298094524989600) (lf 136904835915945) (lf 119857237147676)) (node (lf 102816082649227) (lf 14027448523) (lf 1085497268139327664) (lf 138552290541646))) (node (node (lf 97317584773257) (lf 1089973376486105234) (lf 66526426882073) (lf 3522845)) (node (lf 101715631349897) (lf 103916399648923) (lf 1843407) (lf 3252619)) (node (lf 1008894837687255184) (lf 127008023109831) (lf 130307900334251) (lf 1884262)) (node (lf 15906250925) (lf 132505178595529) (lf 2007157) (lf 131956428636256))))) (node (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 132506252353741) (lf 139104933028083)) (node (lf 7674638256168252850316) (lf 4094074901) (lf 119311441666201) (lf 3162419)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 1843297) (lf 3506553)) (node (lf 1417385) (lf 1035945575462789254) (lf 1062978719843958954) (lf 2064508))) (node (node (lf 7305658333200028598407) (lf 62126769446957) (lf 133605361361107) (lf 1693419988130267192)) (node (lf 7748434236364146507923) (lf 1396146674501730326) (lf 1558296054712582170) (lf 3408193)) (node (lf 120409073868947) (lf 139100906021045) (lf 1859683) (lf 119856431841296)) (node (lf 819750800968704134) (lf 12175328513094859710474) (lf 1135039063399416012) (lf 138550679928886))) (node (node (lf 11476885643) (lf 106114751733905) (lf 14564368533) (lf 1711436585662906428)) (node (lf 1237015) (lf 106115288719541) (lf 68725718605909) (lf 3408215)) (node (lf 6936696433977169445004) (lf 35738221944865) (lf 127558852821158) (lf 123155503644696)) (node (lf 15637881001) (lf 15906480331) (lf 7584194641) (lf 131954281152576))) (node (node (lf 113811198697611) (lf 133602945179827) (lf 14430134423) (lf 3514795)) (node (lf 963870385950048390) (lf 7084382990303170461848) (lf 139103322218701) (lf 3162467)) (node (lf 88521223381137) (lf 1745101) (lf 1080992019110232232) (lf 133051376877596)) (node (lf 1053937981860438154) (lf 113813078204559) (lf 64329148424243) (lf 136353804124246)))) (node (node (node (node (lf 4764803079) (lf 131957099724906) (lf 4764803079) (lf 4764803079)) (lf 97318524510375) (lf 123709085524113) (lf 139104664576181)) (node (lf 1812127763) (lf 12148170901) (lf 136903762026649) (lf 3408183)) (node (lf 1269787) (lf 35738222026781) (lf 1585320401323032608) (lf 3391869)) (node (lf 1368103) (lf 14027399367) (lf 1941613) (lf 126455514972206))) (node (node (lf 92919001391241) (lf 106114751783085) (lf 133605092909203) (lf 136905641238713)) (node (lf 10182981059645284720658) (lf 101167352135846) (lf 14832853147) (lf 3547567)) (node (lf 981886983818403978) (lf 106115557138589) (lf 16242229475) (lf 131951059927056)) (node (lf 3288670247) (lf 129206375243915) (lf 1135039063399170220) (lf 119859250413626))) (node (node (lf 9887797121270329483274) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 139104664395965)) (node (lf 47832446984211) (lf 106115288719513) (lf 68725987057741) (lf 3359067)) (node (lf 8117414155484147122316) (lf 1441187618913386528) (lf 127008761233574) (lf 133051108442136)) (node (lf 58827831894059) (lf 14027432077) (lf 7583965233) (lf 119860592590926))) (node (node (lf 1187857) (lf 102816619585683) (lf 1777753) (lf 3244301)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 139103053652125) (lf 3359091)) (node (lf 123705863938193) (lf 56630687948871) (lf 7315742795) (lf 1490998)) (node (lf 7315267629) (lf 1712209) (lf 1666395090623021106) (lf 128657491050586)))) (node (node (node (node (lf 11208302727) (lf 133057014022256) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 8855378520966094717072) (lf 136905641074869)) (node (lf 12013707411) (lf 16443187381) (lf 136903761928345) (lf 3359035)) (node (lf 50031738707987) (lf 68723839311917) (lf 15101304993) (lf 3539325)) (node (lf 127005338443943) (lf 14564335817) (lf 132507057873069) (lf 105565330604086))) (node (node (lf 5033385995) (lf 97318524493969) (lf 1089990970954113170) (lf 136905574121656)) (node (lf 117108257235091) (lf 1515577) (lf 14698569883) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 7047274535) (lf 85772107743256)) (node (lf 11879653543) (lf 1053955576194228362) (lf 925743) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 8855301943827363070096) (lf 1540279456911474710) (lf 139104060407996)) (node (lf 100615582834823) (lf 136901614297241) (lf 139103322218715) (lf 3539291)) (node (lf 53328528777241) (lf 106115490054304) (lf 132506789404873) (lf 105563585773596)) (node (lf 102815948431499) (lf 5436465223) (lf 132506789224625) (lf 131955220676686))) (node (node (lf 114909770817679) (lf 837769598330101906) (lf 66526963769431) (lf 3522841)) (node (lf 119307817394327) (lf 1414163272302936090) (lf 9298167940976811278492) (lf 3539315)) (node (lf 123708011454617) (lf 113812943986823) (lf 7181459531) (lf 1753174)) (node (lf 11611234445) (lf 62128917192721) (lf 134156727894194) (lf 138553095848026)))) (node (node (node (lf 13355835527) (lf 96218677297294) (lf 50033618214931) (lf 1135041812513849524)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 9150593986187843141784) (lf 3522875)) (node (lf 120407060603027) (lf 106115557187757) (lf 123709890961569) (lf 95667175669776)) (node (lf 100617059360903) (lf 14564270217) (lf 139104396091597) (lf 126456051843126))) (node (node (lf 13624254603) (lf 132503030849681) (lf 16443416787) (lf 2072701)) (node (lf 117110136348821) (lf 66524816023607) (lf 53332555817045) (lf 3162443)) (node (lf 121506840682645) (lf 9298023808194401697964) (lf 128108608643239) (lf 105563317338136)) (node (lf 12416589993) (lf 7315529805) (lf 843855) (lf 119859653066816))) (node (node (lf 113809185431691) (lf 11289920813158069854226) (lf 14564384967) (lf 3285391)) (node (lf 118209782145159) (lf 106115288604825) (lf 121510733389981) (lf 3440993)) (node (lf 35736342700049) (lf 630857) (lf 136905372803273) (lf 123155772080156)) (node (lf 129205167055019) (lf 114912858300559) (lf 132506990543024) (lf 123159664394326))) (node (node (lf 114910844690577) (lf 3825639475) (lf 66526963769369) (lf 3178789)) (node (lf 119307817394313) (lf 103916399583387) (lf 1794263) (lf 3375481)) (node (lf 1008911880453062808) (lf 127007486173319) (lf 130307900137643) (lf 1917034)) (node (lf 12684992653) (lf 114912858284177) (lf 68727597867123) (lf 133055940280416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207e2d985b50fa5 0x1e3a410c39706d1 0x1e4a411c8070b6e 0x208e41185b30b82) (w 0xd44356c6690d59 0x1e1423f8738904b 0x20a63828702904f 0xd44313882b8d52)) (q (w 0x20be2958544905b 0xda2418c42f0015 0x1c1436f4487890e 0x1444381c7031067) (w 0x8943b648358c52 0x20e638c86fe906f 0x1c7234bc7190d2d 0x2a41dc78107ee))) (q (q (w 0x20e4346483d84e6 0x20fe1cc856a9073 0xda2420c1bd0ad5 0x1c1a1ffc3fb07fe) (w 0x77c10f47078cce 0x35c0cf82b29087 0x211e1128350908b 0x21263b681df0ee1)) (q (w 0x212e2d885b9100d 0x1a1a426c2750015 0x61412f867f0e16 0x213e15f82a28d0f) (w 0x21461c985410ad1 0x1882429c3110695 0x1142c44855852e 0x75411985970436)))) (q (q (q (w 0x2166145827690af 0x216e0fa81f90ca5 0xbcc42ec6970d49 0x21862c985d890bf) (w 0x1554431c4890c75 0x219e2c9858290cb 0x1b72434c2d90319 0x1dea435c70f0e22)) (q (w 0x19ac386486d82d6 0x1b8637186e08cd7 0x21c6287886f8d56 0x1a42439c24906b5) (w 0x1c4435346658cca 0x48c00546918e1e 0x4840054875823e 0x1c643674877823a))) (q (q (w 0x1a7243cc6db0d9f 0x1c4434c487b8cce 0x21ee43d86d48d33 0x21d643b88750f5d) (w 0x1dea43ec6cf0e19 0x138c1b4487f8a1e 0x7f41ac44e789ce 0x21a2440c3350cae)) (q (w 0x120c243486985be 0x220e0d08216890f 0x2a442c86f069d 0x22261d988878862) (w 0x4b609780090259 0x18a2097c7190d19 0x20ac314468d8e0e 0x199e33386928e0f))))) (q (q (q (q (w 0x1b12445c7050d91 0x223637f86c58e32 0x1b2a447c09b01cd 0x74c10d468d8d1a) (w 0x224e11783589123 0x68415a4895866a 0x226626e8368912f 0x1b6a44dc4770f09)) (q (w 0x1c44387489d8d8a 0x122624486388e1f 0x18da44fc1bd0319 0xafc40048a18386) (w 0x632451c79d0f82 0x197c34448a5845e 0xd82130c68104c2 0x16d43ba465f8d62))) (q (q (w 0x1a0a454c781114f 0x87a331c1850cc6 0x87a341c1dd00ce 0xaa400588ab8082) (w 0x74418483050142 0x22be3038638915b 0xc12458c2351149 0x22ce18f835503e6)) (q (w 0x18e431d860b113d 0x22d61918306913f 0x22de18380470609 0x85a45cc1dd0015) (w 0x77c2c448bb83be 0x22fe11e8354917b 0x1612460c6990d1d 0x1c4436848c38a56)))) (q (q (q (w 0x1294462c6c70da3 0x23263038634918f 0x232e3f285550fc1 0x23360cb85590a99) (w 0x1e3e3c785550f25 0x18ec14d81c30319 0xd62467c1fb0c72 0x234e19a88d18486)) (q (w 0xd5c1ad8495119d 0x312467c2cf02ee 0x51614c844b028a 0x684458828d055d) (w 0x1e042d8877e8533 0x235e0d0854c91ab 0x1dd246cc1a1043d 0x23763be88db8b7e))) (q (q (w 0x1dd446fc5bb0efd 0xc44187876a91c3 0x1dc4341800a91c7 0x23742aa88a88d07) (w 0x774455830891cb 0x239e14780c49157 0x19c474c1dd0435 0x7542ce858691d7)) (q (w 0xe642b445878756 0x203a476c5df0bb6 0x872477c5b90b66 0xc12478c193046a) (w 0xac2479c31d04c6 0x178247ac0d304de 0x1e4a47bc397073a 0x1e423c9c80f0b7a)))))) (q (q (q (q (q (w 0x1e463c985b70b62 0x1e363c685bd0ff5 0x1d7c40184cb0fd5 0xff42ab83a28f27) (w 0x7d410085888747 0xd941b3841891f3 0xc4c0e782f691f7 0x61c0c582ea839f)) (q (w 0x23fe111835091fb 0x240618480a104f5 0x1c143794903860a 0x202482c69b0de7) (w 0x1bba483c03d0086 0xf342d647198e32 0x242e2f085db1213 0xd8c1e685690bc1))) (q (q (w 0xba2486c8ed0b5a 0x93a487c1870316 0x1a441a64911837e 0x245602f800a9227) (w 0x1c44347491780c6 0x19ac377468f8de2 0x1bbe34b86fe8cd7 0x24661458293060d)) (q (w 0x632380c70f0e01 0x217417a491b83e6 0x6fc0c6485d869a 0x247e3858658923b) (w 0x1e12490c47f0c51 0x1c4437849238bfe 0x249622380c48de3 0x1f12493c39f0065)))) (q (q (q (w 0x1e1a494c813057e 0x196400149239246 0x17fc2f646598cb6 0xa9c41c862a8cb7) (w 0x8740f981e89257 0xafc3a8492d843e 0xd041aa492f857a 0x24ce15e87949263)) (q (w 0x1a7a49ac3fd06d1 0xb0449046698cd2 0x248634b870c8d3f 0x24de02380490b19) (w 0x176c2ef83990829 0x10c022858c9273 0x24f615f83509277 0x161249fc7030c55))) (q (q (w 0x112427949418b26 0x17f418686549287 0x251e46082a2928b 0x1dca4a4c5930ca1) (w 0x91c0c6494b857e 0x226626c8898929b 0x19524a7c4450c39 0xbca4a8c4bd0bfa)) (q (w 0xa6c32848c19182 0x7ec10d49538cae 0x6dc10d495583ea 0x194414d861c92af) (w 0x96c17a49598cae 0x25762ab85d892b7 0x195a4afc58f0bb1 0x1c2c36149618892))))) (q (q (q (q (w 0x1c2c35f46c38d62 0x258e2ff87dc8d7f 0x19524b2c5510c55 0x164432449678646) (w 0x25a616087c88b23 0xda24b5c3750a89 0xc4c3ab44d589aa 0x25be221836892db)) (q (w 0x15a24b8c18b04ad 0x25ce2ec85df0386 0xda24bac49106d1 0x61c17649778722) (w 0x18ec14b861e92f3 0x134c26a497b8c6a 0x135623e862889a7 0x94e12a818704a5))) (q (q (w 0x18d431c81c70acd 0x25f60e1863a84ab 0x25fe1ad829306b1 0xd84001891f0d61) (w 0xd5c0df82ea8d63 0x10341b4491f86b2 0x260e13882b49303 0xc224c2c2710615)) (q (w 0x7ec1ab4987863e 0x1114328498986b6 0x193c14d83429317 0x26361c883828c9f) (w 0x13da4c7c8850a19 0x144227ac4f506ce 0x6e40c644f787ee 0x264e22485f49323)))) (q (q (q (w 0x265631a81c70c71 0x1882130c2610309 0x9c42fd4997888a 0x266e13282b09333) (w 0x26761cc838f0a99 0xd324cfc2010319 0x17cc30e49a18632 0x1c1c1a649a38522)) (q (w 0x26961e885ac8e0f 0x17824d3c2490bb5 0x227428849a98aaa 0xd5a4d6c4591357) (w 0x12341b449af82d2 0x15442f049b18926 0xb141a8862b0442 0x25d624589749367))) (q (q (w 0xc124c0c4071301 0x129a4dac2910536 0x255c10f49b78986 0x129443c850c92af) (w 0x17a437186f49373 0x1a8c36049bb8daa 0x1b0600183a70cc2 0x26f60c6859b0c41)) (q (w 0x632333c6670d95 0xb840c649bf8b2e 0x1b24419850c9383 0x20ce2ac85468d93) (w 0x1c1a4e1c1f903c9 0xb4c15949c5856e 0xc844d749c78332 0x1ae635c83609393))))))) (q (q (q (q (q (q (w 0x20ca4e5c337135d 0x20ce0c685af033a 0x18d24e6c6910c91 0x7e42c649cf8ba2) (w 0x58c4d649d18b5e 0x1b8c36549d3819a 0x27560f1884c8d97 0x26824ebc3b10015)) (q (w 0x1a524ecc6e50d5a 0xc4c17a46958d5e 0x27760bb835693b7 0xe1e281838707d9) (w 0xabc15880210351 0x278616a818c93bf 0x180c35b86d90df1 0x6fc159460386c2))) (q (q (w 0x1be604f82b08d6f 0x15742a381b90c75 0x27960cd854693c7 0x1acc1b049e78aba) (w 0x151c01283828d67 0xdfc2a749e98a8a 0x1514420854e93d7 0x27b617d82769083)) (q (w 0x19424f7c5550c69 0x6f42b349f18c0e 0x182c13385f893e7 0x17ec148862093eb) (w 0x1c0c31249f78bea 0x27ee20585de93f3 0xd5a4fec5610319 0x1b0c1b049ff8a36)))) (q (q (q (w 0x1b5637186d48d87 0x1942371c0bd089d 0x27642864a0189b2 0x160c02583b493b3) (w 0x138c3284a038b0a 0x90c0c644e38c1a 0x281e2a885da940b 0x792504c4e70ca1)) (q (w 0x2a505c2fb03ea 0x24843234a0d813a 0x28462aa85d8941f 0x284e1588021055d) (w 0x18e250ac0490769 0x25c4734a1785a2 0xe8e1ba83a291cf 0xa624e3c0d7138d))) (q (q (w 0x11e44e9429986a6 0x1986330800286a7 0x612001c65d0005 0x1a040c2465d8cfe) (w 0xd8635a8360830b 0x19d233dc7110cf5 0x1abc33b46758e0a 0x19f6357867c8cef)) (q (w 0x1a1233fc70b0dcd 0x1bf400146818e16 0x1a1637e86b28007 0x19b2357c6ed0dd1) (w 0x1bb40c2466d8dda 0xd863768360830b 0x1a2a359c6d90d75 0x1a8c330468b8d46))))) (q (q (q (q (w 0x1a8e0de88508cc3 0x9da35ac43f1345 0xe0421946bb834a 0x63236cc0a50016) (w 0x4544ed46e783ea 0x1bb60fd818c8dd3 0x177a37ec30f0699 0x11c0f3470587a2)) (q (w 0x1c46124818c8e17 0x2146314888d08ad 0x264a388c2430e21 0x10fc2fd4993887a) (w 0x7f42d649a38bee 0x16aa4e9c5d90bc2 0x198a4edc6550402 0x21f42534317862e))) (q (q (w 0xc4c26581150c92 0x286e30489ee9433 0xdb61b8836d0d61 0xd3a1b8c33306b1) (w 0x27c21946b1939a 0x24460fe8910943b 0x18aa50fc0a50865 0x1544510c3511056)) (q (w 0x288e2ef85d90442 0x964512c41b0bf1 0x163c11086b0944f 0x1ac62aa85d90bc2) (w 0x286a514c3230cad 0x21f42524a2b8916 0x2146066885090fb 0x191a4e0c2db1381)))) (q (q (q (w 0x21f6189811510fa 0x128c2f485730c85 0x179c25245738e1e 0x1952516c6470dd2) (w 0x7e42d74a2f865a 0x28ce06684569463 0x214251ac01d0015 0x164c50148518582)) (q (w 0xd344a28628946f 0x1b3436286ad0dfe 0x28e629c85e8928b 0x63243ec4cb10f9) (w 0xc7c1ac4a3b865e 0x24442ec4a3d8486 0x184c4ed86509223 0x28fe309865093b7))) (q (q (w 0x28b2520c55513d1 0x195a516c4cb022a 0x9641834a438536 0x26ee4dd84a2948b) (w 0x263a523c3c50b05 0x1b0c2104a4982ba 0x1b0e370850a8843 0x292e27684ef06d1)) (q (w 0x110c4c54a4d8cae 0x92c122818c9317 0x29464c58958949f 0x257a529c1630699) (w 0x9341ac495f8aa2 0x295e2ac85d894ab 0x29662ef83990bb5 0x160a52dc52b13ed)))))) (q (q (q (q (q (w 0x108c2fa4a5d8a56 0x183c2fb4a5f8c1a 0x298e0cd82b294c3 0x160a532c1b70319) (w 0x1432533c595075a 0x29ae3238a6990d6 0x29b61a6886f0a19 0x29be2a783930a8d)) (q (w 0x2922538c3230611 0xf145014a73861e 0x259253ac52b14ba 0xa3413d4965856e) (w 0x218253bc30b0612 0xc2253cc397073a 0x29f60f18a7b8242 0x29fe06c80d50015))) (q (q (w 0x2a061da80090865 0x16342c181d90b5d 0xd8c2ab89d29507 0x280c2ab852e950b) (w 0xaba543c59310c2 0x24c0624a8984e2 0x632545c10b021a 0x136c1b44a8d8656)) (q (w 0x9341ad44df89be 0x16341e88a30951f 0x17f431b4a318b06 0x1c3c1a68647056e) (w 0x143c37286dd0d5a 0x1ac62aa86b107de 0x1922548c2d106a9 0xc4c549c50f10d6)))) (q (q (q (w 0x940d34a9589a2 0x2a662cf8650952f 0x2a5e2a38a970a89 0xad4159828b04f9) (w 0x2a7623786389537 0xda254fc5950b05 0x12041b44aa18abe 0x156c2a24481890a)) (q (w 0x15141c889e8890b 0x125c24783689547 0x2a9e171835a954b 0x15544f7844912f5) (w 0x110c1e588209553 0xd942af897a9043 0x2ab62ca85d89557 0x2abe2cd88f90cad))) (q (q (w 0xda2558c2e50319 0xb8c31d4ab38b32 0x2ade188834c956b 0x195a55cc311069d) (w 0x195255dc59b0656 0x25ea55ec615064e 0xad255fc3650732 0xb2c31c4ac184de)) (q (w 0x2b164f1818c9587 0x2b1e2cd833b0cad 0x1574564c2d50c75 0x2b360df863a9597) (w 0x2b3e2c985610bb6 0x93a568c6150319 0x16d43c74ad383e6 0x2604430478f8b7e))))) (q (q (q (q (w 0x2b5e188898e95ab 0x66c56cc2630319 0x263256dc2b30562 0x26045564add8046) (w 0xe9436784a2955b 0x2b0e3058ac295bf 0x191a570c9950319 0x278c54b49139226)) (q (w 0x2b9618886b095c7 0x28ea573c2010ca9 0xb5c31c4a3b8666 0x2bae138830695d3) (w 0x2bb6305826b0bf1 0x194a577c0550101 0x287c2fb4af18b42 0xc7c1aa4a1f8bea))) (q (q (w 0x28b61898a2c95e7 0xda257ac1c30acd 0x20843284af78b2a 0x1af41af837295f3) (w 0xdc04786610d82 0x115425184a50022 0x17f4323435f88ae 0x1af614d818c8cc3)) (q (w 0x95257dc6170c71 0xe9a57ec3650c26 0x6a21d3c65f0d7e 0x177a0d4c5610aaa) (w 0x28ca35fc597048a 0x276c1b44a3388f2 0x226451f836893b7 0x2bfe01b83a6947f)))) (q (q (q (w 0xdca580c3270319 0xdce22b84550022 0x17fc31285c50c85 0xda42cc89588b8b) (w 0xd7e20e835e9607 0x164c53c898b0931 0x1c3c41485c4960b 0x171628586dd0dbe)) (q (w 0x2c1e31585cd06a1 0xd6a54fc3ab153d 0x17fc3234b0982fa 0x1c0e381850c9617) (w 0x2c3619a83310319 0x198a587c36509e5 0x1892113c2270456 0x171c2e586430e02))) (q (q (w 0xa92115c5ff0b8a 0x9fc34345c58bce 0x171e215836884ff 0x15322f3c2d106ad) (w 0x18242fa46878aa2 0x24d61fc89349623 0x164c53c898b06d1 0x209641286e494f3)) (q (w 0xd62589c1bf0bc1 0x2c5612185df0402 0x25aa4d3c559134d 0x9d4185496b8aae) (w 0x1b14367835e962f 0x1b021afc50d0db6 0xdfc2a643bd877a 0x27e42884b19834a)))))))) (q (q (q (q (q (q (q (w 0x2c6e14b818c93f3 0x256258ec6cb0de9 0x6324acc3670b3e 0xb9431d4b1f8b42) (w 0xdd42424b218aba 0x157416a8636890b 0x2c961b385aa9647 0x115a593c3330319)) (q (w 0x107422a4b29883a 0x2cb62ff87069657 0x116a597c84d060d 0x2c0a22dc4a3118a) (w 0x27041ab4b0389ce 0x2cce30a86389663 0x18d259ac6150ca9 0x2ce63288b379042))) (q (q (w 0x195259dc5990ca1 0x183c3294b3d8c1e 0xda41e885d8967f 0x2d0e2d089c09683) (w 0x17625a2c2e10c75 0x2d1e2cf86510c5a 0x187a5a4c31d0319 0x2d3631b8b4b888a)) (q (w 0x2d3e268815b14d5 0x12925a8c3c900b1 0x14ac4204b53822a 0x8404f800a9083) (w 0x8740d1852c96ab 0x78c1844b5783be 0x2b5e2618ad696b3 0x263a5adc1e10b11)))) (q (q (q (w 0x13444ec4b5d8442 0xc64268898e93b3 0x1e9616287a496bf 0x2ae25b0c1df0615) (w 0x16325b1c4c310e2 0xc4c3244b658a56 0x11fc1628a6c96cf 0x2dae192818c96d3)) (q (w 0xa143234b6d8652 0xda2142c315069a 0x29ca272c4e909ca 0xa3418544e9898a) (w 0x4941844a738612 0x2dc626289b896df 0x2dce222843b0be9 0x1325bac0610439))) (q (q (w 0x77c184404d83c2 0x22f42ea821a96ef 0x14ac5b94b7983be 0x2df6119821a96f7) (w 0x87a5bfc43b0865 0x19525c0c9570356 0x130c2854b83851a 0x2cac20e88c68a17)) (q (w 0x122c5568974918f 0x2e160cb8546955b 0x128a5c3c4bd0a19 0xc1243cc50d10f2) (w 0xf1c1da4b8984d6 0x127a5c5c58d0b0a 0xd6a24ec49d06ca 0xd5a24fc24705be))))) (q (q (q (q (w 0x2e3e1978b8d85b2 0xc1a1b8c24106e1 0x4740a54b9184ea 0xcbc1ab4b93865a) (w 0x53404a8150972b 0x2e660de81aa972f 0x274652e852b13a1 0x2a8c5cdc39d06d1)) (q (w 0x17da5cec52b16f6 0x85a5cfc26b0c16 0xc7c5a44ba1832e 0xc2405083049693) (w 0x2e960fd85de9747 0x5240a581ff00b1 0x26c020800a974f 0x1dcc186834e9753))) (q (q (w 0x2eb60ad87549757 0xc4c0e789210b21 0x164618c8754839f 0x2ebe03380690015) (w 0x24aa5d8c29104f5 0x15142a78551031e 0x61c11988ec9767 0x2ede1e18414976b)) (q (w 0xaca53bc1dd14ed 0x7e42ed4bb98342 0x153c0de81a69777 0x5641a74bbd8a8a) (w 0x251c17a4bbf861e 0x16344e18582928f 0x2f061ce854c9387 0x194c5e1c3d109e5)))) (q (q (q (w 0x2f162fb82fd0caa 0x17b25e3c2910c6d 0x163c2c445ed84b6 0x2f2e12d82a29793) (w 0xa8a5e6c2910ca5 0x1dca5e7c6a5025e 0x7c2a74bd1869a 0x7345e44bd3803a)) (q (w 0x1c0638086449793 0x18da5eac5550a8d 0x2a5c57181b9088a 0x169432b4bd78a8e) (w 0x2bde47b8af697b3 0x4d2488c9110bc1 0x1762055c1110156 0x2e6c31b41118abe))) (q (q (w 0x27b42c54b9b90b2 0x194432983c5051a 0x12ac32a49ed8b32 0x216425a858d05f6) (w 0x12041ce8a1f0c6e 0x17d405289ed06d2 0x27b65b986070bee 0x6342cd832b0ca5)) (q (w 0x18e44ca88590516 0x17dc2fa80a513da 0xf1c2c649ed8c0e 0x117450f4bdb8b0a) (w 0x2f7e0ef882297bb 0xe742b3818904ee 0x2f6c2fb85f5014a 0x2f865b9839d06d2)))))) (q (q (q (q (q (w 0x6342ce81d90b15 0xd8c1d6849b05ca 0x12d4541458b8516 0x27b421684f90b16) (w 0x2f8431b885916e6 0x162e2fb85f5014a 0x1de4541c4c30f0d 0x17d42c58bdc97c3)) (q (w 0x26345de458b96e6 0x1f325eec1e5000a 0x1b6c36285b508aa 0x2f96268850c97c7) (w 0x16d43ee875917c6 0x40c0a9877b0f02 0x153c1b580230032 0x2f740f0800b0346))) (q (q (w 0xa34135828f029e 0x18cc2ae849b031a 0x2a8c1e9859d06c6 0x140452e89d10b1a) (w 0x12d425b84ab09f2 0x106c4f6845d143e 0x11bc2fb85f5014a 0x18da2c5c58b16e6)) (q (w 0xda42b288f7037e 0x16345cf81d9031a 0x287c53384b51736 0x2945b9858b08ba) (w 0x161222ec5f70bea 0x16dc3c0458b8b2e 0x86c3acc76d0c67 0xc24024800b17a6)))) (q (q (q (w 0x16140fe82010b1a 0x6340ec858b04aa 0x18e442c89950516 0x17d422e85f7014a) (w 0x141c18bbc84ab 0x12d450f4b9b876a 0x140c50a4bdd8bea 0xd945ee842d0612)) (q (w 0x16342c2820104aa 0x63442c81d917b6 0x11744ca86390516 0x9562fb85f5014a) (w 0x1dcc216c15d0ea9 0x28560f0821e88bb 0x1045eecba30015 0x2f8e10d8217003a))) (q (q (w 0x86c10b80411469 0x2f9e5a48358946b 0x7445f1cbe30611 0x6325f5c18d17d3) (w 0x112430e4bed83a2 0x189a5f7c6570ca6 0x17dc3c147018e02 0x2fce1198a3497e3)) (q (w 0x2fd60cf80d70569 0x2fde2fb89a310a9 0xc1a381c7030c51 0x9a5fcc30b03ea) (w 0x29bc1c14bfb86fe 0x2ffe295854e97fb 0xc12600c52b0a8d 0x6e410b4c038526))))) (q (q (q (q (w 0xcac4814c05837e 0x302621e8432980f 0x19424b0c9610c39 0x7544964ae795ce) (w 0x16845da4c0b843e 0x303e2cd8584981b 0x25541844c1183aa 0xa2c6014c1383a2)) (q (w 0x186e4b0861a9807 0xfde1f983f70fad 0x1dae26184c50ed5 0x25863fa847f0e89) (w 0x176a60ac9810bc1 0x67c15a4c178b26 0x306e1f985109833 0xc1a60ec2db0319))) (q (q (w 0x1fda60fc91904f6 0x1dae3b5875d09a2 0x194a4b1c9630fb1 0x1b245944c218c0e) (w 0x2241e7805a8d93 0x24940814c238102 0xc741ab49258216 0x309e1e885aa984b)) (q (w 0x30a632a865303be 0x2e2a615c2971806 0x77c2c64c2d83be 0x28962fe8a24985f) (w 0xc74618cc050319 0x1dac3c94c33863e 0x30d60ef8c048f27 0x17e261bc2e106b5)))) (q (q (q (w 0x1dda61ccb910146 0x309c32a4c3b89f6 0x77c4854c278ca6 0x30ac1ab4c3d842e) (w 0x12c46044c2b863a 0x310627d877a987f 0x872621c4d10ea9 0x311e5e98c458346)) (q (w 0x634624c19516e9 0x312e0e881dd0016 0x3136030805d0015 0xd2a625cc4b0436) (w 0x103c1b44bcf979e 0x8410e440f8812 0x7e40c64c4f8036 0x314e6278a0c98a3))) (q (q (w 0x63262ac2b3055e 0x316611c8c578466 0xf2c273889909e5 0x2fa262dc4491496) (w 0x1db262ec20103fa 0x31863be8c5f8b82 0x1df2631c1a5033e 0x16f42dc876d0342)) (q (w 0x319e0ea858a98cb 0x18dc31c839d13e5 0xd944f9863a98d3 0x27ce634861f088a) (w 0xc1a635c3670829 0xa4414d89b5008e 0x7e40fe821698db 0x87402181e898df))))))) (q (q (q (q (q (q (w 0x6e40c38c0518e3 0xc40824c73837e 0x2dbe1968b6e98eb 0x2a1263bc32306a9) (w 0x299263cc3651302 0x29962ec85e10b42 0x290e2c98a431291 0x316e3298c5b0cad)) (q (w 0x1db263dc5550bb5 0x1dd41198c7d8b86 0x31fe2d08a5907fa 0x85a640c5c30ee9) (w 0x7d42c58c838a7e 0x2ed462d81fb0bb6 0x139c32889810c26 0x1684640876d18fe))) (q (q (w 0x2abc4704c8591c2 0x321420a8bb70796 0x11dc4fc4bb798fe 0x1e142fe85030eee) (w 0xfbc26c8a3f0ca2 0x10043bd893507f2 0x1dfa642c5db0aa2 0x129c1d2857911f2)) (q (w 0x1b6c33486cf05ee 0x131408a850f0dca 0x10043bd8c850ef2 0xfbc38e8159176e) (w 0xcec3aa81fb061a 0xcd419587710ee6 0x2ede2d08c7f18b6 0x238425383a511f1)))) (q (q (q (w 0x45428786db0d9e 0x1dda642c15d098a 0x15444fc847709fe 0x19442fe87850bb6) (w 0x32143bc8a3f09b2 0x102c3bd836902ba 0x1dcc5db8413080a 0x7ec19a87710eaa)) (q (w 0x31fc62d832b0676 0x194a5dbc5a107de 0x1dfa63fc615064e 0x321e3be8c858b72) (w 0x1284279844313de 0x1dea099c1330a0e 0x1de43aa813309ce 0x17842af88991496))) (q (q (w 0x164c55e83d10c2a 0x174459b413398fe 0x58c412850c966f 0xadc16d87390ee6) (w 0x18d431b846f154a 0x18d2412c4bd0c2a 0x20943bd84e70922 0x2cdc09982210ba6)) (q (w 0x185455e8c7f07a2 0x192c0df85da8267 0x2cde2b089950c76 0x2084644c5611625) (w 0x18dc32585d89917 0x158459b88211916 0x322e1708c76966f 0x17821a9c3530e71))))) (q (q (q (q (w 0x1aac370851107de 0x1dcc39c8163069a 0xb8417281bf061a 0x158431b8655056e) (w 0xfbc2ec4c8d88de 0x323e35586e10a22 0x323c1a782210bb5 0xc34196875502ba)) (q (w 0x23dc1b44c8f8cae 0x324e2de876c9923 0x167c3bf8c9118b2 0x184c2378c8f0b26) (w 0x323e2b08b37191a 0x323c3b9824918ed 0x323659b8c8d0c62 0x323e4ba8407168d))) (q (q (w 0x323659b8c8d0ef6 0x17842a3893511b9 0x184c0dc81bf0a62 0x2b3c4ca863b0c0e) (w 0x4cc0c68561191a 0x151c2dc877c8267 0x1dfc29881b9191b 0x181c2b08acf0c76)) (q (w 0x185431a4c91932a 0x325e2738654992b 0x2b41c484790841 0x143c286825b0782) (w 0x2d4c0558137026a 0x1b3c33d86e105ea 0x1a9435386ab0d2e 0x1d541878115069a)))) (q (q (q (w 0x12f444c8a4b0ef2 0x325c3bd81630caa 0xb2c3b987390ede 0xadc14982db05ba) (w 0x194a056c55f0c2a 0x2b431c43898b26 0x32440c68615192a 0x2a62056c1330ee2)) (q (w 0x3212210c97509ce 0x15543be862d1292 0x13a411085de9533 0x167c32983310ee6) (w 0x110c3bc875506d2 0x2a6444c8a4b1042 0x18b40c684210ef6 0x4cc3b885610abe))) (q (q (w 0x18da210c0ad08de 0x321630a8a998526 0x1dec2f082211049 0x194c410859f12ea) (w 0x632412c615190a 0x10840568825166e 0x2cde5898636904b 0x181c2988a651919)) (q (w 0x2996430877f166e 0x1dec0b288850a21 0x316c4c5830d1302 0x1dcc1cb83ef08de) (w 0x293c12485d50e3a 0x324a442ca650442 0x32163bf863718e6 0x3212646c2e10c6d)))))) (q (q (q (q (q (w 0x305c2cf83690c26 0x29941cb88850bb6 0x10840568133031a 0x185454c8654815b) (w 0x2b62108825015a 0x4aa099c8bf0ed9 0xc1418380471872 0x209620883688843)) (q (w 0x1952442c5550ef9 0x12045bf4a658672 0x321626187789533 0x140c3ba4c918a1a) (w 0x140c4544c958b86 0xe741c8882e992f 0x17dc30584989933 0x2c0c6826d09fa))) (q (q (w 0x1db42c381e1032e 0x1e0445485b706fa 0x14ac5bd836917b6 0x244e14587804a) (w 0x326e0cd819704ee 0x17ec30589d5031a 0x2dfa64ec52b0bea 0x17d42fb80a50a02)) (q (w 0x18b42c38546993f 0x2dec1b48a9f193e 0x161e1ba837d0a56 0x327e295860b1589) (w 0x14ac1b38501143d 0x99c4f3818c9943 0xec465089d113da 0x17dc4f780a50016)))) (q (q (q (w 0xdf42958587193e 0xeac2e3458786fe 0x7e40ed8a5d0016 0x161e1ba837f0b0e) (w 0xec41b4842b0015 0x14ac2c3858d17b6 0x151a2c3c37506fe 0x32740c685c78aba)) (q (w 0x2f6c1d58a5d0b3a 0x17d4304860b06d2 0xdd41bf852b0b0e 0x11cc23d8afe8b0f) (w 0x1b3c22a84a3094a 0x132c321870d0d8a 0x28c3bc814f0eaa 0x11ce20d87770862))) (q (q (w 0x11ca23dc5010865 0x287c2fe86210536 0x27dc23d84310132 0xf441e985990f0e) (w 0xeec1d58a5d0b1e 0xf54295856d06ce 0x54c0a444738f0a 0x1b6c374850d0eaa)) (q (w 0x115436686c50cd2 0x13f43bd84c308ee 0x164c319447b8f0e 0xf43b8876d08f6) (w 0x16344ea81e1008e 0x1de400583b114ba 0x106c21384410856 0x268c12c89930eee))))) (q (q (q (q (w 0x326c2a3447b8a56 0x7e44ea818d0ab2 0x14ac52e858d13a2 0x1ba4377862495ff) (w 0x53c54b87550aa2 0x794505818703ee 0x1772377c77104b2 0x319c62c818d0ab2)) (q (w 0x17822eec57f0dde 0x6342ac8547036e 0x1dec23b85dd0b16 0x1d522eec3b109fa) (w 0x28641018201029e 0x1bbe3c3858f0b5e 0x61c0ea856b152d 0x151c0e1821c9417))) (q (q (w 0x6340f281971937 0x177437788c31416 0x213413980a10ee2 0xf9c1ed83b10016) (w 0x1de43c38aff074a 0x17f4308844d0c1a 0x268c23d85f50a02 0x1e1423983691326)) (q (w 0xdfc1ba87770b0e 0xdf61b5852b06fa 0x29bc2ac8c970705 0x6340f281970a8e) (w 0xf6e025837d0a56 0xed432b836713ed 0xe4c1c184ff14ea 0x61c0fa81d5152e)))) (q (q (q (w 0x294136827307b6 0x15fc1be852b000e 0x1bb42ef43db8096 0xaca1f3c5590cae) (w 0xf9c2b58473838e 0x27dc50f860f04ee 0xed41b383c30db2 0x8c012857f14ea)) (q (w 0x2c1bd838113d2 0x14ac1be804b07b6 0x6340ea8c7c87cf 0x17d4308827708e6) (w 0xf9c1d68369084e 0xdec012802313d2 0x14ac1ed800b0702 0xf6e025837d0eea))) (q (q (w 0x4243b983f106a5 0x13e422683550ef6 0xda45ce84270bea 0x1dd41b5852b075a) (w 0x27da1a9c37d0eee 0xed41b386d90cae 0x70c3c0835314ea 0x6344f48559038e)) (q (w 0xe041bd80190046 0xbec42681d90ede 0x14ac1ed826b04e2 0xd4e025857f06fa) (w 0xf6e1c180070865 0xf6a1f3c3811061 0x280a23dc369075a 0x11ec1b1837b110e))))))))) (q (q (q (q (q (q (q (q (w 0xd4c2fd89a307ce 0xdf4295857f0096 0x161e4448a8086a7 0x27dc2eec5931151) (w 0xd941bc837b0b0e 0xd4c5ed858506fa 0x13fc1c146d98a56 0x162c2b546ed800e)) (q (w 0xe0441989e9030e 0x184430686ed0016 0xdf41d984270bea 0x2f6c36c83690b0a) (w 0x2a5a376c52b06a6 0x1bbc3b88c5d04e2 0x16140c6858b0ad6 0x2f6c1b489a31326))) (q (q (w 0x65c63e48318a56 0x61c2d785590a8e 0x17d4308844d1062 0x1241c1842314be) (w 0x1bb43bc83b5000a 0x16145ed86d906d2 0x1dd429583a506a6 0x184457f435386fa)) (q (w 0x268c2118a5f0bea 0xac236cc52b06ce 0x15ac54b826717ee 0x11cc2a346ed8312) (w 0x6342fb82770336 0x27dc23486ed0c42 0x1b641b485950b32 0x240f081e30706)))) (q (q (q (w 0x29740fc837d000a 0x11a629583530b1a 0xf9c36c8ab313ed 0xd4c52e852b0702) (w 0xf6c2cc89f688e7 0x7921edc52b06d2 0x20cc2e9826b043a 0x163452e81f913a2)) (q (w 0x14ac4d1836717a6 0xe0c2a083db0bba 0x14ac234847313d2 0xf6e1a98a5d06fa) (w 0x17d4308860d1065 0x22a2234c367084e 0xe0c234836914ce 0x163452e81f906fa))) (q (q (w 0x13fc1ed852b06a6 0x78463e43db87b6 0xdf41a9858d0eea 0x192c25d44698a56) (w 0x17d42fd89f70142 0x11f442844738862 0x26408487390db3 0x9d42fd841b16aa)) (q (w 0x66c0cb876f1386 0x7e4307818d0372 0x17f4295858d14ba 0x2144158876e8ddb) (w 0x264084873908fa 0x215420d80a516aa 0x287c2fe86ed13ee 0x1ddc234800b08e6))))) (q (q (q (q (w 0xde41bd839514de 0x29741ed83650722 0x266295878506a6 0x29742c681f91589) (w 0xd8c1c8837b0b0e 0x182c304837d0a56 0x157462843538132 0x11ec4f48bdb14ba)) (q (w 0x14ac1f3835306d2 0x264305860906fa 0x151c0128c9c86a7 0x29740fc818d0aba) (w 0x20f21cac0990a56 0xf6e2a38a97004a 0xf0c1e38a111151 0xdf41b48bdb072a))) (q (q (w 0x14ac04c860b0c12 0xf6c63388a8872b 0x2b141be852b030e 0x17ec1ca83910ab6) (w 0x264295860b06a6 0x17dc133825486a7 0xd9c1da43958a56 0x302c4e1847b096a)) (q (w 0x9521edc52b0bea 0xe540c683db04e2 0x2f4c01289e90aba 0xf9c052800b06f6) (w 0x14ac1a985f50bee 0xe0a1a9c09906fa 0x2a6431a84650ab6 0x2f6c00480050bea)))) (q (q (q (w 0xd4c0ed858d0766 0xdee1be852b0132 0x156c53782a90c75 0xdec30483690722) (w 0x279c0c681db17b6 0x14ac04c835304ce 0x2b8c62e818c86f7 0xda41c8855b13c6)) (q (w 0x9dc4ea858517b6 0x1429586090c16 0xdec04c83530012 0x264295837b04aa) (w 0xda41bc858686f7 0x141be858d17b6 0xdec4d185fb06a6 0xdf445443798a56))) (q (q (w 0xda447b89e286fb 0x151c0db837d0b2a 0x76c52e818d0aba 0x268c30583790096) (w 0x2641a9837b0bee 0x155c1b440998a56 0xd8c4e843538b2a 0xde630783530ad6)) (q (w 0x99c2fb89a30c16 0x76c52e8bbd031a 0x6f4002804b03c2 0x264417852b0a9e) (w 0x2940d1800a83b7 0x2e7c2fa85f703ca 0x68c0f2437b8c16 0x17dc052826b0016)))))) (q (q (q (q (q (w 0x18441bc437d8bea 0x15fc0c6837b06fa 0x14ac2a781bd03f2 0xde60ed8099105e) (w 0x10ca1cac5b70ed9 0x1c18384b9192a 0x29743b68bbd03ca 0x2d54158829b06f2)) (q (w 0xa5c307861113ee 0x62c1bd837d0522 0x14ac04c854f03b6 0x1d54436814a87b7) (w 0x128c08a84bd0986 0x5dc3b943e78952 0x11dc15f81070ef6 0x20a4312862708de))) (q (q (w 0x1b6439c83e70da6 0x10bc05187790eee 0x68c424800b1112 0xac43b783db040e) (w 0x27dc3c3841b16aa 0xa6c14b829d0c1e 0x1e142fe86110522 0x153c0c5837b06fa)) (q (w 0x26441785510a56 0xde452e83a503b6 0xdf635d800a86f7 0x155431943db814a) (w 0x17dc4d1862107cf 0x7543b681db07b6 0xdec0c6863f03b2 0x20bc295854f037a)))) (q (q (q (w 0x9cc5de43db8132 0xdf62a7837d000e 0x1d62217c4bd0cad 0x2edc2ef446583aa) (w 0xf6c3c3863308d3 0x7643b6837d0bf6 0xdec0c681f303aa 0x153c0de81db06f2)) (q (w 0x76e04c882f0a56 0x68c00583b11151 0x164c3c085b70eda 0x16142c680990a9e) (w 0x9da1bcc52b03b6 0xdee0c581a118ba 0xd9431085f7072a 0x20bc2a781bd0ad6))) (q (q (w 0x16bc0c587810132 0x76c2c2837917b6 0x182412a43958a56 0x264417855b06d2) (w 0xf6e29581db17b6 0x1dc41be80490ddd 0x11043bc83db04e2 0x268c2fa837b084e)) (q (w 0x156c1b486091326 0x20bc2d7818b072a 0x2f6c2c280990a9e 0x14ac0ed858d074a) (w 0x3345d9437b86f2 0x1dec39c84770582 0x8400b84fd0212 0x1dbc2a78bbd1736))))) (q (q (q (q (w 0x1240a7437d8eee 0xdf40d1800b007e 0x109c3bc8a190eaa 0xa3c2fa87710846) (w 0x99c135828d0516 0x264c5bd89a30c22 0x162c1a98785031a 0x1e1c1bd85550aae)) (q (w 0x20bc2a781bd06f2 0x16341d28bdb0132 0x14ac0ed85850b1e 0x63413689a286f3) (w 0x153c0de858b06a6 0x76c2c28099105e 0x21021a9c3790a56 0xda21bdc3650c12))) (q (q (w 0x166c1bd89f70ab6 0x29413685f5031a 0x264417854f037a 0x14ac0ed8bdb0b0a) (w 0x16ba136c35306f2 0x156c4de818b0c1e 0x9b42fb89a306d2 0x76c2c28bdb06a6)) (q (w 0x264417854f037a 0x18ec3c240998a56 0x2bca0edc46f08ee 0x107422d426d85a2) (w 0xde6168863a86a7 0xdee23b847d0e8d 0xdec3a884791001 0x1f7c23f874286f7)))) (q (q (q (w 0x8d4166835a86fb 0xd941b38416872b 0xdec1be87e687b7 0x1d0423c87cc86f7) (w 0x108e14882ae86fb 0x374005445b831a 0x11ce335864481bb 0x11ee3fd84790e95)) (q (w 0x12a6117833506a9 0x267c2ef44b9831a 0x1aee02182168b0f 0xacc157809d04f9) (w 0x1bb60c9818c8da7 0x80410b81a111d9 0x1dda377c18703ea 0x8723a1c78508ee))) (q (q (w 0xf4c02c46bb8d76 0x54432b803b0ea3 0x32043b647e78296 0x20ce04c87829063) (w 0x111457b483d8efa 0x210631d890b0c6e 0x10745948b1d0bdd 0x70c0de821c90a3)) (q (w 0x221e2b0890a90db 0x632444c2e313b9 0x26f6296899f832e 0x270e171832106ad) (w 0x274638e81650ef5 0xda24eec1df1369 0x5401949e78c2e 0x282e05d810c93ef))))))) (q (q (q (q (q (q (w 0x2a412c85fd053d 0x1c3c09a82f50c8e 0x2a6189867b0d32 0x282a34cc61906d1) (w 0x195a52fcaa505ba 0xe84086433d867a 0x126a2b4c569073a 0x2d42533c36306ce)) (q (w 0x170c3c74a75807e 0x2a064e887728f1f 0x127a562c169171d 0x5a44e14af782e6) (w 0x28063068a009387 0x2df257fc3fd0221 0x37c60c4b1d83aa 0x2d560c58c2a96a3))) (q (q (w 0x221a5afc15d16bd 0x1c0724887830e 0x9d461c40e381c6 0x29de0048a7681cb) (w 0x2da2543c363150d 0x18842fb4b6982c6 0x67c54d46219346 0x2cac2ff868c971f)) (q (w 0x2e6e436818c8d1b 0x2e625cec8fd06a9 0xd522a0c0250a82 0x2ef61638b9f8662) (w 0x15fc02581f903d1 0x3066163835497ef 0x23b2615c3c30769 0xaca61cc1a10326)))) (q (q (q (w 0x6846344c9d8036 0x28d2650c2b3193f 0x29bc2b54ca3808e 0x264c50f4ca58a8e) (w 0x329e28087789327 0x16142c1804b03c9 0x32ae14d86369953 0xfd639483f50fa1)) (q (w 0xaba656c0670015 0x2cac3bc4caf84ca 0x32ce51d83569963 0x16ba65ac3131615) (w 0x153a65bc58517b6 0x2ca43ef4bfd97fa 0x274a65cc7ff0fd6 0x1e0a4e9c5d907a6))) (q (q (w 0x77c5f14cbb8c42 0x11a62d08468997b 0x85a65fc09b0255 0x10040be4cc183aa) (w 0xf4c02d4cc3880a 0x331e0328084998b 0xc1a136c24304d9 0x1c2c1834cc98136)) (q (w 0xc740c588f31997 0x333e2c98a28999b 0x176a668c0db0561 0xb340c64cd38afa) (w 0x335e2d0865699ab 0x33662d0861b15e1 0x38266dc1f90609 0x8bc5794cdd8046))))) (q (q (q (q (w 0x206c2ff881695e7 0x23cc107835499bf 0x6143504ce1863a 0x1a8611a8354830b) (w 0x1240954ce385c2 0x632672cba30612 0x9ac3c14ce78c2e 0x33ae0d1852e99d3)) (q (w 0x2532676c0a30bf5 0xd5c1ad831f063a 0x33be017818c929b 0x1c72678c3b10b19) (w 0x25360a9815b129a 0x1dca679c5f90f05 0x2a4a6c15d129a 0x33de47a8cf5908a))) (q (q (w 0x33e656c83290611 0xc2a67dc23f0435 0x98c1814cf999f2 0x18410f4303864a) (w 0x33fe138830499fb 0x8c1594d018f06 0x2a2401082b09a07 0x2b641584d0584e2)) (q (w 0x1ae2683c0210332 0x1840054227844e 0x2ea600d8ba89a13 0xc12685cc4f0015) (w 0x11f45944d0d861a 0x3765a880dc9a1f 0x309c5f78b250c39 0x12cc6724b25852e)))) (q (q (q (w 0x2d4600e8c9c8967 0x32761cc83970c75 0x187a1bbc37707d9 0x2552688c27104c6) (w 0x87a689c30b0082 0x316410b4d15833e 0xc0e09083029a2f 0x1aea689cd130609)) (q (w 0x25f410b4d1983f6 0x34761938a8c9a37 0x161268fc93b1085 0x1de2690ccb703fa) (w 0x6841574d2389f2 0x349e3628b289a4b 0x1dea335c66b1615 0x348e26884cb1a46))) (q (q (w 0x28962528a250c8d 0x1782694c4fd0ee9 0x2d341bc4d2b8802 0x8d45d04d2d8ac2) (w 0x23542db88490eda 0xb7c39c4d2f8f02 0xc843aa8157129a 0x253618f831d031a)) (q (w 0x34bc698c5b30ef9 0x77c68b4d2f8f02 0x17042dc876d0efe 0x345e0de85590efa) (w 0x17842c783ef1525 0x34bc1248d170bb6 0x63418682ef129a 0x1dec268831f063a)))))) (q (q (q (q (q (w 0xc843aa83230f0e 0x49e0938a34929b 0x1dfa1b7c36f0ee9 0x18ea68bc7830132) (w 0x24aa697c6371696 0x24ae160847d019a 0x17aa699c25b0549 0x300c618447388e6)) (q (w 0x18dc6468c1c9863 0x278616589e0983b 0x25da646c327060d 0x25de2aa8ae317ae) (w 0x2b8e16981930565 0x26425ebc1d11745 0x264615a82b10526 0x34d62e085bd1009))) (q (q (w 0x34de1aa82430159 0x2b269cc555152d 0x18da69bcd37066a 0x102c1b44d3b8c0e) (w 0x2d0e5a18d369a7b 0x34da69fc3230609 0xc8c3294d419382 0x35160d586ba9a87)) (q (w 0x351e0c781cd042d 0x194c3178bb70bc5 0x35041218d37066a 0xec02c4b439686) (w 0x1d526a0c1510296 0xcc41ab4d49822a 0x35362de877e9a97 0x28326a7c4050bc1)))) (q (q (q (w 0x9ac5304d5181ae 0x354e0e8891c94c3 0x33fa607c1d9181d 0x341c1594d5583b2) (w 0x356616882ae9aaf 0x2a6adc55d1689 0x8414d8c6d1992 0xa4414b82af0562)) (q (w 0x17b620e85ec98db 0x97c300868b0df5 0x1d4019425f8506 0x273442940758736) (w 0x170c2de87d48507 0x2b6467082ae8c03 0xd545798235031a 0x214e11d83588d17))) (q (q (w 0x273618282a9042d 0xd62670c2710bf1 0x62c4bc4d5d8482 0x31be0d08c6e92f3) (w 0x357e10181fd010d 0x294a6b0c1950439 0xc5418b4d63858a 0x18ac415834a862f)) (q (w 0x359e4e3800a9acb 0x8045f14d6995b2 0x8c411b818c9ad7 0x133c26686b89adb) (w 0x35be1d9858c899f 0x6946b8c0d70565 0x35d60d189ea9ae7 0x35426bbc269060d))))) (q (q (q (q (w 0x21b46524d518766 0x7746894d798a8e 0x35ee08e800a9a27 0x6326beca6f06d1) (w 0x2a6bfc2c905a6 0x1a040c84d8194fa 0x1a060f0821a8323 0xecc02e80510099)) (q (w 0xd24380404d8246 0x1744744347868e 0x1c06033821a8693 0x1d6a474cbd317f9) (w 0x7c035475b89a2 0x360e034892c97a7 0x18e26c2c5550c6d 0x65c2e34d87892a))) (q (q (w 0x177a6c4c52b0b8f 0xeac2c44d8b8826 0x104c2f04d8d8b2a 0x16541d685889b1f) (w 0x17ec4d184329b23 0x19242ba84a69b27 0x28ae51589808aeb 0x289638786d11449)) (q (w 0x18e26cacc711741 0x17826cbc60b05b6 0xa2c45f4d99871e 0x156460b4d9b851a) (w 0x195c52c8a4a9b3b 0xfac2a74d9f8b42 0x2cc0734da1843a 0x2e6600e8b989b47)))) (q (q (q (w 0x18126d2c4c516a5 0x16e43f046058872 0x36a6552863a9b4f 0x25226d5c40f0a49) (w 0x181c32a4dad8bfa 0x71c60b8c729b5f 0x20bc54f89769b63 0x15446a7482f8a56)) (q (w 0x23dc1e8836892ef 0x23041514db38bbe 0x36d616d83569183 0x26da6dbc4c30c8d) (w 0x217c1a54db98d9e 0x24d2105c20b041a 0x284459c820d8c26 0x232c3e6885f8b26))) (q (q (w 0x1f842db85c30fca 0x17ac30285ee8f9b 0x198c33f86fb0a52 0x14ac4f645eb8cba) (w 0x16f43e687e28c0b 0x19fe4ce895c8cc7 0xfb237dc0a504ed 0x10e0f280430a7a)) (q (w 0x177a3e6c60d0ca9 0x18346be47e18b26 0x110c6d948cb8a56 0x36ce0ea85889afb) (w 0x36ee0f981fd0b11 0x177c2f085a31541 0x102e20588248b47 0x24413f45a38b46)))))))) (q (q (q (q (q (q (q (w 0x21a13fc2f705e6 0x1aec629482580aa 0x2a860d08bb9055e 0x314e634829113e5) (w 0x194a6dec3e50439 0x8e46d84dbf8526 0x36fe14b8dbe9b63 0xac4255843d1439)) (q (w 0x2876133860f0bf2 0x316a62ac6bb18a9 0x2a6e0c5df14b2 0xe7457a4dc381a6) (w 0x252257ac8af1a76 0x71c4f24dc5897a 0x371e208895c93cb 0x1782465c5991195))) (q (q (w 0x372e2ab8dc98822 0xaba526cdc71499 0x176a6e6c28d0526 0x158c1b44dcf838e) (w 0x198e2e086629ba3 0x282a6e9c1930da5 0x21042ed4dd58592 0x155411e89de9083)) (q (w 0x16ec3ed4dd785a2 0x23bc4024dd99026 0x16ec3ec484b9096 0xafc3d147d99022) (w 0x1ab44c7834d045a 0x242a477c50d0dca 0xc3419288ef1736 0x23be10d81d103be)))) (q (q (q (w 0x65c00582690319 0x1e842dc879f0346 0x23bc1838259109e 0x7740ef821d031e) (w 0x1b9434a821b03a2 0x376e3c287730a1a 0x377640e84c30fe9 0x1e826edcbe11bb5)) (q (w 0x213a6efc7990b76 0x8740c788ef148a 0x1dcc28686e50d2a 0x26f431087d891df) (w 0xc1c1868325165a 0x86c0e881df043a 0xd3432086288c43 0x213c09786a50dfe))) (q (q (w 0x63c15f862104b2 0x16ec3e24621843a 0x77c31086418f7a 0x377c47787870436) (w 0x86c0ef8ddb0a02 0x77c6ed85011bb2 0x2d5c2fd46218436 0x106c20e800b0f06)) (q (w 0x1de45f081dd1372 0x43c180811d024a 0x226c10d81530c42 0x274c0a746218302) (w 0x15440598781197a 0x18ac5d7822d061a 0x1dbc15f8351069a 0x20a437286ad07ca))))) (q (q (q (q (w 0x32143b9850d0dbe 0x2db23ecc4510a0a 0x1e7c10b8309032e 0x1e646ef85bf03be) (w 0x274e0e8890a91df 0x15443c08309197a 0xd34315822d061a 0x1dcc522c2bf06a2)) (q (w 0x1b7c356882911de 0xfcc3ba48ef8dca 0x14044778b578a22 0x14123ecc7870fb2) (w 0x1f6408e8125175e 0x53a3ecc4510f0a 0x226c3ec47518ea2 0x18860c081530c42))) (q (q (w 0x1f6635586e11921 0x1dcc477c2231279 0x2d5a5d7c7d9127b 0x24f45abc6ab0dc2) (w 0x1dbc49ecbaf0a02 0x1db444d87850f0e 0xd42310c1530c42 0x1f663b982bf0fb2)) (q (w 0x1dcc15f8b5706a1 0x8843b787d90a02 0x188444d87850f0e 0x23ac67b462182a6) (w 0x1dfc1af883c8fb3 0x1db441ec5bd0b82 0xf543bc84c30fb2 0x31f23ecc4510a0a)))) (q (q (q (w 0x1dd42df877d1542 0x31523ecc7d90a02 0x1f643c348eb833e 0x21d41078cf88fb3) (w 0x8e456c8bf5055e 0x13dc26187f10466 0x29ea5d7c2ef0a1a 0xc0c0c64a7b83ba)) (q (w 0x2c119823903ba 0x2ebc1f985010fae 0x211447a84f70a22 0x2eac53d8cf68607) (w 0x88418186e50d5a 0xd7c41943038f0e 0xf54261883c9757 0x20f622885050ef2))) (q (q (w 0x20f45d7c5011901 0xc0c648c76d190b 0x226c181c7870fb2 0x1f660a981810c42) (w 0x1cc4138852b1b25 0x1704396872b06be 0x1c9c1ea84c30b7a 0x1c72393c4510a0a)) (q (w 0x188438e472b8fb2 0xc1c19489908c43 0x2fb410b472d8552 0x8cc40b472d8e5a) (w 0xc2a398c983031a 0xaa40cf820f10ea 0x13dc2ff84c30e62 0x20a437086290a1a)))))) (q (q (q (q (q (w 0x8841a886a90d56 0x2faa154c2b705de 0x54c154872d0276 0x1cb628087f08553) (w 0xfcc48887318fae 0x14442a884c307de 0x1b84315850d09ee 0xd4435486ab1052)) (q (w 0x54c154876d0446 0x11dc3c38181056e 0x87c03485048553 0x22b467c819f024a) (w 0x53a27bc32903a2 0x21d667c87d983ee 0x21d2154c2a90f09 0xaa43b948758652))) (q (q (w 0x188416482d301ea 0x13dc38f40f58e56 0x21d408e81250e4e 0x1ccc0c684770302) (w 0xb4c16480f50e6a 0x114439580f90c42 0x15646a740f582a6 0x13de4ec87548553)) (q (w 0x188627b82bf0edd 0xc1c18581f50685 0x177c66280848e3f 0x1882393c40500c6) (w 0x1dcc3c2878708ee 0x188607a816702a6 0x4a41868793131d 0x8c456c830b060a)))) (q (q (q (w 0x87c10d81930442 0x11dc00581dd00ba 0x1cae3c2884511ea 0x2a39ac53f1215) (w 0x61c4e3834316b2 0x14146a882b2915b 0x23b42ed83dd0a7e 0x7642c585890bbe)) (q (w 0x20444568ad90b2e 0x23d41388263102e 0x2c0f1877e915b 0x22b4158830b01ae) (w 0x2a456c8f508a2 0x20f43c181291a0a 0x1c3c58585bd115a 0x143411082250dba))) (q (q (w 0x1d54268831916be 0x11dc395876d11ea 0x22b60fc83088e57 0x1e14395c72b0f0d) (w 0x1dcc488c16702a6 0x13da310c0f50c42 0x13de3b98477056e 0x1e1a4c8c9190e3d)) (q (w 0x59c310878509ee 0x87207ac15301ea 0x6845fe44f780d2 0x3d607a877a8c43) (w 0x12ea5acc5610bc1 0x34e469a4435886a 0x1a46224cf98f22 0x15845ef884a988b))))) (q (q (q (q (w 0x1db25efc63b1642 0x35461108223146a 0x1ae428783bf0c85 0xefe23a8471099e) (w 0x8a615d822906a1 0x6343be8bf318bd 0x34c2267c5610aaa 0x1ae646a87810132)) (q (w 0x24d43b68c590bc1 0x18dc0ed8609107a 0x114428286b9099e 0x2fce6a6876c899f) (w 0x23526edc1d103b2 0x21240348d6118b2 0x2f7c237883d0eda 0x14141778ddb031a))) (q (q (w 0x133c13d4ddf88a2 0x26e2267cddf060a 0x1e0c31c841d08de 0xefa6f0c26b0522) (w 0x1c341148647062e 0x1b5c36786ad0db6 0x1e0c20e89b9094a 0x378414f85fd0c16)) (q (w 0x2c3bc84c3099e 0x47409281390276 0x1c740a9810f0242 0x2fca09cc76f02ce) (w 0x377c00589d514f6 0x2d74420413b8612 0xca40c6856103b6 0x9ec35c813b061a)))) (q (q (q (w 0x235209dc7790986 0x18dc41e85611092 0xd9c5ef861f08de 0x53c6ed8059031a) (w 0x422114c2ef0612 0xc5e23781db0392 0x85c3c081bd1081 0x263c3b68221045a)) (q (w 0xbec0c68317107a 0x9d4114830d0652 0x4ec00480b3013a 0x4ee38e87790986) (w 0x18dc31d80991695 0x140447088e511ba 0x884443413b8276 0x130c424898f11aa))) (q (q (w 0x2122114c779107a 0x14043ba88e10b86 0x8a65ef846f0452 0xc1c6ed830d031a) (w 0x4ee177813b0616 0x235418bc5b91109 0x140441e88490efe 0x18e431b846f11ca)) (q (w 0xc9418483070522 0x54c17781390276 0x143209cc16701ea 0x1b8415284a508a6) (w 0x1a94355812f0d9e 0xc146a8825906a2 0x4943bc84c31bb6 0x4ee194810f023a))))))) (q (q (q (q (q (q (w 0xca409d87d90611 0x3e438e876f031a 0x4e415b82dd05ca 0x3e60b380f502a6) (w 0x1e1a09cc1850635 0x19c4ab40f981f2 0x6f443a8ad8830b 0x18dc07b80fb0566)) (q (w 0x63207dc2d70c72 0x53a18dc9c710ea 0xaca1dfc309007a 0x48400580d718c6) (w 0x85c411445391ea 0x6f42ae81c30ac2 0xefc19482fb031a 0x2f431d831b0016))) (q (q (w 0x98c07d8d111696 0x3ee16b88f504e2 0x3dc0c681bd0c75 0xac415783250652) (w 0xb5c22980fb060e 0x162207cc0f501f2 0x158442040fb8b3a 0x1944248cfa8637)) (q (w 0x17042dc876d0efe 0xc6435c86b10efa 0x1c343308638877f 0x12944dc86cf08de) (w 0x1de41df8783083a 0xc6469184510a0a 0x238404c88dc877f 0x133e472863688a7)))) (q (q (q (w 0x1b8447281db0a19 0x133c2fe86470e2a 0x43c17783bf0a02 0x1e1c3aa83191a46) (w 0x2bc14489128b3b 0x19bc338804f0002 0x143c1e0868506c2 0x19ec3708135026e)) (q (w 0x11c435386ab03d6 0x27644d0818d08ea 0x167415b82dd05ca 0x1e1c3aa8d230632) (w 0x54c087818100de 0x607c80f501d2 0x7640e88c930ec5 0x1be0ef8cfc809f))) (q (q (w 0x18ec2fe846f169d 0x1ac43eb40af8c6e 0x4d62e085b70fa6 0x16dc3be86b10f01) (w 0x11bc5ef41378b82 0x634114895686c3 0x8a617780651826 0x8a445486b111b9)) (q (w 0xc640c081370eda 0x4d2114c1530eaa 0x8fc39341358b86 0x2c0ef80ff11aa) (w 0x9a453b83090c72 0x62c135828d0522 0x235418b863681ff 0xc1c0ef829b0efe))))) (q (q (q (q (w 0x3fc267430b8616 0x4dc3b6830b0522 0x1d5418c82290302 0x2a9431c40ff82a6) (w 0xda42b2863a8453 0x3e407f80f48617 0x19447243178002 0x17f43b686351826)) (q (w 0x63418c8913026e 0xf060a981810eaa 0xadc16e82e50202 0x407c80f5062e) (w 0x31ea000c0f91886 0x1e1a18bc20103f6 0x33ec62940018002 0x14041df44cf8342))) (q (q (w 0xefe3aa810f05de 0x1dd40948cf718f9 0x11440c083bf0a0a 0x22e2094c2d702a6) (w 0xd7a1dfc8f5108a 0x17042de8ad906c2 0x1db41388767009e 0xc1c3ae82d7077e)) (q (w 0x13e18683190612 0x1c7c15880f71585 0x2f7a1b0c2d704e2 0x2b64571895701ee) (w 0x23d43b689171826 0x3dc31c43bf85ae 0x1c7c18382b10536 0x4dc1df466185ae)))) (q (q (q (w 0x14043c9866102a6 0x14043c9804f0302 0x13e094815307aa 0x1740ee84cf043d) (w 0x4d43b688450016 0x310c16b88f502a6 0xd8402785910302 0x168a027c1290cc2)) (q (w 0x13c3c34129848a 0x1dcc07a80f90002 0x3d6034821e8003 0x1fc2000c0010ef5) (w 0x162446a40f98b62 0x1c440f981fd19ca 0x18e40e18291031a 0x4d61aa846f03b6))) (q (q (w 0x16cc1b0c35f0f05 0x22fc3c086b90b62 0xf5409a883d0eda 0x253422885050ef2) (w 0x22a42e18132826b 0x310c09a85010eea 0x54c1718787129a 0x16c43eb413382d2)) (q (w 0x8ac3c141358b76 0x2faa115c7810d72 0x22fc11e8d9b05be 0x133e2808774877f) (w 0x11dc11583bf1921 0x1e1c4a687851886 0x4ce0b481530266 0xca18dc2490635)))))) (q (q (q (q (q (w 0x70c08483bf8742 0x76c003809b012a 0x2ebc41e812b08de 0x212445f88d48b23) (w 0xd5402385910eda 0x1e1c4a68307060a 0x5a40a982ef05c6 0x242a2c8c13302e6)) (q (w 0x212445f823d12ca 0x376c4148c850eda 0x11dc286822b0dbe 0x25343c28c43060a) (w 0xbbc09985910f0e 0x1cba099c16902a6 0xfde1fb872507e2 0x1f4a2c8c1bd0565))) (q (q (w 0x1d622d1c5c30b82 0x198613188b10e22 0x63bd81330001 0x3162337c55d0a99) (w 0x1df46c28c7b0522 0x1dfc46a89a50b72 0x20f233dc76d1092 0x1e04280855503b6)) (q (w 0x17042db87750efa 0xbbc6ed867b0b86 0x50409e83090f0e 0x1a160a981810cf7) (w 0x1a140b3859d01fd 0x1e1c00084bd02a6 0x29143b6459d8ee6 0xd4438e893d0442)))) (q (q (q (w 0x1ab44148167027a 0x276437286df0eaa 0x1e1423b82bf0a1a 0x1e1c3b9876f0b3a) (w 0x167600084bd02a6 0x1a160a0813d060d 0x1e1449182bf1225 0x1e1c3b9876f01fe)) (q (w 0xc3432785f90f06 0x12bc38f83070316 0x167434284f50956 0x3fe00084bd02a6) (w 0x1a1427a84af1321 0x1ab44148a448957 0x14343b686e50dbe 0x6fc3c28477127a))) (q (q (w 0x1c746ed818d05ca 0x5040b3813d0612 0x1dcc3c384bd02a6 0x1e1417283c08283) (w 0x1d5425789d908ee 0x1dcc3b7814109ea 0x404255828b0f0e 0x12f40a980ff056e)) (q (w 0xc0c38e40ff8002 0x5060b380ff02a6 0x54c16b867b009d 0x407f87730f0e) (w 0xadc0a087548607 0x20a458586290632 0x143436e86df0e1e 0xc0c3c2892308ee))))) (q (q (q (q (w 0x12f40a982710f06 0x43b9878701fe 0x60402789108283 0x1dcc0a086850956) (w 0x600080ff0f0e 0x13e4a6866106a9 0x63bd81330001 0x18dc221839d0935)) (q (w 0x157441140ff8c72 0x92c2f041338ac2 0x86a0a0c4050ac2 0xf060e883038462) (w 0x12ae2e185b70e61 0x13d649787a50e75 0x167649789690e7d 0x162a327c0cd0e71))) (q (q (w 0x64c10e458b83b2 0x1adc10e4661846e 0x1554417467b8326 0x2af46d7827a8d63) (w 0x1b5e196811d027a 0x1c7e30a82dd0c71 0x1b9435688470f01 0x7f404283ef0a1e)) (q (w 0xadc07e818d15e2 0x17c01d8995097a 0x181c6d788af1842 0x1b5c13d81810256) (w 0x14040a982fd0142 0x16207ec0010e3e 0x2cc0f3814f0b32 0x195c13d81f90012)))) (q (q (q (w 0x15940ed47279b5e 0x376c0c6472f85ca 0x1c9c525872f0e63 0x1c7c19681670612) (w 0x274084472f88de 0x22bc309827b11ce 0x1c7c01782e5132a 0x1d762988cf88e77)) (q (w 0x1d9e42d81d90c0e 0x1e963b68309031a 0x1dca397c6d70e5d 0x63419587a501fa) (w 0x1db439781810e76 0x1cbe23780010e3e 0x181c69d853d1789 0x1de426288c70f06))) (q (q (w 0xe1c1f6836b0eaa 0x1402f8aa507f6 0x339424b848f0202 0x1b5c07e812b0302) (w 0x43c18082fd0142 0x287a02fc0010a02 0x292c39340fd8c0e 0x1c7c39d818c8203)) (q (w 0x36bc5e18c208daf 0x1cec3b386d68f4b 0x7643ae46d78eda 0x63439dc76d030e) (w 0xadc31d88af0aca 0x143437286ad11fe 0x1c7c39384bd1496 0x1c9e19683090eda)))))))))) (q (q (w 0x125c5258abd0201 0x59c184871d0e4e 0x1b02080c153065a 0x128c06780d10226) (w 0x107436485bd1372 0x2a943d283bb0f06 0x1db418486d7091e 0x143436d86cf0ede)) (w 0x44e3bc8755098a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9298167922281287983191),(1,218254266155014),(33,38718451175941767950235793873742168235),(38,8670956099179688108171),(39,8265010642566648357043),(47,1526533194312526068587866052045622568704625230432904421423),(55,8670811983992216232071),(58,941344690694856838),(76,16309379303),(84,69289822828910869351608530264234631194),(85,703177750965524787600633831443),(86,139104932995244),(87,616564264050621847800773845009),(110,7932924208295196156042),(113,117659959230615),(114,1099011912359174291),(122,932341341542989959),(124,131956025942106),(125,1058458625931321514),(126,76473745663672971553325268),(127,75264635291046463315312792),(128,23112771337633573481425135973341466927554649325633),(136,1121528814205796553),(137,852710757257235015202420415758013517464359350813825453773694861688864),(147,8080516174183870578843),(148,1121528812594897041),(150,119859250954395),(151,3383607),(153,136904835449001),(154,16107815019),(155,616531922075065051264999350304),(156,37478951172067865624117276),(157,2085355177549766053432175810870847039888162833),(160,1121528812259319953),(162,121508719665298),(194,932341341543014539),(200,14352026281799475060742),(212,9187564044322335940742),(231,309519165923766777377276010522),(237,1044936275129999447),(261,19647258443769736931434535),(262,9335174032310597722319),(275,34155253799430815851380785),(276,1121530461325557913),(277,8855000171860969881688),(297,1080969475564880016),(298,9187577560622870315190),(303,36272091640008663909163026),(304,34456525915544702910005266),(310,9187564022332975931565),(319,6368958884011645846577117779017768),(321,309517654212968340240143417392),(322,114859759342597481028821024),(332,8523265060698026549423),(340,8892371088853192482961),(385,788225053955334286),(389,9187451442788792991913),(395,1121528813870096557),(397,76171514199743970781003945),(414,626468994619191868047584755868),(419,309521584107519482296655028257),(420,842269899086766219),(425,34760011924705551143452694),(431,19109802627395240610011181250073182240),(432,40211297060480780092359118332023652384),(438,26297235985448724523532298),(439,113256610586695),(440,869289846577012881),(441,846849518089030855946956030024),(443,7674777890850203615367),(444,1121523865061171383),(445,1117015867252736089),(446,7896134288640320413774),(451,69520909405732027682111622),(452,1139544862318485692),(458,869295345141883040),(465,8892371093803075444872),(467,32039633624114613744893962),(478,32039522943649617906057222),(479,1049431081818857606),(480,842269349196734606),(493,1080981022584717456),(499,136904835915823),(506,8265069165717538734161),(507,1080977169931051089),(511,116562259992721),(517,132505379938449),(519,123709286916241),(528,73753441096000287909757084),(529,1103483076057931942),(534,85768417058849),(535,139104060145757),(538,599229478014840648822615654546),(553,1990862),(557,9039733359065974505638),(558,105563586043937),(562,131957167333547),(564,139104395591853),(569,37783212025555599678210098),(573,8634085116382599127127),(576,136903762043084),(578,1121523315976560841),(579,119311441690777),(580,1121530462063755417),(590,1117015867454570648),(591,869287647553724561),(596,1139516820946280621),(597,16106864687),(601,66800641758581733673107611),(604,9334921797192266408104),(615,1794126),(617,123709890977992),(618,13872496542762007986201),(623,121510733349021),(625,1139544312227045589),(626,123709890822301),(627,139103322218696),(628,29319808829428677921341469),(634,1116992773347090489),(635,932341891634348167),(645,12987070831177367224400),(672,128106460790951),(692,614088687900872197106937569428),(697,69293514628534381390676508779802746962),(698,7708172341677700124820318760296474),(707,8892267496166426804392),(709,1085496717980688557),(712,1049439880529387670),(718,1116998270905163831),(721,15436726319),(738,93696068076206599713513494),(739,1121523315976298665),(750,139104127639758),(755,1121502422705299616),(757,61479310120983581885907971940762877992),(758,111829918476942290041921591),(768,15705161775),(769,37481017459623294560436276),(770,9335174031210683621558),(781,9150688575525389566132),(784,69823804974949733793915014),(793,1966127),(800,128656686448704),(807,83568722632727),(812,213856219643910),(813,13651153631026661179442),(814,213308745809960),(815,213310893555784),(816,824254950418817166),(817,1139547609284395055),(818,3449143),(819,2810167),(820,3547451),(821,13688047119174080364604),(822,3285257),(823,1121523314097201318),(826,3449113),(827,3547417),(829,824254950418858126),(830,3547421),(831,1085497268072161446),(832,1058442681200525451),(833,7637740267719808303162),(834,995398333932773533),(835,127006881923177),(837,7121289991998519304367),(838,309521584070549424160954171448),(839,3039543),(840,3121473),(842,3547447),(843,3383611),(844,1139545409590984885),(847,13872496542762679066649),(848,869298094524981417),(849,136355079839911),(854,3547457),(855,3285347),(856,616567590700050082070049243310),(857,3318087),(858,136355885244595),(859,824256049930616982),(860,1990896),(861,96768768655499),(862,134702859387048),(863,1085496716772614289),(865,1932097572630626384),(866,3383639),(868,284755528881373903497283764246),(869,3514711),(871,3383643),(872,3416411),(873,8929061902373466046630),(874,3514715),(876,4464634531228745654297),(880,3514721),(881,73752592536779443454320793),(883,103915929821352),(884,11585118278274758623261),(886,824257699600760999),(887,74962292998031483535220909),(888,3416435),(889,3449203),(892,950360688727310483),(893,950361788171845811),(894,11806208973589243494429),(896,932341891634380939),(897,36574286124867380446691360),(898,1085489020191482032),(899,36574286084320138514333728),(901,1053937981860438171),(903,3416445),(904,132504104632497),(908,3383667),(911,1139547609419391129),(917,1544941101287881746687641841958270469778950564032627089440),(918,131955287785562),(919,22747117196210117170033843101230424986999847592023),(920,102816418193576),(922,623994626214580122773309718695),(925,75264561337415539103211691),(929,136353803935833),(936,4807475826508591366795195292188810),(940,1966254),(941,7895909093815544946774),(949,1135026963334570077),(966,128657894260832),(967,136904835448911),(968,16108044462),(969,1135030266030686301),(998,1139544311153205436),(1008,1139543212648169648),(1011,626464157735231702525732356240),(1039,15436726385),(1040,14832836817),(1041,16108011694),(1042,62870636653085369849487502),(1043,136349643186265),(1044,3449209),(1045,3088705),(1046,36574286156377732283760672),(1048,1687726),(1049,15772475506),(1050,36574286124865180886564896),(1051,95665095450673),(1052,3088695),(1053,131951059804241),(1054,554663028669142276420422459424),(1055,1117024664621293736),(1056,76171514199765411257778348),(1057,1058448728514674830),(1058,828762948495417479),(1059,11806425149669892284448),(1060,129204092354606),(1061,16108044518),(1062,1094477525801844870),(1063,11437526296992653131814),(1064,34760233285634986286137366),(1065,869298093920878737),(1066,1135043461982617785),(1067,1085496714558021771),(1068,837771247731761298),(1069,139104596893867),(1070,19647258443769736931311642),(1071,76473745654670721040572623),(1072,1139543212648366288),(1073,1121523864993988761),(1074,9187564043225575915673),(1075,1139543212648317130),(1076,106115288629401),(1077,3121505),(1078,128104850071694),(1079,2892097),(1080,1445708812874547232),(1081,1085473625417785504),(1083,102814874558598),(1084,29319845736440270149992480),(1085,2842939),(1086,4612208486017445355549),(1087,1585390220311396384),(1088,1139531664957218976),(1089,1040432131049119914),(1090,136905372803174),(1091,9298280541963685331113),(1092,1121520015226929305),(1093,3449175),(1094,3088727),(1095,963870386218524806),(1096,792729753295634571),(1097,869298093920985248),(1098,1139516820342284448),(1099,1040432131183337622),(1100,139103053766856),(1101,136345952133207),(1102,2892119),(1103,9187573042176412975271),(1104,1121530459983323305),(1105,9150593972441799458873),(1106,869293696008708264),(1107,1687665),(1108,1966286),(1109,846779546028261515),(1110,1067456478330593434),(1111,1139547611231617208),(1112,106114953126063),(1113,869297544769192109),(1114,1139516821147631770),(1115,103366643826827),(1117,1058448728581857446),(1118,1062978718233223343),(1119,1085473625686343855),(1120,18136064262251954405982246),(1121,1094504467595583658),(1122,2842967),(1123,34760011924706101771681818),(1124,1139547611231748312),(1125,76473598089726430331855014),(1126,1085494517078286505),(1127,1121520015226888345),(1128,1085473625686253728),(1129,1139543209829310624),(1130,1966314),(1131,1044962120432017583),(1132,1040432130981970062),(1133,1687655),(1134,1884366),(1135,1917007),(1136,1917134),(1137,1134992872366907451),(1138,16712016078),(1139,116560246309013),(1140,8523413693231168536719),(1141,828762948562706567),(1142,9150670557827942449320),(1143,96718529974000387191210001),(1144,869295345141883022),(1145,869297544702107818),(1146,842274297670213779),(1147,132505715417264),(1148,129206173802669),(1149,1080987070167130256),(1150,1116994424628682904),(1151,11806208971939372072977),(1152,73146948904729977818603690),(1153,8929070911221921120426),(1154,3039547),(1155,6494024117452704669832),(1156,1135037413930442924),(1157,9298244509318241452204),(1158,623996742093032377854448730280),(1159,1116998273120780461),(1161,37783211921949166198521888),(1162,932325396946477190),(1163,113809252556943),(1164,102816753819802),(1165,98967926169768),(1166,101716906614956),(1167,74960522106096258303393944),(1168,3121467),(1169,138555109056627),(1170,455616342022563348727372857480),(1171,977373487780929670),(1172,9150639008432972570679),(1173,4464580488031405129753),(1174,8633913992245169733770),(1176,623980117333645621126086623388),(1177,6863008486290155315225),(1178,132505379938511),(1179,129207784136843),(1180,72846488503903778604712080),(1181,129207784038539),(1183,1589837195895308344),(1184,1139543212648317098),(1185,9039913523944877555868),(1186,849303339624973870246088081440),(1187,18136064262251954405949466),(1188,1139544862318485724),(1189,105561236906039),(1190,123158255870139),(1191,1117027414004408500),(1192,139100838338653),(1193,139104060407989),(1194,103915594293390),(1196,9335169527061703000269),(1197,11585073225236054728730),(1198,1085497268072218825),(1199,132505110683753),(1200,9150566928848098377817),(1201,9298248997517256466510),(1203,1139544860908855483),(1205,1085494518957596873),(1206,7084252354570109820987),(1207,121510599164104),(1208,8855301946026721869968),(1209,9150670557827942711496),(1210,136904298930380),(1211,1085481321462112361),(1212,1116998273120706712),(1213,9298280542513307254996),(1214,1121515066820534441),(1215,106115020226720),(1216,132506252378321),(1217,1094477526070509718),(1218,1094477526070542490),(1219,869297544030929050),(1220,106115221528736),(1221,139104060383445),(1222,977398780709625990),(1223,29319845722916825407553568),(1225,9003105606939359002838),(1226,136905573990569),(1227,1135043461982658740),(1228,1094498968359362743),(1229,828762948898046099),(1230,127007620407462),(1231,1040430481714544807),(1233,133605831123122),(1235,1085497268072095913),(1236,1121528813870252208),(1237,1544788004408262688),(1238,29319698144468883111936022),(1239,869298094524833945),(1240,123709622419609),(1241,7626978365443625745080110658355225),(1242,134702725243050),(1243,12765709902292852490266),(1244,29319845736440270149648410),(1245,35063091961364546388115530),(1246,8634098642579275219111),(1247,1085497818096238760),(1248,136902151184556),(1249,1121502422637977753),(1250,55917283791708376690819104),(1252,869297544769020057),(1253,1139516820946133145),(1254,56826413437437686773571754),(1255,9187577559523492823249),(1256,123154966519841),(1257,623994626214584604382704558251),(1259,1058459725509836934),(1260,37782510927659966457446429),(1261,76473745650166570851860680),(1262,1103511113872875695),(1263,8486331036855090659496),(1264,136901614297260),(1265,1121523315976634537),(1266,1040455771153162409),(1267,1121531011081502901),(1268,8560329705974331457736),(1269,1040455772629418119),(1270,9335174031210683580598),(1271,1121530463808970968),(1272,1139547611231781084),(1273,623997044361407791257462669479),(1274,1121529911972389045),(1275,900812294585450633),(1276,36574286156395326617550880),(1277,1085497266327126161),(1278,1121528814004240556),(1279,1013429226123526328),(1280,1139544312226996437),(1281,8707921672962785788108),(1282,1085473625149415592),(1283,132506990280809),(1284,1139544861982859464),(1285,65288783476248604570755208),(1286,98416425255046),(1287,1418702609883824188),(1288,1121528814205984976),(1289,101167352135815),(1290,1058442130840731787),(1291,1121530462130938039),(1292,4612172457219889520669),(1293,9187573055923462799573),(1294,76473524203658295884832949),(1295,9003105606939157643476),(1296,36573843362462369216593952),(1297,596758433233301074223644999712),(1298,1032515441575152628765896966170),(1299,134156726722611),(1300,1139540462862344379),(1301,9187573055923462873297),(1302,940939013525403965817992208413),(1303,1139544860908806301),(1304,9298240006267967611082),(1305,12618009843415447429145),(1306,792729753094414482),(1307,76473450479738995181469900),(1308,13651113095330674655303),(1309,106115557032093),(1310,1085473625619144864),(1311,9335174027361318961352),(1312,75264524642109967228846280),(1313,1139543212648267957),(1315,1062978719844114637),(1316,29319845722916825407553565),(1317,139103053611165),(1318,76473450484245341574242449),(1319,132503232192657),(1320,9335169527061367455961),(1321,11806353092076122865689),(1322,1085473625686147217),(1323,1085497268072218793),(1324,132506990485680),(1325,76171477315286115515269330),(1326,1094504467595583690),(1327,75263159357832243644145800),(1328,1139544311555645621),(1329,1040432681274646678),(1330,1139544860908757149),(1331,1008925627905581208),(1332,1715924790516842528),(1333,37783211944482009621430304),(1334,29319845722916825407619104),(1335,127008761258150),(1336,1139516821147566234),(1337,102816485294234),(1338,111611974123661),(1340,1139543212648243404),(1341,846779546028187787),(1342,1058449279075721355),(1343,118207768879242),(1344,123158188392481),(1345,138544975421531),(1346,9298244509318174605513),(1347,626470808782878213465190285513),(1348,1094477526137757862),(1349,534854176828936409132123234440),(1350,1139514622124392616),(1351,1085473625417711761),(1352,1121502422705299632),(1353,37782916796576829731733536),(1354,37782916796570231252451357),(1355,8560329705972183711912),(1356,9187460452737296728210),(1357,8929061901822569136274),(1358,136905573728345),(1359,1085496717980852429),(1360,1040432681274704047),(1361,8560329705974532849870),(1362,136903761952921),(1363,1121502421899804825),(1364,76171514204273961841959128),(1365,9298280542513911234761),(1366,9187564045425740357849),(1367,1139539913106604205),(1368,1121498024121827481),(1369,1139541013624946888),(1370,1121523865061171353),(1371,11806479192865622130720),(1372,11806479192865622065184),(1373,1139539913106481325),(1374,1139547609687875765),(1375,9298280542512233455817),(1376,842273746773524627),(1377,1121529912375042229),(1378,106115020071065),(1379,1139539913106366621),(1380,1121523865061089449),(1381,1121523315305275561),(1382,1121523865061040297),(1383,9335174030111171870889),(1384,1139547611365474472),(1385,7084346957107501006992),(1386,9335137998015416770772),(1387,309514329630174497402702397472),(1388,842273747646120104),(1389,8523238036351483216022),(1390,977398780709626007),(1391,1860098252708995154),(1392,1121530462130831532),(1393,824254950418882710),(1394,5050916748228279694518374927654944),(1395,139104597278893),(1396,1121530462130856089),(1397,1094478076094898330),(1398,1121529911972421813),(1399,53199119357155448965939336),(1400,1139544862318100653),(1401,869297544769167533),(1402,76473745663680668939780273),(1403,106114214731921),(1404,1139544861982793937),(1405,1121515068766748853),(1406,9335174029561080512725),(1407,1121528814205788361),(1408,1139514622124327080),(1409,76473708765686172778922184),(1410,76473708761182573084483798),(1411,931027628072796158036596424736),(1412,67706967170390784600113296),(1413,14020088512500852293692),(1414,139101174472872),(1415,8265136760399987286172),(1416,1121529913046376658),(1417,1085495067505270953),(1418,1085481872359006368),(1419,1094477525197996179),(1420,1044962121035997319),(1421,134702590951592),(1422,1085496714558021774),(1423,1139543212782157992),(1424,1121523315305160857),(1425,1121530463137489065),(1426,5132063722038993922395282962063532),(1427,869298644012302493),(1428,12618090910408166268950),(1429,12618090910408166268998),(1430,309521584070535900715876286496),(1431,8965964399367460831366),(1432,1121502422705209504),(1433,1139547609419415733),(1434,1139547609687883957),(1435,9187577559523157213353),(1436,9335174031760506552529),(1437,1139544861915709645),(1438,1139544311153000629),(1439,1139544312226742453),(1440,8892375600151817486536),(1441,139104932995265),(1442,1121523865061171369),(1443,76473745654662473696542925),(1444,106115557187752),(1445,1135041812513890484),(1446,76171514204269013099806900),(1448,101167351849095),(1449,12765561280206010277917),(1450,76473413397078220452782240),(1451,11843737490176990248977),(1452,1121528812326486185),(1453,1062978718233125003),(1455,4612122915974116933661),(1456,1058448728716075162),(1457,309514329630138468605683433504),(1458,1094503917571096746),(1459,14020088505352482938909),(1460,4464548965583463874585),(1461,851283145454321821),(1462,103916399558813),(1463,1139531114798727325),(1464,29319808829438021958082586),(1465,133605831155925),(1466,792729752825897095),(1467,1058449279075868826),(1468,72846451542859436610936974),(1469,1094503917571219669),(1470,1085463729074946190),(1471,981904030141407378),(1472,8486322025257252274310),(1473,1139544860908757171),(1474,1044962122311000233),(1475,1585388571379564576),(1476,1094478076094881962),(1477,8670987648019868237962),(1478,869298094323531929),(1479,73146875099735434166681735),(1480,1094478076094660755),(1481,76472675500278829288685715),(1482,869295895300276381),(1483,8117414157133615882380),(1484,1049465169229701263),(1485,1049437680969285774),(1486,74960522106096258035064984),(1487,1139516820946329776),(1488,1040428282691272873),(1489,103366643761299),(1490,1085497266528559277),(1491,544755278406032920444406988938),(1492,10403111055),(1493,319903808514248432176339247369486256947232),(1494,85768416796689),(1495,1794095),(1496,1103514961828012178),(1497,571996609764109550677930729494),(1498,9150670557827942441133),(1499,139104395862189),(1500,1040432681274695830),(1501,1085495065357689003),(1502,1139516820879220912),(1503,11806208973588706598929),(1504,1040450824424702118),(1507,1121523862913589427),(1508,129206173147179),(1509,11437499272096421175334),(1510,1139540460714762419),(1511,19647258430258388293517350),(1512,1441257437901815840),(1513,927850934310133898),(1514,1121528813870399654),(1515,846779546028318867),(1516,1139531665762648237),(1517,129207784546474),(1518,846779545692487814),(1520,138553095626845),(1521,846779546095444138),(1522,12987070831177165439005),(1523,869297544232239264),(1524,846779546095444141),(1525,6936818043812968784040),(1526,842272098110234792),(1527,9335169527061367193780),(1528,134155586650226),(1529,1917102),(1530,824256600088977543),(1531,130305752514731),(1532,102816283992218),(1533,69823103782471361639809159),(1534,8523413693231168536710),(1535,1094503917571063974),(1536,1094503917638443174),(1537,102816753819818),(1538,101716571013289),(1539,76473487157030168680571050),(1540,995415378779332754),(1541,6862977020473640075402),(1542,9335169526511208620205),(1543,1139539913509134509),(1544,1139539913509036205),(1546,1085495068646342832),(1547,1139543212648366256),(1548,869298094457921712),(1549,12986944725439192760337),(1550,1121530463204679852),(1551,73146948904731627220058258),(1552,1139547611231781052),(1553,435806883542358030672054009992),(1554,869297544769216672),(1555,9335151511563211866284),(1556,626471413208682846405227020459),(1557,981899631557959818),(1558,71032730812578761746538634),(1559,1058470170803527855),(1560,842274846889312426),(1561,7121294495598213718186),(1562,1058448729185837225),(1563,1121502421899878560),(1564,74962293209700666021634215),(1565,1843286),(1566,623994626140594960057253593254),(1567,995413179554291858),(1568,1761376),(1569,85770296369245),(1570,1040445325188653191),(1571,1040455770549117063),(1572,792729753027223687),(1573,6899893028269067485329),(1574,96217066512527),(1575,96768768532615),(1576,130304208887976),(1577,623997044361407791257462661287),(1578,828762948562706598),(1579,1085466478122492072),(1580,132503232192687),(1581,1139540462124204220),(1582,130304678682797),(1583,1425511),(1584,1884334),(1586,12282290283),(1587,1085496717980590253),(1588,9187577558973266985127),(1589,8265100726655300206736),(1590,134702725259445),(1591,1067480117562171565),(1592,70729023428980979902275750),(1593,1053944579802652841),(1594,65289410570967669760229521),(1595,1139516821147680944),(1596,9298244509318174744777),(1597,1121528814205984944),(1598,1425487),(1599,1139547610761617589),(1600,1687599),(1601,8597223194668955984042),(1603,1917158),(1604,1121528812326559913),(1605,9335174003719671251113),(1606,1139513522210095258),(1607,9335174030110500815065),(1609,1425515),(1610,1761327),(1611,1966295),(1612,1094503917571219657),(1613,8523413671788208767118),(1614,136903225057464),(1615,75264635363083714307678375),(1616,75264635363083714307678358),(1617,792729752087707787),(1618,9150666051479267508390),(1619,1695834),(1620,8707921672960638042284),(1621,1121523863249158325),(1622,932341339932188806),(1623,828762948898177171),(1624,12618554794363924963398),(1625,869295894427861149),(1626,114852565094406981989916701),(1627,9298240006267967209642),(1628,846824135148410040490903928854),(1629,9298276030114096889970),(1630,1058449279075877039),(1631,981870491076845706),(1632,1058442681200779430),(1633,8892272009660383592600),(1634,1067447680156934282),(1635,62871780364736984255660168),(1636,846779546229465235),(1637,70729097265498520043225259),(1638,70729281732942006387622062),(1639,9335137998014611202235),(1640,968375087236792473),(1641,8892389116999019921579),(1642,869296445190471852),(1643,1139543211641372845),(1644,76473708765689468830515373),(1645,1067456478330634413),(1646,963879731866034322),(1647,9298249016208954138736),(1648,1099011913835569335),(1649,1121502422705234089),(1650,8043694750228364476572),(1651,1121531011685253288),(1652,102816485367922),(1653,1089995916138832007),(1654,1094498966211616915),(1655,810742501195522185),(1656,1058470171138932875),(1657,134154512908402),(1658,6789226074074460078218),(1661,1085463728873414798),(1663,1094478076094898346),(1664,846779546565165170),(1665,896317493198766215),(1666,1094477526137757831),(1667,6899911046515666509959),(1668,788210208870621322),(1669,792729751819272330),(1670,102816283967549),(1671,103367622207080622914215958),(1672,9298262511619103187123),(1673,842270998598623371),(1674,824254950485901447),(1675,15503081578),(1676,851276548451647627),(1677,75263602093209058765250726),(1678,139100906021032),(1679,8670987630975357599883),(1680,9298240006267967250602),(1681,8389369885),(1682,1040432681274720431),(1683,15237528568874922598422),(1684,1843278),(1685,1085495068646301872),(1686,5111783787408689352836095596200105),(1687,9298280542513306992820),(1688,1884273),(1689,11437499272096421175318),(1690,15705358383),(1691,1139547611097211064),(1692,75264524642109965081100456),(1693,1139547611231748280),(1694,1085484072456224913),(1695,1139516821147631786),(1696,544755279439118145865691332752),(1697,1139544861982597307),(1698,69519950035413760782459014),(1699,96768767647783),(1700,85768014356507),(1701,1139516820946329760),(1702,1916975),(1703,1085495067438088337),(1705,6899915548466362048683),(1706,8966176069101918019757),(1707,6899911046515666370695),(1708,1121502422369714342),(1709,1121523315305357481),(1710,869298093786661009),(1711,8744693534779314937998),(1712,792729753027199111),(1713,11806461196059701379097),(1714,36573843362462369485094960),(1715,824251650810200202),(1716,56524034381553793181565066),(1717,8744598960837414461610),(1718,98967926202513),(1719,1058470171944239243),(1720,828762947891437703),(1721,1040432681274515591),(1722,1040455772629491847),(1723,846779546430816403),(1724,74962256293718159898493070),(1725,842259452384067718),(1726,1085489020795486384),(1727,101717107900569),(1728,8670816494188309397638),(1729,70729798237268071574225031),(1730,1121530463808970936),(1731,1121530462734844057),(1732,9187573052624927580329),(1733,1085497267669303441),(1734,1085496716705767594),(1735,1085495068646047889),(1736,1085496717511073962),(1737,8966135553199758000274),(1738,579425760714622238660811366566),(1739,1121529912375124149),(1740,1085495067035623600),(1741,1085473625216540847),(1742,9335137998015349260457),(1743,9335137972173134995613),(1744,8523413689380864647334),(1745,64684246671374755394920582),(1746,12765583798204147130397),(1747,126458199367766),(1748,1121523864255791257),(1749,8302025743848803926161),(1750,1139543212648267893),(1751,1139547611231649980),(1752,9335137971074227364009),(1753,1062978718233125037),(1754,1121502422705283232),(1755,14020088509750865256508),(1756,15237573608169932406810),(1757,129206173704365),(1758,941366133386502310),(1759,139104060121269),(1760,1139543212715114672),(1761,824242854582894726),(1762,1139544862318485597),(1763,1085497268072161425),(1764,1085495067035435153),(1765,1085494517279621265),(1766,103916131229862),(1767,1085497264984948905),(1768,1085495617529675945),(1769,73146875104243433854066857),(1770,65288746582760457151651976),(1771,616566985941803192001534238888),(1772,136355147006072),(1774,9298276025712023183453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082819,get4 s2082819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4360c2250f01 0x44c186832b131e 0x4040c08755098a 0xf540a9805f0ef2) (w 0x1cbc000876d0a02 0xc2a02fc77b0ee6 0x6342cc8aa505ca 0x19540fc861303ce)) (q (w 0xc1445b8abd0cae 0x422080c32d0d0a 0x2b82089c02f05ca 0x44c398430b8c0e) (w 0x22dc095809b012a 0x44e38f8307060a 0xcac36bc0ad0c65 0x11bc3b685010226))) (q (q (w 0x216c303873a8227 0x1b5e3b683050dae 0x13143c08225131d 0x1dcc3bc8755015a) (w 0xc343b6850102a6 0x44c36b877b0656 0x402f81010302 0x1704442878080bf)) (q (w 0x1e42080c63b0b6e 0x292c32b85990b3e 0x1db40808497154a 0x4196805f05ae) (w 0x166c67285888227 0xd7a36bc50103b2 0x40423785c10b7a 0x1de43aa8783098a)))) (q (q (q (w 0xf540a982710ef6 0x17c16b876d0a02 0x2a3445b41138226 0x1c7c31d81bd0016) (w 0xac41578a1301ee 0x17c16b88f50226 0x167c32b405f8002 0x2a5a089ca4b06d2)) (q (w 0x17c3bb4727836e 0x2544286405f8a06 0x1aac41486e10c52 0xafc477872f8d52) (w 0x1dbc3c2871d08ee 0x54c0b3832d0ee6 0x1cc63b6805f0002 0x18ac11089770f01))) (q (q (w 0x1ab44148351108e 0x131428686e50dbe 0x1e143aa8477057e 0x1cc40c087730ede) (w 0x1db428081530ef2 0x164c409473180be 0x164c3bf473b9032 0x1d762db85bd0f02)) (q (w 0x1d9e3b6832d17de 0x1d8c3d2c4c506bd 0x1e9440b47d99022 0x11dc3ec85930eca) (w 0x101452b473b8e76 0x1d9640c880b031a 0x16240c683b11acd 0xbec3b284770fb2))))) (q (q (q (q (w 0x16f439d8bef0656 0x9c41ea85b70b82 0x6043bc826304de 0x1cc413882630ece) (w 0x17c3b6850102a6 0xdac343405f8002 0x1cee1958cda8d0f 0x1a14196875d0cad)) (q (w 0x31b432946858eda 0x1d743b64765864e 0x1e966bf82b08ecf 0x1dfc2028a4f0fc1) (w 0x20be2db85bd0f02 0x1e94423c0d71b85 0x1d9c3b2882e90eb 0x1cc434281810eda))) (q (q (w 0x1ddc3bd800100be 0x7e4480405f8a06 0x332c18246858316 0x221619588ac8e63) (w 0x18042db85930fad 0xcac66b48ad8b86 0x170c2db87d69173 0x1ccc15f87209203)) (q (w 0x12c2bf81e68e43 0x195c35a88850976 0xcb40928655060e 0x1782025cb6f09c2) (w 0x293c2f046b58ac6 0x18ac288855107de 0x1aa435588290dc2 0x1cce23b82bf069a)))) (q (q (q (w 0x1622442cd9d0319 0x35c6ab43b38766 0x92c6ce491185ae 0x1704480818d0fa6) (w 0x1db2497c5c30c02 0x1134473493d8c02 0x255e020812a92a3 0x1e9202fc05f1061)) (q (w 0x4cc31d47a595b2 0xc4409b496585ca 0x25a6280878717c2 0x1df45088bb70159) (w 0x16dc2e0875d0f02 0x1dc44b4c96912ef 0x17c3b681530ef6 0x268630387829323))) (q (q (w 0x32024d2c5c30fa1 0x2b24c8c76d1322 0x884112878108d2 0x1e1c23b883c938f) (w 0x1ddc4eac5010f0a 0x288a52bc77b148b 0x1b843c0851107de 0x23bc35585b70eba)) (q (w 0x1e1438e8477057e 0x295c3bd876f14ef 0x1ddc4c8876d02a6 0x11dc5ab88ee94af) (w 0x23be3c2871d0ef6 0x1db452b876f02a6 0x29b252bc9910eee 0xc3c2628477057e)))))) (q (q (q (q (q (w 0x1dec3b787710ef2 0x1ddc28087550f0a 0x264452b81671902 0x1dcc02f876d02a6) (w 0x29b6457878294af 0x335a546cd170ef9 0x9142344a978676 0x14fc60b4b4f815a)) (q (w 0xa44654824f055e 0x194c30d81890316 0x6340cd86d296af 0x2d5e5ab833b0672) (w 0x2d5a5aec4bd06bd 0x17f4417830d138a 0x252452186570eaa 0x1e0c1af84bd098a))) (q (q (w 0x1e043be877f0132 0x16dc2e085bd0eba 0x11dc280877907aa 0x54c4ea89c58f0a) (w 0x295c02f87770eda 0x1dec3b68c811322 0x140c418405f8ee6 0x18ea02fc05f1323)) (q (w 0x1cec0c64a578aaa 0x1cec342818c8e77 0x1cee0ec89028d0b 0x20a412c2451049) (w 0x42c02a8aa507f6 0xb5c01680d71222 0x6945fd408380c6 0xfee01680d700c6)))) (q (q (q (w 0x2d5e00280070255 0x204c3f784770fb1 0x63456c8c8c8fb3 0xc240fb814696df) (w 0xa440c64bc38652 0x140038130978b 0x208c295879097bf 0x2096202882497f7)) (q (w 0x2a9401889e70c71 0x184c31c4a5f94be 0x318e2b0863a9827 0x136e26d80bd0291) (w 0x2f6619d84ef17b1 0x41a397c72f06a1 0xb7452f4c858176 0x92c1544a5f8b2a))) (q (q (w 0x298e1698a628553 0x158e12585631a9d 0x323615880d31b25 0x170c648cca70ee9) (w 0x2f0a66bc76d1997 0x1d540c6844d0276 0x27bc4bd82b705ba 0x11bc0ed831912ca)) (q (w 0x2a0438e883d026e 0x15543b78be10f0e 0x1dfc04c85b70f02 0x1db42e0877d0b7a) (w 0x26d4114413b80be 0x293c2be859505ba 0x10146a78d391422 0x1dfc2aa813b0282))))) (q (q (q (q (w 0x17042de87810efa 0x128409dc76d0b6e 0x1bfc56f83ec8453 0x17fc346862906d6) (w 0x101404c8783083a 0x16f4115877d0efe 0x46a4b2c4770b82 0x632001c0030cf2)) (q (w 0x245c35f811d1aee 0x25943bf84050552 0x5743aa85bd0456 0x275423b82bf13a2) (w 0x17043be82290f0a 0x1db43bb876f0a0a 0x1e1c66b84c30942 0x17043be411b8ee2))) (q (q (w 0x1dfc33cc0990453 0x1e04526877c92cb 0x2b7e2db85c10eba 0x2f0e0ae89d10eaa) (w 0x1e1423b82bf0e5e 0x1c6a397c77712ee 0x264a38dc15d02ca 0x264e32986550afa)) (q (w 0x1db25e6cbcd17dd 0x46e08d876f0e5e 0x3602397c2710f05 0x2d7c4e887550106) (w 0x1414080846f107a 0x2ebc16b88f50eee 0x1e92041cd4d0f0e 0xfec35f800b01a6)))) (q (q (q (w 0x8ac3be84050552 0x2f8441e89d10b82 0x1e1423b87870a0a 0x7646b441018eee) (w 0x494183830904de 0x1d546a68a7d0202 0x1e1c3c2847716be 0x21d2041c0830eee)) (q (w 0x33fc6aa827103c6 0x1d963b28bee8203 0x35344bb81010eba 0x1dc402f876d0106) (w 0x20e3b68c950236 0x170c3ba85010275 0x2a9457d411b8eda 0x6342ca836905ba))) (q (q (w 0x50435f85df0abe 0x318a09dc4051a9e 0x182c31c414185ca 0x16544fd487585ba) (w 0x46e08d877693f7 0x1e0c2c78923068d 0x353c04c85df0aa2 0x1dd43be89d5080a)) (q (w 0x1e0411085c30b82 0x1e1c111871d044a 0x2bee08d83478f0a 0x318e3b68d4d0eee) (w 0x1f842c9841118b5 0x1e0438e8d4d18c6 0x88c11282210ee2 0x2032208c76d0106))))))) (q (q (q (q (q (q (w 0x11dc3154c638986 0xe6462d4cd7857e 0x336e60b87e10b26 0x884282813b068d) (w 0x1c7411287810eee 0x20c6a68baf0446 0x164c3b2413b8eda 0x1e044e38d4d0202)) (q (w 0x104409d82250ee2 0x1e0a041c0830eda 0x3254041410199c2 0x5040c640838eda) (w 0x248c33c87828277 0xd2c35488290c52 0x46c3c282bf08ee 0x1dbc186876d1a9a))) (q (q (w 0x2bec6a6411b8eee 0x1db43bb87710236 0x20840a4411b8106 0x1e6415f87da8823) (w 0x1d9605e810c8cf3 0x1e663c28477131d 0x1d54056815d098a 0x2b257dcca70eee)) (q (w 0x1ccc4774cf78656 0x1dbc3aa878502ba 0x2bec67b87338eee 0xc9c186876d0c66) (w 0x1c72477c32b065a 0x3312399c733105e 0x177c04580890072 0x1b044e3873295f7)))) (q (q (q (w 0xc9c19688ef0446 0x20c3b8830d0eda 0x4da08dc9910236 0xca43aa8c4302ba) (w 0xaba360c787061a 0x18dc24781b71a22 0xb5c2b081411082 0x1b045b686330e67)) (q (w 0x23be08d876d0106 0xd0c5af8c6d1539 0x1b043c388ef0eaa 0x1db4041811b05ae) (w 0x2b640d482ae91df 0x8943c087331082 0x1b0448888ef0442 0x46c16b80830eda))) (q (q (w 0x2744154877c8353 0x1e1c282883d0b82 0x2ebc3bb878508ee 0x1d545b686330d83) (w 0x1e1423b878716be 0xadc39547338eee 0x1e1c3aa815d13b2 0x2db2395c78508ee)) (q (w 0x1e0438e872b0d82 0x1ddc39982250446 0x46c041876d0352 0x92c0178afa8237) (w 0xfcc1f8871d0f02 0x1b84648851107de 0xd3c4c786ab098a 0x24ba0d4c75502ba))))) (q (q (q (q (w 0x1c740178afb080a 0x88411282230f02 0x25dc3c284770352 0xc9c1868777031a) (w 0x1db408d832b065a 0x32543b8808300be 0x2f408340838eda 0x297c2ec411b891e)) (q (w 0x27446a78405149e 0x1df43bf89690aaa 0x17042de87750f02 0x257a0d4c5c30b6e) (w 0x27446b28283080a 0x1dfc4ea84c3068e 0x16f43ba8c910f02 0x1e1c18885c30b6e))) (q (q (w 0x1e1415f878508ee 0x88e3b787770352 0x57409b89d51901 0xc441118c430eaa) (w 0x29da09bc7770f0e 0x1ddc3b78adf1502 0x1b845c386548447 0xd3438386ab0bfa)) (q (w 0x88c3aa815d061e 0x25dc3c282bf08ee 0x17c3b6876f026e 0x284209bc0830eee) (w 0x10742f742238b2a 0x6a4216422584b6 0x20c2e1877512d2 0xef202fc05f0eda)))) (q (q (q (w 0x142c008808f0232 0x2cac59484a50946 0x1c5436286cf0dc2 0x1e0c585841d0e1a) (w 0x1df43bf84c30132 0x170c2e085bd1922 0x1e14188801188ee 0x1ddc3b6805f0f0e)) (q (w 0x2f0c4e2405f8106 0x1db42e189770eea 0x4dc04182ef0eee 0x804485408f80be) (w 0x130c3f741378bb6 0x8245e741a9902a 0xafc12d820b1182 0x1d5419c882e8417))) (q (q (w 0x1dbc4e2815d13a2 0x1e1404c87830416 0x25dc3ba877d0efe 0xbbc2e185c10b7a) (w 0x268c3c1420b861a 0xd1e028800a8507 0x1db21dec1fb08d1 0x23c04187770416)) (q (w 0x7d4654405f80be 0x29442c40838b0a 0x17da047c5f50bee 0x17a105c5f50df6) (w 0x361202fc76d192a 0x17c4329442d8c16 0x17c3bd46c1860a 0x1bee18b818c80bf)))))) (q (q (q (q (q (w 0x1b062c0857b0d81 0x1dca395c60b0c6d 0x12b432b405f80be 0x1cce2628756895b) (w 0x217a417c59f1421 0x24d411148598aaa 0x176a111c48f154a 0x70c48d485f8402)) (q (w 0x23be1f9871c9183 0x1a16191868517dd 0x204a488c33519b1 0x24be40a880f1686) (w 0xd624afc86918ed 0x23440c649698e22 0x62c1988c269323 0x271e0108104938b))) (q (q (w 0x17de146829b0bed 0x25a61908ac512d1 0x297e1ab82491691 0xd5a53bc31d1719) (w 0xcc45c64a9d929a 0x156407981ca95bf 0x1952079c19b14c6 0x2a3a50ec60f143a)) (q (w 0x2eb438e4a6382e6 0x2bee4a68354951f 0x1e025c6cc430f0d 0x13143aa4bad87e2) (w 0x2f0e480876c975f 0x2f3e53b8a3d0319 0xd6224fc173093e 0x1dda621c32102d2)))) (q (q (q (w 0x2f143294c958002 0x25fc2c34bc58b26 0x73a2c3c173080a 0x1dfc3b887551a92) (w 0x73e3c08787194e 0x264267bc3f90bbd 0x36324c8cac502d2 0x13cc29783ab0086)) (q (w 0x32a40c68ac50c1e 0x24d43f088610486 0x2c3432b86530892 0x161a021c5010b26) (w 0x2b145934587849a 0xb8c2aa81da964f 0x1e1c4ea883d0efa 0x2c9c0edca8f0a02))) (q (q (w 0x140c3bb876d0b82 0x20c45f980430b0e 0x17a2c3c77b00be 0x76a2c3c5871322) (w 0x1704281877714c6 0x20c45f980430b0e 0x420edc05f0eda 0x1d543c387850626)) (q (w 0x1db40ed82e30ee2 0x2fcc02185030eee 0x1dec2c3883100be 0x194c1d589428023) (w 0x9440fe8dbb0cae 0x14041ab835502e6 0x46008875883b7 0xca2c3c16912d1))))) (q (q (q (q (w 0x223c279810906c6 0xc1c30c829d16ae 0x2f143298869031a 0x333c2c98b050dae) (w 0xc8c2808503093e 0x20c45f985871686 0x1e4424fc01100be 0x62c3078c268b0f)) (q (w 0x36ec3608c0e911f 0x2724621868510d2 0x1a161918ac51386 0x1a1436b886903b5) (w 0x20c424f85870646 0x2f3a24fc01100be 0x127c4188503192a 0x3572008c05f0022))) (q (q (w 0x44319449f863e 0x2ebc65340118eda 0x51407381088b0f 0x7944a480050012) (w 0x24d429785890c1a 0x1f8404181c907ba 0x164c5828d9d182e 0x1db2041c1870a06)) (q (w 0x20c1aa414592ee 0x1e0416f824918ee 0x1db42de85b70efe 0x17c4188011028a) (w 0x5a44a683408107 0x624124835b06aa 0x16dc3c082df030e 0x20c02f80110eda)))) (q (q (q (w 0x5a400083408023 0x4aa041c35b06aa 0x23d40a2c307116e 0xd541218043178a) (w 0xb3c28089cb161a 0x10c3ec87e28087 0x63450e85c10b7a 0x298c3b68a8f0486)) (q (w 0xd5428183d51686 0x20c428089cb161a 0x10e02f8011059e 0x2c3402181db0f21) (w 0x4416788311396 0x3cc114404380be 0xb3c124876d06b6 0x18cc02f80430022))) (q (q (w 0x2a3a021c77b0eda 0x26ba079c1531966 0x45e741db9476 0x1a162818a448003) (w 0x1a1405785550451 0x3cc00087710626 0x140c3bb8a630e3a 0x76c3aa80430f0e)) (q (w 0x20c402f8011059e 0x1ae436940018c66 0x27241ad8249036e 0x3ce0c482cf02d2) (w 0xacc18680f706ad 0x70c0db80af06f2 0x1c7434287550106 0xb3c28187770f0e)))))))) (q (q (q (q (q (q (q (w 0x2bdc54781870312 0x17c008800101e6 0xd52000c8310086 0x43bd40118486) (w 0x3fc32a40018eda 0x17e19c86150087 0x36ba041c1630e71 0x1d2a057c60701fe)) (q (w 0x2eaa079c74910b2 0x1df43bf877706f6 0x170c2c38977194e 0x161e28185bd0b82) (w 0x1b4a079c0f30e99 0x1b060cd855d1a76 0x1b5e39c81570ea9 0x141c10380010b0d))) (q (q (w 0x141c10380010dae 0x153404e8cdc8b0f 0x70c41182b3055e 0x2b1a3ecc249036e) (w 0x1f640c6881716ba 0x17c05784ab08f2 0x198c0798a91125e 0x81c31182d11a6e)) (q (w 0x140c1ea863f0a0e 0xcdc2db85bd0b82 0x26425e836080bf 0x1d743be877f0cae) (w 0x17c1bd87790eee 0xf5428382070002 0x16f42e085030a02 0x1e0202fc587066e)))) (q (q (q (w 0xd5c1ac82c70e22 0x161c19b805f02a6 0x1f6a02fc7730b6e 0x3572057c74108fe) (w 0x17c64040f382da 0xd8604b80c280bf 0x161e5b281f914b9 0x3ce0c680f30e39)) (q (w 0x170c28386850ee9 0x1d4c23f881c8b7b 0x16f616885bc8cc7 0x141c1bd84ff12c1) (w 0x13fc3ad87e890b3 0x1d523adc5070f26 0x1ce40ab816101e6 0x81c00082c70b7a))) (q (q (w 0x11e441e40f38a0e 0x140c3bb87870e72 0x141c10380011902 0x11e460d41578942) (w 0x55e0ab8cca907b 0x3ce079835702a6 0x1ce245bc5b50f01 0x24be3bb88f588f2)) (q (w 0x1f624a1c3b906ed 0xd5412489010a06 0x81c00080f3059a 0x11e43f440f38a0e) (w 0x32dc0e747d98ea6 0x1e4c31b8d850a7e 0x79434285010a0e 0x277c50980e10012))))) (q (q (q (q (w 0xa3414d8dcd0562 0x81c000818b065e 0x320428180f30a0e 0x4497850c839f) (w 0x97a0f2c507040e 0x2d4c37480ab0872 0x1dc43aa8647145a 0x1b3c38787870e72)) (q (w 0x1b6c36e867d0cd2 0x1e4c65381e50dca 0xa84311818d0666 0xc3428382070002) (w 0x3204280850301e6 0x141c6408685039e 0x2ae2de80f31692 0x40558a3b0dad))) (q (q (w 0x2ae0798507040e 0x3ce123816d186d 0x73e123816d06b5 0x58638e81610e71) (w 0xb340ab86d7039e 0x141c10380010156 0x55e16688728157 0x1b4a0e7c4790e91)) (q (w 0x2ac3b941e59b9a 0x112c061405f80be 0x126a055c147029a 0x5b452a425f8c2e) (w 0x2dcc2b2849a8873 0x24422b2cd3b115e 0x6c4c145bd8316 0xdc60b683708cfb)))) (q (q (q (w 0x34b2342c2631999 0x42369c2cd0312 0x6dc1aa4011866a 0x242a3f4c2af13be) (w 0x24460c382490ab2 0x118e01184631319 0xd72128c1fd04a1 0x266a4b0c1691476)) (q (w 0x70c2a3496981a6 0xd1402f49778336 0x1d3423c87e480bf 0x11ee23d87e2868b) (w 0x1eb639e84790f59 0x16a42d383cd1abd 0x90c42f83588b4f 0x21c1cd80348b53))) (q (q (w 0xccc468485f8102 0x26361018cc491a3 0x1dea03ac01300e9 0x2d0c2de499189f2) (w 0x266e04e8cc88b7b 0x1b4a4d7c5611bad 0x62c66c46d39686 0x1b0616a86c09387)) (q (w 0xc6a259c4b30611 0x14ac2fa431b9686 0x27561cb8abe9397 0x2762360c1890d81) (w 0xcec6cf415d82ba 0x28761b28c6a93b3 0x79a522c11516e1 0xb1c6a54a5d83e6)))))) (q (q (q (q (q (w 0x1b443788572957f 0x2c1623e87388ae7 0x18da1b7c36f0ef9 0xb44146829b135e) (w 0x1d8408a87ec935f 0x2d760c988ba964f 0xc1a5b8c26f0015 0x6846524bab95b2)) (q (w 0x201c2df87d6975f 0x27407047d7903e 0x207e632877e900f 0x202640885b91011) (w 0x204640a85b91019 0x1f423f1cda70fc5 0x1f725e2c7f90b7e 0x2a3c3bd4bcf8b7e))) (q (q (w 0x310e2d987809837 0x8f4632c97f0319 0x224a635c1570eda 0x32060c688938666) (w 0x32563da85b90f65 0x32ce3f685b90fdd 0xac415982630dd9 0x289c5a94cc595e6)) (q (w 0x332634b86cf05ea 0xd52665c1891ba5 0x333e1998ccd845e 0x32d25cac2c71729) (w 0x16ec3e94cb58996 0x2f3e5e7880c8fa7 0x33663db85b30f65 0xd52638cc71042d)))) (q (q (q (w 0x34c43c04cdd8476 0x2c16582878499f3 0x1fd267ec23506b5 0x35243bc4d11898a) (w 0x34de0c986ba9a5b 0x217a340c05d0d01 0x1dca6a5c21b03ee 0x11242fc4d4d8106)) (q (w 0x130c5348db69aa3 0xc241958b6e94d3 0x355e26286c89aab 0x2dbe6aa81d716dd) (w 0x355605981670205 0x33c64258cf10fad 0x51a6aec1e11add 0x20a45834d6582ce))) (q (q (w 0x2c1e37286df0d5a 0x14442e785cb1441 0x1ccc3df45cb960e 0x41c49381028e67) (w 0x28866bd845c924f 0x52a583c05d19f5 0x8e469b4d678306 0x8e40c982169a6f)) (q (w 0x35be2cb8bb49ad3 0x1be26bfc5ff14d5 0xa445c140a5814a 0x20125c1c27d0df3) (w 0x16fc3ea47d38fa6 0x35022dcc7d30b72 0x28467647d38306 0xf7e1ef83b499db))))) (q (q (q (q (w 0x48622e81211441 0x1c6c3ab815b0e45 0x21c0188d3c82b7 0x14402e890709b6) (w 0x27aa38dc23f160e 0x67c6c14907834a 0x8746a9821e93d7 0xbb40f38c029443)) (q (w 0x16645044d3d92f2 0x22440c64a0986c6 0xe4c1c248919162 0x238e47187708727) (w 0x256a6a9c3110ee1 0x8b438e4905920a 0x193e3278776845b 0x16326c0cd330ee1))) (q (q (w 0x15545514d8d99ca 0x2e060ee8b809547 0x41408582950189 0x367e2ce8796818b) (w 0x203e09a85b5101d 0x1ce2448c97f1121 0x5843bd415f82be 0x369e562871082c3)) (q (w 0x1c926e1c1c70319 0x5963e887bd02ca 0x2ae26e9c32f1b69 0x1b0c38a4dd78d5a) (w 0xd8c1b284f08d87 0x377e30589ee9bb7 0x1f3a6f0c249186d 0x26fa6f1c7ef0b76)))) (q (q (q (w 0x26fe2f085df0ac2 0x36ec382c3cb0e09 0x9344bf4de5878a 0x374e6e9818c9bcf) (w 0x1f526f4c5611591 0x1dca09ac135101e 0x25f461b47d58622 0x8d461b497d85c2)) (q (w 0x33f616f8cfc9bd7 0x5a45628893031a 0x37be2d1876c9bdb 0x8726f8c45d0ef5) (w 0x8fc6e54df3847e 0x2cc06a81049b97 0x37de2c98a589beb 0x1dd2587c363161d))) (q (q (w 0x16d43f84bad975a 0x35343bd4df98f9e 0x157c2ad87d69bf7 0x225457b818c9bfb) (w 0x214c0b0489595be 0x17c3bd4adf82a6 0x352417a405f8eda 0x38060b688529bff)) (q (w 0x1292701ca5502c1 0x19a46a48dff144e 0x289e36d86cf0dca 0x1d52664c1151991) (w 0x37fe3b9873902aa 0x2cba5f6c26b17d9 0x10f46a84b2f94f6 0xc245f683069aa3))))))) (q (q (q (q (q (q (w 0x2dd60d18b7497db 0x33fc57580471af5 0x29ec6bd8b2e9c0b 0x19be0cb866e965f) (w 0x35ee1c081a30a9d 0x6761c0819d0a99 0x2f8a1c0c16905d5 0x381e1a68221061a)) (q (w 0x38263aa81590e39 0x2bd2703ce0706a1 0x11c67f4af5837e 0x36fc0c64e0b95d6) (w 0x383e4b187da9c1b 0x248665a89210dd1 0x217206ec0dd0569 0x2ee415a82b704b2))) (q (q (w 0x6c68a485d8342 0x345668c88aa996b 0xb845a685611689 0x2d165a181890ac2) (w 0x1dba5a6c6cb08b1 0x8f43b6464f8c9e 0x960128d029a33 0x177a681cddf0319)) (q (w 0xc2a6efc5971b76 0x740d54e118526 0x101c2e88a029c27 0x385e43d8b529c2b) (w 0x86a28dc51b0c71 0x38525ccc2171732 0xc744cd4e158a5e 0x356468380e1031a)))) (q (q (q (w 0x9b43698ad90562 0xb6c48146d385a2 0x31da6accc770646 0x35666ac81d11382) (w 0x30526c6c1df1b19 0x2d0c30982e7037e 0x101c4174e19852e 0xb2c2118638880f)) (q (w 0x2ff40ea8530905f 0x386e1188b75042e 0x5fe042805502fd 0x54270eccd102f9) (w 0x6fc6654e1f9496 0x24760f9891c9c43 0x108e16584231b09 0xfb42a785810a61))) (q (q (w 0x1400480e09c47 0x389e2d08ba49c4b 0x27ba0bfc17f0111 0x7f44d44e298c26) (w 0x165c63d4e2b9422 0x20a42a88cd69c5b 0x38c6410810c9c5f 0x38ce08288210115)) (q (w 0x328a71ac3cd0b11 0x16642c44ca38012 0x38e61cf80349c6f 0x26c60ba89b10a49) (w 0x38da1efc3c307bd 0xfac10e4e378756 0x8441078e229c77 0x36ec0fd84ac9c47))))) (q (q (q (q (w 0x67c42144ad8b36 0x38fe07a8cac9c7b 0x2dc2720ccb501c1 0x390e15982b1033e) (w 0x343c2ff888d09a9 0x1b1c36884a2911b 0x343e0d0854e8da3 0xac2722c5ff09a9)) (q (w 0x29ec6c64e478592 0x363627e84f9185a 0x31ec2ed8e150bbd 0x126a70ac4fd09f2) (w 0x6fc000863b193a 0x39262b085db0472 0x50259bc561166d 0x386431d4e4b954a))) (q (q (w 0x38662b08ac90c6a 0x323e70c8513191d 0x19526e8cdd115a9 0x24142f64e198526) (w 0x2cdc28c8994920b 0x393e05687849c9b 0x323e64784950281 0x17642ed85191599)) (q (w 0xf141da4acd8ac2 0x2c7658e818c878b 0x2eee1198bbb16f9 0x1162728cc031205) (w 0x13d46cf4e538c9e 0x251e12d89469b3f 0x284272ac0090769 0x846d14e579302)))) (q (q (q (w 0x218c0e5810d0216 0x37a412582e5005e 0x2b9c05648638ac2 0x278c56785309b47) (w 0x395a464c5611192 0x10bc2874acf9c52 0x1e2c47f86ab0dc2 0x1c943e881650466)) (q (w 0xc5c5678c7b07de 0x6342d08e2b0252 0x18544648e290f7a 0x59652b82b713de) (w 0x59449a8e2b0319 0x27bc71488c90c2a 0x16846448ad082cb 0x1c962ec863b0c6a))) (q (q (w 0x1e2e3928561163d 0x1db2392c9fd0e49 0x27f611988c99a6a 0x7cc610852f1282) (w 0x1e2c3928e270bbe 0x1e2e20e84a48e4b 0x594392818b0159 0x1aac370887e82cb)) (q (w 0xc345408773069a 0x594202840107de 0xadc60989348803 0x1d7a200c1650802) (w 0x1c963e087b10dfa 0x2b41fe85a118b5 0x368a200c1650802 0x59420084bd041a)))))) (q (q (q (q (q (w 0x8362c98c5a82cb 0x10062c183c31405 0x1dd243fc23317d1 0x300c31c416582ca) (w 0x2c7e0c98c5495a3 0x77c7034c1385aa 0x27a41c785449913 0xe0c00f88429b47)) (q (w 0x1ef26f4c543071e 0x17dc4cf46798cf2 0x36340228d1f12aa 0x13f42958b651716) (w 0x326a3dec1df09f2 0x28924cfcca511d2 0x7541814a258996 0x2d96458821c8607))) (q (q (w 0x25d24ffc9ff0c75 0x2cee31c85131676 0x220264dc4fd0269 0x17e2440c4eb02e2) (w 0x1a8268fc29b051a 0x1aec03546a1859a 0x1a2a478c8f10326 0x5dc4c4468b863a)) (q (w 0xc8470049898a0a 0x1bc1358cea9b1b 0xacc56e863a99d7 0x38a620285de95bb) (w 0x8f45f18c3306b5 0x32243b64c3383be 0x175c64148ff91fe 0x18401680889907)))) (q (q (q (w 0x3966261850c9caf 0x4124e4c2df1391 0x1cc2084e5b8036 0x10462ac85e080e7) (w 0x2f8a655c2931955 0x39760e8831f045e 0xe0a395c2db0e55 0x424d4e5f803e)) (q (w 0x398e18b887e9cc3 0x10ca732c1770001 0x17ec4d180a3096e 0x12de13585f7060e) (w 0x17ee10d8e13042d 0x39424d1caa5115d 0x384e0f981fd1842 0x1522733c1a301e9))) (q (q (w 0x39a610e85e107c6 0x2fba71fce3f043d 0xf842f04e6b9b7e 0xe3c72f46a38d46) (w 0x65c208821d0a92 0x35ac48545498ab2 0x15444164d6b8bb6 0x20b62ef85d90442)) (q (w 0x295a4d3c9a70319 0x1c2a5a5cd851696 0x36fc60189190b26 0x2fb461f85f88e17) (w 0x30fe072818904d6 0x10f425880a30865 0x1a2635786888963 0x14b2357c93f17c9))))) (q (q (q (q (w 0x35aa736c30503be 0x267472f49d393a6 0x6344de88cd043a 0xb6616c88be9ad7) (w 0xc4c5b38bc905ed 0x1a9437f89b29793 0xd6448e83569367 0x144444e8b289cbf)) (q (w 0x17fc43e4e6f88f2 0xc403c8e1e90fb 0x2b2c231866e80f3 0x2cac20e86d088c7) (w 0x1ee415f87a88da3 0x387e119876c9597 0x39c60c385a111d9 0xaa739c2391741))) (q (q (w 0xb1c345402b8366 0x74418f89cc8367 0x34ca345caf3045e 0x33422c86678cce) (w 0x39d653c8164939b 0x163273bc39d0acd 0x16a73cc3b103c2 0x59c63a4e7b8072)) (q (w 0x1f840e1886098eb 0x86c0db88429cfb 0x14bc6164e7f83be 0x8dc032805d1742) (w 0x255a740ce7f03be 0xe7c4b749578142 0xf7a1cfc103020e 0x4740a343df808a)))) (q (q (q (w 0x12342498b0292df 0x124e3628a32891b 0x22a2bfc57f07d9 0x20846be4e8382e6) (w 0x3a162b088a89afb 0x304a743c4fb01c1 0x98c1388d2f0386 0x315c10b4e898556)) (q (w 0x63262bc2631ad2 0x3a2415682631a2a 0x3a2e11c884a9d13 0x32d4298891b12ee) (w 0x98c138884311d6 0xaac5b88b51055a 0x188c727825292ef 0x92c411425380be))) (q (q (w 0xe740c381cb04a6 0x63460788c884a7 0x1534697852f04a6 0x541568271073a) (w 0x2dc415589770046 0x156c411425384c6 0x94c746c63b0abe 0x3a32129c2ab12ee)) (q (w 0xaac1b1825312ea 0x22e464d425392ee 0x70c4ff4abb9576 0x2f0a4ffc32318ee) (w 0x139c55d818d191e 0x34ba64dc4fd04c6 0x3a3613182710266 0x2e2c2978b4b1201))))))))) (q (q (q (q (q (q (q (q (w 0x13e4746818d03b2 0xaac13182531936 0x13f44bb876d04e2 0x14c42a785b884a7) (w 0xab413884fd04a6 0x1df2129cb710046 0x3a362678c9b8b7e 0x1b4c54f8e751019)) (q (w 0x25dc06b88230b82 0x34d464d82710a5e 0x2dc406f8e8d0a0a 0x162c0c646d384a6) (w 0x18fc69788230266 0x25dc1318d350da6 0x1db4138852f0556 0x21443f546d392ee))) (q (q (w 0x1e0a3efc7ff0fbe 0x9643ffc77710a2 0x1a446db4e8d84e2 0x16dc1a24691869e) (w 0x3a462db87fc9d1f 0x31c3bc8e8d1d1e 0x3a3606b876d01be 0x1db474684a10955)) (q (w 0x153c2a685270aaa 0xab44bb82530da6 0x1dda129cb710046 0x12ae3c187391cde) (w 0x21604281f703cd 0x317a369c3c31c69 0x1df40c681d718ae 0x98c6978b4b0ac2)))) (q (q (q (w 0x9c41558253055a 0x284443f8c6083af 0x2b42d0832b176e 0x2a9407041d783ae) (w 0xd143fe49778902 0x94c15688aa868b 0x3a241294b4b8eda 0x2dbc23187d696e3)) (q (w 0x94c0eb8b4b05fa 0x1622231c76d16e2 0x240423143af875e 0x2f843bd41d783ae) (w 0xfdc1fa87fc88c7 0x54c0408a8087eb 0x428180e08103 0xab400288ab1697))) (q (q (w 0x9bc12981d709fa 0x315e1e783ec976f 0xbf45b781851695 0x13f40028bb705f6) (w 0x616137825303ae 0x6145b88d291695 0x94c00281d707aa 0x14c42f418584de)) (q (w 0x2df40c64053800a 0xb542b08d2e83af 0xacc56d8c5284df 0x9c40c682d504de) (w 0x17a137c18504c6 0x77c2c242fd8d16 0x98c66a804e90bf 0x6cc376404f85fa))))) (q (q (q (q (w 0xbf64cd800a8367 0x23cc18e868503c6 0x1fa20f1c1b3031a 0x284c0f1819b129a) (w 0xabc45981b30562 0x1a2c0c6404f809e 0x13c02f82cd058e 0x14bc2c2884a809f)) (q (w 0xabc69288bf041e 0x183c6df8bbd0522 0x140c22941e38ca6 0xadc2fe87028d0b) (w 0x1a141bd8adf0972 0x78c30d84b9059e 0x1a843298657097a 0x64c1668c5483c7))) (q (q (w 0x12e60c682cd846a 0x78c30dc3350662 0x15f46528d3083c7 0x271415986a1196a) (w 0x78c30d88bf0522 0x22a2345c2c7055e 0x1a2c0058a1500ce 0x22fc14889c5195e)) (q (w 0x1e0416382af0c36 0x1a2e163861b117e 0x24c14f864b0ea1 0x25a4158817d0136) (w 0x212a132c00b04ca 0x22fc34581a10b32 0x186c350818d058e 0x53c70e46ed83c6)))) (q (q (q (w 0x24dc73c8505007e 0xa742978d5d0b1a 0x5f201fc6550c1e 0x192c14f813f01e2) (w 0x33c201fc2b1007e 0x16ac01f82670a5e 0x83c13281a10dda 0x8ec345819f117e)) (q (w 0x63455f82c7177a 0xfe0f1861b0d42 0x3c62d0859b1095 0x4fe3db85b50f55) (w 0x78c01f8c6f01e1 0x8ec547403f8f0a 0x1b5c0a982cf06b6 0x3c45ca8c8081e3))) (q (q (w 0x78e3b68153072a 0x3492132c2671c8d 0xb1c45488dd1b36 0x1e0a1cac7770a06) (w 0x28b420d85ab9a3e 0x35243aa89b90152 0x1b6c36786e50cd2 0x2a628686dd0e1e)) (q (w 0x2a419788bf0455 0xb1c3c3839508ee 0xfc3c281e30972 0x1db401f8a830eda) (w 0x212a054c04f0ee2 0x6840fc81d51872 0x8bc0c58b650436 0x163435c852e83c7)))))) (q (q (q (q (q (w 0x8543eb884b07d2 0x75446a422b8342 0x8ae117822b042e 0x177c6ef8c6f190d) (w 0x33021cac3e507d2 0x2374470861b8342 0x78c117822b072a 0x3c2054c76d0152)) (q (w 0x3242078c1531126 0x176c09a41e39936 0x1b7c414862b0aa2 0xadc16788590a1a) (w 0x68410b8c5503aa 0x1de428081e318de 0x78e078822f0f0a 0x215425d8367076d))) (q (q (w 0x9cc15a85f90136 0x177c1fb422b8862 0x20a436f851107de 0x7c46b85510c56) (w 0x68462a82b700c2 0x13fc1158e1a872b 0x2c03583710ed6 0x1aec63784bd072a)) (q (w 0x8bc10b81d518aa 0x8ae0c581a116ca 0xf940d485df01f1 0x31bc078822b0a02) (w 0x85c0ea818b16ca 0x8bc62a82cf10b2 0x35bc3eb41a98342 0xfc0f181a90b72)))) (q (q (q (w 0x8ae3c282070152 0x16cc6598d6f0fe1 0x6a411585010fda 0xfc3c280a903c6) (w 0x177c5d641a9840e 0xefc1bc41e387de 0x239c156846f0212 0x17f43048c8d14d6)) (q (w 0x23e464f89f30a5a 0xfa43c9817d0bbe 0x1404281806507ca 0x85c0d0878711ba) (w 0x7d4100895501e2 0x333c1ad88eb061a 0x62c1688a910952 0x1dec0d4822f030e))) (q (q (w 0x3dc661850481e3 0x31ac11e85df08c2 0x3c41038c69142e 0x99c2988bae8353) (w 0x684692882f142a 0x32dc425422b858e 0x3064297803f041e 0xa4414682671942)) (q (w 0xacc1588bb91b36 0xab6163877b01e2 0x1df43eb85b30e59 0x8f43bd82070152) (w 0x1df411e8c42859f 0xede2df8c90872b 0x1df43bd82070152 0x14142e88cc6877f))))) (q (q (q (q (w 0xeda0d4cc690352 0xd9c02d81a90942 0x38e424d817d1c4a 0x31a450b855f01ee) (w 0x3c43be83bf1956 0xcbc47582ad0312 0xe541aa829b1b9a 0x21646bf41a9858e)) (q (w 0x1e1405487f70fe6 0x36c3ad8d1f142e 0x114427f846708c2 0xc34197829b0352) (w 0x81c1ca8bbd06aa 0x54c15682c70ef6 0xd9c1e884348153 0x14c428285890b5e))) (q (q (w 0x2ebc1088067008a 0x20bc1158041007e 0x211406d80f70016 0xab40c4877b01e2) (w 0x684550823d195e 0xb1c0548d2504ce 0x258c2da8cde808b 0x20fc1bb83f713f2)) (q (w 0x1dec3c2837b0ad6 0xbe409f40f78aa2 0x43c28886e50cd2 0x164711814f07ee) (w 0x11bc24d836711f6 0x3dc50b80ff0ab6 0x153c2be85810ca6 0x8c49681cd11ae)))) (q (q (q (w 0x3847128e4116a2 0x6243bd80f1009e 0x96411e8caf0532 0x3494133828f0522) (w 0x54c156804502fa 0x2a40d08aa10476 0xe40a7404f858e 0x15ac11580411bb6)) (q (w 0x235c417800b007e 0x13fc235846101be 0xa3c022817d009e 0xa64657823d0476) (w 0x2a40d08aa11a4a 0xb1c0c4877b055a 0xa6463482ce807f 0xd6c1ab8dcd0536))) (q (q (w 0x81c163803f18d6 0x3c425c403f81e2 0x58201fc05f007e 0xb9a020c1531bce) (w 0x182450d8d85091e 0x1160c3818b0252 0x632027ca2b1c55 0x10b202fc1b91232)) (q (w 0x125431d40a98596 0x8ec1ad40df85ae 0x260424d40f182f2 0x295c4d4844511ee) (w 0x33422c40f79b0a 0x12ca0d4c479027f 0x34fc53886f9027a 0x43c0a442118646))))))) (q (q (q (q (q (q (w 0xa6630a89c48457 0x179c1ad89af1409 0x290a0abc2d102ae 0xab601f8abf0a2e) (w 0xaba167cd29007d 0x2bcc66281850366 0x61415941b385a2 0xe5600e867c86ef)) (q (w 0xede4c281f500bd 0x1de43aa8a250f0d 0x2baa1dfcbd10d4e 0x9c415882b5076e) (w 0x49e17f8126876f 0x14321fbc18b180d 0xddc157442d88ee 0x6660cc82d506ef))) (q (q (w 0x217ece0b05f9 0x1dca218c4f91a4a 0xf5440744359c12 0x118630385f4888b) (w 0x25a20b2cb4302c9 0x13744ac44678592 0x12a662e885e88d7 0xc6a029c18700a5)) (q (w 0x62c385431b85c2 0x12e65a18e748967 0x123228bc1fb1c25 0x59c431448d892a) (w 0x17d65668e488bcf 0x352a2a4c2390a91 0x59c38d464b830e 0x1a2e0ef821a8cfb)))) (q (q (q (w 0x192a18dc1870635 0x48c33e464b8462 0x19f611a88f08247 0x2422350c5551081) (w 0x11663d89a9008a 0x14b2376c0691ac1 0x251422b470b8aba 0x259c25885f88e37)) (q (w 0x1c0a2fcc323060e 0xf44610472d88ee 0x156c68e83690caa 0x1dba1e8c6070aba) (w 0x21bc216475b9296 0x1dae3b9877b069a 0x4e23d5cd1d0ca9 0x4e614081ed035e))) (q (q (w 0x1d7a0d7c5fd12cd 0x13e401f41ed822a 0xab438887e08503 0xb3c11e8c7c855b) (w 0x1b141ec84588e23 0xac43868a19018e 0xc7414686490ee2 0xb3c1638c19061a)) (q (w 0x15646f742c78996 0x165c163818d059a 0x1c442ef85e10b1e 0xb3c1ea82ad0f0e) (w 0x5c43aa82810ef2 0x13ec3bb847d0a3a 0xfc0bb87390f0a 0xf5445482cf11be))))) (q (q (q (q (w 0xcc459e4281859e 0x8bc4aa8358855b 0xd62166cc65058f 0x31f414082430dde) (w 0x170c63543d9859e 0xa06167828107b2 0x196a1ecca770319 0x1bbe3bc8785083a)) (q (w 0xa043f4c8b7059d 0x1a820d9c1b30503 0x2d0c3c346a1862e 0x26043048a168fe7) (w 0x63410085df0a46 0x22fc01f8d9b04fa 0x1fa411e835b0366 0xac20d9c28105a2))) (q (q (w 0x1ac00481b31d0e 0xb3c1ea80f10cfa 0xb445a8803f119e 0x55c14041b38502) (w 0x1c443f441578fd2 0x1fa40d98b7c84fb 0xa0413e8a9103ea 0x2d0c136826e8367)) (q (w 0x177a136c2810fd2 0x9b41a082010a3a 0x2a445a1828d02e2 0xfc0ab827d0502) (w 0x148c2f0426d8fd2 0xfc0ab87e906f2 0x146a137c28104fa 0x9bc2b0818d0536)))) (q (q (q (w 0x2a4401f81570fd2 0xfe14082d104fa 0xfc0c381b313bd 0x9f4548826d0d42) (w 0xa0416887e91686 0x1f642618744807f 0x1144288850f08f2 0x6e42f882b482af)) (q (w 0xfc3b741b393ca 0x9be49d8e7e84db 0x30b213ec6f90319 0x30ac2c4426f84de) (w 0x75442b82330bbe 0x24fc72c42818b2e 0xb4620d84a4859f 0x86a1a0c5af1405))) (q (q (w 0x23042ec43799a42 0x2f6c2ca84010bbe 0x2e2c49b83088a37 0x1d4c34f87a68a47) (w 0x5422cac803103a 0xee098812d0076 0x2cba096c1691125 0x70c5d045af865a)) (q (w 0x2d8c3b9467d970a 0x1a7e3bc87710f0e 0x160a388c1d50bf5 0x1ada1e9c3d30792) (w 0x2403546b7836e 0x40b04745800e 0x54c0a68df08fb3 0x203e3ad87848fd3)))))) (q (q (q (q (q (w 0x28da3cacacb0f29 0xe3c20a451b8a36 0x176c2f0859f0816 0x10560c08a8a871f) (w 0x54c1b888930fb1 0x36bc10089f08fb3 0x215615f8ab6908b 0x1dcc116c22d0f01)) (q (w 0x8dc624469f8d3e 0x217e06a8d5490b3 0x177c2f0857d1731 0x224e2438df490c7) (w 0x6fc54448b3805e 0x373a460c19316ba 0x64c6b48c550afa 0x70c2ec48cf8472))) (q (q (w 0x60449248e78bbe 0x14b44de8d9491d7 0x23ce11a88f1830e 0x1082168c10f05a1) (w 0x1082484c26b063a 0x108613582970526 0x2992492c0d5014d 0xec0a549378c1e)) (q (w 0x1d4c4d9881a8077 0x5845628c1a9277 0x84c29f85e0927f 0x28340f08e3e9297) (w 0x2ee469281a101a6 0x160c628858c92c7 0x1a4c1b58b4c92d3 0x17bc12c8896930b)))) (q (q (q (w 0x26be2f285270a5e 0x26f63e385b30f85 0x2716164846719e9 0x279640d85b31019) (w 0x72e0cb82390395 0x27c611d82db173d 0x27ce22188211681 0x1d7c3e081590e51)) (q (w 0x25d431d415982b6 0x166c47c8c2082b7 0x54c67e8a808e53 0x281611c8b589407) (w 0x192414281ef0cb9 0xa161a7834d0362 0x197639c82c50f09 0x58250ac239163d))) (q (q (w 0xcb46ff4a039406 0x11341b04a178646 0x312a1b0c14b060e 0x13ac5178361023a) (w 0x285c4298dfb1bfe 0x195a275cd6d02a6 0x301404582ff131a 0x41408185130a32)) (q (w 0xbc08e809b012a 0x32f447042ff8012 0xbec60281028a27 0x238250cc09d012e) (w 0x144c50c8a2596c2 0x35b427e8c4b05fe 0x19447042ff805e 0x41441080891457))))) (q (q (q (q (w 0x32f4059899b1726 0x37c46258a2d865a 0x13ac17f802f1ada 0x35b4275895f02a6) (w 0x212410b42ff830e 0x6e40e38c3d11aa 0xbbc0c3820709d7 0x48450c8b6092bf)) (q (w 0xbc34580611896 0x29960a98d6d19fa 0x16fc3be841111a9 0xbc4af810d00e6) (w 0x33f46f880b3023a 0x1ce032877502a6 0x21b40cb89d319f1 0x29946258073043a))) (q (q (w 0x10466b682ff0ef6 0x18402e80730015 0x38c40a54073997a 0x87408e80b30372) (w 0x35b401780891896 0x37c4208807312bf 0x54c6b68cfd05fe 0x61c4af8c2280e7)) (q (w 0x35b46258009005e 0x10466b68cbd1456 0x286427e811d1449 0xbc0c384110686) (w 0x1cc6b68c4b19fa 0x2382039c2ff02a6 0x2cbc3c142ff89fa 0x257e1ac8dfa8823)))) (q (q (q (w 0x1dec6fd83210dad 0x3c4275818c93a7 0x81c18e831f0476 0x2e8446e40f185de) (w 0x81c345884900ca 0x65c64344eb85de 0x2db41928d6d09d6 0x2864515821c9433)) (q (w 0xc945b68d6d09d6 0x285c4e980f11bfe 0x54c17f895e81e3 0xa3c0a344eb81e2) (w 0x274e11f88d492bf 0x68c69844eb89d6 0x474005878100de 0x32f45bb8a7d047e))) (q (q (w 0x37fa275c0f109d6 0x54c07884eb10a6 0x13ae67e8be681e3 0x362c45448538476) (w 0x63410083c100ca 0x54c07888531be2 0x252c0938c2c942f 0x1a2c5b08413042e)) (q (w 0x238445488dd1092 0x13f41a482ef040e 0x214c6f88a17051a 0x13f4289815301e2) (w 0x54c07888531be2 0x3c40c48072824f 0xd2627e88a880e7 0x214c6f88127047e)))))))) (q (q (q (q (q (q (q (w 0x49e039815301e2 0xc140058ceb1a41 0x29f45d1823f1ada 0xbbc1038849197a) (w 0x1cc5b688d510a7 0x2dd4643494b824e 0xe7a50bc23f10ee 0x52c02b82691a16)) (q (w 0x285c0a383071232 0x54c05d894b047e 0x2db453d885301e2 0x169a4a5c073024e) (w 0x8145eb887f1a12 0x35b40c681d100aa 0x214c0a98a7b1296 0x816093807316da))) (q (q (w 0x2c081802100dd 0x81c4248ba31806 0x8fc03c88d505de 0x1e605d8b6d14f6) (w 0x39a2d3ccbd11a9 0x375472b8a2d14fe 0x35f4205803118ea 0x214e05d84ed1496)) (q (w 0x1864005840b1cad 0x169c4298a2f1726 0x2db453d80bb00f2 0x1840168aee80f3) (w 0x6345eb800b00c3 0x81453d80791ada 0x3c4039812716da 0x2b240c6407382a6)))) (q (q (q (w 0x2a42aa804f13e6 0x27cc55440798d72 0x1e41a480a98aaa 0x1a2412e407989ce) (w 0x17a404885770a52 0x1bbc43e84a50946 0x30ec3c28779083a 0x1b3c15085330586)) (q (w 0x1e14585870d0e32 0x24601f87730632 0x17347048d8f0f01 0xd2c1a685510442) (w 0x20a404880f18c4e 0x2c2c38b87130d5a 0xfc3b983191246 0x2463c287870eaa))) (q (q (w 0x2a84692826718b1 0x81627e8452824f 0x1e4048825d8f06 0x12f426984e709ca) (w 0x24604c82fe80f3 0x238204cc25b1241 0x178469585211866 0x170c69442c3847a)) (q (w 0xb0c290c76d0697 0x3c431387730aa2 0x1dbc04c87711246 0x1de4272875500f2) (w 0x20a438b86ad09a6 0x12f43c18b0b0e26 0xd2404880a90f0a 0xd6a078c4e70f0e))))) (q (q (q (q (w 0xb0439c817714be 0x1e143b782b7101e 0xd6411e85208587 0x173620e86d88b4f) (w 0x169c0bb87391876 0x3c418683190ee6 0x248c04c87710586 0x1e0c1a480a90f0a)) (q (w 0x1de403c876f0122 0x1d54273878709a6 0x13f446e407989ca 0x1dca03cc0790123) (w 0x327429240a99aa6 0x30843c140f18922 0xc6627e89008587 0x20b2269c5b51a51))) (q (q (w 0x264c18244e5857e 0x169e193826b111e 0x1a2608582950209 0x1b664708a871151) (w 0xc12377c99b0289 0x222389c30912ae 0x1b6403c48539cf6 0x81428a84f909fa)) (q (w 0x1b66303899480f3 0xcf2447ca430a35 0xcf61408a430b26 0x223e2dc852f111d) (w 0x26c2490c49514ad 0x65c465440f881e 0x232e2e187d70eda 0x2e1411c8d6b0bc1)))) (q (q (q (w 0x18042dc876d0ab2 0x23824a5c1870312 0x13e427e88a9067a 0x11f44d9433d80f2) (w 0x170c19e876c92af 0x269a19ec4fd0eea 0x23742de85931486 0x1e422988a911c2)) (q (w 0x239a19ec33d09fa 0x65c4cf49939302 0x267e2958ca91337 0x6324d3c9750db1) (w 0x146c54b876d119e 0x22a447085c31486 0x13e427e876f0eea 0xaca28dc33d00f2))) (q (q (w 0x4d20d9c19b0366 0x63472689a71412 0x1e427e88450c0e 0x1db4295899a919f) (w 0x19444a488ad0fae 0x1f5c465899e9337 0x233c4cd81871a52 0x13ec03c833d126e)) (q (w 0x260473e48cb89fa 0x13f44cd860d1196 0xcf449b88cf09f6 0x252c09a48cb80f2) (w 0x13ec27e88cb119f 0x2a5c56381349197 0xcf403c84fd1337 0x164c2718dd0933f)))))) (q (q (q (q (q (w 0x269e465818c89c7 0xcf403c8937133e 0x23846d685cc933f 0x1ce43c187851152) (w 0x1e427c84fd0ef2 0x267c27d87770a36 0xcdc0b88b309363 0x15f447441719102)) (q (w 0x36c4602821d0fae 0x6fc456876d18e6 0x220615082e70372 0x195c4d886131565) (w 0x29042dc49b380f2 0x26cc29881351413 0x26c44cf84fb09fa 0xd8c6fe815a9367))) (q (q (w 0x13f432b88811366 0x5c428d84fb00f2 0x56e4d88615067a 0x223c2038975159d) (w 0x13f40ad864d0692 0x26c44cf807909f2 0xd246c2888e82b7 0x194432a83391102)) (q (w 0x26c40b8807902b6 0x13e428d899f067a 0x4120adc4fd09f6 0x26c101805919de) (w 0xec0a581510012 0x18744a78367017a 0x1f9c02b840e82e3 0x56c0b5807902a2)))) (q (q (q (w 0x266c0c64407867a 0x195c0b884fd1196 0x13e419e815b02d6 0x269a0b8c0790caa) (w 0x103e19e81710676 0x29440df81c10ec9 0x15642c98d9d15aa 0x13f4447818d1296)) (q (w 0x5ac03c84f909f6 0xcf40b8833b02b6 0x71c2a6451b881e 0x216408683830c3b) (w 0x2c0c05e83db005e 0x12340cb8525133a 0x6343eb89010eda 0x1e427d84fd026a))) (q (q (w 0x5c419d815b02d6 0x5c628d840f067a 0x2ec32a8619080d 0x56c03c818b0672) (w 0x2ac40784407867a 0x149432b83cd06d2 0xcf40ad816b092a 0x5c403c86550c26)) (q (w 0x1e427e899b080e 0x193457040f1867a 0x1004590852e881f 0x13f42078135031a) (w 0x5c424a852509f2 0x56c0b58079080e 0x4ec19e80f10676 0x56c2038171092a))))) (q (q (q (q (w 0xc2c19e80f10676 0x5c424a80f10676 0x3c619e815b080e 0x13f459081410fad) (w 0xb542c8863a8277 0x56e1828903030a 0x1d420b5ce850c75 0xb5413d8009012e)) (q (w 0xc041b0816f02d6 0x77c09a4171932a 0x178469485c30eda 0x1e427e87e70a3a) (w 0x36aa0c2c0f1065a 0x18bc0df818502de 0x5c4183811d0186 0xcb427e865702b6))) (q (q (w 0x2654309830b0276 0x1e40788abd031a 0x2af40c684fd02d6 0x3a12061c07901e2) (w 0x3a043b6415b89fa 0x5ec2f081351202 0x6fc27c84fd0a3a 0x37a43b6416b8c76)) (q (w 0x1f5c48089e30a9a 0x6e427d84fd026a 0x5ac29280ad0c76 0xc2c0c6813b02b6) (w 0x30c03c80f1157a 0x4ee17089fe8187 0x39340adcab30269 0x1e427e86310ca2)))) (q (q (q (w 0x14b20b5c4910916 0x3f469d8b3b07a2 0x3c427c84fb0c0e 0x19bc1d78bd282df) (w 0x77c0cb821f1d02 0x5ee0cd837682e3 0x56c1b481710ed9 0x13f409a87d71202)) (q (w 0x5bc24880f109f2 0x30c647848b02d6 0x1e455e818d0276 0x83c2f040c381e2) (w 0x26041b48a6f0aae 0x8e46ce413b8c32 0x14c409d415b9296 0xc9c5218655060a))) (q (q (w 0x223c0ad827d031a 0x13e427d84fd12b2 0x1db406180f100f2 0x13f44548d290b86) (w 0x138c27e894a8187 0x13ec0618327031a 0x167c4c9413b81e2 0xc9c0c6813b06ce)) (q (w 0x1874544413b81e2 0x13f43eb415b8336 0x4d20b7c13b02d7 0x5bc63e84fd0f7a) (w 0x30c078813b1a52 0x5be27e88ce8277 0x15b40ef89650ed9 0x148a0b8c0f10186))))))) (q (q (q (q (q (w 0x13f40b883050be2 0x4ec32a80f109f2 0x6320b8c0c300f2 0x4ec32a860f119e) (w 0x30c0b884fd00f2 0x1e40788abb09f6 0x30e16b8d7280f3 0x3c60ff81f719fd)) (q (w 0x161209dc2971c31 0x5c62ed85df1906 0x107459488c516a5 0x7de57187a4830b) (w 0x2aaa0ffcd191351 0xb6c612427b8bca 0x4bc2e284568617 0xf344d4433d8d8a))) (q (q (w 0x3844457436198f6 0x13b43e644079b5e 0x122e0478638881f 0xbda246c5fb0001) (w 0x21345b04491941e 0x101e422840689c7 0x146e2c98a47146d 0x322a291c31d1711)) (q (w 0x1616291818d15ea 0x268c457897501fd 0xb5c6b845918c0e 0x17b62ff85ec8b8b) (w 0x18665bd8c9906d1 0x271a30ec20d10c1 0xfc3b94751805a 0xabc07f8b828f7b)))) (q (q (q (w 0xfc6fd47cd86ee 0x22060348e3c8fcf 0x10846e683670fa5 0x2884219843d0882) (w 0x9c46708bf509fa 0x744034803f1a0a 0x28823e9c19f01ea 0x1a468287d3052e)) (q (w 0x98c17647d3833e 0xacc01681c5111f 0x71601f8027056a 0x21221dc43b0209) (w 0xe644a1408594ba 0x23fa1b1c00506c6 0xfc54048af8d5a 0x57e0af871c918b))) (q (q (w 0x241c4fe84f71191 0xad44c18ad90a62 0x69446448cb8332 0x34d2465c8cb033e) (w 0xc1452e81f918f6 0x2fe43b68cbf0652 0xddc165818d1442 0x232c00d802104a6)) (q (w 0x94e0cc8501000a 0x3d410e81d104ad 0x232e01f8069033e 0x110465f832902a1) (w 0x260c5fc84330962 0x2784670827101e2 0x241c1bb862f0a62 0x60c46481a51632))))) (q (q (q (w 0x66412988cb0002 0x14040028007007e 0x56c69e40f189fa 0xdfc48385311a0a) (w 0x13f40008005007e 0x3c43b68d3504a7 0x98c62c884a9197 0x349c35248ff9426)) (q (w 0x364c4048cb30fc6 0x23fc15b82ab06a2 0x14b41108007018e 0x223c15a42ab86f6) (w 0xfc155867b1c86 0xaae0cf821d000a 0x74415580d703ed 0x241c3e9853083ef))) (q (q (w 0x1a40cf80f503ee 0x1c3de80f11196 0x3c627e88c50a02 0xacc15a81c715b1) (w 0x1ddc364877a83ef 0x113c25e8c910f06 0x20fc6368295126a 0x231401f81c705da)) (w 0x2ffc21b8b1907aa 0x140400381a506fe 0x2204000837b093a 0x155c4fd01e2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(1,2139948428184489377798),(8,1139543209829400749),(18,109413756493959),(21,9740205157030922625030),(29,544759510679549847462585991314),(31,1581239),(32,8892339555959554900001),(33,626472924513693461712236642456),(34,41875732788927864769848743848475754641),(37,9335169514413695025309),(38,8670956099179688108171),(39,9187573055923462873261),(41,53199119357152700186869899),(47,842274846687944858),(48,435807790716356108556700885127),(55,8670811983992216232071),(57,102816082436129),(58,114910240563337),(60,2072801),(64,67706930240855147390500897),(65,83569393803297),(66,579418808948415062281202778248),(71,9003105606937009922230),(72,1884385),(76,37783396492986988307603485),(82,116010826260627),(84,105565599539261),(85,465519862336850895076083253388),(86,139104932995244),(87,9150512885652569923662),(97,1121523313090437255),(98,534854175943384603354314457224),(110,7932924208295196278922),(111,1121523865665069209),(113,117659959230615),(114,1099011912359174291),(120,70730056586267293893394567),(121,1121502421430018193),(122,932341341542989959),(123,75264524642103368145567896),(124,131956025942106),(125,1058458625931321514),(126,76473745663672971553325268),(127,75264635291046463315312792),(128,1098993770350174322),(136,1121528814205796553),(137,9335137985368885264541),(141,75263491412736369298186390),(144,7084391982655930638369),(145,72845861093901949281116299),(147,8966203114338980913327),(148,1121528812594897041),(150,869290946961055897),(151,3383607),(153,136904835449001),(154,16108044494),(155,9298244509318241558704),(156,37478951172067316203839516),(157,139102986379445),(159,12617969311017995788313),(160,1121528812863299737),(162,8043627195683594010770),(171,871585958027008451779867836448),(172,1008911880117420065),(173,8966158060200966676649),(174,4612122915974116999197),(175,83572547919905),(176,123155504037921),(178,1139547611097399374),(181,16108011745),(183,128657961697449),(184,72846488553457116522078378),(189,9187518983037966016681),(191,4543774792309250267780996622565512),(194,284754017687192385712879280150),(200,14352026281799475060742),(204,1121499123834757255),(206,1044962121572753543),(212,12618009843414642122777),(215,1139531664957333621),(217,9039999097833006637206),(226,5030527862485205598722681233064071),(229,72846340961464289745772680),(231,8486186877131357364311),(235,8892141387679607881870),(237,869295894427836569),(241,1062962773569052753),(242,8929075414271926919334),(246,8264843959346414444571),(251,8597025012095827361942),(255,9187564043225106227246),(258,1990881),(261,9003105606937009897652),(262,9335137998013873062076),(264,76472048338016765945921697),(273,75264524660127114718732441),(274,111829881506892948957519927),(275,34155253799430815851380785),(276,1884207),(277,8117288054694178029595),(278,131951059542065),(296,8855504605810728960144),(297,614088990169324182149984010375),(298,9187577560622870315190),(302,1843314),(303,616568194535689516738900566168),(304,34456525915544702910005266),(306,1094475326912929942),(310,1581110),(311,71032730812578761746538665),(317,9298280541962477576307),(318,1139531664017686696),(319,6368958884011645846577117779017768),(320,8892389109301029232813),(321,124259109585010),(322,960756330244797690802749276192),(332,9335174029561348759733),(340,1085494517682217105),(341,337598493784902421888187548287972475461654),(342,1139544311153041589),(353,1139547610761625714),(355,869290946961080462),(358,7121235942204847161486),(359,309521583664748077786442694688),(360,1558361479949549659),(364,8892199941622327533721),(382,8965964399369407094918),(383,1917153),(385,1058442131310518414),(389,1121502422638174368),(395,1121528813870096557),(396,16107970607),(397,136905372475561),(414,1022573837773095336522956595222),(416,623994324019996184319509495980),(418,8855446079355061403737),(419,707145415577936006),(420,1966305),(421,1843247),(425,34760011924705551143452694),(431,19109802627395240610011181250073182240),(432,1121528813870227632),(433,70730757612092687081652359),(438,26297235985448724523532298),(439,126457662332999),(440,106114483200145),(441,846849518089030855946956030024),(443,1121499123901980838),(444,76171182131347187582713998),(445,1117015867252736089),(446,7896134288640320413774),(448,614076596982460083579682824349),(451,69520909405732027682111622),(452,1139544862318485692),(455,626470506219332373586554446000),(457,1049465170840576134),(458,1094477526070321287),(463,66800678634040638034854036),(465,8892371093803075444872),(467,32039633624114613744893962),(471,1062978718434410635),(473,1062978719373934731),(475,1094477526070411414),(478,139104395698349),(479,41875611032558429487893728408874778650),(480,842269349196734606),(482,995415378242396298),(488,76473745663676820716421307),(489,129207784546445),(492,7121285480151480795289),(493,1080981022584717456),(495,119860794843279),(499,136904835915823),(506,1080987069696835665),(507,9335142475223409205418),(509,8523328107792261324935),(511,116562259992721),(512,8707921672962785812686),(515,1139547611231650008),(517,132505379938449),(519,1139544310683238557),(520,6936818041062914310258),(522,37222765407396645087673461881959481480),(528,8966099507358362673308),(529,9187564043223428407462),(534,12987052816778924843040),(535,139104060145757),(536,8523382151539559121049),(538,105563586428961),(540,1085473625686122641),(541,64383085141138172070232200),(546,16108044367),(553,1990862),(557,9039733359065974505638),(558,105563586043937),(560,1139547611231699154),(561,138553499271261),(562,131957167333547),(563,100617461899411),(564,139104395591853),(565,9335169527061702992077),(569,37783212025555599678210098),(573,8634085150470546735193),(576,136903762043084),(578,1121523315976560841),(579,119311441690777),(580,1121530462063755417),(581,75264635376617605148655798),(582,69521499588938100039286937),(584,37783211921946417352228890),(585,15237447501882203758617),(590,1117015867454570648),(591,869297544030847121),(596,1058470169796796589),(597,599227662153720533316729569302),(598,1139539913039290541),(600,121510397894811),(601,9335137971623983227054),(603,1094498968627798197),(604,9335174030111171772494),(615,1794126),(617,1843313),(618,13872496542762007986201),(621,66196547657538609962229900),(623,121510733349021),(625,73450914353572713774268550),(626,596758433233301089616807780384),(627,139103322218696),(628,29319808829428677921341469),(629,7121285482350973812889),(634,1116992773347090489),(635,932341891634348167),(645,12987070831177367224400),(649,927844889882132655),(651,76473745411448850015985837),(653,76473450479738995382894798),(656,1843374),(657,1094480824873951402),(672,128106460790951),(676,72846304045474638944657577),(689,1085481323140030609),(690,5132066197314019215469570044534936),(692,614088687900872197106937569428),(697,1032479775976032704315389599826),(698,7708172341677700124820318760296474),(703,71637525718743957326094478),(706,5132066197314535751313687005462698),(707,1094503917571096749),(709,1085496717980688557),(712,76473745663670222505738424),(714,931007081019835655304376189044),(718,1116998270905163831),(721,15436726319),(723,626471413319597515073155195061),(724,1085495066498539680),(725,115461405974642),(727,9335146978822566682758),(732,15705358542),(734,1139543762806513837),(738,1121496923670519943),(739,1121523315976298665),(741,36574175444400737622622240),(742,36574286205931623916429337),(750,139104127639758),(755,75264524574524632911257745),(757,61479310120983581885907971940762877992),(758,916113412467674390415538610231),(762,75264524664621368161738921),(763,133605830926517),(764,76473561196225635710099634),(765,8486322025807343861928),(768,15705161775),(769,37481017459623294560436276),(770,9335174031210683621558),(780,1094503917571219660),(781,8671010146774538379437),(782,9335137998015416565948),(784,69823804974949733793915014),(793,1966127),(800,128656686448704),(805,52896887902249042893193350),(807,117659959230487),(812,213856219643910),(813,13651153631026661179442),(814,136349642924089),(815,213310893555784),(816,824254950418817166),(817,9298275989428407902297),(818,3449143),(819,12654984380961251581974),(820,3547451),(821,13688047119174080364604),(822,3285257),(823,1121523314097250473),(826,3449113),(827,3547417),(828,9150512907648506642489),(829,824254950418858126),(830,1040455770481967273),(831,1085497268072161446),(832,1058442681200550027),(833,7637740267719808303162),(834,1990871),(835,127004733939783),(836,7969808679346279465096),(837,1058448728581857422),(838,309521584070549424160954171448),(839,3039543),(840,309520072249192106574746091552),(842,3547447),(843,3383611),(844,1139545409590984885),(847,5111761497232619485836955431338016),(848,76171514199764861837574320),(849,9150670541882943471783),(854,3547457),(855,309521583664748076135027572765),(856,616567590700050082070049243310),(857,3318087),(858,1085481872895901865),(859,100617193595030),(860,1990896),(861,96768768655499),(862,134702859387048),(863,1085496716772614289),(864,9335174024610325127337),(865,1715924790516842576),(866,3383639),(868,284755528881373903497283764246),(869,3514711),(871,3383643),(872,34760011924706101771714630),(873,129206643695786),(874,3514715),(875,85772108308513),(876,1139547611231617193),(880,3514721),(881,73752592536779443454320793),(883,103915929821352),(884,11585118278274758623261),(886,932341891634372743),(887,8043627195683594010775),(888,3416435),(889,3449203),(892,139102986346675),(893,9187564043223831052456),(894,11806208973589243494429),(896,932341891634380939),(897,36574286124867380446691360),(898,132505983885488),(899,36574286084320138514333728),(901,1121524965713928361),(903,3416445),(904,71032878224385271357874344),(905,8043627195683057139855),(908,3383667),(909,42041297796418856933272514776873041942),(911,1139547609419391129),(912,9150404794861318774800),(914,792349332072929274772731658272),(915,70126220951324129169359015),(916,9335174031210683383981),(917,1121529913448865973),(918,36574286124867380379582496),(919,102816619585650),(920,8633923006042299809964),(921,8043645193034236928064),(922,623994626214580122773309718695),(925,73148682903179255057121453),(929,136353803935833),(930,113259563843727),(936,65288156192370657376477319),(940,1966254),(941,105565331071033),(942,16980484143),(946,65289853400915678606860424),(947,16980484270),(949,554655170503718310191405924384),(965,12765664863547799822362),(966,128657894260832),(967,136904835448911),(968,16108044462),(969,1135030266030686301),(970,9150449853955188408377),(972,614047579331267029575745798176),(978,6899906536868456636566),(981,1139544860908806312),(982,7896044216647773003834),(990,1499200),(998,344407132494865704509242874857610508697746),(1002,105561505374267),(1003,16108011726),(1004,1008912431014191137),(1007,4908897787115656909824773274877974),(1008,1139543212648169648),(1011,123157584478241),(1012,67707963330606158870315041),(1017,136905372475516),(1023,73147907734551409925177366),(1027,963868736749756550),(1031,136352328237113),(1032,138554170458236),(1039,15704973479),(1040,14832836817),(1041,16108011694),(1042,72845418363038630533013646),(1043,136349643186265),(1044,3449209),(1045,3088705),(1046,596758433233301089616807788576),(1047,1121515066753458342),(1048,1687726),(1049,15772475506),(1050,36574286124865180886564896),(1051,95665095450673),(1052,3088695),(1053,131951059804241),(1054,106389051186294267465375761),(1055,1117024664621293736),(1056,76171514199765411257778348),(1057,1058448728514674830),(1058,1139547611231649965),(1059,100615582834826),(1060,129204092354606),(1061,16108044518),(1062,1094477525801844870),(1063,11437526296992653131814),(1064,34760233285634986286137366),(1065,4219246330294658346999938901188744),(1066,96718677800160054364004384),(1067,1085496714558021771),(1068,96218610016391),(1069,139104596893867),(1070,4685689757393953241241532473016346),(1071,64986551913254707258335368),(1072,1139543212648366288),(1073,596758131813980357348623253679),(1074,9187564043225575915673),(1075,1139543212648317130),(1076,106115288629401),(1077,3121505),(1078,128104850071694),(1079,2892097),(1080,1445708812874547232),(1081,1085473625417785504),(1082,1121529912375025817),(1083,102814874558598),(1084,29319845736440270149992480),(1085,2842939),(1086,37783396492986989851140125),(1087,1085470876840091821),(1088,8670902062582974505095),(1089,1040432131049119914),(1090,76473450479741741410156716),(1091,9298280541963685331113),(1092,1121520015226929305),(1093,3449175),(1094,309521584070549423609117614102),(1096,58337164838542107946893451),(1097,64987289796530653948436616),(1098,9334921792243121725585),(1099,1040432131183337622),(1100,139103053766856),(1101,136345952133207),(1102,2892119),(1103,9187573042176412975271),(1104,1121530459983323305),(1105,9150593972441799458873),(1106,869293696008708264),(1107,1687665),(1108,1966286),(1109,846779546028261515),(1110,139104127402031),(1111,130874890785207119855747089),(1112,106114953126063),(1113,532375878345234023470672797841),(1114,1139516821147631770),(1115,1966159),(1116,1139543211641364653),(1117,1058448728581857446),(1118,1062978718233223343),(1119,1085473625686343855),(1120,8966176068551893704873),(1121,1094504467595583658),(1122,123157584412705),(1123,34760011924706101771681818),(1124,15705358510),(1126,1085494517078286505),(1127,128657223434409),(1128,1085473624679514269),(1129,1139543209829310624),(1130,1966314),(1131,1044962120432017583),(1132,1040432130981970062),(1133,1687655),(1134,1884366),(1135,1917007),(1136,1917134),(1137,1135009371148263485),(1138,16712016078),(1139,132506990543017),(1140,8523413693231168536719),(1141,37222278560237887437003879249375002760),(1142,9150670557827942449320),(1143,79171347423311),(1144,70730536107033769406750889),(1145,70730536138562265601663145),(1146,83569393999959),(1147,132505715417264),(1148,129206173802669),(1149,1080987070167130256),(1150,1116994424628682904),(1153,8929070911221921120426),(1154,287236849089221411937397956634),(1155,1040455772629557383),(1156,73753441096003036688851100),(1157,9298244509318241452204),(1158,623996742093032377854448730280),(1159,1116998273120780461),(1160,9298244509318174482601),(1161,37783211921949166198521888),(1162,932325396946477190),(1163,113809252556943),(1164,102816753819802),(1165,98967926169768),(1166,101716906614955),(1167,74960522106096258303393944),(1168,9187564043226247004313),(1169,138555109056627),(1170,64987511238522682488291475),(1171,455612715245090992391564951686),(1172,9150639008432972570679),(1173,4464580488031405129753),(1174,8633913992245169733770),(1175,117657945514073),(1176,623980117333645621126086623388),(1177,6863008486290155315225),(1178,132505379938511),(1179,1139544311152943261),(1180,72846488503903778604712080),(1181,68460353465172287774693975991874232352),(1182,15705161902),(1183,1008912431550955553),(1184,1139543212648317098),(1186,849303339624973870246088081440),(1187,34758831188952601950732314),(1188,1139544862318485724),(1190,123158255870139),(1192,134702188167317),(1193,139104060407989),(1194,103915594293390),(1195,1020135437826175645975857856537),(1197,11585073225236054728730),(1198,1085497268072218825),(1199,56826192049474558835769484),(1200,7121271971551621914777),(1201,581901641567992283501677453446),(1203,1139544860908855483),(1204,1058470170803470504),(1205,1085494518957596873),(1206,7084252354570109820987),(1207,56826413324833400558870668),(1208,8855301946026721869968),(1209,9150670557827942711496),(1211,9187455941986816770182),(1212,1116998273120706712),(1213,9298280542513307254996),(1214,1121515067424448672),(1215,106115020226720),(1216,132506252378321),(1217,1094477526070509718),(1218,1400728891425480726),(1219,869297544030929050),(1220,65894353303308476169429145),(1221,139104060383445),(1222,130302598029450),(1223,29319845722916825407553568),(1224,1794144),(1226,136905573990569),(1227,1135043461982658740),(1228,1094498968359362743),(1230,127007620407462),(1232,139104933027954),(1234,123159127523375),(1236,1121528813870252208),(1237,1544788004408262688),(1238,29319698144468883111936022),(1239,111834013960417611940257874),(1242,134702725243050),(1243,12765709902292852490266),(1244,29319845736440270149648410),(1245,35063091961364546388115530),(1246,131956831944768),(1247,9187564045424129376432),(1248,136902151184556),(1249,9335169527061702738093),(1250,824258249356419210),(1252,869297543762387097),(1253,1099011915513651410),(1254,284752808613717738307371589657),(1255,9187577559523492823249),(1256,123154966519841),(1257,128654740152465),(1258,1135044011537080521),(1259,1058459725509836934),(1260,1139543208688459933),(1261,76473745650166570851860680),(1262,1103511113872875695),(1263,8486331036855090659496),(1264,136901614297260),(1265,1121523315976634537),(1266,138554573111420),(1267,1121531011081502901),(1268,8560329705974331457736),(1269,70729798237272470224715911),(1270,9335174031210683580598),(1271,1121530463808970968),(1272,9335174003719268589713),(1273,1085495068377948360),(1274,1121529911972389045),(1275,900812294585450633),(1276,36574286156395326617550880),(1277,1085496716571312273),(1280,1139544312226996437),(1281,1008902535140999201),(1282,1121528812326477993),(1283,132506990280809),(1284,75264524655620766110957768),(1285,65288783476248604570755208),(1286,98416425255046),(1288,1121528814205984976),(1289,101167352135815),(1290,1085468677548400809),(1293,9187573055923462799573),(1294,1008923428546789520),(1295,9003105606939157643476),(1297,596758433233301074223644999712),(1299,874059421176295198406792937531),(1300,1139540462862344379),(1304,9298240006267967611082),(1305,12618009843415447429145),(1306,792729753094414482),(1308,13651113095330674655303),(1309,106115557032093),(1310,1085473625619144864),(1311,9335174027361318961352),(1312,75264524642109967228846280),(1313,1139543212648267957),(1314,29319808829438023770046493),(1316,29319845722916825407553565),(1317,139103053611165),(1318,76473450484245341574242449),(1319,132503232192657),(1321,11806353092076122865689),(1322,1085473625686147217),(1323,1121528813870317752),(1324,132506990485680),(1325,76171477315286115515269330),(1328,1139544311555645621),(1329,1085473625417654417),(1331,1008925627905581208),(1332,37783211944481459865616416),(1334,1139547609419415666),(1337,102816485294234),(1338,111611974123661),(1339,869297544567718041),(1340,1139543212648243404),(1341,846779546028187787),(1343,118207768879242),(1344,123158188392481),(1346,9298244509318174605513),(1347,626470808782878213465190285513),(1348,1094477526137757862),(1350,7651278950),(1351,85771571437601),(1353,37782916796576829731733536),(1354,37782916796570231252451357),(1355,1139543211641249949),(1356,9187460452737296728210),(1357,8929061901822569136274),(1358,1008912431953936544),(1359,1085496717980852429),(1360,1040432681274704047),(1361,75264524642109967430238414),(1362,136903761952921),(1363,1121502421899804825),(1364,76171514204273961841959128),(1366,9187564045425740357849),(1367,1139539913106604205),(1370,1121523865061171353),(1371,11806479192865622130720),(1372,11806479192865622065184),(1374,1139547609687875765),(1376,842273746773524627),(1377,1121529912375042229),(1378,106115020071065),(1379,1139539913106366621),(1384,9187577545776241746090),(1385,7084346957107501006992),(1387,309514329630174497402702397472),(1388,842273747646120104),(1390,616564265157791339876579729574),(1394,5050916748228279694518374927654944),(1395,139104597278893),(1396,1121530462130856089),(1397,1094478076094898330),(1398,1121529911972421813),(1400,1139544862318100653),(1401,869297544769167533),(1402,76473745663680668939722921),(1403,106114214731921),(1404,1139544861982793937),(1405,1008912431953936560),(1406,9335174029561080512725),(1407,1121528814205788361),(1408,1139514622124327080),(1410,136349643120727),(1411,1085463728873414795),(1412,67706967170390784600113296),(1413,14020088512500852293692),(1414,139101174472872),(1415,1008927827197239452),(1416,1121529913046376658),(1417,1085495067505270953),(1418,1085481872359006368),(1419,1094477525197996179),(1420,1044962121035997319),(1421,134702590951592),(1422,8892389088408227872910),(1424,1121523315305160857),(1425,1121530463137489065),(1426,5132063722038993922395282962063532),(1427,8486484144393913065499),(1428,12618090910408166268950),(1429,12618090910408166268998),(1430,309521584070535900715876286496),(1432,1121502422705209504),(1433,1139547609419415733),(1434,1139547609687883957),(1435,1121530463808782505),(1436,9335174031760506552529),(1439,1139544312226742453),(1441,139104932995265),(1442,1121529364297031849),(1443,76473745654662473696542925),(1444,106115557187752),(1447,139104932995217),(1450,76473413397078220452782240),(1451,119857237680263),(1453,1062978718233125003),(1455,4612122915974116933661),(1456,1058448728716075162),(1457,309514329630138468605683433504),(1459,14020088505352482938909),(1460,4464548965583463874585),(1461,851283145454321821),(1462,103916399558813),(1465,133605831155925),(1466,1040428282691068039),(1467,1058449279075868826),(1468,72846451542859436610936974),(1470,1085463729074946190),(1471,981904030141407378),(1472,69520134529876093897367686),(1474,1044962122311000233),(1475,1585388571379564576),(1478,138548934877277),(1479,73146875099735434166681735),(1480,1094478076094660755),(1483,8117414157133615882380),(1484,8597218666330316988586),(1485,1049437680969285774),(1486,74960522106096258035064984),(1488,1040428282691272873),(1489,103366643761299),(1490,1085497266528559277),(1491,544755278406032920444406988938),(1492,10403111055),(1493,6936818045461967732890),(1494,131955220553809),(1496,1103514961828012178),(1497,571996609764109550677930729494),(1498,9150670557827942441133),(1500,1040432681274695830),(1501,1085495065290580110),(1503,11806208973588706598929),(1504,1040450824424702118),(1505,16107815086),(1506,126458871267424),(1507,1121523862913589427),(1508,7708093146764150929878369727389722),(1509,11437499272096421175334),(1510,9335169527061367193779),(1511,138553901826172),(1514,1121528813870399654),(1515,846779546028318867),(1516,139101979648157),(1518,846779545692487814),(1519,119859250946183),(1520,138553095626845),(1521,846779546095444138),(1522,12987070831177165439005),(1524,846779546095444141),(1525,6936818043812968784040),(1526,8965964399368870363290),(1527,9335169527061367193780),(1528,134155586650226),(1529,1917102),(1531,130305752514731),(1532,102816283992218),(1533,133606770761902),(1534,8523413693231168536710),(1535,1094503917571063974),(1536,1094503917638443174),(1537,102816753819818),(1538,101716571013289),(1540,995415378779332754),(1541,6862977020473640075402),(1542,9335169526511208620205),(1543,1139539913509134509),(1544,1139539913509036205),(1545,1121496924341788841),(1546,1085495068646342832),(1547,1139543212648366256),(1549,123155772473377),(1550,1121530463204679852),(1551,73146948904731627220058258),(1552,1139547611231781052),(1555,9335151511563211866284),(1556,626471413208682846405227020459),(1557,981899631557959818),(1558,71032730812578761746538634),(1559,1058470170803527855),(1560,842274846889312426),(1561,8892389095555858817184),(1562,1058448729185837225),(1563,1121502421899878560),(1564,74962293209700666021634215),(1567,604188189569231917139658973359),(1568,1761376),(1569,1966183),(1570,1040445325188653191),(1571,1040455770549117063),(1574,96217066512527),(1575,96768768532615),(1576,130304208887976),(1577,623997044361407791257462661287),(1579,7637875395503328444557),(1580,132503232192687),(1581,1139540462124204220),(1584,1884334),(1585,9298194897145512566875),(1586,869291496649851040),(1587,1085496717980590253),(1588,9187577558973266985127),(1591,1067480117562171565),(1592,8633913992795529773222),(1593,1053944579802652841),(1594,65289410557456870878118033),(1595,1139516821147680944),(1596,9298244509318174744777),(1597,1121528814205984944),(1598,1425487),(1599,1139547610761617589),(1602,65288783476248604570755222),(1603,1917158),(1604,96722736381154319414001696),(1605,9335174003719671251113),(1606,601707171445247327774319198361),(1608,737358),(1609,1425515),(1610,128658297012282),(1611,1966295),(1614,136903225057464),(1617,96768768565387),(1618,9150666051479267508390),(1619,1695834),(1621,136904768463029),(1622,932341339932188806),(1624,12618554794363924963398),(1625,128658297274458),(1626,824254950485975175),(1627,9298240006267967209642),(1628,846824135148410040490903928854),(1629,9298276030114096889970),(1630,1058449279075877039),(1631,981870491076845706),(1632,1058442681200779430),(1633,8892272009660383592600),(1635,62871780364736984255660168),(1636,1022612225890252600466699935773),(1637,8929061902373466005673),(1638,869298094524981421),(1639,869295894897729693),(1640,968375087236792473),(1641,8892389116999019921579),(1643,113643491624268673533354039),(1644,131956831895610),(1645,1139543212648005808),(1646,869298094524981393),(1647,9298249016208954138736),(1649,1121502422705234089),(1650,8043694750228364476572),(1651,1121531011685253288),(1652,102816485367922),(1654,133605830647955),(1655,810742501195522185),(1657,134154512908402),(1659,1085497266461581488),(1660,1966310),(1661,1085463728873414798),(1662,869290946692645017),(1664,846779546565165170),(1665,75264598474125007253766312),(1666,1094477526137757831),(1667,6899911046515666509959),(1670,102816283967549),(1671,1040455772025577647),(1672,9150566911255912357917),(1673,842270998598623371),(1674,842269349196906635),(1675,15503081578),(1677,75263602093209058765250726),(1678,139100906021032),(1681,8389369885),(1682,1040432681274720431),(1684,1843278),(1686,119857236893723),(1687,9298280542513306992820),(1688,1884273),(1689,11437499272096421175318),(1690,15705358383),(1691,1085468127255666827),(1692,75264524642109965081100456),(1693,1139547611231748280),(1696,544755279439118145865691332752),(1697,1139544861982597307),(1698,69519950035413760782459014),(1699,96768767647783),(1700,85768014356507),(1702,105563317608481),(1703,1085495067438088337),(1704,133605495578802),(1705,102262970523709),(1707,284755528844466903997535723542),(1708,626472924439766858985140256943),(1709,1121523315305357481),(1711,8744693534779314937998),(1713,11806461196059701379097),(1714,56825306493165181198278796),(1715,4543804502870635766708869174296720),(1718,98967926202513),(1722,1040455772629491847),(1723,846779546430816403),(1724,74962256293718159898493070),(1725,1040455773166362759),(1726,132505983983792),(1727,309521584070576447957808676896),(1728,11437819058456290058262),(1729,70729798237268071574225031),(1730,1121530463808970936),(1731,1121530462734844057),(1732,9187573052624927580329),(1734,869297544165040273),(1736,1085496717511073962),(1737,8966135553199758000274),(1739,1121529912375124149),(1740,1085495067035623600),(1741,1085473625216540847),(1742,9335137998015349260457),(1743,1116998272919207993),(1744,8523413689380864647334),(1745,8560329705974331482318),(1746,12765583798204147130397),(1747,1085473624947925145),(1748,1121523864255791257),(1750,1139543212648267893),(1751,1139547611231649980),(1753,1062978718233125037),(1754,1121502422705283232),(1755,14020088509750865256508),(1756,15237573608169932406810),(1757,129206173704365),(1758,941366133386502310),(1759,139104060121269),(1760,1139543212715114672),(1761,128105521250476),(1762,1139544862318485597),(1763,1085497268072161425),(1764,1085495067035435153),(1765,1085494517279613073),(1766,103916131229862),(1769,9187347838004714799261),(1770,65288746582760457151651976),(1771,15975443353523980730400),(1772,136355147006072),(1774,9298276025712023183453),(1776,1121528811319795872),(1777,128657491869786),(1778,1085496717645291693),(1781,1121502421832769696),(1782,106114617417881),(1783,15436726446),(1784,123158188490785),(1785,1085463728604979342),(1787,1139543212648112304),(1788,131956026753114),(1789,123158188458017),(1792,869298093920854161),(1793,72846045642424522569351201),(1794,8965964399369407144070),(1795,96720965439677298989531168),(1796,85771571175457),(1798,1139540460513362088),(1799,9298276038911934242894),(1802,75264561580639609889235120),(1803,11621863147636018077725),(1805,599232802376341099175820443793),(1807,132503030833198),(1808,8929061901823307538601),(1810,117657945956491),(1811,1139543210836074669),(1812,1085497266461343889),(1813,1121528813870252205),(1814,9187564045425672847533),(1815,127248039242166956353658935),(1817,4482848325663525781442146834940040),(1819,1139539912234213546),(1821,932354536085250214),(1823,932341341542989970),(1825,6899911046515867697290),(1826,113643639274792352479641625),(1829,1121528812057993369),(1831,139104395559032),(1832,8929070911222122463402),(1833,103371053603253043096903750),(1834,981897982156300435),(1835,62870636662092568835793031),(1836,12987070831177367224352),(1837,65287897906425678936473735),(1838,106115422871725),(1839,869298094256513184),(1840,8265118743802991411374),(1841,9187564043223696793773),(1842,106114550341785),(1843,1040445325121503367),(1844,596757225156504630374375481510),(1845,9335169527061367193785),(1846,8486524694388450672815),(1847,284755528844462396549617623062),(1848,9335169526511208628397),(1849,1085494515534741673),(1851,1080992019110371496),(1852,1058470171138973835),(1854,1139543212648169641),(1855,1058448728514699406),(1857,62871263855890825760309384),(1861,1053968768521593001),(1864,131956428505135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156440c8cdf13f1 0xbec56c8bcd0fbe 0x16dc1558a1304b2 0xfb41f781f7018e) (w 0x14040ec857d0b02 0x2c642a8876d118a 0x41bd89070a4e 0xdfc5ff84fd1102)) (q (w 0x1062155c0f1034a 0xe6436985890ba2 0x324217dc4fd07ba 0x25e450982590ffe) (w 0xfc2ac85df049e 0x41bd876d0c66 0xacc4bc81f68c67 0x15ec31941f7807e))) (q (q (w 0x6c15582fb07da 0x41ea81f7018e 0x2ffc58c84fd1102 0x149c07881a506fe) (w 0x1db458c83e7120e 0x1db411480f11102 0x1fc2078c0f11102 0x205c3a687e51cde)) (q (w 0xabc12c85b70fbe 0x1f9c1bd81c702b6 0xfbc2028403107e 0xfec58c876d0a02) (w 0x71406389070a4e 0x31841bf8063034a 0x300c157415b81e2 0xaa435f818d15b2)))) (q (q (q (w 0x94c2c085b70f02 0xdfc483815b07da 0x18c3b68c61034a 0xd8c2b5415b81e2) (w 0x71458c884a838b 0x67c03786611be6 0x1404078806302b6 0x59c4a8863880df)) (q (w 0x39820adc10b0212 0x56c24a8497091e 0x1472180f1005a 0x1bc16b80d70562) (w 0xee45ec8ce482b7 0x314c607832b010a 0x141ff812907da 0x21600b852f00c6))) (q (q (w 0x716629861318d1 0x293c0bfc4fd02fd 0x18c04281c5080a 0x946838263002e) (w 0xfc682837713be 0x1bc0cc80f10a02 0x641f6401782b6 0x293c1b383b902fe)) (q (w 0x208c20281290b16 0x1401f82710a5e 0x3c40ad80630a02 0x66400b82cb031a) (w 0x804182401980de 0x208c1228e2903f2 0x5c165818d0032 0x5e078806f0332))))) (q (q (q (q (w 0x1bc00b83e71631 0xb2c6b640178eda 0x5c0cf821d06ee 0x5e078806300de) (w 0x1400b8c0b0319 0x1dea00cc069033e 0x18e3c988e3131e 0x18c3be85b30689)) (q (w 0x29d462b805880df 0xcfc5ef806f0156 0x9469d81830a02 0x8e471086611632) (w 0xfc00c81c3037e 0x5c60580070f7a 0x67c10e8221000a 0xaba00cc7e700d2))) (q (q (w 0x67c00c82cb178e 0x1fc03d814680df 0x20bc4838e76810b 0x95c04283ed0b02) (w 0x1a410e80f5007e 0xa3c0128dcd0312 0x960cf82cb055e 0x946f980ff1acd)) (q (w 0xa446e68c0b007e 0x14045ef82af051e 0xb2c034819f125a 0x9600b80050032) (w 0x9403188f50ef5 0x8843bb87bd00de 0x5c28087e7043a 0xa443e68069033e)))) (q (q (q (w 0x6416582af04ce 0x67c2e2819f000e 0x962aa8b188033 0x9428180190eb1) (w 0x1c5c7402589fa 0x1db4012822880c7 0x6628184fd0032 0x27aa012c4410875)) (q (w 0x27c1db406f800a 0x9c44cc8d930146 0x2ae1d88b5a810b 0x3c600280671701) (w 0x1532094c18912e1 0x35c031415b8742 0x5fe2548cb681af 0x60e2e485cf1525))) (q (q (w 0x18ea0ccc86f156d 0x1fe20e2c5611626 0x99c6c941cf839e 0xde4291852e83ef) (w 0x77c345823d1162 0x7d418b8b988453 0x74473185fa84a7 0x5a43894257830e)) (q (w 0xc7c5be825711fa 0x242c0e88a3d15e6 0xb640c64257807e 0x253445f42719692) (w 0x2df2138c271038e 0x5a40e8831f0e26 0x95c13884a109d6 0xb3a138c63f0942)))))) (q (q (q (q (q (w 0x140c3bb428f88fe 0xa3c3a785ff0e5a 0xa3c39c42918986 0x22fc15b877b0f0a) (w 0x95c2a8817d0642 0x18fc0a982710942 0x22fc0e889c084e3 0x221c2aa8b490bf6)) (q (w 0x128412b803f04e2 0x28f46e142718c7e 0x2ba155c35b12fe 0x1cdc35782910b76) (w 0x1dec3c2828f0e96 0x27040c682971212 0x5cc6c681530aa2 0x71c15582b704e2))) (q (q (w 0x2be31f84a104ae 0x74447e85551731 0x9c40b9803f015e 0x18fc25082570556) (w 0x21b403285b8815f 0x2bc45f8b491222 0x18fc12b82ab04e2 0x6f435d40af8942)) (q (w 0x2e640fa81e9121a 0x15c433482f684af 0x143c54a86e50efe 0x1dc46a4877b04e3) (w 0x1e4c2ef83ef0eaa 0xc342508ccf0402 0x2bc45f835b02a6 0x9c43b1428f8c7e)))) (q (q (q (w 0x1b3c38782f70aea 0x1b9436d86dd0cd2 0xc346a4877b0a1e 0x1dc4250863f0f26) (w 0x26dc2bc877e84e3 0x1dc46a4877b05ee 0x1c5c38686690d9e 0xfbc2ef858f0c92)) (q (w 0xd6c0a9830d04e2 0xa3c0c6832f0f26 0x2bc09b82571222 0x128431f88bf007e) (w 0x7a40028d4484af 0x221c2aa82530bf6 0x18fc45f813704ae 0x16e209bc0af007e))) (q (q (w 0x12ac3bd42578aaa 0x95c281864f011e 0x14b431782e3015e 0x94c16d8e5f02a6) (w 0x2e640fc85df07de 0x4dc4e0803f0aaa 0x5fe0ef817e826f 0x397a129c47717c9)) (q (w 0x2a5c0c642719b6a 0xa4623f85ca851f 0x30bc481821116a9 0x39a2108c03f03be) (w 0xb3e2ac81970472 0x210a057c23d015d 0xa9a17dc0210036 0xb746d4431f8582))))) (q (q (q (q (w 0x300c4da8636867f 0x11f409f436383be 0x61c0de8c70827f 0x39cc2ac8cd286f3) (w 0x225a1d8c2390a92 0x5a467e43e78516 0x10ee521818c87f7 0x1aec0d0850301cd)) (q (w 0x151223fcc450012 0xf8e4d4855507c6 0x12ae0e181b70a99 0x17822b8c1150ead) (w 0x6841bb457986f2 0x2f2c6a382f286ef 0x162e12d86950cd2 0x197a2e2cbff0f05))) (q (q (w 0x1d1a2e7c4bf0982 0xdc46e940838106 0x4f40be40f381e6 0x18ce5928c2686e3) (w 0x16e201ac035198d 0x305449a838f119a 0x183417581c70bc2 0xfc34285f9052e)) (q (w 0xc041aa8e5d1382 0x23541918cbd17c6 0xdba1c7c323197a 0x1a4c36584590a9a) (w 0x1e143b7847d054a 0x71c27b801f0e72 0x22d45f68259109a 0x77415b8215071e)))) (q (q (q (w 0x39744e0877717c6 0xfc327832306aa 0x183c2fc401f8d0a 0x17c0dc8301031a) (w 0x17c00f821c80bf 0xd5472e8be30d0a 0x17cc4b3401f8646 0x21a400f405f8962)) (q (w 0x7e19183551cba 0x634291860f1851 0x7c11e8235045e 0xc8c108401f8646) (w 0x13f458784188423 0x84c2a1850107da 0x22a429781df1c7e 0x4f45d182110af6))) (q (q (w 0x309c2cc8b7703be 0x7c1918d4312ce 0x8d40c68b550476 0x32944254211847a) (w 0x26d430a8531041e 0x8d40c6821113ba 0x1782108c01f047a 0x84e0e381b91b7a)) (q (w 0x5f45ab8cc30069 0x4ec09e8b0f131a 0x1404109818d1232 0xc8c1aa886906b2) (w 0x77c31981dd1cd6 0xd5401f8d591ca2 0x13f4191801f0422 0x4ec2578504806b))))))) (q (q (q (q (q (q (w 0x307a09dc0791232 0x14140be8745024a 0x6e42f0821d00ee 0x1e409d818d038e) (w 0x21a40ef8633006a 0xd541ac8d591ca2 0x7c191803f0422 0xd40e883f6806b)) (q (w 0x1e4200fc03f003e 0xfdc0ec801f0b7a 0x181c5ce4035807e 0xc8c01f885b03e6) (w 0xd6428b891e80ef 0x62c191803f06ae 0x36bc1288b9c824b 0x61c191803f1452))) (q (q (w 0x1e400f80008277 0x9041b8813a83b3 0x1e400f8c770022 0x76403b8987024a) (w 0x7c5fd4125806a 0xbac5a1805f08c2 0x4944c381870316 0xd40ec8077060a)) (q (w 0x22a201ac03f0646 0x15f42c2405f8a02 0x3084613860513da 0xd4191803f0c0e) (w 0x12ac41140779686 0x18ec28f849b0722 0x6fc224801f1686 0xd40c68c8b0386)))) (q (q (q (w 0x1dc01f89031cbe 0x2282092c6150646 0x4940c68c8b037e 0x5e407f413b806a) (w 0xa2c63b835704a2 0x350c00f813b0312 0x4ee5a18323024a 0x30622580950181)) (q (w 0x5f20ecc2db053d 0x70c123863d0a3e 0x7640c68c8b037e 0xc14138813d0182) (w 0xc8c092813b060e 0x2d0c41140c1806a 0x7c398857d0a8e 0x1dc01f89031452))) (q (q (w 0x322c0db81c30646 0xd40608abd031a 0x53c03c817c824b 0x25c0f3859900b2) (w 0x4945d883010012 0x240c72f8c8b048e 0x259c5148abd031a 0xc8c01f80770182)) (q (w 0x17e204bc035003e 0x3182060c60f04d6 0x12f40d74125803e 0x11641b5854c8277) (w 0x96415286930d96 0x152a09ecd9d0e62 0x9642f882a5130a 0xadc3988c270c66))))) (q (q (q (q (w 0x30043ae8e6a835f 0x6e40e3813d035e 0xc8c1238355056e 0xcf436d41af8eda) (w 0x14045d688350a22 0x1d541608d570ef2 0x5b439c87850ef6 0x6bc0c680c10f06)) (q (w 0x54c0bc837b0c9e 0x7c04b812504da 0x5b601a803f0eee 0x5b412684b306a9) (w 0xdec32781af031a 0x7c191877702f2 0x49401f8097006a 0x4ec364416d84da))) (q (q (w 0x393c3bd87790b9a 0x1ddc0be804b0e72 0x54c1368035003e 0x1e0c04b837b02da) (w 0x6e409e404b8182 0x9242ac8355056e 0xc8c3bb804b031a 0x4941368035003e)) (q (w 0xfc327809706f6 0x33465c404b80f2 0x7c3ac40c18e8e 0x7c3b3404b8096) (w 0x25c01f891f1b7e 0x12e191804b06ae 0x12c4348e6506ad 0x7e191801f006a)))) (q (q (q (w 0xd63ed85bf1015 0x61c008838111a5 0x12e5a1803f0316 0x2cca04bc7270a8d) (w 0x2c5c3c141258902 0x4f634287828277 0x29cc4da80a3089d 0x38ac68140b98172)) (q (w 0x5e61028df082db 0x2fa42c8800105cd 0x1eac32981fd0b4a 0x1a1403b818d1a3a) (w 0x28143b6407780f2 0xb1c61b818c835f 0x3cc0b041d99162 0x141c0a986d701e7))) (q (q (w 0x37ec283800103bb 0x35320f3c5070002 0x99c6b641dd83ba 0x79c6438d251542) (w 0xfc54081dd05ae 0x1f640c642118a0e 0x2a04547893f1406 0x2a9a109c1e70a0e)) (q (w 0x274c10942158476 0x114643424983ce 0x84c10a82110d72 0x9240a981e703ba) (w 0x40328504808b 0x13f4209813483bb 0xb7430b8d8683cf 0x84e27e85b88423)))))) (q (q (q (q (q (w 0x43400d82d701cd 0x9263a28075020a 0xd9427d85311411 0x94610284fd07b6) (w 0x165c3b68c7b0b45 0x13e4128818d0502 0x13f41ed81410422 0x10042dc42518a32)) (q (w 0x9ae27c84fd0a5e 0x141c181a70a99 0x29042988dbb076a 0x13e427e824f04d6) (w 0x75c27d85d70baa 0x18d4304844d0492 0x175c48d80df156a 0x8441ed814104a2))) (q (q (w 0x13ec27e836506ce 0x30aa06fc5190a3a 0x8144bd40498092 0x75e06f851900f2) (w 0xb7448d85890269 0x105c1e183cd0386 0x37c4c081d70732 0x81430f421189fa)) (q (w 0x1af2094c0790252 0x361c09488891312 0x260427d84f909fa 0x8440eb81c301be) (w 0x5ae4c0816a8253 0x27dc08641d781be 0x81430f829d020e 0x361c64e81d71642)))) (q (q (q (w 0x37c28e851900f2 0x68c660853083af 0x4a40c6878f188e 0x34a40eb82e505ba) (w 0x37c03c851912f6 0x74c1d781348423 0x75409a424989fa 0x634124806b0436)) (q (w 0xf34108878f09fa 0x25ec4c08d29082e 0x146403c84fd13aa 0xb9416e812901be) (w 0x14ac09a412983ae 0x13f43178a1f0423 0x92602784fb09f2 0x13c12482111b45))) (q (q (w 0x37c27e8129031a 0x75c17282dd09f6 0x6aa027c0df02d6 0x104c1a440df8ea2) (w 0x4d2027c04f0253 0x5ae27c84fd0802 0x5ac298846501f5 0x105c1e683c3031a)) (q (w 0x13f44bd81c71302 0x81403c89d50a32 0x5ae70a85b881f7 0x18d44f789cf0bae) (w 0x3ec1ed82050a32 0x165c20041ab89fa 0x13e427e852f0426 0xa0441841d7840a))))) (q (q (q (q (w 0x18bc0eb8da30a62 0x13ec10284f90356 0x6ae27e80fb07b6 0x221c04883b11061) (w 0xf6c0d5818d037e 0x1e427d84fd01f6 0x31ec2cb853081f7 0xf7c0ec41ab9482)) (q (w 0x4d42e188f90eda 0x34a428e84f909fa 0x30ac1ef805283af 0x9040eb835880a7) (w 0x146428e897d031a 0x3ea0ebc0fb0826 0x8c45e141d983ce 0x14820f3c41309fa))) (q (q (w 0x14c4b4852f0c36 0x61c17381d903ce 0x13c28e84f909fa 0x13e0eb80fb040a) (w 0x15341c18b7518f9 0x14e27d84fd0a5e 0x6fc02983410269 0x13c0c681c70372)) (q (w 0x3ec20984091a52 0x13e427e820513aa 0x814135404f80f2 0xa5c1a489ef139e) (w 0x5aa027c519009e 0x18e427e89810c12 0x18ec2eb85d114ae 0x13e1a4804f0a32)))) (q (q (q (w 0x3502029c9810691 0xa541498151079e 0xe6c4fb810681f7 0x5460c48a0b0176) (w 0xa342e68d250edd 0x3ec0a88d410e72 0x21f40c68755017e 0xec41408923083a)) (q (w 0x237447087830eda 0x1de43b884530b86 0x13e43c287870eea 0x147428c851500f2) (w 0xd9c27d8777009e 0x14e27e805307b6 0x30cc11e82ab1215 0x12445e40bf947a))) (q (q (w 0x2e45398a350baa 0x146428a84f909fa 0x6ec3b2404983be 0x2f8c10b87490686) (w 0x63411c83b1180a 0x260405f82810092 0x147428c807909f2 0x1260ef84fb09fa)) (q (w 0x2e60c588f90e75 0x170c2df80490ed9 0x248c2e680499152 0x1e1427e84530f06) (w 0x13e403c8779009e 0x12627e8048817f 0x13ec3bb80bf00a5 0x1dd427e88e10ede)))))))) (q (q (q (q (q (q (q (w 0x22bc47040bf89fa 0x1e0a07dce450e12 0x57c07d815188a6 0x1e1427e87390cba) (w 0x1ddc03c871d0f0e 0x3ee01f877309f6 0x3a427e804911c1 0x14c05f8d2901f6)) (q (w 0x272a024c129009e 0x3302027ca5b0c22 0xb4c50a40538466 0x3ee4618782817f) (w 0x31fc00f85990249 0x1e0a092c2db0532 0x182c3c1412984ce 0x75e308878282d7))) (q (q (w 0x1e0a0ecc60f0f05 0x21343c141e78a56 0x8462f28530840b 0x1e0a118c5f10f05) (w 0x109c3c142418c1a 0x93e21587828493 0x9e2128c5e5086d 0x18243c142678bca)) (q (w 0x9b613a878284d7 0x1e0a138c2730f05 0x17942974273913e 0x9e62f2897a84eb) (w 0x1e0a14ac9830f05 0x286c3c1429993ea 0xa7e5008782853b 0x2752155c5e51551)))) (q (q (q (w 0x287c3c142c78bca 0xc8e56187828603 0x1e0a19ec5e5150d 0x179454d434196e6) (w 0x95612a878286af 0x1e0a1b7cb910f05 0x17944e140e581ca 0xe062f28cde86e3)) (q (w 0x2fba1c7ca890f05 0x34ec3c143998bca 0xed65768782875f 0x1e0a1e1ca610f05) (w 0x36243c143cf8d62 0xf7e35c878287b7 0x1e0a1fbcc8d0f05 0x82c3c1408f811e))) (q (q (w 0x10062fb87828417 0x1e0a204c5870f05 0x17940f244139396 0x105e2b2878283cb) (w 0x11aa20cc5e51995 0x33b43c144278bca 0x10de70287828857 0x1e0a226ca270f05)) (q (w 0x2fb43c144539992 0x11962f28e0e88c3 0x2d12235caf50f05 0x1794710447d8bca) (w 0x12ce2f28e508963 0x1e0a27bc5e51205 0x365c3c140fd81fa 0x145e2f28e1a8a2b))))) (q (q (q (q (w 0x1e0a25bc4b70f05 0x30fc3c145198e56 0x147e57587828a3b 0x1e0a290c5e51a5d) (w 0xedc3c143d187a2 0xbf617e8782876f 0x1e0a1dfc3bf0f05 0x2c443c14395872a)) (q (w 0x14be42287828a57 0x1e0a298c5a70f05 0x1ca43c145478b5e 0xab615687828a97) (w 0x1e0a2b2c9370f05 0x6cc3c144218842 0x161636c87828367 0x1e0a2c3c8c10f05))) (q (q (w 0x148c3c1440f881e 0x7de0fb87828a47 0x18a2c8c6190f05 0x179406b40638bca) (w 0x101e203878281af 0x1e0a271c4e30f05 0x2143c1448b8916 0x49e0938782810b)) (q (w 0x3022d2cd510f05 0x2cfc3c140c18bca 0x5b60b687828b4f 0x1e0a2d7c8750f05) (w 0x5e43c1426584ca 0x1de03b878282f3 0x6aa022c0450f05 0x179405c41ab8bca)))) (q (q (q (w 0x13e02787828173 0x116a2dec7210e45 0x116e0c58189052e 0x2d0c11e86a1117d) (w 0x175668888008ba3 0x36622f2c6631005 0xe4e23683850726 0xbda12bc2570269)) (q (w 0x45426583130aea 0x132e70b86e8822b 0x195c32a859f0d31 0x120624089ee8aeb) (w 0x17c63f584770fe9 0x2caa2f9c8291c89 0x131423b842d113a 0x17e62378cb08bef))) (q (q (w 0x53207cc0f90fdd 0x1e8a0a6cb970262 0x20a302c7a10b62 0x33740be408382c6) (w 0x1e9a0b1c30b05b6 0x127c1ec430b803e 0x21a41cf43d995ee 0x181e434835c893f)) (q (w 0x1e240bf81e70f3d 0x1e8c2db86050b66 0x182e0f3817e8c13 0x15042d683c707d9) (w 0x8742028d4f1c52 0xfcc2de43c780ca 0x11dc39689f90cf2 0x1f04451882c8a83)))))) (q (q (q (q (q (w 0xd42ec85510a82 0x1f6a01ac95d0a02 0x10542ce45418b86 0x15044d281590e5a) (w 0xd449a88210736 0x194c2fe84ff0eee 0x7ec17481590eda 0x296412282430466)) (q (w 0xa7c0c3818b0542 0x135c27084bd0b42 0x7ec73840359132 0xd41de865682b3) (w 0x2ce42f140358b42 0x13740fd8a3f0abe 0xd429789a10586 0x170c0b240358b42))) (q (q (w 0x176411988210eda 0x168444c855f14b2 0xf543168164853f 0x2504174c5b90bb6) (w 0xc5c0fd81f504ea 0x168414f865715ce 0xef41b8429f806a 0xd601a829f0737)) (q (w 0xe6214fc33b06e1 0x37c21ccc18b0656 0x54c46980790676 0x16841228dc0877b) (w 0x1e446983bd1502 0x8cc69c43bd82a6 0x16e220ac18718f6 0x38ac26bc2750a36)))) (q (q (q (w 0xd419d85a10586 0x13760b283d5152e 0xcec2d084d70585 0x30aa26bc16507aa) (w 0x19fc6dd81a7000a 0x105452582330422 0xf5426e84d718f6 0xd40c382a102ca)) (q (w 0x2a5c19d85a10586 0x29e457f85b889af 0x135c4108e2b1496 0x135e2d08a9709de) (w 0x3034464429f853e 0x24d430044dd89ae 0x44c4ec8e1f12ba 0xcec14f840f09ba))) (q (q (w 0x13943e144dd8b42 0x3ec2d189350b82 0x13942e0880a89cb 0x8cc48d876d01f6) (w 0x61c0c584dd19b6 0x17f420784d7077a 0x168419d829f0ca6 0x316c2ef404b8096)) (q (w 0x441758177161e 0x16840c3818b0cae 0xcd446982431686 0x12c01a82a10023) (w 0x107423b8a44853f 0x135e1198c928677 0x17ea0e9c1d30e01 0x1db226ec18703a2))))) (q (q (q (q (w 0x303c1958d3510fe 0x137464a44e58f66 0x17043b6823318ce 0x139613a82a109ca) (w 0xba42ef8af902c9 0x1db41198bb518ce 0xba62d085bf0b82 0x59412b898b1269)) (q (w 0x176c2ef856d0b76 0xafc11085eb1016 0x1bf41a782b90576 0x1a6c34b86f30d4a) (w 0x1d843e1830f12b6 0x7ac31f82e9164e 0xa7c02583bd0b42 0x139412d8275006a))) (q (q (w 0xae62b887be83d7 0x187432b840d161d 0x155450883170422 0x1faa15dc5a1082a) (w 0x1b844ad850f03da 0x7b635286ab0d2e 0xba6313882b0699 0xd402582bb0735)) (q (w 0xba20f5c2a103d6 0x16fc0b242bb857e 0x1132174c52f1afa 0xe6e49a850f0482) (w 0x1da43fa8dd90baa 0x1ccc1cd440d87de 0x103415d87bf0c82 0xa7c02583bd006a)))) (q (q (q (w 0x177c1f785db0aa2 0x39c46e081f501f6 0x1f021cdc1eb0b42 0x15441cd88010576) (w 0xa7c1de85a10bb6 0x168471382c28737 0x152c72a8276882b 0x13cc1ea852d0b4a)) (q (w 0x20841e581650916 0x31ec29789a1082a 0x16840c582a10736 0xbbc0f5804b006a) (w 0x37941198bf284ef 0xd4329844909e6 0x168413b81fb0cae 0x281c15d42778096))) (q (q (w 0x22e432b87b903f6 0x281a1cdc3bd0b42 0x1ee43da82bb09ae 0x324c15d8812889b) (w 0xf2c43f85d90aa2 0xcac329844909e6 0xef401a85a1089a 0x113613b839b0096)) (q (w 0x10f41c4841302b1 0x11346f284f30482 0x7ac02580350736 0x324c3e2415984ee) (w 0x194c22484f31bca 0x1ea4195865710fe 0x12c01a85a102b2 0x1eca0acc277053e))))))) (q (q (q (q (q (q (w 0xc5c19581fb05d2 0x9dc0ac82c30737 0x21c20acc1eb0b42 0x1e542ef834d07de) (w 0x16843d487b10736 0xae213bc1fb0656 0x19a441482f519ae 0x143c37286df081a)) (q (w 0xef414f84bd04ee 0x10f4679825907de 0x216c07d85db0aa2 0x13cc738813d0eee) (w 0x7ec02585df0796 0xd42d0865115e2 0xa840f581590bfa 0xadc53640fb8ef6))) (q (q (w 0x105435288210e4a 0x9dc3f5875f08a6 0xcac2d08651097a 0x1b6c28742b995e2) (w 0x1fb4713845307de 0xc5c15c82e90ec2 0x12f40fd827701f6 0x5642fe865115e2)) (q (w 0xef401a85a10542 0x1e40f5829f0096 0x26044ae809081f7 0x195c329844909ce) (w 0x5662d080fb061a 0x379414f8c931251 0x13cc1e585df0466 0xd40ac86530892)))) (q (q (q (w 0xc34161804b0cae 0x9de0f585a101f6 0x1e34649872d1025 0x9dc25e813d0eee) (w 0x37941e585df0466 0x17f4224815909e6 0xc3432b86530586 0xef402581eb01f6)) (q (w 0x33da01ac5a1006a 0xce459a404b8b3e 0x56649f8a8081f7 0xce42d3833d0b71) (w 0x9de2c988e083d7 0x13b420584e103d6 0xfb20f5ca811496 0x37ca14fc39103ba))) (q (q (w 0x37c15cc00103ba 0x63414f83a31baa 0x242c985a10772 0x2cc276840b09c2) (w 0x158c27780311126 0x38342b440df9496 0x38a42ec8aff048a 0x54c2b180df1b8e)) (q (w 0x13b4540840b1496 0x293206fcdfb0166 0x2a0419c81eb04ee 0x15404540df81be) (w 0x92c35a41eb848a 0xc406f81eb031a 0x2a046fd8a4b0816 0x295206fc4ed02a6))))) (q (q (q (q (w 0x26c24f41eb866e 0x58402c80b3028e 0x37c19b83bd03d6 0x166004815309de) (w 0x102c1b480311d05 0xf2c2ef409b849a 0x33ca06fc24d0b3e 0x7c3b88477030a)) (q (w 0x31c50680d50eee 0x112426c849f0ef2 0x1b5c04d80b7087a 0x16c727877b0eaa) (w 0x37c460d83bd01be 0x54c003800900b2 0xcc46774059897a 0x112c434835d021a))) (q (q (w 0xc4429405b8886 0x16c20583690136 0x37c126877b0dae 0x37c41de81531836) (w 0x16c19b8e0280b7 0x8fc000409b82a6 0xe746e48dfb1502 0x2a0427684ef06d2)) (q (w 0x396c03640b780b6 0x50c0288917189a 0x36fa036c08b0112 0x293c3b68a0b0eba) (w 0xc405b806d047e 0x54c5408dfb0816 0x13b4277836900b2 0x369c303405980b6)))) (q (q (q (w 0x16419b809b077a 0x2f0202cc05b02a6 0x1b5c3bd405b8722 0x395c1a3808680db) (w 0x99a04dc23f0117 0x11942e640b7851a 0x37e2e187cf0fb6 0x50e5e5868f0449)) (q (w 0x368a0c2c66b0bd9 0x155466d89a90422 0x23a40ea821083d7 0x7aa122c21d042e) (w 0x9140c641eb8df6 0x17ba122c2d30342 0x1ab438c834d05e2 0x21e437286db0aee))) (q (q (w 0x107421689b906be 0x77c108424b88ee 0xec4108854884cf 0xa7e1f7809a84ef) (w 0xb0e24c836106d1 0x23a2174c37d0fa1 0x85c10e81df0422 0x26a450e82c285e3)) (q (w 0x2c6c4f742f591ee 0xcde11c823314ae 0x1b2c370850d0181 0xcf66ee88008183) (w 0x35d21a3c2bf0699 0x9ea133ce6704ce 0x9e213dca411546 0x1f2a1aec3650ab6)))))) (q (q (q (q (q (w 0x4d21bec8e312da 0x7fe3008dd903fe 0x2c121c8c9151501 0xe6e00588470032) (w 0x1e1c231831116d1 0x19743b8871b077b 0xe6c00c80170f0a 0x389407087390106)) (q (w 0xfc3b9841b018e 0x302427e877b0eee 0x37c21cdc09f0a02 0x142c0a98a81053e) (w 0xb24157429f9cb2 0x252413e818d103e 0x34dc14f878715ce 0x115c36286db07be))) (q (q (w 0x1ddc01f878508ee 0x211c0338ae90ef6 0x94421f839b0002 0x329c5bf8c090866) (w 0x106c06384fd0a02 0xa4213ec503013e 0x1492148c7850cba 0x1ea20bac40302ea)) (q (w 0x115a14fc37d11c6 0x306a1bec4771356 0x13f447d439b974e 0x171467c440387da) (w 0x8400284030772 0x9f4073801b0046 0x1404219836704a2 0x122c4b94403813e)))) (q (q (q (w 0x6c1f6858117ee 0x103601180210b8a 0xe6a1bec37d0f09 0x14b425b439b82a6) (w 0x175c48d854d082b 0x313c07a8d830472 0x141dc83ed0002 0x10f600d80230042)) (q (w 0x10343b983ef16c5 0x313c07a8221047a 0xbec09887710736 0x1dec3bc87870002) (w 0x100c27e843d1292 0x39c010800501c6 0x9446048b7f04fa 0x10fc220836706ca))) (q (q (w 0xe6e04f85010866 0x360a201c0210571 0x1e62206c005082a 0x59c3c98773053e) (w 0x23c37c810d02a6 0x5e2047c5af0506 0x1ec03f837d0292 0x23c2c083ed07de)) (q (w 0x35b42d7823b0442 0x4c43bd81750002 0x15ac2a6840d05f6 0x216407a8d6d0b5e) (w 0x5d42018001189e 0xd94220843f0736 0x2dfc604843304a2 0x8c00a801b0a02))))) (q (q (q (q (w 0x1ddc07180050042 0x27c20d80c701ce 0x10ca00ac50304fa 0x258203dc3670752) (w 0x234411e83fb10d2 0xb7c439407f82d2 0x2344434408f82d2 0x632047c08f03b6)) (q (w 0x33418f409f825a 0x4b61e8852c81eb 0x1db464985c11519 0x197406b89628263) (w 0xadc31187730eb6 0x235401483a28293 0x193c372867701de 0x1ce4315855111ae))) (q (q (w 0x321c1ba86df1052 0x59e160876e8053 0xdd4014855711ae 0xa639c88d5190e) (w 0x1ce43bb864f1cdd 0x39744a68b3082d3 0x14fc71f417582fa 0x148c5d18275183a)) (q (w 0x1dfc424817f13ba 0x6343c081250b62 0x2bcc4a68ce3117e 0x4963b8820705c6) (w 0x8ec700816317d5 0x229a0b1c94d19c6 0x345c5bb887704ce 0x1e0469885b10efe)))) (q (q (q (w 0x39740ba89c1117e 0x22a20b1c163129a 0xb8c092894d117e 0x22a2092c77102c6) (w 0x1cc4e84163847a 0x1ce0398e0882eb 0x76e25e8abd08c5 0x15645d08cd31709)) (q (w 0x9f65b68cbc84a3 0xa7e26f811f0295 0x8f42e88e2d1381 0x8841868cda863f) (w 0xd9615f8351068e 0xc345258dad0575 0x176c66d8df70aa2 0x9ac1b442bb8b26))) (q (q (w 0x303c33e818c86eb 0x79c30581df0786 0xe6e2cb8db286fb 0xc021d1c2390439) (w 0x21dc1a143a98682 0xf46138800a8787 0x35921fdc42b0255 0x35da01ec047007a)) (q (w 0x65c1d14047864a 0x100e5b584608747 0x10362ae82d50a41 0x2c0220ac13d0a09) (w 0x367466d8c7b0732 0x35f41c943998b26 0x17ec4bf86e68727 0xc7c11e8de106b2))))))))) (q (q (q (q (q (q (q (q (w 0xc7c0484433807e 0x10f60c38710863f 0x2dfc127c24f06d1 0x32ac2d586390abe) (w 0x58221fc16b0526 0x91c6f5876d0632 0x54c1708de106b6 0x57e0af87728633)) (q (w 0xc6618c825d1bf5 0x313c0ee839100d5 0x97400086bb043a 0x70c086810b0126) (w 0x25f4139863b0392 0xb940a98187027a 0xffc044406b8632 0x280c11b802f00ca))) (q (q (w 0x12540008153082a 0x1ae18c806b091e 0xc040e1812d06f1 0x16144d083af091e) (w 0xf7a049c2e5027a 0x38ec337410b8472 0x221c425410d832e 0x42e0858415021a)) (q (w 0xe1c55283c9198d 0x125c247806507fe 0x4049810a821b 0x6246f689308127) (w 0x1a7c3bd410b830e 0xeac1c383ef0216 0x125c552810d1082 0x18ec1d781bb032a)))) (q (q (q (w 0x61c436821d1cfe 0xf6c20a82e500d6 0x1a7a085c0010126 0xf6c67c410d9076) (w 0x42c1f28a050126 0x2792085c001082a 0x1dec4de8cd915ae 0x138c1e18304825b)) (q (w 0x5fc03480670462 0x11bc0968e7f03be 0x70c235863b0c6e 0x42c1108239046a) (w 0x420a809307b6 0x1ac3bc81870312 0x1532049c25d05ca 0x157416a819b15ba))) (q (q (w 0x4b609e816e8217 0x20cc2d181af0fad 0x4b602484fd025a 0xc6c533859119f1) (w 0x5be09e8093025a 0x5bc6ad831b19f1 0xb841238afa82df 0x5f454e417f825a)) (q (w 0x5fc049812d05c2 0x8c404b8cf8832b 0xd5439881c30c6e 0xfc0c381950642) (w 0x25e0b7831b05c2 0x37ac671832102f9 0x24c096817f012e 0x23cc2e3884a812f))))) (q (q (q (q (w 0xc6c3c8831b0312 0xeba04bc16f012e 0x14120b7c4170e16 0x110c4ed8b3707c2) (w 0x299c2a6805b0936 0x6e40e389a10b0a 0x4f4049812d02de 0x4f41a080fc80b7)) (q (w 0x5bc02d852c82df 0x29e41ef405b8b0a 0x4f42c28a6700b6 0x318202dc12d0126) (w 0xf7c2ed857d042e 0x4b453382550b22 0x6e40e3813d0126 0xea20bfc631037e))) (q (q (w 0x394c3bb4195827a 0x14b42a6836b0d8a 0x4f4237809302fe 0x18c40ca81b9038e) (w 0xa1c113881a82ff 0x3bc0768b37071a 0xd4426084bf07de 0x143428880cd14a6)) (q (w 0x6be40187530f96 0x1de40d78e590ef5 0x1ddc096809300d6 0xadc04b805b027a) (w 0x1e7472c87a6835f 0x1a9433986db035e 0x1ac3bc863102fe 0x5fe096846f00b6)))) (q (q (q (w 0x6be425866f0f21 0x163c1cb811107bd 0x17f413586430936 0x15841ef4111827a) (w 0x1b7438781110c6e 0x5fc23784c31cb2 0x1de40358093025a 0x16c3c3812d0ef6)) (q (w 0x5fe02d87868223 0x64157809d12ed 0x42c591819b0366 0x208a085c2d5027a) (w 0x18dc135849b11ee 0x1adc15981bd0326 0x42c16a827101c2 0x6409e809314ce))) (q (q (w 0x66e088812d082a 0x6dc0c988411045 0x61c0cd82af037a 0x44408582d500b6) (w 0x4f4049812d14ce 0x70c60981328217 0x44608582d50c76 0x16c440683db1029)) (q (w 0x4ce2db876d0b66 0x64e0e283cd0be9 0x1cf2099c1331035 0x1ab456b83511266) (w 0x1f120cdce590dca 0x17240cd87c307b6 0x16dc387876d0c86 0x39642d886dd0b66)))))) (q (q (q (q (q (w 0xf6c3fc419b8986 0x1db42d885b30ff6 0x66e0cd8e910367 0x4ca0dec31114d1) (w 0x60c348419b8336 0x11e439f81838622 0x7263bb84c30f5a 0x66c0e485b70365)) (q (w 0x1eda0cdc13d0266 0xd143fe87c7037a 0x4ce09e81330336 0x39640cdc86b0c85) (w 0x6f65e281b38986 0x6f417485bf039d 0x163c4ce8bcf0eee 0x24d42fa83690372))) (q (q (w 0x15840e281930c76 0x9ac2fe813d0266 0x79c4f14133932a 0xa9420f82608373) (w 0xc5406682bd1466 0x6f40dc89bc837b 0x18240d4836b035e 0x1b9436d86950d8a)) (q (w 0x6cc72c8a6903e2 0x26542fe81ad08f2 0x6b6177813d0eee 0x16dc3a4860b0ed9) (w 0x16c43a5874d0b66 0x66a0d6c1ad0e9a 0xfbc2fa81570b1e 0x17f426181ad038a)))) (q (q (q (w 0x4f43bb899504d6 0x16c08581110266 0x1ac049812d012e 0x1db20abc77902fe) (w 0x24d42d68c35134a 0x7140c9863b0bea 0x346a0bfc1870ac2 0x61c61a81df04e6)) (q (w 0x64c2d887fa8327 0x5fc3fe85b70eda 0x9ac088813302ae 0x25c02d810b132a) (w 0x1de40358093025a 0x12fc301405b827a 0xfa4137406b8982 0x30bc254818d1cfe))) (q (q (w 0x1aa049c13d096e 0x18ac076838b0512 0x17942ca850d0a22 0x25e31180e91006) (w 0x104a085c1550df9 0x1fc2027c04f03b2 0x32cc2d9843d0466 0x2bf407e41118fda)) (q (w 0x4b6280815081fb 0x43c4db856f0efd 0x402099c6db0d9e 0x17f43b8851f05a2) (w 0x1924321830d0622 0x1b7438786db0d9e 0x349400a893c82ab 0xd342fe82b70202))))) (q (q (q (q (w 0x147c1db830d0c8e 0x1b94356872f0266 0x20c0aa86dd0e1e 0x40626185070f7a) (w 0x2a8413f82090ed9 0xadc11081b103de 0x1dc41888ab71572 0x130c15081550202)) (q (w 0x1ab428387bd0106 0xd12080c6e50cd2 0xfbc02d816d0b62 0x143c237847b06f6) (w 0x1ef404181010a1a 0x130c28384a1027a 0xe6c1f48b7c8107 0x33ca080c1d50502))) (q (q (w 0x9d4138836904d6 0x67c00588ed14b2 0x4041d684b50342 0xe6c63380530466) (w 0x14e2cb818710ae 0x140420c84b10489 0x62427c800109fe 0x8f45df87728203)) (q (w 0x248c4fc41338442 0x176c49c8551084e 0x1e1a0aac4f90a02 0x5542c78593152a) (w 0x1c743bf81510266 0x428087710eaa 0x144437286ad00be 0x1ddc23b84f91836)))) (q (q (q (w 0x1e142dd899109fe 0x1284648899111de 0x68c3a2800a80bf 0x12b41d982170436) (w 0x2c840c681d50b36 0x140438f87d7088a 0x11bc5c684f90002 0x14041fa85110a1e)) (q (w 0x6320abc4f91836 0xcdc16e816d9c5a 0xcdc0f5417f94ae 0x20120c9c4ff0a02) (w 0x64c0c6827518ce 0x40a0871f080e 0x23bc288414189f2 0x16ec2df814108de))) (q (q (w 0x17c4c884f91836 0x55c25e8b8d099e 0x5064c8805f099e 0x306c0a088ef0a1d) (w 0x506267899109f2 0xbd44d48a1d04f1 0x23940a88133182e 0x13fc28088a911c2)) (q (w 0x1dc446e84f90002 0x504372871d0d5a 0x17e3aa850100be 0x8b411082b701ed) (w 0x1db20a0cbbf0dfa 0x170c45488e10866 0x16fc3be81410ee6 0x11e428886e50d5a))))))) (q (q (q (q (q (q (w 0x1dec3b8873907e6 0x1ddc28087750eaa 0x17c0be8c1b09fe 0x11e4288414189f2) (w 0x324441e873882af 0x306c3bb84a10ef6 0x64e27f84f900be 0x1db42c9813302a9)) (q (w 0x14042e188e102a2 0x13e43bd83f30f0a 0x13441898d7e8267 0x22a4099878682ab) (w 0x1dec280815102aa 0x1d543b8878509f2 0x140437286ad0eea 0x17c0a0837b1836))) (q (q (w 0x1c740c984ff09f2 0x2eb45a787868267 0x29243b941418a02 0x163c0f18221049a) (w 0xc4c36e870f16ce 0x1dc40a084d117ca 0xfc409985010f02 0x1fcc3b941418eaa)) (q (w 0xadc2c7810b152a 0xd3a07bc0f718f6 0x8841268773061e 0x1b9435688dd01ee) (w 0x1ce43b887550a22 0x50409984ff0a02 0x5cc10a40f7916e 0x5061c088188217)))) (q (q (q (w 0x5563eb88330269 0x4f4022816f01f9 0x96415240458a5a 0x5be09e84b681fb) (w 0xfda0c9c18911e1 0x764298419b827a 0x6be431852c835b 0xd5a060c4510181)) (q (w 0x1dac3c241b1834a 0x6f618681b9901e 0xa6416580a516fd 0x236413a41c98646) (w 0x19e0f08e7900ce 0x279a0e7c1a10845 0x2a9416e863906ba 0x6840328df283d7))) (q (q (w 0x741ab825c83df 0x1e1a00dc0070036 0x57c383401d80f2 0x211c6f98b050cba) (w 0x170c2ff81b10eda 0x1dd43c281510622 0x1401f801d0ee6 0x13ec3bb84fd000e)) (q (w 0x1dc40d283490036 0x13f46f7401d8122 0xad4094818c82bf 0x67c605867b00c6) (w 0x6c412e4063800a 0x6c003806302be 0x15343c78d2880c7 0x7403180210046))))) (q (q (q (q (w 0x964428877882bf 0x27844178a1308de 0x24b46058b9b1066 0x153c2a6852702be) (w 0x13ec3bb84f9000a 0x8c063801d0036 0x6e04880630042 0x8c17d82110a9d)) (q (w 0x31641a4401d834a 0xbc400e82b504c6 0x13ec27e834b0eda 0x7612e81a50036) (w 0x8600e84fd0b45 0xe52011c01d0425 0x8c616884304ea 0x74010876d033e))) (q (q (w 0x1427c84fd0036 0xe34038802a800b 0x17840e382ea8037 0x7611e835b12fe) (w 0x238421c82511475 0x87403288a911ba 0x65c51d40218476 0x8e45488dd0872)) (q (w 0x68c0cb864b18c9 0x8ec011806501d2 0x25fc4df801c8057 0x321c2d98781080a) (w 0x84011802b0efa 0x584036803f0476 0x3a428381531bf6 0x165c020818c8043)))) (q (q (q (w 0x1df41268e290552 0x5843bf87750f02 0x170c64980e91bf6 0x843b685c10b6e) (w 0x54c04740218a0e 0x1db2011c50702c2 0x8c3c085b71bda 0x2a04547850702c2)) (q (w 0x1a0400540238a0e 0x16342a182168057 0x336c3ea87868083 0x1e043bf876d047e) (w 0x2a042da85bb0b86 0x18e18687710a0e 0x2a944f7866f19cd 0x54c045407186ce))) (q (q (w 0x2a04626845d1a9a 0x179c673408b8a0e 0x18c248408f93de 0x113c49284bd021e) (w 0x10942ff82970516 0x29fc005813d020e 0x35ec3c381cd03c2 0x2f40a988670b1a)) (q (w 0x23c3c285030eea 0x9f43b88d4d0906 0x11742838a81047e 0x102031c39b031a) (w 0x1094236853d19a6 0x86a020c48301aa 0xb4149800b007a 0x120c05e8105020e)))))) (q (q (q (q (q (w 0xf406c802a807b 0x6340318041189a 0x11741cd823f02a6 0xae2838a811a9a) (w 0x313400581e10431 0x65c2ac8893033a 0x35340a9802b005e 0x2a0411f836708ba)) (q (w 0x8e4128402b8a0e 0x2a0403288da807b 0x10601e877d0a0e 0xbc044840511b5) (w 0x54c6a685071502 0x1041d1877d0472 0x18e26186c88083 0x22617b887b0f15))) (q (q (w 0x502047c1e10765 0x118a074c4650b6a 0x1972082c4bd0cae 0x31645dc842301b6) (w 0x23742e1876d0342 0xfc3b98351056e 0x36e11085030eea 0xaf440788650e71)) (q (w 0x8f43b98351056e 0x1dbc46e85c30eda 0x1b943568c9701b6 0x36e11085030eea) (w 0x2eb438e823f18f9 0x1dd406d850f07e6 0x36e27d877b0a06 0x22a42e182810ed9)))) (q (q (q (w 0x41209ec77511c2 0x7920a0c1fb03fa 0xcb40c681bf036e 0x118c25e810512a6) (w 0x1dec3bc84c50eaa 0x1774470415f8282 0x36c231810502c3 0x65e27d84ff0a06)) (q (w 0x7040e181cb0ed9 0x237445485c3037e 0x5040cb8339031a 0x36c23184c50eaa) (w 0x140c3ba84ff0ef2 0x2c3206dc4fb0ef6 0x23744708cdb1b3a 0x7b20cbc7731152))) (q (q (w 0x78c1868771097a 0xd9415d83991486 0x2374470816119b6 0x10542348e4f0ef6) (w 0x11a446e88e1110a 0x37020cbc1970ede 0x1db40c68c391b9a 0x23842e181611b3a)) (q (w 0x11a4056819711ba 0x1dd427d84ff192e 0x3720cbc0db0a06 0x68455081e10516) (w 0x140c46e88e11106 0x6761b0848081bb 0x1fc3b983111225 0x2643818755104e))))) (q (q (q (q (w 0x1dc40ce87851246 0xadc1498297197a 0x1dec5f080db0ef2 0x10543b781970f0e) (w 0x1fe27d84ff0a06 0x1dcc1f98a630e39 0x1ab437083470a1e 0x29a438b8715104e)) (q (w 0x2a204cc7851b6e 0x2a61868355197a 0x2663c389230131 0x2a404c88e51081) (w 0x63406e807f0ede 0x170c09e876d04a2 0x1e1c46e88e11152 0x1dec06d819717c2))) (q (q (w 0x140c20a87790eea 0xc2203fc4fb09fe 0x2ee204cc1f303f6 0x63c15140a987ce) (w 0x7341aa8217056e 0x1a744ad82f9061a 0x15d206dc25b0d26 0x276206ec3391496)) (q (w 0xb540bd41978466 0x2a0bdc40d0d82 0xc1a0cec877008e 0x54c53b82690242) (w 0x15c4494121800e 0x2a0401780b312de 0x48472f818d1be2 0x1fc0a98ba317ae)))) (q (q (q (w 0x48627d80011882 0x35b442c80610319 0x54c6f88a810016 0x397c27b40618002) (w 0x6960a98061007e 0x9c02b820f0101 0x1a24259845f090e 0x36401689c50206)) (q (w 0x31346f8800b0176 0x10540d2815914ee 0x1fc0a984ff0a06 0x48609084fb0002) (w 0x29ec6f883d91835 0x403f81530242 0x37b4547412189f6 0x54c1ac81a58476))) (q (q (w 0x36401686888363 0x36611f88b6805b 0x40d887751502 0x1fc27d85031882) (w 0xa5c3718368836f 0x28c243810718ea 0xe4c01588e0837f 0x13c4005842501aa)) (q (w 0x1646be8705005a 0x6c40db8a8102a6 0x13ec03f8c410002 0x22a428184ff078a) (w 0x3540df402b8a06 0x53401d814b00ae 0x54c27f80bb0056 0x6c45408df10242)))))))) (q (q (q (q (q (q (w 0x1fc27d8c410002 0x15c459818c8057 0x2a046f8815300aa 0x40d8802b00c2) (w 0xb627d807f1882 0x1e0444b82ab121d 0xe7c23685b5070a 0x140c3ba8415090e)) (q (w 0x359405080a3000e 0xc4525802f031a 0x2cc0db80d51c66 0x484016814d1502) (w 0xac03084ff02a6 0x310400081b11be2 0x22da015c4fb00fe 0xb40a6802b0e0a))) (q (q (w 0x140c3ba815309fe 0x13ec00081b11be2 0x6dc03f81211882 0xc405e83688057) (w 0x2040a387e90796 0x14402e8ca30116 0x2a040db802b0012 0x1fc0a981b11be2)) (q (w 0xae27d80011882 0x140c3ba868111bd 0x13ec000807f1502 0x1fc3ba8a8101b2) (w 0xb627d85030002 0x2242018ccfd1475 0xc460d823b00ba 0x1fc0a9802d19fa)))) (q (q (q (w 0xb601584fb0002 0x63c3b88d2d128d 0xadc19981f5042e 0x13ac4bf835b031a) (w 0x1dbc0a98cfd061a 0xc600081a5007e 0x2a043ba80d90001 0x1054620802b0062)) (q (w 0x1fc27d84ff0a06 0x1c5c407858a8077 0x1dbc3c284c31616 0x334424487870ee2) (w 0xa3414d8339064a 0x37c43bc830d0002 0x1054620802b0062 0x13ec03f84ff0a06))) (q (q (w 0x2e9445b403b8076 0x6344aa820100ea 0xec030885f005e 0x37c43ba802d0002) (w 0x310401580311502 0x13ec27f8503082a 0xa040c6402d80fe 0x16ec3c0877f0082)) (q (w 0xb414987750b6a 0x1054000802b0062 0x1fc27d84ff0a06 0x8439c402b9882) (w 0xae03f8c410056 0xb614b828b19e5 0xc0a017c3211979 0x247410f403b80ca))))) (q (q (q (q (w 0x1ef46cf4041843a 0x1b840ab4057858a 0x33ca02ec3ef00b3 0x1b942fe869501fa) (w 0x642030c50d0e5a 0x340da85cf0a6e 0x3d4216862b071a 0x1a5436d86ff01de)) (q (w 0x26b436686c50cee 0x3616080cd027e 0xd1a03ac6950549 0x17f43568655061a) (w 0x1fe28888350dca 0x8442dc8c7913d1 0x20627e80790056 0x22e31a861704f1))) (q (q (w 0x1d0401081b31921 0x11bc69487d10fba 0xb1c2ec858f0116 0x2f601587768143) (w 0x3563bd802b125d 0x4f404581c50319 0x2b4206cc8e51152 0x2c1207ec1df13ba)) (q (w 0x13f403c84f901b2 0x11bc024802b0eee 0x97406a412181aa 0x12f438d40d58242) (w 0x4863bc841d0d92 0xfbc49d413f858a 0x2ca4737888d0d8a 0x2cb20a3c2c501aa)))) (q (q (q (w 0x57c442414b8622 0x53625e85931486 0x534108881f0a9d 0x251454b845506d6) (w 0x1dcc299824b097a 0xac28283d5007e 0x1de420e8a450eaa 0x164c1ee8a22829b)) (q (w 0x53413a8c8710ce 0xfc3b9802b0a0a 0x5340a58786829b 0x1dcc14882c50f02) (w 0x2f43c2803f0ee2 0x2b4c2c4414b81aa 0xf7420284ab16f2 0x164c51183e107ca))) (q (q (w 0x35409f414d8732 0x4fe3c280bd0f7a 0xb142e581470ef1 0x18c3e5414781aa) (w 0xfc09f81470f7e 0x4fe3c280d5017a 0x207c6498ac10d05 0xac00b82ef0efe)) (q (w 0x9d41ee886682bf 0x5362c9814d1446 0x53449184630e05 0xa443c082c502be) (w 0x141409f80c70ee6 0x1e1406a803f0056 0x343a09fc77b0296 0x1db410885b906d6)))))) (q (q (q (w 0x1b14456859308b2 0x52e16289571446 0x1364270840b0265 0x1ab46b1830d0caa) (w 0x55c41a86e50bfa 0xb14280814b07de 0x1e1c6a98b2c8267 0x2eaa099c2c50266)) (q (w 0x19541c484af119e 0x1ab46b1830d06e2 0x55c41a86e50bfa 0x4cc162814b07de) (w 0x4ce01585010f0a 0x3c00d866d0ce1 0x115c22c808d0162 0x13341a880ed01de))) (q (w 0xc5435686770d8a 0x1c2437f8703106a 0x39142ff8b2d02ba 0x1e1416281330f0e) (w 0x1f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(1,2139948428184489377798),(2,15100993671),(6,20106541055310093517720687582634049561),(7,2765620473210837404554276769141185534480293910),(8,76473450403159657158123676),(10,14161666199),(11,963884132261617799),(12,136903090692231),(14,614091104940895227216301129880),(15,139102583791803),(16,6509830169),(17,9664471073),(18,7859263322892843270280),(20,480517586392772194494469880768629842837536),(21,215),(22,115461137539186),(23,8670839012187721556125),(24,554663031178313837346646925345),(26,139104395567159),(29,1058459723631009937),(30,1085496718316134569),(31,1581239),(32,833264898855452814),(33,626472924513693461712236642456),(34,616566683747408428915030237217),(35,842272646657949843),(36,1843409),(37,1139543210769096880),(38,8670956099179688108171),(39,9150643533480057020530),(41,1085496715094909101),(43,9150449835259397087257),(44,15827743312240775004185),(45,136903828775026),(46,15828247720897068400665),(47,986390583445758096),(48,285857295099459439154265002365190611927062),(49,309519770017737215563647942678),(51,8670902060383414083699),(53,307044495029292585181373857844),(54,123155772538913),(55,8634008573885799587975),(56,616566985868106295945379283097),(57,842269348055228449),(58,1950089428668399638),(59,626472924513526810933300887666),(60,2072801),(61,7896156836882275721362),(63,42041297796421577053251128640680681504),(64,1085496168627839091),(65,579425760603833660335813566555),(66,8338910223695779127410),(68,284754017687187867269845041178),(69,9298280537014675087475),(71,1062978719373975691),(72,1884385),(73,8670987648018593210482),(75,281388759364315432095647388939581475090411104866869270),(76,102816216883354),(77,4888575750432803563758522981294222),(79,7121253956603356618905),(80,343046002966309957603002840410951296901198),(82,116010826260627),(84,1040432131384664214),(85,1062978718568669323),(86,139104932995244),(87,596757829361011390874142089307),(91,851282596369686643),(92,8670879544584770527347),(94,86),(95,1085468127255666841),(96,71284395073505132211378290059744043040),(97,1121523313090437255),(98,534854175943384603354314457224),(106,1245273),(107,6863013050369298194547),(108,76171514096173825346093171),(109,1059735010793124028277760385050),(110,1139543210299138205),(111,5111781304273764240968505241231385),(113,117659959230615),(114,1098981675721973874),(116,9298276037812422615155),(120,8486434621845811880075),(121,75263897281638387554648097),(122,11437526309087280939033),(123,5050862265267279612955000971059232),(124,131957100593242),(125,1139547609687826589),(126,9187537013379595411631),(127,75264635291046463315312792),(128,69823546594419266970394739),(130,1062972671993020509),(133,1121502421832638609),(134,623994323392653745829706473504),(136,8486484158692464107610),(137,9335137985368885264541),(138,940939013525403961419945697309),(141,75263491412736369298186390),(144,344401979241331181553057634684822108766230),(145,72845861093901949281116299),(146,1121519465471008826),(147,8892371076209278574706),(148,100617462112370),(150,1794162),(151,3383607),(152,1425522),(154,16108044494),(155,41377110008946353176264323359732375643),(156,37478951172067316203839516),(157,842266599142613106),(158,14631420077),(159,614085967375051694023523958809),(160,1008926175178104925),(161,284755831075917288663650066470),(162,8043627195683594010770),(163,343040850402416986133375573619915062714390),(164,4766938247725287947861717785927737),(168,1687666),(170,16107815026),(171,12986944724889504055321),(172,123157450194977),(173,1040442028130091145),(174,4612122915974116999197),(175,1053956124809027734),(176,16980484302),(177,113262651121839),(178,1139547611097399374),(179,100063678767129),(180,529893348547263388981547106336),(181,136905640812658),(182,75264524660127112235450536),(183,124257364779122),(184,72846488553457116522078378),(186,1008909132612771873),(188,105563586183201),(189,9187518980838674210931),(191,616566986015761323223952982169),(193,2535588436701306498061954705743904),(194,2535600816705977789725482202652727),(201,8634098645877877235881),(202,1099002568523849842),(203,1139543208621351069),(204,13023964301730452537376),(205,68312352417405634432147570),(206,842272646657818758),(212,12618009843414642122777),(213,5050916748231563705915235689144435),(214,76473413509683054946721906),(215,72846267156486791007436975),(216,7121289985399368458273),(217,37783211994024354503131168),(220,614085966415816465603772252192),(222,614085966415848040279522861088),(228,9187460451086150049906),(231,9187564043223428407471),(233,932341891634405515),(235,134704470073458),(236,139104664068210),(237,9187487474883205963869),(238,8265123247398658908303),(241,1062962773569052753),(243,129208120270962),(245,76171514154714021619769459),(247,8892371088853662294161),(251,68312352552513623454531698),(255,8634116672373028036728),(258,842271545871089778),(261,9003029023752843591794),(262,9335137998013873062076),(264,15705333875),(273,75264524660127114718732441),(274,111829881506892948957519927),(276,76170997641370311213834382),(277,8117288054694178029595),(280,134705409581170),(288,139104664330354),(292,120410819158130),(295,950371684984184946),(297,106390084357094681826557981),(298,9187577556224219463794),(299,136904903041230),(302,1843314),(303,616568194535689516738900566168),(306,824258247879999602),(307,8523328109992760893555),(309,136905641074802),(310,102816350888050),(312,100617327632498),(314,15436898419),(315,72846303991427043289276531),(317,623997044324473768516387455091),(321,124259109585010),(322,960756330244797690802749276192),(327,9335137989765589434525),(330,842273746773524594),(332,1121511768218574962),(334,9187564043225643262066),(335,66196068168295132548989075),(342,1139531664957284466),(348,72846045755028807307436177),(353,596756922666754781139208569008),(355,1135044009322422387),(358,7121235942204847161486),(359,8892371099300633370793),(364,8892199941622327533721),(381,1058448728514551943),(382,6936818045460558168178),(383,1917153),(385,1058442131310518414),(389,7896075761092322623542),(395,1121528813870096557),(397,136905372475561),(399,9187564045425270333615),(401,1121515066753458290),(411,9187564043225642967215),(413,299616249703454172812820086813),(414,9298276029017134923869),(415,1121523864255766681),(425,34760011924705551143452694),(431,19109802627395240610011181250073182240),(433,9187537022175688433839),(434,792358098593123057195991621664),(438,26297235985448724523532298),(439,846779544618819698),(441,846849518089030855946956030024),(442,1121531011081502834),(443,9187518983037966016687),(446,8855495628299160641650),(452,1139544862318485692),(455,842274297670320242),(465,1085494515534733454),(467,32039633624114613744893962),(472,72846451641945226757922985),(474,1121511768487010418),(478,623989487689055482805894995993),(479,41875103907941224101078813803156865050),(480,842269349196734606),(483,5111763977948954719381432126767249),(487,616566986015761318276620468338),(488,824257147361607794),(489,129207784546445),(495,1966194),(497,75264524642109966758838415),(509,8338910191807794069618),(511,116562259992721),(512,124257498996850),(513,56523739202121217682391154),(516,1058472919582482546),(519,1139527816330846322),(520,6936818041062914310258),(522,123159933730930),(528,8043622690984656339058),(533,124255217016946),(534,12987052816778924843040),(535,139104060145757),(536,8523382151539559121049),(538,105563586428961),(539,6936818045460960821362),(541,9335137998014611030184),(542,8671005642625155195053),(543,616566985388495456928032792690),(557,134702456807590),(560,6936818041063652671602),(561,138553499271261),(563,100617461899411),(564,139104395591853),(569,37783212025555599678210098),(574,1121528811319795827),(575,8523328103945447071883),(578,1121523315976560841),(582,69521499588938100039286937),(585,15237447501882203758617),(590,1117015867454570648),(597,127006882013353),(604,9335174030111171772494),(613,37782326473739374294351901),(617,1843313),(618,13872496542762007986201),(621,66196547657538609962229900),(622,8486344547104082747565),(623,121510733349021),(625,71031291772857637833588850),(628,29319808829428677921341469),(634,1116992773347090489),(635,6936818044912748806259),(649,927844889882132655),(650,1121515067424546930),(651,571992983282041853086264336499),(652,1121523863517569138),(654,604181540218852525506794217586),(657,869297544567799922),(661,1121520566325100658),(663,1139547609687761010),(675,9334894770645156020338),(690,1139531664151781490),(697,1032479775976032704315389599826),(700,72846414644858892733243561),(703,71637525718743957326094478),(707,8670811988390866919538),(721,15436726319),(724,1085495066498539680),(727,1121515066619011186),(732,15705358542),(739,1121523315976298665),(741,36574175444400737622622240),(742,36574286205931623916429337),(744,9187564043224099520687),(758,916113412467674390415538610231),(760,9150593986729276547159),(761,127244054745456930695086105),(763,299616249703454172813558284317),(764,12618554850440829919302),(765,8486322025807343861928),(770,131957100298294),(784,69823804974949733793915014),(807,117659959230487),(812,213856219643910),(813,13651153631026661179442),(814,136349642924089),(816,824254950418817166),(818,3449143),(819,12654984380961251581974),(820,3547451),(823,1121523314097250473),(826,3449113),(827,3547417),(833,7637740267719808303162),(835,127004733939783),(838,309521584070549424160954171448),(842,3547447),(849,9150670541882943471783),(854,3547457),(857,3318087),(861,96768768655499),(865,1715924790516842576),(866,3383639),(868,284755528881373903497283764246),(869,3514711),(871,3383643),(872,34760011924706101771714630),(874,3514715),(880,3514721),(886,932341891634372743),(887,8043627195683594010775),(888,3416435),(889,3449203),(897,36574286124867380446691360),(899,36574286084320138514333728),(903,3416445),(905,8043627195683057139855),(908,3383667),(911,1139547609419391129),(922,623994626214580122773309718695),(929,136353803935833),(941,105565331071033),(947,16980484270),(969,1135030266030686301),(978,6899906536868456636566),(981,1139544860908806312),(990,1499200),(1003,16108011726),(1008,1139543212648169648),(1027,963868736749756550),(1031,136352328237113),(1032,138554170458236),(1039,15704973479),(1041,16108011694),(1042,72845418363038630533013646),(1044,3449209),(1046,596758433233301089616807788576),(1049,15772475506),(1051,95665095450673),(1052,3088695),(1053,131951059804241),(1059,100615582834826),(1060,129204092354606),(1061,16108044518),(1063,11437526296992653131814),(1064,34760233285634986286137366),(1066,96718677800160054364004384),(1069,139104596893867),(1070,4685689757393953241241532473016346),(1072,1139543212648366288),(1075,1139543212648317130),(1078,128104850071694),(1083,102814874558598),(1084,29319845736440270149992480),(1087,1085470876840091821),(1089,1040432131049119914),(1093,3449175),(1094,309521584070549423609117614102),(1098,9334921792243121725585),(1101,136345952133207),(1106,869293696008708264),(1108,1966286),(1109,846779546028261515),(1117,1058448728581857446),(1118,1062978718233223343),(1119,1085473625686343855),(1123,34760011924706101771681818),(1126,1085494517078286505),(1130,1966314),(1132,1040432130981970062),(1134,1884366),(1136,1917134),(1138,16712016078),(1139,132506990543017),(1141,37222278560237887437003879249375002760),(1142,9150670557827942449320),(1147,132505715417264),(1148,129206173802669),(1154,287236849089221411937397956634),(1157,9298244509318241452204),(1160,9298244509318174482601),(1165,98967926169768),(1168,9187564043226247004313),(1169,138555109056627),(1171,455612715245090992391564951686),(1173,4464580488031405129753),(1178,132505379938511),(1190,123158255870139),(1193,139104060407989),(1194,103915594293390),(1199,56826192049474558835769484),(1201,581901641567992283501677453446),(1205,1085494518957596873),(1209,9150670557827942711496),(1215,106115020226720),(1223,29319845722916825407553568),(1227,1135043461982658740),(1232,139104933027954),(1236,1121528813870252208),(1238,29319698144468883111936022),(1239,111834013960417611940257874),(1244,29319845736440270149648410),(1245,35063091961364546388115530),(1248,136902151184556),(1250,824258249356419210),(1252,869297543762387097),(1254,284752808613717738307371589657),(1259,1058459725509836934),(1262,1103511113872875695),(1267,1121531011081502901),(1271,1121530463808970968),(1272,9335174003719268589713),(1273,1085495068377948360),(1277,1085496716571312273),(1297,596758433233301074223644999712),(1304,9298240006267967611082),(1305,12618009843415447429145),(1308,13651113095330674655303),(1313,1139543212648267957),(1314,29319808829438023770046493),(1317,139103053611165),(1323,1121528813870317752),(1331,1008925627905581208),(1337,102816485294234),(1340,1139543212648243404),(1341,846779546028187787),(1344,123158188392481),(1346,9298244509318174605513),(1356,9187460452737296728210),(1359,1085496717980852429),(1360,1040432681274704047),(1362,136903761952921),(1366,9187564045425740357849),(1367,1139539913106604205),(1372,11806479192865622065184),(1378,106115020071065),(1379,1139539913106366621),(1387,309514329630174497402702397472),(1394,5050916748228279694518374927654944),(1411,1085463728873414795),(1412,67706967170390784600113296),(1413,14020088512500852293692),(1415,1008927827197239452),(1418,1085481872359006368),(1422,8892389088408227872910),(1424,1121523315305160857),(1428,12618090910408166268950),(1429,12618090910408166268998),(1430,309521584070535900715876286496),(1441,139104932995265),(1443,76473745654662473696542925),(1444,106115557187752),(1455,4612122915974116933661),(1456,1058448728716075162),(1460,4464548965583463874585),(1462,103916399558813),(1466,1040428282691068039),(1471,981904030141407378),(1475,1585388571379564576),(1488,1040428282691272873),(1492,10403111055),(1494,131955220553809),(1497,571996609764109550677930729494),(1500,1040432681274695830),(1501,1085495065290580110),(1506,126458871267424),(1508,7708093146764150929878369727389722),(1509,11437499272096421175334),(1514,1121528813870399654),(1515,846779546028318867),(1518,846779545692487814),(1519,119859250946183),(1520,138553095626845),(1528,134155586650226),(1532,102816283992218),(1534,8523413693231168536710),(1542,9335169526511208620205),(1544,1139539913509036205),(1547,1139543212648366256),(1549,123155772473377),(1559,1058470170803527855),(1560,842274846889312426),(1561,8892389095555858817184),(1569,1966183),(1570,1040445325188653191),(1576,130304208887976),(1580,132503232192687),(1584,1884334),(1585,9298194897145512566875),(1586,869291496649851040),(1587,1085496717980590253),(1591,1067480117562171565),(1592,8633913992795529773222),(1593,1053944579802652841),(1598,1425487),(1602,65288783476248604570755222),(1603,1917158),(1604,96722736381154319414001696),(1608,737358),(1609,1425515),(1618,9150666051479267508390),(1619,1695834),(1622,932341339932188806),(1624,12618554794363924963398),(1625,128658297274458),(1626,824254950485975175),(1627,9298240006267967209642),(1629,9298276030114096889970),(1630,1058449279075877039),(1631,981870491076845706),(1633,8892272009660383592600),(1638,869298094524981421),(1643,113643491624268673533354039),(1652,102816485367922),(1657,134154512908402),(1660,1966310),(1661,1085463728873414798),(1662,869290946692645017),(1664,846779546565165170),(1670,102816283967549),(1671,1040455772025577647),(1673,842270998598623371),(1674,842269349196906635),(1675,15503081578),(1681,8389369885),(1682,1040432681274720431),(1686,119857236893723),(1689,11437499272096421175318),(1707,284755528844466903997535723542),(1709,1121523315305357481),(1711,8744693534779314937998),(1713,11806461196059701379097),(1722,1040455772629491847),(1724,74962256293718159898493070),(1728,11437819058456290058262),(1730,1121530463808970936),(1736,1085496717511073962),(1741,1085473625216540847),(1744,8523413689380864647334),(1746,12765583798204147130397),(1753,1062978718233125037),(1756,15237573608169932406810),(1757,129206173704365),(1759,139104060121269),(1762,1139544862318485597),(1765,1085494517279613073),(1766,103916131229862),(1771,15975443353523980730400),(1777,128657491869786),(1782,106114617417881),(1784,123158188490785),(1788,131956026753114),(1789,123158188458017),(1795,96720965439677298989531168),(1812,1085497266461343889),(1813,1121528813870252205),(1815,127248039242166956353658935),(1819,1139539912234213546),(1826,113643639274792352479641625),(1829,1121528812057993369),(1831,139104395559032),(1836,12987070831177367224352),(1838,106115422871725),(1841,9187564043223696793773),(1843,1040445325121503367),(1846,8486524694388450672815),(1852,1058470171138973835),(1854,1139543212648169641),(1855,1058448728514699406),(1861,1053968768521593001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082819 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x14c13b80a90319 0x238446e85c30eda 0x1e0400780c71922 0x128401582c50b96) (w 0x2f409f85010f0a 0x3e3de877b01aa 0x51c01581210eed 0x193c3bb80d509ea)) (q (w 0x199c594401b8056 0x2363b787790ee2 0x1dbc3bc89230b99 0x59c0468773003e) (w 0x1ddc06a864f0036 0x1dec3c2802b001e 0x3c0b387848037 0x288c02e86aa811b))) (q (q (w 0x1a4a02ec59306ca 0x273469983d700b2 0x1e1c2f986a880b3 0x32f202ec05d1912) (w 0x1743b9894d047a 0x170c3b680590ee2 0x1dbc3ba88a911c2 0x1ddc06a8785011a)) (q (w 0xac00d864f0a02 0x1dea007c77b001e 0x10da007c00f0042 0x66472c401b865a) (w 0x2a400a802c80bb 0xfc0938c7305da 0x172c41987810262 0x358a016c2c501aa)))) (q (q (q (w 0x55c18686e50d5a 0x288c1f783fd041a 0x321c046c2c50b26 0x172c01587770f02) (w 0xb606a802d058a 0x105401683bd0ee1 0xb600787850f7a 0x57c5b4830d05f9)) (q (w 0x6c3aa808d098a 0x6e1ef802b002e 0x57418684370ea9 0x6c231878716d2) (w 0x5c3bb82c50ef2 0xb43b9802b082a 0x3540078785007e 0x1ab411083508037))) (q (q (w 0x3c096801a805b 0x6e01f8dfb0ef6 0x2eca03ac0750d99 0x2343c340b183ce) (w 0x1ddc3b8805d0f02 0x3c3bc84150056 0x13d406a87850b96 0xa45c341218036)) (q (w 0x35401580dd0aca 0x13141878b688053 0x23340c680290eaa 0x81c01a800d06d6) (w 0x4c43b78787190e 0x12743b8878100ba 0x3543bb87850b96 0x3c20a812109ea))))) (q (q (q (q (w 0xa63bc801b0056 0x18436d841b0925 0xf9443640358a1a 0x164c3f08c1711da) (w 0x14d429d892a80c3 0x4c43be8207001a 0x1de43bb876f1066 0x1aa006c02b01aa)) (q (w 0x396426a8289071a 0x1bfc07680ef0a1a 0x1b3436286770db6 0x1ae06681a9135a) (w 0x6c007800d0f09 0x2334156828e801b 0x4c464384630eaa 0x13141b5877311aa))) (q (q (w 0x1ddc0b3876f00d6 0xd43bc84bd0056 0x193c3c281670ede 0x6c3bb800f01aa) (w 0x3600680290056 0x19d43708e59012d 0xa635486ab1052 0x3224014808d07bd)) (q (w 0x1de401587770262 0x35420a864f0f0a 0x13d4006802b001e 0x56c08940298036) (w 0x1a40d1837f004e 0x9e1968547081e 0x1d52046c01b0edd 0xf7c5118767004e)))) (q (q (q (w 0x131425e807f07de 0xd42618787190e 0x2343bc802b0eee 0x105432780e30f0a) (w 0x34015800f01aa 0x9e014801b09ea 0x6a2014c30b0f2d 0x32ec1b5825900ea)) (q (w 0x3340f380b102de 0x21dc58440758582 0x30c40c684e3046a 0x3974291806900ca) (w 0x77c3b9801f0452 0xac20a813101e2 0xb04035836b0162 0x3543c2808d019a))) (q (q (w 0xac00d8777001e 0x324a035c027001a 0x1e843028029015e 0x2bc40c40298f2e) (w 0x7c2d88c93103a 0x1e1a03fc7c91026 0xd42618773003e 0xa4066807f0582)) (q (w 0x1ddc00780d500d6 0x9c006802b0036 0x194017817c8053 0x1fc41148c33047a) (w 0x17042d987cf0eda 0x35403a87ed0b7e 0x1e6c3fa8777001e 0xbe015801f0036)))))) (q (q (q (q (q (w 0x2d242308c4510ed 0x324c4888793047a 0x3e43f78cb3006a 0x33400f802f1bc6) (w 0x1fd43cd87bf0582 0x35400680270052 0xac00d8777001e 0xca4230400d8ef6)) (q (w 0x3c0a8401b8806 0x1dec010800d0a02 0x2ca472287f6801b 0x1eba007c6cd0e12) (w 0x1e1c1888021911a 0x1dc2013c773069a 0x1db435680299912 0x2cb42e187090622))) (q (q (w 0x1dd43b9865d1c8a 0x1e143b7803f0f0e 0x3405e84fd00f2 0xbe006825d01aa) (w 0x3340138c890ee5 0x843c340278582 0x1e0411e88ba8043 0x3d40c780270042)) (q (w 0x3c35686951a66 0x1e14269876d0582 0x13f403c84f901be 0x3405e802f019a) (w 0x3427e815101aa 0x8602b888c801f 0x1db438c89af1a1d 0x1df42e186ff06d6)))) (q (q (q (w 0x31c0758e450d1a 0x10742df87870042 0x35401f87790eea 0xac3bb84fd00f2) (w 0x9e3c2800d09f2 0x13e43bc80210f0d 0x193c3c2877700f2 0x86006802b004e)) (q (w 0x7407485cd1bf1 0x1dbc06f876d0042 0x12427c8785004e 0x54c00684fd00f2) (w 0x237200ec02b0eee 0x13f4007801d1066 0x3600682ff001a 0x17fc1af8a391655))) (q (q (w 0x1c6436284c3083a 0x1ce2007ce590db6 0x1b84288400d801a 0xd9451186ab07de) (w 0x299c0528a98803b 0xac19182990596 0x9ac49a4021801a 0xbe7158d85004f)) (q (w 0x27407081f31969 0xac5dc8aa11a4a 0x15e01581c8806b 0x18e3d780630f75) (w 0x1ae05488071a49 0x1fb463385b30fe1 0xaf415240759966 0x106c67982590ede))))) (q (q (q (q (w 0x354332888b08ae 0xdd203fc00d02d6 0x1b22046c4850756 0x97c52b409798c6) (w 0x20409a409d9b0a 0xc12040c4fd04ae 0x345410b820503f6 0xd8c10840a583a2)) (q (w 0x2be015855504f6 0x1dbc32782bd00b1 0x2bc0e7877b0ee2 0x2b4045876d155a) (w 0x238445488e50b86 0x1ddc00680d50316 0x5b202cc7750056 0x170c3b6827718b2))) (q (q (w 0x1dd402c88e11152 0x118a02cc00d0056 0x16dc1af8781015a 0x22e3bd876d1926) (w 0x1ae00c82cb00d5 0x1b3434a81db1b01 0x193c15e8a330d92 0x62c045806b0ede)) (q (w 0x10743bd83d50a66 0x12c25c406b8eee 0xd7c3c084630282 0x1db464985b70efe) (w 0x13f43bd8501001a 0xac3bb83d5194e 0x36cc46a404b81aa 0x1041f483e51c56)))) (q (q (q (w 0x12c0d0803518de 0x14cc006817b031a 0xa9409c82a6806b 0x1a541a683511a66) (w 0x355c36684c30d5a 0x193c15e8a330d92 0x107403580350ede 0x13f42808ca70ef6)) (q (w 0xac3bb877300b2 0x237401ac00d01aa 0x1dc418882848097 0x1ab43878c2f0cb2) (w 0x32406583a5006e 0x21e44dc86e50dba 0x1e1c2318e590d92 0x1db43c08c67015a))) (q (q (w 0x107464385c10b66 0x1dec3bb87730efa 0x12c27e8501194e 0x354015803504ea) (w 0x12e0a88035801a 0x11a444188370f01 0x1b9435683510442 0x12f407f850d056e)) (q (w 0x1e1c4d0852f10b6 0x3406a802b0106 0x1b7a02cc8330ef6 0x1e1c3278e5900fe) (w 0x3540c680ad0042 0x1ddc006805b0ef6 0xba010c3df0056 0x840c5805905ce))))))) (q (q (q (q (q (q (w 0x16c65384fd07be 0x1dcc00680350a02 0x8cc21e402f8096 0xf7c098802100a6) (w 0x329c3b9802f190e 0xd402584fd0a02 0xbe27c8dfa8043 0x22a201acdfb0041)) (q (w 0x12406c88e5155a 0x12e04084fd00f2 0x13f43ba85bb1a2e 0x84017800d006a) (w 0xbc0488dfa805f 0x23412a40218042 0x27c441d402f8812 0x1dec045818d02d2))) (q (q (w 0xf5401f877701aa 0x345a1802b0a0a 0x126c2938484806b 0x18dc2fe86130bd2) (w 0xd46ad82e10aba 0x107459486c70de2 0x14cc3bb800d01aa 0xac282803f0c9e)) (q (w 0x18541988042806b 0x10e006802b05b6 0x2354364859b0209 0x35401a83350ef6) (w 0x2d0c01f864f0eee 0xd63bc802b001a 0x1b2202cc0630f61 0x354031c77b17c2)))) (q (q (q (w 0xfc015864f0eee 0xd63bc8021006a 0x3428c855507bd 0x69a035c0350042) (w 0x110c223814f17be 0x80c2a68bbb053a 0xf841f289351986 0xc5c12185a90bb6)) (q (w 0x3402d85551c56 0xf3c3bf407f807e 0x20601f8e631926 0x20446a81e7005d) (w 0xf7a017c03f001a 0x1ac0c6802f00fe 0x16c01585050042 0x282017c00d006a))) (q (q (w 0x2742fe876d0b86 0xac2aa8d850ba2 0x22a4021800d05b6 0xd6010802f0a02) (w 0x1ae006831b1151 0x38ac12182c70355 0x634454802b1686 0x1404006803500d6)) (q (w 0x14040a88021005e 0x25c3f6402f805e 0x30406d40358ff2 0x1e4c02c8d2d0ede) (w 0x22fc11e832f063a 0x3416d877701aa 0xfc015864f0086 0xd42e0876d1886))))) (q (q (q (q (w 0xfc3bb80d50c9e 0xbc01080430056 0x63403180748087 0xc6c01a85c10eda) (w 0x1ddc00680d51686 0xfc015864f04ea 0xbc010804319f2 0xcbc07b8774806b)) (q (w 0x27040c681df117e 0x1db411e8c670bf6 0x1f5c2d18bc50636 0x9d401a85010b72) (w 0x8401f800d01aa 0x22fc6304035805e 0x299c1ce8567087e 0xac28a851905b6))) (q (q (w 0x176a021c00d00b6 0x10f40fc8811026e 0x2d0c01f81110bf6 0x10c0c681310486) (w 0x3402d8021005e 0x8bc2fd4059806a 0xfc425882303aa 0x16c021818d00b2)) (q (w 0xd40178021001a 0x126c1248cf28087 0x14540b58d9b11ee 0x1db411e843d031a) (w 0x16e43eb85a30636 0xbc01a80430a02 0x8401f800d0056 0x13e4025800c805f)))) (q (q (q (w 0x1db2021c02f006b 0x7fa02cc5a3063e 0x1642dc406b9066 0x13f4021815500d6) (w 0x34311802f0092 0x3cc036402f8042 0xbc0a98021001a 0x1aa01ac035005f)) (q (w 0x13f402480210c46 0x2374006802f006a 0x3639c802f09fa 0x27bc52b82971639) (w 0x34590817e8043 0x5945dd890a805f 0x1c7201ac555066e 0x2eb41f989a9047e))) (q (q (w 0x842021c77507de 0x2ff40c689c5009a 0x68408080d70a2e 0x3212026c00d0056) (w 0x19c4e2405985ba 0x874652891b0422 0x6840f788d90cc2 0x10c2033c065001a)) (q (w 0x1ae00682630592 0x254a036cab90f0d 0x1ac0c640758b32 0x3714491406b80a6) (w 0x1b84314842d0bfa 0x322435486ab1052 0x11dc3b9806b101e 0x1ae01587770f0a)))))) (q (q (q (q (q (w 0x248c3c3831108e5 0x34941c4858f04b2 0xb2422d8dcd011e 0x2ff40c68527138a) (w 0x340d080d700a6 0x1fe3b8802b04ee 0x22a447081610039 0x76015877708ee)) (q (w 0x248c3c383110e0d 0x1fc407876f003a 0x1e1423b806b0ee2 0x9dc3bb88e10ee6) (w 0x1b200ec02b1152 0x316442486ad1486 0xb0c6c886e50442 0x123c552851113e6))) (q (q (w 0x2394017846f092e 0x22a43bd801d0086 0xac282877311c2 0x760068001040e) (w 0x12ac328857d1741 0x32c42f4836b0bfa 0xbe293888b0de6 0x8419b83e51351)) (q (w 0x860068223007a 0x85c10f83e91b75 0xfa44aa404383aa 0x2e2036c8f900d7) (w 0x10ba035c4f700d6 0xfa42fe89bb12aa 0x14fc2c48635074a 0x754608859b0a4e)))) (q (q (q (w 0x292c07d407f8086 0xcdc1f180348103 0x29ec5ee403587aa 0x1dc44248267065a) (w 0xf421d4083840e 0xbbc0a485cb0f02 0x13143aa8ac70106 0x15b41af84bd08c6)) (q (w 0x1404299800d0002 0x741ea8c910ee6 0x1dec015877708ee 0x57c0698682807b) (w 0x20e3b8800d0342 0x10b42a28e2f0dbd 0x22e2fb84c506d6 0x632023c11d008d))) (q (q (w 0x2db443f8a7b033a 0x20c3b7808b0eaa 0x324401587770ee2 0x23541678d7507aa) (w 0x3743c340838422 0x22e1108c5915ae 0x154431588391795 0x207c2a2880f0ede)) (q (w 0x22c6d086a3031e 0x25ac0418a450eaa 0x11dc01e821111aa 0x1dcc00680010f0a) (w 0xf54648841d0ef6 0xf60158777003a 0x632041c2d706ed 0x212459080fd00d6))))) (q (q (q (q (w 0x343b88083040e 0xd7c71b846280d7 0x2124035846f154a 0x14cc0068001040e) (w 0xac3bb877b0a02 0x1ae2b683d51922 0x3416b80c312c5 0x1e1c2fe81828117)) (q (w 0xb7438f863908c6 0x432046c77b001a 0x2340c6807f0076 0x1dec3b985011642) (w 0x1ddc1ea8c91083a 0x401087810056 0xf403582ef001a 0x1a6c179403b803a))) (q (q (w 0x4142c1830d005e 0x1d42cc81cd031a 0x12f42318aaf1c6e 0x11bc552835f0756) (w 0x22c3b7825b0076 0x34000856d00d6 0x10743bd85010a66 0x1ddc00e83d51922)) (q (w 0xa017c03d0056 0x2b9406780d1006e 0x18c46386d116be 0xdac11084630f0e) (w 0x15141618935168e 0x123c3b78aa513e6 0xd42aa881f08de 0x84446a848517aa)))) (q (q (q (w 0x1ddc648803d005e 0xf5428087730ef6 0x34000802b003a 0x15ec2c081708007) (w 0x31c23b8bb2803b 0x1c40538785101e 0x12ec02a80b7003a 0x47c21484db053e)) (q (w 0x137c00583690166 0x1dbc5ba89fb0706 0x13411f8dcb0246 0x1ddc0a985051152) (w 0x1dec5408df10056 0x43b9800302ea 0x1a8c2bf401d801a 0x101415c8e2919f6))) (q (q (w 0x194280802b047e 0x335a017c00d0002 0x1b2c37f8cb10d0e 0x50c37a8719031e) (w 0x335a01ac477044a 0x1b2c37f83730aa6 0x1acc4278693025e 0x14a46bc86eb031e)) (q (w 0xbc3c080350a4e 0x11dc3ad876f04b6 0x1dec299878500ce 0x15b43b981750ee2) (w 0x4032850107aa 0x329c20e8a81001a 0xac0018777003a 0xe9c1dd81ea806b)))))))) (q (q (q (q (q (q (q (w 0x12940c680370e3e 0x11c423a8b210946 0x1074006846f0a12 0xfb201bc02b0eee) (w 0x46c55283ff0756 0x19bc0c682dd00b2 0x214465880c706d6 0x1bd436586d5006e)) (q (w 0xac3bb8153044a 0xc0c28083d50ada 0x22c3b7825b00ca 0x8ac0444037801a) (w 0xeac1e981cd1462 0x118c0f58cb70622 0x63404080bb0f0e 0xdc29385c7090a))) (q (q (w 0x329c18180350042 0x54c00e850100ca 0x2a046f8802b0eee 0x1dcc0ba87710ef6) (w 0x76001800d0002 0x21c6af805103d1 0x101471480650436 0x7446a88e1047e)) (q (w 0x37c4540877302ea 0x34000800302a6 0x271405f818c8007 0x157c4f3401d801a) (w 0x63416e833f0c72 0x860068e4b154a 0x7201ac00311b9 0x9d463380351cf2)))) (q (q (q (w 0x7600680010006 0x26ec1a985390ef9 0xafc5114037883a 0x1efc2f887f50f36) (w 0x4242fe80c7006e 0x36fc19c80bb0712 0x6341d084bd161e 0x39f443089730876)) (q (w 0xe941ee8a790972 0x14041ea859310ce 0xd463380bd153e 0x34000800304ea) (w 0x3c3c3401d803a 0x1de42b6889b0f0a 0xd405e850107aa 0xd454f8021003a))) (q (q (w 0x4001827518ce 0x1e0200ec77b001a 0x1dcc3c2880f0b96 0xc00e8cf8806b) (w 0x177c100887e803b 0x8cc0e8821b07ca 0xee11c8578806f 0x321a01ec23309b9)) (q (w 0x7a200ec01d0006 0x1014412809b0012 0xba004c00d19f6 0x1941818a9f0042) (w 0x1dd43c0800d0002 0x8c3be85bf0b66 0x321c00e800304ea 0x203a001c77b0006))))) (q (q (q (q (w 0x188200ec2b71242 0x1627e802b000a 0x22ac37b8dd70ee1 0x149c6e682210bd2) (w 0x271400281a10d76 0x10743c38773001a 0x12c49180bd0ef2 0x1db41d8818d00f2)) (q (w 0xac45487750b86 0x237427c813d11c2 0xa2002c00309fa 0x2124686402190aa) (w 0x17b432282590ee2 0x1a9c38c870f0cb6 0x20b42c780210d4a 0x34002876f003a))) (q (q (w 0x23843b988dd0092 0x1de420e88a90f0e 0x12c4918785017a 0x170c3b6807909f2) (w 0x1600184fd0eea 0x10d45d4803912bd 0x2c1c6e6821f1a4a 0x68416480a903c2)) (q (w 0x760a9800d138a 0x14941b686cb0bf1 0x131c37a81170232 0x17b448284bd0992) (w 0x40a010c311030a 0x68c17d821f0026 0x30c453980bb10ee 0x843b8884900e6)))) (q (q (q (w 0x140a9801d0ede 0x248c3b683b1031a 0x22a402585c30f0a 0x23843bc87750f0e) (w 0x2f446e8773027a 0x13e4024807909fa 0xe006802b0006 0x33f40ac809f1835)) (q (w 0x3192002c00d02a6 0x33f4024823d162a 0x3332009c00d02ee 0x31440fa88ed05c6) (w 0x8f401f848d031a 0x1e1200ec00d0002 0x1e1c23784770e3e 0x96c26284cb148a))) (q (q (w 0x1dbc3b88755083a 0xfc3bb877b0ef2 0x340018ac50056 0x36c59088a48043) (w 0x11bc23b86d50f0a 0x10746968a451b4a 0x1dbc6f687710eaa 0xfc3bb877b0ef2)) (q (w 0x34000802b0006 0xcec3c240238042 0x1dec3bc87710eaa 0xc3bb801d08fa) (w 0x33e401180210056 0x40018ded0046 0x348c3814021801a 0x248c15b878708ee)))))) (q (q (q (q (q (w 0x42c1ad88950f0a 0x1d5402f823b02e6 0x1ddc010877b1bda 0x34000802b0006) (w 0x1dec01881b08043 0x8e00680010006 0x78c36140298042 0x80423b8d231616)) (q (w 0x25fc0c687850f0e 0x8ec0858895061a 0x37b43aa80050362 0x33f401485010ef6) (w 0xc3bb802102a6 0x8600680010056 0x11dc36e8573001d 0xf543c2892304a6))) (q (q (w 0x4943c38463083a 0x1de46f685050eaa 0x3400087770ef6 0xc010801f05de) (w 0x144a007c0230056 0x3c280894d02c6 0xc00680010042 0x13f400988a8801f)) (q (w 0x1dd463e8003001e 0xaba001c00f09fa 0x340d082c90252 0x5ac6c2400f8006) (w 0x4e001800d05ba 0xf941198c6f0bbd 0x49c1698041031a 0x860d08003001a)))) (q (q (q (w 0x38ac2aa83e51775 0xa605f800c8047 0x1bc0e983d11975 0x14c60682330a5a) (w 0xa60018029031a 0x2c4eb8dbb03a5 0x67c00680d30063 0xc201cc84b0086)) (q (w 0x67c00182b104e2 0xc601c884b0086 0x66a01cc2330bbd 0x8cc29681d307a2) (w 0xc006803100a6 0x25ac127800a8063 0x13c73c8a9f1aea 0x2332021c00303ce))) (q (q (w 0x632024c3a307d6 0x24d2025c049032e 0x64c01d820b0482 0x30340c6823900c2) (w 0x8c0c6403b8006 0x4e001805b0026 0x14b401c80270415 0x8cc246843d18a2)) (q (w 0x8e001800d0002 0x34000802f0011 0x159c11f81ae8013 0x123c0ca863707fe) (w 0x16bc0b582dd092e 0xc02d800d00ae 0xc3c26281b8804f 0x1b92017c77b0ee6))))) (q (q (q (q (w 0xff428685e1005a 0x159406e84bd0aae 0x1743c3802f0eaa 0xc007880f006a) (w 0x11dc3b9800d0002 0x211a016c77b0f0a 0xbc42e822108fe 0x1d54696830f09d2)) (q (w 0xc20a800d0002 0x1e1423b87790ee6 0x8446a40398ef6 0x20cc20a800d0002) (w 0x12c3c340218006 0x84407803500ba 0x34000802d0072 0x1de43b98003082a))) (q (q (w 0x1ddc3c284770ee2 0x1e1a010c77b0056 0x163c2fe81d90366 0x5429680ab19e6) (w 0x99409481f7138a 0xc006802b08ce 0x11dc1ef80290ef2 0xc01587850eee)) (q (w 0xce41c48c868053 0x1d543c3803b03b2 0xa4407802f00ba 0x34000802107be) (w 0x1de43b98003082a 0x1ddc3c284770ee2 0xf7a010c77b0056 0x5e454081dd0012)))) (q (q (q (w 0xac006802102a6 0xf7a004c003082a 0x105400680010026 0x2b5a010c0030012) (w 0x24d43c381af0442 0x65431b85671c9e 0xb742378497091e 0x62c02b85af02d6)) (q (w 0x16c3118779001a 0x6401840298006 0x1dec014818d05ae 0x3400084150ee6) (w 0xf7a00cc00300b6 0xa40c680190046 0x105400680010042 0x16c3b8877b0ee6))) (q (q (w 0x11200cc0030012 0x9c0c688250606 0x5e454081dd0042 0x2402d801902a6) (w 0x34000802b0ef6 0x1cd2004c003082a 0x10c63884010662 0xc006823d05b2)) (q (w 0x77416640198316 0x54c0028cfd0476 0x1600680010056 0x4540c680110f0d) (w 0xc68b80490032 0x1d543b88779007e 0x1e1a008c00d1bda 0x4464380611792))))))) (q (q (q (q (q (q (w 0x1c3c11e84a7074a 0x1b741ef86690d9e 0x131428686e50db6 0x1e143aa8d2d08ee) (w 0x1dec3bc87711bda 0xac3bb800d0002 0x240028003082a 0x34562809e800b)) (q (w 0x10041fc81ae8023 0x174445f801d087e 0xb8c02d83df047a 0x1054004803f000a) (w 0x3400080030056 0x1040698cac800b 0x3c00b838f052a 0xc006802b0342))) (q (q (w 0x76428e87aa8013 0x3e001802b064e 0x8cc19587130435 0x124007818d03a2) (w 0x60403e83c6802f 0x2a1424c81070212 0x25407281d7126a 0xac23081450dde)) (q (w 0x33a40c580490012 0x1400b80430842 0x340008003082a 0xac0048777037a) (w 0x105400b879302f2 0x3400080050006 0x5c01b818c802f 0x1400680010092)))) (q (q (q (w 0xf7a00bc003082a 0x60449340198006 0x141be88d4803b 0xc00b800d0002) (w 0x129c31287f4802f 0x1b6c36f86cf1052 0x1e9a010c7430a1a 0xafc37f879b1b72)) (q (w 0xcf423b8a230c4a 0x1ec67985fd0042 0x2a041f683a50772 0x8fc2e985d70aa2) (w 0x1a462281a30a9a 0x29ec208810f06fe 0xc943b981e70036 0x5bc6748047001e))) (q (q (w 0xac00280090eee 0xc20a8049002e 0x21fa004c00d0002 0x124004818d0652) (w 0x40028003082a 0x1042004c017001a 0x241ef400f9cce 0x19400e40098006)) (q (w 0x263c110821d002f 0x39405a853f061a 0x2dfc31b8793000e 0xb740d6801508de) (w 0xed40b785af02d6 0x5e402d80050056 0xc20a80130ee6 0x4e00680010012))))) (q (q (q (q (w 0xc02d89a100ed 0x43c18683be8037 0xadc1188bf9060a 0xc0bc863b0c6a) (w 0x5c4aa401d83a2 0xc1465f812b012a 0x18dc1188bf91a26 0x1b943568e07056e)) (q (w 0x14fc00e846f0a1a 0x399c3b98179014a 0x105402d818d03a2 0x4c00d87930006) (w 0x2400680010106 0x942954017800a 0x3401580e7018a 0x10ac09d401b8006))) (q (q (w 0x18c40ca401d8006 0x604019801b11d6 0x6340e8801d01ce 0x34000800300b6) (w 0xf0200dc02b000a 0x5c242801b03ba 0x4c0c681d11cce 0x4041802b082a)) (q (w 0x2402d800d000a 0x2dfc2d740138006 0x3401583b5008e 0x3c20a40178006) (w 0x34000832903a2 0x140098017031a 0x26001800900b6 0x5409587a501e1)))) (q (q (q (w 0x27745b08cf30146 0x62c0b78ce90a5a 0x3e001800d0312 0x214680806d0a59) (w 0x4e0e880030056 0x2640fd8bd70255 0x74400980f10bf6 0x14b200ac00f031a)) (q (w 0xc01580850b0e 0x28c3268cf2802f 0x138c10288bd0686 0x1a41f487130016) (w 0xc29681df1cfe 0x5c0788187001e 0x193465d401b802a 0xa0c5f8893511ce))) (q (q (w 0x1bb4005826d06de 0xc00b80f10472 0x6c04983fb1096 0x3c00a801701e2) (w 0x340008003082a 0x105200dc009000a 0x340008003002a 0x6c02d8015800a)) (q (w 0x39b200dc0090006 0xc0b78ce9064a 0x4c01e83de803b 0x105400d801d031a) (w 0x3400080090006 0x21dc2714013800a 0x862968e7f00d2 0x24c0058e8b0dd9)))))) (q (q (q (w 0x4c00b80f10042 0x14004801b082a 0x8e00680010006 0x1c13685471975) (w 0x5c07880210046 0xc20a801300b6 0x14004801b003a 0x1e3bd800d0002)) (q (w 0x418e82d90031 0x260038005001a 0x240c6804907bd 0x105400680011cba) (w 0x2600280070006 0x4600689c90021 0x6ec67989970211 0x22ec65f80a3012a))) (q (q (w 0x81465d852d16c2 0xb7c11a86ed0016 0x3c400a800f00b6 0xfc00184150012) (w 0x1c008802b003e 0x60068001000a 0x600080030259 0x427e800302a1)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h79 h95 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2082819 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4139,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1120 82),Z2045,(R Z2989 u50 50)⟩,⟨Z400,(R u18 Z1293 18),Z2252,Z3493⟩,⟨Z610,Z1490,(R u127 (R u111 Z2422 111) 127),Z3859⟩,⟨(R Z827 u79 79),Z1792,Z2745,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R Z2088 u33 33),(R Z3017 u114 114)⟩,⟨(R u65 Z449 65),Z1341,Z2276,Z3602⟩,⟨Z652,Z1529,Z2476,Z3901⟩,⟨Z961,(R u98 Z1841 98),Z2794,Z4045⟩⟩,⟨⟨(R u65 Z231 65),Z1222,(R u98 Z2152 98),Z3196⟩,⟨(R Z507 u66 66),Z1404,Z2331,Z3670⟩,⟨Z713,Z1551,Z2630,Z3928⟩,⟨(R u82 Z1008 82),(R u34 Z1918 34),(R u63 (R u55 Z2824 55) 63),Z4070⟩⟩,⟨⟨Z332,(R Z1260 u17 17),(R u111 Z2203 111),Z3327⟩,⟨(R Z560 u79 79),Z1438,Z2365,Z3762⟩,⟨Z795,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3955⟩,⟨Z1065,(R u111 Z1989 111),(R (R Z2910 u119 119) u128 128),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4155,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u55 Z1133 55),Z2052,Z2994⟩,⟨Z404,(R u18 Z1308 18),Z2259,Z3559⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2448,Z3864⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z4017⟩⟩,⟨⟨Z141,Z1199,Z2097,(R (R Z3094 u59 59) u64 64)⟩,⟨Z459,Z1369,(R (R Z2302 u47 47) u61 61),Z3616⟩,⟨Z664,Z1534,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3909⟩,⟨(R Z966 u81 81),Z1880,(R Z2801 u114 114),Z4050⟩⟩,⟨⟨(R u65 Z238 65),Z1226,(R u98 Z2160 98),(R (R Z3201 u61 61) u64 64)⟩,⟨Z516,Z1423,Z2337,Z3719⟩,⟨Z719,Z1623,(R Z2643 u119 119),Z3934⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),(R u55 Z2863 55),Z4077⟩⟩,⟨⟨Z345,Z1267,Z2211,Z3339⟩,⟨Z565,Z1442,Z2370,Z3771⟩,⟨Z815,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z3959⟩,⟨(R Z1074 u81 81),(R u111 Z1999 111),(R (R Z2933 u59 59) u61 61),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1158,Z2056,Z3001⟩,⟨(R u1 Z423 1),(R u82 Z1323 82),Z2266,Z3575⟩,⟨Z625,Z1504,(R (R Z2460 u47 47) u64 64),Z3875⟩,⟨(R Z940 u17 17),(R u98 Z1827 98),Z2755,Z4029⟩⟩,⟨⟨Z185,Z1211,Z2109,Z3113⟩,⟨(R Z484 u2 2),(R (R Z1390 u95 95) u123 123),Z2309,Z3632⟩,⟨(R Z670 u79 79),Z1539,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3915⟩,⟨(R u18 Z981 18),Z1894,(R u63 (R u55 Z2808 55) 63),Z4056⟩⟩,⟨⟨Z275,Z1231,Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨Z532,Z1427,Z2345,Z3735⟩,⟨Z723,(R (R Z1631 u31 31) u64 64),Z2647,Z3938⟩,⟨Z1051,(R u98 Z1948 98),Z2897,Z4105⟩⟩,⟨⟨Z372,Z1274,Z2224,Z3417⟩,⟨Z592,Z1453,Z2376,Z3835⟩,⟨Z819,Z1764,(R u55 Z2704 55),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u18 Z1094 18),Z2019,Z2947,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1178 u119 119),Z2063,Z3010⟩,⟨(R u65 Z441 65),(R u82 Z1331 82),Z2270,Z3591⟩,⟨Z638,Z1516,(R u111 Z2466 111),Z3881⟩,⟨Z951,(R u98 Z1837 98),Z2787,Z4038⟩⟩,⟨⟨(R u65 Z221 65),Z1215,(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z495,Z1395,Z2320,Z3641⟩,⟨Z698,Z1545,(R u55 Z2606 55),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),(R u63 (R u55 Z2817 55) 63),Z4063⟩⟩,⟨⟨(R Z296 u66 66),Z1235,(R (R Z2195 u47 47) u59 59),Z3317⟩,⟨Z547,Z1432,Z2361,Z3756⟩,⟨Z791,(R (R Z1656 u95 95) u128 128),Z2680,Z3949⟩,⟨Z1058,(R u55 Z1970 55),(R (R Z2906 u119 119) u128 128),Z4111⟩⟩,⟨⟨Z391,(R Z1283 u81 81),Z2230,Z3445⟩,⟨Z603,(R (R Z1473 u31 31) u61 61),(R u127 (R u111 Z2411 111) 127),Z3848⟩,⟨Z823,Z1780,(R u55 Z2716 55),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u82 Z1109 82),Z2040,(R (R Z2961 u123 123) u125 125),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4140,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1121 82),Z2046,(R Z2990 u50 50)⟩,⟨Z401,(R u18 Z1297 18),Z2253,Z3496⟩,⟨Z612,(R Z1494 u95 95),(R u127 (R u111 Z2425 111) 127),Z3860⟩,⟨(R Z828 u79 79),(R Z1794 u97 97),(R (R Z2747 u119 119) u125 125),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z129 65),Z1190,Z2093,Z3071⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3613⟩,⟨Z653,Z1530,Z2479,Z3903⟩,⟨Z962,Z1850,Z2795,Z4046⟩⟩,⟨⟨(R u65 Z232 65),Z1223,(R u98 Z2154 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R Z509 u66 66),Z1407,Z2332,Z3697⟩,⟨Z715,Z1552,Z2636,Z3929⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),(R u63 (R u55 Z2826 55) 63),Z4073⟩⟩,⟨⟨Z333,Z1262,Z2205,Z3328⟩,⟨(R Z561 u79 79),Z1439,Z2367,Z3763⟩,⟨Z796,(R u98 Z1735 98),Z2692,Z3956⟩,⟨Z1069,Z1991,(R Z2911 u128 128),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4156,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u55 Z1136 55),Z2053,Z2995⟩,⟨Z405,(R u82 Z1316 82),Z2261,Z3561⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R Z2751 u125 125),Z4022⟩⟩,⟨⟨(R Z164 u2 2),Z1200,Z2100,(R (R Z3096 u59 59) u64 64)⟩,⟨Z460,Z1370,(R u111 Z2303 111),Z3618⟩,⟨(R Z666 u79 79),Z1535,Z2525,Z3912⟩,⟨(R Z967 u81 81),Z1881,(R Z2802 u114 114),Z4053⟩⟩,⟨⟨(R u65 Z239 65),Z1227,(R u98 Z2161 98),Z3220⟩,⟨Z521,Z1424,Z2339,Z3722⟩,⟨Z720,(R (R Z1628 u31 31) u64 64),(R Z2644 u123 123),Z3935⟩,⟨Z1021,(R u98 Z1942 98),(R u55 Z2865 55),Z4078⟩⟩,⟨⟨(R Z348 u79 79),Z1268,(R u111 Z2214 111),Z3341⟩,⟨Z571,Z1444,Z2371,Z3773⟩,⟨Z816,Z1746,(R Z2699 u114 114),Z3960⟩,⟨Z1076,(R u111 Z2002 111),(R (R Z2934 u59 59) u61 61),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4160,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1161,Z2057,Z3003⟩,⟨(R u65 Z434 65),(R u82 Z1325 82),Z2267,Z3578⟩,⟨Z627,Z1510,(R u111 Z2462 111),Z3876⟩,⟨Z948,(R u98 Z1828 98),Z2781,Z4030⟩⟩,⟨⟨(R Z190 u66 66),Z1212,(R Z2112 u97 97),Z3117⟩,⟨Z486,(R (R Z1392 u95 95) u123 123),Z2311,Z3635⟩,⟨Z671,Z1540,Z2594,Z3916⟩,⟨(R u18 Z982 18),Z1898,(R u63 (R u55 Z2811 55) 63),Z4059⟩⟩,⟨⟨Z276,Z1232,Z2174,(R (R Z3225 u125 125) u128 128)⟩,⟨Z541,Z1428,Z2356,Z3737⟩,⟨Z777,Z1643,Z2664,Z3939⟩,⟨Z1052,(R u98 Z1950 98),Z2898,Z4108⟩⟩,⟨⟨Z383,Z1277,Z2226,Z3432⟩,⟨Z596,(R (R Z1469 u31 31) u61 61),Z2377,Z3837⟩,⟨Z820,(R Z1769 u33 33),Z2706,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),Z2020,Z2948,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),Z2064,(R Z3013 u114 114)⟩,⟨(R u65 Z443 65),(R u82 Z1332 82),Z2271,Z3593⟩,⟨(R Z639 u15 15),Z1525,(R u111 Z2468 111),Z3896⟩,⟨Z952,(R u98 Z1838 98),Z2788,Z4040⟩⟩,⟨⟨(R u65 Z225 65),Z1216,(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z497,Z1399,(R Z2327 u125 125),Z3649⟩,⟨Z700,Z1546,(R u55 Z2613 55),Z3923⟩,⟨(R u82 Z999 82),Z1905,(R u63 (R u55 Z2820 55) 63),Z4064⟩⟩,⟨⟨(R Z298 u66 66),Z1248,(R (R Z2196 u47 47) u59 59),Z3318⟩,⟨Z548,Z1433,Z2362,Z3758⟩,⟨Z792,(R (R Z1657 u95 95) u128 128),Z2681,Z3950⟩,⟨Z1059,Z1985,(R (R Z2907 u119 119) u128 128),Z4112⟩⟩,⟨⟨Z395,(R Z1285 u81 81),Z2231,Z3452⟩,⟨Z604,Z1478,(R u127 (R u111 Z2414 111) 127),Z3849⟩,⟨(R Z824 u79 79),Z1782,Z2732,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u82 Z1113 82),Z2041,(R (R Z2964 u123 123) u125 125),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4153,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1126,Z2047,(R Z2991 u50 50)⟩,⟨Z402,(R u18 Z1303 18),Z2257,Z3498⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),(R u111 (R Z2430 u79 79) 111),Z3861⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1191,Z2094,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3614⟩,⟨Z654,Z1532,(R Z2487 u128 128),Z3906⟩,⟨Z963,Z1852,Z2799,Z4048⟩⟩,⟨⟨(R u65 Z233 65),Z1224,(R u98 Z2157 98),(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z510 u66 66),Z1413,Z2333,Z3716⟩,⟨Z716,Z1606,(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),(R u55 Z2860 55),Z4074⟩⟩,⟨⟨Z336,Z1264,(R u111 Z2207 111),Z3333⟩,⟨(R Z563 u79 79),Z1440,Z2368,Z3764⟩,⟨Z797,(R u98 Z1736 98),Z2693,Z3957⟩,⟨(R Z1070 u81 81),(R u111 Z1993 111),Z2912,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4157,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u55 Z1142 55),Z2054,Z2997⟩,⟨(R u1 Z415 1),(R u82 Z1319 82),Z2262,Z3572⟩,⟨Z617,Z1500,(R (R Z2458 u47 47) u64 64),Z3873⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1812 34),(R (R Z2752 u119 119) u125 125),Z4025⟩⟩,⟨⟨Z172,Z1202,Z2102,Z3111⟩,⟨Z472,Z1381,(R u111 Z2304 111),Z3619⟩,⟨(R Z667 u79 79),Z1536,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3913⟩,⟨Z970,Z1886,(R Z2804 u114 114),Z4054⟩⟩,⟨⟨Z244,Z1228,(R u98 Z2163 98),Z3221⟩,⟨Z522,Z1425,Z2341,Z3724⟩,⟨Z721,(R (R Z1629 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),Z3936⟩,⟨Z1023,(R u98 Z1943 98),(R u55 Z2866 55),Z4103⟩⟩,⟨⟨(R Z352 u79 79),Z1271,(R Z2220 u123 123),Z3355⟩,⟨Z588,Z1446,Z2374,Z3823⟩,⟨Z817,Z1751,Z2700,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u18 Z1087 18),(R Z2007 u119 119),(R (R Z2935 u59 59) u61 61),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1167,Z2059,Z3004⟩,⟨(R u65 Z437 65),(R u82 Z1328 82),Z2268,Z3579⟩,⟨Z628,Z1513,(R u111 Z2463 111),Z3878⟩,⟨Z949,(R u98 Z1829 98),Z2782,Z4034⟩⟩,⟨⟨(R Z191 u66 66),Z1213,(R Z2114 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨Z488,(R (R Z1393 u95 95) u123 123),(R u111 Z2313 111),Z3637⟩,⟨Z694,Z1541,(R u55 Z2600 55),Z3917⟩,⟨(R u18 Z986 18),(R Z1900 u97 97),(R u63 (R u55 Z2814 55) 63),Z4060⟩⟩,⟨⟨Z287,Z1233,(R (R Z2191 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨Z542,Z1429,Z2357,Z3739⟩,⟨Z789,(R (R Z1654 u95 95) u128 128),Z2678,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1053,Z1958,Z2901,Z4109⟩⟩,⟨⟨Z386,Z1280,Z2228,Z3434⟩,⟨Z597,(R (R Z1470 u31 31) u61 61),Z2378,Z3840⟩,⟨Z821,Z1778,Z2710,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z2021,(R (R Z2959 u123 123) u125 125),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R Z3015 u114 114)⟩,⟨(R u65 Z446 65),(R u82 Z1334 82),Z2272,Z3595⟩,⟨Z650,Z1527,(R u111 Z2470 111),(R (R Z3897 u15 15) u79 79)⟩,⟨Z953,(R u98 Z1839 98),Z2789,Z4041⟩⟩,⟨⟨(R u65 Z226 65),Z1217,(R u98 Z2148 98),(R Z3123 u128 128)⟩,⟨Z498,Z1400,Z2329,Z3651⟩,⟨Z701,Z1547,Z2623,Z3924⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),(R u63 (R u55 Z2821 55) 63),Z4067⟩⟩,⟨⟨Z329,(R Z1256 u17 17),(R u111 Z2197 111),Z3321⟩,⟨Z554,Z1436,Z2363,Z3759⟩,⟨Z793,(R Z1658 u128 128),Z2682,Z3951⟩,⟨Z1063,(R u111 Z1986 111),(R Z2908 u119 119),Z4113⟩⟩,⟨⟨Z396,(R Z1286 u81 81),Z2233,Z3458⟩,⟨Z608,Z1479,(R u127 (R u111 Z2416 111) 127),Z3854⟩,⟨(R Z825 u79 79),Z1789,Z2733,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z1115 82),Z2043,Z2965,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2051,Z2992⟩,⟨Z403,(R u18 Z1305 18),Z2258,Z3553⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),Z2435,Z3863⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),(R Z2749 u119 119),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z139,Z1197,Z2096,(R (R Z3093 u59 59) u64 64)⟩,⟨Z455,(R (R Z1366 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3615⟩,⟨Z663,Z1533,Z2488,Z3908⟩,⟨(R Z964 u81 81),(R Z1875 u33 33),(R Z2800 u114 114),Z4049⟩⟩,⟨⟨(R u65 Z237 65),Z1225,(R u98 Z2158 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z512,Z1421,Z2335,Z3718⟩,⟨Z718,Z1620,(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),(R u55 Z2862 55),Z4075⟩⟩,⟨⟨Z342,Z1265,(R u111 Z2209 111),Z3337⟩,⟨(R Z564 u79 79),Z1441,Z2369,Z3765⟩,⟨Z814,(R u98 Z1739 98),(R Z2696 u114 114),Z3958⟩,⟨(R Z1072 u81 81),Z1997,Z2922,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1156,Z2055,Z2998⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2265,Z3574⟩,⟨Z618,Z1503,(R (R Z2459 u47 47) u64 64),Z3874⟩,⟨Z917,(R u98 Z1826 98),Z2753,Z4028⟩⟩,⟨⟨Z184,Z1210,Z2106,Z3112⟩,⟨(R Z483 u2 2),(R (R Z1389 u95 95) u123 123),(R u111 Z2306 111),Z3620⟩,⟨(R Z668 u79 79),Z1538,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3914⟩,⟨(R u18 Z971 18),Z1888,(R Z2805 u114 114),Z4055⟩⟩,⟨⟨(R Z270 u2 2),Z1229,Z2166,Z3222⟩,⟨Z528,Z1426,Z2343,Z3733⟩,⟨Z722,(R (R Z1630 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3937⟩,⟨Z1038,(R u98 Z1944 98),(R u55 Z2869 55),Z4104⟩⟩,⟨⟨Z353,Z1273,Z2223,Z3375⟩,⟨Z590,Z1447,Z2375,Z3833⟩,⟨Z818,Z1763,(R u55 Z2703 55),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u18 Z1089 18),Z2011,(R (R Z2938 u59 59) u61 61),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),Z2060,Z3007⟩,⟨(R u65 Z440 65),(R u82 Z1329 82),Z2269,Z3589⟩,⟨Z637,Z1515,(R u111 Z2465 111),Z3879⟩,⟨Z950,(R u98 Z1836 98),Z2783,Z4035⟩⟩,⟨⟨(R u1 Z212 1),Z1214,(R Z2116 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨Z489,Z1394,(R u111 Z2315 111),Z3639⟩,⟨Z695,Z1542,(R u55 Z2601 55),Z3918⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),(R u63 (R u55 Z2815 55) 63),Z4061⟩⟩,⟨⟨Z288,Z1234,(R (R Z2193 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨Z546,Z1430,Z2358,Z3741⟩,⟨Z790,(R (R Z1655 u95 95) u128 128),Z2679,Z3946⟩,⟨Z1057,(R u55 Z1964 55),Z2904,Z4110⟩⟩,⟨⟨Z388,(R Z1282 u81 81),Z2229,Z3439⟩,⟨Z598,(R (R Z1471 u31 31) u61 61),Z2379,Z3841⟩,⟨Z822,Z1779,(R u55 Z2712 55),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z1108 82),Z2031,(R (R Z2960 u123 123) u125 125),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1181 u95 95) u119 119),Z2077,(R Z3016 u114 114)⟩,⟨(R u65 Z447 65),Z1337,Z2274,Z3596⟩,⟨Z651,Z1528,Z2474,Z3900⟩,⟨Z960,(R u98 Z1840 98),Z2793,Z4044⟩⟩,⟨⟨(R u65 Z227 65),Z1218,(R u98 Z2151 98),Z3177⟩,⟨Z504,Z1401,Z2330,Z3661⟩,⟨Z710,Z1548,Z2624,Z3925⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R u63 (R u55 Z2823 55) 63),Z4069⟩⟩,⟨⟨Z330,(R Z1259 u17 17),(R u111 Z2201 111),Z3324⟩,⟨Z558,Z1437,Z2364,Z3760⟩,⟨Z794,(R u34 Z1719 34),Z2690,Z3952⟩,⟨Z1064,Z1988,(R (R Z2909 u119 119) u128 128),Z4115⟩⟩,⟨⟨Z399,(R u18 Z1290 18),Z2242,Z3488⟩,⟨Z609,Z1481,(R u127 (R u111 Z2420 111) 127),Z3858⟩,⟨(R Z826 u79 79),Z1791,Z2736,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z1119 82),Z2044,Z2966,Z4138⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
