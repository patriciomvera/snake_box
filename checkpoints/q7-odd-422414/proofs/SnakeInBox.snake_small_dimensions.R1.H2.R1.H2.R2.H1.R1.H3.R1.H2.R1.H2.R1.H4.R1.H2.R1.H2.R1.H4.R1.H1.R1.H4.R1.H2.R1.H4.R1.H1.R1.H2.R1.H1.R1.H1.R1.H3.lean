import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2561523 : Store4 := (node (node (node (node (node (lf 90119) (lf 1450033) (lf 14295916693) (lf 3162467)) (node (lf 1187857) (lf 3825655861) (lf 995415378645057692) (lf 1785946)) (node (lf 120407060603027) (lf 56630687899719) (lf 7315726417) (lf 120407060603027)) (node (lf 7046897705) (lf 14832738507) (lf 3178789) (lf 7046897705))) (node (node (lf 10134610055) (lf 32439284441139) (lf 972895731106496662) (lf 3457393)) (node (lf 3422740499) (lf 11584834534455804051498) (lf 63229100089443) (lf 126457662455886)) (node (lf 103914386186381) (lf 127008023044231) (lf 134156727894226) (lf 103914386186381)) (node (lf 58827831894059) (lf 113813078204559) (lf 3522863) (lf 58827831894059))) (node (node (lf 5033385995) (lf 1089971177462849682) (lf 119311441666201) (lf 3187075)) (node (lf 954862087519248530) (lf 4094074909) (lf 127008761233574) (lf 954862087519248530)) (node (lf 270353) (lf 14564270217) (lf 206715166064696) (lf 270353)) (node (lf 1417261) (lf 114912858284177) (lf 3522881) (lf 1417261))) (node (node (lf 918828892453707914) (lf 16443220149) (lf 990912328639266970) (lf 126453501706256)) (node (lf 1253401) (lf 4094107681) (lf 1630362445917274154) (lf 1253401)) (node (lf 100617059377319) (lf 120410416439435) (lf 3227907) (lf 100617059377319)) (node (lf 1433647) (lf 120410953375891) (lf 3490127) (lf 1433647)))) (node (node (node (lf 1204363) (lf 401455) (lf 16443482325) (lf 3408231)) (node (lf 97316510998665) (lf 3825655849) (lf 6376087639) (lf 100067235512366)) (node (lf 120409073868947) (lf 12027664488512367419398) (lf 202317388120144) (lf 120409073868947)) (node (lf 11342766217) (lf 15906513101) (lf 3309861) (lf 11342766217))) (node (node (lf 13355901063) (lf 11289920815357093109778) (lf 118211594469526) (lf 3359091)) (node (lf 14161191059) (lf 103916399648939) (lf 15705358563) (lf 126458467762266)) (node (lf 8117414157133615939732) (lf 1646665) (lf 2007157) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 114363102445710) (lf 3408183) (lf 102816082665643))) (node (node (lf 10403045515) (lf 4094074931) (lf 50033349713947) (lf 3383707)) (node (lf 47832446984199) (lf 12685107381) (lf 7047274537) (lf 47832446984199)) (node (lf 160532187676712) (lf 58829979623499) (lf 2007229) (lf 160532187676712)) (node (lf 7315267629) (lf 63227757764691) (lf 3227973) (lf 7315267629))) (node (node (lf 43433863536647) (lf 11437260579666835947542) (lf 6241869901) (lf 117657945423896)) (node (lf 119307280507017) (lf 1441185969646010400) (lf 129207851638955) (lf 119307280507017)) (node (lf 127005875314855) (lf 981897982156300426) (lf 3326211) (lf 127005875314855)) (node (lf 11142112670088899641358) (lf 1089988771796639890) (lf 3424599) (lf 11142112670088899641358)))) (node (node (node (lf 2617368583) (lf 401425) (lf 12617996333166656897094) (lf 3391851)) (node (lf 6493974569610265067656) (lf 466969) (lf 6241787937) (lf 113261912113206)) (node (lf 981886983818403986) (lf 127007486189767) (lf 1990771) (lf 981886983818403986)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 3162411) (lf 15637815465))) (node (node (lf 92919001325703) (lf 102816485367955) (lf 5973401673) (lf 3309941)) (node (lf 12013756563) (lf 103366643826858) (lf 1612345848116297798) (lf 12013756563)) (node (lf 1318945) (lf 14027399367) (lf 16443662549) (lf 1318945)) (node (lf 129204227498123) (lf 5436465225) (lf 3391803) (lf 129204227498123))) (node (node (lf 13624369291) (lf 7852236853) (lf 12765570287405265141786) (lf 3506559)) (node (lf 100615582834823) (lf 12685058205) (lf 15638249672) (lf 100615582834823)) (node (lf 12081004712) (lf 12175328519691929477130) (lf 16443613405) (lf 12081004712)) (node (lf 11611234445) (lf 12470512451469814947858) (lf 3211591) (lf 11611234445))) (node (node (lf 96216999387271) (lf 101717107859607) (lf 12839352759550854397980) (lf 113260167282716)) (node (lf 7969714099905612644488) (lf 630857) (lf 129207784521898) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 5436448843) (lf 3514795) (lf 127005875298439)) (node (lf 97318524477583) (lf 6241820755) (lf 3490139) (lf 97318524477583)))) (node (node (node (lf 9597689991) (lf 97318457409680) (lf 119311441748167) (lf 3342701)) (node (lf 7674638256168252850312) (lf 101716906541208) (lf 1585318752055590944) (lf 126456320278586)) (node (lf 51131384569877) (lf 127007083520135) (lf 134706483716307) (lf 51131384569877)) (node (lf 1400875) (lf 12322848423588720623630) (lf 3408175) (lf 1400875))) (node (node (lf 1812062219) (lf 133603213631667) (lf 729161) (lf 3424633)) (node (lf 86321931657363) (lf 1548349) (lf 127008828350631) (lf 86321931657363)) (node (lf 2214830097) (lf 14564335817) (lf 7047159865) (lf 2214830097)) (node (lf 129205167022219) (lf 663629) (lf 3375425) (lf 129205167022219))) (node (node (lf 112709673787531) (lf 16443154611) (lf 120960977617098) (lf 95667175669776)) (node (lf 118209782145159) (lf 516143) (lf 59930565173323) (lf 118209782145159)) (node (lf 30239724199943) (lf 129207314784459) (lf 25636356158) (lf 30239724199943)) (node (lf 15906250925) (lf 118211795902611) (lf 3342667) (lf 15906250925))) (node (node (lf 113811198697607) (lf 101167352135830) (lf 121510733389981) (lf 1490998)) (node (lf 7969822190145161560200) (lf 1745101) (lf 1639370194860736556) (lf 7969822190145161560200)) (node (lf 1384489) (lf 6241787981) (lf 3244303) (lf 1384489)) (node (lf 792729753094504590) (lf 7852499029) (lf 3440993) (lf 792729753094504590))))) (node (node (node (node (lf 141838208024582) (lf 3288719405) (lf 14832836821) (lf 3309923)) (node (lf 82209907429036952849072136) (lf 3825655849) (lf 778331) (lf 1884262)) (node (lf 102814874558603) (lf 56630687948871) (lf 7315726385) (lf 102814874558603)) (node (lf 7046766601) (lf 15906480331) (lf 3195173) (lf 7046766601))) (node (node (lf 11208351879) (lf 32439284424723) (lf 118761685926038) (lf 3482023)) (node (lf 3422773267) (lf 11584834534455804051482) (lf 194620672491619) (lf 128656685744206)) (node (lf 121506572230797) (lf 963883583378350214) (lf 134156727894194) (lf 121506572230797)) (node (lf 58827026554891) (lf 114363102478534) (lf 3162419) (lf 58827026554891))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 119311374647496) (lf 3219847)) (node (lf 1237015) (lf 4094009373) (lf 1908841) (lf 1237015)) (node (lf 88521223381137) (lf 15638012041) (lf 1693417238545760312) (lf 88521223381137)) (node (lf 4094009387) (lf 114912791199944) (lf 3547567) (lf 4094009387))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 120410617757850) (lf 1245208)) (node (lf 84628054252200188107210772) (lf 4094042145) (lf 1630361895557480490) (lf 84628054252200188107210772)) (node (lf 96218610196615) (lf 129206509461643) (lf 3260675) (lf 96218610196615)) (node (lf 25841409253391) (lf 133605092909203) (lf 3162451) (lf 25841409253391)))) (node (node (node (lf 9799024774) (lf 3288719377) (lf 16443416725) (lf 3424615)) (node (lf 114910844559501) (lf 3825655833) (lf 6376087631) (lf 102266258800686)) (node (lf 120409073868939) (lf 12027736546106405347334) (lf 202317388120112) (lf 120409073868939)) (node (lf 15637749927) (lf 14027432077) (lf 3326245) (lf 15637749927))) (node (node (lf 13356032135) (lf 102816619602099) (lf 1777753) (lf 3391859)) (node (lf 10403111059) (lf 103916399648923) (lf 16242229475) (lf 128657491050586)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 7852679253) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 113813011087502) (lf 3424567) (lf 129204361732267))) (node (node (lf 11476787339) (lf 7852171315) (lf 12765570287955625001034) (lf 3408255)) (node (lf 10256632912558071889926) (lf 103916399599773) (lf 860233) (lf 10256632912558071889926)) (node (lf 1417385) (lf 58829979639883) (lf 1941725) (lf 1417385)) (node (lf 7315365933) (lf 63228026216531) (lf 3293509) (lf 7315365933))) (node (node (lf 9961593089371192508422) (lf 11437260579666835849238) (lf 6241869853) (lf 119856968712216)) (node (lf 119307280490633) (lf 1441185969645944864) (lf 129758144512202) (lf 119307280490633)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 3350935) (lf 100617059360903)) (node (lf 11142112669538808283150) (lf 1089990970819895442) (lf 3473751) (lf 11142112669538808283150)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 12617996333166656897046) (lf 3441003)) (node (lf 7674566190327676371080) (lf 101717107974297) (lf 5973352481) (lf 119858981978166)) (node (lf 981886983818403978) (lf 113812943986823) (lf 1666395641519816786) (lf 981886983818403978)) (node (lf 12416524425) (lf 1695823) (lf 3244331) (lf 12416524425))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 5973401625) (lf 3342709)) (node (lf 14161240211) (lf 103366643826842) (lf 1612345848116297766) (lf 14161240211)) (node (lf 2214830105) (lf 14564270279) (lf 16443662517) (lf 2214830105)) (node (lf 102816082649227) (lf 5436465225) (lf 3522875) (lf 102816082649227))) (node (node (lf 13624500363) (lf 12416622771) (lf 121510733439131) (lf 3539327)) (node (lf 118207768879239) (lf 12684992669) (lf 15638249640) (lf 118207768879239)) (node (lf 1368103) (lf 120410416455883) (lf 16443482301) (lf 1368103)) (node (lf 15906218155) (lf 12470512453668838203410) (lf 3260743) (lf 15906218155))) (node (node (lf 113809185431687) (lf 100617327796375) (lf 14832853205) (lf 117658213859356)) (node (lf 7969822190145161576596) (lf 178126521466952) (lf 1941613) (lf 7969822190145161576596)) (node (lf 819750800968704134) (lf 6241755211) (lf 3547567) (lf 819750800968704134)) (node (lf 96218744414351) (lf 7852433491) (lf 3244381) (lf 96218744414351)))) (node (node (node (lf 10134560903) (lf 97318457376912) (lf 119311441748119) (lf 3285391)) (node (lf 7674638256168252833928) (lf 1531963) (lf 1585318751787155488) (lf 128655343566906)) (node (lf 103914654638235) (lf 127008023109831) (lf 134706483716275) (lf 103914654638235)) (node (lf 32438747504683) (lf 12322848423588720590862) (lf 3440943) (lf 32438747504683))) (node (node (lf 2885804043) (lf 133602945163411) (lf 729113) (lf 3449251)) (node (lf 117108257235091) (lf 4094124085) (lf 127558852821190) (lf 117108257235091)) (node (lf 270365) (lf 15638077641) (lf 206715971502168) (lf 270365)) (node (lf 837765199746654346) (lf 663625) (lf 3440961) (lf 837765199746654346))) (node (node (lf 112710479093899) (lf 12685090997) (lf 990912328639266970) (lf 100065222246416)) (node (lf 819738705199775878) (lf 4228341815) (lf 58830516477995) (lf 819738705199775878)) (node (lf 56628540203047) (lf 120410282221707) (lf 3162371) (lf 56628540203047)) (node (lf 12684992653) (lf 133605361361107) (lf 3359055) (lf 12684992653))) (node (node (lf 783705509597364358) (lf 101167352037526) (lf 14832853149) (lf 1523770)) (node (lf 1269787) (lf 14228750536) (lf 15906726093) (lf 1269787)) (node (lf 3288670247) (lf 7315529805) (lf 3490065) (lf 3288670247)) (node (lf 96768768688270) (lf 14564368595) (lf 3473761) (lf 96768768688270))))) (node (node (node (node (lf 1138823) (lf 3288719401) (lf 16443449557) (lf 3342691)) (node (lf 82209907429036952849055752) (lf 3825655833) (lf 778327) (lf 1917034)) (node (lf 120407060603019) (lf 56630151012359) (lf 7315529777) (lf 120407060603019)) (node (lf 11879653543) (lf 13758980237) (lf 3227941) (lf 11879653543))) (node (node (lf 13355835527) (lf 63225878470707) (lf 972895731106496662) (lf 3506545)) (node (lf 10403094675) (lf 11584834534455803985946) (lf 194621209362531) (lf 119861129461846)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 134156727763122) (lf 6936696433977169445004)) (node (lf 10994520702001000833034) (lf 936862535504150670) (lf 3326259) (lf 10994520702001000833034))) (node (node (lf 11476770955) (lf 1482805) (lf 119311240331416) (lf 3416479)) (node (lf 47832447000599) (lf 11658617006051033448476) (lf 860263) (lf 47832447000599)) (node (lf 10805805208) (lf 8560262142083443769480) (lf 2007277) (lf 10805805208)) (node (lf 7315234859) (lf 114912656949392) (lf 3178821) (lf 7315234859))) (node (node (lf 43433863553039) (lf 1499191) (lf 1810525) (lf 100065759117336)) (node (lf 84122774184073) (lf 3825606689) (lf 130307900334283) (lf 84122774184073)) (node (lf 127005338443943) (lf 129207314768011) (lf 3285391) (lf 127005338443943)) (node (lf 11142112670088899674150) (lf 133605361344659) (lf 3293523) (lf 11142112670088899674150)))) (node (node (node (lf 1105927) (lf 401453) (lf 9003002018649834406036) (lf 3457383)) (node (lf 114910844559497) (lf 466997) (lf 6376054863) (lf 113261375242286)) (node (lf 837755303000948874) (lf 12027736550504451858438) (lf 202317387923504) (lf 837755303000948874)) (node (lf 12416589993) (lf 15906611405) (lf 3162407) (lf 12416589993))) (node (node (lf 7305658333200028598407) (lf 100617462112403) (lf 729175) (lf 3424627)) (node (lf 12013723795) (lf 103916399583387) (lf 16242262243) (lf 133055537627226)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 7852679221) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 1712209) (lf 3473719) (lf 102815948431499))) (node (node (lf 13624270987) (lf 4094107701) (lf 12765570287955625000986) (lf 3441023)) (node (lf 100615582834835) (lf 12685107373) (lf 860201) (lf 100615582834835)) (node (lf 1482921) (lf 12175256455500821782538) (lf 1941693) (lf 1482921)) (node (lf 11879686315) (lf 63227757748243) (lf 3342661) (lf 11879686315))) (node (node (lf 96216999387275) (lf 11437260579116744491030) (lf 6241820701) (lf 126454038577176)) (node (lf 119309428007061) (lf 1441185969377509408) (lf 129758144512170) (lf 119309428007061)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 3449251) (lf 127005875364007)) (node (lf 97318524510375) (lf 1744981) (lf 3490135) (lf 97318524510375)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 12617996333166656798742) (lf 3457387)) (node (lf 7674638247921714299016) (lf 101717107875993) (lf 1585318752055656528) (lf 126456051843126)) (node (lf 981886983751221386) (lf 127008023060679) (lf 1666395641519816754) (lf 981886983751221386)) (node (lf 15637881001) (lf 43435743043599) (lf 3309867) (lf 15637881001))) (node (node (lf 110511187435657) (lf 133602810945683) (lf 729173) (lf 3252619)) (node (lf 14161436819) (lf 103366643761306) (lf 1612345848116068390) (lf 14161436819)) (node (lf 2214830105) (lf 15638012103) (lf 134706416484532) (lf 2214830105)) (node (lf 129205167055019) (lf 663631) (lf 3277117) (lf 129205167055019))) (node (node (lf 7453250302387237781643) (lf 12685058227) (lf 121510733373595) (lf 85771570872336)) (node (lf 118209782161559) (lf 516155) (lf 15638003880) (lf 118209782161559)) (node (lf 30239724216359) (lf 129206509478091) (lf 134156258083004) (lf 30239724216359)) (node (lf 12685025453) (lf 120410953392339) (lf 3162443) (lf 12685025453))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 121510733455517) (lf 126454307012636)) (node (lf 7969822186296669536392) (lf 1679561) (lf 7315742797) (lf 7969822186296669536392)) (node (lf 1035923583082487942) (lf 7315497035) (lf 3383707) (lf 1035923583082487942)) (node (lf 792729753094504590) (lf 5704933397) (lf 3318163) (lf 792729753094504590)))) (node (node (node (lf 11208302727) (lf 97318323159184) (lf 118211661586583) (lf 3375473)) (node (lf 1204243) (lf 33539064487979) (lf 1585317652275527712) (lf 117661569302606)) (node (lf 121506840682651) (lf 118211393151111) (lf 134706483585203) (lf 121506840682651)) (node (lf 58827026571307) (lf 114912858300615) (lf 3457327) (lf 58827026571307))) (node (node (lf 5033287691) (lf 133603213598867) (lf 5973286937) (lf 3506553)) (node (lf 99516339658901) (lf 4094124077) (lf 127558852821158) (lf 99516339658901)) (node (lf 2214797329) (lf 14027399305) (lf 206715971502136) (lf 2214797329)) (node (lf 1053937981860438154) (lf 663569) (lf 3473729) (lf 1053937981860438154))) (node (node (lf 95118293082253) (lf 12416622741) (lf 120960977617050) (lf 113259361976336)) (node (lf 963853893275631750) (lf 4228309039) (lf 1630362445917470794) (lf 963853893275631750)) (node (lf 10847144907794660253702) (lf 129206375243915) (lf 3187075) (lf 10847144907794660253702)) (node (lf 15906349229) (lf 133604958691475) (lf 3408207) (lf 15906349229))) (node (node (lf 927820697673220230) (lf 100617260679318) (lf 14832803997) (lf 1687630)) (node (lf 50031738724379) (lf 1630279) (lf 15906726061) (lf 50031738724379)) (node (lf 3825541159) (lf 7315628109) (lf 3277079) (lf 3825541159)) (node (lf 96768768655502) (lf 14832804051) (lf 3490145) (lf 96768768655502))))) (node (node (node (node (lf 1204359) (lf 3288719377) (lf 14564368533) (lf 3359079)) (node (lf 114910844559503) (lf 466999) (lf 778319) (lf 1982578)) (node (lf 120409073885339) (lf 56630687883271) (lf 7047094321) (lf 120409073885339)) (node (lf 12416524455) (lf 14832771277) (lf 3260709) (lf 12416524455))) (node (node (lf 11208417415) (lf 11289668611578937106450) (lf 118761685827734) (lf 3539313)) (node (lf 12013707411) (lf 11584834533905444192282) (lf 133606435250403) (lf 126458199326806)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 133605831098546) (lf 8117288054694580748428)) (node (lf 10994736881380184383498) (lf 114363102478478) (lf 3359031) (lf 10994736881380184383498))) (node (node (lf 13624254603) (lf 3825639475) (lf 1794139) (lf 3359103)) (node (lf 47832446984211) (lf 103916399665309) (lf 7047274569) (lf 47832446984211)) (node (lf 10805805200) (lf 1663051) (lf 2007261) (lf 10805805200)) (node (lf 4094042157) (lf 1728595) (lf 3195205) (lf 4094042157))) (node (node (lf 43433863536651) (lf 11437260579666835947558) (lf 6241869909) (lf 113259898847256)) (node (lf 119307280507029) (lf 1441185969646010416) (lf 130307900137643) (lf 119307280507029)) (node (lf 100616656707719) (lf 1053962173398221003) (lf 3293443) (lf 100616656707719)) (node (lf 11142112670088899674126) (lf 981902380739747986) (lf 3359063) (lf 11142112670088899674126)))) (node (node (node (lf 1543626759) (lf 401449) (lf 1761367) (lf 3359083)) (node (lf 114910844690577) (lf 466985) (lf 6241853521) (lf 126455514972206)) (node (lf 981870491076804746) (lf 118211393167559) (lf 202317119488048) (lf 981870491076804746)) (node (lf 11879653513) (lf 15906480269) (lf 3211559) (lf 11879653513))) (node (node (lf 84122371432583) (lf 133602945179827) (lf 5973401625) (lf 3277173)) (node (lf 14161207443) (lf 102816351084699) (lf 1892455) (lf 128658296356966)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 1675403390463148084) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 5436465229) (lf 3522871) (lf 129205167038635))) (node (node (lf 11476885643) (lf 7852204085) (lf 12765570287955624935450) (lf 3473791)) (node (lf 118207768879251) (lf 12685107357) (lf 128108608430249) (lf 118207768879251)) (node (lf 1482925) (lf 12175328513094859710474) (lf 1810621) (lf 1482925)) (node (lf 12684992683) (lf 63228026183699) (lf 3162439) (lf 12684992683))) (node (node (lf 113809185431691) (lf 101717107957927) (lf 6241755165) (lf 1277980)) (node (lf 6789122479188201341064) (lf 1441184869865881632) (lf 129758144315562) (lf 6789122479188201341064)) (node (lf 127005338427527) (lf 1053962173398212746) (lf 3482023) (lf 127005338427527)) (node (lf 97318524510351) (lf 5973385299) (lf 3391835) (lf 97318524510351)))) (node (node (node (lf 4764917767) (lf 97318457409704) (lf 12617996332616565440534) (lf 3244397)) (node (lf 7674638256168252850316) (lf 101717040857256) (lf 1585318752055656480) (lf 128655075131446)) (node (lf 1286173) (lf 118210990497927) (lf 1666395090623021106) (lf 1286173)) (node (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 3359023) (lf 8560118009301034123400))) (node (node (lf 1138699) (lf 102816619585683) (lf 5973385241) (lf 3375481)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 1612345298024710182) (lf 7748434236364146507923)) (node (lf 2214830097) (lf 13490512009) (lf 7852597305) (lf 2214830097)) (node (lf 129204361715851) (lf 5436465169) (lf 3350935) (lf 129204361715851))) (node (node (lf 86321394720907) (lf 12148170901) (lf 120410684874907) (lf 1179664)) (node (lf 118209782145171) (lf 516151) (lf 1925227) (lf 118209782145171)) (node (lf 56628540153895) (lf 113813212455051) (lf 778303) (lf 56628540153895)) (node (lf 11879686285) (lf 133605092925651) (lf 3244363) (lf 11879686285))) (node (node (lf 113811198697611) (lf 101167352135846) (lf 14832853197) (lf 1425454)) (node (lf 7969822190145161576584) (lf 1745097) (lf 7315742765) (lf 7969822190145161576584)) (node (lf 1035927981128999046) (lf 5167996941) (lf 3211535) (lf 1035927981128999046)) (node (lf 96768768688294) (lf 7852466261) (lf 3375457) (lf 96768768688294)))) (node (node (node (lf 13355786375) (lf 1466419) (lf 118761685926086) (lf 3441009)) (node (lf 1812127763) (lf 32439015923739) (lf 1859683) (lf 119860592590926)) (node (lf 103914386186389) (lf 127007486173319) (lf 133605898215603) (lf 103914386186389)) (node (lf 32438747488267) (lf 114912858300559) (lf 3506479) (lf 32438747488267))) (node (node (lf 2885902347) (lf 837769598330101906) (lf 119311441764505) (lf 3539321)) (node (lf 117108525703317) (lf 4094124061) (lf 127558852591782) (lf 117108525703317)) (node (lf 270361) (lf 15638143177) (lf 206715971371064) (lf 270361)) (node (lf 1053944578930204810) (lf 114912858316945) (lf 3506497) (lf 1053944578930204810))) (node (node (lf 112710479126669) (lf 16443187381) (lf 120960977551514) (lf 119856431841296)) (node (lf 963870385950048390) (lf 4094107697) (lf 1630362445917470762) (lf 963870385950048390)) (node (lf 10847144912192706764806) (lf 129207314800843) (lf 3195139) (lf 10847144912192706764806)) (node (lf 8707709976289488486540) (lf 133605361377491) (lf 3457359) (lf 8707709976289488486540))) (node (node (lf 927837190347636870) (lf 1515577) (lf 14832738461) (lf 1753174)) (node (lf 102814874558611) (lf 56630151028807) (lf 130307833036972) (lf 102814874558611)) (node (lf 3825541129) (lf 14027432139) (lf 3522841) (lf 3825541129)) (node (lf 96218677297294) (lf 16443416787) (lf 3514795) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1962358c3df083d 0xe5a32cc2110412 0x1ad61da86b3890e 0xd5435bc33905f5) (w 0xe9a35cc3ab0752 0x2a35dc3ab0662 0x109c1f186bd81a6 0xd5417d830f083e)) (q (w 0x196428746bf86c6 0x181c25886828d83 0x1964287861d0aea 0x1b1632486068d87) (w 0xefc36184c50d05 0x12c0db83a7075a 0xc6c17e80cf0016 0x108c24f84ef063a))) (q (q (w 0xbec1aa84eb0a32 0x10ac2a28531061e 0x1b1e21d866c8d87 0xaca364c6490b71) (w 0xefc1d346cb8156 0x1702367c0750d9b 0x10ec33145c18ae6 0x18e2361c6c30da3)) (q (w 0x1b562dd86d38c76 0x143c31c863b0c3d 0x13ac35f86d08daf 0x10ac361841f0a32) (w 0xbb2361c5310a8a 0xce422246d98422 0x13ac1d18519083e 0x12ea36dc5310a8a)))) (q (q (q (w 0xf8c00546dd894e 0x107c21380210dbf 0x1b8619d833f0752 0x2c1aa804b09dd) (w 0x1ae406780d305f6 0x1b8e20f84290882 0x1afc372c44105f5 0x1b8c28c84eb06aa)) (q (w 0x165a35fc5310a8a 0x131434746e38c92 0x165c31c81e70a86 0x16e42dd85750ada) (w 0xb5c344459785da 0xa442cb468985b2 0x1a2432c8663027e 0x1e4039802304fa))) (q (q (w 0x14a435c841b00c6 0x18e431d85f88b2f 0x196629f85f98936 0x195c26282110a1d) (w 0x150a30fc61f0d06 0x1a0c33184c50522 0x1a26262853a8a87 0x187c2b686390a85)) (q (w 0x6c1a283ad0782 0x14740058597084e 0x12ec361852907c6 0x14c41aa82fb0dc2) (w 0x66435f86db06c6 0x2a2cbc54509da 0x1ae4056861f8042 0x165c20f84290a4e))))) (q (q (q (q (w 0x1afc36d83630a62 0x15d432385588b2f 0xb5c370c6370c73 0x1a0433c85430906) (w 0x1b9e32486368a87 0x8400580d70a85 0x146420f84290d72 0xd8c1af8597094e)) (q (w 0x14c429486bf0db6 0x19242fb45438d86 0x17dc32486468b2f 0x1afe24d86b98ab2) (w 0x12c436dc6c50c6d 0x1982374c4c50d12 0xef432b46eb877a 0x172c2fa85888ddb))) (q (q (w 0x1832377c2f30292 0x1bce25b86f18ade 0xbf429486e90d05 0x1514275849f0636) (w 0x150c18782fb06aa 0x2a2a1c5310d86 0x6ac01181730476 0x62c19d81510752)) (q (w 0x1b0e18884c10976 0x169a37ac6e10d11 0x150c33f46e78dce 0xeac025861e8a87) (w 0x1be61af84588def 0x135237dc27f04f1 0x62c26a46fd8676 0x150e2a186848dff)))) (q (q (q (w 0x2a380c0210751 0x1ada381c021009a 0x1c1e1d4870586fe 0x191c384c6490c39) (w 0x1c361e082fa8e17 0x1aec193470f877e 0x12c25387118756 0x141b184ef09d6)) (q (w 0x50414386588e27 0x1ba432cc6610d2a 0xefc13e842d090a 0xe9c24f851b075a) (w 0x9417d835509d6 0xc7c189802b0052 0x2c298852905fa 0x1ba62a2840f0e26))) (q (q (w 0xeac1d483550e19 0x18d430b470d80e6 0x52427c85850c2f 0x13e430b85c88e2b) (w 0x17fc2bd461785e6 0x1c5e0da81fe8af7 0x56c0f2471982d6 0x1b5e36b86888e37)) (q (w 0x1c762628211077a 0x1c7e068816b04f5 0x1c8621685290e39 0x121439086eb0d7d) (w 0x13aa375c141085a 0x15141af84590a32 0x1e438c47218a8e 0x196434786990e33)))))) (q (q (q (q (q (w 0xb6416a83bd0e3a 0x14a4242842d0dd6 0x1c4c00586e90e1a 0x19662988545081e) (w 0xac2347c6e30c39 0x196432b46eb8472 0x1c4c00586e90e1a 0x1a142a28543081e)) (q (w 0x1b0c26a46598a62 0x130427685270316 0xf9c32c84a70976 0x1c8429985310dd2) (w 0x150c20786850e26 0x15f406546598a8a 0x5c18585d30aca 0x121421684110826))) (q (q (w 0x174e10482ec8acb 0x18dc2ba85e70ac9 0x9fc14c80e10a7a 0x6ac0b9826504f2) (w 0x62c1e380af02a2 0x12ec26085270986 0xbec19483110d86 0x12bc25384eb06aa)) (q (w 0x14cc29883930a52 0x1c2a2840f0e26 0x1bd22b2c683013a 0x12142b2842d0a52) (w 0x194632885588acb 0x19ea361c6e10a7d 0xb54374c677036a 0x9e22b2c56505b2)))) (q (q (q (w 0xa1c3368695019a 0x1a2429f827f0522 0x121416a842d0dc2 0x129c28d82b10cf6) (w 0x14a432c856509da 0x1a142a285430a92 0x150e06984268a37 0x9da2b2c7070755)) (q (w 0x19660b484bf032a 0x1a02344c4c50d81 0x6840f344838906 0x1b8633b867b0d83) (w 0x1a2e16c82d50d15 0x126c383c5390a1d 0x16e42fb861d05da 0x1c4e0b784be8e1b))) (q (q (w 0x168a38ec23d0015 0xa1c13345a38c82 0x814266850a8e43 0xcc419c84268e47) (w 0x181e38486068e4b 0xaca393c16d0979 0xa540774729859e 0x1cb62ff85fc8e57)) (q (w 0x188c2ef472f8b7e 0x17862ff85e08bbf 0x15b42d547318b3e 0x16ae24486808adb) (w 0x2a16dc2db0cf5 0x16c2399c0ff0206 0x15ac2e645b18c8a 0xe8a39ac58b05e6))))) (q (q (q (q (w 0x19342ac47378636 0x11dc1a9845e8c9b 0x1b9621f86e48e73 0xd9439dc3e50015) (w 0x1cfe2b7859c8e7b 0x4423a0c5bd03d2 0x19fa088c1130012 0x169a089c67d091a)) (q (w 0x18ec2f4448d8c92 0x179e32485e68bd3 0x14fc20a87438c6e 0x1674311864e8e8b) (w 0x1d1e0f4859d8ab2 0x9f22d0c5730b41 0x11dc17d474982da 0x15c42fe84988e97))) (q (q (w 0x1d362e282f28ae3 0x15ae0a4856b0b15 0x162e0d9807703fd 0x9bc005804903fd) (w 0x6a415a82b10162 0x1d4616b86788e9f 0x1d4e159804f0561 0x7da3aac1b30015)) (q (w 0x6d42774757836a 0x16a62d885a88eb3 0x176a3adc4a709d9 0x1d7e2fb875d8c92) (w 0x19142f747618736 0x1d8e18783a88bdf 0xea41d1804d00f5 0x1d9e20a867e8ecb)))) (q (q (q (w 0x11622d5c5ab0cfd 0x5b425f476986c2 0x1db60b681fe8ed7 0x156417586c90c8d) (w 0x19ec2c5800a8d93 0x1dbe16c86768b17 0x1a0c3b8c4c50969 0x1dcc303850e8ee7)) (q (w 0x19fa3b9c683098a 0x12843424485890a 0x7ea3bbc6870eeb 0xf6421147798366) (w 0x8dc13c477b887e 0x15bc310477d819a 0xbdc17c83c48eff 0x1e0e324860e8f03))) (q (q (w 0x9023c2c31f0751 0x1e1e15882b50162 0x242316c63b0c59 0x183a3c4c0450096) (w 0x1924314460f8e12 0x192618e802c8c53 0xd123c5c06f0015 0x18dc2a04345832a)) (q (w 0x94c12d82b28f1b 0x1e460e681508f1f 0x6f23c9c18d02a1 0x1e5615982b7039e) (w 0x16043cbc6410ab5 0x68c3ccc1490006 0x14ac29f479b833a 0x1e7e21d853e8f3b))))))) (q (q (q (q (q (q (w 0x7aa315c6450c55 0x156c00147a18342 0x169c134455b8aba 0x157631b821f0aea) (w 0x6fa2bac0290751 0x169e0ff81fd039a 0x2a3d1c1ff0ced 0x89415347a58156)) (q (w 0x15cc2d947a78aae 0x16ce145879e8ae7 0x13c23cfc56f0b59 0xeaa3d4c04f00a2) (w 0x13427847ab86be 0x82c28747ad8096 0x13142a047af877a 0x176e38485da8f63))) (q (q (w 0x19f22b7c56f0b79 0x120c1af8709890e 0x15be2b786208f67 0xef4287462185da) (w 0x1d2e239874a8f6b 0x101429a47b788b2 0x1eee084845c8f73 0x7ea30ac6230c29)) (q (w 0x7ea311c1cf03aa 0x96429a47bd830a 0x99c3cf860c8f7f 0x1382306c557096e) (w 0x1914308479f8342 0x19161ff83e88c23 0x79a3e0c5730541 0x82c3d7868f8d1e)))) (q (q (q (w 0x178e32085e28f87 0x1b622eac6410ba9 0xf7c23146d98aae 0x182e31d860a8f8b) (w 0xbea31dc31b0755 0xac21447c7861e 0x100c17d47c9804e 0xe1c39284230f97)) (q (w 0x1f3e18783a28f9b 0x10a23e8c14f0439 0x52c14c47d3863a 0x86c0a582188fab) (w 0x86e2d482688433 0x16a628786070969 0x1432270c61509c1 0x61c0ba468f8d1e))) (q (q (w 0x9f43ecc2790faf 0x1e9c112821a8fb7 0x1e5c2e2421b8aae 0x1e622e2c2f30006) (w 0x148a110c2210446 0x8e413e4797893e 0x1f7613f82768f4f 0xc8a3efc239056d)) (q (w 0xef424d47e18666 0x18962ff86248fc7 0x108a3f2c18702a1 0x1b942a147e787be) (w 0x1fa620485208a87 0xe8a3f5c3db08ba 0x36400547ed86be 0xe0422e47ef81ae))))) (q (q (q (q (w 0x8e429347f188c6 0x1fd611682788fe7 0x192a3fbc6b9092d 0x1fe62ac844b0bde) (w 0x1fee19d8331097d 0x117422c805106d5 0x96428e85348ffb 0x10ec2fc85408fff)) (q (w 0xe1c22f45f9898a 0x7ec1d3804f1003 0x10a2401c36100ee 0x1ef40ff48058636) (w 0x14402483a68f7b 0x202627d84ea900f 0x148a2fec6250bf9 0xfdc39a46258472))) (q (q (w 0x13f40a847358292 0x126c3af83969017 0x203e1da8508901b 0x126a408c1b90fbd) (w 0x192c2ac43b18762 0x204e0e981ba8c97 0x20560b3829504f5 0x15022e6c5cd05e5)) (q (w 0x205e26284b10db6 0x165e32385970929 0x17b2303c6070961 0x6e438e45ed8bfe) (w 0x20662b986528c8f 0x2a153c559054e 0x170c2d7481b86c6 0x156413486530b5f)))) (q (q (q (w 0x107c0148422903b 0x208609f87f6903f 0x208e1d380250745 0x1f4c18e80210755) (w 0x209e1da850c904b 0x9dc13c802702e9 0x93e127852e9053 0x12c2385c70b0ab1)) (q (w 0x63413d482b898a 0x20be014827c905b 0xbca418c1690979 0xac19145c98b92) (w 0x1302419c4bb097a 0x1bfc2604835863e 0x8c1d446ff8976 0x172e2e582f2906f))) (q (q (w 0x15620e4c1c90c2d 0x1d8424d45978b2e 0x17c62ff85f08ec3 0x15622ffc10b08c5) (w 0x2fc20648199032 0x13ac0298368881b 0x2064151483989da 0x20ee056800a9033)) (q (w 0x1dea41ec31b083d 0x34440a477b819e 0x1c8616b8720902b 0x2032370c68b0dc1) (w 0x159c001480d890e 0x15a62b480028acf 0xa2afc55f0005 0x158c00145618ac2)))))) (q (q (q (q (q (w 0x158e2c081488007 0x5222c0c5830291 0x161c0a445838b0a 0x5262c481488b0b) (w 0x1562179c5c705e5 0x193c2ac45878ca6 0x15fe2e1857e8ab3 0x173a2c4c6410c01)) (q (w 0x19042c645c38c82 0x164632085908b1b 0x16022afc6430abd 0x190c17945818c86) (w 0x158631a856085e7 0x17222c1c6350b05 0x186c00145c78c6a 0x161630d85848007))) (q (q (w 0x159a2e4c5f50bc9 0x17d42e545678bea 0x16962db85a48b97 0x1ffa2b4c5b70ad1) (w 0x5c411f45b787fe 0x179602781bc8b9f 0x9ea2fac6390b71 0x1d0c209460182a6)) (q (w 0x16bc134461b8a7e 0x19061fe87e88c6b 0x190e29183ff0a4d 0xf9a327c5ef0c95) (w 0x65426a4653816a 0x1fa62fa82ec8e87 0x1b5617686d50a81 0x2a3cbc21f0f2d)))) (q (q (q (w 0x170417447ff82e2 0x186e062861a907f 0x2a420c5f505d1 0xa2c30d48438046) (w 0x211612d81508c37 0x15be176856f0a1d 0x10a2423c3030961 0xd2c2254849804a)) (q (w 0x1fe61a587f89097 0x165a426c0130619 0x11fc17d4597876a 0x127c28b484f88fa) (w 0x14c41eb840c90a3 0x107c05783ea90a7 0x17243014855884e 0xe5a1e8c4a507a2))) (q (q (w 0x13aa2e4c399109a 0x93c2a04603894e 0x14c41eb8520849f 0x93e127853a909b) (w 0x148a29dc0d5084d 0xe0c1b548578a66 0x216e168815090b3 0x11c62e385f308e1)) (q (w 0xe6c1cb803d06a1 0x21761c280928be7 0x1424287837d0391 0xbf421341c9898a) (w 0xdf41b984dc90bf 0x218618a841e86e7 0x218e26083350979 0x20e2432c1070565))))) (q (q (q (q (w 0x219e25386030702 0x902434c321084d 0x21ae15b82b504aa 0xbb2436c5430015) (w 0x40c15a486f8b72 0x2a439c1b910e3 0xfa243ac0d3019e 0xf9a43bc45f0166)) (q (w 0x104243cc3690012 0xc5442a487b8606 0xdac22f487d85ee 0x220611c827690ff) (w 0xbea441c2cd02a1 0x1d3223ac47908ea 0x19422f9c5f30baa 0x176c28645718ae2))) (q (q (w 0x12ec0158172910b 0x94c1214887897a 0x1ada444c27d04f6 0x1e4a35bc403070e) (w 0x21dc22c488b83aa 0x223627d82fa90ef 0x2022447c10108b9 0x424005480986b2)) (q (w 0x193431685129123 0x225611b827c9127 0x54244bc03301ed 0x54244cc2d105a6) (w 0xf2c43d489b8456 0x22761c382fa90f7 0x24244fc2390565 0x96c44148a180ba)))) (q (q (q (w 0x148432985229147 0x229618d84ba8ca7 0xbea43bc35310ed 0x1c0421348a786aa) (w 0x1bc1d54701863a 0x1d342ea834e9153 0x21de17c8876869f 0x117a130c2610565)) (q (w 0x5c18548ab88ea 0xe9a185c4130822 0x22b61b184f10096 0x2da457c5b70aa9) (w 0xe7422c48b18176 0x22d61dc82f29167 0x15aa45bc2f70901 0x12ca45cc20d041e))) (q (q (w 0x1f2a0abc4c902ae 0xd8c1d344c98702 0xf8c06b84229177 0xf940848462917b) (w 0x1b361aa86cc917f 0x110a460c3550745 0xe9a461c2f505f2 0x8f415b48c580f6)) (q (w 0x232610f8516918f 0x12c2318c5cb0c61 0x5c441a432f865e 0x223e1f2888e9197) (w 0x23360b8831f097d 0x20f2467c3fb07d5 0x234618d8427015e 0x234e05980ab1009)))))))) (q (q (q (q (q (q (q (w 0x235625d833f0dfd 0x15aa46bc38905f5 0x141c17648d9851a 0x1b4c2dc849b0a82) (w 0x194432686390e5a 0x17f62fe850e8a0f 0x104a46dc3bd0fc6 0xf2c20848dd8796)) (q (w 0x238638e82b291bf 0x8a22d2c5a50b99 0x15cc15242298b46 0x168e26286d6854b) (w 0x1b5e0a9849f0965 0x238e19f819109a9 0x239601380af0015 0x10a421582fd0ec1))) (q (q (w 0x13c23b0c4870846 0xfec2b248e7894e 0x23a63e9831d084e 0x23ae16582c702a1) (w 0xada476c7c7084d 0xad2477c2b504aa 0xfec29048f1820e 0x1c40fe48f3880a)) (q (w 0x23de0da82b491eb 0xeaa479c4a711e5 0xfec1f348f980ee 0x1ef40bb81fe91f7) (w 0x23fe01581fe91fb 0x240622f80b308b1 0x1e32481c1650979 0x104c26189058bce)))) (q (q (q (w 0x24261bf836c920f 0x13c4276838306d1 0x1d7e3af83989217 0xaca127c631049d) (w 0x3fc0944631847a 0x131436a490d859e 0x1b6c25a46d58412 0x29409746db8a82)) (q (w 0x5940fb40a58256 0xad405882b0921f 0x244e18882fa9223 0x19da48ac0490015) (w 0x54c0ad89178b4e 0x10a417e83a10c1a 0x121408b810d0156 0x120c22b870906c2))) (q (q (w 0xa6c3d986850942 0x6843d143a1844a 0x30c010821b0332 0x40400587c90fa6) (w 0xd8407d83a10cde 0x1b94331828b08ae 0x1214241870906a6 0x1e8a10dc7b30d0a)) (q (w 0x10142aa86d5055a 0x10ac38485570aca 0x184c36987b08743 0x841d084f309ba) (w 0x4d43e4831d0fa6 0x41c3dd866f0016 0x10ac250821b0cf6 0x115c22a8361068e))))) (q (q (q (q (w 0x198c14587b30d0a 0x120c38483530dca 0x30c31a4135890a 0x2c2d987d30c7e) (w 0x148410f80b10a52 0x12a409a86870a4e 0xd843d98557095e 0x1b94331828b08ae)) (q (w 0x1214241870906a6 0x15042ae8524826b 0x159425684c3080a 0x1f2401084c1097e) (w 0x234c18d80c30016 0xa2c09a8683100a 0xd8422b86e50cc6 0x12142ab87b306a6))) (q (q (w 0x4d621584830e12 0xe2427781990f85 0x19dc17d84ad0986 0x1c9426084bf0cae) (w 0x1cc03c83df07aa 0x2c41280210046 0xc6c1d580630092 0x12142ab88d30e6e)) (q (w 0x235a10dc4830e12 0xe863f684eb0e4a 0x4e413d827f0da9 0x41c0ad866f0cf2) (w 0x19dc10586e103d2 0x8c03980790cae 0x1a0c2ab83ab00c6 0xe8434284270856)))) (q (q (q (w 0xf5410d83df0956 0x1c24241831d0fa6 0x13142874455890a 0x1a0c371820b0c3a) (w 0x195c33b821b08aa 0x1adc039807908be 0x109c41183ab075a 0x120c3848485063a)) (q (w 0x1314303868888ab 0x2c02483ab05fa 0xf141c3845f1202 0x120c38484850e4a) (w 0xef404081e108aa 0x1243a5845e8abb 0xe8c1d3830f00f6 0x120c38484850aba))) (q (q (w 0x1ee04081e108aa 0x86c39288010789 0x120c38484850e6e 0x1f3440388c48abb) (w 0xf122d9c45908c6 0x22b427587250712 0x2c255807b0eee 0x1a0c2d983e107be)) (q (w 0x1c2424280810aba 0x1ee0f084550906 0x157621487cd1165 0x120c17d83d50f6d) (w 0x36433c45b3890a 0x117405581350016 0xd841ce841f0d6e 0xf54384855d0b66)))))) (q (q (q (q (q (w 0xf04241848505f6 0x120a2aec709077e 0x1c2424287cf0f6e 0x1bc1d345b38aba) (w 0xe92303c55d0e12 0x16ca306c31d00e6 0x16ce242848307c2 0x18342d986070015)) (q (w 0x16ce2ae8709090a 0x181e18e80730751 0x1172309c74b08b9 0x7a231ac2fb0806) (w 0x1a0c37184bf02a6 0x82417686d50b72 0x1f263f784848f87 0x1d433b813f0f85))) (q (q (w 0x19e4145856500c6 0x110419f86630f92 0x155c20f84290856 0xbdc24185b306c2) (w 0x1f0e2428709061e 0x2a3e7c7c90cf1 0x12143e183e10c0e 0x1c2424183610aba)) (q (w 0x4d43e7455d8b66 0xd84242841f0852 0x1ec23e1c7090906 0x12c436286370df6) (w 0x12a44268777098a 0xf54211842b095e 0x1a0a3e7c483090a 0x4d433c87cf0636)))) (q (q (q (w 0x2c05580b10846 0x11743e182fd063a 0x157417d874b07aa 0xd841a987b3090a) (w 0x157638484830b66 0xeac35b804908b5 0x19da22dc3610746 0x1e400545b383fa)) (q (w 0x8422a47cf80ee 0xbec1c488ac88ab 0x121418e830f0016 0x20063d9870909d6) (w 0x1be43f686b7083d 0x1be418787b68df3 0x200437b83a0904b 0xf7c1ea84ab09e2))) (q (q (w 0x12143d9882507c2 0x1d4a1d0c4830e12 0xbac28b82b9043e 0x189c30e85c10c52) (w 0x1a261d686890aae 0x1a1a37bc2590481 0x60c39a46898d12 0x1ebc27a84f70496)) (q (w 0x144c28b8083093a 0x15ec396861d09be 0x167c37186110c56 0x19ec37081a10b32) (w 0x19bc09c820b0d12 0xbec232847b0652 0x12433b873908be 0x18c22a800b00ee))))) (q (q (q (q (w 0x1c241d183ab075a 0xf1c342855d0cae 0x1ddc34383d507c2 0xe84242848307be) (w 0x160c2eb4083895e 0x60e279850c8273 0x10742ae807b0cad 0x1dca03dc4850106)) (q (w 0x200c0ff820102a6 0x1ec33b8807075a 0xbec22f804f0092 0xc74187800b0e96) (w 0x12bc384808305fa 0x120c24283d507c2 0x138c307850e80f7 0x7f40cc8201098a))) (q (q (w 0xeb439288e503fe 0x1ddc34280790752 0xd1c25783a107be 0xc3c1f083610016) (w 0x1ec1a983d505f6 0x20e24284830e12 0x155c148843b0da9 0x198c09e80830cee)) (q (w 0xbec005830f0a86 0xf5403d835306c2 0x195c384848507c2 0x108a03dc4830aba) (w 0x4d418e80838f4a 0x1da422c845d0f86 0x4d62418709090a 0x10a40a982fd0b51)))) (q (q (q (w 0x198c33c80d504f6 0x1b6413f8291050e 0x84428786270b82 0x12141de84c50282) (w 0x1ee03d855d0cae 0x2c05685470a49 0x15944528021095a 0x4d43a58473067e)) (q (w 0x1be422d87c90cf2 0x1a0c18d8805107a 0x120c242870900f6 0x1ecc25688d4826b) (w 0x1c2403d86830636 0x92e241848507be 0x1cdc10d86b708bd 0x1a0c38484850496))) (q (q (w 0x92e09a848300f6 0x1b8c277861d0305 0x229410581e9095a 0x1fec19d867702a6) (w 0x2c17d804b00ee 0x11541d680630e72 0x155c39b83ab0436 0x1a0c18d855d0cae)) (q (w 0xf7c1f0870900f6 0x120c242813507aa 0xbec47288628307 0x1ecc1a98361095a) (w 0xf5412584270306 0xc6c241813507be 0x1214384807b0d06 0x4d6467842680f7))))))) (q (q (q (q (q (q (w 0x118c22f83fd1139 0x148412c823e8307 0x24241d4421b8a4e 0x108c19983248497) (w 0xf7c29343a18852 0x148412c852688ab 0x8fc293425987be 0x21aa12cc3df04b2)) (q (w 0x1fc431a445b8366 0x12160b6827a8907 0xe9c18d805311f9 0x62c0b9449d8752) (w 0x109a0b9c4bb0982 0x157618e87d307f6 0x160e278881309d5 0x60a2ccc31b0981))) (q (q (w 0x167e1d583a70662 0x145a2d4c31b02e5 0x90c13c45d7878e 0x22240ba814d030e) (w 0x16462c885628c1f 0x99a31ac5a103c9 0x18443044689844a 0x217a36cc4b709c6)) (q (w 0x9426046f98856 0xc5424147098046 0x117a241c4290846 0xa4260473588f6) (w 0xfa41fe845e8ee7 0xff41f445ff8bfe 0x1f0e05785248f67 0x13c2356c4a10d59)))) (q (q (q (w 0x195a3e4c4ed0706 0x143a032c67d00ca 0x1d7c24d47d3876e 0xed41cc475f876a) (w 0x200e09d866e9003 0x16523e0c7c10b0d 0x204e0d285958ace 0x210a16dc2db0cf1)) (q (w 0x20960fd81f70092 0x6a4421c2b51222 0x19fa44ec15110bf 0x22b6215842d0846) (w 0xa4c3b788831139 0x1d4416a867b052a 0x5440ea874e913b 0xc0c34148b3800e))) (q (q (w 0x1d74256839b0e12 0x1f8c1a385f709de 0x19fc45681410ebe 0x9403185570852) (w 0x1d7e03c867d076e 0x114e22983fd07d5 0x7fc3af85b70aaa 0x5ac06886570472)) (q (w 0x7643a782130562 0x19ec44e88b3039a 0x1d44149829505aa 0x7340ea82b50ede) (w 0xa54149889d02a2 0x1d3e16a867b0ea2 0x1a1a3afc1a902a1 0x34413e489d8a46))))) (q (q (q (q (w 0x9bc14b48b382d6 0xb2137c18704a6 0x218c19148c5863e 0x242625384c0919f) (w 0x7da48cc25b0561 0x1e1a48dc18d030e 0xff41f3491d859a 0x6ac27e84ec923f)) (q (w 0x6a431182b49243 0x246612989189247 0x24960c6818703e9 0x249e09e83bd0bf1) (w 0xe821cbc34b072d 0x84c0a8492987c6 0x118c3f8836a9257 0x24b60b5827c86d7))) (q (q (w 0x1302497c4a10d29 0x6d44854931893e 0x24ce48d81509217 0x42423180b50565) (w 0x24d61a3834b0d02 0x23d249bc16f03f9 0x2c0a8893982c6 0x2a49dc1a90366)) (q (w 0x7ec49ec07100da 0x9c0fe493b9276 0x76442f493f8042 0xb34158485f83ba) (w 0x14c27549418472 0x12cc341494389da 0x251e1da8498928b 0x8244a4c4c50a15)))) (q (q (q (w 0x253601a80f09297 0x158a478c2cf11e1 0x144086494f8b86 0x1ec16b8820821b) (w 0x254e103865692a3 0x113a4aac34b0d01 0x41c22e49578696 0x256e19f84d492b3)) (q (w 0x68426f495d832a 0x15642ef86b492bf 0x122c005823b05b6 0x180c340834706ba) (w 0x149c32384fb1012 0x180a35ac4a70f92 0x4b21aac35509f6 0x3f4150866f0572))) (q (q (w 0x1a2c32582a70b62 0x6dc02780450cf6 0xd8c27881990c8e 0xf7434085ab0016) (w 0x87c32083db0802 0x221a1eec4a70c86 0x16ae0a581ab09aa 0xf74320c5310a41)) (q (w 0xc7c188835505f6 0xda21aac4a70636 0x19f417e84470d6a 0x120c34043dd86aa) (w 0x594431832307ba 0xd5425381510376 0xcd42d543dd80a6 0xf740a581ab110e)))))) (q (q (q (q (q (w 0x8d411d80b1015a 0xcd62538007016a 0x8fc26a819504f5 0xda417c86530a66) (w 0xc8441980290056 0x14c19a800b0632 0x190211fc4a706aa 0xf7617d83db87b6)) (q (w 0x2c18c823f06b2 0x8fe02984a7066a 0x129c1ac87eb05f5 0xef4216880c866b) (w 0xe1404a86570282 0x64419a836906fe 0x7c0a8867f1066 0x6bc19083190e12))) (q (q (w 0x8fc119871d055e 0xd5433e82fd094e 0xf9a11fc053068e 0x1b7a19ac323000e) (w 0xd6419a44838642 0x1cec41c433585f6 0x120c19a82f50632 0x14c11f85270c86)) (q (w 0x8fe1aa84a709ce 0x148219ac73d10f1 0xc5418c83350a8a 0x1f24276835505ee) (w 0xf7419ac4a7047e 0xd66253823f0f92 0xda4002884d0645 0x1f2419a82fb06b2)))) (q (q (q (w 0x8fe1aa84a7047e 0x180c44684a71099 0xebc1274335847e 0x1dfc31b85090766) (w 0x10cc20885eb0bce 0xf1c20080f50cc6 0x14c426a8521032a 0xa444683ed11e6)) (q (w 0x20cc19184c3003e 0x1a0424583350cfe 0x19f417e84a70a22 0x8fc30184f306aa) (w 0x180c1ed888c803f 0x7e00f84a7047e 0x79403282010129 0x19dc345859d03d6))) (q (q (w 0x1eb40db81b9008a 0xcc411f84f10332 0xc541aa8113066e 0x129c00f886302a6) (w 0x2c42a8846080cb 0xc8e1f285210a4e 0x3d433184330c35 0x149c1e388e50152)) (q (w 0x59433c8583047a 0x14cc0a8818702d2 0x129c278860303a6 0x2c19186530a52) (w 0x218c33f811300ca 0xccc18a8319066e 0x8fc301801f05ee 0x215a00fc355094e))))) (q (q (q (q (w 0x5cc0a88065845e 0x62c00281b70362 0x7c36e84a70982 0x2c0b781ba8227) (w 0x148429180b50466 0x74c0a881b18a66 0x1b7425384c10316 0x6c211fc113003e)) (q (w 0x7c25384c1029e 0x173c00541b18226 0x1c11d81728633 0x20e218cc4c10632) (w 0x135c26a82f50a36 0x149c1f28523047e 0x6bc08981ab0632 0x13040c581b102a2))) (q (q (w 0x8fe00f86dd094e 0x1b8c18cc61d0f69 0x25432b820b03ca 0xcec1a1800b0e12) (w 0x19dc34584d5047e 0x7340e881ab035e 0x66408981b102a2 0x13040c581530986)) (q (w 0x44e00f86dd094e 0x15ac21b86330a5d 0x1c8c2a0853d0406 0x12343bf86370a16) (w 0x198c14582670b5a 0x7840b9802701ea 0x5ce33c84c102a6 0x8041db80950cad)))) (q (q (q (w 0x18e430e850b0a12 0x11c340867d0916 0x2c39e87ad06c6 0xb6c0b9867702de) (w 0x8bc119825304ae 0x14cc2908523043e 0x54419d8343048a 0x144427e84d511aa)) (q (w 0x1b74260818b0986 0x13b427984f1003e 0x202a0b9c4a70226 0x1b74260818b046a) (w 0x129c08984ed003e 0x14cc405417382e6 0x44c27681730a46 0x7c36e84c10316))) (q (q (w 0x14408a401f894e 0x128437985588227 0x10b421d866882e7 0x80e06b800a8363) (w 0x7da105c4a90a4d 0x2b412142358096 0x54211fc27b04ee 0x35433f42db82c2)) (q (w 0xcd603b849c8647 0x1a1a11ac23503f9 0x62c0fe4355803e 0xdb435d43598322) (w 0x50432b43af85ea 0xf76023806087b7 0x114a1f2c0bd01f1 0x122446e44378166))))))))) (q (q (q (q (q (q (q (q (w 0x118606c892c88a7 0x21ea241c43f10a5 0x1419a448d8916 0x127616c86d4866b) (w 0x237a241c47d0905 0x121c40044898912 0x151624389468a63 0x165a22dc00908b5)) (q (w 0x122c3fc4583890e 0x16ae15f86c88b2f 0x21220e9c1d309fd 0x5ac44445ad8042) (w 0x17ae0e586ee8b9f 0x209230dc4a10965 0x218c26a4641809e 0x241420a4647897a))) (q (q (w 0x1ad603a83a88d17 0x15d236ac0770015 0x8b413b457580f2 0xc0c3b586828dbf) (w 0x131435746e385fa 0x1c8e46784c08de7 0x1cee00283630e21 0x3d239ec34b09c5)) (q (w 0x2ee05d80b707f6 0x108a3dac1b51085 0x2ac08747eb87fe 0x200603a80948ff3) (w 0x9d2405c04900f9 0x35413c480d82c2 0x212619186629067 0x43a2dac5850b69)))) (q (q (q (w 0x214e48882b500a2 0x19fc3418777108d 0x21e6262853c908f 0x148243dc2330d0d) (w 0xf7c40f488787be 0x233e083845e911b 0x8ac0b0892b1275 0xada46ec27904f6)) (q (w 0x149434348df900e 0x1df438f800a91e7 0x241603881fe8e3f 0xada495c6eb0d0d) (w 0x9ea496c2790156 0x9c13c49478052 0x9e24b0c2391102 0x258e01381671136))) (q (q (w 0x12ac24287030ed9 0x217c3ac84ed1282 0x1c0e16a867b036a 0x1d1242fc8b90b99) (w 0x6543b5843305fa 0x1e3c29484a902a2 0x2ac33f85250a4e 0x24fc00580d7015e)) (q (w 0x155c11c87a70186 0x6cc0d481b50ea2 0x9fc16a867b0ede 0x1a2a3a2c74f0cc6) (w 0x35c061867f0866 0x130c00582fd112a 0x155c25e87090982 0x198c13f82d50cf6))))) (q (q (q (q (w 0x2ac3c7468b8e9e 0x226c13e893f0016 0x1d440d481b302a2 0x25063b782d50cf6) (w 0x179c4b2c6370f61 0xacc2a7845c92cf 0x10cc4b384530d02 0x2bc05580c30cfe)) (q (w 0x9fc11b889501ae 0x1a0c343874f0cc6 0x6cc0fe84ad0d16 0xb5433d81b50ea2) (w 0xdaa4b4c7450ede 0x12342088681078e 0x6d43a885570dc6 0xb5433d876f0366))) (q (q (w 0xf1c214448d8cfa 0x145c314896492d7 0x7f410f802512d6 0x2c49f816b08c2) (w 0x1dbc16a867b0366 0x19ea314c75104fe 0x1ec249ac2d5126a 0x14ac2d247b184fe)) (q (w 0xb5428b8513044e 0x144e1d5867c844f 0x138c17e8347126a 0x18dc3628783096e) (w 0x7cc0a8825b0f62 0x18a44b4815302c2 0x6d434281a90332 0x1d443b782d50cf6)))) (q (q (q (w 0x169439386828b4b 0x6d428884ad0ea2 0x16963b782d50cf6 0x54c0b686c51289) (w 0x6542a089410c6e 0x9fc3b787510986 0x12a412f8522926b 0x1d140b0816d02a2)) (q (w 0x6a40da87510472 0x1d1616a867b0ede 0x1a0c3bb89350b49 0x19ec0da875102da) (w 0x1696288876f05aa 0x18241a4862b044d 0xf8425b86d90d02 0x109c21182fd078e))) (q (q (w 0x1ddc2d2842b087a 0x544341809d048a 0x5840b682710016 0x66416b815302d6) (w 0x6d434281b30352 0x198c3b782d50cf6 0x89e3a885110e9e 0x24fc012842b084d)) (q (w 0x1ddc4b4800b0c52 0x12b40fe868b0d06 0x6d43a881b3044e 0x14443b782d50cf6) (w 0x9f4157848c844f 0x2c3e78967127e 0x25044b48433032a 0x1d440fe868b0d06)))))) (q (q (q (q (q (w 0x1d3c331827f0366 0x19ec0da8511095a 0x89c33f876f05aa 0x1b8c1a385128693) (w 0x1e0c25b84e305fa 0x24d43d886370d8a 0x7cc34187770866 0x1d441a4815302da)) (q (w 0x19ec0da86850332 0x1d3c331876f05aa 0x7ce113867f0a22 0x108c21483330f95) (w 0xd26399866e844f 0x7ce3a281f30d0d 0x1dbc158827d03da 0xa6221ec2d50cf6))) (q (q (w 0x19ec3a782998456 0xfd4238448d85aa 0x104c24b83790232 0x17e417780e308a6) (w 0x17042bf85e70e5a 0xc0431f86370c7a 0x1a0c3bb88170f62 0x155c34384ad0982)) (q (w 0x198c09f843304fe 0x241c3b540e38e9e 0x215c29284a9078e 0x7f4219820101c6) (w 0x118401080290cfe 0x9c40a8800b04be 0x6cc0da80ab0186 0xac4159843d0352)))) (q (q (q (w 0x155c3b788a3091a 0x198c13f82d50cf6 0x7cc0fb40e38e9e 0x38c3b7818d030e) (w 0x466230820281c7 0x9ea071c0e30ea1 0x188a0f9c0230042 0x80e15882b70092)) (q (w 0x24b2138c2c91105 0x19ec3a8823701c6 0x8448a43f585aa 0x1dbc0b082708867) (w 0x38c16a867b04ee 0x1b432b443d8ea2 0x804108847183ea 0x144e3d68716891b))) (q (q (w 0xa442bfc0d50cc5 0x1b1417788470b4b 0x1f4c313861d0b82 0x7fc0368657026e) (w 0x162c33e848d0a26 0x19ec33783f5000a 0x12ac3a8816105aa 0x1ef209bc683098a)) (q (w 0x4dc177c00b03e6 0x584071827b07ea 0x13cc44241378ea2 0xbf41db87590736) (w 0x1dac32b804d095a 0x85433e800b0e4e 0x1f3c01082010322 0x4dc3b6890f00c6))))) (q (q (q (q (w 0xb5433d855704f6 0x1d440b083f501c6 0xae416782cd1136 0x19ec21e87510472) (w 0x7cc005413785aa 0x4de09b876e876f 0x13c444d805105dd 0xfd43a880e30e06)) (q (w 0x4dc16a867b056a 0x10cc24242ef8ede 0xfd43a880e30eda 0x38c02483b68867) (w 0xc6432b43b78ea2 0x9cc25988dd0d8a 0x8041db81ff02a6 0x13141778777104a))) (q (q (w 0x1dbc21986830956 0xac415a83f501c6 0x19ec3a881370dd6 0x9c3d2413785aa) (w 0x13c157827704f2 0x1d4407182d50cf6 0xd6444d42ef826e 0xc660b581f304ee)) (q (w 0x2c1dbc2370565 0x1d44071831907eb 0x19ec3b781b30352 0xc66177813705aa) (w 0xb5433d83b70ea1 0xa4449342ef85de 0x7f444d82150cae 0x2c0b581f304ee)))) (q (q (q (w 0xc64393868305de 0x38c2ab871f0cc6 0x12b40d981a90ea2 0xb5433d876f036a) (w 0xd1c23142ef826e 0x58416481508633 0x1d4407182a904ee 0xbbc09b876f0352)) (q (w 0x9e2177c2d50cf6 0x5b413b43b781ae 0x5b4472820a8867 0xbbc11c888104f2) (w 0x19ec3b781b3036a 0x4dc3a880e305aa 0x12c02983a681c7 0x82e06c827a826f))) (q (q (w 0x1a12177c90f0ced 0x10f6343801f803e 0x24ca246c22504d1 0xb2415945579232) (w 0x98613086248b17 0x1a422f3c1a91221 0x2a2fcc6a102b6 0xb543444609846a)) (q (w 0x3f607e866e8c47 0x18a60f387310731 0x117231ac6350b0d 0x18f61ef87f1044e) (w 0x1a2619883390d61 0x252a345c2d51031 0x1e5a310c2090c42 0x14f439084b30a52))))))) (q (q (q (q (q (q (w 0x1ac6369856d0c16 0x1e4a362c23310ad 0x6bc37546d38352 0x1b8e10482ea8db3) (w 0x9e2381c96304f5 0x1f0a38fc23b0f86 0x63410b47219076 0x24c0c782168e4f)) (q (w 0xa1c3f44731812e 0x149611c85248e8b 0x1d3e05a80ad0845 0x4aa3b5c14f0fa9) (w 0x58c0fe476f88ca 0x1e0e45c863282c7 0x5423cbc03b034d 0x13c23d2c213042a))) (q (q (w 0x1e5c0f447b186ca 0x10e41d8479783ca 0x1f0e288823e8763 0x18223e5c16f1069) (w 0x1826242816d127e 0x7940f3801102bd 0x3fc11882b282bf 0x121405682768fa7)) (q (w 0x540ae46098c12 0x12f41ac8646802b 0x80e0d982028fab 0x4923f4c0ff0015) (w 0x3fc159481780ae 0x158c2c6815e9033 0x20d614a815082bf 0x185a423c0730f09)))) (q (q (q (w 0x6dc0fd461786fa 0x1de6036877890af 0x7f2441c0790b4d 0x2392442c07902d6) (w 0xa942c348a386c2 0x149c32183e6854b 0x7d60a981f48c87 0x158a42fc3b910bd)) (q (w 0x554133458d8b1a 0x6843e042898512 0x16e417347c185aa 0x1eb4027859e91bb) (w 0x5b430447ad89e2 0x241e25085168c13 0x20c2487c0cd0015 0xfdc2974831832a))) (q (q (w 0x1aa1fbc53d0a82 0x138a2b0c5610af2 0x15e6250864b0c22 0x9de12a825b04ed) (w 0x3c23cfc34b0f3d 0x6cc438433d867a 0x245603c81fc90e3 0x19da496c079126d)) (q (w 0x16d41624825904a 0x16d601980f4858b 0x7fa482c1b51209 0xed432e493380f2) (w 0x84c0fd465d877a 0x199249bc1a9126b 0x198a332c2870522 0x5840fe40c5818a))))) (q (q (q (q (w 0x8243644941842a 0x1c2e385850e928b 0x243a3a3c15b0e8d 0xa1c32d496381a2) (w 0x14c273885892cb 0x2166104882689cf 0x17f61da85fd0a89 0x174a4b3c049021d)) (q (w 0x17324b4c5450e5e 0x8fa236c46f08da 0x2364174423f82d2 0x9fc13d48d988da) (w 0x19e4143884092d7 0x1cc0b888c49083 0x174a462c02f01a2 0x17409545f58bea))) (q (q (w 0x14003810e92db 0x25be0d784ec821f 0x25c60a8889b0b15 0x25b24b9c05f024d) (w 0x294089496d85a6 0x2fc09341138722 0x25de05e80ee92eb 0x225a4bcc18904f5)) (q (w 0x8bc4194897852a 0x8243a2497b8526 0x206611b881892fb 0x3cc0778341109d) (w 0x25fe02b80928683 0x1a2a089c1130255 0x50432a4981844a 0x8e434341418276)))) (q (q (q (w 0x1ffe3ff84a89307 0x2616143842d0a81 0x3ca4c3c2870d21 0x4ec3384989817e) (w 0x80403180968ce3 0x1e7e3cf86849317 0x17124bcc97901ed 0x56c30d45c58792)) (q (w 0x11262248516931b 0x1a3a370c6e10d09 0x198a347c19909e6 0x10ec333413f827e) (w 0x264617e84be931f 0x125c24c83b5131d 0x195c09e86629327 0x26561fc824e827b))) (q (q (w 0x1afa4cbc0210f4d 0xe0402a4999876a 0xc6c46a84269337 0x22a61b188a8933b) (w 0x1cda4cfc6fd0751 0x1bf441e887d1146 0xc6c45288d50dfe 0x53411f46ff8c8e)) (q (w 0x228e18d8426847f 0x1e324d0c1b909e1 0x268e262878d8c72 0x1ee63dc87eb0a69) (w 0x26523f5c3df0d0d 0x1bd431b83b90776 0x131431c86bf0fee 0x26962f68452932b)))))) (q (q (q (q (q (w 0x1eba3fac0cd0fe9 0xac0ba47af898a 0x1c2e262870a934f 0x26a60b481910979) (w 0xa8a3e9c2c70fa5 0xb5415042a385aa 0x1b0616a86c08543 0x18e21cbc48b072d)) (q (w 0x2b436549ab85aa 0x98611582608d97 0x1c821d8c4870761 0xb743a34487800e) (w 0x1d1e16e897c8e43 0x1d12153c2d5054d 0xb54152474585ae 0x16ae16a85aa854b))) (q (q (w 0x1232420c0e31081 0xb642e9448d85aa 0xa2616e82888ba7 0x1882245c48b12ad) (w 0xb644b4462185b2 0xff417c887e92af 0x4d243fc36b07d2 0x195209ac5ad004a)) (q (w 0x236a32ac65f08d6 0x14ac377465f898a 0x1bbe0a982748a57 0x1d5a46dc9a50ca1) (w 0x8dc005475782c2 0x25f60b6864692d3 0x182433b49a58cee 0x26740c586fe935b)))) (q (q (q (w 0x116237fc8a50b32 0x218417d499d87be 0x26be4a486a890c3 0x26c634180e30de9) (w 0x195a4d9c94102a1 0x14b4295465f8cbe 0xbf40a987708a57 0x2c11b83b6936b)) (q (w 0x215e0368856876f 0x7924dbc2910939 0x1f643d349b98412 0x35c3ed47d98472) (w 0x1f5c44a49bb846e 0x1d9a3bec0cd0efa 0x24023b3c0c301aa 0x2d4444490186be))) (q (q (w 0x1c2c34149bd84fa 0x27061048493137f 0x1894321855308bd 0xacc15b84a900a6) (w 0xb344b845539022 0x206400549c3856a 0x220240cc2cf10e2 0x1240a88161124a)) (q (w 0x1bac15b82c9059a 0x154a492c2390366 0xa542da45538472 0x270c0d689708b6b) (w 0x154e004855292e3 0x12744e1c2910cc5 0x13cc2aa49c58d06 0x19da4e4c94b138f))))) (q (q (q (q (w 0x1ce417d49c5938a 0x1b444e249cb861e 0x236c34049c5827e 0x154c46dc6870cfe) (w 0x38c06189c501aa 0x273e15c8944939b 0x27342ff8053056a 0x154c00480e30cee)) (q (w 0x252a2a9c9c501aa 0x187423582c50396 0x1a0431c87f70d92 0x1274146828f0412) (w 0x6643008634893b 0x1b2415c8601856a 0x19dc1048971052a 0x154e07189c50aa6))) (q (q (w 0x154c3bec77d0015 0x11944e44553938a 0x1bd43fb861d0a52 0x127433b49718c72) (w 0x38c341810b0536 0xae44b8449d8aa6 0x271424e877c8aa7 0x180413f85f4893b)) (q (w 0x19dc19189cf0412 0x127421689c501c6 0x25e42da81468beb 0x25ac3104147852a) (w 0x15540a384f302ea 0xfac21b85b70802 0x19fc3ed84230556 0x42c19187d90d06)))) (q (q (q (w 0x51e33b80090206 0x51c00589bb0cfd 0x1274215842d0bea 0x160c33e4147938a) (w 0x119442786bb1382 0x14c022804b0256 0x19bc16782b507ea 0x4ec09880e30cee)) (q (w 0x40c3374045828e 0x4ec1a480448557 0x154c4a24045828e 0xc8e03788ba828f) (w 0xd26147828d0bd5 0x1c342e9894b0772 0x18e44a285b90c3a 0x51c21a84390412))) (q (q (w 0x1276427896c828f 0x154e0498731006a 0x16d610486390e19 0x38c33b81470d05) (w 0x213c4ba82fa8bd7 0x1bc2a983c1077e 0xed44df455380ae 0xf6c33785530cfa)) (q (w 0x19dc104813b027e 0x154e07185eb0262 0x213c4b6885b0251 0x3ba2fac033006a) (w 0x17d2300c0b90286 0x33430086218172 0x2c09f83db0cde 0x1314098878d04fe)))))))) (q (q (q (q (q (q (q (w 0x4ec341870b0926 0x19dc2a982090bd6 0x13640e4455381c6 0x1144226848f0a12) (w 0x136621c8435098a 0x75401a884f0aa9 0x13cc04b80930e62 0x18743858949075a)) (q (w 0x201c35045eb8c72 0x16d43bec3ad076a 0x38c2a98677028e 0x2c405587da828f) (w 0x51e0a385530016 0x1a0c4d885290bd5 0x82409f83db0222 0x1140a381310cee))) (q (q (w 0x154c024804301c6 0x17ae4e086768b6b 0x4ec2da81050cdd 0x38c2a981470bd6) (w 0x11341f9834e8b6b 0x404340434f889e 0x6841a7800b0cde 0xeec2f882a5033e)) (q (w 0xb8424883b50772 0x26c44d1870b0ca2 0x17ac2da86830cf6 0x4ec33b820901f6) (w 0x38c0228553028e 0x51e1398470808b 0x1a94339846b0a89 0x22e4236434f8d3a)))) (q (q (q (w 0x9fc16d827a889b 0x8442dc814705d2 0x6cc36486390402 0xb6e1008234828f) (w 0xae416482cd028d 0x51e0d982b5056e 0x15ac36481cb1291 0xa341fc85cd1172)) (q (w 0x18744d186f5051e 0xeec34184718c72 0x154e35f87f70772 0xbb4128878307ed) (w 0x144413f853d05d2 0x1dc40a9888904f6 0xbf434185b5898a 0x10ec33f857f084e))) (q (q (w 0x242a9842b085a 0x182c31c86370b72 0x1ec20a3c1470c9a 0x38c0a34553836e) (w 0x182c2da4147808a 0x18e432685b90c6e 0xee41dd84708b6b 0xd3a238c6bf0fee)) (q (w 0x1ab4355434f8e22 0x127c26c85130f4e 0xbf43b8882b02a6 0xd3c2118427078e) (w 0x10ac216843b1092 0x18742f8860b08e2 0x18e4328864d0bee 0x11ac3be8570869f))))) (q (q (q (q (w 0x42c1a786750d52 0x12402880fb0206 0x109c17e85b4869f 0x10b421d867f1092) (w 0xd3c34184710856 0x51c004804501c6 0x54413f880c828f 0x162c15c82cd05d2)) (q (w 0x19a411b83f5121e 0x9fc1db434f8016 0xd3c1fa82b905d2 0x16e4238842d0876) (w 0xeec46c434f8c72 0x1afc3fb85b9041a 0x20ca1dbc6390d92 0x10b436386a7052a))) (q (q (w 0x54433a8179076e 0x162c15c82cf059a 0xd3c005823707ea 0x109c4da89bc82f3) (w 0x2c06b88bd115a 0x11c4215842d0cfe 0xd3e341864d0c16 0x51c02280e302f2)) (q (w 0xede11b82b682f3 0x22b423844d9836a 0x1a9c21687f688e3 0x108c21587f68a27) (w 0x1aa433a846b0a26 0x2ac08480ff08e2 0x38c0a3800b0166 0x38c0a3834f02f2)))) (q (q (q (w 0x5e640c8802828f 0x95c09888171005 0x236a1a7c24304aa 0x11ec22e4471885a) (w 0x104c23883c70a27 0xf6c1a782790186 0x16d633f842d1006 0x127c24a83730391)) (q (w 0xfcc12785210772 0x1d9c2098301078e 0x14a421684c50186 0x23ec4c4424f8a22) (w 0x542180c5210ca6 0x19423d837392da 0x584259849f0602 0x16d4127827b02a6))) (q (q (w 0x4c440183db027e 0x18e431b861d0bee 0x192c30886510bda 0x9fc262864d0c16) (w 0x10b437a85291346 0x1be44d140658cfe 0x9e40a9827f096a 0x182c262834f1112)) (q (w 0x12740a8434f8c9a 0x12d417e84270882 0xf6c098815302c2 0x127609f80d51006) (w 0x268c24982db0a1d 0x25ec24e827b04fe 0x182c03280d5069e 0x131431c864d0c3a)))))) (q (q (q (q (q (w 0x1a0c1ed813f02f2 0xb3c1fa40658016 0x9fc2fa860082f3 0x2e433f842d1346) (w 0x1fd424e827a85b7 0x26f21a7c13f019a 0x127421588ad117a 0xd3c13f82931346)) (q (w 0x1314326860b05b6 0x4fc066880307b6 0x200c0bc86830262 0x11407180650012) (w 0x40c4014065828e 0x30c127847085b7 0x18dc30e85f7027e 0x184432885ed0c72))) (q (q (w 0x19fc21686f50c96 0x95c1a0812e849f 0x4c413c824304aa 0x956401813f0012) (w 0x95413d86d70601 0x1bd413f8529049e 0x4c433f842d1346 0x1314401813f0012)) (q (w 0x19ea127c64d0c16 0x20cc10f82e10d16 0x12d212ac13f04fe 0x143c17e820103ea) (w 0x268c2158493084e 0x182c12780d504aa 0x131431c864d0c3a 0x200c0828683027e)))) (q (q (q (w 0x10c024804f05b6 0x1bec4d141f581f6 0x2ac05988ad0d06 0x1940fa800b0162) (w 0x1160a3804501c6 0x241a032c0350125 0x136400541478796 0x19f42cb868483eb)) (q (w 0x2c40598526849f 0xb6e1cf836884ab 0x1712180c27f0ddd 0x8e432c4341879a) (w 0xe7e0b58882869f 0xfd60fe86d303fd 0x4d2238c02b084d 0x42c2ff4135800e))) (q (q (w 0xd6c22c449d8012 0x136620080f0896b 0x1d020fdc1fb0ced 0x19da2dac5d30412) (w 0x234400545c582da 0x12d625a87fc8bd7 0x8fa285c2090a15 0x6d433b423f9062)) (q (w 0x20e041845c8beb 0x19ea24ec3610939 0x84432b45ff8c46 0x316062867e8ca7) (w 0x23f2334c1f70ced 0x97406046738366 0x2102060c0f101ee 0x84213468b80f6))))) (q (q (q (q (w 0x93c340469d804a 0x7aa353c3c7049f 0x7ae03d815b0b3a 0x93a356c3c710c1) (w 0x212c34246d385aa 0x1bbe1da869e8daf 0x1a1237dc4850ced 0x192c2f780fd0916)) (q (w 0x150a07ec07b05aa 0x20843334741862e 0x1a0407e867c8ecf 0x2b429340fd88ca) (w 0x35410dc4230436 0x86a3bec3c70846 0x108c43080d50952 0x1cb44c986d3078e))) (q (q (w 0x1ec14d82d50ca2 0x1b5e03d86d68437 0x11f423f84650435 0xf1c32786d68437) (w 0x11fc16a846510c2 0x4fa327c07b08fa 0x12a414d86d30efa 0x119410d867d0c9e)) (q (w 0x3c207ec68101fa 0x120210dc0b9019e 0x219c253838d109a 0x1b4e17a88b68c9f) (w 0x15c436bc3b50cf9 0x119403d82d50efb 0xf923d8c8030f07 0x62c1378151006a)))) (q (q (q (w 0x148c1ed813f0dba 0xc5426084fd0aa2 0x62e0988867094e 0x21b2137c20905cd) (w 0x20ac33b82fd10ae 0x143c24f82010412 0x131441c861d0c16 0x1b5c2a586390c9a)) (q (w 0x4fc34180350436 0x11fc09882d507b6 0x1e0c3d8884f0316 0x1df207ec07b01fa) (w 0x2544333418b80f6 0x160c33843158d22 0x10ac16a807b0fee 0x1d9a1f2c0fd08ca))) (q (q (w 0x1ec21586e50b06 0x11fc07e82d508ca 0x4cc33740fd87ca 0x3f433d41338cc6) (w 0x1e9c23887d881fb 0x11c616c86e287cb 0x21a2119c2330ebd 0x21c447044fd927e)) (q (w 0x199e06988688aa3 0x167218ac98f0629 0x8cc159459d80f6 0x5bc47a4233856a) (w 0x15c02e81bc8ce3 0x5c406c87a68dbb 0x227c02787e88dc7 0x1fa42a8475f8dd6))))))) (q (q (q (q (q (q (w 0xc84389455190e2 0xc840b784c08ecf 0x1ec1da839a8efb 0x1ec6371875e8f07) (w 0x210a2fec2090bf9 0x1fa617482010572 0xe061c683810eb1 0x14921c6c2870d61)) (q (w 0x1fba204c3fd0812 0x200c0c546b1836e 0x16ea0c5c75108ca 0x1a442fc85d3071a) (w 0x16ee4c386a1098a 0x17f22fcc28712ad 0xbb22fec695098a 0x1d042a846918fd2))) (q (q (w 0xc562dd83150d1a 0x1ec23286b91325 0x17e623285f88d1b 0x1ab22ddc5bb0bfa) (w 0x119409f824f0882 0x48c049821c8bfb 0x8cc0ff81cd023a 0x133c1a1869d09fa)) (q (w 0x5bc3b387fb067e 0x1ec3a3433f8aa2 0x213c19f86770687 0x62c07e8679059e) (w 0x15442fc8676867f 0x213c18a868d0e82 0x62c23f82cf067e 0x1a5a267c46501fa)))) (q (q (q (w 0xc5426786930b2e 0x12a4290884f078e 0x3f4167847f08ca 0xc5619f85470316) (w 0xda43ac85bb0ced 0x119419f831510e6 0x62c07e82cf08fe 0x17f442743158a96)) (q (w 0x152c23e847f10ce 0x148219fc18b062a 0x133e23284a90d4e 0x1d0401a821b0015) (w 0x21cc427813f0882 0x4c41ed833f099e 0xb3c23f8547062a 0x1d620c5c18b01fa))) (q (q (w 0x11fc438854b06d2 0x1d440c54315859e 0xcfe4aa86848317 0xda644f804f0dd5) (w 0x12a41f186e30015 0x151c3a986250a4a 0x62c07e82390a9e 0xf9406c8044899f)) (q (w 0x1b62222c07b088a 0x20d441944fd859a 0x12041c0844512f6 0x102411c86d30c9e) (w 0x62c07e84cf09fa 0x82432f86828703 0x8c215809107b6 0x1e9c1f28727003a))))) (q (q (q (q (w 0x48c06c89610cee 0x1ec444f875f023a 0x13f41c082cf062a 0x1ec0c584cf01fa) (w 0x3f608c827c803b 0x126a08cc07b0821 0x1ec24b411d80f6 0xc5603d844e8317)) (q (w 0x12621c0c07b0895 0x1ec24a43e580f6 0x104603d84148813 0x104a20ac07b082d) (w 0x1ec228441380f6 0x111603d870c882f 0xe6a1ccc07b0731 0x1ec3fb439b80f6))) (q (q (w 0x113e03d87e28897 0x18e2228c07b1039 0x1ec361448180f6 0x125e03d8586892b) (w 0x192a24cc07b0c99 0x1ec328449b80f6 0x13f603d8558899f 0xa9a290c07b0b91)) (q (w 0x1ec2f942a780f6 0x152e03d89aa8a8f 0x1afa185c07b0615 0x1ec0b9455980f6) (w 0x161e03d889282e7 0x16aa2cbc07b124d 0x1ec2b845ab80f6 0x16ee03d86f48ae3)))) (q (q (q (w 0x1d122e4c07b0c51 0x1ec3e045f380f6 0x17f603d86c88bf3 0x18d22bcc07b0af1) (w 0x1ec390462580f6 0xa9603d82a48c53 0x260231ac07b1289 0x1ec4ca463980f6)) (q (w 0x193603d89a28c97 0x112327c07b0f19 0x1ec4cc404580f6 0x141e03d85068ca3) (w 0x7fa03dc07b0e15 0x8dc139800b0042 0x1a362f684108cbf 0x251a062c0c50cf1))) (q (q (w 0x214c27846938056 0x8409a46a7836a 0x7e60fc8676826b 0x49a356c69d0bd5) (w 0x6842e446b980ae 0x6ac25645c98696 0x84c33881f70e46 0x1b0e03783a88d7f)) (q (w 0x1e4a364c84f025d 0x2406e46d3839a 0x5f40f240dd800a 0x13e60d084f883cb) (w 0xb9a0f2c1e502bd 0x159c0a482810576 0x5540ac819b033e 0x17042d081e903ce)))))) (q (q (q (q (q (w 0x1cb420442d785ae 0x3e2204c42d099e 0x26a371c1270d6e 0x4ba37ac0f10d6e) (w 0xe24277408b8116 0x1c36037897e8e17 0x26a320c0090c81 0x1c8602f812701d6)) (q (w 0x15523a2c48111b9 0xb6431a47478f7e 0x1d460d082a68c6b 0xb6a3c6c2b9138d) (w 0xccc3f642db86fe 0x24cc36a47938672 0x92e12583aa8dab 0x9e22edc5db0731))) (q (q (w 0xf2c20b47b18526 0x1f0638b86768f7f 0x1a123f1c48110dd 0xdfc41c47e98d82) (w 0x6d434847f589d6 0x1ff63bf84fc8fef 0x13f43f1877f0e0d 0x6ae0d589348e0f)) (q (w 0x20360a9849f0979 0x118a40bc83f092d 0x138427e481986be 0xc4068872a89c3) (w 0x1cae05c81268063 0x20760a6814f042d 0x472410c61509f9 0x1b540ff483f876a)))) (q (q (q (w 0x21062f084ce8dab 0x1382424c02f0059 0x179415844e18696 0xd2c20b45e58566) (w 0x1a0434286870796 0xdc41a6484b8cfa 0x1a3634684ce86e3 0x22601a80890d91)) (q (w 0xe9c1d483330991 0x7fc036821c8667 0x12432f421d846a 0x126a139c27303fe) (w 0x17b426744c981c6 0x1b2641084e28cbf 0x1f8a410c5f30cf1 0x16740f4485781c6))) (q (q (w 0x180c343459d82a6 0x218611282a68c07 0x104420a83ef07a5 0xfbe1af87ac87a7) (w 0x2172208c5db0a19 0x50c4a6441586fe 0x1eb61af86ba8bb7 0x25643a383ff0aa9)) (q (w 0x1f721ffc2cf08f6 0x2c44b347dd9136 0xb6e02682da90bb 0x22a433c0ff0249) (w 0x8ac13c408b811e 0x8242d948698526 0xd2c36445b38402 0xf761c283dc90db))))) (q (q (q (q (w 0x133a385c37f0e15 0x2441ed486f85b2 0xd8c25648738262 0x13b2441c5990c76) (w 0x17042e941b5836a 0x61c3c781509127 0x19040478806916f 0xeac1bf83a8811f)) (q (w 0x22f607d81269177 0x5d60ba89a7106d 0xc6c1f180d70851 0x234609b88de906f) (w 0x121c38f88b704f9 0x227c3ef81cf0472 0x1e9a292c5250166 0x135238fc02b0052))) (q (q (w 0x236632c84bf0ff6 0x148c22b8549113d 0x8e41b684a90fe6 0xb3c3fc48db800a) (w 0x190c27486eb056e 0xeac46c88db0f56 0x36401083a91176 0x1c0028239004e)) (q (w 0xb2c08748d98e3e 0x1bac15b891902a2 0x1eac0b3896109d2 0x1c7c11c827d0046) (w 0x1bac28d85228dd7 0x22ec1d588db09ae 0x236413e802302e2 0x265a28dc71f0472)))) (q (q (w 0xfd42f246eb8046 0x148c29985490ed6 0x146c33e45338472 0x1796365800a8a37) (w 0x14cc254863b01b9 0x14c299c8351102 0x22040e781b90096 0x14ca3b5c36904ee)) (q (w 0x143427984ef059a 0x189c02882770412 0x7fc33b83691126 0x9fc11c82b70092) (w 0xadc08188031102 0x8e446883ad0ed6 0x56f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,10847144907794660253719),(14,1094496220117393614),(15,16309346410),(24,6752269527285920596103),(34,15436537990),(50,62871558931738411075223692),(61,56630218047536),(65,66499000725604620498452614),(68,465518955642486183554177966217),(69,66498631664601462463430801),(71,7637740264971633303691),(82,8117414157133615882380),(93,527418073891008798754985894024),(96,534854175943384603354314457224),(98,117659959230487),(110,117657945956491),(113,63),(126,7932924208295196278922),(134,914332989407846546),(135,119857237680263),(136,119859250954395),(137,39216688545572550453213186462837874828),(140,1540279456911474758),(142,193519952724000),(153,10470228001),(154,1089990971020664967),(155,114363102224523),(156,181972664418344),(158,10201727009),(159,1245217),(160,10470162465),(163,111829881547431942942285874),(164,222104838832168),(171,1612345298024587305),(175,50180425800181033961131493015947657256),(177,792729753027199111),(185,4243233078742872473638),(186,8486439136440018600103),(188,6899906528621179781254),(193,986403230916870298),(197,193520221224992),(213,1058442131310518414),(216,14362542169),(218,1062978719843836079),(228,111225086578211405045563464),(233,130307833036971),(242,50180425800181940729301195231133532202),(245,3800308532600788828174),(249,101167351849095),(250,71031291808897980798419078),(252,792727004046802990),(253,96768432914478),(257,842270998598623371),(261,968375087236694151),(268,11879694480),(269,65289927079803932852248712),(270,6457135138404014801035),(272,17833685210871661313736710),(275,995413729243398294),(276,14352080331592878678034),(281,8965964399368870363290),(282,96768768655499),(287,8929264587446643253417),(293,8634058125027579117706),(295,8634058124470709272638),(298,133605830647955),(300,73450582456316567458594962),(304,8966135536155247419546),(311,1441185969646010415),(312,12685107368),(313,56524034381555443589931159),(315,103916131229862),(324,1396146124410445865),(332,6899915550115763650712),(336,1414163272303001642),(337,1414163272303001626),(338,32989308600346),(339,32438948806682),(341,102814740209692),(347,73449881335908984891302027),(354,2250764014361208225820),(363,130868396936808676827742222),(365,119860794843279),(375,1040428282355720238),(377,216059672625224),(384,824256598410469415),(389,846849518089030855946956030024),(394,1558296054712582170),(396,120410617364555),(401,1058460275534078091),(407,13208332681419164295238),(409,995414828620832910),(410,7933036814229268979851),(414,65289705903524282327285908),(415,128657490829387),(416,34759827421229969580310534),(417,3691372576),(418,65289669010057027776749704),(420,4021768552223655567417),(423,8966158060200966676649),(426,15772475506),(428,128104850071694),(436,1094478076094898315),(437,8634062630277010899082),(440,12175256457150223441930),(441,66497561663363848913240209),(448,1558296054712647754),(454,15533252941954410799142),(459,12322906976431257542726),(460,1504246261309063182),(461,1504246261309030414),(463,70729798237272470224715911),(464,8486470663288824971398),(471,8634058125027780444298),(472,193519348686880),(475,842273747041992851),(488,34458149440711615975153682),(489,846853145309220564801958363154),(493,1179681),(494,111611974221965),(498,193520221159456),(503,1058470171944542347),(506,6899915548466227757198),(507,13873626945170107203636),(511,8929287101596556484765),(516,50583374004286),(518,73752592536779443454320793),(520,3984857051327128535054),(521,1540279456911474710),(522,7564079388915934544008),(523,1558295504352788506),(537,1040432681274720431),(539,133055739748507),(542,15503081578),(546,1855527031102898208),(548,111829881506892948152139803),(549,50583440965664),(550,418874351254118429),(551,193519952330769),(552,279253966913945622),(553,12618090910408166268950),(554,1094498968963571890),(557,8929066404873044705419),(560,968374537145409671),(566,224306613780509),(568,175925887361056),(570,121510733349021),(576,3383358),(577,1094492921246490777),(578,1040432681274695830),(579,1099011909875818634),(580,12618090910408166268998),(581,12765628834750780792858),(582,11437499272096421175318),(586,63777580499000),(587,3539006),(588,3440702),(589,3407934),(590,8929210537655454359691),(602,8634067138824709456011),(612,416),(615,3506238),(620,65289853522512868277403784),(624,3984978655114472964138),(627,130305953980587),(636,110016271317445334008168491),(638,3473470),(643,48382672830496),(645,202317388120111),(649,120410617389210),(653,1094477526070255694),(656,827042477460455760500823244872),(658,9003105585496331542666),(661,4317056068991456739368),(664,183623744045070),(669,972895730301067417),(673,968386083359498375),(674,193520221151264),(675,6774587278111916776881606179225670),(677,3383355),(680,8965964399368870273158),(681,1058470171944280203),(683,842274846889312426),(684,48383880839200),(685,213856219643910),(686,968391031765778567),(687,216055242899462),(688,2877773149089082458118),(689,213308745809960),(690,977397681265098894),(691,222652312666118),(692,224851335921670),(693,224853617901608),(694,3449143),(695,3837283089390395326496),(696,50582904094752),(697,3547451),(698,936862533691826311),(700,4243233078743140909098),(701,3514641),(703,118209782145048),(704,216057524879400),(705,50583441104958),(706,220455571390504),(707,522480785270915134),(708,3187043),(709,102816485359770),(710,162181455118376),(712,164380478373928),(714,164378196393990),(715,56628607131665),(716,1040455773166624934),(718,752135225852944398),(719,986402131404865678),(720,3547439),(721,522474187530043440),(722,118209782145081),(723,8633913992245169733770),(724,69823804979453883109982342),(725,32438814507037),(726,118211594018951),(727,3547447),(728,3416379),(729,11141234737),(730,2287648492560190799886),(731,16443400371),(733,63778587344958),(736,3547457),(737,3187015),(738,127005875298350),(739,218258695880776),(740,2170443156859309931684232843091982),(741,222656742391880),(742,224306009833544),(743,73146875099735434166681735),(745,175925618925600),(746,3187019),(747,1666447868322136114),(749,65289410557456870878118033),(751,3481935),(752,3514703),(753,3187027),(754,846779544417419398),(755,846779546028318867),(756,3449175),(757,8523368657784717525126),(758,3514711),(759,3416411),(760,3514715),(761,3691380768),(762,129205167022126),(764,481918149437308975),(766,34088887386144),(767,11437819058456290058278),(768,55616380669045303061651592),(769,1062978720179503218),(771,968388282986668167),(772,1040432681274704047),(773,3449191),(774,7933036814230610911367),(775,599232499111764944048062873734),(776,3416427),(777,120410617741466),(778,3481963),(779,4021867640762111950892),(781,13208386729564038815782),(783,83022926962826),(784,48362825755862776908226697),(785,11437499272096421175334),(786,279249568330498086),(788,463901001410535438),(789,3416435),(790,3449203),(792,1094478076094660755),(794,4026916896),(796,517946946456313882),(797,1040449725315760270),(798,1094495120403939478),(800,96768768565387),(801,8966135553199758000274),(802,1103514963975757970),(803,127008760987814),(804,64987400504012844940984455),(805,513466988275154976),(806,56630754918456),(807,57180510732344),(808,48383813730336),(809,1179697),(810,981870490338172944),(812,1040440377856114857),(814,13825605713),(815,2809918),(818,12215058489),(819,1040450275608043655),(820,96768433111086),(824,1040428282691068039),(825,69520134529876093897367686),(836,1094495120404390089),(837,12214304800),(838,396364600662540310),(839,71635163958962045539704846),(840,96720965439677298788204576),(841,109413756493959),(846,118761685377159),(851,71032730812568866141888668),(854,8523368657784717566090),(856,8670938089180433309847),(857,1504246261309063238),(858,936862535235526801),(859,14832836817),(860,66496823744058005491163275),(861,113813011112078),(862,968358042658816138),(863,599232802376341099175820443793),(864,11142315338119512449038),(865,936862535235281035),(866,133605830910133),(867,126454038577241),(868,481939041164967978),(869,103366643605651),(870,1058459725644046478),(871,932357836364963985),(872,1245273),(873,101716906614955),(874,932341341542989970),(875,1687633),(876,8966176069101918019757),(877,3837386686476415598630),(878,8633859946850014077069),(879,828762948898177171),(880,11142887365099632590862),(881,4239479217460481894408915371786376),(882,119311441690777),(883,3088695),(884,129204092354606),(885,1094477526070321287),(886,1179729),(887,119860592590929),(888,3481959),(889,128658296356969),(890,4482848325663525781442146834940040),(891,1103514961828012178),(892,118207567044679),(893,1040432681274490926),(894,15638077608),(895,1089998118585032911),(896,972895730972352647),(897,6899911046515666370695),(898,119311240405195),(899,400864351462228000),(900,127008760782983),(901,129206643695786),(902,62871780292669494613074056),(903,116562259992721),(904,8486466158039661658246),(905,1044962120431952007),(906,4021867631414115401768),(907,1058448728514674830),(908,8670902062582974505095),(909,91277699689437103546294314),(910,1094477525801844870),(911,1094484123408851079),(912,36558171682014199202284711022618157201),(913,8523413693231168536710),(914,118211527385238),(915,101716705263788),(916,102816283861146),(917,66496823744058005826723980),(918,3514721),(919,2892097),(920,62870562861605474578579596),(921,102814874558598),(922,120410080518298),(923,1040449725382910154),(924,120410416455834),(925,8671005660219421343883),(926,13355924648408021327914),(927,3481903),(928,968386083560824967),(929,15638003897),(930,34088887451696),(931,8929287102147990094003),(932,1040432131183337622),(933,14832853192),(934,213310893555784),(935,118761685672083),(936,481917599077490714),(937,103366643826827),(938,842269349062525062),(939,8670811988390934077609),(940,1062978718233223343),(941,1094504467595583658),(942,3383631),(943,8965964399369407144070),(944,64987511112381206024683534),(945,968388282987126926),(946,7674777888649368436870),(947,1044962121572802695),(948,990912328639307915),(950,1040432130981970062),(951,6936696433977169379421),(952,196819494158374),(953,1040455769877831815),(954,128650578813027),(955,133056611278947),(956,842269899086766219),(957,118211795427475),(958,1040455773166362759),(959,3481969),(960,14295900304),(961,183623744012302),(962,1040445877024571527),(963,8929070911221921120426),(964,6494024117452704669832),(965,932325396946477190),(966,134155183431741),(967,102816753819802),(968,98967926169768),(969,1058466323519627465),(970,8633918497494601515146),(971,6126025544605040431963892701560870),(972,1918659564040838266886),(973,32340684347767820887670790),(974,1693416687716180024),(975,109416420237789229218226223),(976,91277847263391892178780174),(977,93469629595694),(978,98967926202513),(979,1094477526070509718),(980,129207784136843),(981,1058466322848465038),(982,1058466322848489614),(983,202317052108817),(984,824258249557745814),(985,1089992620221554834),(986,1058449279075877039),(987,120410617757896),(988,1103514964042612886),(989,990912328639144083),(990,96218677321870),(991,12765664862997775466522),(992,1058448727910498350),(993,6863017558368784269427),(994,1094495120404332698),(995,968390482010407111),(996,129207784546474),(997,1040455772629491847),(998,995413729243439254),(999,113811198722191),(1000,99517681959056),(1001,102816485187731),(1002,1040455770481934478),(1003,1035929630799093894),(1004,73450729886136376067539078),(1005,8486326530506415587462),(1006,6899906536868456742969),(1007,1094477526070542490),(1008,977398780709625990),(1009,34088618950688),(1010,101716906573991),(1011,1094495120471548054),(1012,11142887295272188502030),(1013,120410953375858),(1014,1058466322915647686),(1015,118209782145162),(1016,120410617782426),(1017,1094498968359362743),(1018,8707921672962785812686),(1019,96722736381154319212675104),(1020,981870491076845706),(1021,127007620407462),(1022,3022910),(1023,8634098644228005576842),(1024,62871780364736984255660168),(1025,1277985),(1026,1040449725517127830),(1027,114363102093451),(1028,129207784661197),(1029,927826745054322822),(1030,127558851780647),(1031,202317388120143),(1032,8966176068551893532811),(1033,17531121683048928624328710),(1034,100616656593031),(1035,34088887451680),(1036,1058466323049865370),(1037,1058459725509836934),(1038,12148154542),(1039,118761685926023),(1040,12214206496),(1041,114363102478471),(1042,792727003308638254),(1043,202317387915312),(1044,8486331036855090659496),(1045,196819494387782),(1046,824256049930616982),(1047,896316943107408007),(1048,1040455771153162409),(1049,968375087236792473),(1051,8966158069548157690003),(1052,8707921672962785788108),(1053,98416425255046),(1054,1040450275608510671),(1055,193519952715808),(1056,2744382),(1057,846779546095444138),(1058,103916265373864),(1059,1040445877024596103),(1060,59847953079089831810809991),(1061,104581012674759272432328730),(1062,133605831139541),(1063,14832697501),(1064,1666456664415027250),(1065,8043694750228364476572),(1066,8929206035155875692742),(1067,3758489632),(1068,202317387915311),(1069,103915392925853),(1070,981883135527706767),(1071,378346903752310833),(1072,517946396431958042),(1073,127008761258150),(1074,986391685037965469),(1075,56826413324833400558870668),(1076,842273747780182166),(1077,8929066404872709161106),(1078,3948044634570407526442),(1079,3506223),(1080,846779546028187787),(1081,792711609139134497),(1082,118207768879242),(1083,8929215044004330725581),(1084,206715971493944),(1085,102816485367922),(1086,8929264583050610270409),(1087,599233709255209296722970951818),(1088,1094477526137757862),(1089,73148535450834849361936523),(1090,932345739992227975),(1091,1099011914909573335),(1092,8929061901822569136274),(1093,103916265439409),(1094,1094495120471548039),(1095,1094495670428213395),(1096,986391133134340230),(1097,238048025894944),(1098,842273746773524627),(1099,65288746528717261354746001),(1100,12684951709),(1101,842273747646120104),(1102,134155586650226),(1103,1094478076094898330),(1104,53199119357155448965939336),(1105,1040450275608486038),(1106,1044962122311327951),(1107,1058462474557808840),(1108,1058459725174284427),(1109,986399382491603098),(1110,14094090329),(1111,1062970472500002995),(1112,64383048328715367900954771),(1113,824256600088977543),(1114,216059672666184),(1115,842274846687944858),(1116,27447951409),(1117,113813212414094),(1118,8117288054694178029595),(1119,1094495119531794579),(1120,1058460275534569670),(1121,14564376781),(1122,8523328107792261324935),(1123,1094477525197996179),(1124,1666430276136091730),(1125,1040455772629557383),(1126,1044962121035997319),(1127,990912328102273181),(1128,936862534497353867),(1129,1040449725315375251),(1130,127008761389254),(1131,130306356682952),(1137,15638143153),(1138,116009685147786),(1139,1094503917571096746),(1140,968387729405624455),(1141,103916399558813),(1142,7969961830324536705174),(1143,102816485294234),(1144,120409073991837),(1145,134154512908402),(1147,1058449279075868826),(1148,932356186829086859),(1150,8486322025257252274310),(1151,896312544523829383),(1152,1058466873409659027),(1153,1044962122311000233),(1154,8670811983992216232071),(1156,1094503917571063974),(1157,71032730812578761746538634),(1158,8117409653533988520083),(1160,103366643761299),(1161,1040448076048335047),(1162,932341891634348167),(1163,8633913987295756763182),(1164,102816753819818),(1165,101716571013289),(1166,8929066404873380405418),(1167,995415378779332754),(1168,129207784300717),(1169,842269349196808334),(1170,1094477526070583435),(1172,73450730012249808406995078),(1173,846779546565165170),(1174,1040445325188653191),(1175,8486321992267675230262),(1176,127006881923171),(1177,932341341542989959),(1179,842269349196734606),(1180,792729753027223687),(1181,6899893028269067485329),(1182,96217066512527),(1183,96768768532615),(1184,824254950418817166),(1185,129758144512139),(1188,202317388111920),(1189,202317388111919),(1191,179773641162792),(1193,9664077871),(1196,990912328639144093),(1197,15638143144),(1198,15638143161),(1199,13355929156955920621615),(1200,1094477526137757831),(1201,100615582834826),(1202,100065222270992),(1204,842273747645841542),(1206,8117346603139205382289),(1207,1062978719843836077),(1209,66498483964537087903039633),(1211,55617266144289887205113992),(1214,1040455771018879144),(1215,62870046285209169762017416),(1217,102816619585650),(1218,206715166056503),(1219,113261912113209),(1221,7674566190327541407759),(1222,108203104088588605979025455),(1224,127558852329543),(1229,66800715464475091397607563),(1230,1094495670428688586),(1231,1049452525919731854),(1232,1058470170803527819),(1234,1040455771018821678),(1236,1040455771018895529),(1238,1040432681274703918),(1239,13577839586018541125680),(1241,6752319075129433923726),(1243,463919143285162009),(1244,1360121175480811558),(1246,8929174493463661822102),(1249,1245241),(1253,8080642294766793973914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561523,get4 s2561523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc396846b07c9 0x80432086768a67 0x1a0429982eb08e2 0xda415c88030556) (w 0x23440858103075a 0x10743f942ab8472 0xbae1d587110952 0x5a425c826102a1)) (q (w 0x12c02983ab05d6 0xaac3ef8811039e 0x22da0b4c369056e 0x148a0e7c7df039e) (w 0x1f5a130c2390a92 0x98425c81510406 0x73c02880490756 0x9f413c818704b6))) (q (q (w 0x5a611c836902d2 0x80e00585490a49 0x200c2da42ab82d2 0x12e4125827f00c6) (w 0x1b6408486770fb2 0xaac44f875f0bce 0x2c292825f02a2 0x9e40c3815302d2)) (q (w 0x2a155c23904fa 0xaac130889f04aa 0x80c2f2426182d2 0x146c33e816904c2) (w 0x73c44f416981c6 0x73e11c827904fa 0x2472101c47710ed 0x74c27f814f829e)))) (q (q (q (w 0xc741a983aa84c3 0x10b40c542ab80f2 0xbae216811c856f 0xd4e17b83d50c25) (w 0x25c04a802f0289 0x11c63618764828b 0x19da23bc5131005 0xb3c43244ff8ba6)) (q (w 0x121e00484868a37 0x12d2292c2dd0e35 0xbd43a044b58ed2 0x16d616c89b88a67) (w 0x9ca16ac2d50b91 0x142384273855e 0x93e071824e88e3 0x13e22e4c1430e41))) (q (q (w 0xb740f541c5838a 0xb7618982fa83d7 0x65a0b1c07902c5 0x1e44cf401b8036) (w 0xc7c389892d0322 0x13e61438678832f 0x181a2f2c54f0565 0x235c1d346078e1e)) (q (w 0x3ec3b746138d76 0x1a0a36cc4170702 0xdfc1b3471180f6 0x124026818286cf) (w 0x444021812e86ff 0xb3c2a84043822a 0xf8c11e85268223 0x1c4e0c2882c8a4f))))) (q (q (q (q (w 0xdba38dc0490229 0x2403e4721809a 0x38c2fe407d800e 0x4c409588028e83) (w 0x1dae10887068ed3 0x165a3b7c8790d05 0x19e433186570516 0x68439e428b8d06)) (q (w 0x19f4340867b003e 0x180606786008b2f 0x22023ebc6e50435 0x5860b08757031a) (w 0x19f4340886d003d 0x2de06780b6803f 0x118a021c0430251 0x1b523abc45f0f66))) (q (q (w 0x5b4066883b036e 0x20a066c4850866 0x26741ef881f06ca 0x6de0db821c8107) (w 0x87613f88331385 0x10ac216888d0cfd 0xf2c03a824e8f67 0x1b9434080990cfe)) (q (w 0x119423d847f0d6e 0x44448680f10d0e 0x1ed400380b90d96 0x1e94401893b059e) (w 0x93e098813f0066 0x93a23fc5510d0d 0x16bc24b424f829a 0x1ddc3e586828aa3)))) (q (q (q (w 0x1384308867d09be 0x1a1407184ad0936 0x1f6605c886689c3 0x10ac06884f90929) (w 0x98c07c80ef0a52 0x1ddc0ab40f981c6 0x191c27b8683058a 0x98e34284ad09c2)) (q (w 0x127c2548197003d 0x16e417382630d8a 0x19e427e84810de2 0x7b407c827f0526) (w 0xa6c07182b10332 0x7e3408201048a 0x13e407780c308a1 0x8ac12980f98cf2))) (q (q (w 0x3fc005801f043e 0x21c408b80e3020e 0x3e200fc8eb017a 0x162c3c7821f0456) (w 0x7e05e80e3003e 0x2c07780271209 0x78437489111232 0x21c4044801f0536)) (q (w 0x193a00fc0bd11d6 0x3c4262827f0856 0x19c449f868301de 0x38c3e9800b005e) (w 0x23ac00f80bd10e2 0x1c401788a0803f 0x5442f3800b0113 0x23ac438801f0f4a)))))) (q (q (q (q (q (w 0x4c409f824f1006 0x3e63538676803f 0x20aa0f6c34b0731 0x3c2122c3030942) (w 0xac2127c0f704ba 0xa9212ec2b510ba 0x29c09342638342 0x19da121c2430162)) (q (w 0x82428642a58f6a 0x1a9412286a885cf 0x24c10c44e18d56 0x1342f541d783ae) (w 0x179e38087370752 0x12ca2f5c0071251 0x1d220c0c18102fa 0x95211dc23b0156))) (q (q (w 0x20c432346a5894e 0x1aae49786968d4f 0x1492362c42d0ab1 0x1e433b46e98342) (w 0xf7e1ef85ac8eef 0x13c23dac4c51319 0x23e2347c4eb0d1e 0x1ff428747d386c6)) (q (w 0x41c0a087e28ffb 0x80413f83f50f1e 0xa413a481183fa 0x5a43ab83ab055e) (w 0x5ac49980790726 0x1bcc2bc8682905b 0x1c0c2ba83ad0a1e 0x66407184810c3a)))) (q (q (q (w 0x7f410089330352 0x1c6425688cb00f2 0x1a1c0b5839302d2 0x38c408882d068e) (w 0xe4c0b4807902d6 0x72c09c834c8aeb 0xb0c33a413986ea 0x4e426f84a103ca)) (q (w 0x79c312803d02fa 0x13f430a84970b42 0x21209cc24d01c6 0xdc41a6866106ee) (w 0x1e6c2ec818102fe 0x87c28b83cd0ad2 0x66426d81a30562 0x18ac27e86f10272))) (q (q (w 0xae43f1824d0936 0x50434380e30bfa 0xac41e688c8810b 0x15e40c081990f36) (w 0x18ac27e86f10942 0x93434181398936 0x1a1c2fe82b90fc6 0x19fc0a080850cfe)) (q (w 0x2160718447020e 0x19fc0f281390d0d 0xad40cc81bd0382 0x1f8c2fe824d0572) (w 0x125c2d0867704ca 0x2143ab834707b6 0x21bc2bd800d04ca 0x15d433b84ad1196))))) (q (q (q (q (w 0x254c1c9816901c6 0x3634285750cee 0x1fec3d5874303e5 0x208c0b8831f119a) (w 0x1eb41e2408586be 0x195c103868f00c6 0xeb404284ab1012 0x19dc006835f1046)) (q (w 0xe4c0b480e30aea 0x13c4157827c801b 0x1d5c255802b0052 0x5a41af80850f56) (w 0x13fa042c0730726 0x9ec115827f07ea 0xac014880304fa 0x125c2e083ab119e))) (q (q (w 0xa62014c74b01c6 0x9f413d802f0326 0x4fc3624139805a 0x13cc173417d81c6) (w 0xb3433b855502ff 0x21a409c815102d6 0x19fc0be80d1102a 0x120430e83ad00e6)) (q (w 0x5ac27f413981c6 0xbc07a802d04fe 0x200c2ac81b101a2 0x1914202840b12b2) (w 0x17041d680730272 0xe4c0718169092e 0x3d61e0874b0e1e 0x1cc07a839d0051)))) (q (q (q (w 0xfec07840298782 0xea413f869281eb 0x1c00680730052 0x224c33b4139800a) (w 0x51403081d11266 0x1cc40187e30402 0x80c00280290272 0x5a400380e3092e)) (q (w 0x74c1ff41398726 0x21409c851b11e2 0xe4c0b48203000e 0x5ac0b381748273) (w 0x12b446580290272 0xe4c0b48007010a 0x360038005001a 0xad40ef81230e8d))) (q (q (w 0x135413882f704ba 0x13a413e81951136 0x1e14411802103e6 0x232c25688cd02e2) (w 0x22ea014c39302d2 0x1bf41e2819503e6 0x233418f81710ff6 0x208c2728028810b)) (q (w 0x12b438c8219010a 0x341c981691196 0xa40ca84d28053 0xea419d84d0810b) (w 0xa404281f30d26 0x226c0bf896e810b 0x19dc1d483ad0956 0x5a407184810c3a))))))) (q (q (q (q (q (q (w 0xdb438c88290726 0x1a4c1d5800d1176 0xa6014800503e6 0x52c0b3801b0e05) (w 0x1c6404282190052 0xeac00688bb06da 0x6e00281f30d26 0xfd4125822b105d)) (q (w 0x1403c816b0e32 0x8241ed87e28053 0x9fc014867701c6 0x1a1200dc00d0036) (w 0xa63418681028e 0xeb409f81b10ab1 0xeec1a4408581c6 0x119c31a894b0a0e))) (q (q (w 0x112c1bc89b70cd6 0x38c240861d0ab2 0x48e0d8813f001a 0x48c33682910a0d) (w 0x19dc071813f0362 0x230c20382dc8247 0x6140188897005a 0x34404c81d7042e)) (q (w 0x1c0a09cc073005e 0x804176827f01a2 0x4c407184970b82 0x516091801b0272) (w 0x208c0a281cd10a5 0x3410085fd0572 0x4e40a1813101c6 0x208a0a2c1230036)))) (q (q (q (w 0x74415a414787ba 0x51404a814703b6 0x3409c8143021e 0x48c00d8073005e) (w 0x43e1048710801b 0x38c33b800d075a 0x344628084801b 0x1cc00687850036)) (q (w 0x1f743f1400d8036 0x7f41008937027e 0x1cc006816b1282 0x9d2042c0e30036) (w 0x3443c8889b0526 0x25040fe8937010a 0x1cc006816b1266 0x1c2e7400d8036))) (q (q (w 0x21606c88e88037 0x150c38784150c19 0x4c40178073063a 0x25da091c0d10aba) (w 0x100c04541398526 0x24c38780bf01e2 0x516450805d03aa 0x2fc0a3c3130885)) (q (w 0x59c0188897005a 0x200c09c814502a2 0xf6c039802f0246 0x3d2018c0d10262) (w 0x141cf40f58802 0x51644286768247 0x73a018c031027d 0x1fcc32180b3015e))))) (q (q (q (q (w 0x4241db41678472 0x2ac40c41758016 0x1dc339417d815e 0x4dc02a417f800a) (w 0x1bc403835700b2 0x4de49f867680b3 0x68e100820903f5 0x1f420dec2090fc5)) (q (w 0x14415a41c1829a 0x7363ad88e70a9a 0x82416c87070ab1 0x7460138772839f) (w 0x74e384816f0fa9 0x5c60b886a704f5 0x65625e81950c8d 0x20fa0ebc0e30add))) (q (q (w 0x6a0edc5d30e5e 0x22ec17d41df81a2 0x20f41eb81fb8636 0x85e23d88ce8407) (w 0x1c5210cc43b0a0d 0x8438b422b86f6 0x94c3a44239804e 0xeac029824a84bb)) (q (w 0x5ac0b6804484eb 0x148400083508523 0x151c2e185d5061a 0x10d423781c90e9a) (w 0x1cb408e83e50762 0x16f42df875d0efe 0x12fa000c3b50b72 0x155a0c8c191030a)))) (q (q (q (w 0x7dc21982b103aa 0x7c433b41f782da 0xa6607185ba83e3 0x1a1a161c841072d) (w 0x124418a42cd9212 0x11a43a642d98d66 0x115434342dd88ce 0xc4e0718558861b)) (q (w 0x62e22786550315 0xc142e3832f0585 0x1b240d288130b26 0x69624c860b0696) (w 0x1a1a182c8c70d0d 0x1524318431f8bd6 0xcbe11e82550a46 0x13e41a4c65310ad))) (q (q (w 0x143c172864e869b 0x120430e84cb0766 0x182411787a486a3 0x8bc343436d8866) (w 0xdc62538686845f 0x1a1a1bbc5110a69 0x1444256439d8e3a 0xece28f8686873f)) (q (w 0x9021dbc5190d0d 0x14441f542418a22 0xf361eb8686878b 0x1a1a1ebc51107d1) (w 0x147434343dd87c6 0x8f611e868687c7 0x12aa1f4c7c50d0d 0x1e9c34343eb8a22)))))) (q (q (q (q (q (w 0xfee288885487eb 0x1a1a1ffc84d0d0d 0x144443e44038906 0x101e45f8686880b) (w 0x1a1a205c88f0d0d 0x1444307425984b2 0x10ce2888888882b 0x10da221c51108b5)) (q (w 0x18c434344378a22 0x11564468686889f 0x1a1a22dc8870d0d 0x2204343446792c2) (w 0x11be344868688d3 0x1a1a241c63d0d0d 0x190c3434487890e 0x129e47386868923))) (q (q (w 0x1ee2255c5110dfd 0x144409a44ad8a22 0x134628889bc826b 0x8fa269c9250d0d) (w 0x144424e423f8a22 0x95612a8686893b 0x1a1a00ec01d0d0d 0xda434344db933a)) (q (w 0x13963af868686d3 0x1a1a119c2330d0d 0x1f7c343438d871a 0x13fe288887e89d3) (w 0x1afa28cc5110f0d 0x14443a3451d8a22 0x148e28886f68a3f 0x212a29ac89f0d0d)))) (q (q (q (w 0x144413045478a22 0x5a60b4868684c3 0x220a2aec51110d5 0x1bac34345698a22) (w 0x15d641b86868adf 0x53a2bcc71f0d0d 0x14443ab414f8a22 0xd3e1a786868af7)) (q (w 0x1a1a2c9c5970d0d 0x20c34341118222 0x165e3d986868107 0x1a1a121c5110485) (w 0x58434345278a4e 0x7360e6868682c3 0x6a2ddc6a50d0d 0x14440ef401b8a22))) (q (q (w 0x80e101868683bf 0x1a1a288c7e70d0d 0x59c343423b8476 0xf7e1ef868682cf) (w 0x1a1a197c32f0d0d 0x128439e436d86da 0x113c3aa82b48b7b 0x171e3f5836a889f)) (q (w 0x133a2e7c6650fc5 0x5cc34c45d581c6 0x1bb428645d98d36 0x29408a812a8bd7) (w 0x17f6262861a814b 0x1142304c3bb10bd 0x8943a8460d844a 0x114e32f84528c1f))))) (q (q (q (q (w 0x2112075c0eb0125 0x96c14b461b831a 0x9a400a82668c63 0x200c1688768802b) (w 0x56c431868284d3 0x10b4326463d82a6 0x95405684828c87 0x161a12ac259061a)) (q (w 0xc2a12cc3c907f2 0x120e2e183c98796 0x29c120458785ba 0x1916159812904ae) (w 0xba22a8c55104d9 0x48c0224653850e 0x6e06c801a8cab 0xf6a304c6090ae1))) (q (q (w 0x197c20946618f16 0x30c071867f085a 0x270c10c4413878e 0x35409f857f01c6) (w 0x1c3c1d242198826 0x1fec10143a580de 0x14409342038ad2 0x50c35c4051808e)) (q (w 0x181c361800a8ad3 0xf3420e80af0e1e 0x187417346078826 0xeb427784f30902) (w 0x1dc02583a30cee 0x2bc071800b06c6 0x197e209841d01a6 0x34c32f881b0755)))) (q (q (q (w 0x197e209841d015e 0x9c16686070515 0x86432f80db083a 0x1c02013c413015e) (w 0x2bc10c80db0f02 0x106c20e802707f6 0x1f3c3b240db8826 0x36c06987810752)) (q (w 0x107401383fb015e 0x1af2013c4130836 0x141a06dc413015e 0xa2e07186d10cca) (w 0x4fa06dc21901b6 0x104c06d80af0d7a 0x104c20e80271152 0x1dfc10485ea804f))) (q (q (w 0x11ec0a083e50bf6 0x117c277846509e6 0x1f4c024804b0cee 0x1fb41d687ab06be) (w 0x1fb4010870f0016 0x2bc01383d50f56 0x187a013c413083a 0x104c20e83ab015e)) (q (w 0x195c3d7868281b7 0x19dc2d484810c3a 0x36c00283a511f2 0xf5420e821901c6) (w 0x9c20987eb073e 0x6642ae867a81b7 0x184428b84e3044a 0x126424d87750c5a)))))))) (q (q (q (q (q (q (q (w 0x166433c86850d06 0xd1c22b836111ca 0x38c3f5839f01b6 0x104c10c80af078e) (w 0x8412540db804e 0x36c20e80af0016 0x1dba166c0270826 0x38c240863709f2)) (q (w 0x19dc13a81fe87cb 0x87c136815302b6 0xf9610c83e48937 0x30c071849b1139) (w 0x10741f285290cf2 0x1a0c24b85af0952 0x38c01380db0432 0x82431443e58826))) (q (q (w 0x126e03180770cee 0x19ec0bf87b50ced 0xf943ba8517044a 0x1a141e382cd0936) (w 0x1a0c24c862d0c16 0x38c01382190cf2 0x1ab43fd81fa859b 0x107420d85e711ca)) (q (w 0x91c14f822887cb 0x9ac13680a305ba 0x17c42d784170702 0x127c26784970d92) (w 0xd1c194833b114a 0x80c31d81fb02a6 0xf3434083c701c6 0x7ee2ce86768147)))) (q (q (q (w 0x7ec25f84c30ff9 0x18c3e786770412 0x38c1e683e50146 0x19e406d80af0186) (w 0xeb401386850432 0xb3420e841b0bce 0xe7c25540a38826 0x104c16680a3015f)) (q (w 0x1444014027804e 0x19417d40518262 0x1bc1d28357008e 0x13e40de40478e1e) (w 0x28e1b0859e80cb 0x107a06dc21f1139 0xf1400e41fb804e 0x16c4cd812a8407))) (q (q (w 0xbe423c820280b7 0x8a605e81248433 0x228a00fc01f07b5 0x1592123c83d004e) (w 0x1cda14fc079063a 0x7d2166c2470d6e 0x7d60b585531122 0x64c048813d102d)) (q (w 0x54413f8295031a 0xb2c399856f08ce 0xae408d8121058e 0x109208dc0e31256) (w 0x12c428b82fd078e 0x64e1ec88b08243 0x1822194c2150ced 0x11ac37742e385c6))))) (q (q (q (q (w 0x156a19dc44b0ab2 0x12621abc06900ce 0x38c362438181c6 0x476217811c874b) (w 0x123c16e832d0585 0x1b7c3e1432d81c6 0xf96387832287b3 0x5e2113c0cf044d)) (q (w 0x5e6004800701fe 0x2da209c0cf0845 0x38c0f440b787ba 0x79e07181e683d3) (w 0x9aa176c0e305d9 0x38c174426b81c6 0x106e071844485d3 0x9b2133c0e304cd))) (q (q (w 0x38c225426d81c6 0x10960718450883b 0x1252217c0e30901 0x38c2c1444581c6) (w 0x114607184968897 0x5ca235c0e309f9 0x38c2b8417381c6 0x1206071879688f3)) (q (w 0x192a247c0e30c49 0x38c326449581c6 0x57e071815e892f 0x194224cc0e30c9d) (w 0x38c283449b81c6 0x1ee071807a8963 0x792267c0e30d21 0x38c20441e581c6)))) (q (q (q (w 0x138e07187068813 0x1fda27ec0e30d91 0x38c346450781c6 0x156607188168aa7) (w 0x43a2adc0e30ed5 0x38c0de410f81c6 0x157607187fc837b 0xb0a0d2c0e30349)) (q (w 0x38c13742c381c6 0xd46071835084df 0x173a032c0e300c9 0x38c329456581c6) (w 0x160e07186428ae3 0x114a2ccc0e30c19 0x38c3d0445381c6 0x16a607185d88b3b))) (q (q (w 0x1d122a8c0e30aa1 0x38c00a45cf81c6 0x9660718258802b 0xcea171c0e305c5) (w 0x46c27440e381c6 0x80e101891e8237 0x4620e6c1b90399 0xd841d582fd085a)) (q (w 0x17a4024867f078e 0x16aa19dc7eb0702 0x195c33d866f040e 0x1cd2103c6771006) (w 0x1dc10344e986c2 0x28c037839302d2 0xd8435d406f89d2 0x1eda103c06f0092)))))) (q (q (q (q (q (w 0x1bc19d820706c2 0x81e39283a280df 0x42c22f82cd0089 0x1bc1b08005093a) (w 0x1d2c4e58206859b 0x118c22f8353004e 0x1bc1b080090af6 0xea419c841e840f)) (q (w 0xcee21b874b061e 0xcec22c80270829 0xd8400480050c76 0x81c02482cd00de) (w 0x157429c81188677 0x17540d185ed037a 0x13c33b83ad1006 0xbf41e3867f020a))) (q (q (w 0xd8419d84590756 0x81c40382070092 0xcec35d874a8677 0x81e1b082070092) (w 0xfbc2d485ab0cdd 0x7fc10083eb02a6 0x41432088030eda 0x23e42cf82fd009e)) (q (w 0x1bc166820700ee 0x52c0bb406f86c2 0x1402788fc8297 0x1bc03b83610c76) (w 0xba4108896482ef 0x11442e082078e82 0xd840bb859e859b 0x5041a6417780ee)))) (q (q (q (w 0x1bc08283a70e1e 0x154a19dc36100ee 0x1edc07a80c5085a 0x1e04047808d0cfe) (w 0xe9c17e86bb0676 0x1904037800901be 0x1403b817711f2 0xd8403b859f06c2)) (q (w 0x140048660811b 0x1c941bf408f8146 0x28c1b080270746 0xd8423183d51396) (w 0x23c216841c8147 0x117c23280a30cfe 0x11cc26d408f86c2 0x13bc39d83eb0c26))) (q (q (w 0x124027836107de 0x3c1e940a3811e 0x158c11085e3060e 0x71c2f682050cfe) (w 0x123c12a82490446 0xa9c13185d503d6 0x19ec0d0815b0c1e 0x111c33c86850d06)) (q (w 0x1bc01b80a30952 0x42c07d808d0cee 0x175c3db4037811e 0x1a1431683ef093e) (w 0x19dc30782250702 0x19e435d80fb011a 0x19ec024836100de 0x98a037c08f0216))))) (q (q (q (q (w 0x19ec037843d057e 0x3ec04686770cde 0x23c01b810b020a 0xdc480800a806f) (w 0x2363f5845c80df 0x49a047c52704a9 0x1be43b840a38166 0xfc15140c5892e)) (q (w 0xb4c09740f58542 0xb84150410b80ba 0x11442b68573091a 0x169a0bbc2250702) (w 0x3da0a5c1bf0296 0x97424240df81be 0x81610983da838f 0x886069802f049d))) (q (q (w 0x49c01980bd02a1 0x1b4098864110e6 0x88e40183db00ae 0x92612f825311e5) (w 0x108a0cbc1970ced 0x9aa060c0c109b2 0x3160ad80c50186 0x94e04c838b0121)) (q (w 0x4fc401853308e9 0xe44279882684ab 0x10bc30e85ad08ae 0x24c10080730cfa) (w 0x1b9402f809b04aa 0x4fc01781311006 0xd1c298425587b6 0x9542ea85e11156)))) (q (q (q (w 0x24c03180730cfa 0x4c422086e500be 0x4fc1ed802f1006 0x26c445812a84ab) (w 0x54418b834484bb 0x97e02f805d05f6 0x97c131c69d0125 0x88407880f7017e)) (q (w 0xf6c069802f04aa 0x956098813f1006 0xf6c098802f04c5 0x2fc12f4263827e) (w 0xbc11080f701e2 0x98c09f80d307b6 0xbc060425f8262 0x97c099814101a6))) (q (q (w 0xe32060c0070262 0x56c0f4859b098a 0x19dc10080630d06 0x4ce09a83db00e2) (w 0x15bc13d811504b9 0x238c25f81330cf2 0x9401180d3000a 0x86440e8255026a)) (q (w 0x26c00380730b5a 0x4c4017809300e2 0xf6c40186e500be 0x4fa039c13f0182) (w 0x7fa060c3db005e 0xa5a08ac1fd0da6 0x15541bb83e304fa 0x4540c6872703aa))))))) (q (q (q (q (q (q (w 0x864015838904a6 0x207c34e842705f6 0x3c405f870f0a66 0x1c098822101ee) (w 0xf6c40180c100e6 0x19da099c13f01a6 0x24e425f8135821e 0x96c0a8818d030e)) (q (w 0x3b44ae810b025e 0x1adc40183ad0262 0x1cc1ed86e50716 0x1a02076c13f0266) (w 0x1a142ea85e103da 0x94c0dd806309de 0xf6c00281311272 0x614016410b8cfa))) (q (q (w 0x60c0a8810b010e 0xeb408f82cf05a6 0x2f41ed83890e1e 0x4fc401813101de) (w 0x235414c8682810f 0x15542948377076e 0x3b407780bd010e 0x200c06081310832)) (q (w 0xce435b842b01a6 0x10fc37283890e0a 0x21e09f813300e6 0xeb42aa85290b45) (w 0x80435b83890856 0x1b9406085ad04a6 0x10a419086830262 0x4fc09980d3010e)))) (q (q (q (w 0x4d2076c07307b6 0x3bc05e8151042a 0xf6c401813f0262 0xc8407682d30c36) (w 0x21c2d6842904a6 0x200c06083ad0262 0x4cc37283db01a6 0x11da039c073027e)) (q (w 0x21e40183e10202 0x21c00581050e69 0x1542060c80300e6 0x35433c82250c7a) (w 0x63433b80f70186 0x54401a80910f4a 0x25b41cf86e505f6 0xd6c04680bd017e))) (q (q (w 0x1440828365009a 0x21c005847b00ae 0x200c09f80730262 0x146060867b07b6) (w 0x18c2043c70f074d 0x30607980f10066 0x34e31c82e10b31 0xe1c1c5872b0789)) (q (w 0xbe41e140ed85f2 0x2cc31040f1878a 0x3c41aa40f38436 0x17bc44c86d881e3) (w 0x1a141cb834b0bba 0x3cc005805701e2 0x4c41e38419112e 0x1a041ed8803075a))))) (q (q (q (q (w 0xc9417e867d00a2 0x4fc06a833100e6 0x1a041d682c281e3 0x41617e867d00a2) (w 0x9f4219822d0485 0x1a141aa87f50972 0x1b941c58389020a 0x35407884230f9a)) (q (w 0x144401813f0262 0x3c61988073064a 0xf12082c0bf0ad1 0x108a085c0ed0166) (w 0x218406180fb01da 0xf0c38581990b32 0x19ec09887f506e2 0xbf433c82c30d0a))) (q (q (w 0xc94340867d075a 0x4fc401833100e6 0xe241e140ed80a2 0x47c14380ec823f) (w 0x3b619880f10cf2 0x178431684490d65 0x6642ea838110c2 0x89407686e50e16)) (q (w 0x47c3fa849f06e2 0x3c433c82c30d0a 0x1cc17e8331064a 0x1a0433d813f075a) (w 0x1a12076c67d00a2 0x1e2403184ef03da 0x173c01982010122 0x17842aa82b91132)))) (q (q (q (w 0xa1c22285d50a52 0xf6c401813f0262 0x196444c855481e3 0x47e46a83b3076e) (w 0x47c099c0730089 0xf7400580f10cf2 0x1cc09884290216 0x10ac3408803075a)) (q (w 0xe2c21f86b70e0a 0x3c609f86e50712 0x1c6c2e7820110e5 0x10c09382870572) (w 0x35406780e70cf2 0x14409880f101d2 0x1adc076867d1006 0x39e09f86e50716))) (q (q (w 0x34a074c3cd083d 0x107c06183fd117a 0x2fc0748131084e 0x43c2a6860281a7) (w 0x7b433b87690d0a 0x18c16d806d0092 0x200c02b8681075a 0x24c42c9404987b6)) (q (w 0x13c13440e9821e 0x19dc11a81ff0f4a 0x9ac0a9804901d2 0x19e433e83ad050e) (w 0x30c1ed880300ae 0x11442d785d50bc2 0x4fc29d846b0c2a 0xfec21380730016)))))) (q (q (q (q (q (w 0x3b4073841f0406 0x2c02b80d300a2 0x19ec1ed880300e6 0x3b4073853b0cf2) (w 0x33c2134049827e 0x4fc07680e70092 0x103401380c08093 0x13cc294884f0aaa)) (q (w 0x187431b850910f2 0x11427c84c5085e 0x4fc05f83db0262 0x1cc060c6831006) (w 0xf0438786e5048e 0xeb409f83db077e 0x1d433b40498092 0xe9c453814a81a7))) (q (q (w 0xcd403a88fd0182 0x31424b86770926 0x182c022867909f2 0x1cc22883810b5e) (w 0x306341804907b6 0xd438687d70015 0x4c440180c105ea 0x30602483db00e6)) (q (w 0x12dc0cc849f0f91 0x230403182fd03d6 0x56c1c0860b0d9a 0x1ba44c5859c818b) (w 0x19e40ad80c50d0a 0x19dc22885a10266 0x17c341867b0262 0xf6c220843f05f6)))) (q (q (q (w 0x31606088030092 0xcc102885b0149 0x1d404980970666 0x1440988059018a) (w 0x110421f82fb00be 0x304401804907b6 0x24f433b40a5827e 0x55c29585148183)) (q (w 0xbfc29d8679044a 0x13d427b882b05fa 0x3161c0860b0942 0x21d419280f30841) (w 0x20e41ae82f50016 0x200c039813109d6 0x31426e40e787b6 0x203a062c4a10696))) (q (q (w 0x31434280e709e6 0x187434083eb098a 0x13243158611085e 0x4fc33d867d0d06) (w 0x25a062c051014a 0xe4416887210f4a 0x68427986770226 0x12841a585bd09ba)) (q (w 0x1a0433d81310d0a 0x200c1ed805f0cfa 0x2e405183a081cf 0x13ec4a1800b10ea) (w 0x1b94427805f01ce 0x132430880c50882 0xfac40183db0d06 0x12402880730262))))) (q (q (q (q (w 0xc7a051c13f014a 0xb944a440c5819e 0xd741c884f3092e 0x173a073c42f0c3a) (w 0x1142e484f90402 0x1b6420b82b901f6 0x1b9407386850696 0x17c403981310856)) (q (w 0xf6c02b86830baa 0x63438d837281cf 0x3dc04d8093049e 0x39c2138325066e) (w 0x12409883a1078e 0x19f40288681003a 0x4fc062800b00ae 0x28c4018073014a))) (q (q (w 0x18a433b40e787b6 0x24c10087a500c6 0x15c05e80e50136 0x24c019889881d3) (w 0x49c097871b01db 0x35433c80e901e3 0x1a0c005805701ce 0x124039813107b6)) (q (w 0x314028801d1006 0x28e052813f0146 0x108c17d80b312e5 0x29606780b90ef6) (w 0xf42062c4410bb5 0xc5420b84dd07e2 0x175426485f10c22 0xdbc1a5839109e6)))) (q (q (q (w 0x2425785bb0d0a 0x19f434080fb013a 0x1d2403f873081cf 0x4c40ee86390cf2) (w 0xb6203fc2b900e6 0xd1c2ea85e10be2 0xbf4073807f0722 0x19ec34084290cfa)) (q (w 0x3ec05980b111a6 0x213c02f8127025e 0x4c420780c505f6 0x33c004804900a2) (w 0xf6c05c80a30ef6 0x1014427407f9006 0x28c0288247003a 0x1e9433b40b19006))) (q (q (w 0x2fc44c8042818b 0x35444b8423078a 0xf6c40180510262 0x18e2073c0b100fe) (w 0x49c02180fb0572 0xe442a6812a81d3 0x394049804d0e36 0x2fc1e282fb0846)) (q (w 0x2c02b80490262 0xf6c401807300fe 0x28c02884050162 0x4c4073867901d2) (w 0x2c02b867b00a2 0xf6c401807300fe 0x4c407840e78162 0x2c02b80510092))))))))) (q (q (q (q (q (q (q (q (w 0xf6c401807300fe 0xed416a40e98162 0x12c33b84a70d0a 0x8043d28063009a) (w 0x4c4072809b0126 0x144340867b0092 0x15c05182470cfa 0xf6c039807f0016)) (q (w 0x200c07480bd01ce 0x26c0c680f68147 0x4c405188990066 0x1fc00580570092) (w 0x26e40183db00e6 0x54417d81d90225 0x24c04b8033006a 0x2fc04d87690e36))) (q (q (w 0x15c05880e9017a 0x4c440183db0016 0x1fc024805100e6 0x4bc38d80ea812f) (w 0xf6c40181310ed2 0x1442208049109e 0x1cc03f800b00ae 0x26e04b83db1006)) (q (w 0x1e7a051c84f1005 0x28c1c884f309f6 0x15c33d84c90c22 0x19f433b83db1006) (w 0x124330804d00da 0x110417d80510d02 0x1cc03f800b087e 0x26c076809707b6)))) (q (q (q (w 0x200c1ed800b00ae 0x124039813100fe 0x1344bf4049827e 0x11d4005803508de) (w 0x2341f487f1044e 0x1cc09881070fd6 0x1241ed8803027e 0x15c00e812a806b)) (q (w 0x124098810307ca 0x3fc05c80b680a3 0x124039800b073a 0x14203fc803027e) (w 0x1fc1ed8035059e 0x4fc20180491006 0xb3c3b440519006 0x198404dc01d012f))) (q (q (w 0xd4004807300aa 0xf6c03f80570206 0x492004c8030092 0x26a02ac0bd058e) (w 0x63437180bf0e1e 0x54401987890126 0x15401a81ad0096 0x1fc08183db00ae)) (q (w 0x4c4024813f1006 0x1c3c05f86e28137 0x24c0488367031a 0x1f1c02340918066) (w 0x49402d801d017e 0x2440a882cb0256 0x15404d8009009a 0x1fc081805700a2))))) (q (q (q (q (w 0x4fc0248131006a 0xad2004c3db1006 0x1f640058103035a 0x1cc098805d0596) (w 0xf6c401813f0092 0xd615a8048803b 0x11e40182cf0091 0xd2028c0d5112d)) (q (w 0x1244018103008e 0x1a0c10b8404806b 0x14433c848f02b6 0x4fc02481310672) (w 0x2600483db1006 0x2417d8387012d 0x8040c686e3017e 0x12c3c486770126))) (q (q (w 0xd40cc81b300a6 0x40c02a81510066 0x200c09f80490262 0x1bd2004c01d07b6) (w 0x5440198601031a 0x33c05c8055024e 0x4c4004800b01fe 0x200c09f804900e6)) (q (w 0x64a004c01d07b6 0xcc17d81510462 0x3fc06780b90bb6 0x17c00586e50fae) (w 0xf6c00e800900ae 0x1cc098813f1006 0x66c30b40098092 0x440098172803b)))) (q (q (q (w 0xfc02084fc8027 0xfe0d48676806b 0x792020c9230ced 0x74c33b4047857a) (w 0x12e26786768093 0x161a028c5070ced 0xc4c2f684890656 0x25f2029c5d5083a)) (q (w 0x13e42584055847e 0x17624d86a080b7 0x160a02fc3bb0625 0x454242407389f2) (w 0x246216849480ff 0x52049c6ed0749 0x71c03f40158b1a 0x1f4219407f82da))) (q (q (w 0x1dc13a876c812f 0xc6c2ba81230016 0x1fc358876c80ef 0x1fbc26887608137) (w 0x5b404d806300da 0xf14200804280db 0x50c2118405014a 0x8441de841a8087)) (q (w 0x10b4123867e8137 0x29625880a38856 0x15c06e82770451 0x1db403f87a5009e) (w 0x13e0b681fd0b4e 0x25c03f405780ea 0x1b433b407582da 0x439682ea80db)))))) (q (q (q (q (q (w 0x19da000c3b50b7e 0xf041d1405580aa 0x11d4037407f8622 0x11b416088b880df) (w 0x5b41ec800a812f 0x1fac3f788048163 0x12d400540b7806e 0x1fac23d840b017b)) (q (w 0x33e0428044817f 0x72200dc01b0089 0x35630e84350872 0x15141d884350391) (w 0x19da06ec3b50936 0x253c184401b8036 0x39e32a867681cb 0x252428781cb0455))) (q (q (w 0x1314146828f05be 0x3ae06c804481d3 0x3b6387876305f5 0x3c62b5863307ed) (w 0x20a079c22f0f61 0x20fc2a2842b08ca 0x1c603886768107 0x1e60228079019d)) (q (w 0x11e2067c6e511d9 0x356217849b01aa 0x42e17883790391 0x2433f843106a1) (w 0xa0c10782ec8227 0x35e06b831e823f 0x2f2091c1ab1365 0x20c215846508aa)))) (q (q (q (w 0x20e3f5849b0a8a 0x1fb409e80a90679 0xc443c9807f1032 0xd7c09884750202) (w 0x23fc47e407f82fa 0x42c23c40a98756 0x10e402f40bd8772 0x10bc30e80bc80bf)) (q (w 0x1b940fd80ce817b 0xe92067c2fb061e 0xf8420941018dae 0xf1c42887a88217) (w 0x2c1b2845908be 0x170c29041258216 0x1784340833f065a 0x35434141278baa))) (q (q (w 0x432095c4d7087a 0x23426d80bf0216 0x1b442cb84650cfe 0x126c23c83a50856) (w 0x1a0c3338124811b 0x10ac08080d50cfe 0xe04316867d0936 0x135c36b847908ca)) (q (w 0x35636b8312817f 0x145c1e3831909f9 0x482085c3810c5a 0x1dd4112848d0186) (w 0x18b430584510b5e 0x5ac33b410d8702 0x4be0b78676824b 0x19da099c1b30ced))))) (q (q (q (q (w 0x59433b413583de 0x52e10986768283 0x19da0abc6cf0ced 0x1d6433b41658f7a) (w 0x5b6221867682d7 0x19da0b7c8430ced 0x242c33b41739236 0x61645986768307)) (q (w 0x19da0c3c4610ced 0xd6433b418d9002 0x66e2ab86768327 0x1b820d4c7790ced) (w 0x7843ed41ab83c2 0x6ce23f8676835b 0x1e520ddc2330ced 0x1df433b41c983c2))) (q (q (w 0x766338867683a7 0x19da0eec1e10db9 0x3f433b41e58ece 0x7ae47b867681fb) (w 0x19da0f6c51d0ced 0x248433b41b5836a 0x7ee139867683df 0x11c20fec9030ced)) (q (w 0xaac33b41e183c2 0x58e0b1867683ff 0x19da066c0cd0ced 0x6dc33b42038daa) (w 0x2260448676836f 0x19da102c9390ced 0x77c33b416182c2 0x5fe0bf867683bf)))) (q (q (q (w 0x19da108c23b0ced 0x8e433b4213922a 0x7de0fb8676842b 0x19da10cc4d30ced) (w 0xdb433b41118222 0x88614886768437 0x19da113c7550ced 0x1f2c33b42298faa)) (q (w 0x8b622786768457 0x19da00fc01f0ced 0xa7c33b41f583ea 0x45608a8676845f) (w 0x19da0e3c1c70ced 0x1d433b42238446 0x48e091867680eb 0x19da119c6b50ced))) (q (q (w 0x2a433b40b18162 0x1de03b86768153 0x19da03cc0790ced 0x13c33b405780ae) (w 0x8d6004867e809f 0x172c10682510291 0x47c29e8571017a 0x8d421a843905da)) (q (w 0x160c24b85b90c6e 0x13e4262867b0a96 0x2f626b868304ca 0x83c10682bb01e1) (w 0x10bc2f985590c6e 0xfcc18540f1850e 0x160431785d10a5e 0x47e15e82bb0b0a))))))) (q (q (q (q (q (q (w 0x1e8a106c2b90e81 0x1ddc005420f82a6 0x69c05085948473 0x9ac01d800f0386) (w 0x18a4292862304ce 0x3e104826f02b6 0x16a050c31d0a85 0x8ee33f81a7885a)) (q (w 0x8fe123842b00b5 0x8ea029c42d00a5 0x99411f824384ca 0x2fc021423f817a) (w 0x1b44061866f08ca 0xae415f84790856 0x1b5c02d8349084a 0x2f413284f90d16))) (q (q (w 0x90c11f867b044a 0xaec0bd80148087 0x156442b8623057a 0x5611284510b5e) (w 0x157c2c082bd01e9 0x14b42ff815d0b1e 0x16bc06480c7099a 0x109424c84450b62)) (q (w 0x2fe11284c908a2 0x2fa03fc07f1201 0x8d425780bf885a 0x19ec13284f90086) (w 0xe44304043817a 0xb5c0a481e30ace 0xaf415d86230512 0x173c2d780c9018e)))) (q (q (q (w 0x8942288425046a 0x13e433d81bd0412 0x9b2021c04304ca 0x99a061c0c902b2) (w 0x11142d7852901b6 0x10c1aa40db88a2 0x54c4c84043817a 0x10ac262810c817b)) (q (w 0x13e40d3805b0cfe 0x10c13286830cf6 0x8d4039868281eb 0x3d613280f500e7) (w 0x17dc35180dd0d5d 0x155206ec42f0c3a 0xe642328505041a 0x69401a803b0916))) (q (q (w 0x14541f983cf0a52 0x17542f885e10a2e 0x13cc2de83810c5a 0xd2c26e84f509ee) (w 0x5201ac4c90c22 0x3d433d84af050e 0x99427c80be802b 0x19ec11a80f5095e)) (q (w 0x2fe1a18015802a 0x4a420080b907ad 0x1e6205cc47b0a26 0xaec15e80c702aa) (w 0x17e401c81770b6a 0x1a143f481a10c1e 0x16bc11280c30b42 0x82411a804308a2))))) (q (q (q (q (w 0x5605f80150cf6 0x13dc2da880d09bd 0x3c201cc2c5033a 0x5433d8683098a) (w 0x2fc1328072817f 0xb8c0468126817f 0xaec42b867d0dae 0x13e402f80a3086a)) (q (w 0x69c342805b0d16 0x2fc257867b0086 0x36a02dc01504ca 0x6640a984df093e) (w 0x184428181a30b66 0x47c2e7408d8992 0x12bc1c980d3011a 0x133426585d50bda))) (q (q (w 0x102c19f40c3888a 0x36e03180c10a62 0x2342e7878d0a19 0x1b5c225846501b6) (w 0x111429480c30cfa 0xf6c27c8985085a 0x187411a82651006 0x17542f0842f0c6e)) (q (w 0x5405f867b0d0a 0x1022046c04300b6 0x14bc4af83f90a02 0x16142c4862f094a) (w 0x111415d82bd0ac6 0x2614216826f099a 0x16e411a826509f2 0x1324308842f0c6e)))) (q (q (q (w 0x2fc257867b011a 0x10c02d8685002a 0x160c0748740802b 0x51433f861d0402) (w 0x19ec022801b0a96 0x135c00a86790d06 0x5407386788087 0x24433f40438086)) (q (w 0x5433c868300f2 0x34406640438086 0x29413f89c30df6 0x16e02180150cf2) (w 0x16c1cf80550cf1 0x24a02dc043002a 0x2dc48b867f01a6 0x5433c85c5006e))) (q (q (w 0x1bb413f821a80f3 0x1dc33f83a5014a 0x16c1aa867900f2 0x19e2021c0150086) (w 0xc4022405b802a 0x10c00a867900ef 0x48c14980cc80f3 0xc41ed813f01a6)) (q (w 0xf6c02b8802811b 0x19e404680090262 0x10e0218079002a 0x15e12583af064d) (w 0x3a203cc39f00a9 0x18d40de842f0c3a 0x1dc26b80430d06 0xfb40a3408d80b6)))))) (q (q (q (q (q (w 0x50c2e6802d01ee 0x17c01780d10c92 0x13d403180450dda 0x19bc2b581530d82) (w 0x123c30e85a10a16 0xaf413f89c3051e 0x131403d85ab0576 0x6f40d0842f08a2)) (q (w 0x1a1434182090c6a 0x16c04680430cf6 0x6f418085b4805b 0x16c03b802c80f7) (w 0x15741bd81c4805b 0x128c28a85370a16 0x15ac14e86050c32 0x18742d0862d02be))) (q (q (w 0xe0415d82bd051e 0x18d40de842f08a2 0x10c26b83550412 0x5433d802d095e) (w 0x168415d8046811b 0x8242288635037a 0x211c0f0800a808f 0xc6c0e783ad0dda)) (q (w 0x68425780468123 0xb4021808d0d0a 0x1d32023c67b002a 0xdf426586810906) (w 0x10242ae806f07da 0xeb41e0870f05ce 0x17542f682090726 0xa037c42f0c3a)))) (q (q (q (w 0x18c2be81e7033e 0xbf400b83a90196 0x1fc34084530912 0x1bc191800b013a) (w 0xc41ed80e10146 0x19ec257813f1006 0x8240168355046a 0x11442d085d50bda)) (q (w 0x5433c80470086 0x2641d6855c8007 0x12f44d480330986 0x132c17940178c8e) (w 0xeb41f685770aba 0xdd41d3808700d6 0x13f44af8347007a 0xf6c0408017093e))) (q (q (w 0x18440988393027e 0x18c0a982090992 0x16840d085b50022 0xb410481ab08a2) (w 0x1a1422885a10cf6 0x19e402380430006 0x1644894003802a 0x195a008c70f0752)) (q (w 0x19fc2ad801b00da 0x19f4080849b076a 0x5e00180150cf2 0xc33e83b50255) (w 0x7b40a84017802e 0x17140018075038e 0x7a405e839a805b 0x10e1da81ce807b))))) (q (q (q (q (w 0xc00b80478cfa 0x15400d867e802f 0xe7c02d80030202 0x19f41da81cf002e) (w 0xe5c340401b8006 0x15fc29d851105fa 0x1784215843b0da2 0x19fc1da85d50936)) (q (w 0x19f434283b5074a 0xc00b801b00b6 0x48c0df81f8802f 0x30406282210112) (w 0xbc09c8007000a 0x4c400a867901a2 0xf6c36b8045021e 0x5433c813f1006))) (q (q (w 0xb200dc003002e 0x244b180b1052a 0xb600a867903be 0xb41118329036d) (w 0x2400185c503da 0x5c09f80150cf2 0x96400e402d86aa 0x12ec0a9849f091e)) (q (w 0xd0408c82fd097e 0x130c01e806700d2 0x82442c855d06fa 0x177c2f68465005a) (w 0x44c204861d0e7e 0xd542a5846b0baa 0x1b5c33e867b09ae 0x5c11a842d0006)))) (q (q (q (w 0x13c03c80da803b 0x5433c867d0262 0x1194004846b0bbe 0x8d400186d70812) (w 0xaec2e7402d802e 0x13dc266815f051a 0x82442c81a10aba 0x11ac3bf873f005a)) (q (w 0x200c36b801d0d0a 0x19f433d8017002a 0xf6c00d84af0006 0x127c4644003802e) (w 0x5e14d8002802b 0x261c40785390935 0x10bc2dc861d00a2 0x13cc278835f0006))) (q (q (w 0xfac4788803036a 0x14200dc0030bea 0x101c11c40018002 0x17d40bf835f0152) (w 0x19ba00ec67d0006 0x111c33c82870002 0x17d4478800309ae 0x23c4401801d0006)) (q (w 0x6001801b0bea 0x14410a827f0e05 0x252431385c1008a 0xfac0da84f303de) (w 0xed4208401b8006 0x804401801b0d42 0x23c41a3835f00c6 0x13c427987c10cd2)))))))) (q (q (q (q (q (q (w 0x17d41f581b503ea 0x9c200dc0030002 0x400d892b02c2 0x1552000c0030bea) (w 0x144c39c85b704c2 0x41c167851b08f6 0x9c213401b8006 0x119420e842b083e)) (q (w 0x156415c82b30a3e 0xd4c4e580cf0cca 0x63200ec0030e72 0x9c11380bb0e1e) (w 0x9fc33281630066 0xb340a8845d0402 0xaa42a787410ab2 0xc01f82b90592))) (q (q (w 0xb623282b6804f 0xbe00180b50f76 0xbc291802d0aa9 0x9c00182b30cfe) (w 0x1ce41308061003a 0x4cc01f842f0bee 0x159200ec0030036 0x7fc05081370402)) (q (w 0x2c11d877711d2 0x4099801d0212 0x25c2a2401d8006 0x1a842f985710762) (w 0x144c27388ae804f 0xb3c10b851b08f6 0x117a016c003020e 0x42c1a3821f0bca)))) (q (q (q (w 0x9a017c00309fa 0x16e401786ab0942 0x16ca017c42f0bee 0xed4215855d0d3a) (w 0x17f40a9867d0936 0x13e23586f1098a 0x13c33e82450cfd 0x1a52027c46b0de2)) (q (w 0x424005804f004e 0x10bc2fb85b9005e 0xc016866f0332 0x4cc000801d01ba) (w 0x6c016401d8006 0x6e000801d1006 0x196c2fe80d3041d 0xa1c04d86950d2e))) (q (q (w 0x1bc421785b90096 0x76001880308d6 0x17c146844d0835 0x261c2a283b5085e) (w 0x200c00e866f0096 0x17dc2dc801b11e2 0x6e0018001085e 0xa013c2310005)) (q (w 0x6bc001402d90f6 0x13e0dc8002805f 0xa028c5f50005 0x4240014055873a) (w 0x16e083800280b3 0xa02fc2af0005 0x3fc00140618206 0x1a6158800280cf))))) (q (q (q (q (w 0xa035c2b50005 0xb3c001406d8566 0x1d64c1800280df 0xa01fc03f0005) (w 0x8f400140798266 0x22611b800280ff 0xa046c2a90005 0xab400140938596)) (q (w 0x2663a98002812f 0xa04dc3f50005 0xc14001409d82d6 0x28e48880028143) (w 0xa052c16d0005 0x60c00140a982de 0x2d63e080028163 0xa020c0410005))) (q (q (w 0x225400140b791e2 0x2fe3c78002817b 0xa060c89b0005 0x24ac00140c38d96) (w 0x32e2348002818b 0xa066c0170901 0x66c00140cf8b16 0x3860d4800281b7)) (q (w 0xa073c0170589 0x1ccc00140e984e2 0x3d60d9800281e3 0xa07fc3690005) (w 0x12c001410189ca 0x40e0dd80028097 0xa083c1c90005 0x146400141099342)))) (q (q (q (w 0x3e607c8002821b 0xa08cc1eb0005 0xa94001411f836a 0x49e29a80028247) (w 0xa094c1fb0005 0x5a4001412b84c2 0x4de28d80028267 0xa09cc8b70005)) (q (w 0x15e400141438ade 0x51e0a78002828b 0xa0a4c34f0005 0x734001414f82c2) (w 0x5660bf800282ab 0xa0aec1750005 0x34001415f82ce 0x5861978002801b))) (q (q (w 0xa0b1c1f70005 0x864001416791de 0x446088800282d3 0xa0b5c4670005) (w 0x1914001416d844e 0x5d6116800282df 0xa00fc01f0005 0x46c001417792d2)) (q (w 0x5e60bc80028237 0xd2001c7290005 0x5c01c4035802e 0x1040b28150802f) (w 0xc3402f85c68073 0x59619482048083 0xffc02a822f08a9 0x12a411d8037061a)))))) (q (q (q (q (q (w 0x21e20bdc01b0002 0x18dc04186a1130e 0x116c294842f0bee 0x411d84a9011e) (w 0x6e00f817b0036 0x20e00687770109 0x1b1c02e408f808a 0x30428b82950942)) (q (w 0x3641e3827b043e 0xfc27f836b030e 0x114092800700f2 0x35202ec3810c5a) (w 0x61c13e80d10362 0x49406e805d00be 0x6c4189405d808a 0x1d402083b5030a))) (q (q (w 0x12a4022805d0266 0x6c000808f00f2 0xdc041815c8083 0x20e038834880bb) (w 0x20c0fc820105d9 0x1e8a041c42f0b72 0x494041827f03e6 0x10600d8041008a)) (q (w 0x172041c1371005 0x914085867d0332 0x20c10f80750942 0x1bc4401805b0d0a) (w 0x104341823508d6 0x1a2a000c0010036 0x106036801b8572 0xfac08c854d023d)))) (q (q (q (w 0x1c3c1c2809480bb 0xcc05d808701da 0x9fc33280d310ea 0xae40a882e9040e) (w 0x1704052806d019e 0x62a019c03f08a2 0xe0c1c78157025a 0x107423285550256)) (q (w 0x12b4215842f0bee 0x9c41d80a70e9e 0x1740528033011a 0xce11d816d0002) (w 0x84c036c02b0495 0x34c02b40838eee 0x20c019800907b6 0xce000805d014a))) (q (q (w 0x15e01982011041 0x200c037884f02dd 0x4d41d780570262 0x402e80a50066) (w 0x1ac037801c8067 0x1a0200ec05d0066 0x1a1433e86830b7a 0x2c423586150332)) (q (w 0x405283eb003a 0x1bc401868a803b 0x7600e806b0572 0x5d408181650699) (w 0x59408140338036 0x200c1ed811100de 0x22b200ec01d0066 0x3c40b687f90166))))) (q (q (q (q (w 0x17cc25882010106 0x19e40288159050e 0xce039801d0002 0xc5411984650115) (w 0x70412b89af0056 0x43410082030016 0x48c07c80690146 0x175400d861d0be2)) (q (w 0x13b42798159085e 0x3ec1f584f1068e 0x2c0f8806c80af 0x6c05180a90406) (w 0x74000805702b2 0x138c189401d8066 0x1ddc01583a9075a 0x28c10080550406))) (q (q (w 0x56400d812300d2 0x1b2015c033003a 0x28c02a82030eee 0x74015801b00d2) (w 0x1cc01981590002 0x14a42328554803b 0x140c282853d08f2 0xa1c279842f0c6e)) (q (w 0x1314284402b8be6 0x19e434186d70056 0x74217861d0036 0x14022401b803e) (w 0x41f5808f0162 0x3a406240058036 0x6c0288005029e 0x76047801a800b)))) (q (q (q (w 0x61c215821f0241 0x126c25084c501d6 0x1bc434f86a909c2 0x1141c0862d08d6) (w 0x19fc10f8186803f 0x19f43ba8245006a 0x1bc406e801f0d06 0x19f200fc04508d6)) (q (w 0x8d43428683048a 0x423586f1003e 0x7600e80050036 0x61c06b81690015) (w 0x4cc03a815f0726 0x400284a9003a 0x59c01c40018036 0x6e069834c800b))) (q (w 0x760c781890cd1 0x54200fc05b1005 0xae01f816d02ca 0x302019c5470cfd) (w 0x8ea01ac3290296 0x5b201cc39f0956 0xe7c00080498092 0xab))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1884206),(1,11946664090),(2,93468824289326),(4,1761313),(6,117661637206151),(7,6491138687271034080913202864381999),(8,8523350638984000815243),(9,517972787932028935),(10,1666456668710264914),(11,60153692671441743695742473877177303068),(13,932345188020764704),(14,93469830881326),(15,14698111009),(19,12148170899),(20,111834272426527463511351346),(21,810741950969946158),(22,12148170866),(23,15772000427),(24,113811735502881),(25,104580717454794300018548762),(26,824257149978943534),(27,14698537099),(28,8634116671821660971040),(30,6775072593529606585026371066912782),(31,11611234350),(32,100067504767008),(33,5301985312),(34,15436537990),(35,13824811040),(36,1040455770213335086),(37,1441245343005392928),(39,15771984011),(40,15771983918),(41,4243210554148806836256),(42,1053936330847707182),(44,14698111123),(45,14698127515),(47,12013887643),(48,10537361547),(50,12214198304),(51,10537361555),(52,12617924778),(53,12617859226),(55,1548445),(56,79724190687278),(57,15436529697),(58,12282388594),(59,126457730228257),(60,11476754478),(61,91280651690958680584699936),(62,113259563843727),(63,12013690994),(66,968387731620216967),(68,12282388627),(72,8523364149782949257248),(73,12684992669),(75,12684976283),(76,12617924747),(77,100616455241842),(78,129758144315438),(80,93468824330354),(87,1053969320827805811),(90,129203757498414),(91,14698234013),(92,542282421675042377043832676467),(94,100616455241875),(95,12416622746),(97,12617703571),(101,101167352037490),(102,91284894117780385517895718),(105,113809185431598),(109,101716369686574),(111,4381530368342877992106098234032262),(112,96766755168302),(113,981897974370271261),(114,212949263467218823329530314758),(115,274748167525040156),(120,10537361542),(121,824258247879999602),(122,846763050601955374),(126,7932924208294592069678),(127,103366375071858),(128,846777345796784242),(130,66498779098929819039178891),(131,1053940179675463727),(132,129207784521867),(135,15435694127),(137,5302198305),(138,833264898251276334),(141,100616723734642),(142,1585314902959194137),(147,103366375194738),(148,824257148502597678),(151,127004801294382),(153,12281856078),(156,101716369662106),(158,10201727009),(159,1245217),(160,127004935774254),(161,100614911615090),(162,109413688991858),(163,100067169353843),(164,1040440377856041074),(170,129208119550066),(174,986388935117717638),(176,15167807602),(177,1040432131183296558),(179,12148097178),(181,101167351783538),(182,94018043166766),(184,1040455771018674311),(185,101716235460654),(187,100617327558790),(188,12282208403),(190,1058466322848080019),(192,1612345298024603689),(200,127006882013353),(201,128104447197230),(202,127008761127078),(203,127007485648942),(214,8486326530504804843567),(222,3758481440),(224,12148154512),(232,127008760848519),(233,1040455773166034990),(235,468418345470132256),(236,1040428280677720110),(237,396360201676382240),(238,8633846428353745231919),(242,1044962121572474926),(244,1360113478899384334),(249,101167351849095),(254,1044962122310950958),(257,932338592495321134),(261,968375087236694151),(264,8523220006007638736942),(270,118209782366265),(276,1040455769877757998),(277,1040455772629164078),(282,704545),(285,14362787872),(288,819754100241612915),(291,127008090284239),(292,115461137539186),(309,1396146674501730326),(311,175925887434799),(325,12215058464),(366,213311497658440),(375,1040428282355720238),(404,97318121644078),(422,12214992928),(426,15772475506),(427,1751943688910684175),(440,129208120270962),(448,420),(463,15705333875),(484,6937391256114866212516770131591240),(493,1179681),(495,986406525491798130),(501,15436898419),(516,6174728272),(535,413),(546,7785349176),(552,432),(553,517963990832963606),(554,986407080079450226),(565,424),(579,134150553231474),(580,12618090910408166268998),(584,8338910223695174844530),(588,6980042808),(600,5906038816),(612,416),(636,1491001),(658,11142297321521979711530),(675,104580717454789895864901658),(686,6979977264),(688,2877773149089082458118),(694,3449143),(712,164380478373928),(720,3547439),(722,118209782145081),(729,11141234737),(730,166029410254886),(736,3547457),(738,127005875298350),(745,175925618925600),(746,428),(752,3514703),(758,3514711),(760,3514715),(773,3449191),(776,3416427),(778,3481963),(790,3449203),(794,4026916896),(814,13825605713),(816,932325396812185633),(820,96768433111086),(872,1245273),(875,1687633),(877,3837386686476415598630),(883,3088695),(888,3481959),(905,100617193595030),(913,8523413693231168536710),(918,3514721),(926,13355924648408021327914),(927,3481903),(935,118761685672083),(948,990895282450432033),(954,128650578813027),(961,183623744012302),(974,1693416687716180024),(977,93469629595694),(986,13208386729563971313711),(991,12765664862997775466522),(1008,977398780709625990),(1010,101716906573991),(1023,8634098644228005576842),(1025,1277985),(1029,927826745054322822),(1040,12214206496),(1042,792727003308638254),(1053,98416425255046),(1060,59847953079089831810809991),(1067,3758489632),(1114,216059672666184),(1125,1040455772629557383),(1129,1040449725315375251),(1137,15638143153),(1197,15638143144),(1201,100615582834826),(1218,206715166056503),(1219,113261912113209),(1234,1040455771018821678),(1236,1040455771018895529),(1238,1040432681274703918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xe02080031005 0x5b2020c20103b1 0x1441cf80010456 0xe7c00d822880af) (w 0x9c0a8814100a2 0x40018057007e 0x156028805480af 0x10ac24c8783130d)) (q (w 0x1d3c261806305fa 0x1c8c0fe82290982 0x1c01381510282 0xe7c01f800100aa) (w 0x1e02885d50bc2 0x8a202bc00300ae 0x5441ed814101a6 0x402a8007004e))) (q (q (w 0x1441cf8003007e 0x3bc09e400780ae 0xac1ed834c804f 0xc003802d00fe) (w 0xae0b38150800f 0x6e003801b0009 0xae00381470055 0x9043d1832900f9)) (q (w 0xac0a6814105de 0x1c00180010036 0x29c05680268037 0x5cc00e82410652) (w 0x4c4015814d05de 0x1c00180010036 0x2c070834c8037 0x2840008669025e)))) (q (q (q (w 0x6c003806b03aa 0xbbc194834c804f 0xc016802702a2 0x9e00380010036) (w 0x4f401287e101bd 0x7410183290322 0x5440a082ef02e6 0x4c400488030126)) (q (w 0xb40358005004e 0xc003801b0142 0x14401c40038002 0x10441040058002) (w 0x1640244007869a 0xc00dc39f0002 0x10ac071401d80a2 0x9e059866f0846))) (q (q (w 0x74c0b680ab00ce 0x141cf80030002 0x74019801d00a2 0x3ec00285d50be2) (w 0x200a002c0510006 0x4115816d00ce 0x6a00ec051073e 0x17542f8854700a2)) (q (w 0x3ec0028235003a 0x8ea002c0510006 0xc0cb816d11a6 0x64c4ad401b8002) (w 0x8ec22a83df03ca 0x4001805902da 0x2ac013401d800a 0x25c003816d01ea))))) (q (q (q (q (w 0x14000801b0006 0x200a003c23b003a 0x6e000819701ea 0x19c39e849f0921) (w 0x200c34286810cfa 0x6c23586150012 0x7c02f80970332 0x14400280070006)) (q (w 0x1427c804a800b 0x3da003c4510b82 0x64425f829711c6 0x9400c813d0382) (w 0x4bc3d180710042 0x200c03380f1104a 0x400180070262 0x26a44d64003800a))) (q (q (w 0x162e289a5032a 0x20ec026854d0139 0x54406d871303e6 0xd40e0806b03aa) (w 0x2d402881630cd2 0xc2e28005073e 0x130c0eb40078002 0x9fc1ed865d097e)) (q (w 0x4a4405827b004a 0xd40448203000e 0x2d433481630402 0x142e2839f00a2) (w 0x121a002c0010006 0x4540a1800b0a92 0x32c04d8127017e 0x215a003c0790b8a)))) (q (q (q (w 0x135417b83e7003e 0x16cc0a484bf0492 0x2c0a18145022a 0x1e407e80070422) (w 0x1d4065816304fe 0x400185c5000a 0x1a0c27c800e8003 0xe042dc873f0ada)) (q (w 0x19e4000842f08d6 0xc3da86828007 0x433c846b0de2 0x70c2c880cc8007) (w 0x1e03780b8800b 0x174c14180050b69 0x2002c2090c6a 0x11c000400f80ca))) (q (q (w 0x5dc02c81068033 0x6e00080370016 0x1ea00ec3630211 0x1a40cc800b0186) (w 0x5dc00086350572 0x2c06181ac803f 0x9e2010c00102ee 0x1640be80bd0272)) (q (w 0x5dc0ae802f0016 0x22410e4025806e 0x91c21584b10122 0x9e000800f0032) (w 0x2641e580150039 0x18b415c8681003e 0xe0431a80250b42 0x9c33f800d08a2)))))) (q (q (q (q (q (w 0x5600780190002 0x3404280230415 0x40de801f04fe 0xfac00e84510b42) (w 0x560078019002a 0x1a0200ec019015e 0x7433f801b00a6 0x6446584af0726)) (q (w 0x760078015073e 0x131c0ce801301c9 0x12cc25b85b503d2 0x169413d40138412) (w 0x9fc207801302a6 0x26401040138302 0x3400d8029043e 0x93415c80130cfe))) (q (q (w 0x1dd41c981bd0c6a 0x18b430584510b42 0x1a1400e86830702 0x3c00c8001002a) (w 0x4fc02d8006801b 0x3400481311006 0x18423e8104800f 0x5e4330800b0022)) (q (w 0xc409f880307b6 0xe5404f87be8023 0xb74244803d06ae 0x17b42f885a10986) (w 0x157408984090bc2 0x1a042ea845108a6 0x3411a842d000e 0x1b5c33e80010412)))) (q (q (q (w 0x174445a850c8027 0x1a0407383c90396 0x13342658251000e 0x2614137853f0f3a) (w 0x82409d867909f2 0x11442e085d50bda 0x421786370c3a 0x3411a842d0726)) (q (w 0x3425780130022 0x436b810e800f 0x1c0014011800e 0x34003801100ee) (w 0x1e36881da8007 0x5c2006c00306a9 0x5540b0800b03a2 0x2005c00306e2))) (q (q (w 0xa1433e813f000e 0x1a008c6630cf2 0xc0998075043a 0x1e008813f0002) (w 0x1c33f86d70239 0x4fc2ea86630e5a 0xe4c099828a800f 0x1e09f8003000e)) (q (w 0x1cfc2dc82810009 0x10bc23581bd02b6 0x400686790d06 0x9fc0eb400589ae) (w 0x82402284c502d6 0xe4c00586830dae 0x400180050266 0x1504373826a800b))))) (q (q (q (w 0x149401d85608017 0x31c18185a103d2 0x2c36d863f0192 0x10b40ad84c5130a) (w 0xd5434184f90412 0xf6c04080030002 0x2e00282350cf2 0x1f92006c963000d)) (q (w 0x3404d827901e6 0x1d408d804f005e 0x200c00580070006 0x10c0994005800a) (w 0x2e00780010006 0x11ec3b481dd016d 0xf6c002800100de 0x3e005880300b6))) (q (q (w 0x9bc2668251002d 0x184440181170d0a 0x1cfc21785b90992 0x1264261844508d6) (w 0x10b4002800109f2 0x2c039800b046a 0x50c0a288488003 0x40424887ff001a)) (q (w 0x1bc0bc800f01fe 0xf6c0048005000e 0x2c401800100ea 0x6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h15 h55 h59 h61 h79 h96 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u60 := (R (R (R Z3979 u15 15) u79 79) u124 124)
  have good : Claims4 f s2561523 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1182,(R u98 Z2152 98),Z3765⟩,⟨Z353,(R u32 Z1395 32),(R Z2377 u112 112),(R (R Z3971 u15 15) u79 79)⟩,⟨Z651,Z1754,(R u56 Z2871 56),Z651⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3488,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1236,(R Z2218 u111 111),Z3829⟩,⟨(R u1 Z420 1),(R Z1469 u61 61),Z2499,Z4108⟩,⟨Z705,Z1792,(R (R Z2959 u123 123) u125 125),Z705⟩,⟨Z1038,Z1997,Z3543,Z1038⟩⟩,⟨⟨(R u1 Z212 1),(R Z1285 u81 81),Z2258,Z3866⟩,⟨(R Z510 u66 66),(R u32 Z1512 32),(R (R Z2646 u119 119) u123 123),(R Z510 u66 66)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1840 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1076,Z2044,Z3619,Z1076⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1332 82),(R Z2327 u125 125),Z3912⟩,⟨Z565,(R u32 Z1618 32),(R (R Z2724 u55 55) u61 61),Z565⟩,⟨Z948,Z1893,Z3321,Z948⟩,⟨Z1129,Z2103,Z3686,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 (R u32 Z1191 32) 56),(R u98 Z2160 98),Z3786⟩,⟨Z391,(R u60 Z1403 60),(R u63 Z2394 63),Z4017⟩,⟨Z663,(R Z1768 u33 33),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z663⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z3495,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1260 u17 17),(R (R Z2222 u111 111) u123 123),Z3833⟩,⟨(R u65 Z441 65),Z1478,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4127⟩,⟨Z720,Z1799,Z2965,Z720⟩,⟨Z1051,(R (R Z2009 u111 111) u119 119),Z3574,Z1051⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1293 18),Z2294,Z3881⟩,⟨Z532,(R u126 Z1533 126),(R u60 Z2656 60),Z532⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1860,(R u128 (R u126 Z3216 126) 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1089 18),Z2067,Z3635,(R u18 Z1089 18)⟩⟩,⟨⟨Z319,(R Z1364 u59 59),(R u48 Z2331 48),Z3929⟩,⟨Z600,(R (R u32 Z1629 32) u64 64),Z2745,Z600⟩,⟨Z952,(R Z1900 u97 97),Z3327,Z952⟩,⟨(R Z1154 u55 55),(R Z2114 u97 97),Z3719,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u56 (R u32 Z1202 32) 56),(R Z2191 u59 59),Z3803⟩,⟨Z400,(R u60 (R u32 Z1413 32) 60),(R u48 Z2450 48),Z4038⟩,⟨(R Z667 u79 79),Z1778,Z2912,(R Z667 u79 79)⟩,⟨(R u82 Z1009 82),Z1955,Z3517,(R u82 Z1009 82)⟩⟩,⟨⟨Z175,Z1267,(R u60 Z2231 60),Z3848⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R u65 Z449 65)⟩,⟨Z777,(R u98 Z1826 98),(R u126 Z2997 126),Z777⟩,⟨Z1059,(R u48 Z2016 48),Z3591,Z1059⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),(R Z2302 u61 61),Z3885⟩,⟨Z546,(R u126 Z1545 126),(R (R (R Z2694 u114 114) u120 120) u124 124),Z546⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1877 u33 33),(R u126 Z3220 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1108 82),(R Z2088 u33 33),Z3644,(R u82 Z1108 82)⟩⟩,⟨⟨Z332,Z1375,(R Z2354 u62 62),Z3949⟩,⟨Z613,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),Z613⟩,⟨Z963,(R u34 Z1906 34),Z3337,Z963⟩,⟨Z1161,(R u34 Z2122 34),Z3739,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1232 u96 96) u120 120),Z2198,Z3817⟩,⟨Z404,(R (R Z1446 u96 96) u124 124),(R (R u48 Z2459 48) u64 64),Z4059⟩,⟨Z690,Z1782,Z2946,Z690⟩,⟨Z1023,(R Z1982 u55 55),Z3538,Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R u60 (R u48 Z2240 48) 60),Z3860⟩,⟨Z486,Z1500,Z2636,Z486⟩,⟨(R u48 Z792 48),(R u98 Z1836 98),(R u60 Z3091 60),(R u48 Z792 48)⟩,⟨Z1069,(R u56 (R u48 Z2025 48) 56),Z3614,Z1069⟩⟩,⟨⟨Z277,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3900⟩,⟨Z558,(R u63 (R u32 Z1562 32) 63),Z2706,Z558⟩,⟨Z934,Z1886,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z934⟩,⟨(R u82 Z1115 82),Z2094,Z3670,(R u82 Z1115 82)⟩⟩,⟨⟨Z345,(R (R Z1390 u95 95) u123 123),Z2364,(R (R Z3964 u15 15) u79 79)⟩,⟨Z617,(R u98 Z1739 98),(R (R Z2778 u50 50) u62 62),Z617⟩,⟨Z970,(R u34 Z1916 34),Z3385,Z970⟩,⟨(R Z1178 u119 119),(R u34 Z2134 34),Z3760,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u56 Z1186 56),(R u98 Z2154 98),Z3773⟩,⟨Z378,(R u32 Z1399 32),(R u63 (R u48 Z2385 48) 63),(R (R Z3975 u15 15) u79 79)⟩,⟨Z652,Z1763,(R u56 Z2872 56),Z652⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),Z3489,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1247,(R (R Z2219 u111 111) u123 123),Z3830⟩,⟨(R u1 Z423 1),(R Z1470 u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4109⟩,⟨Z706,(R Z1794 u97 97),(R (R Z2960 u123 123) u125 125),Z706⟩,⟨Z1039,(R (R Z2005 u111 111) u119 119),Z3553,Z1039⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),(R (R Z2270 u112 112) u124 124),Z3868⟩,⟨Z512,(R u32 Z1514 32),Z2647,Z512⟩,⟨Z814,(R u98 Z1841 98),(R (R u60 Z3097 60) u64 64),Z814⟩,⟨(R u18 Z1081 18),(R (R Z2058 u112 112) u120 120),Z3620,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1337,(R (R Z2328 u111 111) u125 125),(R (R Z3919 u15 15) u79 79)⟩,⟨Z588,(R u32 Z1620 32),(R (R Z2726 u55 55) u61 61),Z588⟩,⟨Z949,Z1894,Z3323,Z949⟩,⟨Z1141,Z2106,Z3697,Z1141⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u56 Z1192 56),(R u98 Z2163 98),Z3787⟩,⟨Z395,(R u60 Z1404 60),(R u63 Z2396 63),Z4018⟩,⟨Z664,(R Z1769 u33 33),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z664⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),Z3496,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1262,Z2223,Z3835⟩,⟨(R u65 Z443 65),Z1479,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4128⟩,⟨Z721,(R u34 Z1800 34),(R u60 Z2968 60),Z721⟩,⟨Z1053,(R (R Z2010 u111 111) u119 119),Z3575,Z1053⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),(R Z2297 u61 61),Z3882⟩,⟨(R Z533 u15 15),Z1534,(R u60 (R u56 Z2664 56) 60),(R Z533 u15 15)⟩,⟨(R u82 Z906 82),Z1866,(R u128 (R u126 Z3217 126) 128),(R u82 Z906 82)⟩,⟨(R u18 Z1094 18),Z2076,Z3639,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z322 u15 15),(R Z1366 u59 59),(R u48 Z2333 48),Z3930⟩,⟨Z606,(R (R u32 Z1630 32) u64 64),(R (R Z2747 u119 119) u125 125),Z606⟩,⟨Z960,(R Z1901 u97 97),Z3328,Z960⟩,⟨(R Z1155 u55 55),(R Z2115 u97 97),Z3721,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,(R Z2193 u59 59),Z3805⟩,⟨Z401,Z1423,(R u48 Z2453 48),Z4040⟩,⟨(R Z668 u79 79),Z1779,(R (R Z2933 u59 59) u61 61),(R Z668 u79 79)⟩,⟨(R u82 Z1010 82),Z1958,Z3521,(R u82 Z1010 82)⟩⟩,⟨⟨Z184,Z1268,(R u60 Z2233 60),Z3849⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),(R u65 Z450 65)⟩,⟨(R u32 Z789 32),(R u98 Z1827 98),(R u126 Z2998 126),(R u32 Z789 32)⟩,⟨Z1063,(R u56 Z2017 56),Z3596,Z1063⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2309,Z3886⟩,⟨Z547,(R u126 Z1546 126),(R (R (R Z2695 u114 114) u120 120) u124 124),Z547⟩,⟨Z917,Z1880,(R u126 Z3222 126),Z917⟩,⟨(R u82 Z1109 82),(R Z2089 u33 33),Z3647,(R u82 Z1109 82)⟩⟩,⟨⟨Z333,Z1381,(R u126 Z2361 126),Z3950⟩,⟨Z614,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,Z614⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),Z3339,(R Z964 u81 81)⟩,⟨Z1167,(R u34 Z2125 34),Z3745,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1233 u96 96) u120 120),Z2200,Z3823⟩,⟨Z405,Z1447,(R (R u48 Z2460 48) u64 64),Z4060⟩,⟨Z700,Z1789,Z2947,Z700⟩,⟨Z1025,(R Z1983 u55 55),Z3539,Z1025⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R u60 (R u48 Z2242 48) 60),Z3861⟩,⟨Z489,(R u32 Z1501 32),(R (R Z2641 u119 119) u123 123),Z489⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1837 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1070 u81 81),(R u56 (R u48 Z2028 48) 56),Z3616,(R Z1070 u81 81)⟩⟩,⟨⟨Z282,(R u82 Z1325 82),(R Z2324 u111 111),Z3901⟩,⟨(R Z559 u79 79),(R u63 Z1566 63),Z2719,(R Z559 u79 79)⟩,⟨Z935,Z1887,Z3317,Z935⟩,⟨(R u82 Z1119 82),Z2096,Z3680,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1392 u95 95) u123 123),(R u126 Z2365 126),(R (R Z3965 u15 15) u79 79)⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z2787 126),Z618⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z3397,(R u18 Z971 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3761,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z1189 56),(R u98 Z2157 98),Z3774⟩,⟨Z379,(R u32 Z1400 32),(R u63 (R u48 Z2388 48) 63),(R (R Z3976 u15 15) u79 79)⟩,⟨Z653,Z1765,(R u56 Z2875 56),Z653⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),Z3491,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R Z2220 u123 123),Z3831⟩,⟨(R u65 Z437 65),(R Z1471 u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4114⟩,⟨Z718,(R Z1795 u97 97),(R (R Z2961 u123 123) u125 125),Z718⟩,⟨(R Z1044 u17 17),(R Z2006 u111 111),Z3561,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z226 65),Z1288,(R (R Z2275 u112 112) u124 124),Z3875⟩,⟨Z522,(R Z1525 u62 62),(R u60 (R u56 Z2652 56) 60),Z522⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1850,(R u128 (R u126 Z3214 126) 128),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2063 u112 112) u120 120),Z3632,(R u18 Z1083 18)⟩⟩,⟨⟨Z310,Z1341,Z2329,Z3923⟩,⟨Z593,(R u32 Z1623 32),Z2732,Z593⟩,⟨Z950,Z1898,Z3324,Z950⟩,⟨(R Z1151 u55 55),Z2109,Z3704,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u56 (R u32 Z1197 32) 56),Z2166,Z3789⟩,⟨Z398,(R u60 (R u32 Z1407 32) 60),(R u63 Z2399 63),Z4022⟩,⟨(R Z665 u79 79),(R Z1770 u33 33),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z665 u79 79)⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),Z3498,(R u82 Z1007 82)⟩⟩,⟨⟨Z139,Z1264,(R u60 (R u48 Z2229 48) 60),Z3837⟩,⟨(R u65 Z446 65),Z1481,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4130⟩,⟨Z722,(R u34 Z1801 34),(R u60 Z2969 60),Z722⟩,⟨Z1057,Z2011,Z3577,Z1057⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),(R Z2299 u61 61),Z3883⟩,⟨Z541,(R u126 Z1535 126),(R u60 (R u56 Z2665 56) 60),Z541⟩,⟨(R u82 Z907 82),(R Z1874 u33 33),(R u128 (R u126 Z3218 126) 128),(R u82 Z907 82)⟩,⟨(R u82 Z1103 82),Z2080,Z3641,(R u82 Z1103 82)⟩⟩,⟨⟨Z329,(R Z1367 u59 59),(R u48 Z2342 48),Z3934⟩,⟨Z607,(R (R u32 Z1631 32) u64 64),(R (R Z2748 u119 119) u125 125),Z607⟩,⟨Z961,(R Z1903 u97 97),Z3333,Z961⟩,⟨Z1156,Z2117,Z3722,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,(R Z2195 u59 59),Z3806⟩,⟨Z402,Z1428,(R (R u48 Z2456 48) u64 64),Z4044⟩,⟨(R Z670 u79 79),Z1780,(R (R Z2934 u59 59) u61 61),(R Z670 u79 79)⟩,⟨(R u82 Z1011 82),Z1971,Z3524,(R u82 Z1011 82)⟩⟩,⟨⟨Z185,Z1271,(R u60 (R u48 Z2235 48) 60),Z3854⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),(R u65 Z452 65)⟩,⟨(R u48 Z790 48),(R u98 Z1828 98),(R (R Z3015 u114 114) u124 124),(R u48 Z790 48)⟩,⟨Z1064,(R u56 (R u48 Z2019 48) 56),Z3602,Z1064⟩⟩,⟨⟨Z244,(R u82 Z1319 82),Z2311,Z3896⟩,⟨Z548,(R u63 (R u32 Z1557 32) 63),(R (R (R Z2699 u114 114) u120 120) u124 124),Z548⟩,⟨Z922,Z1881,(R u126 (R Z3228 u125 125) 126),Z922⟩,⟨(R u82 Z1113 82),Z2091,Z3661,(R u82 Z1113 82)⟩⟩,⟨⟨Z336,(R Z1388 u95 95),Z2362,Z3955⟩,⟨Z615,(R u98 Z1735 98),(R u56 Z2756 56),Z615⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z3341,(R Z966 u81 81)⟩,⟨(R Z1176 u95 95),(R u34 Z2126 34),Z3756,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1234 u96 96) u120 120),Z2211,Z3826⟩,⟨Z406,Z1452,(R (R u48 Z2461 48) u64 64),Z4103⟩,⟨Z701,Z1790,Z2948,Z701⟩,⟨Z1027,Z1985,Z3540,Z1027⟩⟩,⟨⟨(R u1 Z207 1),Z1280,(R u60 Z2243 60),Z3863⟩,⟨Z497,(R u32 Z1502 32),(R (R Z2642 u119 119) u123 123),Z497⟩,⟨(R u48 Z795 48),(R u98 Z1838 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u48 Z795 48)⟩,⟨(R Z1072 u81 81),(R u56 (R u48 Z2031 48) 56),Z3617,(R Z1072 u81 81)⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3906⟩,⟨(R Z560 u79 79),(R u63 Z1571 63),(R (R Z2721 u55 55) u61 61),(R Z560 u79 79)⟩,⟨(R Z940 u17 17),Z1888,Z3318,(R Z940 u17 17)⟩,⟨(R u82 Z1120 82),Z2100,Z3682,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),(R (R Z3969 u15 15) u79 79)⟩,⟨Z628,Z1746,(R u126 Z2788 126),Z628⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),Z3427,(R u18 Z972 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3762,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1190 32),(R u98 Z2158 98),Z3784⟩,⟨Z389,(R u60 (R u32 Z1401 32) 60),(R u63 (R u48 Z2390 48) 63),(R (R Z3978 u15 15) u79 79)⟩,⟨Z654,Z1766,(R u56 Z2878 56),Z654⟩,⟨(R u82 Z998 82),(R u98 Z1942 98),Z3493,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1256 u17 17),(R (R Z2221 u111 111) u123 123),Z3832⟩,⟨(R u65 Z440 65),(R Z1473 u61 61),Z2525,Z4118⟩,⟨Z719,(R Z1796 u97 97),(R (R Z2964 u123 123) u125 125),Z719⟩,⟨(R Z1048 u17 17),(R (R Z2008 u111 111) u119 119),Z3572,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1290 18),Z2276,Z3880⟩,⟨Z528,Z1532,(R u56 Z2653 56),Z528⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1852,(R u128 (R u126 Z3215 126) 128),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u18 Z1087 18),Z2064,Z3633,(R u18 Z1087 18)⟩⟩,⟨⟨Z316,(R Z1363 u59 59),(R u48 Z2330 48),Z3928⟩,⟨Z595,(R (R u32 Z1628 32) u64 64),Z2736,Z595⟩,⟨Z951,(R Z1899 u97 97),Z3325,Z951⟩,⟨(R Z1153 u55 55),(R Z2112 u97 97),Z3716,(R Z1153 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u56 (R u32 Z1200 32) 56),Z2170,Z3801⟩,⟨Z399,(R u60 (R u32 Z1412 32) 60),(R u48 Z2446 48),Z4028⟩,⟨(R Z666 u79 79),Z1777,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z666 u79 79)⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),Z3500,(R u82 Z1008 82)⟩⟩,⟨⟨Z172,Z1265,(R u48 Z2230 48),Z3847⟩,⟨(R u65 Z447 65),Z1490,Z2594,Z4153⟩,⟨Z723,(R u34 Z1811 34),(R (R Z2990 u50 50) u62 62),Z723⟩,⟨Z1058,(R u56 Z2014 56),Z3579,Z1058⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R Z2300 u61 61),Z3884⟩,⟨Z542,(R u126 Z1536 126),Z2683,Z542⟩,⟨(R u82 Z910 82),(R Z1875 u33 33),(R u128 (R u126 Z3219 126) 128),(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),Z2083,Z3642,(R u82 Z1107 82)⟩⟩,⟨⟨Z330,Z1369,(R u48 Z2344 48),(R (R Z3940 u15 15) u79 79)⟩,⟨Z612,(R (R u32 Z1632 32) u64 64),(R (R Z2750 u119 119) u125 125),Z612⟩,⟨Z962,(R Z1904 u97 97),Z3335,Z962⟩,⟨Z1158,(R u34 Z2119 34),Z3735,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1230 u96 96) u120 120),(R Z2196 u59 59),Z3813⟩,⟨Z403,(R (R Z1442 u96 96) u124 124),(R (R u48 Z2458 48) u64 64),Z4045⟩,⟨Z671,Z1781,(R (R Z2938 u59 59) u61 61),Z671⟩,⟨Z1021,(R Z1979 u55 55),Z3536,Z1021⟩⟩,⟨⟨Z194,Z1273,(R u60 Z2239 60),Z3858⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z455⟩,⟨(R u32 Z791 32),(R u98 Z1829 98),(R u60 Z3086 60),(R u32 Z791 32)⟩,⟨Z1065,(R u56 Z2021 56),Z3613,Z1065⟩⟩,⟨⟨Z275,(R u82 Z1322 82),Z2320,(R (R Z3897 u15 15) u79 79)⟩,⟨Z554,(R u63 (R u32 Z1560 32) 63),Z2700,Z554⟩,⟨Z926,Z1882,(R u63 Z3246 63),Z926⟩,⟨(R u82 Z1114 82),Z2093,Z3665,(R u82 Z1114 82)⟩⟩,⟨⟨Z342,(R (R Z1389 u95 95) u123 123),(R u126 Z2363 126),(R (R Z3963 u15 15) u79 79)⟩,⟨Z616,(R u98 Z1736 98),(R u56 Z2757 56),Z616⟩,⟨(R Z967 u81 81),(R u34 Z1912 34),Z3384,(R Z967 u81 81)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3758,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1235,(R (R Z2217 u111 111) u123 123),Z3828⟩,⟨(R u1 Z417 1),Z1464,Z2488,Z4104⟩,⟨Z703,Z1791,Z2958,Z703⟩,⟨Z1037,Z1988,Z3542,Z1037⟩⟩,⟨⟨(R u1 Z211 1),(R Z1282 u81 81),Z2253,Z3864⟩,⟨Z498,(R u32 Z1503 32),(R (R Z2645 u119 119) u123 123),Z498⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1839 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1074 u81 81),Z2041,Z3618,(R Z1074 u81 81)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),Z3908⟩,⟨(R Z564 u79 79),(R u32 Z1617 32),(R (R Z2722 u55 55) u61 61),(R Z564 u79 79)⟩,⟨(R Z941 u17 17),Z1892,Z3319,(R Z941 u17 17)⟩,⟨Z1126,Z2102,Z3684,Z1126⟩⟩,⟨⟨(R Z352 u79 79),Z1394,(R u126 Z2375 126),(R (R Z3970 u15 15) u79 79)⟩,⟨Z650,Z1752,(R (R Z2802 u114 114) u120 120),Z650⟩,⟨(R u18 Z984 18),(R u98 Z1932 98),Z3439,(R u18 Z984 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3763,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
