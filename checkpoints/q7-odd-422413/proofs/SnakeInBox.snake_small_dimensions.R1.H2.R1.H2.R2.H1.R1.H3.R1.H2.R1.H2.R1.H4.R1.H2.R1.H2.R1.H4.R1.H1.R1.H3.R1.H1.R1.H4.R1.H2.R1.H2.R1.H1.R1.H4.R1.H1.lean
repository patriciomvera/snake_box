import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131954281152576) (lf 90119) (lf 90119)) (lf 15637815465) (lf 62127843434513) (lf 139104664527037)) (node (lf 43432789794823) (lf 133602810945683) (lf 5973286937) (lf 3342661)) (node (lf 31338296188951) (lf 12685107371) (lf 127008828350631) (lf 9663922192)) (node (lf 2214846481) (lf 1630279) (lf 132506990739664) (lf 12215148598))) (node (node (node (lf 10134560903) (lf 16241279054) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 14295916691) (lf 3350935)) (node (lf 7674638256168252850316) (lf 12685058227) (lf 14765670602) (lf 3424599)) (node (lf 17044376608779) (lf 35738221977629) (lf 132506789404873) (lf 10200793112)) (node (lf 105563922038928) (lf 7047159881) (lf 134156727763122) (lf 16912449571))) (node (node (node (lf 110512261111943) (lf 16241279077) (lf 110512261111943) (lf 110512261111943)) (lf 11745452199) (lf 16443416787) (lf 3522847)) (node (lf 12013756563) (lf 101717107957911) (lf 16980353181) (lf 3359079)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 130307900334251) (lf 100066027552796)) (node (lf 1876137) (lf 13758980235) (lf 9298276040563618513108) (lf 102266795671606))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 132503030833297) (lf 118761685926086) (lf 3506487)) (node (lf 47830836387863) (lf 136901614297257) (lf 827491) (lf 3342709)) (node (lf 8117414157133615939732) (lf 1441187618644951072) (lf 130307900154029) (lf 12482723870)) (node (lf 127005338427527) (lf 14027432077) (lf 136904768684216) (lf 117660227125306)))) (node (node (node (node (lf 1204359) (lf 639043) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 132505178546321) (lf 139104597409980)) (node (lf 95667176464522) (lf 6863008549520194945170) (lf 136903762043081) (lf 3293515)) (node (lf 101715094462613) (lf 103916399583387) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 35736342732817) (lf 56630151012359) (lf 1085497268139327664) (lf 12886237248))) (node (node (node (lf 11208351879) (lf 15369683030) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 16309182611) (lf 3547567)) (node (lf 1812111379) (lf 12416622741) (lf 14094516378) (lf 3244381)) (node (lf 10404224881745549475850) (lf 68723839311901) (lf 136905372803273) (lf 105563317338136)) (node (lf 811043) (lf 13490512009) (lf 66528306159701) (lf 12886327360))) (node (node (node (lf 110512261243017) (lf 16912449637) (lf 110512261243017) (lf 110512261243017)) (lf 792729753094504590) (lf 14832803989) (lf 3309861)) (node (lf 10182981059645284720658) (lf 12282290327) (lf 6241853473) (lf 3539303)) (node (lf 103914654638235) (lf 7084401006900703232156) (lf 129758144512170) (lf 10469621788)) (node (lf 1026919682631073954) (lf 5436448843) (lf 2039929) (lf 117659958689846))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (lf 132504104607889) (lf 118211594469526) (lf 3350935)) (node (lf 30238650327047) (lf 136901614280857) (lf 1876195) (lf 3449251)) (node (lf 17044242358287) (lf 581699) (lf 139104127393965) (lf 14362001438)) (node (lf 1384489) (lf 8707854109071898132620) (lf 942187) (lf 128655343566906)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 63227757764691) (lf 1139544861982818492)) (node (lf 97316511015053) (lf 8929061901273685835922) (lf 136903761928345) (lf 3457359)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 66528037642343) (lf 117657408552976)) (node (lf 4362346521) (lf 127007083520135) (lf 7852679219) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 133055269191766) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 6241820755) (lf 3522841)) (node (lf 5570453523) (lf 16443154581) (lf 8389369933) (lf 3440993)) (node (lf 10537361547) (lf 103916399665309) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 1859747) (lf 15638143177) (lf 136905641320661) (lf 1425509))) (node (node (node (lf 2885787659) (lf 133056342933606) (lf 2885787659) (lf 2885787659)) (lf 62126769446929) (lf 48934106587159) (lf 3309863)) (node (lf 117108525703317) (lf 66524279136309) (lf 193519952724000) (lf 3342701)) (node (lf 121506572230797) (lf 1532087) (lf 1941613) (lf 131951865233436)) (node (lf 10846928731713944436742) (lf 5436448781) (lf 1693419988130136120) (lf 128655075131446))) (node (node (lf 95118293082253) (lf 63225610018867) (lf 5973401673) (lf 3473729)) (node (lf 100615582834823) (lf 136901614182553) (lf 1892455) (lf 3187075)) (node (lf 1288046537603203086) (lf 696397) (lf 62129454063665) (lf 15704342558)) (node (lf 3288670217) (lf 1504246261309030414) (lf 2072701) (lf 138550948364346)))) (node (node (node (node (lf 1543626759) (lf 14362001486) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 14430150867) (lf 3260675)) (node (lf 97316510998665) (lf 3825639445) (lf 14832787659) (lf 3277139)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 108807456308923179341512744) (lf 133050571571216)) (node (lf 106113677893777) (lf 1646665) (lf 134706483585203) (lf 16241279011))) (node (node (node (lf 92918464454791) (lf 15704342629) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 7852499029) (lf 3408159)) (node (lf 14161191059) (lf 1396146674501828630) (lf 16980353237) (lf 3539297)) (node (lf 837755303000948874) (lf 139100906021021) (lf 7315742819) (lf 136349643374616)) (node (lf 1417379) (lf 1663051) (lf 134706483601589) (lf 16107552880))) (node (node (node (lf 9597722763) (lf 133056611369066) (lf 9597722763) (lf 9597722763)) (lf 132503030849705) (lf 1540279456911376406) (lf 3326259)) (node (lf 1237015) (lf 66524279136281) (lf 133606435250403) (lf 3457393)) (node (lf 121508719730837) (lf 1581121) (lf 132507057873101) (lf 286750)) (node (lf 127005338443943) (lf 15906480331) (lf 136905574121688) (lf 138550679928886))) (node (node (lf 918828892453707914) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3178821)) (node (lf 118209782145159) (lf 4094124059) (lf 1612345848116068390) (lf 3416479)) (node (lf 35736342749213) (lf 1876169) (lf 1657386792259289136) (lf 16912449566)) (node (lf 11342766217) (lf 62127843434573) (lf 8389501021) (lf 12885729344))))) (node (node (node (node (node (lf 155655) (lf 133053792796736) (lf 155655) (lf 155655)) (lf 12416524425) (lf 7583965257) (lf 139104664395965)) (node (lf 9961376916589078724614) (lf 133603213631667) (lf 8120901657) (lf 3162439)) (node (lf 84628054252200188107210772) (lf 12685107355) (lf 127558852821190) (lf 10939924496)) (node (lf 4362346527) (lf 47834058006599) (lf 132506990739632) (lf 12482723875))) (node (node (node (lf 11208302727) (lf 16643981390) (lf 11208302727) (lf 11208302727)) (lf 3020251149) (lf 16309215443) (lf 3449251)) (node (lf 7674638256168252850312) (lf 12148170901) (lf 14765670554) (lf 3473751)) (node (lf 32437673631771) (lf 68723839311925) (lf 132506789404841) (lf 11678187544)) (node (lf 319523) (lf 14027399367) (lf 133605831098546) (lf 16912769148))) (node (node (node (lf 92919001391241) (lf 16242221170) (lf 92919001391241) (lf 92919001391241)) (lf 96218744414351) (lf 14832836821) (lf 3178789)) (node (lf 14161240211) (lf 12416639127) (lf 139103053717661) (lf 3424615)) (node (lf 85837127663781805736280076) (lf 139101174472861) (lf 130307900137643) (lf 102265050841116)) (node (lf 1482925) (lf 15772246155) (lf 9298276040563618513076) (lf 105565330604086))) (node (node (node (lf 11476787339) (lf 138554572243056) (lf 11476787339) (lf 11476787339)) (lf 106114751733905) (lf 972895731106496662) (lf 3522871)) (node (lf 47832447000599) (lf 136901614297241) (lf 860261) (lf 3252619)) (node (lf 8117414157133615939724) (lf 12953559217) (lf 139104396091597) (lf 12885426206)) (node (lf 127005875298439) (lf 15906611405) (lf 1024115) (lf 12483076154)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 131955422757064) (lf 139104597278908)) (node (lf 95667176464518) (lf 8929061901273753084066) (lf 119311441666201) (lf 3342667)) (node (lf 101715094446217) (lf 12550824107) (lf 127558852591782) (lf 105562780467216)) (node (lf 2214830097) (lf 98531217821732469624815622) (lf 1990771) (lf 1335374))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 1089988771796639890) (lf 3326217)) (node (lf 5570224147) (lf 16443187381) (lf 1810525) (lf 3318163)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 136905372803241) (lf 10201096216)) (node (lf 1368227) (lf 14564335817) (lf 66528306159669) (lf 1425475))) (node (node (node (lf 900812294115631238) (lf 16913309820) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 16443416725) (lf 3326245)) (node (lf 86321931657363) (lf 828762948696850582) (lf 193520221225040) (lf 3211625)) (node (lf 86322065875085) (lf 1581243) (lf 129758144315562) (lf 117658213859356)) (node (lf 1368103) (lf 6241755211) (lf 66528306077785) (lf 12214640694))) (node (node (lf 13624500363) (lf 7084346957107568115856) (lf 1777753) (lf 3375425)) (node (lf 47830836371463) (lf 106115288604825) (lf 1908965) (lf 3473785)) (node (lf 1288047087694594070) (lf 614467) (lf 8855504637150434525356) (lf 827422)) (node (lf 3288670247) (lf 44535523106831) (lf 942139) (lf 131953878499386)))) (node (node (node (node (lf 89070240874630) (lf 16241279043) (lf 89070240874630) (lf 89070240874630)) (lf 129205167038635) (lf 47834460741651) (lf 3162371)) (node (lf 114908697059469) (lf 3825639475) (lf 1117012018962530504) (lf 3490127)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 62129454243913) (lf 15369109520)) (node (lf 4362346513) (lf 127008023044231) (lf 7718199347) (lf 15704342563))) (node (node (node (lf 7305658333200028598407) (lf 136353804124246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 7852433491) (lf 3244315)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 6241755165) (lf 3473761)) (node (lf 12550643867) (lf 139100906021045) (lf 9150634525732254580904) (lf 128653061865496)) (node (lf 434221) (lf 14564270217) (lf 136905641320629) (lf 1876142))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 48934106488855) (lf 3309867)) (node (lf 117110136348821) (lf 35737953558569) (lf 1585317652275527712) (lf 3285391)) (node (lf 103914654638229) (lf 1532079) (lf 68727060930637) (lf 133051376877596)) (node (lf 10847144904496058220550) (lf 7315628109) (lf 1693419987324829752) (lf 131953610063926))) (node (node (lf 112710479126669) (lf 32439284424723) (lf 8120901719) (lf 3506497)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 57731273252903) (lf 3219847)) (node (lf 1318945) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 16107044894)) (node (lf 7046897705) (lf 1504245711217672206) (lf 8389566573) (lf 12885450816)))) (node (node (node (node (lf 2617368583) (lf 1876046) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 133605092925651) (lf 3285391)) (node (lf 6493974569610265067656) (lf 7852204085) (lf 14832787611) (lf 3293523)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 108807751456828358694338600) (lf 136349106503696)) (node (lf 106113677861009) (lf 5973286983) (lf 133605898215603) (lf 16241680498))) (node (node (node (lf 110510650499207) (lf 15705350250) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 6241820693) (lf 3440927)) (node (lf 10403111059) (lf 1396146674501730326) (lf 14832803997) (lf 3162467)) (node (lf 1286173) (lf 106115557138589) (lf 7315742795) (lf 138548666662936)) (node (lf 1482915) (lf 43435877294091) (lf 139104933028053) (lf 16241770610))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 132503030849681) (lf 1540278906820018198) (lf 3359031)) (node (lf 17044108140563) (lf 66524816023577) (lf 1053968771944571042) (lf 3482023)) (node (lf 121508719730829) (lf 1441187618913452080) (lf 132507057873069) (lf 1335326)) (node (lf 127005875314855) (lf 13758980237) (lf 136905574121656) (lf 105565599039546))) (node (node (lf 1171471) (lf 133602945179827) (lf 8120901717) (lf 3227973)) (node (lf 819738705199775878) (lf 3959840795) (lf 1612345298024710182) (lf 3383707)) (node (lf 2214846493) (lf 1745101) (lf 132507057856721) (lf 1425443)) (node (lf 15637749927) (lf 5436465225) (lf 8389369917) (lf 15369502784))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136352327729216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 7583965201) (lf 139104127525053)) (node (lf 96216999387275) (lf 133602945163411) (lf 136903762043093) (lf 3162443)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 127558852821158) (lf 11678122000)) (node (lf 35736342732825) (lf 56630687948871) (lf 132506990543024) (lf 12483584058))) (node (node (node (lf 13355786375) (lf 16912449614) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 14430134419) (lf 3482023)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 14765605018) (lf 3490135)) (node (lf 32437673615379) (lf 35738221912093) (lf 136904835915977) (lf 100065759117336)) (node (lf 352291) (lf 14564270279) (lf 2007157) (lf 12215238710))) (node (node (node (lf 110511187435657) (lf 16643981413) (lf 110511187435657) (lf 110511187435657)) (lf 11745452175) (lf 16443449557) (lf 3195173)) (node (lf 14161436819) (lf 12282388647) (lf 139103053652125) (lf 3457383)) (node (lf 88521223397525) (lf 139100905971869) (lf 129207851638955) (lf 105563585773596)) (node (lf 1876141) (lf 128656552321162) (lf 9150688575524852891828) (lf 12214362166))) (node (node (node (lf 13624270987) (lf 136355683172466) (lf 13624270987) (lf 13624270987)) (lf 132504104607913) (lf 118761685926038) (lf 3359035)) (node (lf 30238650327059) (lf 106115288703129) (lf 893029) (lf 3375481)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 139104396091565) (lf 548894)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 1024107) (lf 15369453626)))) (node (node (node (node (lf 1204363) (lf 15435874371) (lf 1204363) (lf 1204363)) (lf 10994736873683535806474) (lf 114912656949392) (lf 139104060407996)) (node (lf 95667109314694) (lf 8929043885775664726162) (lf 136903762043033) (lf 3359055)) (node (lf 101715631349897) (lf 12550824091) (lf 127008761233574) (lf 9664225296)) (node (lf 4362346525) (lf 127008023060679) (lf 7852679267) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 128657222615126) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 1744981) (lf 3293455)) (node (lf 3422773267) (lf 12685058197) (lf 8389369941) (lf 3375457)) (node (lf 10537361555) (lf 106115557187741) (lf 132506789159081) (lf 10201186328)) (node (lf 1400995) (lf 15638077641) (lf 112434676543674628493180980) (lf 1425486))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 9003002018649834406036) (lf 3162407)) (node (lf 117108257235091) (lf 1515577) (lf 193520221224992) (lf 3342697)) (node (lf 103914386186389) (lf 1581239) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 56628540153895) (lf 7315497035) (lf 1693419988130267224) (lf 15369420854))) (node (node (lf 86321394720907) (lf 1466419) (lf 5973401685) (lf 3408193)) (node (lf 47832447049751) (lf 136902151184553) (lf 1941733) (lf 3506553)) (node (lf 1288047087694594062) (lf 680003) (lf 9298240007367613317292) (lf 1875998)) (node (lf 7046766631) (lf 1504246261309063238) (lf 876603) (lf 133053390143546)))) (node (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 63227757748243) (lf 3187075)) (node (lf 114908697059465) (lf 4094074931) (lf 977398781112287384) (lf 3539279)) (node (lf 7969822190145161576596) (lf 1548349) (lf 62129454243881) (lf 128652524994576)) (node (lf 88521223381137) (lf 117661167575174) (lf 134706483716307) (lf 15704809578))) (node (node (node (lf 9740205152083120300038) (lf 138552827412566) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15906250925) (lf 6241853525) (lf 3391773)) (node (lf 10403094675) (lf 1499191) (lf 8389369885) (lf 3490145)) (node (lf 12550627475) (lf 103916399599773) (lf 9150666052578913616040) (lf 131951596797976)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 139104664576213) (lf 15436464230))) (node (node (node (lf 2885804043) (lf 138553901154406) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 1540279456911474758) (lf 3277107)) (node (lf 954862087250813074) (lf 35737953558553) (lf 1859683) (lf 3375473)) (node (lf 103914654638221) (lf 1499311) (lf 110016824868412175078228012) (lf 136349911810076)) (node (lf 100617059377319) (lf 14027432139) (lf 136905641238745) (lf 133053121708086))) (node (node (lf 112711552966797) (lf 63225878470707) (lf 5973401625) (lf 3522881)) (node (lf 118209782161559) (lf 9150449853405433594024) (lf 1612345848116297798) (lf 3244411)) (node (lf 18144022470681) (lf 1679561) (lf 1657386792527921200) (lf 16241279006)) (node (lf 11879653543) (lf 1712209) (lf 8389566557) (lf 12885540928)))) (node (node (node (node (lf 4764852231) (lf 15704342606) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 118211795902611) (lf 3293443)) (node (lf 7674566190327676371080) (lf 4094074901) (lf 14832722075) (lf 3342675)) (node (lf 1269787) (lf 68723839311931) (lf 108807751488355205353373736) (lf 138548129792016)) (node (lf 105563922071704) (lf 5973352521) (lf 134156727894226) (lf 16643981347))) (node (node (node (lf 92919001325703) (lf 16107044965) (lf 92919001325703) (lf 92919001325703)) (lf 11879702699) (lf 14564368595) (lf 3473695)) (node (lf 12013723795) (lf 1396146124410372118) (lf 16980353229) (lf 3228003)) (node (lf 51131384569883) (lf 139101174472885) (lf 7181459531) (lf 10469228572)) (node (lf 1417385) (lf 12175328511995280900106) (lf 139104933028021) (lf 16644423800))) (node (node (node (lf 11476770955) (lf 138554169589866) (lf 11476770955) (lf 11476770955)) (lf 106114751766673) (lf 119311441748167) (lf 3424567)) (node (lf 47830433718291) (lf 136901614297269) (lf 1089997568963535010) (lf 3506545)) (node (lf 6936696433977169445004) (lf 1441187618913452064) (lf 139104127639757) (lf 1425438)) (node (lf 127004935774343) (lf 14832771277) (lf 136905573990584) (lf 12482797626))) (node (node (lf 43432789811215) (lf 102816485367955) (lf 5973385241) (lf 3260741)) (node (lf 963870385950048390) (lf 11584825526706189451290) (lf 128108608643271) (lf 83572547584016)) (node (lf 35736342749209) (lf 1876181) (lf 132507057856689) (lf 1425571)) (node (lf 12416589993) (lf 7583965263) (lf 14020088509751603462204) (lf 126456722931776))))) (node (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 132505178579089) (lf 139104597410012)) (node (lf 96216999387271) (lf 133603213598867) (lf 119311441764505) (lf 3244363)) (node (lf 84122774184073) (lf 103916399648923) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 2214830105) (lf 47834057990151) (lf 132506722107568) (lf 12885426211))) (node (node (node (lf 10134610055) (lf 14362124374) (lf 10134610055) (lf 10134610055)) (lf 3288702989) (lf 133605092909203) (lf 3514795)) (node (lf 1204243) (lf 12685090997) (lf 120960373571738) (lf 3539287)) (node (lf 32437673615371) (lf 68723839311917) (lf 136904835915945) (lf 102264782405656)) (node (lf 417827) (lf 15638012103) (lf 68727597867123) (lf 12483674170))) (node (node (node (lf 110512261177481) (lf 16644874360) (lf 110512261177481) (lf 110512261177481)) (lf 11745419407) (lf 16443482325) (lf 3260709)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 1135028616360984732) (lf 3506535)) (node (lf 88521223397517) (lf 139100905906333) (lf 129758144512202) (lf 10469531676)) (node (lf 1876149) (lf 1679437) (lf 9298276040562678857908) (lf 12214452278))) (node (node (node (lf 11476885643) (lf 138554706460786) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 118761685827734) (lf 3277117)) (node (lf 47830836371475) (lf 136902151184565) (lf 958565) (lf 3424633)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 132507057627309) (lf 639006)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 1024059) (lf 126456320278586)))) (node (node (node (node (lf 1335435) (lf 15704342595) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 1728595) (lf 1139544861982818492)) (node (lf 26940249612303) (lf 8929061900174174208146) (lf 136903762026649) (lf 3440975)) (node (lf 119307817394313) (lf 12550758555) (lf 1908841) (lf 9664315408)) (node (lf 2214797329) (lf 118210990497927) (lf 7852679251) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 131955757547606) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 5973385299) (lf 3178773)) (node (lf 5570256915) (lf 16443220149) (lf 6241820701) (lf 3408225)) (node (lf 102814874558603) (lf 139101174472891) (lf 136904835670185) (lf 117657945423896)) (node (lf 1466531) (lf 14027399305) (lf 139104933028083) (lf 14362722390))) (node (node (node (lf 1006739467) (lf 131956831289446) (lf 1006739467) (lf 1006739467)) (lf 62126769446953) (lf 1761367) (lf 3211559)) (node (lf 99516339658901) (lf 35737953558581) (lf 193520221159456) (lf 3244397)) (node (lf 103914386186381) (lf 1581231) (lf 129207784521898) (lf 128653330300956)) (node (lf 56628540137479) (lf 6241787981) (lf 1693419988130267192) (lf 126456051843126))) (node (node (lf 112711552835723) (lf 32439284441139) (lf 66526426882133) (lf 3440961)) (node (lf 118207768879251) (lf 136902151184537) (lf 2007269) (lf 3539321)) (node (lf 1288047087694561294) (lf 811075) (lf 1974385) (lf 15435874334)) (node (lf 3825606697) (lf 1504246261309063182) (lf 1702428836518248506) (lf 136351925076026)))) (node (node (node (node (lf 1006706695) (lf 16912449603) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 12470512450370236071954) (lf 3227907)) (node (lf 114909770817679) (lf 4094107701) (lf 1117012018828214424) (lf 3162451)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 66528037642281) (lf 131951059927056)) (node (lf 106113677893785) (lf 126457260597382) (lf 134706483716275) (lf 16107044899))) (node (node (node (lf 84122371432583) (lf 15436914790) (lf 84122371432583) (lf 84122371432583)) (lf 12684992653) (lf 5973385237) (lf 3359007)) (node (lf 12013707411) (lf 1396146674501828646) (lf 12839492372788570325020) (lf 3514795)) (node (lf 12550627467) (lf 139100906021037) (lf 1925227) (lf 133051108442136)) (node (lf 1384611) (lf 8560262142083443769480) (lf 139104664576181) (lf 15704899690))) (node (node (node (lf 5033287691) (lf 131957099724906) (lf 5033287691) (lf 5033287691)) (lf 97318524493969) (lf 1540279456911474710) (lf 3309875)) (node (lf 954862087519248530) (lf 66524816023607) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 103914386137229) (lf 105565600006318) (lf 139104396091627) (lf 138548935098396)) (node (lf 96218610196615) (lf 14832738507) (lf 136905641238713) (lf 136351656640566))) (node (node (lf 918828891648401546) (lf 63225610002451) (lf 66526426882121) (lf 3547567)) (node (lf 118209782145171) (lf 4094124083) (lf 1612345848116297766) (lf 3391869)) (node (lf 18144022470673) (lf 1745097) (lf 1657386792527724592) (lf 16643981342)) (node (lf 12416524455) (lf 5436465229) (lf 8389566525) (lf 117660629778496)))) (node (node (node (node (lf 9597689991) (lf 16107044942) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 16309199059) (lf 3326211)) (node (lf 7674638247921714299016) (lf 12416622771) (lf 14161633435) (lf 3359063)) (node (lf 17044376608787) (lf 68723570860061) (lf 136905372803303) (lf 85772107743256)) (node (lf 105563922071696) (lf 7047094345) (lf 134156727894194) (lf 16644333688))) (node (node (node (lf 110511187370119) (lf 16108003440) (lf 110511187370119) (lf 110511187370119)) (lf 11879702695) (lf 14832804051) (lf 3490079)) (node (lf 14161207443) (lf 12416639155) (lf 14832738461) (lf 3309923)) (node (lf 85835946946058649289785356) (lf 106115557073053) (lf 130307900334283) (lf 11678220316)) (node (lf 1482921) (lf 15772262603) (lf 139104664330421) (lf 16912859260))) (node (node (node (lf 13624254603) (lf 133057014022256) (lf 13624254603) (lf 13624254603)) (lf 132504104607917) (lf 119311441748119) (lf 3473719)) (node (lf 30238650343447) (lf 101717107875993) (lf 1089999767986790562) (lf 3539313)) (node (lf 8117288054694580748428) (lf 1441187618913386528) (lf 139104127639725) (lf 12214255646)) (node (lf 127005875364007) (lf 15906513101) (lf 1121530463204868280) (lf 12482887738))) (node (node (lf 43432789794827) (lf 133603213615283) (lf 8120901705) (lf 3293509)) (node (lf 1253401) (lf 12685107379) (lf 128108608643239) (lf 85771570872336)) (node (lf 2214846489) (lf 125358554317000) (lf 132507057660081) (lf 12214255651)) (node (lf 11879653513) (lf 5436465169) (lf 139104664527069) (lf 128655746220096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea2435c4e50aa9 0xfb2436c70504a2 0xeac1bf486f87fa 0x21ce37d86c090e3) (w 0x19ac31bc6fb0c6d 0x1cd243bc16b10eb 0x19d243cc8610906 0x1ba437346758c52)) (q (w 0x1b5a43ec66f10f7 0x125a43fc6e70dd2 0x136428148818756 0x2216245837e9107) (w 0x1b9e37386e90d61 0x22262e8888789a2 0x1732445c18309a1 0x18dc356488d8a22))) (q (q (w 0x1b92448c16f111f 0x1bec35648938df6 0x13d443986e4912b 0x199244bc511111a) (w 0x101438046658df6 0x189436248998ee6 0x22760fd85349137 0x1b5244fc3d510e1)) (q (w 0x18a432048a18df6 0x19ec37186ce8c53 0x151a2aac3730aaa 0x3cc23346cf8b2a) (w 0x6bc14380129147 0x229e16b82b6914b 0x22a61d183ab08cd 0xe5a455c8a10d81)))) (q (q (q (w 0x37c0b748ad8746 0xa7c14448af82fe 0x8b411886089163 0x22d62ab85809167) (w 0x168245bc48d0bc1 0x21d40b748b98b5e 0xcb43f848bb86be 0xce43ed432d900e)) (q (w 0x1762196c32d0686 0xd3c3ae48bd8a52 0xb7e16f8110917f 0x19cc460c6b70d69) (w 0x1a42462c4cf1187 0x1adc34948c78db6 0x188e311865c8d27 0x4a32ec88f099d))) (q (q (w 0x4cc3c2812d0262 0x232e3d180129193 0x4a3c4c7890025 0x121c44247858f0a) (w 0x23362118460910b 0x1822467c8c306bd 0x71c27684ef0692 0x1bec32d48d1838a)) (q (w 0x235643e85d091a7 0x198246bc8d30cd5 0x236631f82bb0c4e 0x236e27684ef0c0d) (w 0x18ec46ec6e90d41 0x1a7a470c45911bf 0x239637288e38df6 0x3f2473c6230c75))))) (q (q (q (q (w 0x1e0400948e98176 0x23ae46e868e8f03 0x1fdc3e482d71065 0x23be25e837e91db) (w 0x23c63e484730fad 0x1bda479c8e30d59 0x189c31f46f78df2 0x9e430d86548c4f)) (q (w 0x1e3c0e4461b8c8e 0x19e41b9463f9052 0x13b427786088f1f 0x212c3d181c891eb) (w 0x6d4310864a8f47 0xdcc14c86810c43 0x192e05f84a28533 0x167a47bc5af0bb9))) (q (q (w 0x4a47cc4e909de 0x16bc2cf48fb8182 0x23fe26c854891fb 0x1ab4480c6fb0d19) (w 0x24162d785d89207 0xfc4483c8c70c79 0x242e2b185849213 0x24360ec85230a15)) (q (w 0x35a487c89b0d45 0x566156844902b2 0x142a488c6e90d1d 0xa0c3b0491383be) (w 0x1de42f185e70eea 0xc7418d8756922b 0x1d4c18d87ec922f 0x1cfc19487be9233)))) (q (q (q (w 0x24763be80129237 0x16723c5c78b0025 0x161a48fc4e909de 0x107423248ad915a) (w 0x7ec2c34921890e 0xeb4299492383ea 0x176a492c5850b06 0x161a493c4eb09de)) (q (w 0x1b62494c3ab0762 0x11cc3de492b8c4a 0x8e42a5492d8f5e 0x1b9c269492f845a) (w 0x24c610283b689a7 0x190c499c6f10c25 0x173a49ac1b5000a 0x16a42e849378a1e))) (q (q (w 0x24e624185d08b53 0x184e30a86130009 0x1ce230ac43f098d 0x1ea249dc2d505ae) (w 0x24fe3d2893d85ae 0x134c49cc2d91271 0x13a426e44d38906 0x1a42a744dd8362)) (q (w 0xeb4206494180ce 0x153a4a1c5830b0a 0x174a4a2c06300ca 0x155c2a449478a22) (w 0x2286450868c9293 0x189636c86250ce1 0x1b662d283150c15 0x1d8a4a5c5570c0d)))))) (q (q (q (q (q (w 0x12e4477494d85ae 0xae24a7c4a111df 0x118a46bc35d11ae 0x182a4a8c88501de) (w 0x4d425149538b4a 0x1834157860692ab 0x2566220842a92af 0x141a4adc2630135)) (q (w 0x95c04f450783b2 0x15fe2bf856a92bb 0x18324afc5210b01 0x1bc434b4961888e) (w 0x258e28784f48d2f 0x2012342c6f10d09 0x108c254496585b2 0x25a637486c292cf))) (q (q (w 0x11a218fc31f0e89 0xdfa4b5c02d0062 0x224c346496d8886 0x161410085329127) (w 0x11141bf45338b02 0x25c603483c492df 0xd224b9c2330691 0x11e42e849758542)) (q (w 0x25e614f82f292ef 0x17642ee82050a61 0x25f61e184a892f7 0x19e24bfc6230571) (w 0x24ce1b980051266 0x9ce13782731269 0x260630182af0b8d 0x176a0dbc1b70025)))) (q (q (q (w 0x111430349838a1e 0x261e21e84a0930b 0xdfa26dc4e909b5 0x1332023c1c1008e) (w 0x101426848cf919e 0x262e35b86dc9313 0x12924c6c42308c9 0x228a4c7c4bd077e)) (q (w 0x111c2ce48a3910a 0x264e20f84a31323 0x25f62f4897d0f6d 0x17624cac4750999) (w 0x17724cbc52f0912 0x11924ccc5d9040a 0x6d24cdc469074a 0x237c22b461b8c36))) (q (q (w 0x14fc2b5499d82d6 0x181c2ce83d90472 0x223c266499f8c16 0x12a41eb84a29343) (w 0x2696070816a9347 0x269e1d683a30a15 0x12824d4c4d90b39 0x5ba4b8c4a312e2)) (q (w 0xd724d5c2b911ce 0x23541ae49ad8652 0x143c2d285cc91ab 0x160a4d7c5030b3a) (w 0x147c2c349b184ca 0x26d647984d09367 0x14540e849b788b2 0x134228ac4fb09ea))))) (q (q (q (q (w 0x26ee0b689b9911e 0x5aa4dec07d07fe 0x221c2e949bf8246 0x2382443c5110906) (w 0x27064d280e108ea 0x1ad24e1c55d0a8d 0x100c2b9498b9316 0xf0c2a744038a26)) (q (w 0x271648183ec8a27 0x34439f49c789a2 0x272e47382b89393 0x15ca4e6c9b902d5) (w 0x23840b549cf87fa 0x3b43ae48e181da 0x274e291850493a3 0x1cfa4eac3fb09a1))) (q (q (w 0x5fc39149d782f6 0x276e19c873e93b3 0x15ca4eec09f0e09 0x1a041b949df9316) (w 0x278608a87228d03 0x47409989d702d5 0x15b40ee89d293af 0x3d439149d38392)) (q (w 0x133444a865a93c7 0x1ea449f81830572 0x6444db465b8f4a 0x22ac27a49e581c6) (w 0x1adc35248ab8ae6 0x279e10d88a48d4b 0x11824e4c9c90899 0x179c3d349e9872e)))) (q (q (q (w 0x304009813713d7 0x111c3df85a10efa 0x27b625484a10972 0x111c1e188fb0945) (w 0x14fc3be859d0b46 0x21fc2b948fb93da 0x1ed43dc8511111a 0x1ae433a89ac93db)) (q (w 0x198e33b8662935b 0x27be230802f08c9 0x24003830d0271 0x27ce4e882b893e3) (w 0x12ec22389f10b41 0x23ee47d84a90942 0x27b63dc83fd13d9 0x1efc4f8c30d13d5))) (q (q (w 0x16742d189930b6a 0x132a47dc8fb0a7e 0x8724fac5731316 0x22842b949f78622) (w 0x27bc4f449f990de 0x92c050870493d3 0x23e03d808f02e6 0x12824fbc06713ed)) (q (w 0xdfc4fdc3e307b2 0x278247dc7b311f6 0x23c1f841018202 0x1b5434784d10aee) (w 0x1a8437d86e90d5a 0x23e1fe84550d3e 0x145434fc0ed02d5 0x1adc33b86c70c82))))))) (q (q (q (q (q (q (w 0x5ec26786b50d72 0x1d7439f8015096a 0x1e9c09b81330026 0x1afc32884d70bce) (w 0x11b41b9867f0d56 0xff41c2808f08e2 0x1df43bd87ab0f5a 0x154429b858b0f62)) (q (w 0x1ebc3da8429081e 0xf9c1ef83c70846 0x129408e85590f72 0x15743df83e307b2) (w 0x1ecc47d841f06fe 0x1aec37886788a2b 0x107c1bf464186e6 0x1a8628884f48cf3))) (q (q (w 0x1ad635888dd08ad 0x178233cc5590cf1 0x1ade293850503ee 0x16cc1bf85610391) (w 0xafc2cf46bb8882 0x149c0ed85048dd3 0x16cc13d859e93c3 0x153c4fb84a493fb)) (q (w 0xdfc1ec83e30ac2 0xdca4fbc4d9083e 0x774009467b8cf6 0x129429380670a0a) (w 0xf641f186bb0a9e 0x10a44fb837f0b3e 0x23ec3d9877d083e 0xe5235dc51509b2)))) (q (q (q (w 0x140c4fbc5050062 0x140c44e850c93ff 0xf9c04787ac913b 0x1ebc496837f07be) (w 0x103c2a88423083e 0x22741c087b911f6 0x1ecc28a84d90d76 0x145628f85d8811f)) (q (w 0x23ec3d98679011d 0x19e62d78606811f 0x3bc35dc9d90eb9 0x152a3bec77d0026) (w 0xc3c4f548fb8772 0x128447787bf0a96 0xdfc04789a3077e 0x22fc3d449d98f66))) (q (q (w 0x28060bd875c917f 0x27aa501c8ef0cf1 0x9ec2d04a0586a2 0x135427a4a078b66) (w 0x116447984ca9413 0x19fe33f83729417 0x171a506c3bf0941 0x283e2ce85a3054a)) (q (w 0x1552508c3bf129d 0x1b9c2e64a138452 0x12ac2d284cb142b 0x133250bc60d0c12) (w 0x7b428e4a1982f6 0x1c8a0f6c4f509f6 0x11ac241846501de 0x286e0c1875c8a3b))))) (q (q (q (q (w 0xfbc50ec903099d 0xd7c3d44a1f80fa 0x288e09b84a89443 0x1d72512c48513d1) (w 0x27c42514a2781c2 0x27ca514c44313e3 0x1e9436286db0cbe 0x143c16682bf09ea)) (q (w 0x9b451485d90bba 0x28a625c86788d8b 0x1ebc3d683850d89 0x27aa362c7b5144a) (w 0x152c25483118622 0x28a436287be93d7 0x167426a85a1011e 0x1ea2362c9d90b62))) (q (q (w 0x3b415c4a258682 0x21bc449888c9453 0xb3406c81009127 0x1b9435185d108b2) (w 0x1a440b986fb0db6 0xfd41f689c70d1a 0xe1444987b90a66 0x1eb44f487af125a)) (q (w 0x23c3d984a10772 0x16943da86c50f7a 0x2764223844b088a 0x5fc0c888be8203) (w 0x1efc4f885a08d23 0x4044ec84430c0e 0x17cc44b46db811e 0x1ee428883fd1156)))) (q (q (q (w 0x12d44e448978f6a 0x1bec35684cb0956 0xfb4348868d0e46 0x225c29983f5138e) (w 0x1ecc1c289eb0772 0x24b43d787b50f7a 0x1bee25c86068d1b 0x1eb44f4868d0f7e)) (q (w 0x1b144ec808f0db6 0x4042ce84d50b42 0x1a364d684cc8203 0x1b163da86a10f71) (w 0x1ea449f82db13c5 0x21bc48886c28db7 0x225e3dc86c50d87 0x1282360c8950d81))) (q (q (w 0xe14437489587ba 0x168c1888992917f 0x23fc2ce85b50f7e 0xc46080808f09b2) (w 0xc44488c3bf06fd 0x40426c85470f66 0x147c2c04101811e 0x26b647284548623)) (q (w 0x5b24e4c07d02d9 0x136a484c07d1212 0x6bc14744db8362 0x7960d581e4851f) (w 0x17122e0c4ef0b81 0x6c426f45c589de 0xa360d7828c89bf 0x87a10ec1ad0439)))))) (q (q (q (q (q (w 0x6ac0f3421f835a 0xa460d7829083cf 0xa2a2e1c4ef0b85 0x6bc144428b835e) (w 0x171e27785c68513 0x14c22b5c4ed0ad5 0x13ac29a453189d6 0x15b6276856c8a6b)) (q (w 0x2602458c1af1161 0x6941064981888e 0x8362718518834b 0xe2a28cc4e70b59) (w 0xdac1de438b86d2 0x146e271851a877b 0x74213cc1a704f1 0xdb420b41d18346))) (q (q (w 0x74e0d181d2882f 0x24820d4c1a909ad 0x13b42bf44d781de 0x16b623a89e48aff) (w 0x12490c00b13a5 0x187c002461d8c3a 0x185e30b80048c3f 0x6d2002c6190009)) (q (w 0x19140da46198c86 0x191632381b48c87 0xdca0dac6490369 0x1bd42f743738cfa) (w 0x18d637c86348bdf 0x1a0a318c6770c61 0x1bc432646478de2 0x190e37986428c93)))) (q (q (q (w 0x185a326c6e30d79 0x1b8c33d46178dc6 0x1636980048cef 0xdca322c6d30c89) (w 0x1aac31643738da6 0x19ee35586888c5b 0x187233ec6ab0d35 0x1aac33f461d8d56)) (q (w 0x18ae334862a8cff 0x187a32cc6690cb1 0x6ac009461f8cd2 0x6ee0dd80128357) (w 0x4a0d8c1b10025 0x6bc00941ad835a 0x6e60dc8012835f 0x4a334c75b0025))) (q (q (w 0x1e6c00946838f22 0x1a6e3cf80128d13 0x4a355c7950025 0x2c0e440138e06) (w 0x3e00781c88017 0x6a2008c0110391 0x137a0d4c4e106de 0x13bc4c041c989d2)) (q (w 0x13861ef857e89bf 0x27022bfc1811379 0x13b449046bd82fe 0x1b8e48784f48da7) (w 0x22c2378c9ad1119 0x2c0d742c18582 0xc6c1ae46f3801e 0x1be61f185848deb))))) (q (q (q (q (w 0x195a381c67506bd 0x239422b46578c3a 0x24243ae475b8ba2 0x1e5633182b88f23) (w 0x168a3cdc43f1321 0x5b23cfc59f0882 0x24861f9890f920e 0x260630582390ad5)) (q (w 0x264618e862506bd 0xd844d6c87d0ba5 0x16142c0824b0a1e 0x44005891c937b) (w 0x103c2d049c1801e 0x72c28549d384da 0x243e48783ee93b3 0x128a4f1c07d0802))) (q (q (w 0x279622b811d081e 0xfb24f5c0e11339 0x38c3ad49f18702 0xb9c17689c08eb7) (w 0x11043054a2b8f66 0x27c64f88460945b 0x28be2a782310ad9 0x15ca518c0d908cd)) (q (w 0x28d63038a338aa2 0x17423adc2d90eb5 0x1b9451bc35d0db2 0x28e635388e30cea) (w 0x11944f780bb1239 0x2ec034891c9477 0x11944f784a10946 0x247251fc419147b)))) (q (q (q (w 0x27024a8c95101e6 0x181c305855f054e 0x1ecc2dd89990bba 0x26064c086069483) (w 0x1292521c11d0945 0x16ec3034a45823a 0x29261dc84a0948f 0xc2410e4a4b881e)) (q (w 0xd843128578949b 0x293e157860c8c4b 0x11a2528c2af0b89 0x29443064a538056) (w 0x1ecc4e04a518c0e 0x29560c688ce9383 0xe2a52bc2331381 0x2044994a59803a))) (q (q (w 0x8360f9820c94b7 0xdfa52ec35d0f51 0x1834262c4c3098a 0x60c39f87a90686) (w 0x261252fc7b302f6 0x9844e049858886 0x298e4c28a5094c3 0xd72532c1910e45)) (q (w 0x7bc2e74a678322 0x140a28bc5170af2 0x29ae1c68a698a42 0x140a536c0f503c9) (w 0x13645354a6f871a 0xe9c1d1858094d7 0x16141d6858294e3 0xfbc52c83ec94e7)))))))) (q (q (q (q (q (q (q (w 0x29d6134858694b3 0xfca53bc4d9141d 0xe1e1c384590032 0x11a43d486db06c1) (w 0x29ee26c854694f3 0x14662e9829b0a31 0x29f62da841b0b39 0x167a28cc5190b99)) (q (w 0x289c3914a7f8b6e 0xf3c1e583ec944f 0x15c00c861e9503 0x105a541c3f107da) (w 0x2a1622a84590156 0x2ac20b8a830d39 0x220a055c45508b2 0x1d72543c08f0a42))) (q (q (w 0x29c44414a899116 0xefc4e0837f0a46 0x29ec11682af0b6a 0x155c306860711fe) (w 0xf0c2524a8b8f66 0xdca547c131151b 0x103c34c81010732 0x1eac3d88455150a)) (q (w 0x107c0804a918f76 0x2472549c7b306fe 0x8342e84a958722 0x2304544420d8b9a) (w 0x220a54cc6ed152f 0x1aa425b4a9b8702 0x221451d44b78cee 0x128425183c3077e)))) (q (q (q (w 0xefc2a346a98f66 0x28fa54fc559153b 0x155c4a58a51088a 0x2a8e07984689543) (w 0x15c1de4aa58726 0x272553c3f107da 0x3cc35d43db87b6 0xf4c50946bb8efa)) (q (w 0x14443bec5730af2 0xf0c52684a29427 0x151c2a48441045a 0x155c4a58a510c1a) (w 0x1ec429b8a130f72 0x1efc25587bd0f56 0x28f2526c4f109ba 0x280439f4a3d8846))) (q (q (w 0x1b32555c4c11553 0xefc5494aad8c42 0x2a1c2908a7b155f 0x2743824ab19106) (w 0xffc0b9805d00c6 0xe4426584cd123a 0x23c35883a90746 0x115453d854f11ba)) (q (w 0x136420784290932 0x4c4263405d8702 0x1484477406392ce 0x1602559c94b116a) (w 0x230c2664ab58bfe 0x40255cc35d156f 0x29de3d98a7706ee 0x14844cd82c90a15))))) (q (q (q (q (w 0xec423042c9871a 0x2aee080838d1106 0x18a55ec3510f4d 0x4041e1837506ee) (w 0x7d453640638846 0x29cc45184670a16 0x23bc25e838d0a42 0x29b62ab87b31542)) (q (w 0xc2455fc22d0439 0x118a560c4a30c1a 0x23bc538895192a2 0x2942560c7b31582) (w 0xf0c56084190932 0x13742a38549077e 0x23ba536c55714da 0x1ecc23086a9071a))) (q (q (w 0x21bc4778a488d53 0x29262308381071a 0x115a560c13112cd 0x198c47182b90b26) (w 0xfd426886b90d5a 0x1d740768183137a 0xd443d4893f0f4a 0x178c3df85570696)) (q (w 0x17a43db85eb0f4e 0x5b403f861e9587 0x39c1c186290d02 0x13444e689c70d72) (w 0x12bc259817b002a 0x4d439f875d123a 0xee41e1811d0266 0x1ec425584a10946)))) (q (q (q (w 0x25f2562c77b0f56 0x25f62f587a7026e 0x229a563c5eb1579 0x174c2c8850f13b2) (w 0x16463d2893f0ba2 0x198c1a587a9158e 0x132c358887b0d72 0xff42f587a7158a)) (q (w 0x17a43db8ac30f72 0x23bc09a8a9493b3 0x21bc1dc84a10952 0x24044be89d90702) (w 0x1ecc56284cb0d5a 0x17ac3d385e30f7e 0x1edc56187b907fa 0x4dc54649d98bd2))) (q (q (w 0x16462c887a8951b 0x1e9c1a587bd06a2 0x2a22563c7bb0bd6 0xe0422a88dd0d62) (w 0x2a6454b8661158e 0x1ee41fe89d9081e 0x1ef43d7892d1586 0x17ac3d3834b0f52)) (q (w 0x163c44649d98f76 0x1ac4471887b08aa 0x226c362458f8d5a 0x115437886a30b1a) (w 0x163c2658ac5081e 0xe1456187b907fa 0x1ebc3de89d90f6a 0x1edc2f587a7125a)))))) (q (q (q (q (q (w 0x29422c7c7bb0bd2 0x98447789c10b7e 0x1a2a4ecc5210a46 0x27642c24a899506) (w 0x1c142ab8ab3116a 0xfd41fe83ff0f72 0x275c3ae49d98f66 0x274422b840f0946)) (q (w 0x1ae4356862911c6 0x23c10d8a9493a3 0x275e26c8a7b0a9e 0xefc1e18a951525) (w 0x179c21487a713ae 0x2ac454587bf14ee 0x8c41ba856c93af 0x136453d854f011e))) (q (q (w 0x115c47285cc9517 0x1d7426580ed0bea 0x143c0f187a513a2 0x24741c888830a1a) (w 0x2a2c1df83c31526 0x179c20784290f4e 0x1ebc3de87bf14ee 0x1ee41fe84d9125a)) (q (w 0x14324e8c58f13ae 0x24741628a958722 0x30415283c30512 0x168c25184a10b3a) (w 0x167a54bc4d90202 0x143c16285cd0b4a 0x11541c088830a1a 0x1ab435888e310f6)))) (q (q (q (w 0xd343ae87a91116 0x143c44142c589b2 0x154404785730722 0x5ec39f83430c1a) (w 0x237449586b109a2 0x3b41ab84570d46 0x103c16287a50eba 0x19c2a742c5952e)) (q (w 0xb1448e83c3094a 0xb1626c8a970852 0xa1448e81e31529 0xff41624a9589b2) (w 0xe0420789ae858b 0x1ac422c845710f6 0x60c4458a3901da 0x1e943d4893f0eba))) (q (q (w 0xb1426c83510696 0x275c3dc89d107fa 0x163c49687af0f7a 0x29ec5438a8a858b) (w 0x1ebc53b849900ba 0x14124d7c4ab125a 0x7924e8c50d074e 0xa2410e8009037a)) (q (w 0x23fc1e18a950616 0x167415285ff14f6 0x1ecc47789d10b46 0xff44fa49d789b2) (w 0x2ac42a8850f0f72 0x126402e8a7b1106 0xb1425589af13ae 0x1762c7892d0f5e))))) (q (q (q (q (w 0xf64162c3030c19 0x1efc25184a112e2 0x1edc2f687a70bca 0xd443d249af80ba) (w 0x24fc0c18a3894ef 0x115c1a58a878f52 0xd443d2875d01da 0x1efc49687af0f7a)) (q (w 0x1edc2f687a70bca 0x26be4d7805d081e 0x1d740bd89a10d3d 0x9e415e49a1823a) (w 0x174428b82d103a6 0x194420b8433041a 0x187434e86cd0caa 0x47c1f5861f000a))) (q (q (w 0x5bc22b838708b2 0x238c495887b02d6 0x1ac431486631202 0x133435c86ad0d66) (w 0x1343ae817b01da 0x268425483b9078a 0x1dec3d583510f4a 0x162c49687af0f7a)) (q (w 0x17b43d3858f09e2 0x23bc1cc84bd0956 0x26bc260873f0f66 0x1743db85e50f7e) (w 0x83635a84cc800b 0x1ea43ae818d01da 0x103c1a887a50696 0x12ac260873f000a)))) (q (q (q (w 0x17b43df87a7135e 0x1ebc02e87b70bca 0x14b45304005925a 0x252c45a8a730b6e) (w 0xfd41fe87b90aae 0x60c2bf89c70e0a 0x1761a6875d0f52 0x1ee44cf85a51125)) (q (w 0xee402e810085a3 0x29cc1b1835680bb 0x1ecc16885570c1a 0x17425083b90202) (w 0x1ed425184a1023a 0x16dc2968a5680bb 0x252c45a860d14e6 0xfd41fe87b90aae))) (q (q (w 0x1efc02e87b685a3 0xe143d385e70bda 0x23843d2405d8f6a 0x1cfc3ae817b06a2) (w 0xe14251811d0266 0x163c002805d0f6a 0x1763de87af125a 0xfae118806b043d)) (q (w 0x1ea40bd831b119d 0x29cc1a6824b0eba 0x10cc44645178aae 0x238c43d80ab08aa) (w 0x132c35686b11202 0x1efa296c38507fa 0x145c3db4651940a 0x130439f8abd0bda))))))) (q (q (q (q (q (q (w 0x12ac3d9865111de 0x26f41fa89c68a2f 0x1ea449f875d0306 0x1ecc507853f0696) (w 0xee408083770f7a 0x14b43dc8517070a 0x162c00287b50956 0x1dec3de87af125a)) (q (w 0x131c09984a90f56 0x1edc080837506ee 0x1e9c02e858f0bca 0x196a32ac7bf0bce) (w 0x295232dc0ed04da 0xcf430446b58636 0x97c13289c10b6e 0x29cc12586b50f52))) (q (q (w 0x1ad62f687b70aae 0xfd443989631169 0x280426689c70d5a 0x14dc2f7864d0352) (w 0x1dec29687b9070a 0x1d72449c5f10f56 0x1e941a585a30cb6 0x12a41dc889309b6)) (q (w 0x1cfc35a87a71342 0x1e9432a88ef0982 0x14b43dc87b30a2e 0x143da805d0956) (w 0x1ebc496858f0b16 0x1763d5877b0f7a 0x1cfc3ae84b51431 0x17d426645178266)))) (q (q (q (w 0x24fc3ae85d10306 0x2374358834b0f52 0x179c3d388e30dca 0x5cc12580a28cab) (w 0x17442fb835d06b6 0x1a9c33a87a9127e 0x1e232dc8e30dca 0x28c04f855b0332)) (q (w 0xec32d826914e6 0x1ec1fa83ff0e0a 0xfcc1f68a930f72 0xd441dc83bf117e) (w 0x1ef4546891d094a 0x1a8c463858f0852 0x1e9c28b85e50f6e 0x237435887bf0bce))) (q (q (w 0xe1402e840f08aa 0x24b43d780050f6a 0x2a4c16883ec8077 0xe14252898f0772) (w 0x155c367894a85a3 0x1afc33d8aa68cb7 0xff429681a91502 0x127c32d87b90d8a)) (q (w 0x1dec3d587b705a2 0x1a8c44d88c70b16 0x1ed41c2840f08aa 0xd2c543875c85a3) (w 0x1fc499452d86a2 0x17b429687a68cb7 0xe14207845505a2 0x163c3de803b0f6a))))) (q (q (q (q (w 0x1ebc002892d00ba 0x1e9c1a886548077 0x133455587bf0bce 0x2374358803b0956) (w 0xe1402e840f08aa 0x1ebc3de80050f6a 0x3642344005925a 0x5ec4e389cd0702)) (q (w 0x4cc1dc873f0eba 0xee25184a1023a 0x1ac4331887b0b21 0xd443ae888b0d72) (w 0xd2c3d485eb0f4e 0x17ac3d3839300bb 0xce455484d085a3 0x169436e860b1182))) (q (q (w 0x29442a889ed0ae6 0x1ee43da851107fa 0x106448e82d10f7a 0xff43de803b084a) (w 0x1e9c5468aa10f72 0x1efc2f487b70bd6 0xb4600287bb0bc6 0x1acc36a8a4d099d)) (q (w 0xe041f688c71202 0x24740bd80f308c6 0xee43da873f0eba 0x12843548133026a) (w 0x2a843dc83fd0946 0x119a296c7bf151a 0xe3c233458f8726 0x1efc3d9855d06fe)))) (q (q (q (w 0x2a3448e846b0bc6 0x17a43db85eb0f4e 0x24740798a510f76 0x1c8c29684250832) (w 0x11ac23f847b0906 0x1e9c3db8a8d05a2 0x178c2f585e90f7e 0xb4600287bd0f76)) (q (w 0x1ee41fe89cd0eb9 0x11a445a80d90d76 0x4041d283ab0762 0x179c2f687bf0f6e) (w 0x145a296c11d08d6 0x5ac3df86370d5a 0x11a43dc80d9116a 0xe941d583b107fa))) (q (q (w 0x28f423581010076 0x4cc39f817b023a 0xee21184a30eba 0x136c2d183070c19) (w 0x125c07984690726 0xdd41bd83d90f7e 0xec3db89710bca 0x14b43d38135123a)) (q (w 0x28f425184a100d2 0xee00282d10846 0x11ac168ca7108c1 0x179c3df86b50aae) (w 0x17ac3dd85ed0f6e 0x21ac1b88518860f 0xa6c31086d10dc2 0x22342e9822903de)))))) (q (q (q (q (q (w 0x1ac4495887b0af2 0x144426589f50d66 0x146632e816a8537 0x3643ae812302f6) (w 0xff414d846b08ca 0x1ed439f83070f72 0x108c4eb88ef0982 0x17b43dd87bf0f6e)) (q (w 0x1ec43d985eb0bce 0x26f2183c4ab0ef6 0x118c3d486db1402 0x22d438283b104d2) (w 0x29c453983f507fe 0xd2c53c44638aae 0xeac1d888b48a5b 0x19d4500852c8b23))) (q (q (w 0x29c423184cb0d72 0x1edc2ab8a730496 0x1eec2f187bf0bd2 0x13744ec805c88c7) (w 0x12ac23184990a8e 0x1cfc3de83070f4e 0x23bc2ab8a710982 0x178c3df87b30076)) (q (w 0x143dd85e90f6e 0x164453687230906 0x17a43db80050f7a 0x1eec2f187bf11de) (w 0x742231c7b30076 0x285c324832f127a 0x15440f783890c32 0x174c36284f70452)))) (q (q (q (w 0x16342d585790ae6 0x1743da888d0a22 0x178c3df877b0f62 0x223202ec7b907fa) (w 0xe3436287b50b1a 0x24ac43d805d0702 0x1ab435986b110e6 0x1ee41fe805d8996)) (q (w 0x8a63d9895083a3 0x8a41c7851d1239 0x74423584830e46 0x12ac02e41d192fa) (w 0x1763dc83fd0f76 0x8a6331826d0571 0x133c30286b90626 0x86c3d2818d0a96))) (q (q (w 0x36407a86db0f52 0x228c233834b123a 0x153207ac4ab0f66 0x137410d85111466) (w 0xe3c1c6891d0f6a 0x133c359892b01ea 0x11ac24187231402 0x109424c849b00ba)) (q (w 0x118c3dc83fd03a2 0x23bc25e84c10e7e 0x178c2f487bf0f6e 0x1e9c25587b30f76) (w 0x1ef4002803b060e 0xeac1d8858080bb 0x259c29f8a7108c2 0xddc50784c70266))))) (q (q (q (q (w 0x17943db810106ea 0x3d621187b30f7e 0x7462ab859105a1 0xa0c3d282d90571) (w 0x2ad42d042d184da 0x133435c866305a2 0xec406c87230d22 0x1184234848b0756)) (q (w 0x17fc53843898956 0x7441c684db0b3a 0x11ac1c444638846 0x3d4477846308c2) (w 0x3d621187bd0f66 0x1aec39182d9110d 0xe0423084690916 0x4cc4b383b9112e))) (q (q (w 0x1ed450784c709aa 0x2aec031837506ee 0x17943d287b70202 0x1ef43d987bf0ca2) (w 0xe263dc83fd0846 0x16842d284d314ed 0x1ae40c3866305a2 0x122c06c84cb0e46)) (q (w 0x12ac230846908d6 0x14e444b42d187fa 0x1ec414d89f50a76 0x1ed428883fd0ef6) (w 0x14e43db429b8f72 0xee41e1889713f2 0x147448e813712ce 0xe343da85110536)))) (q (q (q (w 0x1cfc1688381071e 0xe242f888ef0982 0x108c07a87b907fa 0xc1c3d3805d0b16) (w 0x1ef43d9803b0956 0x3bc48e4005800a 0x30c215403b81e6 0x220c3da405d894a)) (q (w 0xfe42a9857281eb 0xb461dc84a48537 0x22d2183c52109b9 0x2cc06b43898a42) (w 0xd72231c1190236 0x12ec1bf44d38db2 0x92c51044f7897e 0x27042948a731362))) (q (q (w 0xc541df822d06fe 0x151c2a485bb0b7a 0x1ecc2ab894b0c1a 0x14b6342878e8a3b) (w 0xe141e58539954e 0x10d41fe88bf08e2 0x28044ed821c8a77 0x151c2a483c3045a)) (q (w 0x22d22c6c5570c1a 0xfd41fe87b90a52 0x140c01881e48b57 0xb342ed46498a0a) (w 0x39c22d465186c2 0x14a41bf4415882a 0xfec1fb865a8cab 0x11541f683f30822))))))))) (q (q (q (q (q (q (q (q (w 0xe1e1c28387082a 0x1046244848506fd 0x1584242c0670439 0x29ba32dc5470a9e) (w 0x1094230465d8a4a 0xf0c1bf891d071a 0x132a33dc7b3077e 0x27fa354c4ad08da)) (q (w 0xdfa35ac503074a 0x1b3e24886c5891e 0x1b462078a430d3d 0xfcc236807f14b5) (w 0xfec1c28415070e 0xf74438438787ee 0xc3c24246d98886 0xee424c89f0861f))) (q (q (w 0x1b6e0fe89c0890b 0x160c2de85e10466 0x155c4a5851f0c1a 0x17602e84a08dc3) (w 0xe4c292802d0a15 0xefc33d837f0b1e 0xa9c4e0467b8f66 0x157c497860c8f7b)) (q (w 0x16f417889c090d7 0x1df428785d90bc2 0x10d423a84710e46 0x1eac3d884cf09a2) (w 0x15741bf477d8be2 0x1ea2449c60d10e3 0x13444d886b90e06 0x92c11983f51382)))) (q (q (q (w 0x16042de8a5f062a 0x147c2c8860d0b06 0x1c0e23585571296 0x153a28ec58d0a39) (w 0xc3e252886b061e 0x1ea22c6c2ef0bc1 0x7f41b089c104be 0x225e1668a730496)) (q (w 0x128a467c31d06b9 0x11044b8492d825a 0x1a4c1c383ec927b 0x28d21c3c3850d4a) (w 0x176a2eac50f0baa 0x270a49fc5bd05ba 0xcdc3064951877e 0xccc30549638abe))) (q (q (w 0x4d448e43338b7a 0x19ec1c98a8d094a 0x1ea41c085ad0f5e 0x28ac39187a50a16) (w 0x178417882e103ee 0x258c19989c10a4e 0x290437087b907fa 0x247632781d28dc3)) (q (w 0x5bc15d86430102 0x3b4127824d0642 0x1ea43d2836106ba 0x1dec3d8834b06a2) (w 0x198c31482cd09e2 0x1ae433a88970f72 0x5ec25585ab099e 0x1ecc47784c10e7e))))) (q (q (q (q (w 0xec07d497d800a 0x10941a8821b005a 0x29242a584670a16 0x25f43d7867b071a) (w 0x19d448088970f72 0x17fc26786b90d5a 0x17842ec817b0556 0x13042d585250e7e)) (q (w 0x1b8425584b911de 0xe1a01dc0050f66 0x14742a386730772 0x1dec3d587b10aae) (w 0x1acc3be451d800a 0x22fc1c388c70dba 0xff43bd87ab0f62 0x1c8c2d687a4870f))) (q (q (w 0x28ac17882e10f52 0xe1c1dc805c8b5b 0x1ebc3db87bb1482 0x1eec26e851d0f72) (w 0x258c3d7803b0f6a 0x1ea21c3c0050f6e 0xe1c0c1867b8696 0x15321c3c7bf0f4e)) (q (w 0x263c2ae860d0612 0x10941464309877e 0x28ea370c4a30626 0x2a342a186e1093e) (w 0x17ac3d385e90f6e 0x178c3df86010f76 0xc042a446e18f76 0xc3c370860d0603)))) (q (q (q (w 0x17ac3d385e30f7e 0xc3e3dd85e90f6e 0x1ec03e809b0e09 0x1784170830e8dc3) (w 0x2664184837f0a5e 0xccc4e08387147e 0x137400287b312c6 0x1e9c2f487b70076)) (q (w 0x1eec2f187bf0bd6 0x14a42b987b88613 0x16b44e0430f8a1e 0x17fc2a68213070f) (w 0xc3c2ec85e10b7a 0x187c3458aa7079a 0x10541dc807f0102 0x1eac1c283ed07e2))) (q (q (w 0x240401d87b50ef6 0x1acc49586ad11c6 0x130439f817b099e 0x1edc3d988ef0b56) (w 0x277220ac4ab000a 0x86c03d807d00f2 0x1534125816f0426 0x119c2a8857901b2)) (q (w 0xed41d6830f0f72 0x142878529074e 0x1e9437088ae861f 0x7f41018723033a) (w 0x28ac03c82f105c2 0x1534109821b1382 0x17642f085bd0bfe 0x10543d78485061e)))))) (q (q (q (q (q (w 0x1acc31489011256 0x5ec26786b90d5a 0x12f426085ab0e7e 0x137418484ab11de) (w 0x1e9c3ae87b30076 0x1efc2f487b70bd6 0xee00287bb0bc6 0x1ab44e688e313c9)) (q (w 0x1e940c1888b01da 0xff41a583510f52 0x1423587030f72 0x3844db43098f5e) (w 0x2544362430f82fe 0xff418787230922 0x13741c2851d0f72 0x1ecc3d783090f6a))) (q (q (w 0xc2623580050f76 0x10444c7855d0589 0xb1600287b30612 0x142c0e582bd14ed) (w 0x115c1c285930f6a 0x384187866311c6 0x1c8c3d786b90d5a 0x12441d884890996)) (q (w 0x12ac47785ab074a 0x1edc01d846b058a 0x17ac2f487bf0f4e 0x143d9875d0bc6) (w 0x187c345403b8f76 0xc261a3860c858b 0xb842f044158abe 0x160c0fe85e0890b)))) (q (q (q (w 0x1ea228ec5570a56 0x26442bc45ad94ca 0x1c8c07187a48d8b 0x2702370c2e105e2) (w 0x402381c345068e 0x13641d286b508ba 0xe9c230477d9106 0x1c124b1c101112f)) (q (w 0xfd41ff858504c2 0x264635b864892fb 0x2a2a4b1c42312c5 0x168a4cfc525155e) (w 0x23c50149a18852 0x9842c449af8f66 0x26c611c860a8b13 0x1ea24dec98b099d))) (q (q (w 0x270439f8341031a 0x5aa4e1c2a70e06 0x12f433c49d781be 0xff42a889f493b3) (w 0x147c47787b90cf2 0x11ac3d9850f0762 0x108c4fd841093b7 0x280446084d093bb)) (q (w 0xff42ea873f0dba 0x147c29387b90e06 0xf741bf45d588d6 0x108c44b88ee8e07) (w 0x1eda44bc7b3147a 0x122408089e58bca 0x27b601d80050846 0x226c27a84d50a8d))))) (q (q (q (q (w 0x1ed41c284550d46 0x2a4c20783bf14f6 0x27944f8c101011e 0xec235850f0762) (w 0x1d724fcc9ed0f5e 0x4042488723061e 0x100c2964a0188d6 0x1aa41e585f9154e)) (q (w 0x24ac35888bf0996 0x115435188dd118e 0x1ec41fe8a01081e 0xe1429b846b0f56) (w 0x144fc877d0f6a 0x14b64f687af0076 0x404500c491144d 0x11ac22a8459081e))) (q (q (w 0x16cc13f85a0940b 0xfb425582d0942f 0x194250cc46b0996 0x270439185b30322) (w 0x29d413384910f52 0x1c14047855b0496 0xfd41ff85810b0e 0x179c3d385171432)) (q (w 0x237433a88c70d62 0x1ee450286a70d46 0x1df43da83850a5a 0x1ebc01d846b000a) (w 0x2aa28bc9f913da 0x145c4f2452d8d52 0x12244d745178f7e 0x194601d8517000a)))) (q (q (q (w 0x2ac3458371154d 0x37448088e31506 0x3762658a0b0d5a 0x182c2af82a7070d) (w 0xe1406e84ab0cf2 0x1c8c2ed877d0f6a 0x26bc24883b10b56 0x1eac29b86510f5e)) (q (w 0x16bc235858b0ef6 0x37601d8517000a 0xe1e20889dd13b1 0x9b414189f30f49) (w 0x15a44e045ab859a 0x23bc1bf86790666 0x115c3708a010f66 0x16ac2d0840f087a))) (q (q (w 0x1ae4356866311c6 0xe1c3d785af08d6 0xba44e043338f66 0x1c8c2b282670ad3) (w 0x1c1434885810b0e 0xfd41fe83ff0f72 0x1e9c19984cb099a 0x11ac4ed85db0bda)) (q (w 0x1401d85170b5e 0x115a199c0dd0f6e 0x234c47182b913a6 0x1e940c8835d0cd6) (w 0xbc437082e10e46 0xa9c51589c10f52 0x8e42ea85db059a 0x12ac33c860b062a))))))) (q (q (q (q (q (q (w 0x1ebc2d7846b0666 0x1401d8517070e 0x21bc3dc43338f66 0xdfc29e86790ac6) (w 0x143c1d884f511de 0x17b43d385ab0bb6 0x1a8c33188c71136 0x103c21e84550d4e)) (q (w 0x136c1c2859d0b3e 0xe1c3d783330f6a 0x145c2d780dd0f6e 0x1401d87b308d6) (w 0xcce50d84ce81bb 0x270451582e90b59 0xe041c280f48a2f 0x11542098a8881eb))) (q (q (w 0x24044718a91154e 0x282c4fa86ad0aa6 0x1edc3bd87ab0996 0x60c041453d87fa) (w 0x133c316801b0326 0x21cc46086bf09f2 0x22ac36a86dd0352 0x15c29c85530536)) (q (w 0x1eac3d888bf07e2 0x14f4236847107fa 0x19040d44083870a 0x1b5427a829b0b5b) (w 0x1756347890112d2 0x11b42ea80830cf5 0x1ed41c2853d08e2 0x1eac3d8856f133e)))) (q (q (q (w 0x1ebc28787bf0b16 0x1772041c7b712c6 0x165439182130ad2 0x2a7c1df84750a96) (w 0x2a4c4f88101011e 0x1ebc287852b0a52 0x14ec296408f92c6 0x1b7448088e31182)) (q (w 0x17e41c285730daa 0x267c1fe80830f6a 0x258c3d7808f0f72 0x1dec3d587b10a1e) (w 0x1e9c2f287b70b16 0x21ba041c7bf0bce 0x29c43dc83fd143a 0x259c2d183b90a7e))) (q (q (w 0x28ec45283810d76 0x27bc080846108ca 0x18e51e842300c6 0xdc420982c50779) (w 0x2ac22a80570032 0x2404471886f07e2 0xff42658a0b0d5a 0x654038809a8033)) (q (w 0x21b44e0891b008a 0x92c17782f10f52 0x16942d985fd0bc2 0x24ac37b85770bb2) (w 0x133c3df86b30d5e 0xf1c2a98a1b1526 0x1ec41f8853900f6 0x1ea4236847107fa))))) (q (q (q (q (w 0x6423a87230b1a 0x1eac3bd858b01ea 0x179c3d380630f5e 0x20c3df85e50f6e) (w 0x23e002803b01ba 0x23c46386b30665 0x11d4391858d0f52 0x1dec3d583fd0032)) (q (w 0x18c3d780f50b16 0x17943db85e70f4e 0x1406e80830f7e 0x84c47d40198076) (w 0x24044e083ed0ab6 0x132c50586ad0dc2 0x161c2ad86da811f 0x64c3c841018b02))) (q (q (w 0x9841898705023a 0x15242c185970466 0x1ea44e0855b0426 0x11d4391858d05e2) (w 0x16cc08083f5011e 0x643dc85d90bc2 0x1edc03187af01ea 0x1efc2f387a70bca)) (q (w 0x1401d80dd0106 0x100c54587b48033 0x24ac43785390772 0x1edc3d587b1118e) (w 0x1782031c3fd0ade 0x1ea41ae808f859a 0x11d426487230b1a 0x18c33886a31522)))) (q (q (q (w 0x12b42fc85fb0b16 0x28f43d780f50962 0x17943db80190956 0x1406e80830f7e) (w 0xb441f640638076 0xb1654886a3118e 0x1a542c6867514b9 0x11d426485390e46)) (q (w 0x4041fa82c508e2 0x17642f085b3059a 0x4cc07a80630f72 0x12c451e873f0f5e) (w 0x12ac2fd84b5095a 0x1edc3d380830032 0x1ec43df85e50bce 0x1401d858b0f56))) (q (q (w 0x28944e0401981ba 0xc544e182a706ba 0x1ae42a886750c12 0x18e16684cb13ea) (w 0xc544e188c506b9 0x6344de4083859a 0x13042a8873f0ae6 0x1ea4041860b0c12)) (q (w 0x18c23a872305de 0x26641fe88970f5e 0x16bc2ec850f0bba 0x1400c803b01ba) (w 0x20e2b2860880c7 0x1e9a07ac5171386 0x136c2f6859f0b56 0x225c4d787af0f6e)))))) (q (q (q (q (q (w 0x147c2ee86b90cc6 0x3742d785d90a52 0x40600280190076 0x155c304897d0f79) (w 0xdfc2b18678858b 0x167420f88ef05a3 0x40426782c509b6 0x1ee428f852901ea)) (q (w 0x17644cc87b300c6 0x37400c85af0bba 0x1ef2031c0050076 0x12ac33c860b0472) (w 0x16bc4cc85dd00c6 0x1401d80dd0032 0x6626c865c800b 0x87201dc00701f5))) (q (q (w 0x11041bf40638462 0x23bc523837e81bb 0x31e06680c681eb 0x1882066c6e70999) (w 0x5ba07dc24d049e 0xf5c4b6410181da 0xcce2d8859c858b 0xdfa201c41f0b39)) (q (w 0x12c62ab8591130a 0x1342264c2a10511 0x24b228bc5731316 0x2854268452d8852) (w 0xdec2b18a508a77 0x154e17885e08a7b 0x2e40af45698a4e 0x175628885788b57)))) (q (q (q (w 0x1eb22fcc33b02b9 0x16f42ee4005800a 0x18862db860a8bfb 0xdfc316c3e30b01) (w 0x194617685e08c83 0x14d232ec4d90b3d 0x10aa33dc3b10402 0x1a461bf80d50916)) (q (w 0x6aa354c4d91139 0xa62357c02d017e 0x7bc11383d1086e 0x1d7a0f7c1430282) (w 0x12d434642278306 0x1a3616d87d68533 0x1f02359c4d90a9d 0xb6c55c46bb8bce))) (q (q (w 0x49c30f46db8906 0x101c48546e1824a 0x4400787808dcf 0x142a37bc00b0f9a) (w 0x10f42ce4705847e 0x1cfe26c8723888a 0x222a3bdc2a10c15 0x30c250477d91e6)) (q (w 0x10f42514791894a 0x1ec625584cc8f4f 0x1bda3d9c90307dd 0x8d430646f78f9a) (w 0x21ec44647b58466 0x27d435885f30f6f 0x1f1a2f9c5110996 0x136451747b987fa))))) (q (q (q (q (w 0xec41bf47bd94f6 0x136439f86b50f7f 0x1e0445289a08d6b 0x9fc2d9859e90db) (w 0x22ae1198584912f 0x57c0b0823700ed 0xfb41e68572918b 0x1b54363869307f2)) (q (w 0x23bc25143cd90e6 0x1184357846687f3 0x242e1ea840c91f7 0x246e1bf84430945) (w 0x1c0a496c0bd035d 0x1c0e25484a5087e 0x168c2ce82a50511 0x25f61d2839692c7))) (q (q (w 0x168a4c2c46908ca 0xa942d1499f8846 0x168a4d7c4230b3a 0x26f621189af0512) (w 0x79248dc9a31235 0x270e281850d03f6 0x62618d818906bd 0x18e2a780630a8d)) (q (w 0x246a4e9c3b10a15 0x1d2a4ecc4651336 0xdfa4edc31b0982 0x249c42349dd871a) (w 0x1194015897c924f 0xac286497d88d2 0xe3448d49e58052 0x119a48dc46908ca)))) (q (q (q (w 0x107c1fc49ed871a 0x147c28249f186fe 0x27e6294858093e7 0xc2c2a4855f0de5) (w 0x1764458829f09d6 0x182a500c5dd1332 0xc2c17f854f0932 0xbfe2d7859d0b3e)) (q (w 0x22c40e387bf0bb5 0x280417f87bf8512 0x16bc2cf859d018a 0x1534182828885ff) (w 0x181c30483d70542 0xcdc30442a18aba 0xa7c27586f30abe 0x17744cc85d91162))) (q (q (w 0xc1439182fe860b 0x167c2ce80c50542 0x161c2b642a18b5e 0x176c17981bd03fa) (w 0x1b3c1bf889f0762 0xd2c2a4854f09da 0xa843df830b112e 0x1c8c2cf859d018a)) (q (w 0x15241ec854e85ff 0x1fac2f38862860b 0x242436287788f7f 0x2092362c40104a2) (w 0x10044844a018bce 0x24263ef87090ec2 0x1252502c5e7100d 0x8740f0850d0726)))))))) (q (q (q (q (q (q (q (w 0xc2c14481c3035a 0x11741ca4a15818a 0x286600382191386 0x1b1450dc5e70e39) (w 0x1efc4848a051402 0x22c450a811102e6 0x27c01783810546 0x4744f2823d004a)) (q (w 0x6b40f0850d094a 0xc2c14481c3043a 0x286410e834f018a 0xf641f385590a62) (w 0x6fc1ba83e307be 0xc1418582890386 0x176c54e850f018a 0xbfc182830b1162))) (q (q (w 0x167c2ce80c50542 0xff428b42ff8e46 0xff43d984d08a2f 0x1ece07684568d8b) (w 0x24263b181810e15 0x152225ac4b50999 0x3b44d54a158ab6 0x28661a980049357)) (q (w 0x167c2ce80c51162 0x167217fc2ff0bba 0xff41f74a1d8846 0x289630e86529443) (w 0x210c007800b0d11 0x3c0058784944f 0x1db40074a2b8fca 0x28ce3b6800a945f)))) (q (q (q (w 0x28be5198a2f0cd1 0x28ba515c0111455 0x1e22517c76d0022 0x1fec005800f0022) (w 0x33606685d09467 0x143251ac9d10729 0xe143fb4a3b89b2 0x13642824a3d8ffa)) (q (w 0x25864b085c4947f 0x15224d8c9b10c0d 0x170a520c20f0abe 0x101440f45c392c2) (w 0x24041f7496187fe 0x291e2ab85829487 0xf124c2c4271309 0x1822524c4a91346))) (q (q (w 0xe143e34a4d8b5e 0x28c1f0807894ab 0xf8c2b54a578136 0x282e23a8a0a94b7) (w 0x296e3048a5b0c15 0xf7c1d6857b0815 0x29761188a2e8af7 0x297e12c8255145d)) (q (w 0x2852530c8ef0c19 0xdec2064a65841e 0xff42674a6d86ee 0x29de288857494df) (w 0x29e61308267145d 0xfb2540c0450225 0x252a543c45511d6 0x160a527c557149e))))) (q (q (q (q (w 0x15944554a8b8a3e 0x29cc12a875c9157 0x17b43b84a8d8aca 0x103448583dd10d6) (w 0x2a3453083370ec2 0x4e2435c76d0aca 0x12841fc8a9180d2 0x120c3b4872109ae)) (q (w 0x160c287853b08e6 0x11042d287770eda 0x63407a84b90c0e 0x1d8c435840706fe) (w 0xd1c11983410e7a 0xfd45468a61066e 0x23ba435c5650eda 0x17ac3ba4a8d8a52))) (q (q (w 0x2a56477860a9527 0xdfa54bc5570c11 0x4cc2514a998812 0x2a861a2860a953b) (w 0x1ba626c86e905fd 0x2aa61d883a51105 0x764144800d00c5 0x279c51781db83b6)) (q (w 0x13642ce85a30b66 0x2abe29385049557 0x28bc29181db0a09 0x153c3de823113ce) (w 0xe520edc4d914f6 0x7644e8891b9236 0x13643b68a2f043a 0xe9c48d4ab180d6)))) (q (q (q (w 0x2ac40de820f0c92 0xa0414280c1017a 0x13643b68009018a 0x16d448a82888c93) (w 0xdfc20f859d0b72 0x19243348391077e 0xc2c03584d90eda 0xe4c21386688c93)) (q (w 0xe442148668884f 0x19242d1879f1222 0x192626c876d00d6 0x245621483c30cd1) (w 0x157c51781d90eb9 0x16742d18a0f054a 0xddc1c889d1122a 0x136432485490eda))) (q (q (w 0x30405e891a9563 0x285429a491b8012 0xe4c36989ff037a 0x16e42da891b0cd2) (w 0x15241e1841f0b3a 0xc14558837f0f3e 0x192626c876d0c92 0x29f42ce85b903b5)) (q (w 0x13641bd879f0836 0x76c4388a0e83b7 0x13643b68393084e 0x1b4a0edc64914f6) (w 0x107c2ce85b90b6a 0x11dc33b46d386f6 0x2a9c22a868708de 0x15cc36a890111c6)))))) (q (q (q (q (q (w 0x103c04f87010802 0x1dcc29a8a0f0402 0x2a7c1f383df0aba 0x94369837f078e) (w 0x27fc1ca850f13ca 0x1dac3b2876d0ed2 0x1ddc3b383810a6e 0x153c53d82310aa2)) (q (w 0x76a1cac4d90c92 0x153c1ca896700ce 0x1de20edc4d90c92 0x8643ae43958bce) (w 0x1364324854f0803 0x3042ff84a688df 0x10a42ce85a3141e 0x11e623c875a88ef))) (q (q (w 0xe4423784770cd1 0x192453d81db06ee 0x28ba0edc4d90eda 0x29ec2a782310d6e) (w 0x13641d28391122a 0x2972237c1db0b66 0x27fc1828a7b0a4e 0x109c237837f1222)) (q (w 0x16cc2d884d90eda 0xc4555442783b6 0x8c451785270a0a 0xefc0ed84d914f6) (w 0x16c43b6837f060a 0xc626c81db0b66 0xe4445285e70ec1 0x136421385a30062)))) (q (q (q (w 0x9ec17f40318ef2 0x11be26c84278b3e 0x1774031873f1221 0x31414482bf06aa) (w 0x11de26c859d0b3e 0x11bc23b828305fd 0x167c06286690722 0x13643b680310b3a)) (q (w 0x22cc47f403183b6 0x9ec4f08a2f0abe 0x13642d782a10b3e 0xc410a85128507) (w 0x28bc26c81db0506 0x13640ed827b13c2 0x14941a989908723 0x279c182837f074a))) (q (q (w 0x1db42d885b30512 0xc4006800709b2 0xbfc1c881db0506 0xe460ed84d90722) (w 0xc400389150a9d 0xe442d181db0506 0xa0c018840109b2 0x14841bf403183b6)) (q (w 0xdd43de41db8ab2 0xa0e2db81db0a6a 0x9ec2cf879f0b66 0x85453d89c3145e) (w 0x1db4003806b0432 0x220c26c850d03f6 0x78433442158062 0x16742cf821d018a))))) (q (q (q (q (w 0x8721c8c5b3112e 0x31413f866903c2 0xa0a13fc59d0b3e 0x28bc1c8827f0b72) (w 0x7ec3b682310a86 0xc444184d90a1a 0x78448a4283842a 0x16dc50784018eba)) (q (w 0x70c1c8827f0b72 0xc426c850d0eda 0x8561418a7b042a 0x161213fc4ab0c19) (w 0x83c3ae428390d6 0x14340fd8215145e 0x856018888309b2 0x28bc2db84010b39))) (q (q (w 0x220c28681fb0abe 0x8542a4854f0062 0xd4c144439189b2 0x167c3ae81c303be) (w 0x7ec29a83770b8e 0x70c01888830a1a 0x15241c883050ada 0x100a0efc4d9042a)) (q (w 0x77c292837f0b62 0xc1401888830eda 0x100a0efc4d9042a 0x28540ed8a2f0b72) (w 0x14340fd876d03be 0x8542a480311106 0xa043cf41df89b2 0x1db450a81db145e)))) (q (q (q (w 0xc4441850d03f6 0x77c26c82150a92 0xddc2d886a88723 0x283c292837e8803) (w 0x1674517855f0802 0x7ec3b680c50502 0x152401888830a1a 0x77c26c8215060a)) (q (w 0x157c2e341df8722 0x16dc2b64281945e 0xdfc29282810386 0xe440ef859f0f3e) (w 0x7ec10a8549060a 0x136401888830a1a 0xe543b040318eda 0x1664062828e83bf))) (q (q (w 0x11d440c4215854a 0xe9c4f442818e5a 0x11cc402428f88c2 0xe561f380768723) (w 0x5840b3860d00b6 0xc6018877480b7 0x1782200c17513ad 0x1762201c461074e)) (q (w 0x13bc1be84eb092a 0x12ac251446f86f2 0x60c0c9870088ef 0x16e62db8aa0894f) (w 0x1e92324c55d0c19 0xefc2a54677869e 0x1ee43e945598ab2 0x1b4e02f80788d53))))))) (q (q (q (q (w 0x1bda3adc5eb0fa9 0x46a3aec25d04c6 0x16fc55047b9819e 0x21c61fe84d090d7) (w 0x16fc1bf48978fa6 0x182c1ef896e914b 0x24461d586d914c2 0x245636782e90f71)) (q (w 0x246e1ba837b0929 0x19da270c23509c1 0x129c4844677869a 0x1bee2da86fa894f) (w 0x76a379c0110de5 0x122420141db89da 0x242648f8a0e8807 0x2452187c475061d))) (q (q (w 0x1c0454915838e 0x64436d40898112 0x1b6e0bd87568117 0x167a4b7c7e51455) (w 0x294a2e3c79f0b8e 0x2409c4991804e 0x13644fb49d7800e 0xffc38e49e19106)) (q (w 0x13b42c149e5904a 0xe1442a49e789d6 0xe143b349f7904a 0x14144e88534941f) (w 0x294e1fe87669457 0x15242a3806b0439 0x29f6556851a94bb 0x15b2555c2af0bb5)))) (q (q (q (w 0x2192556c549060a 0x1a6a558c8510a22 0x211c005800f0022 0x28d651a850c908f) (w 0xa0a559c4c10c15 0xe143ef42838aca 0x15942e18082956b 0x3c00881b08b87)) (q (w 0x6aa55dc4e90016 0x1f43e34abd8022 0x191632286669587 0x27ba333c5110b9d) (w 0x4cc2524ac58846 0x288e1e18a22958f 0x119423483a512d9 0x136c1c9850a92db))) (q (q (w 0x16ec22185dc9593 0x2b36260873c9597 0x12a2567c0650949 0x103c23b4ad18772) (w 0x2ae1c280aa88ef 0x2b4e16e82e11575 0x2b56033806b12cd 0x44007800b0d55)) (w 0x6ab9076 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,174),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,9187573052624927908041),(24,129208119345182),(29,819738705199775883),(35,954875282531164297),(45,626464157735231702525732356240),(46,1089992070465749194),(49,8670987639222433071242),(65,1139544862318100653),(68,11678122127),(69,544986136809275417),(71,136904768684089),(85,465561775529117575319551556915063255744546),(99,64383048328715367900954771),(102,4464634533977927385120),(110,1103507267192979656),(122,9335174027361922941128),(125,123616834470152191827386402),(128,10551929453568162258958),(172,121508719665298),(196,11806208973588706598929),(210,1342130966025822218),(212,194621209395299),(213,91819019944070),(214,94018043199622),(215,98416089710726),(216,124804368777350),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,16242262243),(232,9335137998014275797193),(233,1324114368224616454),(237,8892398125847945208020),(239,16912957470),(242,819750800968704134),(243,1035927981128999046),(246,7302553858654636807934968194465862),(247,212523165492200682788326650029407069528578917757329434),(262,3394597274164025098262),(266,134704335896755),(270,837765199746654346),(271,1053937981860438154),(275,100059920646177),(276,1950157048700657686),(313,16616688732438838669006218255830958086),(316,11289920815357093109778),(319,139104060145757),(320,117657945448526),(321,1139543208688459806),(324,837769598330101906),(325,1089973376620331187),(326,1089971177462849682),(327,1049465171511795922),(328,1089973376620322962),(332,4612082370932482768925),(333,13577366650333038239821),(336,9335174031210683580598),(352,837771247530205330),(354,1026942225639629000),(356,8892371093253520957623),(360,626472924476876542457211945160),(367,55314591967526261657600136),(383,9187577560622870315190),(384,1062978719843852475),(386,129207784546474),(387,1090003616613032137),(388,1139540462862180509),(391,391857152744218649),(392,1121528814205984976),(399,7084252354570109820987),(406,851266649557827642),(409,1121529913046376658),(441,14794739153262386675778),(451,9335174031210213744855),(452,9335137998015349522633),(453,12027736550504451858438),(456,1116998266677551168),(458,1067447679351627914),(478,1486246156249423882),(486,13245271208861257801798),(493,62871706699349633019265160),(501,1067481768171782315),(508,1139536064144801946),(512,10551785325185745502233),(513,1121514518809747640),(520,1121521666105204940),(522,1139539913106366621),(523,1522279351851835410),(531,9187577560622870315189),(561,534854176828936409132123234440),(567,136904567341208),(571,10335526995),(572,4464634531228745654297),(578,1121523865061089449),(595,12886081569),(600,9335137998015148269772),(602,1585335794216992797),(603,307039356319737415769300418588),(610,1139536064882999453),(612,851282596369686674),(617,96723400612527874823880736),(619,118211795427475),(621,15705358563),(622,16242229475),(623,136355885326525),(624,130307833077937),(635,125359158263965),(643,8560329705973257461929),(649,129207784259723),(650,1121530463808970968),(651,4169450606598625550368),(652,3394561215127013769238),(653,13282196222757367775272),(654,9335174030111171870889),(662,133605428011155),(664,1080992019110232232),(665,74962293209726508034818248),(666,1117024664621220008),(668,55497419007051623021921723318199173186),(669,4464634540574997348384),(670,9335169527061703000269),(681,1121523865060974745),(682,2515288693821595292415957181939756),(684,132506923409578),(692,1121523315305160857),(693,1080994218401956012),(694,1135039063399170220),(701,15906709713),(703,396360199998488593),(708,8892393620597372199057),(710,1121523865061171353),(711,1040450275608019079),(712,1139543212648243401),(724,13872496542212319518776),(725,66498705325465972417650828),(726,282282369181081207639739269186),(732,1139544311152943261),(736,1135043461982863572),(737,76473708765689468830515373),(738,1117027414004367540),(739,9298276039463032750258),(746,13577348635934461657136),(759,1783493629810917434),(761,37783396483986388337492048),(764,58337349238422802915295372),(766,1139547609419415733),(777,14351864145614343323654),(778,1135028616293875868),(779,14647012050793696149510),(780,14315123789751604543522),(781,2312442300355490579888528234397714),(782,14942159955973048975366),(783,15089733908562725388294),(784,1139544311153000629),(785,3449143),(786,34155991687204313848217632),(787,3514655),(788,3547423),(789,3350793),(790,1085495068377874637),(792,3547417),(794,3416349),(795,3383583),(799,963869287847886934),(800,72846340947973834312122568),(801,14499591230488700059682),(802,11695686131284848214050),(803,3187015),(804,1139539913106628796),(805,120956615057555),(806,3252579),(808,1121523865061171369),(810,9187564044325960188108),(811,11326598117525976858630),(812,3350835),(813,71032730754029767500349595),(814,1099011915513651378),(817,3547447),(818,3383611),(819,13872496542763753201720),(820,80273610948638),(826,3547457),(827,1581110),(828,1139547611231781084),(829,1117024664621359281),(830,3318099),(831,14942313105852063088706),(832,15052993570294320398402),(833,1035908187906162790),(834,3187019),(836,1089951383434608754),(838,9150404751430072582169),(840,4908907690333666459953158031581330),(841,3514703),(843,3187027),(845,1116972981198831736),(847,10551929453568162258970),(848,13208413754460270772294),(850,3514711),(852,131953609809974),(853,1053941280395296874),(855,116009685147786),(857,1094503917571096746),(858,73450914551760238665187532),(859,1121523315976634537),(861,102266796220470),(862,391851652568793113),(864,2941281),(865,1616854393935183942),(866,4169360520861242884110),(871,1121521666105114777),(872,86446313061697219199238175),(873,918845935957803149),(876,125359158403281),(877,1134992876326101023),(880,123615100291544634567647238),(881,1544791853705740358),(883,1139543210634641553),(884,9187577560622870356153),(888,299616552525258930575983132742),(889,1026919683100868776),(890,11806208973589243494429),(891,819754099772031030),(892,1085489020191482032),(893,139104530301141),(897,1026935627563204762),(898,1044962120431968431),(913,133605831155925),(927,1094503917571219669),(941,133053121257526),(942,7121262966551994310710),(957,1139544860908757171),(958,1544783056068943903),(960,819735405792378934),(962,837749804301860922),(964,864771402066083904),(965,80273610948686),(967,14315123807345938333762),(968,14765605011),(970,1950089428668399638),(973,133605831188693),(975,133605831123122),(977,1135006073687965820),(979,120960843423898),(984,193528878268448),(985,12617969311018801094687),(986,139102986313901),(987,15532703509397612847192),(988,65288783476248604570755208),(990,76171292834334579537576138),(991,138554572750960),(1059,1116991675178483832),(1077,1139531666299461789),(1078,73450582312183234219262006),(1079,1504264403250921542),(1080,1585329197147611168),(1081,3383655),(1082,2629919),(1083,1445673074652561430),(1084,1117024659184681049),(1085,3449209),(1086,3088705),(1087,3088753),(1088,1117012018828288152),(1089,1094503917638443206),(1090,1026940026482163865),(1091,36574175471417936736157721),(1092,4464634531778367258656),(1093,1585315452715278367),(1094,13872496542763753201752),(1095,2892063),(1096,1589788262728384526),(1097,76473229087281614337671356),(1098,115462748348618),(1099,106394327382946263954014240),(1100,131951059673118),(1101,3481959),(1102,74962256293719262832951494),(1103,1026940026280878283),(1104,3023183),(1105,8412683683694915035271),(1106,9335156008563756302517),(1107,11437526296992653131814),(1108,118211527385238),(1109,1139543210836074669),(1110,8892375605098747134086),(1111,1288059732078305294),(1112,837771247731761298),(1113,139104596893867),(1114,1139543212648366288),(1115,1121523864993988761),(1116,1139547611231568050),(1117,19647258394216945615552526),(1118,1121530463808848073),(1119,12322934004626561294410),(1120,3514721),(1121,2892097),(1122,544755278406032920444406988938),(1123,3481935),(1124,86322065752122),(1125,1134987379708313724),(1126,133605160050886),(1127,11806479192865622130720),(1128,1139536612692541596),(1129,3383607),(1130,36574286084320138514333728),(1131,19647258430258388293386262),(1132,1292563883072208918),(1133,16980418780),(1134,3449175),(1135,2810143),(1136,26599578080272879938953242),(1137,3383639),(1138,3088727),(1139,2547999),(1140,963870386218524806),(1141,2810191),(1142,9150548936445525671993),(1143,139103523545288),(1144,1117010367546597430),(1145,2892119),(1146,16980418748),(1147,1139547611231617208),(1148,16309330098),(1149,972895730300936330),(1150,1139547611231699122),(1151,1094504467595583658),(1152,3383631),(1153,2892111),(1154,1139547611231748312),(1155,2744607),(1156,9298276039463033012434),(1157,114912589840528),(1158,1085494517078286505),(1159,24181431311140196295327758),(1160,1139536064614637756),(1161,1044962120432017583),(1162,75263159357832243644145800),(1163,1134992872366907451),(1164,8929061886975671803965),(1165,119311374590104),(1166,1765467131706925062),(1167,16309330130),(1168,23879015370781403396653070),(1169,132505111175335),(1170,74962293209726508034556072),(1171,15369437304),(1172,132505715417264),(1173,3481969),(1174,98416425255046),(1175,129206173802669),(1176,65289669010057027776749704),(1177,2028448957264014187361744988487686),(1178,2028404384168011861222355525255174),(1179,1693481561117065272),(1180,1693419988129865753),(1181,1116976274834137143),(1182,1103510566331916492),(1183,1139547610493149365),(1184,129207784136843),(1185,1085497266260017296),(1186,129207784038539),(1187,13872496541113814548536),(1188,1139543212648317098),(1189,1139544862318485724),(1190,864757652734271518),(1191,1139536064144818376),(1192,139103993348301),(1193,139102986403957),(1194,120960373448851),(1195,139104060407989),(1196,1103514963975757970),(1197,58336906516558436010918024),(1198,62870599741574576577020040),(1199,1085497268072218825),(1200,16106790929),(1201,8966135548799832473746),(1202,9150449786876590481433),(1203,133605092835482),(1204,3449191),(1205,118211594215559),(1206,8412710711340798935190),(1207,837768498281513018),(1208,128657626120396),(1209,7084401006900703273116),(1210,7084401006900636123292),(1211,13872496542762007986201),(1212,7084382990303103352984),(1213,75264635363109006095352008),(1214,1035946125889290383),(1215,1896046233139953686),(1216,9335151511563212128460),(1217,136905573728361),(1218,8966153565944704819334),(1219,120960843423946),(1220,1585329197147226129),(1221,3023201),(1222,133605160050838),(1223,139103993176218),(1224,118211594018951),(1225,133605831123098),(1226,1585317652208025625),(1227,1121530462063894697),(1228,136905573990569),(1229,118211594494102),(1230,26599578134303431016529942),(1231,133605831139506),(1232,133605830836371),(1233,14094540954),(1234,10551929440923711389721),(1235,127007620407462),(1236,1099011915513651410),(1237,26296202859679909463449614),(1238,1445722007819452472),(1239,133605831139509),(1240,139104597278893),(1241,1121528813870252208),(1242,188572150399008),(1243,3247018814125625311254),(1244,157785824821280),(1245,3246987262537337356302),(1246,8966135551548611543186),(1247,10551803340134145040406),(1248,98967724851368),(1249,8523413684433464967302),(1250,1589814654229102662),(1251,3246987288378746650656),(1252,10551893412126692425745),(1253,1292563883072307222),(1254,3246987262537337356310),(1255,1657386792527921231),(1256,127008761258150),(1257,1040450824424702118),(1258,1585315452648235040),(1259,102265051635847),(1260,1026938926634582166),(1261,76472712515323478541836347),(1262,8523422700980582056135),(1263,1589832798117363792),(1264,8966176093294126874824),(1265,34155069322960886986653713),(1266,138548129792081),(1267,16175112368),(1268,1035946675981140168),(1269,26599578134303431016529945),(1270,1040450275608436886),(1271,118761685926023),(1272,9335147001364501561498),(1273,1121528813870399654),(1274,4169450606598894059600),(1275,1135033558256771143),(1276,1121528814205796553),(1277,15906521293),(1278,1121529913046130869),(1279,1044962122311319752),(1280,16912072763),(1281,9335174031210750705864),(1282,138551350526011),(1283,1121529911972389045),(1284,1612413468148555846),(1285,3394592766715301666838),(1286,129207381934285),(1287,56630687883294),(1288,9335110972567885291720),(1289,4103505916690493054526937070523963172245274690),(1290,1085496717980573866),(1291,1121529911972421813),(1292,187),(1293,138548129259536),(1294,134156727894231),(1295,27808245686013319186735121),(1296,1504264403250921486),(1297,129206710657163),(1298,11031450212346624032774),(1299,8929034874177625145458),(1300,11437373169657520209951),(1301,9150666051479267508390),(1302,1139531666299707580),(1303,98967590600734),(1304,118761685827607),(1305,864790096045736000),(1306,1040455773099180166),(1307,7626978369070845925781767211909152),(1308,849303339624973870246088081440),(1309,1094503917571063974),(1310,8486466149785069477952),(1311,1094503917638443174),(1312,1139539913509036205),(1313,1860030631871332366),(1314,14765604891),(1315,1139543212648366256),(1316,128656954572938),(1317,14764630091),(1318,1139547611231781052),(1319,1139543212648267957),(1320,9335169527061367455956),(1321,7583965214),(1322,819711762869313590),(1323,435806883542358030672054009992),(1324,827042477460455760500823244872),(1325,9335151511563211866284),(1326,8707921672960638042284),(1327,1085466478122491934),(1328,1139540463399272636),(1329,9335169527061367455961),(1330,1085496717980590253),(1331,1441187618913452057),(1332,1085494518957547718),(1333,8966203116541158547657),(1334,14295900304),(1335,1585329197416046624),(1336,132506990485703),(1337,132506990485680),(1338,1085495067505336465),(1339,13577348635934797389872),(1340,1085466478122246174),(1341,1094504467595583690),(1342,2434149150677748454006948261855266),(1343,1139544311555596466),(1344,65289410570967669760229521),(1345,8296332496021207130562548075782162),(1346,103375628089503363965288518),(1347,26599578134329822517215302),(1348,6775144348107096136484854834585618),(1349,1121528814205984944),(1350,9335174030111037751517),(1351,129207381500043),(1352,914332989407846546),(1353,16240828446),(1354,1139544861445783740),(1355,1139544862318485692),(1356,8892357580805304320145),(1357,1094503917638443079),(1358,120960373448861),(1359,132506923581645),(1360,1139544860908757149),(1361,968389381894381703),(1362,1040449725516685447),(1363,100957481266335730660638790),(1364,1094503917571219657),(1365,1121523863249158325),(1366,9298240006267967209642),(1367,1121523315976249510),(1368,9150675058121249792105),(1369,139104597016733),(1370,837726161378795578),(1371,176477790994464),(1372,3394597262067920994336),(1373,124806650757288),(1374,68915413320611904489603206),(1375,851282595832750218),(1376,1094492920508293259),(1377,819684821075894287),(1378,133605160050823),(1379,120959836577949),(1380,8634121186418619629703),(1381,1139547609755197624),(1382,139103052218396),(1383,120956614992011),(1384,14094123083),(1385,1121521114201645228),(1386,133605092581515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5e008800b0359 0x44007800b0f15 0x18042c1478b9036 0x24442c34ad98bb6) (w 0x9942958adb8bc2 0x249c56d4add8382 0x158c5304adb8b92 0xdfa56fc5bb06fe)) (q (w 0x182430585631596 0x249c56d852915be 0x15f42ed4acb8b92 0x1aaa2becacb0c12) (w 0x289c0d689490bd2 0x2aec008800f0016 0x15f427785af0b7a 0x15f6565825f15ba))) (q (q (w 0x25ba4e0c34f1381 0x289c1978acb8bd6 0x4455d86f311fa 0xcf41a085c9124e) (w 0x16bc2ed4adb8afa 0x9942958ad895bb 0x25ba132c57d15b6 0x159435585ed0696)) (q (w 0x99417682e70aae 0x2b6619786088afb 0x99417682e71381 0x17ac2f487e89383) (w 0x3b406f872e95b7 0x18242eb858295bf 0x27041a0825f04ca 0x61c37e42658afa)))) (q (q (q (w 0x3843f0418b8316 0x1f222bec7270ec2 0x175e56f872501c2 0x1a0a009c00f0025) (w 0x20dc00780110016 0x20de0088a268d07 0x23324e0c42313b1 0x23321d3c3a70762)) (q (w 0xa3a4ecc3a30756 0xb143cd88cd09fa 0x268c4b383a706fe 0xaea513c4230946) (w 0x48c2004ae181da 0x2b8e12b84a68803 0x2b9616a817d06b9 0x12e1d780950095))) (q (q (w 0x25627784eb0bb1 0x2b9e17482f10f15 0x2062574c38507e1 0xff440c4aeb939e) (w 0x1da2577c57715db 0x19d45334af18306 0x2bd616d8a6695e7 0x275257bca13099d)) (q (w 0xf4c2aa49d588fe 0x2be609386128aab 0x206257dc51f0bb5 0x179c3f04afd8a2e) (w 0x2abe0ec8aae95ff 0x11ac57e4b0189b2 0x177257ec5dd0a1e 0x184a581c5b305ce))))) (q (q (q (q (w 0x82c1244b0581d2 0x13da105c07b0396 0xd1c31f4b07808a 0x16dc5594b09868a) (w 0x2b74295882e9617 0xd7c16688ed04a2 0x291a586c7f706ba 0xf4c25b45238a46)) (q (w 0x26242bb843508fe 0x23042028833099e 0x19cc4178add1256 0x96410081fd0ce2) (w 0x202c18a8b0906be 0x92c09d8835104e 0x964585863e9313 0x154413f4b0b84aa))) (q (q (w 0x24ac4608577099e 0x1b3a13fc6710ce6 0x1774526860b07c6 0xd8416688ed0b5e) (w 0x2c2c417840504fe 0x20d4414824b1312 0x24da587c7f715fe 0x20cc47689378b4a)) (q (w 0x2c4633c86070b06 0x155c589c5ed1059 0xbc07e4b158c1a 0x46408d80cb0a16) (w 0x2354288846b1056 0x172c44540fd8b9e 0x230407e84050af2 0x19c4339887b1256)))) (q (q (q (w 0x20cc4768b0d0cde 0x7fc4178add0e22 0x8040fe825703ea 0x1fdc18a8b0904b2) (w 0x20d207ec24b0ed2 0x15da0facaff1616 0x19c4388892b080a 0x23b431f836104ae)) (q (w 0x16bc2db8551046a 0x1fdc125860b0c1a 0x3f40fa882f0982 0x20aa07ecaff106a) (w 0x2bb42b985110cba 0x19c42f6892b105a 0x1fdc41988ed06ba 0x76426c89d083eb))) (q (q (w 0x24ac57541ff9056 0x7fc28885cf0dd6 0x1544414855d06fe 0x181453988ee83ff) (w 0x2bb457b882a8b97 0x20b449588c111fe 0x11fc23d86710ce6 0x23541ae822d0bda)) (q (w 0x180441988ed0692 0x202c2d285af0b6e 0xc6c57f8835104e 0x19763fb87e10e96) (w 0x20b40ff855f0c7d 0x16dc41988ed0bda 0x18342d285af0b6a 0x262438841ff8c16)))))) (q (q (q (q (q (w 0x1bae41a8b0904ae 0x16942d789391065 0x1bbc17b87949313 0x16942d788331272) (w 0x5aa3cac72f0f92 0x25fa49cc63705f6 0x5ac4bfc63b05ee 0x100443a8a6695d7)) (q (w 0x1c42200c31b05aa 0x3f607e8195161e 0x442388c53f1625 0x5240a6804903ee) (w 0x129420f837f0492 0x17b4416855d0a82 0x5ac0b680d900f6 0x19ac31b8711148a))) (q (q (w 0x2c2418a882906ba 0x299e2d0859f0c0e 0x76428284d91625 0x20bc28785111056) (w 0x19bc43d8b110b9e 0x16bc300883306ba 0x1da43fb8a670b4a 0x136a415cb09062a)) (q (w 0x19e429386cf0aba 0x16bc47e8add0bba 0x20a441582cd11da 0x20ba415c4c11612) (w 0x13040ffc1ff162a 0x20d43f080fd1056 0x188431f40fd95fe 0x1c4430346219612)))) (q (q (q (w 0x5ac52289890b3e 0x19ac337863710f6 0x1e563ca860a8e23 0x175c3888ae5062a) (w 0x20d43e4872f05aa 0x13043f08aff0ed2 0x2bfc41a87f701fa 0x293c577882e81fb)) (q (w 0x154449585ed105a 0xd241af89570ce2 0xc6c57f883503fe 0x1ed43f0874b0fee) (w 0x3f457f88350496 0x1ed64a58b128e23 0x20bc0fa8afd15b9 0x8e41a482a70f6a))) (q (q (w 0xc6c0ff86070aa2 0x2bfc41a874b0fee 0x21f458841f58fc2 0x1804476882f06ba) (w 0x7fc0fa85af0cba 0x20d43a587f70636 0x3f438887e115fe 0x10dc1e8893283eb)) (q (w 0x133407280e9009e 0x5b40a18141099e 0x18dc31a88c1137e 0x48c335866d0ce6) (w 0x23b424885dc809f 0xe64027835d059a 0x20a4413880b11de 0xc6c3b487c90f1a))))) (q (q (q (q (w 0x13a0a0c4ab0fee 0xe843c688271016 0xd74337887b0b9e 0x16bc41988ed11aa) (w 0x7d425581410b4a 0x1da457f88350f92 0x1f8407e874b0636 0x1004397404f8fee)) (q (w 0x1f8407e874b009e 0x13e3b487f70f92 0x1f8407ec5eb1061 0x7d60e582b68283) (w 0x7fa1e8c04f0281 0x3f43fb88350dd6 0x4fc21d80c883ff 0x6940d982230286))) (q (q (w 0x184c30e862f0ca6 0x5b407280e900aa 0x48c17e85ed137e 0x199431a81ff0e96) (w 0xd7c335866d0c6e 0x1fdc3e4878d1016 0x9b412580ff0ed2 0x6fc296828880ab)) (q (w 0x17b441684150c42 0x50457f88350fc2 0x82c17e40c987a2 0x234c332816d114e) (w 0x23b41ae866b0c6e 0x48c3fb87c91066 0x182c11c897481ff 0x3f407f85af0cf2)))) (q (q (q (w 0x1da441a80c90e96 0x2bfc1e8805504da 0x6541ca40558fc2 0xa940b081650c22) (w 0x3406080b70386 0xe52064c2910516 0x5840b281950476 0x258c00680c1016e)) (q (w 0x182c3068597042a 0xc5418d874b0192 0x20d43f083d100aa 0x20c202ac7f715fe) (w 0x1f841368275009e 0xb5446b404f8f92 0x1da439787c90bae 0x175c3ca88348193))) (q (q (w 0x1f2439782d50ed2 0x1543fb80c9062a 0x1563f08aff009e 0x3f2064c1e10491) (w 0x289202ac7e100aa 0x26fc0d280e501d2 0x50c2f6822300a2 0x18dc332863505fa)) (q (w 0x146091866b0cda 0x16bc2ee84bd0d9d 0xb3447680fd1052 0x1d2c02887f706ba) (w 0x1f243c6880b0982 0x1fdc4ed84ab0ed2 0x1d2c18d88d680a3 0x1cbc2eb82d50982))))))) (q (q (q (q (q (q (w 0x1f84027805500a2 0x1fdc57f88350f92 0x1fdc3b481830ed2 0x1462d2894a809f) (w 0x13a02ac5af0c15 0xf8c1bf404f869e 0x2be207fc5851252 0x3945824125824a)) (q (w 0x13e02787ae827f 0x257a0a1c4d90541 0x31414441b3934e 0x82e2ab858483ff) (w 0x3fa111c5d70ed1 0x4fc30c40ff8886 0x1674214828884eb 0x8ac11a854a8517))) (q (q (w 0x161c2b38654872b 0x101c54c43d18b0a 0x1eba203c3d10803 0x182221bc04f06aa) (w 0x3d22b3c2ab054e 0xec42ee4621953e 0x136413d8a7e8c5f 0x1956204895e84f7)) (q (w 0x1f8227cc1cb09f1 0x161a32ec82d0bda 0x1782336c5210812 0x1bae17185250922) (w 0x1d02142c2851341 0x195c13c471185ae 0x1cbe03e88228caf 0x45a3a5c3810a15)))) (q (q (q (w 0x18cc09440b7816e 0xdb422d41298c2e 0x2b432b436d86d2 0x272c34f4633834e) (w 0x1914195465781da 0x17942f188588657 0x1fc04081288c8b 0x1e5647187b28f1b)) (q (w 0xbfe2cc859b05fd 0xe0c23883fb136d 0x1c3c1fe87168707 0x149c285459b92c2) (w 0x1ed62f287d88e2f 0x176c22183b10929 0x99c2c347c98bba 0x24ec3468724904f))) (q (q (w 0x24ec4b287288d1b 0x175c07187209053 0x84c50a482b889e 0x20b60078ad68427) (w 0x20ce2de82e90bb9 0x1bca41ac2f1022d 0x210a476c26104ce 0x17a4410491f923e)) (q (w 0x210c41b493b903a 0x87e2a1821e906f 0x273a4afc3c30a95 0x1a024b0ca6f1316) (w 0x1732257c4b3095e 0x1782273c4e709c6 0x17d446a49658a3e 0x10c04d45f58bf6))))) (q (q (q (q (w 0x2c00880128bf7 0x25d615286f28027 0x57a4c4c5eb1041 0x293225dc4bb01a2) (w 0x24824c5c55f068e 0x11324d0c36906d6 0x1b404e49cb88d6 0x2856021811093b7)) (q (w 0x1bfa512ca6f0fa5 0x1772522c18d0326 0x2aa533c2e90b66 0x174a54cc90111c6) (w 0x1d5256bc2d708e6 0xb5c41147118e22 0xd144b74aed8f8e 0x6343a44aef868e))) (q (q (w 0x2bde17a81188e93 0x1d1257cc5b30bb5 0x17ac3ed4afd82f6 0x2c162f387da95ff) (w 0x1aaa584c22b1059 0x2162355c96f0bda 0x216656d87ed0bda 0x217256dc3410b85)) (q (w 0x17b440e45e98bd2 0x199c3f7481d8fbe 0x1aaa333c7e70fd6 0x216a19ec341067a) (w 0x1d8242dc7ef0bda 0x1fa2585c7710bda 0x17943f847e98bce 0x1b6c3bc4b0d8bda)))) (q (q (q (w 0x1f042f687d08db7 0x1dc42f28778961f 0x25bc2f387a29623 0x17ac2f388669627) (w 0x1fc42f187ec962b 0x6444004b17962a 0x5fc3944b198e6a 0x6443904b1b8306)) (q (w 0xe144274b1d8306 0x2c8624187ee963f 0x4a591c2dd0bf9 0x63c37f40138e26) (w 0x29ea0c5c18b0e3e 0x1c9a37fc6b30462 0x63c39047139642 0x5fc37e418f8302))) (q (q (w 0xd9a0c7c18f0e02 0x20da380c19904ba 0x2c343f4471f8676 0x2c8637988fc8fd3) (w 0x23dc391852f0929 0x17b43f5472395ba 0x70c56d485790ae 0x2c962ab8a5c95b7)) (q (w 0x17a632285e910cd 0x191658687e910b9 0x1fa63f385ed1099 0x11a2380c33f0e01) (w 0xdec24b45018a02 0x1ab41ff8a42892f 0x3c0058abc909b 0x6660cc816090bb)))))) (q (q (q (q (q (w 0x1e8a521ca530ee5 0x11d43f04a538bc6 0x7c0254abd8e4e 0x289e2758a268097) (w 0x2bba415c2b51055 0xcbc19e4aef8672 0xcf61328ada865f 0x29f2492c9e71249)) (q (w 0x70c2e144e389c6 0x139627285548b87 0xf42139c1a704e5 0x71420343d1838a) (w 0x3fe4f380fe880f 0xa62203c261080d 0xffc1f74299831a 0x29f6118882c8aab))) (q (q (w 0x23bc305853d1149 0x283c3b748a5838e 0x2ad655a87e6941f 0x1c6456dc5eb0e11) (w 0x1cdc2f58726964f 0x1ccc2f687269653 0x5d60ba89be8e67 0x1f9a595c33b06cd)) (q (w 0xdb44054b2d8a06 0x29dc43f888c965f 0x29de05f8a4890ff 0x1eda3f0c4730fc1) (w 0x108c25047b788e6 0x18fc23988469663 0x2a4e5498760908f 0x2cce4b785eb106d)))) (q (q (q (w 0x217c59ac5eb0fd5 0x21942f587ee966f 0x11cc07e87e09673 0x1f843f740fd9672) (w 0x2cee1fe87de8fc3 0x2ab259ec26306cd 0x2c743b14aad835a 0x55404f4b1b9636)) (q (w 0x64439341558146 0xd540024b1d8fb6 0x28f651e87f4967f 0x1fd25a0c18303bd) (w 0x12ac1064b4387fa 0x83625484a5081e 0x1f7a5a2c5eb1005 0x17b43ff49899312))) (q (q (w 0x2d260ca8110968f 0x2bf43b14b4b8196 0x144e10c851295fb 0x1f7a5a6c41b0b41) (w 0x60c39e4b4f8bd6 0x2bf657e8b51831a 0x128a5a9c1830cd1 0x2d4c3c44b558982)) (q (w 0x3de07b89c096a7 0x2725abc043013d 0x8b42e14b5980f6 0x171a5adcb251292) (w 0x6b40dd81af1292 0x8b459245c78362 0x2d5c39b4b5d9292 0xa943bd4b578e32))))) (q (q (q (q (w 0x27dc2f38ab48ef7 0x1ab4471845513ef 0x30406185a2956b 0x2d8622189e896bf) (w 0x64e0c981910df9 0x1fea37ecb450fb5 0x2d323b6c76d0306 0xf042504b458b6a)) (q (w 0x13ac2768580969b 0xf0409b84a496c7 0x2556212895496cb 0x88a5a6cb4d12e1) (w 0x8c0f242239056 0x142c1db8923047e 0x2ab2415c5210b0e 0x2332556c1b10372))) (q (q (w 0x25e42cf4b6793ba 0x11824bcc5dd1332 0x6143a14b698746 0x20a43e141858e4e) (w 0xac01384669053 0x1ffe0c187fe88cf 0x37c43b47718ee2 0x2134267487795ca)) (q (w 0x2dae2d98514909b 0xe5437cc3dd0df1 0x14ac24243d787ae 0xb0605e82c096db) (w 0x228a4bdc09512f5 0xf742c048a3871e 0x258c05e85a296df 0x23640b54b7188ca)))) (q (q (q (w 0x32c077811291b3 0x2dd62ab8a7296e7 0x1ba25bbc1bf0691 0x22c43dc4b798b5e) (w 0x1d243fa4b7b8512 0x2c661fe8b188e93 0x25ba50fc3ff143d 0x1c5a133c26104ce)) (q (w 0x784286471783b2 0x60450f4b7d8726 0x10fe21f8b60943f 0x29825b0c10902b9) (w 0x2aec5904b7f8aae 0x1ec0e582489643 0xd840b782bb0496 0x2e0633a86290cc6))) (q (q (w 0xb42328c52b0ca1 0x88c3af42d191b6 0x1b8c22a42238bae 0x1b8e15f88b08baf) (w 0xb4212fc25f07a1 0x116a1e8c5af117a 0x7c1db4b8391be 0x26ac3b3401f8056)) (q (w 0x5ba4d5c8190f8e 0xd3c0024b8580fa 0x1f412888ba970f 0x11f424086809713) (w 0x120615582f288fb 0x5b25c5c8c309a1 0x626091818910ea 0x17825c6c3d906fd)))))))) (q (q (q (q (q (q (q (w 0xff44104b8f876a 0x177429480dc9723 0xd4410a40dd8bc2 0x288210ac5dd0596) (w 0x13140b342cb920e 0x9fe13f83609727 0x1dd25cac12302d9 0x96c38c4b978306)) (q (w 0x10ec05489329733 0xc4411a89b28877 0x7ce0f984e29267 0x36c08180a902d5) (w 0x128c25d842a8153 0x256c41b44bb8982 0x138e19f833b029e 0x26c3808263106d))) (q (q (w 0x41e0838109019e 0x46c084c2e5106d 0x59c36c825d04c6 0x210c083809d0136) (w 0x142c43f885092b7 0x11142e08a630aa2 0x4cc14882b30b4a 0x46c432846b0cf6)) (q (w 0x217c41b82e5122a 0x138c125826904c6 0x52c0a8807300e2 0xbac08441518ea6) (w 0x1c40a883670213 0x8401784e312b6 0x1a2401380f1005a 0x1cdc40180bb0262)))) (q (q (q (w 0x124a0a8c7530e32 0x46c36783ab0f4e 0x210c01080f30146 0xb96325868884d3) (w 0xd9c0ab815b04d2 0x1c4084807300da 0x2f41a5829084d3 0x110c26085c10566)) (q (w 0x24543dc834d0332 0x26441b80cf0676 0x1cc084826904c6 0x17ea0ccc75300e2) (w 0xcfc19d883704c6 0x1d4c0cc810702ba 0x57c36c811a820f 0x56456786888333))) (q (q (w 0x210c05281990166 0x56c17240b3804e 0x20dc02180b300b2 0x42401383670676) (w 0x20dc06785f8804f 0x9e013809104c6 0x1c419f8b610e01 0x1d4c0a88107004e)) (q (w 0x6040bd87370e32 0x200c0b9877502fe 0x12ec58b4027972e 0xf741a5837f1152) (w 0x112408580cb014a 0xcfc380816302ba 0x166421825d00e2 0x2941d5889f0e05))))) (q (q (q (q (w 0x20dc13180430232 0x42442180d1019e 0x10c38f409180b2 0x424048811102ba) (w 0x2cf441b409180b2 0x2ce08480cf02ae 0x10c04c8b2b106d 0x42404880b30222)) (q (w 0x5ec38c875300b2 0x200c0b987750302 0x44202cc027172e 0x53c0a583670132) (w 0x1a2404387ba8123 0x42c065809b00c2 0x44c36c80a48167 0x210c0b38b07020f))) (q (q (w 0x1c419f87010166 0x285441b40b384ba 0x52e084833b029a 0x33c0888b0702cd) (w 0x52c1b38263106e 0x1d4c05981090122 0x210c0c0817b0e32 0x9c5cb880302e6)) (q (w 0x1dd2013c77500b2 0x9e013873702fe 0x152a02cca9d162d 0x11a441840b387be) (w 0x42606c8027134a 0xcc45f81e110a1 0x1cdc44280371062 0xe0431489010212)))) (q (q (q (w 0x271c35c86ad01b2 0x1ec00284d1139a 0x278c38c86c507fa 0x1dd44a5885f1042) (w 0xee408e88590d12 0x253c5aa8a9d025a 0xddc23580271086 0x10f402c844506f6)) (q (w 0x426558851680b3 0x52e42180b90d21 0x219457a83fd1715 0x210c44284110e6e) (w 0x1b443d9415188d6 0x238c42889130faa 0x1ae435683850c52 0xff400284d1138e))) (q (q (w 0x12c41d283b110be 0x21641df882106fe 0xee423580271086 0x8bc10f860c82af) (w 0x2e4189816506a6 0x2a74099842b018a 0x1dd402c81570672 0xd4c3dd41579062)) (q (w 0x55e0ab8159962e 0x25da0adc62902dd 0x18dc43d866b09a6 0x4220ccc2db0c76) (w 0x14344885f16fa 0x128c21284b10a7e 0x5ac08e8821078a 0xf642a8846b004e)))))) (q (q (q (q (q (w 0x19ac51b41099086 0x87e31d863710f6 0x8be3ea83550f75 0xb6c10f810901be) (w 0x21943ba846b004e 0x298c1ec88850e6e 0x10ea084c1571086 0x40c082801700a6)) (q (w 0x18a431888af02d6 0x222406686ef079e 0x169416c80df0ba2 0xd0c1a6860b0faa) (w 0xe6439b81091006 0x298c1ec837f110a 0x204c420884310ca 0x16423580270f32))) (q (q (w 0x2162084c1570eea 0xf643068339077e 0x55c42181090822 0x2b1c58b410982b2) (w 0x5660848ac682af 0x222210fc34f0f75 0x5441fe831512a6 0x1cdc43282db1042)) (q (w 0x12c4442841110be 0x22020a8c46b1086 0x1c5c10282070222 0x5340a7883707d2) (w 0x142c32483450292 0x15744a884dd03c2 0x200c20a87bb02a2 0x117c22e8689043e)))) (q (q (q (w 0x12843c8805d094a 0x4240ab815910b2 0x52a02cc02700b2 0x1ac0b283130546) (w 0x2a74563843d00be 0x2164097833916ca 0x16602c8a8f0bd2 0xff4268890307e1)) (q (w 0x54647583f28297 0xfba0abc13514ed 0xffc42641599142 0xa465c1817084d3) (w 0x292159c2330b95 0x116a172c233046e 0x231c35283ed1496 0x1a7a19dc65f0cc2))) (q (q (w 0xee408e83ed120e 0x20b219fc4a10946 0x20a21e2c2f105d2 0x35c08943d98d1a) (w 0xee408e890e8877 0xfca224c4a107f2 0x2374463845b1496 0x404076863b0c7a)) (q (w 0x12ee2ab862088bf 0x722184c5650611 0x14ac48286b70a3a 0x2a2c12a87ac8393) (w 0x16f40e4878b0aca 0x108422641c98a2a 0x181a156c2ad0376 0x206c269c5d9151a))))) (q (q (q (q (w 0x2db4591878b0aca 0x17ac1a887de89c7 0x138e27185af1042 0x31404183370511) (w 0x16742cf883315ce 0x138c47b85af12f2 0x13742d784d28107 0x134e25584ce818b)) (q (w 0x17ac3ef82170f59 0x31415089491042 0x724271881b0aae 0x136c041893a818b) (w 0x1eb2041c1c9018a 0x72640e80c586a6 0x22cc4d884990a99 0xb74102878b0abe))) (q (q (w 0x24142d7859d0542 0x3143ef44e391ee 0x72427188210bd6 0x1d9c1368a28818b) (w 0xd542d088190f8e 0x19ac24c88d3074e 0xc5455d835b125e 0x16bc52686790ace)) (q (w 0xd821adc205059a 0x19d402a84c10e92 0x15d455d86df054e 0x1fd41ad85510abe) (w 0xd6e102850f059a 0x5f440c84750419 0x1d9c1d3849b15be 0x1f1c39680550b42)))) (q (q (q (w 0x2b4c57382a7053e 0x16bc2af853f1576 0x26aa28ec20509ba 0x1ec1aa85a104da) (w 0x1d2404f8499074e 0x2aec4c58237125e 0x147452686790ace 0xd6c12582510e1e)) (q (w 0x25ec1da83ad0f5a 0x24142d782cd040a 0x72406284dd11ee 0x20e041881f0fea) (w 0x1f7a062c4d909c5 0x31441085eb06a6 0x3141a9881c818b 0x21da041c0830f5a))) (q (q (w 0xe8c28140c582fa 0x2bb43fa41c993fe 0xd2c1a6804e86b7 0xb7a271caf10fee) (w 0x134216fc03d01e2 0x1ab42e983610ae2 0x18ec31b887b0cd6 0xddc1d5843a8a3b)) (q (w 0x15361538aaa8877 0x17822b8c2e715f1 0x23da240c5d90902 0x16f452d45758d9e) (w 0x67c21d45c18386 0xc34251419f875e 0xefc563430d8b32 0x13c1a987ae8877))))))) (q (q (q (q (q (q (w 0x17a635087fc809f 0x11c623684710d01 0x17e63eb89470f9d 0xdc42098a89154d) (w 0x24044718a9908aa 0xe1426886ad0bda 0x11404c8b928827 0x89414e89348133)) (q (w 0x2a408181f1002e 0x5e0b7810506c2 0x2a62508a910945 0x1f6a00bc01706b9) (w 0x402081c7ef05ae 0x7c63ea8775004e 0xa760de85651249 0x105a2fdc8870e6d))) (q (q (w 0x188622c845b085e 0x246418e84c110cd 0xb3c514431d8fda 0x20409282730c32) (w 0x204c0f8869f00fe 0x1dd401387991082 0x27245cc41258faa 0xfe4287811d148e)) (q (w 0x252c2d284410b9e 0x1dd4013884311de 0x19bc43d866b0c6e 0x2dd4290870483e3) (w 0x12ea324c55714e2 0x155c4218a8b09ba 0x13043a944bb96ea 0x20dc03e818912ae)))) (q (q (q (w 0x1eec12d82550e32 0x155c3f68775004e 0x82c100824b1042 0x62642c8b17116a) (w 0x2d6c41b83071149 0xd3c132833d06c6 0x22d410081891006 0x62642c8b170416)) (q (w 0x112403d82490f75 0x294441b8441045a 0x23bc530894b149e 0x160c5ba852309fe) (w 0x155c01388430976 0x2cca183c3f51042 0x96412a88ef149e 0x2c5442187bb0c92))) (q (q (w 0x20b21b1c8590fda 0x25245ad8a65149e 0x2dd4291830711de 0x2c5442183630976) (w 0x62442c8a930fda 0xb5c0f8835c8313 0xdfc1aa83150faa 0x2dd44328b5b14c2)) (q (w 0x200c01388430976 0x25444108557043e 0x2c5442c818909ba 0x8f459241f18fda) (w 0x13744a481f10456 0x21643f68b150312 0x1fc13a816a8313 0xc6418b82d303e3))))) (q (q (q (q (w 0xd7c1b083ef05f2 0x1b5433a86291202 0xff4115c5770dbe 0x1f541dc85511042) (w 0x8f41aa854f0a92 0x204c3cc824b0f76 0x200c54980271082 0x21640c4885f043e)) (q (w 0x122451842758fda 0x3d41c088310576 0x2ac41f6838509e6 0x1414469890110a2) (w 0x18941b0850f0cd6 0x2cca183c0271086 0x3d42fe85e10a5e 0xb5c39b88650d9e))) (q (q (w 0x90418382cd05aa 0x8ac2a88549041e 0x210c42088130f32 0x21644a8818910be) (w 0x1eec1aa87d5162a 0x9c549821f1006 0x1fc09f422b8fda 0xb4c0f8816c860f)) (q (w 0xd8417c8319062e 0x1b7c33a862906be 0xee42a385510aee 0xd543ea8b910456) (w 0x210440987990f76 0x87c4018a93004e 0x1fb442c818910be 0x1140ce41f19042)))) (q (q (q (w 0x1b4c169c0a1013e 0x2d521b1c4c111de 0x11c0db8441025a 0xd2459981550072) (w 0xd8c30689570c0e 0x210c2a48547048a 0x144c13a8951043e 0x1fb458a88591482)) (q (w 0x27c0a380a286c7 0x1e4409c86890072 0x11c04f4147894a 0x51c26084b900f2) (w 0x1fb458a885912a2 0x1e4169414784ea 0x214203cc4c111de 0xdfc45182d70bf6))) (q (q (w 0x16fc4ac88651456 0x4e43448aa10b7a 0x1e425284a10f22 0x9041228147106e) (w 0x200c01388430a86 0x25440c4885f043e 0xd543ea851304ea 0x1fb458a88591482)) (q (w 0xbe446b407986c6 0x37c16a88d905f6 0x20dc435837e828f 0x65405181f9008a) (w 0x9240e581470e6e 0x1f5458a80271086 0x1094418414786aa 0x18a433184a3024a)))))) (q (q (q (q (q (w 0xfbc3448695025a 0xd540a3807b010e 0x14d426b89fe828f 0x17f40d581e706fe) (w 0x4340118045106e 0x28404f8b57021e 0x1cdc487807b0492 0x24643698123018a)) (q (w 0x9d401388430ea6 0xee452085131042 0x1f545c880790a9e 0x2a4c58a895106aa) (w 0x216412887190fda 0x62442f81f10f76 0x51a011c21f1006 0x153c1dc80230982))) (q (q (w 0x144c5c88a4100f2 0x93412787190f76 0x200c54981f104a2 0x25440c4885f043e) (w 0x9d43f68b1510b2 0x16ac25140239042 0x21c4878689023a 0x9c03d8093012e)) (q (w 0x18a4092407987ea 0x22fc076833b0d2a 0x92447d8831070a 0xe8c281885100f2) (w 0x217c084840b0af6 0xee415a83f51042 0x3b419d82bc80f3 0x23ec4288831070a)))) (q (q (q (w 0x72c1d183ab0a06 0x924139840b0af6 0x243c03d807f0102 0x204c03c87530246) (w 0x254454980271082 0x144c13a87ed162a 0x94438c824f049a 0x8c1fa83b90456)) (q (w 0x200c0c4885f1042 0xad41ab88590a92 0x3f44fa4079843e 0x176423085031562) (w 0x17fc24c857b0746 0x1e425586d911de 0x2c5442185490aa2 0x62442f88590fda))) (q (q (w 0x146203cc02307ea 0x1184091883101da 0x23bc24c87530746 0x210c25586d90982) (w 0x235a049c3f5004e 0x1cdc33580df1272 0x82416683c506ba 0xddc1d683af14a2)) (q (w 0x255c18a8b330816 0x150c12080930c1a 0x2a4c013884300f2 0x9d44a881891006) (w 0xad41ab8a410046 0x1fb458a8859043e 0xb544bf80c480f3 0x228c06c873702d6))))) (q (q (q (q (w 0xe8c1d7805d0066 0x474013884306ee 0x1e44344840b094a 0x87c4018a930fda) (w 0x2ac44ef40938312 0x15ec4d385d9099e 0x12ac36c88ef0bfe 0x90412285510126)) (q (w 0x144c03c854f0a8e 0x9c42182b506ae 0x25440c4885f043e 0xfd43f68b1510b2) (w 0x692011c22f0046 0x9cc30e82fd0ca6 0x5ac03f808101ca 0x1e631b866502da))) (q (q (w 0x20dc27f820f0491 0x21942fe85690bc2 0x134416682d708d6 0x1e433586ad06ba) (w 0x1e64062873707fa 0x137401388411026 0x93c126824b0f76 0x150406486888127)) (q (w 0xc743068a8f025a 0x47404983151232 0x137442c8b150bda 0x1eec1aa87d50046) (w 0x200c0c4885f1042 0x92c3f68a93043e 0x183429f84a4812f 0x1fb458a8315063a)))) (q (q (q (w 0x8c10f880310b2 0x255c0ec8b328143 0x12942a2853f0492 0x48c3a984c1082a) (w 0x17b404b80a10126 0x8c26e8859162a 0x20843dd83550faa 0x87c401818910be)) (q (w 0x24e12587ed1526 0x294422f85250e95 0x1094210883106fe 0x210c25284a30a7e) (w 0x25e4c784dd004e 0x133c09180790d59 0x12ac260875307fa 0x204c3cc80a1012e))) (q (q (w 0x216458a85ed1082 0x93c12683550faa 0x21c0d8824700f6 0x94438c8093010a) (w 0x62442f88210f76 0x9c549821f1006 0x12ba03cc0230fda 0x133c26883f10736)) (q (w 0xd7416780fb07fa 0x18dc463866b0d5a 0x5b43a989190c7a 0x6c403c811d025a) (w 0x24c03d8085010e 0x204c3cc82510e32 0xd543ea80231082 0x62442f88210f76))))))))) (q (q (q (q (q (q (q (q (w 0x9c549821f1006 0x266c508888480f3 0x18dc34f883108ca 0xd7c062866b0e6e) (w 0x4b405d80c31232 0x1f5442c8b151086 0x87c40187bb06aa 0x1e43f680271526)) (q (w 0xe843404093823a 0x15e4445843507a6 0x187c1fe84cf0aee 0x5ac03f808101ca) (w 0x18dc49588c102da 0xd7c33586710ce6 0x9c42088130f32 0x18a406c816a812f))) (q (q (w 0x256436f858f0187 0x1a241fe84a10aee 0x4c402c85510a7e 0x246418e860b0c1a) (w 0x4740498097062a 0x8c26e8859162a 0x20843dd83550faa 0x87c401818910be)) (q (w 0x1e43f680271526 0x2ccc0ec850a80b3 0xfb44ab850f0702 0xff41dc853f0af2) (w 0x1d4c2608415094a 0x19c409189011256 0x2841af80970cd6 0xd543ea807900b2)))) (q (q (q (w 0x8c26e88210f76 0x87c401818910be 0x9c58a8a9310b2 0x5642bb40238fda) (w 0x1e61ea83da80b3 0x45a049c9b508ad 0x6545404097807e 0x82c10088b48143)) (q (w 0x1c4c16d88888193 0x34c4e541099652 0x1f6c599888b0b7e 0x2c9c002834f04ae) (w 0x16436e807d1182 0xee43ef83fd0aee 0x92c3f284c1129e 0x155c3f5855f0aa2))) (q (q (w 0x2a4c516805990b2 0x183401185eb0982 0x130444940d38982 0x1304306410d8fca) (w 0x21c0eb8248821f 0x15fc5938005024b 0x150c4f78a9301fa 0x1f7c599811d1192)) (q (w 0x16fc22284a3129e 0x1f9426084410b76 0x43c30588590abe 0x130442c810d01a6) (w 0x1f9a069c0230bd6 0x2a1c1c08385113a 0x50407e87df07fa 0x10641dc853f1332))))) (q (q (q (q (w 0x2d54252840f087a 0x155c3f587e50982 0xe4052410d90b2 0x1642bf840b164e) (w 0x1f7c42c855706f6 0x130424f844d08d6 0x43454988c9023a 0x36401e811280b3)) (q (w 0x60c4f5899d1652 0x2664087c14101fa 0x1284207843d0832 0x5240a78a9300b2) (w 0x43408e88c9029a 0x17c419684c10c02 0x1064087405995de 0x2ca2086c40f087a))) (q (q (w 0x235416682db0236 0x1b12087c44d0b4a 0x12c43f5840b16b2 0x15fc5938039021e) (w 0x21643ef837b0fca 0x27bc07e40398306 0xee459c803908d6 0x2a4c08687e5129e)) (q (w 0x23240a68149029e 0x17c41968315023a 0x130402c80f515de 0x181a01cc37b0fca) (w 0x16401c8b550882 0x8c2f580d30982 0x81407981108073 0xe4c2858b29040e)))) (q (q (q (w 0x25443e084dd018a 0x2a4c10e835503ae 0x5340a4805d0a96 0x263c1df811d1192) (w 0x2bbc01c837f0aba 0x34c18a8347065a 0x1f9426088590be2 0x152a01cc0230bd6)) (q (w 0xd54234821d093e 0x2ca406287c101f2 0x1f9442c88a3071e 0x166a02cc11d06ea) (w 0x91419f8b750136 0x1f042a48385047a 0x1c5c1aa84dd0fce 0xddc42c8a51000a))) (q (q (w 0x1f7c54981830082 0x3e60898b2881a7 0xe0401783a50d7a 0x1640a0842b01a6) (w 0x2a4c020811d06ee 0x1f040628b288083 0x5240a7804080b3 0x1054464812d029a)) (q (w 0xc5426088590072 0x17ac57785f1065a 0x3143e040418046 0x228c1aa805881a7) (w 0xdd43f280090856 0x31407c405986ee 0xd540aa87c10756 0x1fac1fe890f00f6)))))) (q (q (q (q (q (w 0x2314023825716ea 0x1640db80bf0172 0xc541bb8375000a 0x1f7c1dc8b5515de) (w 0x60c42c8041094a 0x17c419684c10072 0x34a023c0230bd6 0xb8410a40d386aa)) (q (w 0x27ac3e0846b03aa 0x20d207cc40f018a 0x3e459480490d9e 0x6dc21280bf0282) (w 0x54c528800500b2 0xdd43f2804702e6 0xcb418a803906ee 0x1045aa8aef0be2))) (q (q (w 0x11e01185eb0982 0x10ac05f80b9022d 0x12436782f1116e 0x126297837706ea) (w 0x18dc13b878d02dd 0x37c16a866b11ae 0x1660be85eb15ca 0x1fac053878d0d89)) (q (w 0x11ac24485910856 0x5f402c87c1090a 0x294429780491652 0x1e0c3ee87e510b2) (w 0x222a05cc3770bd6 0x2ca43898af51186 0x228c21540bf9672 0xddc1ba87e50f0a)))) (q (q (q (w 0x4ec05c804681f3 0x17c419683150072 0x1f7c1dc8b5515de 0x17ac2608041094a) (w 0x422020ca930046 0x1dc3ef819507fa 0x60c59c816502c2 0x42459c40479526)) (q (w 0x1304020860c80ef 0x2c9c06c8b488083 0x45a05cc57f139a 0x42623580fd01e6) (w 0x2cec01f80b90fbd 0x474464803f0212 0xdd45498183008e 0xec428587e6808f))) (q (q (w 0x1ee4017802d10fe 0x26446480910212 0x58402d81670496 0x11c3ed819706ce) (w 0x154426084150fca 0x17ac42c85570fd6 0x10430085a50046 0x171415882ab1672)) (q (w 0x1da023c03906ee 0x5fc5c387db1676 0x17ac2ab87eb1652 0x10454985a50046) (w 0xae2023c04710b2 0x18ec195862304e2 0x37c2f5816b018a 0x150c092878480b7))))) (q (q (q (q (w 0x4745aa84a5084a 0x9fc126800500b6 0xbb40fe87db0342 0x17c409d85e1059a) (w 0x1fac3c187e30982 0x1f040bf81e90aae 0x1f9a03bc5eb090a 0xc3c29f83850d6e)) (q (w 0x1dc048c14100ba 0x2ccc1fe8b290a5e 0x13041bb84150b7a 0x1fac01c8601008e) (w 0x17ac42c80410aae 0xe1459640778046 0x50402e830f0a7e 0x1dc04cc489074a))) (q (q (w 0x16f4599852f07fa 0x11c2608377082a 0x216402085570fd6 0x2ca401185eb0072) (w 0x58421280d480ef 0x93402d811d16aa 0xb3417687db04fe 0x13042f8813b0bc2)) (q (w 0x5fc0f487830fc6 0x2442f584850f82 0xff426084151666 0x17ac42c85570fd6) (w 0x14bc03b80991652 0x16f459987df07fa 0x11c2608377082a 0x155c3f580390c02)))) (q (q (q (w 0x8c2f588590082 0x154a02dca931652 0x2ccc297805b0d9e 0xdd43f280470b7a) (w 0x21642608039082a 0x2acc023c0230bd6 0x1de1ba88a280b7 0x93416b82cf03e5)) (q (w 0x22fc4e7835f06ba 0x1f7c49588c70cd6 0x1a7c1dc863d0c6e 0x1f0403b814100ba) (w 0x23240a6814905be 0xddc3c187e5023a 0x60c57783150732 0x2462f8832d0982))) (q (q (w 0x14441c085070fcd 0xff428b89c70a1e 0x3f421280f88133 0x2ce43ef80050132) (w 0x129402483b90a7e 0x2bbc0c1809116aa 0x13042f8805b065a 0x1fac2a880390fca)) (q (w 0x17ac42c80410aae 0xf3c25b40498046 0x1c4c04580bf0b52 0x21ec2f587dd0fc6) (w 0x2ce416d835d0cde 0x4ec4cb8b2902fa 0x1643e0405b8732 0x1431b8355134a))))))) (q (q (q (q (q (q (w 0x1e0c3ee835f0cd6 0x1662f587df02fa 0x1e0c3ee878d01a5 0x11ac24287c08123) (w 0x2ce422b8ae50a5e 0x18dc0cc88dd0cd6 0x103c048816f0c76 0x6dc46480a716aa)) (q (w 0x1641258005024a 0x150c3ef8b89164e 0x16c0a0805d0afa 0xc541968aef02fa) (w 0xddc26085f10276 0x1042ab87eb0072 0x11c01185eb10b2 0x130430580491652))) (q (q (w 0x57201cca93008e 0xff444340418256 0x1260cd80a4808f 0x1660768b830201) (w 0xfec1fb85ad09e9 0x16e463889b07e2 0x17625286150951 0x1bca048c6d901fd)) (q (w 0xf54059409984aa 0x5cc04d84a6814b 0x2e610b85488167 0x215205fca6f0fbd) (w 0x1162069c7e70bce 0x6b206ac47501c6 0x25dc39440f98182 0x21ec335835d100a)))) (q (q (q (w 0x1fda07ec63b0c6e 0x3fe3b1872913d6 0x25e17186cf012d 0x1332084c4bd0a79) (w 0x43e255810d88e6 0x45a088c1e113a1 0x286442c4131971e 0xddc2dd8a94828f)) (q (w 0x53612d85868293 0x1eca0a9c47309a1 0x117a0aaca290b26 0x14ac2c34159870a) (w 0x21e043800482c3 0x596189835307d5 0x1f6a0bec4ed14f9 0x11cc21b4189968e))) (q (q (w 0x108c28084da832b 0x107c2d04197933e 0x2d5457e41998b6a 0x6860c181888337) (w 0x69638485ed0e29 0x24a0d5c7b10c15 0xf42049c65d032a 0x13842b5837f1252)) (q (w 0x66446d89b107be 0x19140a385af0cf2 0x19140cc814683ab 0x6940c08b0a8333) (w 0x236c4c08401034b 0x1e520f8c3df0c8a 0x25c437281f9881e 0x6841b382cd0ba2))))) (q (q (q (q (w 0x7c42d286011616 0xdfc4ec804f08e6 0x5cc0a383df09c2 0x191446d885b161e) (w 0x1ccc175846283e3 0x6840bf832f0686 0x2c2c100c64502e6 0x236c1bf83ab075e)) (q (w 0x85e322860d12ae 0x6841008043065d 0x11e439986451616 0x103c0d2885b161e) (w 0x2cc4250804f0926 0x169410b837507aa 0x7c44ab860d0c0e 0x2c2a0f8c645028e))) (q (q (w 0x6640f841a18342 0x1d3a0cccb3f03aa 0x2c2a0eac7430bda 0x13040cc41f182f6) (w 0x66632281f103aa 0x80613182eb06cd 0x1c04024810b02cd 0x804355825d0476)) (q (w 0xd0c306860b0b6e 0x68432284c1028e 0x6940f881d502e6 0x1ccc0bf8b0a8093) (w 0x1292085c1990092 0x4cc260860d02ca 0xd2c57e41658672 0x1c2a0b3c10b02ca)))) (q (q (q (w 0x29143a2876302ee 0x42e1a5810a8333 0x59c40381831621 0x1ffc58841a58216) (w 0x42c0d285e502ce 0x59e0c188068217 0x4920d2c5af0b39 0xdf40a4412584ae)) (q (w 0x55e00681568293 0x14ca048c9e70121 0xddc21f420196c6 0x87e15782ac842f) (w 0x1da115c8ef0891 0x3c404b407786f2 0x11a41c984da812f 0x13c06c8423133e))) (q (q (w 0x2cfc0a3869f02d6 0x1234562422f8216 0x90650c86448477 0x19fa123c7b50fa1) (w 0x10e41cf81b50fba 0x7ac17b8295079e 0x139c2e885d30346 0x1b9415d82b9099a)) (q (w 0x1a9c47186630d5a 0x11cc227809308ae 0x17b43f14093844a 0x24c1b042579072) (w 0x115c353867506ba 0x1f72049c47305ae 0x115a12ec80f0bda 0x11cc06642639472)))))) (q (q (q (q (q (w 0x42c207809284e3 0x2cfc5878b0b01da 0x652049cb870312 0xa5449a4273889e) (w 0x2bc029801d0346 0x1ecc22c822503d6 0x1a7c08082bb0572 0x18a433188e306c2)) (q (w 0x174437786e50cea 0x16842d2827311aa 0x42c0a382d70126 0x2e1c0c4825d04ae) (w 0x2cfc5878b0b01da 0x215c438881c803b 0xc541ae82cd15f6 0x238c33a86ad0356))) (q (q (w 0x16bc07684570d4e 0x8e43554093828e 0x149454a8a03054e 0x11ac47b89051332) (w 0x168426d840f0126 0x216c47e85af11f2 0x2c3c5858189003a 0x9040858b3f028e)) (q (w 0x35a00eca19170e 0xdd44b84093828a 0x35e165816e815f 0x4320d5c94d0ebd) (w 0x6c31942259186 0x2b84514832100a6 0x198c1ae81010d3e 0x168200dc6750c52)))) (q (q (q (w 0x174412bc5a50846 0x7402786e504e7 0x267a13ac147167e 0x74c278827789b6) (w 0x190c30d864f056e 0x2cfc00e804f0b16 0x9dc0a341d3828e 0x9de59f801d009e)) (q (w 0x16dc477817d0c19 0x65c2d0838d0492 0x1413b842308d2 0x3a403d81d303d2) (w 0x5ac0b680d901ca 0x92c13a863711a6 0xd8418a8321064a 0x23e4120810b06ba))) (q (q (w 0x51c59f801d009e 0x19bc43d827281cb 0x2cfc00e804f01ca 0x4d40d840e5828e) (w 0x5ac06c89c1026e 0x18a44cf80e9845e 0x3943f184e70dde 0x7402788f90216)) (q (w 0x2352072c147167e 0x13c085831b04ae 0x65e0a38b3f003a 0x4dc09a83930361) (w 0x5ac06c89c108d2 0x16942e886ef0c52 0x108c4cf85a109b6 0x42c0cb80e50f82))))) (q (q (q (q (w 0x2cfc00e804f11f2 0x2ec0d840e5828e 0x2d9c1fc894f0782 0x233423284db071a) (w 0x2d14211899f158a 0x7402788f90482 0x11ac0e9c147167e 0x8bc0d840e581ca)) (q (w 0x189c4cf8137026a 0x36433087831382 0x1e4c46c88a70bda 0x3940d381a30efe) (w 0x7402788f90216 0x6c2072c147167e 0x23bc5b28955154a 0x74c26d848b110a))) (q (q (w 0xb5c5878423133e 0x13c47c824107b2 0x17240a38b3f003a 0xe4c33441a386b2) (w 0x108c4e08469026e 0x190c001891c834f 0xaec15c81eb0c36 0xe3b587590cc6)) (q (w 0x3644e08135034d 0x13c42c5875f0006 0xc9433a83611616 0x174446a86ef0642) (w 0x136c23585a5032e 0x108c4cf81d30b42 0x7402788f90216 0x68c0728147167e)))) (q (q (q (w 0x14b45a681b08007 0x2c2c0ea822f0982 0x267c2118241161e 0x51c59f801d009e) (w 0x1cf4074874081cb 0x1bbc31480e502ca 0x168423585a50ba2 0x42c211899f03a6)) (q (w 0x7402788f90482 0xc0d18147167e 0x3960a281168007 0x3a618186030945) (w 0x2cc40578b8d0c19 0x13c21188f9168a 0x9040a38b3f003a 0x22141ec80cc815f))) (q (q (w 0x3a405784ab097a 0x23e4120810b0696 0x16940e9846b0b92 0x7402784230b42) (w 0x332057c147167e 0x2e1c0c440e985b2 0x216a001c003015e 0x13c21188b91432)) (q (w 0x51c1208b3f003a 0x332001c003015f 0x12ac23580af0216 0x74c001811d0946) (w 0x13c21185a10b4a 0x42e0a38b3f003a 0xd2c58782d90e65 0x22e4442810b07b2)))))))) (q (q (q (q (q (q (w 0x108c0e980af1346 0x13c47c8003023a 0x51c59f8241003a 0x4c03e8a2e8007) (w 0x7626d87228027 0x2be43989f709e9 0x222085c475138d 0x29c4b14089880e)) (q (w 0x5960d58776828b 0x2182081c1030f81 0x65e3e9880105ae 0x68e02a82390cf1) (w 0x2dca0d3c0ef1695 0x94413f41ab910a 0x11e16c804683a7 0x245c3a183290fe1))) (q (q (w 0x26612c809883d3 0x153a0f5c38508a9 0x207a0bec54702fa 0x3b43b7422f963e) (w 0xbb41a442398f9e 0x1f02120c2a71666 0x71459942518eb6 0xd2212bc1c70382)) (q (w 0x255c033822d0072 0x12f44c7854b0c1a 0x2c5c0a383bf0aba 0x238c0aa8a9284e7) (w 0xb5435c86ad0cc6 0x1fac5948b1d10e2 0x104425886cf0282 0x2c5c0a387db04e6)))) (q (q (q (w 0x8c2f5846b04ae 0xe20aacb3f04a2 0x2c5c0a384c1151e 0x183455f854a8073) (w 0x55213ac3bf0aba 0x9d20aac989170e 0x263c1398067069e 0x2c5c2ae854b097a)) (q (w 0x2c72139c147077e 0x2cdc4b080270bd6 0x2a5c2a884ab1312 0x159c173850f0c16) (w 0x20cc2fe85d9054e 0x2c5c2de8155028e 0x157c12085dc84eb 0xdfc07a85bb0292))) (q (q (w 0x55412b8b17028e 0x120a4c03904e6 0x137459982779482 0x51c0a485250a5e) (w 0x282a0a4c275162e 0x83c002427f81c6 0x51c13a8b33041f 0xd7409e8a6e852b)) (q (w 0x236446986b90cd6 0x5040768ae11702 0x5e428581cb11f6 0x2e0434a886e855b) (w 0xe041c6814101da 0x2a4c3ed8179055a 0x17ac3a18005069e 0x2cdc01c81550046))))) (q (q (q (q (w 0x95c13980f50292 0x152c4c483c30772 0x9d4599855f052a 0x5061288147162e) (w 0x2ccc0a084dd04ed 0xb340a38b1704ea 0x5240aa85e1167e 0x92403d8a208283)) (q (w 0x29bc00286ad1202 0x51c2a583b91312 0x10140e941798956 0x8640ce8a5683a7) (w 0xe40a38005048a 0x2ca40c881d3164e 0x6440bc8b170dfa 0x1bf45948b170c1a))) (q (q (w 0x1294033813882f3 0x35a122c5430f22 0x6dc4c487910772 0x2a4c03d808501be) (w 0x2c9c0028249024a 0x612092cb1703a6 0x9e01c80270bd6 0x51c30682450249)) (q (w 0x5542428251166e 0x7f40fb82cd0292 0xe40de82411652 0xbb437e8027162e) (w 0x5e2013c14105e2 0x2cdc0aa85d90bfe 0xbc40fb82cd0292 0x90410181fd05da)))) (q (q (q (w 0x2c5c01c8141037a 0x5540a485e1004e 0x19d40478360804f 0x183425584cf0d72) (w 0x10041258a4512e6 0x14a44fc8a7307ea 0x155c37e80f506ee 0xe413a802704ca)) (q (w 0x2c5c12b815504e6 0x92c0484027828e 0x265435c867506c2 0x624399865d0322) (w 0xb3425884910912 0x9c56e8265120a 0x14a41bc83750956 0x3d62ad8b12811f))) (q (q (w 0x24041b083ed0fe9 0x133c35c86ad0cea 0x50635d87d8824b 0x10dc4fb84a70249) (w 0x16041dc83f513b2 0x98411a839511fe 0xb340fe8b131612 0x19142948379004e)) (q (w 0x281458e41258496 0x1f40ef41498326 0xfc454d80d282ab 0x1ab4480815515d2) (w 0x27944128179899e 0x61638e8645004e 0x100c23081251159 0x108c20889ef0032)))))) (q (q (q (q (w 0x14a41bc8375004e 0x209c58940198c8a 0x14a41bb84070812 0x1f7c1ff81788327) (w 0x9c0c285e70e12 0x3d453941798c8a 0x1b3c2f0812505e2 0x6421b81790292)) (q (w 0x1914294837906ea 0x1b3c2c640198326 0x194412f8aba81eb 0x108c20889d916e2) (w 0x3d40c78179009e 0x12ac0c98019069a 0x14a41bc837706ea 0x133200cc027011e))) (q (q (w 0x115447186ad1636 0x10dc2d089f7081e 0x11ac2488489053e 0x15c42ec85db0dd2) (w 0x23c32280190b66 0x6625580270a52 0x1b64221862d098d 0x71c2d985d909ee)) (q (w 0x7141628394811f 0x176c04881fd1626 0x23e0138645011e 0x13bc22186d90c81) (w 0xf8c5b7408f811e 0x176427b85b1098e 0x23e013808f012a 0x16cc1bf83d71625)))) (w 0x13ac32280270b62 0x4ac08f0a56 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1917106),(2,174),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,6641602578039987363855),(11,239478555724302879372056982676053456799775627191435274),(12,1121528813199106234),(13,589388002770738417019819339684221330645021),(14,5132066197314314390396347161583768),(15,8560262142083443318919),(17,16241868914),(19,16712089786),(24,129208119345182),(28,16241868957),(29,819738705199775883),(32,56826413324833400558870668),(35,36574175471417386913234969),(36,1053956674497486881),(37,114910240563337),(39,14362787926),(40,1139543212648267893),(42,1139547611231649980),(44,26297162157928485549760526),(45,578498967414728263587703718157449874128910),(46,1135019269840666778),(49,8670987639222433071242),(59,118210990121095),(60,7564079388915934544008),(65,1139547609419481166),(67,9731956871),(68,9187564032777463898255),(69,544986136809275417),(71,76171514199765413741002938),(72,132505983983792),(73,7822230223706865705106),(74,76171514217784760052809914),(75,616563055863014316976903454855),(76,8892357563211104788655),(80,65289410557456870878118033),(82,129206643695786),(84,990907379225952402),(85,465561775529117575319551556915063255744546),(87,1022614643262699829323285413975),(89,7084342435913606955041),(91,65288783467237556555505800),(92,1062978719843836079),(95,12987345559550796709920),(97,1950141653927059482),(98,2398346975798534291481),(99,64383048328715367900954771),(100,1139543212648169641),(102,4464634533977927385120),(105,138553901662310),(106,1540278906014588953),(107,34155069322960886986620942),(110,75264524628593670587252920),(114,534845713499545293796850974856),(116,36574286102347181071794201),(123,8966144558747664728211),(124,806238351946498182),(125,123616834470152191827386402),(126,5821665632541562634455208732065824),(127,529896370861690820116395327514),(128,10551929453568162258958),(129,9150449853955188408377),(131,37887480728195765903539943364824760456),(132,1139547061408899277),(133,26297088411495035268497433),(134,1585333595462623264),(135,1585388572990169120),(136,1040455772226838663),(148,163425615864559321056148537350),(152,75263602169775199091867796),(159,117570471175457090184601610),(160,138550948839478),(161,9335174031210683621558),(162,8966135548799832473619),(163,1982698),(165,4169360520860974448654),(166,1085495067505189009),(168,1544778107864006670),(169,1585333595127021600),(170,1135009365980487695),(171,128655411044499),(172,544724750335511681091605094414),(173,1950076232918024206),(176,1121528812326486185),(178,1116998272918429726),(179,1135012667535400991),(186,10551803339584254976022),(190,1058470170803470504),(196,128655746875456),(197,85772108693537),(201,76171514199748368961798289),(202,117660227412057),(203,9150666030035837517881),(204,105563586428961),(205,1139526167331815457),(207,4239521317094072713489885368041616),(208,128655746875425),(209,1139547611231649965),(210,1139547611231699154),(211,64986551913254707258335368),(212,194621209395299),(213,564565645203929936007949082760),(214,94018043199622),(215,98416089710726),(216,124804368777350),(217,1085497268072161446),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(228,1044962122311319761),(232,9335137998014275797193),(234,128655343976476),(237,8892398125847945208020),(239,16912957470),(242,819750800968704134),(243,1035927981128999046),(244,1135009371148263485),(245,12618036865563303231567),(246,7302553858654636807934968194465862),(247,212523165492200682788326650029407069528578917757329434),(248,128655342968861),(249,297137347494716231541116469282),(250,1396207697464320050),(252,15237960912789815353375),(255,950361788171845811),(256,9150670557827942711496),(261,1139543212648169648),(262,7453178208505624264726),(263,15772000427),(265,1085496717980688557),(266,75263602214811197378969750),(267,126458670014677),(270,837765199746654346),(271,66498890031615083761713286),(273,117659959230487),(274,1445722007014137888),(275,100059920646177),(276,1950157048700657686),(277,5132014193857771338392927115403278),(279,1080990361923018823),(284,1035927976699158551),(285,1121529912307687559),(291,138554170064950),(296,133053390700598),(299,16242221242),(302,15704997955),(305,42041297796418856933272514776873041942),(306,139104932995265),(307,8892168412026620747834),(308,3394556734617197617166),(312,4464634533977860276256),(313,16242024634),(316,11289920815357093109778),(317,9335147005214604058805),(319,3394592766715301912601),(320,117657945448526),(321,1139543208688459806),(322,133605830877331),(324,837769598330101906),(325,73753441132027985081565363),(326,1089971177462849682),(327,1049465171511795922),(328,26297162157915291007500302),(332,562998336295469085),(333,13577366650333038239821),(334,9335169526511208628397),(336,9335174031210683580598),(345,9335137994166387581101),(352,102266997989527),(354,1026942225639629000),(356,8892371093253520957623),(360,76473745663681218024734920),(370,7674696810111240904840),(383,9187573052623585460403),(384,1062978719843852475),(386,129207784546474),(387,963141229284181177200663519247),(388,1139543211641249949),(390,1103515514134028467),(391,391857152744218649),(392,1121528814205984976),(399,7084252354570109820987),(409,1121529913046376658),(414,1139543762806513837),(429,1116998272918601785),(438,188022327369750),(441,14794739153262386675778),(449,391856603189739542),(451,9335174031210213744855),(452,9335137998015349522633),(453,12027736550504451858438),(456,1116998266677551168),(458,129206173704365),(467,133606300901577),(478,1486246156249423882),(482,9187505471138766872729),(486,13245271208861257801798),(491,1085496717645291693),(492,1116998272919207993),(508,1139536064144801946),(512,1085492868750647441),(515,1121528812594897041),(520,1121521666105204940),(521,155185874911461141000776386106220859359255),(523,1522279351851835410),(531,9187577560622870315189),(539,14362820694),(541,1058466872469971101),(563,118761685377159),(567,136904567341208),(568,15052993573043837698114),(571,10335526995),(574,15052993573043099418649),(576,75264192533143952200892568),(587,1117012018358452376),(595,12886081569),(599,15052993575241854238749),(600,9335137998015148269772),(602,1585335794216992797),(610,1139536064882999453),(612,851282596369686674),(617,193528878202912),(619,118211795427475),(621,15705358563),(622,16242229475),(623,136355885326525),(625,14362001441),(626,307042076882487431396084695084),(635,125359158263965),(636,1612380482799722566),(649,129207784300683),(650,1121530463808970968),(651,4169450606598625550368),(652,3394561215127013769238),(653,13282196222757367775272),(654,86744892178370621763682336),(657,9335137998015349260457),(662,133605428011155),(664,1080992019110232232),(665,74962293209726508034818248),(666,1117024664621220008),(668,55497419007051623021921723318199173186),(669,4464634540574997348384),(678,136904768463029),(682,1504245711217238030),(684,132506923409578),(691,139104060121269),(694,1135039063399170220),(696,1121529913448865973),(698,76473745663674070125183129),(702,963872585039691799),(708,8892393620597372199057),(712,1139543212648243401),(717,16107307089),(732,1139544311152943261),(736,9335174029561348718773),(737,9335169527061702738093),(739,74962367019223544285446278),(741,9335137994166387581104),(746,13577348635934461657136),(747,31435871780660690543067206),(756,886434588447054839993682411584),(759,1783493629810917434),(761,37783396483986388337492048),(762,37783396393906147640672288),(764,931005871429744064899861381174),(777,14351864145614343323654),(779,14647012050793696149510),(780,14315123789751604543522),(781,2312442300355490579888528234397714),(782,14942159955973048975366),(783,15089733908562725388294),(784,103375628089502813068115986),(785,3449143),(788,3547423),(789,3350793),(791,1121530463271854264),(792,3547417),(794,3416349),(795,3383583),(799,963869287847886934),(801,14499591230488700059682),(802,16913350842),(803,3187015),(806,3252579),(810,1085497268072161425),(811,26296202859679909463449626),(812,3350835),(813,71032730754029767500349595),(817,3547447),(819,931005871798895159290219675704),(822,1085494517279621265),(826,3547457),(827,1581110),(828,1139547611231781084),(830,3318099),(831,14942313105852063088706),(832,15052993570294320398402),(833,1035926881885814886),(834,3187019),(841,3514703),(843,3187027),(845,1116972981198831736),(847,10551929453568162258970),(848,13208413754460270772294),(850,3514711),(852,131953609809974),(853,1053944579467083944),(855,116009685147786),(857,1094503917571096746),(858,73450914551760238665187532),(862,391851652568793113),(864,2941281),(865,1616854393935183942),(871,1121521666105114777),(876,125359158403281),(877,138548935098401),(880,123615100291544634567647238),(881,102266997989522),(883,1139543210634641553),(885,1121523314298642585),(888,299616552525258930575983132742),(889,1026919683100868776),(890,11806208973589243494429),(891,819754099772031030),(892,132505983885488),(893,139104530301141),(895,1094503917571096749),(896,869295894763380881),(904,9150404801458388541468),(905,1116994972370542650),(913,626472924476808980763803721880),(919,1116958680366063631),(921,128655343943704),(927,1094503917571219669),(932,105563585888289),(942,7121262966551994310710),(950,15369502753),(952,128655746220065),(957,139102986346675),(958,1544783056068943903),(960,819735405792378934),(962,837749804301860922),(964,864771402066083904),(965,98967590600782),(967,14315123807345938333762),(968,14765605011),(973,133605831188693),(975,133605831123122),(977,1135006073687965820),(985,12617969311018801094687),(987,15532703509397612847191),(990,76171292834334579537576138),(991,138554572750960),(996,9187577548526832779416),(1008,1117010367815032890),(1012,128658297012326),(1038,15704997966),(1045,72846304000435343800713398),(1059,9150548929847785488473),(1067,131957100331120),(1069,136355146842232),(1070,1026919682631073959),(1078,73450582312183234219262006),(1079,1504264403250921542),(1080,1585329197147611168),(1081,3383655),(1082,2629919),(1084,1117024659184681049),(1085,3449209),(1086,3088705),(1089,1094503917638443206),(1090,1026940026482163865),(1094,13872496542763753201752),(1095,2892063),(1096,1589788262728384526),(1098,115462748348618),(1099,106394327382946263954014240),(1100,131951059673118),(1101,3481959),(1103,1026940026280878283),(1109,1139543210836074669),(1112,837771247731761298),(1114,1139543212648366288),(1116,1139547611231568050),(1117,19647258394216945615552526),(1118,1121530463808848073),(1119,12322934004626561294410),(1120,3514721),(1123,3481935),(1124,86322065752122),(1125,1134987379708313724),(1126,133605160050886),(1127,11806479192865622130720),(1128,1139536612692541596),(1131,19647258430258388293386262),(1132,16926990787607296603275286),(1133,16980418780),(1134,3449175),(1135,2810143),(1136,26599578080272879938953242),(1137,3383639),(1138,3088727),(1139,2547999),(1140,963870386218524806),(1142,8892357563211104788625),(1143,139103523545288),(1144,1117010367546597430),(1145,2892119),(1146,16980418748),(1147,1139547611231617208),(1148,16309330098),(1151,1094504467595583658),(1152,3383631),(1154,1139547611231748312),(1156,9298276039463033012434),(1157,114912589840528),(1158,1085494517078286505),(1159,24181431311140196295327758),(1160,1139536064614637756),(1165,119311374590104),(1167,15369650290),(1168,23879015370781403396653070),(1169,132505111175335),(1170,9150670557827942449320),(1171,15369437304),(1172,132505715417264),(1173,3481969),(1174,98416425255046),(1176,65289669010057027776749704),(1177,1121528813870252205),(1179,1693488165703065656),(1180,15237276345301798739990),(1182,1103510566331916492),(1183,1139547610493149365),(1184,129207784136843),(1185,1085497266260017296),(1186,129207784038539),(1189,1139544862318485724),(1191,1139536064144818376),(1192,139103993348301),(1198,62870599741574576577020040),(1199,129758144053387),(1200,4169450606598893985824),(1201,8966135548799832473746),(1202,1121528813870317752),(1203,133605092835482),(1204,3449191),(1205,118211594215559),(1206,8412710711340798935190),(1207,837768498281513018),(1208,128657626120396),(1210,1103507265045233832),(1214,1035946125889290383),(1217,136905573728361),(1218,8966153565944704819334),(1219,120960843423946),(1222,133605160050838),(1223,139103993176218),(1224,118211594018951),(1225,133605831123098),(1226,1585317652208025625),(1228,136905573990569),(1229,118211594494102),(1230,26599578134303431016529942),(1231,133605831139506),(1232,2914887322415409610766),(1233,14094540954),(1234,10551929440923711389721),(1236,1099011915513651410),(1238,1445722007819452472),(1239,133605831139509),(1240,139104597278893),(1241,1121528813870252208),(1243,3247018814125625311254),(1244,157785824821280),(1245,3246987262537337356302),(1246,8966135551548611543186),(1247,10551803340134145040406),(1248,1094500068206264470),(1249,8523413684433464967302),(1250,1589814654229102662),(1251,3246987288378746650656),(1254,3246987262537337356310),(1255,1657386792527921231),(1256,127008761258150),(1257,1040450824424702118),(1258,1585333594590093344),(1259,102265051635847),(1260,133605092892873),(1261,62870046285209169762017416),(1262,8523422700980582056135),(1264,8966176093294126874824),(1268,1035946675981140168),(1270,1040450275608436886),(1271,118761685926023),(1272,9335147001364501561498),(1273,1121528813870399654),(1275,1135033562417520711),(1276,1121528814205796553),(1277,15906521293),(1278,1121529913046130869),(1280,16912072763),(1281,9335174031210750705864),(1282,138551350526011),(1283,1121529911972389045),(1284,1612413468148555846),(1286,129207381934285),(1287,126449676247070),(1289,4103505916690493054526937070523963172245274690),(1291,1121529911972421813),(1292,187),(1293,138548129259536),(1294,134156727894231),(1295,414374601393692689),(1296,1504264403250921486),(1297,129206710657163),(1298,106394327382948462977269792),(1299,133606300901530),(1301,9150666051479267508390),(1305,864790096045736000),(1306,1040455773099180166),(1309,1094503917571063974),(1310,1035945574924869696),(1311,1094503917638443174),(1313,16106790942),(1316,128656954572938),(1318,1139547611231781052),(1319,1139543212648267957),(1320,9335169527061367455956),(1321,1135006073687965811),(1322,819711762869313590),(1324,827042477460455760500823244872),(1326,8707921672960638042284),(1327,1085466478122491934),(1330,1085496717980590253),(1331,1121529912375025817),(1332,1085494518957547718),(1333,8966203116541158547657),(1334,14295900304),(1335,1585329197416046624),(1336,132506990485703),(1337,132506990485680),(1338,1085495067505336465),(1340,1085466478122246174),(1341,1094504467595583690),(1343,1139544311555596466),(1345,8296332496021207130562548075782162),(1346,103375628089503363965288518),(1349,1121528814205984944),(1351,129207381500043),(1353,16241868830),(1355,1139544862318485692),(1356,68623707732133345900019043124610875426),(1359,132506923581645),(1361,968389381894381703),(1363,100957481266335730660638790),(1364,1094503917571219657),(1366,9298240006262598221958),(1367,1121523315976298665),(1370,106697001775934349064724562),(1371,176477790994464),(1372,3394597262067920994336),(1373,124806650757288),(1374,963872585039945786),(1376,1094492920508293259),(1377,819684821075894287),(1378,133605160050823),(1379,120959836577949),(1380,8634121186418619629703),(1381,837768498281513075),(1382,139103052218396),(1384,14094123083),(1385,1121521114201645228),(1386,133605092581515),(1387,13872496536164938293303),(1388,1139544861982597307),(1389,102264246001680),(1390,1139547611231748280),(1392,11437373169657520111647),(1393,864788446979629089),(1396,12322888959833724805134),(1397,151046518514938761147261861910),(1401,1950094376806318105),(1403,41210449345230768672792641907717226632),(1406,12886179873),(1407,105565599457344),(1408,9187573052624927580329),(1409,1121529912375124149),(1410,105565599539264),(1412,1026919682966642856),(1413,15704997918),(1414,16912957547),(1415,128655344189494),(1417,1135009372759752872),(1419,16913416378),(1420,8855301930077360087073),(1421,12886147105),(1422,864793393237540897),(1424,76473745663674068514472104),(1431,188030850195478),(1432,133605428486346),(1434,131953878524016),(1439,183),(1440,138550947880993),(1441,105560700231744),(1446,128657626120331),(1447,12483190862),(1448,10469515297),(1449,864771402066083873),(1450,139102315061402),(1453,626472622208528154501192302766),(1454,76473450479738993235148974),(1455,133605830647955),(1459,73450766964290252902662348),(1460,972895731106586825),(1461,9187573055923462799541),(1466,1139543212648112304),(1467,7084401006900166336668),(1468,9335174031210683621561),(1469,4381461043096104420541146531512456),(1471,9335137998015148130492),(1473,1292580927314640918),(1474,10551893412126692392977),(1475,193),(1482,10551803340134145040398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd94569823d06ad 0x1be41eb8a9f0ab2 0xbbc3a440f58c8a 0x133c26583ed0502) (w 0x161404c8004824b 0x1b1c349812507ea 0x2bc1dc84f50d5a 0x156c027805d13ee)) (q (w 0x1b8c37984650182 0x1354160829f057e 0xdfc20f83330b42 0x143c25585dd01ea) (w 0x147c06984f70a56 0x191404a808f09d6 0x175a02ec019004e 0x10dc04ac0d313ee))) (q (q (w 0x2b5403389a3081e 0x156426a823d043a 0xb141bf8395153e 0x17423584430122) (w 0x23c28784eb0a3e 0x17600c80270c8a 0x23e47784e91439 0x99426088d111dd)) (q (w 0xd2200cc01900ba 0x11bc47a892705de 0x23bc04781c7038a 0x1762d785c90982) (w 0x1534298827b0285 0x174013408f837e 0x22e414f8aba80bb 0x88c22d4091834a)))) (q (q (q (w 0xe1427a86c70d4a 0x1d340c689608133 0x135404c884f0ffa 0xb7417480830542) (w 0x10dc2078b211606 0x143c1d385250122 0x16bc48288f71332 0x83204cc379004e)) (q (w 0x1d243e3872d01c6 0x133458c84ca81eb 0x52647186ad024b 0x115c3e780e30e61) (w 0x126c07a814903d6 0x244207849901eb 0x9c0df8571127e 0x1b8a048c0190956))) (q (q (w 0x52645c84a90182 0x14fc0a4840f01e9 0x2c8417082ed0542 0xec421b87c90122) (w 0x11ac55484910912 0x64255855f0132 0x1741bc80270b5e 0x38458540918aa2)) (q (w 0x265435688e308ae 0x108c4b6409988ea 0xb0404c843701eb 0xdd400183790956) (w 0x2440ea81f100ba 0x1f2204cc027149a 0x5262d78add074e 0xafc28581f5161d))))) (q (q (q (q (w 0x241435c83a50cc6 0x136c21b8525132a 0x26420781a512da 0x1ccc0a482cd0582) (w 0x1741ba83790956 0x7540f8800304da 0x2660138a4d0122 0x149421484db0349)) (q (w 0x15d417189050512 0xc2e080990922 0xde41ba80190122 0x13040138a4d00ba) (w 0x26626083488123 0x159c0138b2105da 0x11ac55b41498c0a 0xff4209845882f3))) (q (q (w 0x238c3fe87f5147a 0x1f6c3c386ad16f2 0x265440087f30312 0x9c2c5817906ba) (w 0x122421b846b059a 0x5cc172818a82f3 0x5e455c8728830b 0x5241a38341030a)) (q (w 0x11ac24883ab0766 0x1741bc80190956 0x52604882cd062a 0x2c841a08b3f05e5) (w 0x18142b385af1332 0x52402e809106f2 0x1b0427a4179804e 0x13540418a3d14de)))) (q (q (q (w 0x20040c487fd0542 0x9c482850f0956 0x8bc03d805a830b 0x27c41e8811109e) (w 0x14dc041859b07fa 0xc26d828a80b7 0x11b402d4083804e 0x19cc46084cd099e)) (q (w 0x162c0c2835d0ce2 0x10dc482850f0956 0xb940cc405b804e 0xb8c041805b02e6) (w 0xc5400c83a702f2 0xed41d68525059a 0x8dc1198347120a 0x5244cc8b210682))) (q (q (w 0xde430285670b5e 0x16e048802700ba 0x23da041c0ed086d 0x16c56e80918762) (w 0x1c9a02dc02700ba 0x1fd202ec73b0bce 0x6442cd8701024a 0x52623a89950996)) (q (w 0x11640bcc0e103bd 0x5240c2c6ad11c6 0x642558475098e 0x10dc4fb837706ea) (w 0x16cc5898525074e 0x17429780270c5e 0x103c0a2414980b6 0x9c2c5845b0c42)))))) (q (q (q (q (q (w 0x5141e68a08828b 0xdca0a2c67d0cfe 0x21244318825079a 0x1a7432c82790bce) (w 0xa4c05886210d32 0x1b243318ae1057a 0x1a9422d8459085e 0xae2058c0ed0d8e)) (q (w 0x5140da82cf04de 0x179c4318825100e 0x116c22c842f0282 0xa6c1fe85388317) (w 0x62c3f887eb0fbe 0x11642178399161a 0x179c3f1418b88b6 0x7340c5418f9092))) (q (q (w 0x2c436a86630d26 0x13d405786c90d8e 0x2be0a286bf0352 0x162c3d08863104a) (w 0xe640c78b0d004e 0x116c22c842f01a6 0x2c60a080ed13ee 0x1e0c3f580af0fbd)) (q (w 0x116421780b10bce 0x9c2c5845b165e 0x34c1cc818f161a 0x10dc0a080ed13ee) (w 0x168c05e80b6815f 0x13540be849912c6 0x2bc351889b09ea 0x2cfc0ef8005069e)))) (q (q (q (w 0x16cc58982210292 0x34c21b89f70c5e 0x14941da852f074e 0x64013850f0762) (w 0x34a057c05b0c8a 0x191426a84d909ea 0x2c740c88a048163 0x2d0c40040b780ba)) (q (w 0x10dc24488cc828b 0x9c1c0888313ee 0xf0c56041498c8a 0x62e50087de82fb) (w 0x1efa0c8c0af0bc1 0x10dc13f81a587fa 0x644248848900ba 0x2bc0a480190956))) (q (q (w 0x10da0c8c05b0316 0x1224092805d030a 0x17841a6846b0922 0x2bc0a480190956) (w 0x16c0c881410316 0x13ec4fb8436815f 0x49606981cb12d6 0x10dc211848d08c9)) (q (w 0x31406c80ed00ba 0x201c09181e90a32 0xd3c0a081df15fa 0xff4013800506aa) (w 0x179c3ab818b0f7e 0x12ac2f3884b09ee 0x61602d8019015e 0x4fc30e808102dd))))) (q (q (q (q (w 0x5b20c8c121023e 0x18640c88519060e 0xd540a082cf036a 0xd74127824d000a) (w 0x2e1c3ed81e906be 0x1f743c183fd031e 0x1ae431486750e86 0x6460ef818b14de)) (q (w 0x5ec0ef41d38f7e 0x1f9427b874303a6 0x16c00c84ab030a 0x2e1c4034185815e) (w 0x1ae433a86f503a7 0x7c616685e714de 0x201c0fac2ef00b9 0x62c0f8818d030e))) (q (q (w 0x12ac27b8757030a 0x179c42580190f7e 0x5fc0ef418780b6 0x201a0f8c2ef00ba) (w 0x1720f8c1f11682 0x50406d820385c6 0x1fc040813f0c3a 0x18640ef816d0a32)) (q (w 0xc5c18c824f036a 0x63c1ae836105f2 0xb342f387a1102e 0x1ae4314867507fa) (w 0x1efc0f881d314de 0x2bc00c84ab0bce 0x2be02d818b030e 0xe044fb88cd086d)))) (q (q (q (w 0x5fc0fa87da81b7 0x22444ca41878306 0x35a0dac4370afa 0x27bc0c588c915a2) (w 0x36424480270846 0x9c0da842312da 0x61c00c87bf0956 0x13dc25f818503be)) (q (w 0x16c02e80af0fca 0x29c0948518836b 0x3641fe807f0102 0x25b44f7818b0f0a) (w 0x9c244842302fa 0x643df86450956 0x77c0c387dd0f06 0x13dc25f813b030a))) (q (q (w 0x4a602d80af0fca 0x18c44d28053002d 0x265435c86750c52 0x4a421b857d157a) (w 0x1e0c0c7805d036a 0x77c0c382cd0fba 0x16c0c28b870fb6 0x186a00bc0af0956)) (q (w 0xae4191824f015a 0x19d4331835d06c2 0x2fc35c862902d6 0x162c094843701da) (w 0x1fc43c1818f004e 0x1f6c0ef8187059a 0x12ac00c87bf170e 0x8841718141015e))))))) (q (q (q (q (q (q (w 0xba402d82f11626 0x3d2029c185002e 0x4040b7843701b2 0x18dc35680be815b) (w 0xb8c0a08053015a 0x12ac01384bf002e 0x61c3f280190f7e 0x16c057818503be)) (q (w 0x6140ef81870322 0x2bc00c87bf0956 0x16cc2ec401780b6 0x6601385290326) (w 0x71c0e081c51625 0x61c0c18a0480a7 0xb8c0a080ed133a 0x1c0438e405b85de))) (q (q (w 0x1c22056c8070db6 0x179c3ed87430e02 0x5ec0c18181015a 0x2be55a84d0815b) (w 0xfa403a806f0271 0x16c05680af07ea 0x1e442b080270dfe 0x129408e84a1081e)) (q (w 0x77c32283bf002e 0x1b3c246843708d6 0xff4057405b80a6 0x15641a787bf15fa) (w 0x10dc54782190316 0xefc00b84a1081e 0x2c4c32280271602 0x8241a78ae280df)))) (q (q (q (w 0x19340d480950a1e 0x1ab455384d10d0e 0x7ac35188e3118e 0x34c586818b13ee) (w 0xf1c2c5803d03ae 0xefc250840f05e2 0x19140138b01002e 0x2b612c816080eb)) (q (w 0xfd40c583fd0f7e 0x10dc03781b700ea 0x19141df87911626 0x260c04a406f802e) (w 0x16c037800480eb 0x14c367848d08d6 0x14c40588a9e80b7 0x226c2ed86450a1e))) (q (q (w 0x34c4fb81eb0d46 0x103c01385b3037e 0x5c32283bf0942 0x27f417f406f8316) (w 0x124403784d90b3e 0xba425080270b66 0x11ac246843700b6 0x191402986cf077e)) (q (w 0x16cc213405b802e 0x16c227891a80df 0x7b431586cc812b 0x4141c183ff006a) (w 0xb3405b887109a2 0x7340e785db0ae2 0x1ab405884fb0a1e 0x1a8c47186311136))))) (q (q (q (q (w 0x172407180d50d4e 0x16cc02e846b031e 0x1ad44fb80d30316 0x14c04a805b089e) (w 0x9c322806f09aa 0x2b4c2078074806b 0x135401a8141140e 0x1ad42d9846b00de)) (q (w 0x9c32281c3012a 0x77a01ac44f00a6 0x128c037c11d0d7a 0x1cfc4fb841f00ba) (w 0x191402d844f092a 0x1c2203ac027002e 0xc3c0ef40959436 0x62c02e83fd015f))) (q (q (w 0x1d402d83b10292 0x161c12a8b1280b7 0x1402d87bf015a 0xd403a83b10756) (w 0x2cc41df8410806b 0x5c0138035086e 0x168a01ac0530c8a 0x128c49680bb0362)) (q (w 0x108c4f783c308ca 0x129c0ac405b9662 0xd940aa814103be 0x29cc2f080950586) (w 0x16c21b85290326 0x9c00b8645006a 0x7c42f3818680eb 0xb0c0a081df0d3e)))) (q (q (q (w 0xd402d84370bc2 0x128c08e80270c8a 0xfb434a8629002e 0x36c1dc83b707ea) (w 0x6c4010802f006a 0x14c1df837f0786 0x9c26c85a10b62 0x22fa010c6450316)) (q (w 0x143c05886c70d26 0x1d43df8021015b 0x62c1dc805b086e 0x36c069853f002e) (w 0xdfc2d9803509b2 0xefc01385a10b62 0x10da010c0530c8a 0xee400b805b015a))) (q (q (w 0x136406d80d30316 0x1d63228027006a 0x2c4c34f8253094d 0xd3c12482f103be) (w 0x10dc06a800500ba 0x5c322803500b6 0x2bc02e40ad804e 0x494056814105c6)) (q (w 0x1a3c31488dd12d2 0x7c1fe88bf0d2a 0x62c1dc805b086e 0x34c00b84a3023a) (w 0x16c41bf85b301b6 0x17840298645077e 0x50200fc035004e 0x5c407680e10406)))))) (q (q (q (q (q (w 0x494019807b03be 0x1a54347862912d2 0xfd41d783a307da 0x16c21b85e1003e) (w 0x128c08e818b0772 0xdfc01a80db002e 0x19141df80270b62 0x24c08c401f80a6)) (q (w 0x1d400f403f807e 0xf0c0d8854509aa 0x191401385a109b2 0x224019401f8042) (w 0x9543478969024a 0xfd41d78b1307da 0x29cc4fc85e103fa 0x7c3df852914e2))) (q (q (w 0x16c42d9837f0042 0xefc1dc80530b42 0x6c429f84d50316 0x191426c80db0786) (w 0x42a00fc027006a 0x1772010c05d016e 0x9c00f85970dc6 0x640d2401f806a)) (q (w 0xfcc0aa8019812a 0x62c1dc803507da 0x62c1dc80208067 0x3c4171803e8043) (w 0xffc00c403f812e 0xd402d84370042 0x19140c58027002e 0x14940a44019869a)))) (q (q (q (w 0xd402d843713ee 0x8601380170c8a 0x16cc0d7803f0032 0x16742d1896306fe) (w 0xd4029801f0666 0x19141e183bf004e 0x17200cc0170946 0x47402d84370d7a)) (q (w 0x2d7c26c80db03be 0x191400b84a30032 0x4c200fc027006a 0x2ec01a801f05c6) (w 0x16842d8837f016a 0x5c25180190182 0x14c32283bf004e 0x72c0568114807f))) (q (q (w 0x5c427d817300f6 0x18a446e89690d3e 0x47401986950d1e 0x151426a80b50176) (w 0x136406d80d30b66 0x16842d8837f16be 0x3b402983bf0182 0x640ef803f0282)) (q (w 0xd402d84370946 0x7c01380170c8a 0x23740bc845a8033 0x16c21b80330d1e) (w 0x842078017006a 0x9c00c841f06fe 0x1743228053077e 0x34c28784f8803f))))) (q (q (q (q (w 0xb8c37585e1042a 0x3b40ef403f806a 0x36401f814100eb 0x1a3c46e896908b6) (w 0xdfc010801f0066 0x14c00c840f083e 0x5c01a805b086e 0x6632283bf004e)) (q (w 0x1d5a00fc06f0949 0x7a010c7430bce 0xd402d84370032 0x17401380170c8a) (w 0x14340f081ac803f 0x1acc3de89410cb6 0xce26c88830a3e 0xfe252879101b6))) (q (q (w 0xd400f83810032 0x7e01380170c8a 0x191401a8381007d 0xfe00c8027002e) (w 0x167a037c1bb1625 0x45c58985b30546 0xf145578025005e 0xcc4a08063035a)) (q (w 0x9c26c86ff0d66 0x7c01a80530c8a 0x5c00c8791094a 0xf1406e856c8067) (w 0x16cc2ef40898462 0xd40138b130a62 0x1f44ae80948127 0x39408c409580f6)))) (q (q (q (w 0x4e404a829101b2 0xf9c049803d03be 0xf141ba83df153e 0x151c03182310112) (w 0xd402d843700a6 0xfc00f80270c8a 0x103c252811d0f22 0x62c00b80190942)) (q (w 0xd42ee403d8066 0x5c00c84a10b2a 0x83c1e24089804e 0x1914029803d0112) (w 0xdac29c403d803e 0x116a049c3ed0796 0x16c21b86a500ea 0x103c01f8645006a))) (q (q (w 0x9c00b80190942 0x1d600f82e30282 0x1b1c058850f0bb1 0xfc01a808900ea) (w 0x5c00c84a10b2a 0x191401e854f004e 0x6e4037403d8032 0x643c8803d036e)) (q (w 0x299c013403d802e 0x191201fc01f006a 0x129401e80670a9e 0x922037c019002e) (w 0xb8c0f38005072a 0xfc007806f0112 0xcc00f864500a6 0xf40308067000e)))))))) (q (q (q (q (q (q (q (w 0x3e00c8017094a 0x3c2a785951331 0x1294250803d00ce 0x9c00b8645006a) (w 0x145c40e400f8032 0x2b7442b80490a1e 0x1b3c17882d107be 0x19e42a88491091e)) (q (w 0x1dec379899908d6 0x5c46d81a30006 0x66013800f0b5e 0xe1c56e85270039) (w 0xc3bd86f31332 0x16bc00b88db0346 0x6600c8027001e 0xb84458852d0691))) (q (q (w 0x1dec379801905da 0x9c02a81a30006 0x66007801711b6 0x3fc3538af30e41) (w 0x4742078457133a 0x12942508b1b0446 0xbb417082a10a7e 0x11ac02a8315059a)) (q (w 0x266420884370d9e 0x16bc33c80190aba 0x3c00b88db004e 0x14fc4c3837e803b) (w 0x7456e87230762 0x236c4cc86cf0822 0x19e400c855d0b5e 0x7600b8027001e)))) (q (q (q (w 0xa9c2a68091011d 0x642ab801d1642 0x68c33c805511b6 0x3e0138017001e) (w 0x11543d98a550471 0x5e22a8a0f08ae 0x6643888f303d5 0x10da00ec39d03dd)) (q (w 0x7e2358473158a 0x2012013c0cb0081 0xce40087fd0baa 0xd608c82a90225) (w 0x2662009c0130f15 0x148a01ecb210b5e 0x74266403f84b2 0x1ab41af835d099e))) (q (q (w 0x18e431b86350cd6 0x244c2401d8636 0x12626c8b5e8083 0x1562b184bd0c19) (w 0x108c4b582c903c9 0x24a42858923047e 0x1541bf838d0a42 0x12c202ac8f51222)) (q (w 0x3cc3c440678212 0x324135406f81de 0x155c32a40758416 0x28841f98801147a) (w 0x285c203803c8113 0x11ac0a28805001e 0x1ab426684cf021a 0x9a438580891202))))) (q (q (q (q (w 0x1fda01ec44f0ff6 0x26ec574846b119a 0x2260b6863d118e 0x1c2a047c4231321) (w 0x1ec04483ff010e 0x28ec3fa87fd0ec6 0x7aa044c0290056 0x1a2c23883bd02a2)) (q (w 0x7ac00783908123 0xfdc574868f11ba 0x1f6c37081270122 0x1fe402c87c306a2) (w 0x1332048c7870fe6 0x18a4356816f08a2 0x12ac1f986951202 0x103c25484a30772))) (q (q (w 0x1ec044811d0122 0x1fdc3b180150a6e 0x23c51e87f50ffa 0x56014802b1476) (w 0x5600a8087094d 0xa6030812d0f11 0x5404683531609 0x1945aa88070057)) (q (w 0xa600a80290952 0x16425380850009 0x2cfc3e1408580f6 0x113c3b18a3d010a) (w 0x103c214878909e2 0x2ba2014c0150052 0x18f41de88c70792 0x2bf40918b951242)))) (q (q (q (w 0x39c075861f0d16 0x1e1c3f981230522 0x162042c7450ec6 0x1f6c1a887c315fa) (w 0x103c3fa8a3d010a 0x1ec02680650952 0x13c422787630a6e 0x2bf401e404d8052)) (q (w 0xac40384b911de 0x12a43fa84ab0772 0x1343c484290946 0xa400a87fb00f6) (w 0x12ac08688048057 0xee43568791001e 0x1f6c5ca89210c6e 0x1ec3fa8a3d15fa))) (q (q (w 0x1d14278844f0ec6 0x1843c481350f12 0x54014802b023a 0x28cc2af8a048053) (w 0x90c0ec87db11fe 0x28d404682a5050e 0x1e2421489a90b46 0xa43fe84d9128a)) (q (w 0x2702014c015089e 0x267c3c480bd0092 0x543fd84d9128a 0x25f2015c0290fee) (w 0x5403087890176 0xac01487f70846 0x120c58d80cc8057 0x3c2d2880507b2)))))) (q (q (q (q (q (w 0xd4c07b87290b42 0x2343c4806f125a 0x259c25180650956 0x1fdc211802b1382) (w 0x5600a87fb0052 0xa639f8aa906fd 0x108c206890b1129 0x714355402b93b2)) (q (w 0x238c22a403d8382 0xed41038534809b 0x132426f85a080b3 0x217455d89f2810b) (w 0x2265b489e8810f 0x12d2011c3530045 0x1304563408d88e6 0xcdc2b2860c8123))) (q (q (w 0xe142398458812b 0x1d445585c2812f 0x8e01187ba80eb 0x2dfa056c5cb1295) (w 0x147c0e440af96ea 0x41de40b19266 0x191c342838b14b2 0x12cc509878f0a72)) (q (w 0x134426789d508f6 0x19cc480892b1182 0x61fe866b0ce2 0x1ea205ac69d0c41) (w 0x1ad205bc34d06aa 0x8a05fc4d9153e 0xa8401140d39476 0x36e4cf802281ab)))) (q (q (q (w 0x1c1a06ec02900b5 0x1cbc38d40e19586 0x396277897481c7 0x46a020c0410045) (w 0x16602c8535040a 0x8a078c5e91001 0x108c01140f591fe 0x3fe2db802281ef)) (q (w 0x8a082c59f0045 0x1364011410b8b42 0x46e2ca8022822b 0x8a092c58b0519) (w 0x106c01141278b5e 0x4c620f80228253 0x8a09cc4290045 0xa1c01141498b32))) (q (q (w 0x5564b3802282a3 0x8a0b0c58b09b9 0x2424011416f9326 0x5e62c58a5082e3) (w 0x8a0c2ca6b0045 0x1e6c01141879106 0x6463cf8022831f 0x8a0c9c6fb0045)) (q (w 0x233401141a594f6 0x6b629680228353 0x8a0dac9bd0045 0x1ef401141b7935e) (w 0x6ee4f880228373 0x8a0dfc86d0045 0x2b1401141c993c2 0x74e50e8022839f))))) (q (q (q (q (w 0x8a0ebc58b0b85 0x29fc01141d9949a 0x79e4b1802283c3 0x8a0f6cad50045) (w 0x289c01141ef9406 0x7d64ec802283e3 0x8a101c9c10045 0x50c0114205874e)) (q (w 0x81e4d480228287 0xcf2104c58b162d 0xa14011420d8b16 0x8562c58b5a841f) (w 0x8a084c58b0211 0x162c549421d8b8e 0x88e5af80228443 0x8a118cb310045))) (q (q (w 0x2d9c011423596d6 0x8e651f8022846f 0x51a120c30d0045 0x8ec01141478b16) (w 0x90e47c80228477 0x8a122c58b04e5 0x16c01141a38346 0x94e2dc802280b7)) (q (w 0xe2128c58b04a1 0x7c01140398b16 0x5f60be8022803f 0x8a12bc58b04ad) (w 0x124011405580aa 0xa601480228093 0x8a00ac0150045 0x162c03a4085810a)))) (q (q (q (w 0x97e4c6802280eb 0x19a015c02b0045 0x23c01140678b16 0x2fe05f8022811f) (w 0x2922011c0dd0045 0xff44e340dd81ee 0x9961ba849684c3 0x25c402d84b10815)) (q (w 0x8c40fa80f707aa 0x89c33b87c284d3 0x1f0c1ec88ce844f 0xacc0ec426b844e) (w 0x95400241a38346 0x714477856514e6 0x9ce119829c83b3 0x9d62b281d90c1a))) (q (q (w 0x8c442d81950a75 0x1004485850f0332 0x29cc455858307ea 0x8b42d2827501ea) (w 0x2544d883410466 0x7140ec860d0612 0x7140d185650326 0x10242c441958aca)) (q (w 0x51c109800e8333 0x67a0d1c19502c2 0x12040f28009005a 0x2a2c0d986d904aa) (w 0x70c15a81a30622 0x23bc2948199037a 0x8342608565038a 0x2540074199832a))))))) (q (q (q (q (q (q (w 0x9cc0eb40958332 0x5e20ccc195012a 0x71447789b1127a 0x8cc2b28a730212) (w 0x67e0ca809503ae 0x40408b83d901f9 0x12c4eb88e9009e 0xfe4230828300f6)) (q (w 0x70c17a8afd0492 0xc5410681bd056a 0x19c4558347066e 0x8b42a484ff09fa) (w 0x110422585a50b06 0x2b4539810906fe 0x7140cf81990aca 0x65404a81d70466))) (q (q (w 0x75c19b83568097 0x83415a804b012a 0x6343a1404b832a 0x3f65388a68812b) (w 0xb5c2e7887d06b9 0x1c4ee89c28203 0x6361d289d2822f 0x223426a85a503a5)) (q (w 0x8dc1c087cf0d42 0x2120cac7cd0352 0x42c56c8609017a 0x223428b85a50aa2) (w 0x17e43e383d90a22 0x65401488850f9e 0x3dc4b681d10fa6 0x1f3447784b9097a)))) (q (q (q (w 0x1ac443d86ad10e6 0x1f5c11384ab099a 0x2a6421981ea810b 0x80a0cac8e307fa) (w 0x6d406d8223017a 0x3341a583d88333 0x11ac44284110fae 0x6640e985a5044e)) (q (w 0x12ac4d184db0f9a 0x27a0cfc0f70946 0xffc3e9870711da 0x133a0d1c7cd07fa) (w 0x17c11381a3138a 0xe041d487c700ca 0x67c0e781a90f02 0xdfc25583b903ea))) (q (q (w 0x5bc25181551346 0x36c0a881b701ee 0x17e3e684db0332 0x66406d824103a5) (w 0x288c02f416f8f9a 0x10440e782370f02 0x36c0a880f71346 0x6720cfc7cd0332)) (q (w 0x38404e809f0eba 0x36403d8469004a 0x1d7c113816b02da 0x11ac26686ad0c6e) (w 0xf741f281cf0476 0x4cc09b84c7037e 0x89c0b8819f023a 0x1f340cc81b701ee))))) (q (q (q (q (w 0x25b2012c18f0956 0x133425e86b90186 0x1d7c0e7846b004a 0x3dc1138137037e) (w 0x9625587cd0332 0x11ac284808500bd 0x7c40e7896b005e 0x67c0b887cd0406)) (q (w 0x17a017c0f7031e 0x1e041a98a23022e 0x54407b89a3005e 0x63c3e6819901b6) (w 0xbc08e8024805f 0x4544b8402582de 0x17e1a987a4805f 0xfd41fe85330fa5))) (q (q (w 0xefc29f8411138e 0xe3c1c987c709b6 0x1f3411384690702 0x8c41dc802501ee) (w 0x50203dc1cf08d6 0x1f1c43887d30962 0x11ac11887cd077e 0x5ac31b86ad039e)) (q (w 0x364113805f0ebe 0x3dc251811d00f6 0x1f1c1888896813f 0x136c01789fb04ca) (w 0x1ab44e683f5013e 0x3cc3af816b0c6e 0x73c235807b01b2 0x128c08e8025044e)))) (q (q (q (w 0x9843e9402f81ee 0x1f1c1cb84fd0b02 0x111444f837f13f6 0x42c1c083a508d6) (w 0x2ec060846904be 0xee4034802f0f02 0x1f3411382310946 0x502017c02501ee)) (q (w 0x1f3401788ef00be 0x6c44b58ac880f7 0xec06e409f826e 0x131c0428157013e) (w 0x11ac22180250276 0x25b4244848b040a 0x3dc017807b06ea 0x17cc3e7403b8f9a))) (q (q (w 0x1f642f287d10052 0x12ac01d87410982 0xdd423587c707fa 0x12243eb87cd005e) (w 0x5d43af403b80f6 0x18a40a084c10e82 0x11ac3e388710d72 0x3642458725044e)) (q (w 0xbc03d837512da 0xec3e087cd01ee 0x12f40a0403b8fa6 0x1d7c0b580d912da) (w 0x1ae431480f7023a 0x11ac11387cd099a 0x1f6203dc02f0956 0x1c1c2608a7504d6)))))) (q (q (q (q (q (w 0x89c4df8a1f0e82 0x1044442875f0956 0x5544d180d90772 0x1f0403d81f10406) (w 0x18a433a86d901ee 0x89c3e684cd0d72 0x1f1c01784ab08d6 0x289201dc05f0076)) (q (w 0x1ab42f387d9116a 0x1d7c3a089bf0c6e 0x1e04511817d0f82 0xbc25582270176) (w 0x1f1c12f80d9039e 0x9408a8089051e 0x11f202fc0f70076 0xfdc040807f0c3e))) (q (q (w 0x1ab41f683f3099a 0x1ee31e8637118e 0x26fc3a084c10281 0x1ec3d283530f82) (w 0x89c3e2877f0f96 0x3641c0802f0956 0x29c1dc81a90f8e 0x6c43af80ef0e4a)) (q (w 0x17c0aa83c3004a 0x17e01d81cf04be 0x136c1c688ef048d 0x1f3401d81a9004a) (w 0x23c2012c05f005e 0x1dfc209802f801e 0x9402782270f8a 0x13201dc3fd0f82)))) (q (q (q (w 0x29bc06a86ad11e2 0xdc41e581b9082e 0x1a2c34e83bd078e 0xfc454183b900ae) (w 0x89c3e2877f10de 0x15bc29b8025009e 0x21c2026c11507fa 0x13448086ad005e)) (q (w 0x94113803b0f9e 0x25940fb86f6805f 0xee11a89f30162 0x1fc54288df02d9) (w 0x1e3c370861f0d2e 0x13607380eb0d02 0x12b41bf83890fb1 0xf3c1fa804d085a))) (q (q (w 0x1f2c08689d509a2 0x1f3411387c50efe 0x45454f8025009e 0x64c07e837e809b) (w 0x15e08a8a9f0aae 0x5c428783770391 0x81c2d280570b9a 0x238c43d8455081e)) (q (w 0x23c402686ad0d62 0x45405f803b0fae 0xee012804f0f9a 0x22f2026c43103d5) (w 0x155c0f781270b22 0x1c1c12d87a480bf 0x104c1fa83ff0416 0x1f3c0a0805f11e2))))) (q (q (q (q (w 0x1dfc01787d30076 0x1f043e682270f8a 0xbe012804f01ce 0x126409c84c90c21) (w 0x16940d28207020a 0xff428b853b0aa2 0x1f4c0a081430fae 0x143c08a8453044e)) (q (w 0x13c1c287cf030e 0xee0178381004a 0x3940048a651385 0x4c40c8820703ce) (w 0xec54f852106fe 0x454069818703f6 0xbc1c083850f9e 0x26012804f0f9a))) (q (q (w 0x259428a82ab010d 0xd72017c25904aa 0xc7c403403b85ae 0x89401d405f83d2) (w 0x13a405c800480f7 0x1db400c408589da 0x103c40d81c90d06 0x74c48f863f108e)) (q (w 0x13a4042800f04ae 0x70427584ef06f2 0x6641f81c5038e 0x640e38a190079) (w 0x51c1808a968033 0x13a40e38acb14a6 0x13b40e284ef0382 0x236c50c8098807b)))) (q (q (q (w 0x2160e281c711ea 0x179441d830b0a91 0x90c04287a300a6 0x13b42748019007a) (w 0x660e281c70382 0x71c12181ff123d 0xd2c3f2834d0bd6 0x23942e940198032)) (q (w 0x7a43ed403d88ae 0x1df422b405380be 0x19143bd828880bf 0x641bf40858006) (w 0x22600c889e810f 0x23ba04cc0191109 0x64008409f8032 0x2e00c800a8023))) (q (q (w 0x13da058c0190db1 0x6426240b98032 0x30e00c81ba817f 0xfe206ac019129d) (w 0x644b640dd8032 0x39600c820281c3 0x41a073c0190801 0x6411540eb8032)) (q (w 0x41e00c8b0881fb 0x2ba014c0190051 0x6405640af8032 0x19e00c8066815b) (w 0x9a2011c0190045 0x640d541178032 0x4c600c8198824f 0xba02bc01900ad))))))))) (q (q (q (q (q (q (q (q (w 0x297c10540198032 0xfd444c84ab149e 0x23426884cd0ef2 0x3b4597402f88e6) (w 0xd4c12e408d9016 0x50e00285370277 0x26fc0a8c3530fb9 0x3b41b686a70c52)) (q (w 0x1f7409189a082af 0x5be03e817706a6 0x10642d285a7040d 0x143c0ed88170202) (w 0x161c2c2820b102a 0x5c60a1880f1366 0x2a406c84ab0a31 0x121c20c84d708ca))) (q (q (w 0x1cac0b883f501ce 0xd3c3f9831b018a 0x1f74091825b02f6 0x5bc386874706a6) (w 0x5ec0ab880b0e8e 0x45409840c58e8e 0xd3c3f9415786a6 0xd4c2f387dc82df)) (q (w 0x2940c6840c82e3 0x96c11e823f0032 0x662ab8a8b0622 0xec1258315015d) (w 0x4020bac2d706c2 0x143c18a80bf00a2 0x155c2c180af16ea 0x8f401c80f480a3)))) (q (q (q (w 0x1fcc00c881500a2 0x5c440b8557069e 0x3140a1880f06a6 0x640c1816e8033) (w 0x111c01140199012 0x61454f81d3010e 0x643d54023822a 0x53438640198eca)) (q (w 0x1f41fa850f017f 0x226c1f983ed09ea 0x3b459786a3118e 0x202c1b7836b06d2) (w 0x20243b28019101a 0x22d407384a6818b 0x205c2ab81750326 0x19c400785e7102a))) (q (q (w 0x2fa07ac7dd0fe6 0xfcc1f6807d07ea 0xda407a88c71012 0xd4c1a7876506d6) (w 0x205207ac50f017f 0x1b942e98101801e 0x13d4147887308d6 0xd4c07a80f7017e)) (q (w 0x20341b78369018a 0x1eac0a885eb0032 0x2fe1a987aa8033 0x640b782d70201) (w 0x1eac09d87ab017e 0x23604687648033 0x3c40a86c30d41 0x20341b7836b06d2))))) (q (q (q (q (w 0xd4c40480191022 0x17ac0a840bf8f56 0xda443740c58f56 0x1a8c463880906d6) (w 0x4541a98131011a 0x1eac00c8811056a 0x1eac05f80c50276 0x1f141aa87aa8033)) (q (w 0x14d40e440198032 0x2d2046c56d037a 0x39c2c240b58c3e 0x1114261860e817f) (w 0x5ac43a835c818b 0x40650c820881eb 0x4ee20c82170945 0x1de2063c41d018d))) (q (q (w 0x24dc082414382fe 0x72c00181150472 0x21ec15c82bb04da 0x35432241058c46) (w 0xe4c0d7813700d2 0x3944cd84690182 0x27b2034c00301ee 0x11a209bc0870052)) (q (w 0x11920a6c39301ee 0x4a601481370252 0x7b407280f901b5 0x4540a68129060a) (w 0x4a61aa825081f3 0x4de15c88e702d5 0x534016839301a5 0x1d440bd8772805b)))) (q (q (q (w 0x54609a8b34829b 0x102024c0490005 0x20405a416f8176 0x237440f822f00fe) (w 0x20bc076869f0c76 0x4743cb80a702de 0x54459f87d30ee6 0x25c40f40b58032)) (q (w 0x104417417181da 0x2374007886102e2 0x47405a816d0c76 0x213c3b981350176) (w 0x5340a88b3f0fa6 0x2cd40608049025a 0x21e40664049826a 0x218416c84ab10c2))) (q (q (w 0x5fc3b940b58e6a 0x2ec00780b48177 0x2f439a810b0b4a 0x12425180e501de) (w 0x2d543df40b58272 0x43205dc1390092 0x1d440a689bf111e 0x12425184ab0176)) (q (w 0x3b443087eb0272 0x3c05a882f0ee6 0x2cd450c8b3f0fa6 0x3bc07040499432) (w 0x2ee00c8616816b 0x1a02060c0191425 0x6430940e18032 0x2ae00c80aa826b)))))) (q (q (q (q (q (w 0x139209cc019027d 0x64257413f8032 0x54600c8412829b 0x7200dc0190035) (w 0x64000401d8032 0x6600c81948003 0x169435c82290215 0x3b45c1869e8217)) (q (w 0x5de07b84a282e3 0x2644465812d0db5 0x18607b80e500c2 0x232c03cc03700f1) (w 0x2e4096871d0462 0x266c04c86db0302 0x3dc03080e504be 0x50c39d877902e6))) (q (q (w 0x11dc26640618202 0x19cc47188c108ae 0x4540f341018cd6 0x1f6c0c187608287) (w 0x59e0b3877882f7 0x257a0bfc4731371 0xe840f941818432 0xd7c1b08871052e)) (q (w 0x1c9a0c2c66b0d5a 0x3a63f7871301d2 0x93428d813f139d 0xdc01a413f849e) (w 0x344043403581e6 0x63601c8130830f 0xe34077809f0151 0x63e07b81a904be)))) (q (q (q (w 0xaf20c8c09f1419 0xf8404d41958396 0x3e4034409b8146 0x129c03c809880d3) (w 0x2e1c0b982311636 0x2c6a03cc08f039e 0x73c03c80b90916 0x2e203ccb8715fa)) (q (w 0x2e1c58d8afd00ee 0x4cc01c8078811f 0x182051cb8715fa 0x10ec19c87710bca) (w 0x2c6c0798afd000e 0x28c0b18039170e 0x1e40b9809900e6 0x2c6c2538afd011e))) (q (q (w 0xe3c4984079970e 0x1cc03880870016 0x23c233809c811f 0xd4089811901a2) (w 0x129c079803700f2 0x2e1c0b98b1b15fa 0x23e5c384a680f3 0x2e1c04780371635)) (q (w 0x17940528770811f 0xf7c003860d00c2 0x7f40058233020e 0x21c04d80350232) (w 0x44c068846700ee 0x2bf458d808f01e6 0x5cc5c384a700f2 0x34403b8087097e))))) (q (q (q (q (w 0x23c0b980f30226 0x1e5c38afd1636 0x224058845d0941 0x1e458d8007090e) (w 0x2a8c58d400b970e 0x91407b4035970e 0x2e1c58d80070132 0x2bf4563800b006a)) (q (w 0x1c24380890162 0x1e5c380791636 0x1094096819b00c1 0x2bf458d800d01de) (w 0x266c043400b970e 0x1060778040806b 0xe42f5809515fd 0x1dc40be8b5280c3))) (q (q (w 0x5ec2f385ed0016 0x1c5c3806115fa 0x7d403289da8017 0x2d405c8b53008a) (w 0x3dc0bb81551346 0x2c6c00381730266 0x2c5c384a715fa 0x33c198815c808b)) (q (w 0xd44092831280cb 0x2d4c097821100ef 0x70c0388335004e 0x2c6c005800702e6) (w 0x1145c384a715fa 0x2c0328076804f 0x178c0b3407182e6 0x11400680710672)))) (q (q (q (w 0x2c58d8afd025e 0x2440b3400d970e 0x2e1c57e800b0bca 0x3410d806b0ee2) (w 0x3aa006cb870016 0x4402181a703fa 0x3bc065806502be 0x5cc0068b530256)) (q (w 0x2bf458d800b000e 0x360138b87094e 0x21c008827d018d 0x3bc06580a10086) (w 0x2d4c04c81270256 0x9c006806d00e6 0x5cc58d8afd094e 0x1e0058007170e))) (q (q (w 0x29ba005c1b10319 0x42c138400d8182 0xc641af4011899a 0x10e08286b0804f) (w 0x1ab433189390571 0x1ac408640458d72 0x440fc86ac80cb 0x3fc1a28a968023)) (q (w 0x1b612d80be80d7 0x1c607680090f8d 0x1ce537810d1045 0x1de1ff817f1709) (w 0x10da03cc47b01c1 0x22606c80ed01f2 0x1fd441181750f8d 0xc241298aba811f))))))) (q (q (q (q (q (q (w 0xff40c285788123 0x19bc17c803a812b 0x26e28e810502d6 0x8e44e8818700b1) (w 0x37202cc029022a 0x2dd404380ad0882 0x5e204ec109015e 0xffc53684cf0956)) (q (w 0x155c5a78adb00ea 0x134c52740758412 0x12c339896f1182 0x1d201fc175007e) (w 0x5d401f86731182 0x1f0438483ff0412 0x17ac59f87df0fde 0x99c291896e807f))) (q (q (w 0x12c32a809f149e 0x2cfc3e082090aae 0x54a01fc5eb007e 0xff433980011182) (w 0x1ae4040815a8003 0x47c5378139026a 0x53203ac13d0242 0x28628c89cd08fe)) (q (w 0x26ec1dd847f00f1 0x28409c807f121e 0x93c07d861900ea 0xec1b083250642) (w 0x40c01c87430002 0x14dc2f88b3f0f82 0xff43f787830fc6 0xfc000c7eb0fbe)))) (q (q (q (w 0x1b5404a403f8412 0xfe2f5803e80eb 0x1c42fa810500c9 0x1fc459f87c10206) (w 0x8c02b84370fc2 0x54a032c7ef007e 0x10dc04480438086 0xd540ab87c10206)) (q (w 0x1943f583fd000a 0x21a2032c03f0fde 0xbe434f40798bce 0x414337863b0076) (w 0x1e40a0807f85ae 0x8c21b8b3f00e2 0x8e032803f00ae 0x44426081ad0d35))) (q (q (w 0x47409180c30eaa 0x19ac0138074812b 0x9bc16788d6804f 0x93c3658643062e) (w 0x24ac013813f049a 0x146431e863708da 0x144c04a869f139a 0xff42f88951000a)) (q (w 0x1e743eb886100f2 0x45429b84f1108a 0x43c13140278706 0x65c0a18045081e) (w 0x10dc23980490fa6 0x1d02024c1150262 0xbe433a8b550076 0x1ae4207811d0246))))) (q (q (q (q (w 0xff4438805f139a 0x10dc01384730092 0x21c2024c1150262 0x5043df82d7008a) (w 0x1c401384730092 0x8c59f8131086e 0x8e032803f022a 0x7c2013c0570315)) (q (w 0xb1c49682391282 0x45407c802d01b6 0x10dc239809a805b 0x1f1c1ad81310112) (w 0x208c013881f167e 0xfc08a80230fbe 0x2812013caff0047 0x1f6c013803f80ae))) (q (q (w 0x8c05b40458046 0x198c0ca80d28093 0x273435c838105f6 0x10dc2398153136e) (w 0x1243e181310112 0x1140a28027022a 0x8e01188050fb6 0x28ac04681bd14b9)) (q (w 0x2ab41df81e313a2 0x454107802d00c6 0x414337402786aa 0x184011402d8076) (w 0x78c4a88058808b 0x2bda013c115004e 0x2dec35781dd03c2 0x4544a8802900b2)))) (q (q (q (w 0x8a013c0270286 0x130450240298306 0xa401f87da8093 0x9c502403f808a) (w 0x6b45a98037007e 0x1f6c0b98049151e 0x8c2538b1b15fa 0x2182011c0450052)) (q (w 0x51a013c10d00e6 0x8c42d40298046 0xd5c4868090807f 0x6c406d40458982) (w 0x13040d68b4d035e 0x154415404981ee 0x27c25c838d03ea 0x1a405e84c9010a))) (q (q (w 0x30a02ac6450006 0x1a7c33686e7023a 0x1914384863b04b6 0x10dc0768077020a) (w 0x1f7c3e0810300aa 0xa459f803f0046 0x1241c9804480ab 0x48c09b40458262)) (q (w 0x1a40ea826d01b2 0x9416b80450006 0x3b403f40458c8a 0x11402bc437161e) (w 0x8c014803f00aa 0x39421b4045967e 0x2cfc022835680ab 0x1c4c024818e808b)))))) (q (q (q (q (q (w 0x41200fc46b003e 0x21c403486b101b2 0x7e08187c1003e 0x7c21b80ed0085) (w 0x1f0408187eb07fa 0xfc01480230fbe 0xb200fc045167e 0x9b406c813705f2)) (q (w 0x9416b800300d2 0xfc014801f00ae 0x8c3228023167e 0x43200fc0230342) (w 0x4607684730022 0x7e011801f0311 0x7c0b081290429 0x87c1a44029828e))) (q (q (w 0x250c073849d13ae 0x155c105809d015e 0x1f42aa402d80ce 0xe4016825b0e12) (w 0x1fbc0ba866b1202 0xa402589510fbe 0x151c1dc82150302 0x17ac00f81610aae)) (q (w 0x51c2f58001028e 0x96451940018412 0x60008afe8053 0x94098817509b5) (w 0x2ec04080d6805b 0x7442f787df0fd6 0x2cfc09884db0a6e 0xee43a18121023e)))) (q (q (q (w 0x5545aa80dd01b2 0x1e0c08e80f701ca 0x5a44db40398fe2 0xfe23983fd0296) (w 0x12ac30581490945 0xec0018011062a 0x3b4239810102ea 0x463e084370fde)) (q (w 0x103c00d8b550e85 0x11cc56b803d0dde 0x443f5851101da 0x10dc59f87c10206) (w 0x1fbc3f887e70072 0x4608e8001003e 0x6e4c78b750185 0x252c306811b16b9))) (q (q (w 0x26b41ae40398aae 0x3640768054807b 0x1c443a0804391ae 0x96c00988ba808b) (w 0xe4038824b04b2 0x6b421b80850036 0x2d5412981770612 0xb5c02140138982)) (q (w 0x22fa021c8690282 0xe1422d86a3118e 0x21843eb80ed1046 0x54a024c3b910a6) (w 0x19d4356803b0d52 0x11cc00b86a711c6 0x5dc20784370092 0x13045aa8013094a))))) (q (q (q (q (w 0xbe459f80450086 0x474008812305f6 0x32008c001003e 0x11ec23f892b1182) (w 0xec01e86710ce6 0x2dda006c3fd0a22 0x96c057892500a2 0x3d2009c04b0aae)) (q (w 0x744100401795d6 0xfd407e403d8aae 0xd2021c1d1007a 0x2a41df853f018a) (w 0x136c04f80d5062a 0x97c4cd816f0076 0x3dc012813101ca 0xee07b8042806b))) (q (q (w 0x12ac260801d0ea9 0x5b401d843702b2 0x1e7442280010022 0x216c3f7801f10a6) (w 0x1200ecb3f0fae 0x64c00e80e300da 0x76000885b0aae 0x5d403880970f9d)) (q (w 0xb421b863b11ba 0x7c00086370cd6 0x2c3c07680968077 0xb421b803b0fd2) (w 0x18ec31b88dd0cd6 0xf201dc001003e 0x4c015c0f70056 0x7c0388009086e)))) (q (q (q (w 0x4c404140098002 0x24021c4db161e 0x7401d816b000a 0x2cfc0088001003e) (w 0x9b416b86568013 0x10dc0478003161e 0x7c0008823005a 0xf404f8116803b)) (q (w 0x10da016c0f71336 0xb606c802d00e2 0x19ac31b816b0086 0x400f8009003a) (w 0x16a004cb3f0022 0x21c4537846b0956 0xee0c88098803b 0x37c12f899b0e72))) (q (q (w 0x1ae4314816b01b2 0xf607b8861003a 0x36400b801d0fd5 0xb5c33586ad006a) (w 0x64c0434035804a 0x266c06a83bf0a7e 0xd431b816b01b2 0x3dc0128131007a)) (q (w 0xe0c1fe8092806b 0x5c4470842f004e 0x214c43087d7070a 0x2459f801f108a) (w 0x18dc356863d118e 0x213a013c01102d6 0x9c239809710e2 0x18ec31b88dd0d5a)))))))) (q (q (q (q (q (w 0xd421b807102d6 0x459f8011003e 0x1cb2004c5370012 0x37c12f899b0076) (w 0xb5c3ef801701b2 0x5a012c0f7004a 0x1f1c3ef835b00e2 0x208c01284370002)) (q (w 0x459f80110012 0xb5c32b84368013 0xc587813104da 0x1bd2001c4db10b6) (w 0x133401086b90cea 0xefc11884ab097e 0x1cec12f846b0132 0x36407680df086e))) (q (q (w 0x21a43ec82d7002e 0x2cfc00180090fe2 0xe000801f0022 0x2607980410015) (w 0x17407485f70115 0x1fbc2f884c70012 0xf0c09d84ab0f82 0x5540bb89a309b6)) (q (w 0x7c07b813101ca 0x47459f80010006 0x3342fb807a8013 0x10dc3f787e10bea) (w 0x1f0400180090017 0x872004cb3f0206 0x199c053846b039e 0x21ec0be861b0ba2)))) (q (q (q (w 0xc8c19385f7039a 0x236409b863b00a6 0xc2f8816b01ea 0x1f9c3f787830fc6) (w 0x136c00481030f82 0x7c59f80010262 0x8c425f87428013 0x11ac04c83bf0532)) (q (w 0x36406f825f0e4e 0x7c09884db0012 0x40c3e080030002 0x1f04081800b167e) (w 0xc2f38b3f0006 0xe418480288007 0x1ac00d8b550982 0x1f6c08e81230e8a))) (q (q (w 0xac03683568013 0x18ec46e8097086e 0x2459f802d02d6 0x179c40385570326) (w 0x7c3fe88050fb6 0x2600187f50002 0x1fd421b8a3d007d 0x1bc023805c8017)) (q (w 0x3940be8b550f86 0x1d1400580f7167e 0x1ff43ed811d0246 0xe04078400b8fea) (w 0x364098846909aa 0x21cc002816b06aa 0x7435c86ad0c52 0x2004000800b01ee))))) (q (q (q (w 0xc402801f0fea 0x11cc0a889cc8023 0x5c0088436802f 0x2440081450016) (w 0x1f6c3c380010fea 0xc00f87fd100a 0x39a000c0030312 0xe2ab80c90326)) (q (w 0x28ca004c1830001 0x130418482530006 0x1b5c00c87b68007 0x66a005c4730daa) (w 0x16940a786f1081e 0x1c27186070c1a 0x92c2a880b30982 0x144400580330ae6))) (q (w 0xdc0018801028a 0x13040d68a8f0f12 0x6242f3801502ce 0x1e1c3fa8a3d00c2) (w 0x7c3fe8afd0fb6 0x201423984a71636 0x400384e30012 0x3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(2,174),(3,1761313),(6,1382810917751983999917328741202441493864177696),(7,2039994),(9,23112760260770772640955811565329113669711276990496),(17,9150643533478849101855),(21,626472622171607642006491365490),(23,7139990065199669933375275600691229),(24,129208119345182),(38,103366958025213128301256783),(39,14362787926),(40,5132046387853694033956232042569760),(45,1058466873208397938),(53,9335137998011993661554),(85,56831271426894235268499945912483307554),(95,1085497266796888209),(178,1116998272918429726),(186,792358098593123057195991621664),(201,139104060350578),(239,16912957470),(272,12483190814),(595,12886081569),(625,14362001441),(1080,1585329197147611168),(1120,3514721),(1137,3383639),(1152,3383631),(1292,187),(1313,16106790942),(1327,1085466478122491934),(1340,1085466478122246174),(1382,139103052218396),(1413,15704997918),(1439,183),(1448,10469515297),(1475,193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2401217 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x12001ca5f0009 0x4c0024009805e 0x1e00384e2800b 0x132c003804d0155) (w 0x240447188c110e2 0x14442e986e50dda 0x16c18d8acc8017 0x11cc0038769001a)) (q (w 0x1d9c521800b08d6 0x1d8429b87730442 0x1dbc3bb876b0eb2 0x2e1c00081650ec6) (w 0x882003c5f1056a 0x142005cb870002 0x2fa001c06b0006 0x2d44253806b14f2))) (q (q (w 0x13a006c5570ec6 0x2304002802b0012 0xc39e81750ce6 0x2c2ab8193001a) (w 0x1ddc3b182b5000e 0x40ef8b870002 0x882001c00f170e 0xc45c380030046)) (q (w 0x3c0018b870046 0x2e1c0008b0a8007 0x1d7a001c00f0006 0xc5c38001167e) (w 0xa19001e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4075,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1009 82),Z2021,Z3221⟩,⟨Z318,Z1271,(R u48 Z2241 48),Z3641⟩,⟨Z571,(R u95 Z1475 95),Z2636,(R Z3897 u79 79)⟩,⟨(R u48 Z786 48),Z1746,(R (R Z2906 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4111 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R u109 Z2097 109),Z3328⟩,⟨Z403,(R u82 Z1319 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3719⟩,⟨Z620,Z1512,Z2679,(R Z3919 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨Z177,Z4147,Z177,Z177⟩,(R u95 Z1166 95),(R u98 Z2151 98),Z3467⟩,⟨(R u65 Z449 65),Z1370,(R u109 Z2365 109),Z3784⟩,⟨Z694,Z1541,Z2733,Z3944⟩,⟨(R u82 Z909 82),(R u109 Z1887 109),Z3012,Z4034⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1224,(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨Z519,Z1429,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z720,(R (R Z1631 u31 31) u64 64),Z2789,(R Z3965 u79 79)⟩,⟨Z962,(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4079 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z2056,(R (R Z3225 u125 125) u128 128)⟩,⟨(R (R Z350 u79 79) u103 103),Z1282,Z2257,Z3668⟩,⟨Z594,Z1481,(R Z2644 u123 123),Z3902⟩,⟨Z791,Z1765,(R Z2911 u128 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4117,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),(R u109 Z2109 109),Z3339⟩,⟨(R u1 Z411 1),(R u82 Z1328 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3745⟩,⟨(R Z643 u45 45),Z1516,Z2690,Z3925⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2968,(R Z4019 u23 23)⟩⟩,⟨⟨⟨Z187,Z4151,Z187,Z187⟩,(R Z1178 u119 119),(R u98 Z2161 98),Z3495⟩,⟨(R Z483 u2 2),(R u95 Z1384 95),(R u48 Z2448 48),Z3792⟩,⟨Z700,Z1547,(R (R Z2748 u119 119) u125 125),(R Z3949 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),Z3071,Z4039⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4167,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1228,(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z529,Z1436,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2799,(R Z3970 u79 79)⟩,⟨Z970,Z1955,(R u63 (R u61 Z3135 61) 63),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,Z2067,(R Z3229 u128 128)⟩,⟨Z382,Z1287,Z2269,Z3684⟩,⟨Z612,Z1490,Z2652,Z3907⟩,⟨(R u48 Z796 48),Z1782,(R u61 Z2919 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),(R u34 Z2122 34),Z3439⟩,⟨(R u1 Z426 1),(R u82 Z1334 82),(R u48 Z2343 48),Z3760⟩,⟨(R u109 Z653 109),Z1532,Z2696,Z3934⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z2994,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4155,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1202,Z2174,Z3505⟩,⟨Z498,Z1398,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3817⟩,⟨Z706,(R u127 (R u95 Z1592 95) 127),Z2753,Z3957⟩,⟨(R Z938 u23 23),(R u34 Z1918 34),(R (R Z3094 u59 59) u64 64),Z4045⟩⟩,⟨⟨Z287,Z1239,(R u48 Z2228 48),Z3617⟩,⟨Z546,Z1440,Z2594,Z3866⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1723 34),Z2878,(R Z3976 u79 79)⟩,⟨(R u18 Z982 18),(R (R Z1983 u47 47) u55 55),Z3177,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4103 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,(R u109 Z2091 109),Z3323⟩,⟨Z391,(R u18 Z1302 18),(R u109 Z2307 109),Z3703⟩,⟨Z616,Z1502,Z2670,Z3915⟩,⟨Z817,Z1799,Z2948,Z4011⟩⟩,⟨⟨⟨Z173,Z4143,Z173,Z173⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3462⟩,⟨(R u65 Z441 65),(R (R Z1364 u31 31) u59 59),(R u109 Z2361 109),Z3764⟩,⟨(R Z665 u79 79),Z1536,(R u61 Z2705 61),Z3938⟩,⟨(R u82 Z902 82),Z1852,Z3001,(R Z4030 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4159,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1215,(R (R Z2195 u47 47) u59 59),Z3561⟩,⟨Z512,Z1404,Z2525,Z3829⟩,⟨Z716,Z1606,Z2782,(R Z3961 u79 79)⟩,⟨Z950,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z4049⟩⟩,⟨⟨(R Z298 u66 66),Z1260,Z2233,Z3632⟩,⟨Z558,(R u61 Z1457 61),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z780,(R u98 Z1737 98),(R (R Z2884 u55 55) u64 64),(R Z3980 u79 79)⟩,⟨(R u82 Z999 82),Z2014,(R u61 Z3185 61),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1010 82),(R u48 Z2028 48),Z3222⟩,⟨(R Z321 u23 23),Z1274,(R u48 Z2242 48),Z3642⟩,⟨Z588,(R u95 Z1476 95),(R (R Z2641 u119 119) u123 123),Z3899⟩,⟨(R u48 Z787 48),Z1751,(R (R Z2907 u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4112 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1082 18),(R u109 Z2102 109),Z3333⟩,⟨Z404,(R u82 Z1322 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3721⟩,⟨Z621,Z1513,Z2680,(R Z3922 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z4016⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,Z1167,(R u98 Z2154 98),Z3488⟩,⟨(R u65 Z450 65),(R u95 Z1373 95),Z2374,Z3787⟩,⟨Z695,Z1542,Z2736,Z3945⟩,⟨(R u82 Z910 82),(R u109 Z1898 109),Z3013,Z4035⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1225,(R Z2218 u111 111),Z3579⟩,⟨Z522,Z1430,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z721,(R u95 Z1634 95),Z2793,(R Z3966 u79 79)⟩,⟨Z963,(R u98 Z1948 98),(R u63 (R u61 Z3125 61) 63),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R (R Z2058 u103 103) u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨(R (R Z351 u79 79) u103 103),Z1283,Z2258,Z3670⟩,⟨Z605,(R u95 Z1484 95),(R (R Z2645 u119 119) u123 123),Z3903⟩,⟨(R u48 Z792 48),Z1770,Z2912,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4118,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R Z2114 u97 97),Z3359⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2329,Z3756⟩,⟨Z650,Z1525,Z2691,Z3926⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2969,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4152,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,(R u98 Z2163 98),Z3496⟩,⟨Z486,(R Z1391 u123 123),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3794⟩,⟨Z702,(R u127 (R u95 Z1583 95) 127),(R (R Z2750 u119 119) u125 125),Z3950⟩,⟨Z917,(R u34 Z1910 34),Z3085,Z4042⟩⟩,⟨⟨(R u65 Z239 65),Z1229,Z2223,Z3614⟩,⟨Z530,Z1437,(R u98 (R u82 Z2583 82) 98),Z3862⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2802,(R Z3973 u79 79)⟩,⟨(R u18 Z971 18),Z1965,(R u63 (R u61 Z3137 61) 63),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4097,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1058,Z2068,Z3317⟩,⟨Z383,(R u18 Z1290 18),(R Z2270 u112 112),Z3686⟩,⟨Z613,(R Z1498 u125 125),Z2653,Z3911⟩,⟨(R u48 Z797 48),Z1792,(R u61 Z2931 61),Z4007⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3445⟩,⟨(R u65 Z434 65),Z1337,(R u48 Z2344 48),Z3761⟩,⟨(R u109 Z654 109),Z1533,Z2697,Z3935⟩,⟨(R u18 Z894 18),(R u98 Z1840 98),Z2995,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,Z2179,Z3524⟩,⟨Z504,Z1399,(R (R u48 Z2461 48) u64 64),Z3823⟩,⟨Z709,(R u127 (R u95 Z1594 95) 127),Z2767,Z3958⟩,⟨(R Z940 u23 23),(R u34 Z1922 34),(R (R Z3096 u59 59) u64 64),Z4046⟩⟩,⟨⟨Z288,Z1247,(R u48 Z2229 48),Z3618⟩,⟨Z547,Z1441,Z2604,Z3868⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),(R Z3977 u79 79)⟩,⟨(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),(R u61 Z3182 61),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4107 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,Z2093,Z3324⟩,⟨Z400,(R u18 Z1303 18),(R u109 Z2309 109),Z3704⟩,⟨Z617,Z1503,Z2671,Z3916⟩,⟨Z820,(R u34 Z1801 34),Z2958,Z4012⟩⟩,⟨⟨⟨Z174,Z4144,Z174,Z174⟩,(R u82 Z1121 82),(R u34 Z2135 34),Z3463⟩,⟨(R u65 Z443 65),(R (R Z1366 u31 31) u59 59),(R u109 Z2362 109),Z3765⟩,⟨Z671,Z1538,(R u61 Z2708 61),Z3939⟩,⟨(R u82 Z903 82),Z1856,Z3003,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1218,(R (R Z2196 u47 47) u59 59),Z3572⟩,⟨Z513,Z1413,(R Z2537 u97 97),Z3830⟩,⟨Z717,(R (R Z1628 u31 31) u64 64),Z2783,(R Z3962 u79 79)⟩,⟨Z952,(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),Z4050⟩⟩,⟨⟨Z300,Z1265,(R u48 Z2235 48),Z3635⟩,⟨(R Z559 u79 79),(R u61 Z1466 61),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u48 Z781 48),(R u98 Z1739 98),Z2897,(R Z3981 u23 23)⟩,⟨(R u82 Z1000 82),(R u48 Z2016 48),(R u61 Z3187 61),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4077,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),(R u48 Z2031 48),Z3223⟩,⟨Z329,Z1277,Z2252,Z3661⟩,⟨Z590,Z1478,(R (R Z2642 u119 119) u123 123),(R Z3900 u23 23)⟩,⟨Z789,Z1763,(R (R Z2909 u119 119) u128 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4113 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1087 18),(R u109 Z2103 109),Z3335⟩,⟨Z405,(R u82 Z1323 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3722⟩,⟨Z630,Z1514,Z2681,Z3923⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2965,(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,(R u95 Z1169 95),(R u98 Z2157 98),Z3489⟩,⟨(R u65 Z452 65),(R u95 Z1378 95),Z2375,Z3789⟩,⟨Z698,Z1545,Z2745,Z3946⟩,⟨(R u82 Z912 82),(R (R Z1901 u97 97) u103 103),Z3015,Z4036⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1226,(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨Z524,Z1432,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z722,(R u95 Z1637 95),Z2794,(R Z3967 u79 79)⟩,⟨Z964,(R u98 Z1949 98),(R u63 (R u61 Z3126 61) 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u23 23),(R (R Z2059 u103 103) u112 112),(R (R Z3227 u125 125) u128 128)⟩,⟨(R (R Z352 u79 79) u103 103),Z1285,Z2259,Z3680⟩,⟨Z608,(R u95 Z1485 95),(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨(R u48 Z793 48),Z1780,(R u61 Z2917 61),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4119,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2117,Z3388⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),(R u48 Z2341 48),Z3758⟩,⟨(R u109 Z651 109),Z1529,Z2692,(R Z3928 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2990,(R (R Z4022 u23 23) u103 103)⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1197,Z2166,Z3498⟩,⟨Z489,Z1394,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3800⟩,⟨Z703,(R u127 (R u95 Z1586 95) 127),(R Z2751 u125 125),Z3955⟩,⟨Z926,(R u34 Z1911 34),(R (R Z3092 u59 59) u64 64),Z4043⟩⟩,⟨⟨Z275,Z1235,(R u48 Z2224 48),Z3615⟩,⟨Z531,Z1438,(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z2805,(R Z3974 u79 79)⟩,⟨(R u18 Z974 18),(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3139 61) 63),Z4062⟩⟩⟩,⟨⟨⟨⟨Z88,Z4099,Z88,Z88⟩,Z1059,Z2080,Z3318⟩,⟨Z386,(R u18 Z1293 18),(R Z2271 u112 112),Z3688⟩,⟨Z614,Z1500,Z2654,Z3913⟩,⟨Z814,(R (R Z1794 u97 97) u103 103),Z2946,Z4008⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4123,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3452⟩,⟨(R u65 Z437 65),Z1341,(R u48 Z2345 48),Z3762⟩,⟨(R u109 Z663 109),Z1534,Z2699,Z3936⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2997,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4157,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R (R Z2191 u47 47) u59 59),Z3559⟩,⟨(R Z509 u66 66),Z1400,Z2488,Z3826⟩,⟨Z711,(R u127 (R u95 Z1597 95) 127),Z2778,Z3959⟩,⟨Z948,(R u98 Z1932 98),Z3111,Z4047⟩⟩,⟨⟨Z293,Z1248,(R u48 Z2230 48),Z3619⟩,⟨Z548,Z1442,(R (R Z2615 u55 55) u59 59),Z3869⟩,⟨Z778,(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),(R Z3978 u79 79)⟩,⟨(R u82 Z997 82),Z2011,(R u61 Z3183 61),(R Z4067 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4109 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,Z2094,Z3325⟩,⟨Z401,(R u18 Z1305 18),(R u109 Z2311 109),Z3706⟩,⟨Z618,Z1504,Z2673,Z3917⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1810 34),(R (R Z2959 u123 123) u125 125),Z4013⟩⟩,⟨⟨⟨Z175,Z4145,Z175,Z175⟩,(R u95 Z1157 95),(R u98 Z2145 98),Z3464⟩,⟨(R u65 Z446 65),(R (R Z1367 u31 31) u59 59),(R u109 Z2363 109),Z3769⟩,⟨Z681,Z1539,(R u61 Z2717 61),(R Z3940 u79 79)⟩,⟨(R u82 Z906 82),(R Z1877 u45 45),Z3004,(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4161,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1222,Z2198,Z3575⟩,⟨Z516,Z1424,(R Z2538 u97 97),Z3831⟩,⟨Z718,(R (R Z1629 u31 31) u64 64),Z2787,(R (R Z3963 u23 23) u79 79)⟩,⟨Z953,(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),Z4051⟩⟩,⟨⟨Z309,Z1267,(R u48 Z2236 48),Z3637⟩,⟨(R Z564 u79 79),(R Z1468 u31 31),Z2623,Z3895⟩,⟨Z783,(R u98 Z1742 98),Z2898,(R Z3982 u23 23)⟩,⟨(R u82 Z1007 82),(R u48 Z2019 48),(R Z3203 u64 64),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4078,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),Z2053,(R (R Z3224 u125 125) u128 128)⟩,⟨Z332,Z1280,Z2253,Z3665⟩,⟨Z593,Z1479,(R Z2643 u119 119),Z3901⟩,⟨(R u48 Z790 48),Z1764,(R (R Z2910 u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1088 18),Z2106,Z3337⟩,⟨Z406,(R u82 Z1325 82),(R (R u109 Z2327 109) u125 125),Z3724⟩,⟨Z632,Z1515,Z2682,Z3924⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2966,(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z186,Z4150,Z186,Z186⟩,(R u95 Z1172 95),(R u98 Z2160 98),Z3493⟩,⟨Z455,Z1381,(R Z2381 u112 112),Z3791⟩,⟨Z699,Z1546,(R (R Z2747 u119 119) u125 125),Z3947⟩,⟨(R u82 Z914 82),Z1905,Z3017,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4166,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,(R (R Z2221 u111 111) u123 123),Z3602⟩,⟨Z525,Z1433,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z723,(R Z1658 u128 128),Z2795,(R (R Z3969 u79 79) u103 103)⟩,⟨Z967,(R u98 Z1950 98),(R u63 (R u61 Z3128 61) 63),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4093,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,Z2064,(R Z3228 u125 125)⟩,⟨Z361,Z1286,Z2265,Z3683⟩,⟨Z609,(R u95 Z1487 95),Z2647,(R Z3906 u103 103)⟩,⟨(R u48 Z795 48),Z1781,(R u61 Z2918 61),Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),(R u34 Z2119 34),Z3412⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),(R u48 Z2342 48),Z3759⟩,⟨Z652,Z1530,Z2693,Z3929⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),Z2992,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1200,Z2170,Z3500⟩,⟨Z497,Z1395,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3813⟩,⟨Z705,(R u127 (R u95 Z1588 95) 127),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨Z937,(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64),Z4044⟩⟩,⟨⟨Z283,Z1236,Z2226,Z3616⟩,⟨Z542,Z1439,(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2859,(R Z3975 u79 79)⟩,⟨(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),(R u61 (R Z3149 u45 45) 61),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4101,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,(R Z2089 u45 45),Z3321⟩,⟨Z388,(R u18 Z1299 18),(R Z2275 u112 112),Z3697⟩,⟨Z615,Z1501,Z2665,Z3914⟩,⟨Z815,(R (R Z1795 u97 97) u103 103),Z2947,Z4009⟩⟩,⟨⟨⟨Z172,Z4142,Z172,Z172⟩,(R u82 Z1119 82),(R u34 Z2132 34),Z3460⟩,⟨(R u65 Z440 65),(R (R Z1363 u31 31) u59 59),(R Z2354 u45 45),Z3763⟩,⟨(R u109 Z664 109),Z1535,Z2700,Z3937⟩,⟨(R u82 Z901 82),Z1850,Z2998,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4158,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1214,(R (R Z2193 u47 47) u59 59),Z3560⟩,⟨(R Z510 u66 66),Z1401,Z2513,Z3828⟩,⟨Z714,(R u95 (R Z1600 u79 79) 95),Z2781,Z3960⟩,⟨Z949,(R u98 Z1936 98),Z3112,Z4048⟩⟩,⟨⟨(R Z296 u66 66),Z1251,Z2231,Z3620⟩,⟨Z554,(R u61 Z1454 61),(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨Z779,(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),(R Z3979 u79 79)⟩,⟨(R u82 Z998 82),(R u48 Z2013 48),(R u61 Z3184 61),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4110 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,(R u109 Z2096 109),Z3327⟩,⟨Z402,(R u82 Z1316 82),(R u109 Z2320 109),Z3716⟩,⟨Z619,Z1510,Z2678,Z3918⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1811 34),(R (R Z2960 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨Z176,Z4146,Z176,Z176⟩,(R u95 Z1160 95),(R u98 Z2148 98),Z3465⟩,⟨(R u65 Z447 65),(R u95 Z1368 95),(R u109 Z2364 109),Z3773⟩,⟨Z692,Z1540,Z2732,(R Z3943 u23 23)⟩,⟨(R u82 Z907 82),(R u109 Z1886 109),Z3010,(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1223,Z2200,Z3577⟩,⟨Z518,Z1428,(R Z2539 u97 97),Z3832⟩,⟨Z719,(R (R Z1630 u31 31) u64 64),Z2788,(R Z3964 u79 79)⟩,⟨Z961,(R u98 Z1943 98),(R Z3121 u123 123),(R Z4053 u103 103)⟩⟩,⟨⟨Z315,Z1268,(R u48 Z2240 48),Z3639⟩,⟨Z565,(R u95 Z1474 95),Z2624,Z3896⟩,⟨(R u48 Z784 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2901,Z3983⟩,⟨(R u82 Z1008 82),(R u48 Z2020 48),Z3220,Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
